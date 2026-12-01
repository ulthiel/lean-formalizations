# The manual refers to Lean declarations by blocks
#
#     ```lean-decl
#     TensorCategory.IsFusion
#     ```
#
# with one name in each line. Every block is replaced by links to the source
# and the Lean text of the declarations. The build fails if a declaration does
# not exist or depends on axioms other than the standard ones.

const ROOT = dirname(@__DIR__)
const REPO = "https://github.com/ulthiel/lean-formalizations"
const AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
const BLOCK = r"^```lean-decl\n(.*?)^```$"ms

struct Declaration
    name::String
    file::String
    lines::UnitRange{Int}
    text::String
end

function block_names(text)
    return [strip(l) for m in eachmatch(BLOCK, text) for l in split(m[1], '\n'; keepempty=false)]
end

function lean_query(names)
    list = join(("``" * n for n in names), ", ")
    return """
    import Common
    import Papers
    import Lean
    open Lean in
    #eval show CoreM Unit from do
      for n in [$list] do
        let some r ← findDeclarationRanges? n | throwError "no source for {n}"
        let some i := (← getEnv).getModuleIdxFor? n | throwError "no module for {n}"
        let m := (← getEnv).header.moduleNames[i.toNat]!
        let ax := " ".intercalate ((← collectAxioms n).toList.map toString)
        IO.println s!"@@ {n} {m} {r.range.pos.line} {r.range.endPos.line} {ax}"
    """
end

# Remove the documentation string and, for a theorem or an instance, the proof.
function statement(text)
    text = strip(replace(text, r"\A\s*/--.*?-/\s*"s => ""))
    occursin(r"\A(@\[.*?\]\s*)?(theorem|lemma|instance)\b", text) || return text
    depth = 0
    for i in eachindex(text)
        c = text[i]
        c in "([{⦃" && (depth += 1)
        c in ")]}⦄" && (depth -= 1)
        rest = SubString(text, i)
        if depth == 0 && (startswith(rest, " :=") || startswith(rest, r"\swhere\b"))
            return strip(text[1:prevind(text, i)])
        end
    end
    return text
end

function load_declarations(names)
    mktempdir() do dir
        query = joinpath(dir, "query.lean")
        write(query, lean_query(names))
        cmd = Cmd(`lake env lean $query`; dir=ROOT)
        out = IOBuffer()
        ok = success(pipeline(ignorestatus(cmd); stdout=out, stderr=out))
        output = String(take!(out))
        ok || error("Lean failed:\n" * output)
        decls = Dict{String,Declaration}()
        for line in split(output, '\n')
            startswith(line, "@@ ") || continue
            _, name, mod, a, b, axioms... = split(line)
            bad = setdiff(axioms, AXIOMS)
            isempty(bad) || error("$name depends on the axioms $bad")
            file = replace(mod, "." => "/") * ".lean"
            range = parse(Int, a):parse(Int, b)
            text = join(readlines(joinpath(ROOT, file))[range], "\n")
            decls[name] = Declaration(name, file, range, statement(text))
        end
        missing_names = setdiff(names, keys(decls))
        isempty(missing_names) || error("missing declarations: $missing_names")
        return decls
    end
end

function render(names, decls, ref)
    ds = [decls[n] for n in names]
    links = join(("[`$(d.name)`]($REPO/blob/$ref/$(d.file)#L$(first(d.lines))-L$(last(d.lines)))"
                  for d in ds), ", ")
    code = join((d.text for d in ds), "\n\n")
    indented = join(("    " * l for l in split("```lean\n$code\n```", '\n')), "\n")
    return "Lean: $links\n\n!!! details \"Lean source\"\n$indented\n"
end

# Copy the pages from `src` to `dst` and expand the blocks.
function expand_pages(src, dst)
    rm(dst; force=true, recursive=true)
    cp(src, dst)
    pages = [joinpath(r, f) for (r, _, fs) in walkdir(dst) for f in fs if endswith(f, ".md")]
    names = unique(String.(reduce(vcat, (block_names(read(p, String)) for p in pages); init=String[])))
    decls = load_declarations(names)
    ref = readchomp(Cmd(`git rev-parse HEAD`; dir=ROOT))
    for p in pages
        text = read(p, String)
        chmod(p, 0o644)
        write(p, replace(text, BLOCK => s -> render(block_names(s), decls, ref)))
    end
    return length(names)
end
