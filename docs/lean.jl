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
    import Ulthiel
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

# The manual records what is formalized from a source, and the corrections to it, by blocks
#
#     ```result
#     source: lehrer2009unitary
#     item: Theorem 8.3
#     status: formalized
#
#     Every reflection in a primitive group of rank at least 2 has order 2, 3, 4 or 5.
#     ```
#
# and ```correction blocks of the same form. The key `source` is a key of `references.bib`,
# `item` the numbering in the source, and the text after the blank line a short description,
# respectively the correction: what the source says, the correct statement, and why. An optional
# key `sort` (for instance `4.3.1`) orders the entries of a source; by default they are ordered
# by the first number in `item`.
#
# A block is placed at the theorem on the topic page. A result block is not shown there; a
# correction block is shown as a note. Every source with a formalized result or a correction gets
# a page `Literature/<source>.md`, which lists both and links back to the topic pages. A
# hand-written page `src/Literature/<source>.md` with a title and an introduction is extended by
# these lists. The placeholder block ```literature-overview``` is replaced by a table of all
# sources.

const ENTRY = r"^```(result|correction)\n(.*?)^```$"ms
const RESULT_STATUS = ["formalized", "formalized with correction", "formalized with changes",
                       "partly formalized", "not formalized"]
const CORRECTION_STATUS = ["formalized", "not formalized"]

struct Entry
    kind::String
    source::String
    item::String
    status::String
    sort::Vector{Int}
    body::String
    page::String      # path relative to the source directory
    title::String     # title of the page
    section::String   # heading of the enclosing section
end

function parse_entry(kind, text, page, title, section)
    head, body = occursin("\n\n", text) ? split(text, "\n\n"; limit=2) : (text, "")
    fields = Dict{String,String}()
    for line in split(head, '\n'; keepempty=false)
        m = match(r"^(\w+):\s*(.*)$", line)
        m === nothing && error("$page: malformed line in a $kind block: $line")
        fields[m[1]] = strip(m[2])
    end
    for key in ("source", "item", "status")
        haskey(fields, key) || error("$page: $kind block without $key")
    end
    allowed = kind == "result" ? RESULT_STATUS : CORRECTION_STATUS
    fields["status"] in allowed || error("$page: unknown status \"$(fields["status"])\"")
    numbers = haskey(fields, "sort") ? fields["sort"] :
              something(match(r"\d+(?:\.\d+)*", fields["item"]), (match = "0",)).match
    sort = parse.(Int, split(numbers, '.'))
    return Entry(kind, fields["source"], fields["item"], fields["status"], sort, strip(body),
                 page, title, section)
end

# The entries of a page, in order, with the title of the page and the enclosing section.
function page_entries(text, page)
    entries = Entry[]
    title = section = ""
    pos = 1
    for m in eachmatch(ENTRY, text)
        for line in split(text[pos:prevind(text, m.offset)], '\n')
            h = match(r"^(#+)\s+(.*?)\s*$", line)
            h === nothing && continue
            length(h[1]) == 1 ? (title = section = h[2]) : (section = h[2])
        end
        pos = m.offset + ncodeunits(m.match)
        push!(entries, parse_entry(m[1], m[2], page, title, section))
    end
    return entries
end

authors(bib, key) = [DocumenterCitations.tex_to_markdown(a.last) for a in bib.entries[key].authors]

function short_name(bib, key)
    names = authors(bib, key)
    return length(names) > 3 ? join(first.(names)) : join(names, "–")
end

label(bib, key) = "$(short_name(bib, key)) ($(bib.entries[key].date.year))"

# Documenter writes a backslash of inline math in a heading as two backslashes in the anchor.
slug(heading) = replace(Documenter.slugify(heading), "\\" => "%5C%5C")

anchor(e::Entry) = e.page * (e.section == e.title ? "" : "#" * slug(e.section))

# A relative link target written on the page `from`, rewritten for the page `to`.
function retarget(target, from, to)
    occursin(r"^(\w+:|@)", target) && return target
    path, frag = occursin('#', target) ? split(target, '#'; limit=2) : (target, "")
    file = isempty(path) ? from : normpath(joinpath(dirname(from), path))
    new = relpath(file, isempty(dirname(to)) ? "." : dirname(to))
    return new * (isempty(frag) ? "" : "#" * frag)
end

relink(text, from, to) =
    replace(text, r"\]\(([^)\s]+)\)" => s -> "](" * retarget(s[3:end-1], from, to) * ")")

indent(text) = join((isempty(l) ? l : "    " * l for l in split(text, '\n')), "\n")

function render_correction(e::Entry, bib)
    note = e.status == "not formalized" ? "\n\nThe correct statement is not formalized." : ""
    return "!!! note \"Correction to $(short_name(bib, e.source)), $(e.item)\"\n" *
           indent(e.body * note) * "\n"
end

function literature_page(key, entries, bib, intro)
    page = "Literature/$key.md"
    link(e) = "[$(e.title)$(e.section == e.title ? "" : ": " * e.section)]($(retarget(anchor(e), "", page)))"
    order = e -> (e.sort, e.item)
    results = sort(filter(e -> e.kind == "result", entries); by=order)
    corrections = sort(filter(e -> e.kind == "correction", entries); by=order)
    io = IOBuffer()
    if intro === nothing
        title = replace(DocumenterCitations.tex_to_markdown(bib.entries[key].title), r"[{}]" => "")
        print(io, "# $title\n\nThis page lists the results of [$key](@citet) that are formalized and ",
              "the corrections to it.\n")
    else
        print(io, rstrip(intro), "\n")
    end
    if !isempty(results)
        print(io, "\n## Results\n\n")
        for e in results
            body = join(split(e.body, '\n'), "\n  ")
            print(io, "* **$(e.item)** ($(e.status)). ", relink(body, e.page, page), " (", link(e), ")\n")
        end
    end
    if !isempty(corrections)
        print(io, "\n## Corrections\n")
        for e in corrections
            note = e.status == "not formalized" ? " The correct statement is not formalized." : ""
            print(io, "\n!!! note \"$(e.item)\"\n",
                  indent(relink(e.body, e.page, page) * note * "\n\n" * link(e)), "\n")
        end
    end
    return String(take!(io))
end

function overview_table(sources, bylabel, bib)
    io = IOBuffer()
    print(io, "| Source | Formalized | Not formalized | Corrections |\n|:--|--:|--:|--:|\n")
    for key in sources
        es = bylabel[key]
        n(f) = count(f, es)
        print(io, "| [$(label(bib, key))](Literature/$key.md) | ",
              n(e -> e.kind == "result" && e.status != "not formalized"), " | ",
              n(e -> e.kind == "result" && e.status == "not formalized"), " | ",
              n(e -> e.kind == "correction"), " |\n")
    end
    return String(take!(io))
end

# Collect the result and correction blocks of the pages in `dst`, render them, and write the pages
# of the sources. Returns the pairs of labels and paths of the pages of the sources.
function expand_literature(dst, bib)
    lit = joinpath(dst, "Literature")
    pages = [relpath(joinpath(r, f), dst) for (r, _, fs) in walkdir(dst) for f in fs
             if endswith(f, ".md") && !startswith(relpath(joinpath(r, f), dst), "Literature/")]
    entries = Entry[]
    for p in pages
        file = joinpath(dst, p)
        text = read(file, String)
        es = page_entries(text, p)
        append!(entries, es)
        rendered = Iterators.Stateful(es)
        chmod(file, 0o644)
        write(file, replace(text, ENTRY => function (_)
            e = popfirst!(rendered)
            e.kind == "result" ? "" : render_correction(e, bib)
        end))
    end
    for e in entries
        haskey(bib.entries, e.source) || error("$(e.page): unknown source $(e.source)")
        if e.kind == "result" && e.status == "formalized with correction"
            any(c -> c.kind == "correction" && c.source == e.source && c.item == e.item, entries) ||
                error("$(e.page): no correction to $(e.source), $(e.item)")
        end
    end
    bysource = Dict{String,Vector{Entry}}()
    for e in entries
        push!(get!(bysource, e.source, Entry[]), e)
    end
    sources = sort([k for (k, es) in bysource
                    if any(e -> e.kind == "correction" || e.status != "not formalized", es)];
                   by=k -> label(bib, k))
    mkpath(lit)
    for key in sources
        file = joinpath(lit, "$key.md")
        intro = isfile(file) ? read(file, String) : nothing
        isfile(file) && chmod(file, 0o644)
        write(file, literature_page(key, bysource[key], bib, intro))
    end
    for p in pages
        file = joinpath(dst, p)
        text = read(file, String)
        occursin("```literature-overview", text) || continue
        write(file, replace(text, r"^```literature-overview\n```$"m =>
                                  overview_table(sources, bysource, bib)))
    end
    return [label(bib, k) => "Literature/$k.md" for k in sources]
end

# Julia's Markdown parser turns inline math `$x$` at the start of a paragraph or a list item into
# displayed math. There it is written as ``x``, which is inline math as well.
function inline_leading_math(text)
    out = IOBuffer()
    fence = false
    prev = ""
    pending = false          # inside math opened at the start of a paragraph
    for l in split(text, '\n')
        line = String(l)
        if !pending && startswith(lstrip(line), "```")
            fence = !fence
        elseif pending
            k = findfirst('$', line)
            if k !== nothing
                line = line[1:prevind(line, k)] * "``" * line[nextind(line, k):end]
                pending = false
            end
        elseif !fence
            m = match(r"^(\s*(?:(?:\d+\.|[-*])\s+)?)\$(?!\$)(.*)$", line)
            if m !== nothing && (isempty(strip(prev)) || !isempty(strip(m[1])))
                rest = m[2]
                k = findfirst('$', rest)
                if k === nothing
                    pending = true
                else
                    rest = rest[1:prevind(rest, k)] * "``" * rest[nextind(rest, k):end]
                end
                line = m[1] * "``" * rest
            end
        end
        println(out, line)
        prev = line
    end
    return String(take!(out))[1:end-1]
end

# Copy the pages from `src` to `dst` and expand the blocks.
function expand_pages(src, dst, bib)
    rm(dst; force=true, recursive=true)
    cp(src, dst)
    literature = expand_literature(dst, bib)
    pages = [joinpath(r, f) for (r, _, fs) in walkdir(dst) for f in fs if endswith(f, ".md")]
    names = unique(String.(reduce(vcat, (block_names(read(p, String)) for p in pages); init=String[])))
    decls = load_declarations(names)
    ref = readchomp(Cmd(`git rev-parse HEAD`; dir=ROOT))
    for p in pages
        text = read(p, String)
        chmod(p, 0o644)
        text = inline_leading_math(text)
        write(p, replace(text, BLOCK => s -> render(block_names(s), decls, ref)))
    end
    return length(names), literature
end
