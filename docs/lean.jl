# The manual refers to Lean declarations in two ways. A block
#
#     ```lean-decl
#     TensorCategory.IsFusion
#     ```
#
# with one name in each line is replaced by links to the source and the Lean text of the
# declarations. A link [`TensorCategory.IsFusion`](@lean) is replaced by a link to the source. A
# declaration of this repository links to the commit of the build, one of a dependency such as
# Mathlib to the revision in `lake-manifest.json`. The build fails if a declaration does not exist
# or depends on axioms other than the standard ones.

const ROOT = dirname(@__DIR__)
const REPO = "https://github.com/ulthiel/lean-formalizations"
const AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
const BLOCK = r"^```lean-decl\n(.*?)^```$"ms
const LINK = r"\[`([^`]+)`\]\(@lean\)"

struct Declaration
    name::String
    file::String
    lines::UnitRange{Int}
    text::String
    repo::String      # the repository and revision of a dependency, empty for this repository
end

# The directories of the dependencies in `lake-manifest.json`, with their repositories at the
# pinned revisions.
function packages()
    json = read(joinpath(ROOT, "lake-manifest.json"), String)
    field(p, key) = match(Regex("\"$key\":\\s*\"([^\"]*)\""), p)[1]
    return [(joinpath(ROOT, ".lake", "packages", field(p, "name")),
             replace(field(p, "url"), r"\.git$" => "") * "/blob/" * field(p, "rev"))
            for p in (m.match for m in eachmatch(r"\{[^{}]*\}", json))]
end

block_names(text) =
    [strip(l) for m in eachmatch(BLOCK, text) for l in split(m[1], '\n'; keepempty=false)]

link_names(text) = [m[1] for m in eachmatch(LINK, text)]

# The query prints a line with the module, the lines and the axioms of each declaration.
function lean_query(names)
    list = join(("``" * n for n in names), ", ")
    return """
    import Ulthiel
    import Lean
    open Lean in
    #eval show CoreM Unit from do
      let env ← getEnv
      for n in (#[$list] : Array Name) do
        let some r ← findDeclarationRanges? n | throwError "no source for {n}"
        let some i := env.getModuleIdxFor? n | throwError "no module for {n}"
        let m := env.header.moduleNames[i.toNat]!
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
    isempty(names) && return Dict{String,Declaration}()
    mktempdir() do dir
        query = joinpath(dir, "query.lean")
        write(query, lean_query(names))
        cmd = Cmd(`lake env lean $query`; dir=ROOT)
        out = IOBuffer()
        ok = success(pipeline(ignorestatus(cmd); stdout=out, stderr=out))
        output = String(take!(out))
        ok || error("Lean failed:\n" * output)
        decls = Dict{String,Declaration}()
        deps = packages()
        for line in split(output, '\n')
            startswith(line, "@@ ") || continue
            _, name, mod, a, b, axioms... = split(line)
            bad = setdiff(axioms, AXIOMS)
            isempty(bad) || error("$name depends on the axioms $bad")
            file = replace(mod, "." => "/") * ".lean"
            range = parse(Int, a):parse(Int, b)
            i = findfirst(d -> isfile(joinpath(d[1], file)), deps)
            dir, repo = isfile(joinpath(ROOT, file)) || i === nothing ? (ROOT, "") : deps[i]
            text = join(readlines(joinpath(dir, file))[range], "\n")
            decls[name] = Declaration(name, file, range, statement(text), repo)
        end
        missing_names = setdiff(names, keys(decls))
        isempty(missing_names) || error("missing declarations: $missing_names")
        return decls
    end
end

source_link(d::Declaration, ref) =
    "[`$(d.name)`]($(isempty(d.repo) ? "$REPO/blob/$ref" : d.repo)/$(d.file)#L$(first(d.lines))-L$(last(d.lines)))"

function render(names, decls, ref)
    ds = [decls[n] for n in names]
    links = join((source_link(d, ref) for d in ds), ", ")
    code = join((d.text for d in ds), "\n\n")
    indented = join(("    " * l for l in split("```lean\n$code\n```", '\n')), "\n")
    return "Lean: $links\n\n!!! details \"Lean source\"\n$indented\n"
end

# The literature part of the manual has a hand-written page `src/Literature/<key>.md` for each
# source, `<key>` a key of `references.bib`. It has a title, an introduction, a section "Results"
# with one list item for each formalized result,
#
#     * **Corollary 1.16** (formalized): The formula for a unitary reflection in terms of a root.
#       [Manual](../ShephardTodd.md), [`ComplexReflectionGroup.exists_root`](@lean)
#
# and blocks for the corrections to the source and the comments on it:
#
#     ```correction
#     item: Theorem 8.54 (ii)
#     status: formalized
#     attribution: Noted by ...
#
#     The source gives |W(E₇)| = 2 902 040; the correct order is 2 903 040 ...
#     ```
#
# and ```comment``` blocks of the same form, without status. `item` is the numbering in the source
# (optional for a comment on the source as a whole), `status` says whether the correct statement
# is formalized, the optional `attribution` says who found an error or where it is noted, and the
# text after the blank line is the correction (what the source says, the correct statement, and
# why) or the comment. An optional key `sort` (for instance `4.3.1`) orders the notes; by default
# they are ordered by the numbers in `item`. The blocks are collected into the sections
# "Corrections" and "Comments" at the end of the page, each with the anchor `correction-<item>`
# or `comment-<item>` for links from topic pages.
#
# The build checks that every item of the results has a status and a Lean declaration, and that
# every link from a topic page to a correction or comment names an existing anchor. Topic pages
# contain no such blocks.

const ENTRY = r"^```(correction|comment)\n(.*?)^```$"ms
const RESULT_STATUS = ["formalized more generally", "partially formalized",
                       "formalized with correction", "formalized"]
const CORRECTION_STATUS = ["formalized", "not formalized"]

struct Note
    kind::String      # correction or comment
    item::String
    status::String
    sort::Vector{Int}
    body::String
    attribution::String
end

# Items are ordered by their first number ("Theorem 8.54 (ii)" by 8.54), items with a Roman number
# only ("Table II") after all others, by that number, and items without a number last.
function roman(s)
    values = Dict('I' => 1, 'V' => 5, 'X' => 10, 'L' => 50, 'C' => 100)
    n = 0
    for (i, c) in enumerate(s)
        v = values[c]
        n += i < length(s) && values[s[i+1]] > v ? -v : v
    end
    return n
end

function sort_key(item, fields=Dict{String,String}())
    haskey(fields, "sort") && return parse.(Int, split(fields["sort"], '.'))
    m = match(r"\d+(?:\.\d+)*", item)
    m === nothing || return parse.(Int, split(m.match, '.'))
    r = match(r"\b([IVXLC]+)\b", item)
    return r === nothing ? [typemax(Int)] : [typemax(Int) - 1000 + roman(r[1])]
end

function parse_note(kind, text, page)
    head, body = startswith(text, "\n") ? ("", text[2:end]) :
                 occursin("\n\n", text) ? split(text, "\n\n"; limit=2) : (text, "")
    fields = Dict{String,String}()
    for line in split(head, '\n'; keepempty=false)
        m = match(r"^(\w+):\s*(.*)$", line)
        m === nothing && error("$page: malformed line in a $kind block: $line")
        m[1] == "lean" && error("$page: write Lean names in the text as [`Name`](@lean)")
        fields[m[1]] = strip(m[2])
    end
    unknown = setdiff(keys(fields), ("item", "status", "attribution", "sort"))
    isempty(unknown) || error("$page: unknown fields $(collect(unknown)) in a $kind block")
    status = get(fields, "status", "")
    if kind == "correction"
        haskey(fields, "item") || error("$page: correction block without item")
        status in CORRECTION_STATUS || error("$page: a correction needs the status " *
                                             "formalized or not formalized")
    else
        isempty(status) || error("$page: a comment block has no status")
    end
    item = get(fields, "item", "")
    return Note(kind, item, status, sort_key(item, fields), strip(body),
                get(fields, "attribution", ""))
end

# The items of the section "Results": the numbering, the status and its words for each, after
# checking that each has a status and a Lean declaration.
function results(text, page)
    m = match(r"^## Results\n(.*?)(?=^## |\z)"ms, text)
    m === nothing && return Tuple{String,String}[]
    items = Tuple{String,String,String}[]
    for b in split(m[1], r"\n(?=\* )")
        b = strip(b)
        startswith(b, "* ") || continue
        r = match(Regex("^\\* \\*\\*(.+?)\\*\\* \\((" * join(RESULT_STATUS, "|") *
                        ")(?:: (.*?))?\\): "), b)
        r === nothing && error("$page: a result needs the form * **<item>** (<status>): …, " *
                               "with one of the statuses $RESULT_STATUS:\n$b")
        occursin(LINK, b) || error("$page: no Lean declaration for $(r[1])")
        push!(items, (r[1], r[2], something(r[3], "")))
    end
    return items
end

# The numbers and tables named in an item, to match results with their corrections.
numbering(s) = Set(m.match for m in eachmatch(r"\d+(?:\.\d+)*|Table [IVX]+", s))

authors(bib, key) = [DocumenterCitations.tex_to_markdown(a.last) for a in bib.entries[key].authors]

function short_name(bib, key)
    names = authors(bib, key)
    return length(names) > 3 ? join(first.(names)) : join(names, "–")
end

label(bib, key) = "$(short_name(bib, key)) ($(bib.entries[key].date.year))"

indent(text) = join((isempty(l) ? l : "    " * l for l in split(text, '\n')), "\n")

# The anchor of a correction or comment: `correction-lemma-4.5`, `comment-definition-7.13.1`,
# `comment-general`; a second note with the same item gets the suffix `-2`, and so on.
note_anchor(n::Note) = n.kind * "-" *
    (isempty(n.item) ? "general" : strip(replace(lowercase(n.item), r"[^a-z0-9.]+" => "-"), '-'))

# The page of a source with its notes collected at the end, and the anchors of the notes.
function literature_page(text, notes)
    io = IOBuffer()
    print(io, rstrip(replace(text, r"\n*^```(?:correction|comment)\n.*?^```$\n?"ms => "\n")), "\n")
    ids = String[]
    order = n -> (n.sort, n.item)
    for (name, kind) in (("Corrections", "correction"), ("Comments", "comment"))
        ns = filter(n -> n.kind == kind, notes)
        isempty(ns) && continue
        sort!(ns; by=kind == "comment" ? (n -> (!isempty(n.item), order(n))) : order)
        print(io, "\n## $name\n")
        for n in ns
            body = n.body
            isempty(n.attribution) || (body *= "\n\n" * n.attribution)
            n.status == "not formalized" && (body *= "\n\nThe correct statement is not formalized.")
            id = note_anchor(n)
            k = 1
            while id in ids
                id = note_anchor(n) * "-$(k += 1)"
            end
            push!(ids, id)
            title = isempty(n.item) ? "General" : n.item
            print(io, "\n```@raw html\n<a id=\"$id\"></a>\n```\n\n!!! note \"$title\"\n",
                  indent(body), "\n")
        end
    end
    return String(take!(io)), Set(ids)
end

function overview_table(sources, counts, bib)
    io = IOBuffer()
    print(io, "| Source | Results | Corrections | Comments |\n|:--|--:|--:|--:|\n")
    for key in sources
        r, c, m = counts[key]
        print(io, "| [$(label(bib, key))](Literature/$key.md) | $r | $c | $m |\n")
    end
    return String(take!(io))
end

# Render the pages of the sources in `dst/Literature`, check the links to their notes, and fill
# in the overview. Returns the pairs of labels and paths of the pages of the sources.
function expand_literature(dst, bib)
    lit = joinpath(dst, "Literature")
    topics = [relpath(joinpath(r, f), dst) for (r, _, fs) in walkdir(dst) for f in fs
              if endswith(f, ".md") && !startswith(relpath(joinpath(r, f), dst), "Literature/")]
    texts = [p => read(joinpath(dst, p), String) for p in topics]
    for (p, text) in texts
        occursin(r"^```(result|correction|comment)\n"m, text) &&
            error("$p: corrections and comments belong on the page of the source")
    end
    anchors = Dict{String,Set{String}}()
    counts = Dict{String,NTuple{3,Int}}()
    isdir(lit) && for f in readdir(lit)
        endswith(f, ".md") || continue
        key, page = f[1:end-3], "Literature/$f"
        haskey(bib.entries, key) || error("$page: unknown source $key")
        file = joinpath(lit, f)
        text = read(file, String)
        notes = [parse_note(m[1], m[2], page) for m in eachmatch(ENTRY, text)]
        items = results(text, page)
        for (item, status, words) in items
            status == "formalized with correction" || continue
            ns = numbering(item * " " * words)
            any(n -> n.kind == "correction" && !isdisjoint(ns, numbering(n.item)), notes) ||
                @warn "$page: no correction for $item, formalized with correction"
        end
        out, anchors[key] = literature_page(text, notes)
        chmod(file, 0o644)
        write(file, out)
        counts[key] = (length(items), count(n -> n.kind == "correction", notes),
                       count(n -> n.kind == "comment", notes))
    end
    # Links from topic pages to a correction or comment must name an existing anchor.
    for (p, text) in texts,
        m in eachmatch(r"Literature/([^/)#]+)\.md#((?:correction|comment)-[^)]*)\)", text)
        m[2] in get(anchors, m[1], Set{String}()) || error("$p: no $(m[2]) on the page of $(m[1])")
    end
    sources = sort(collect(keys(counts)); by=k -> label(bib, k))
    for (p, _) in texts
        file = joinpath(dst, p)
        text = read(file, String)
        occursin("```literature-overview", text) || continue
        write(file, replace(text, r"^```literature-overview\n```$"m =>
                                  overview_table(sources, counts, bib)))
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

# Copy the pages from `src` to `dst` and expand the blocks and links.
function expand_pages(src, dst, bib)
    rm(dst; force=true, recursive=true)
    cp(src, dst)
    mds() = [joinpath(r, f) for (r, _, fs) in walkdir(dst) for f in fs if endswith(f, ".md")]
    texts = [read(p, String) for p in mds()]
    names = unique(String.(reduce(vcat, (vcat(block_names(t), link_names(t)) for t in texts);
                                  init=String[])))
    decls = load_declarations(names)
    ref = readchomp(Cmd(`git rev-parse HEAD`; dir=ROOT))
    literature = expand_literature(dst, bib)
    for p in mds()
        text = read(p, String)
        chmod(p, 0o644)
        text = inline_leading_math(text)
        text = replace(text, BLOCK => s -> render(block_names(s), decls, ref))
        text = replace(text, LINK => s -> source_link(decls[match(LINK, s)[1]], ref))
        write(p, text)
    end
    return length(decls), literature
end
