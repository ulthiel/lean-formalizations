using Documenter, DocumenterCitations

include("lean.jl")

bib = CitationBibliography(joinpath(@__DIR__, "src", "references.bib"); style=:authoryear)

n, literature = expand_pages(joinpath(@__DIR__, "src"), joinpath(@__DIR__, "generated"), bib)
@info "Checked $n Lean declarations."

# The start page of the manual is the README.
readme = read(joinpath(ROOT, "README.md"), String)
write(joinpath(@__DIR__, "generated", "index.md"),
      replace(readme, "](LICENSE)" => "]($REPO/blob/master/LICENSE)"))

makedocs(
    root = @__DIR__,
    source = "generated",
    plugins = [bib],
    sitename = "Lean formalizations",
    authors = "Ulrich Thiel",
    remotes = nothing,
    warnonly = false,
    format = Documenter.HTML(
        sidebar_sitename = false,
        collapselevel = 1,
        edit_link = nothing,
        assets = ["assets/logo.css"],
        repolink = REPO,
        prettyurls = !("local" in ARGS),
        size_threshold = 300 * 2^10,
        footer = nothing,
        inventory_version = "",
        mathengine = MathJax3(Dict(
            :tex => Dict(
                "inlineMath" => [["\$", "\$"], ["\\(", "\\)"]],
                "tags" => "all",
                "packages" => ["base", "ams", "autoload"],
            ),
        )),
    ),
    pages = [
        "Home" => "index.md",
        "Tensor categories" => [
            "Conventions" => "TensorCategory/Conventions.md",
            "Duals" => "TensorCategory/Duals.md",
            "Fusion categories" => "TensorCategory/Fusion.md",
            "The Grothendieck ring" => "TensorCategory/GrothendieckRing.md",
            "Frobenius–Perron dimension" => "TensorCategory/FPdim.md",
            "Pivotal and spherical categories" => "TensorCategory/Pivotal.md",
            "Ribbon categories" => "TensorCategory/Ribbon.md",
            "Braid group actions" => "TensorCategory/BraidGroup.md",
            "Unitary categories" => "TensorCategory/Unitary.md",
            "The center" => "TensorCategory/Center.md",
            "Scalar extension" => "TensorCategory/ScalarExtension.md",
            "Skeletal data" => "TensorCategory/Skeletal.md",
            "Modular categories" => "TensorCategory/Modular.md",
        ],
        "Various topics" => [
            "The Shephard–Todd classification" => "ShephardTodd.md",
            "The Cohen classification" => "CohenClassification.md",
        ],
        "Literature" => ["Overview" => "Literature.md", literature...],
        "References" => "References.md",
    ],
)
