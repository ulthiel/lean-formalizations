using Documenter, DocumenterCitations

include("lean.jl")

n = expand_pages(joinpath(@__DIR__, "src"), joinpath(@__DIR__, "generated"))
@info "Checked $n Lean declarations."

bib = CitationBibliography(joinpath(@__DIR__, "src", "references.bib"); style=:authoryear)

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
            "Unitary categories" => "TensorCategory/Unitary.md",
            "The center" => "TensorCategory/Center.md",
            "Scalar extension" => "TensorCategory/ScalarExtension.md",
            "Modular categories" => "TensorCategory/Modular.md",
        ],
        "Various topics" => [
            "The Shephard–Todd classification" => "ShephardTodd.md",
        ],
        "Papers" => [
            "Computing the center" => "Papers/CenterComputation.md",
        ],
        "TensorCategories.jl" => [
            "The center" => "TensorCategoriesJl/Center.md",
        ],
        "References" => "References.md",
    ],
)
