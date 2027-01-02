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
            "Basics" => [
                "Conventions" => "TensorCategory/Conventions.md",
                "Duals" => "TensorCategory/Duals.md",
                "Fusion categories" => "TensorCategory/Fusion.md",
                "The Grothendieck ring" => "TensorCategory/GrothendieckRing.md",
                "Frobenius–Perron dimension" => "TensorCategory/FPdim.md",
            ],
            "Additional structure" => [
                "Pivotal and spherical categories" => "TensorCategory/Pivotal.md",
                "Ribbon categories" => "TensorCategory/Ribbon.md",
                "Braid group actions" => "TensorCategory/BraidGroup.md",
                "Unitary categories" => "TensorCategory/Unitary.md",
            ],
            "The Drinfeld center" => [
                "The center" => "TensorCategory/Center.md",
                "Semisimplicity" => "TensorCategory/CenterSemisimple.md",
                "The induction functor" => "TensorCategory/CenterInduction.md",
                "Computing the simple objects" => "TensorCategory/CenterSimples.md",
                "The dimension of the center" => "TensorCategory/CenterDimension.md",
                "The unitary center" => "TensorCategory/CenterUnitary.md",
            ],
            "Modular categories" => [
                "Modular categories" => "TensorCategory/Modular.md",
                "Modularity of centers" => "TensorCategory/ModularCenter.md",
            ],
            "Scalar extension" => "TensorCategory/ScalarExtension.md",
            "Braiding universality" => "TensorCategory/BraidingUniversality.md",
            "Skeletal data" => [
                "Skeletal data" => "TensorCategory/Skeletal.md",
                "Rigidity, pivotal structures and braidings" => "TensorCategory/SkeletalStructures.md",
            ],
        ],
        "Reflection groups" => [
            "Finite primitive unitary groups" => "PrimitiveUnitaryGroups.md",
            "Complex reflection groups" => [
                "The Shephard–Todd classification" => [
                    "The Shephard–Todd classification" => "ShephardTodd.md",
                    "Primitive groups of rank two" => "ShephardToddRankTwo.md",
                    "Line systems" => "ShephardToddLineSystems.md",
                    "Primitive groups of rank at least three" => "ShephardToddHigherRank.md",
                ],
                "Invariants of finite reflection groups" => "InvariantTheory.md",
                "Reflection representations" => "ReflectionRepresentations.md",
                "Fields and rings of definition" => [
                    "Fields and rings of definition" => "FieldOfDefinition.md",
                    "Unitary models" => "FieldOfDefinitionUnitary.md",
                    "Fields of definition of the primitive groups" => "FieldOfDefinitionPrimitive.md",
                ],
            ],
            "Symplectic reflection groups" => [
                "The Cohen classification" => [
                    "The Cohen classification" => "CohenClassification.md",
                    "Imprimitive groups" => "CohenImprimitive.md",
                    "Primitive groups" => "CohenPrimitive.md",
                ],
                "Symplectic reflection representations" => "SymplecticReflectionRepresentations.md",
                "Fields of definition and quaternion algebras" => [
                    "Fields of definition and quaternion algebras" => "SymplecticFieldOfDefinition.md",
                    "The quaternion algebras of the groups" => "SymplecticQuaternionAlgebras.md",
                    "Realization over maximal orders" => "SymplecticMaximalOrders.md",
                    "Realization over rings of integers" => "SymplecticRingsOfIntegers.md",
                ],
            ],
        ],
        "Literature" => ["Overview" => "Literature.md", literature...],
        "Books" => "Books.md",
        "References" => "References.md",
    ],
)

# The PDFs of the books, built by the workflow into docs/books-pdf, go next to the manual.
books = joinpath(@__DIR__, "books-pdf")
isdir(books) && cp(books, joinpath(@__DIR__, "build", "books"))

# Versioned manual on the branch gh-pages: dev from master, stable from the latest release tag.
# The runs for master and for a release tag start together, and the push of the later one is
# rejected; deploydocs clones gh-pages anew on each attempt, so a second attempt succeeds.
if !("local" in ARGS)
    for attempt in 1:3
        try
            deploydocs(repo = "github.com/ulthiel/lean-formalizations.git", devbranch = "master")
            break
        catch
            attempt == 3 && rethrow()
            sleep(30)
        end
    end
end
