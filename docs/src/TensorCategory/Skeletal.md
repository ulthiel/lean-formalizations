# Skeletal data

Let $K$ be a field and let $\mathcal C$ be a $K$-linear abelian monoidal category with bilinear
tensor product. If $\mathcal C$ is split semisimple (see [Fusion categories](Fusion.md)) with
simple unit and finitely many simple objects, it is described by linear algebra
[tambara1998tensor; Section 2](@cite): by the multiplicities of the simple objects in tensor
products of simple objects, and by the matrices of the associativity constraint in bases of the
morphism spaces between them. The Julia package TensorCategories.jl stores fusion categories by
such data. This page defines the data, shows that the data of a category satisfy the pentagon
equation and are unique up to a change of bases, and shows that a category is monoidally
equivalent to the category built from its data. Two such categories are therefore monoidally
equivalent if and only if their data agree up to a renaming of the labels and a change of bases.
[Rigidity, pivotal structures and braidings](SkeletalStructures.md) describes these structures by
the data, and the last section of this page turns both into finite checks. Twists and
modular data are not treated.

## The data

Let $I$ be a finite set of labels with a unit label $1$, and let $N_{ab}^c\in\mathbb N$ for
$a,b,c\in I$. For $a,b,c,d\in I$, a *left path* is a triple $(e,\alpha,\beta)$ with $e\in I$,
$\alpha\in\{1,\dots,N_{ab}^e\}$ and $\beta\in\{1,\dots,N_{ec}^d\}$, and a *right path* is a triple
$(f,\mu,\nu)$ with $\mu\in\{1,\dots,N_{bc}^f\}$ and $\nu\in\{1,\dots,N_{af}^d\}$. *Skeletal data*
consist of the unit label, the numbers $N_{ab}^c$ and for all $a,b,c,d$ an F-matrix
$F^{abc}_d$ with rows indexed by left paths and columns indexed by right paths. We index them as
[bonderson2007nonabelian; Eq. (2.6)](@citet).

The data satisfy the *pentagon equation* if

```math
\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]\,F^{abl}_e[(f,\alpha,\delta),(k,\mu,\kappa)]
=\sum_{h,\psi,\sigma,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]\,
F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\kappa)]\,F^{bcd}_k[(h,\psi,\rho),(l,\nu,\mu)]
```

for all labels and indices for which both sides are defined. They are *normalized at the unit* if
$N_{1b}^c=N_{b1}^c=\delta_{bc}$ and $F^{abc}_d$ is the identity matrix whenever $a$, $b$ or $c$ is
the unit label [bonderson2007nonabelian; pp. 13, 15](@cite). A *gauge transformation* is a family of
invertible matrices $u^{ab}_c\in\mathrm{GL}_{N_{ab}^c}(K)$; it acts on the F-matrices by

```math
F^{abc}_d[(e,\alpha,\beta),(f,\mu,\nu)]\mapsto\sum_{\alpha',\beta',\mu',\nu'}
(u^{af}_d)^{-1}_{\nu\nu'}(u^{bc}_f)^{-1}_{\mu\mu'}\,(u^{ab}_e)_{\alpha'\alpha}(u^{ec}_d)_{\beta'\beta}\,
F^{abc}_d[(e,\alpha',\beta'),(f,\mu',\nu')].
```

Skeletal data that differ by a gauge transformation are *gauge equivalent*. A bijection
$\sigma\colon I'\to I$ turns skeletal data on $I$ into skeletal data on $I'$ with unit label
$\sigma^{-1}(1)$, multiplicities $N_{\sigma(a)\sigma(b)}^{\sigma(c)}$ and F-matrices
$F^{\sigma(a)\sigma(b)\sigma(c)}_{\sigma(d)}$. Skeletal data $D$ on $I$ and $D'$ on $I'$ are
*equivalent* if $D'$ is gauge equivalent to $D$ relabeled by some bijection $I'\to I$.

```lean-decl
TensorCategory.SkeletalData
TensorCategory.SkeletalData.Pentagon
TensorCategory.SkeletalData.UnitNormalized
TensorCategory.SkeletalData.GaugeEquivalent
TensorCategory.SkeletalData.Equivalent
```

```correction
source: bonderson2007nonabelian
item: Eq. (2.9)
status: formalized

The pentagon equation (2.9) is stated as
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\delta,\nu)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\sigma,\psi)]F^{ahd}_e[(g,\sigma,\gamma),(k,\lambda,\rho)]
F^{bcd}_k[(h,\psi,\rho),(l,\mu,\nu)]$. With the indexing of Eq. (2.6), $\delta$ is then both a
vertex $c\otimes d\to l$ and a vertex $f\otimes l\to e$, and similarly $\lambda$, $\mu$, $\nu$,
$\sigma$, $\psi$ and $\rho$ get two different types. The correct equation is
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\mu)]
F^{bcd}_k[(h,\psi,\rho),(l,\nu,\lambda)]$, with $\nu\colon c\otimes d\to l$,
$\delta\colon f\otimes l\to e$, $\lambda\colon b\otimes l\to k$, $\mu\colon a\otimes k\to e$,
$\psi\colon b\otimes c\to h$, $\sigma\colon a\otimes h\to g$ and $\rho\colon h\otimes d\to k$.
It is the equation that the F-matrices of a fusion basis satisfy.
```

## Fusion bases

A *fusion basis* consists of objects $X_i$, $i\in I$, with $\operatorname{End}(X_i)=K$ and
$\operatorname{Hom}(X_i,X_j)=0$ for $i\ne j$, and of morphisms
$s^{ab}_{c,\mu}\colon X_c\to X_a\otimes X_b$ and $p^{ab}_{c,\mu}\colon X_a\otimes X_b\to X_c$ for
$\mu=1,\dots,N_{ab}^c$ with $p_\nu s_\mu=\delta_{\mu\nu}$ and
$\sum_{c,\mu}s^{ab}_{c,\mu}p^{ab}_{c,\mu}=1_{X_a\otimes X_b}$ [tambara1998tensor; Section 2](@cite).
Then $N_{ab}^c=\dim\operatorname{Hom}(X_c,X_a\otimes X_b)$. The left paths give the morphisms
$(s_\alpha\otimes1)s_\beta\colon X_d\to(X_a\otimes X_b)\otimes X_c$ and the right paths the morphisms
$(1\otimes s_\mu)s_\nu\colon X_d\to X_a\otimes(X_b\otimes X_c)$, and the F-matrix is defined by

```math
\alpha_{X_a,X_b,X_c}(s_\alpha\otimes1)s_\beta
=\sum_{f,\mu,\nu}F^{abc}_d[(e,\alpha,\beta),(f,\mu,\nu)]\,(1\otimes s_\mu)s_\nu.
```

```result
source: bonderson2007nonabelian
item: Eq. (2.9)
status: formalized with correction
lean: TensorCategory.FusionBasis.data_pentagon

The F-matrices of a fusion basis satisfy the pentagon equation.
```

```result
source: bonderson2007nonabelian
item: p. 15, footnote 2
status: formalized
lean: TensorCategory.FusionBasis.normalize_isNormalized
lean: TensorCategory.FusionBasis.IsNormalized.data_unitNormalized

The F-matrices can be made trivial whenever one of $a$, $b$, $c$ is the unit by a gauge choice.
```

**Theorem.** Let $B$ be a fusion basis.

1. The F-matrices of $B$ satisfy the pentagon equation and are invertible.
2. If $B'$ is a fusion basis on objects $Y_i\cong X_i$, then the F-matrices of $B$ and $B'$ differ
   by a gauge transformation. Conversely, every gauge transformation of the F-matrices of $B$ is
   realized by a change of the morphisms $s_\mu$, $p_\mu$.
3. Let $\varepsilon\colon X_1\to\mathbf 1$ be an isomorphism. Rescaling the $s_\mu$ and $p_\mu$
   gives a fusion basis with $s^{1b}_b=(\varepsilon^{-1}\otimes1)\lambda_{X_b}^{-1}$ and
   $s^{a1}_a=(1\otimes\varepsilon^{-1})\rho_{X_a}^{-1}$, and the F-matrices of such a basis are
   normalized at the unit.

```lean-decl
TensorCategory.FusionBasis
TensorCategory.FusionBasis.Fmat
TensorCategory.FusionBasis.data_pentagon
TensorCategory.FusionBasis.data_FInvertible
TensorCategory.FusionBasis.gaugeEquivalent_of_iso
TensorCategory.FusionBasis.data_gauge
TensorCategory.FusionBasis.normalize_isNormalized
```

The pentagon equation is the pentagon axiom of $\mathcal C$ applied to the morphism
$((s_\alpha\otimes1)s_\beta\otimes1)s_\gamma$ and expanded in the basis
$(1\otimes(1\otimes s_\nu)s_\mu)s_\kappa$: the two sides of the axiom give the two sides of the
equation, after inserting $\sum s_\mu p_\mu=1$ between the associativity constraints and removing
the terms that factor through $\operatorname{Hom}(X_i,X_j)=0$. The inverse of $F^{abc}_d$ is the
matrix of $\alpha^{-1}$ in the same bases. For 2, the matrix $u^{ab}_c$ with entries
$p'_\nu s_\mu$ changes one basis into the other. For 3, $\operatorname{Hom}(X_b,X_1\otimes X_b)$
is one-dimensional, so $s^{1b}_b$ is a nonzero multiple of the unit constraint; the F-matrices with
a unit index reduce to the triangle axiom.

## Split semisimple categories

**Theorem.** Let $\mathcal C$ be split semisimple with simple unit and finitely many isomorphism
classes of simple objects. Representatives $X_i$ of these classes, with $X_1\cong\mathbf 1$, carry a
fusion basis normalized at the unit. Its skeletal data satisfy the pentagon equation, have
invertible F-matrices and are normalized at the unit, and up to gauge transformations they do not
depend on the choices.

```lean-decl
TensorCategory.FusionBasis.ofSimpleClasses
TensorCategory.skeletalData
TensorCategory.skeletalData_spec
```

The morphisms $s_\mu$ and $p_\mu$ are the inclusions and projections of a decomposition of
$X_a\otimes X_b$ into simple objects.

## The category of skeletal data

Let the skeletal data satisfy the pentagon equation, have invertible F-matrices and be normalized
at the unit. Their category has as objects the families $V=(V_c)_{c\in I}$ of finite sets; $V$
stands for $\bigoplus_cK^{V_c}\otimes X_c$. A morphism $V\to W$ is a family of matrices
$f_c\in K^{W_c\times V_c}$, and composition is the product of matrices. The tensor product is

```math
(V\otimes W)_c=\coprod_{a,b\in I}V_a\times W_b\times\{1,\dots,N_{ab}^c\},
```

and $(f\otimes g)_c$ is block diagonal with the blocks $f_a\otimes g_b\otimes1$. The indices of
$(U\otimes V)\otimes W$ at $d$ are the tuples of labels $a,b,c$, elements of $U_a\times V_b\times W_c$
and a left path, those of $U\otimes(V\otimes W)$ the same with a right path. In these indices the
associativity constraint has the matrix $1\otimes(F^{abc}_d)^{\mathsf T}$, that is, it maps the left
path $u$ to $\sum_vF^{abc}_d[u,v]\,v$. The unit object has one index at the unit label, and the
unit constraints are the identifications of the indices given by $N_{1b}^c=N_{b1}^c=\delta_{bc}$.

**Theorem.** This is a $K$-linear monoidal category with bilinear tensor product.

```lean-decl
TensorCategory.SkeletalData.IsMonoidal
TensorCategory.SkeletalData.Cat
TensorCategory.SkeletalData.Cat.instMonoidalCategory
TensorCategory.SkeletalData.Cat.instMonoidalLinear
```

The axioms are identities of matrices. Functoriality of the tensor product is that of Kronecker
products. For the pentagon axiom, the indices of the five bracketings of $W\otimes X\otimes Y\otimes Z$
are brought into a common normal form: labels $a,b,c,d$, elements of
$W_a\times X_b\times Y_c\times Z_d$, and a path through a tree with four leaves. In this form the
five morphisms of the axiom are $1\otimes M_i$ with matrices $M_i$ made from F-matrices, and the
entries of $M_3M_2M_1$ and $M_5M_4$ are the two sides of the pentagon equation. The triangle axiom
holds because $F^{a1c}_d$ is trivial.

## The equivalence

Let $\mathcal C$ be as in the theorem on split semisimple categories, and let $D$ be the skeletal
data of the fusion basis normalized at the unit. The functor $\Phi$ from the category of $D$ to
$\mathcal C$ sends $V$ to the biproduct $\bigoplus_c X_c^{\oplus V_c}$ and a family of matrices to
the morphism with these entries. The tensor structure
$\Phi(V)\otimes\Phi(W)\to\Phi(V\otimes W)$ maps the summand $X_a\otimes X_b$ indexed by
$(v,w)\in V_a\times W_b$ to the summands $X_c$ indexed by $(v,w,\mu)$ by the projections $p_\mu$;
its inverse is given by the inclusions $s_\mu$.

```result
source: tambara1998tensor
item: Section 2
status: formalized with changes
lean: TensorCategory.skeletalData_spec
lean: TensorCategory.SkeletalData.Cat.instMonoidalCategory
lean: TensorCategory.skeletalFunctor
lean: TensorCategory.skeletalFunctor_monoidal
lean: TensorCategory.skeletalFunctor_linear
lean: TensorCategory.skeletalFunctor_isEquivalence
lean: TensorCategory.skeletalEquivalence

A split semisimple tensor category gives triangular spaces with tetrahedral transformations
satisfying the pentagon equation; such data define a monoidal category, and the category is
monoidally equivalent to the one built from its data.
```

**Theorem.** $\Phi$ is a $K$-linear monoidal equivalence.

```lean-decl
TensorCategory.skeletalFunctor_monoidal
TensorCategory.skeletalFunctor_linear
TensorCategory.skeletalEquivalence
```

$\Phi$ is fully faithful because $\operatorname{End}(X_c)=K$ and $\operatorname{Hom}(X_c,X_d)=0$
for $c\neq d$, and essentially surjective because every object is a finite direct sum of the
$X_c$. A morphism out of $(X_a\otimes X_b)\otimes X_c$ is determined by its composites with the
left trees $X_d\to(X_a\otimes X_b)\otimes X_c$. On these, both sides of the coherence of the tensor
structure with the associativity constraints reduce to the entries of the F-matrices, and the
coherence with the unit constraints is the normalization at the unit.

More generally, the functor and its monoidal structure exist for every fusion basis normalized at
the unit. The functor is fully faithful, and it is an equivalence if every simple object of
$\mathcal C$ is isomorphic to some $X_i$.

```lean-decl
TensorCategory.FusionBasis.functor
TensorCategory.FusionBasis.coreMonoidal
TensorCategory.FusionBasis.functor_isEquivalence
```

!!! note "Comparison with Tambara and Yamagami"
    Tambara and Yamagami work with the spaces $\operatorname{Hom}(X_a\otimes X_b,X_c)$ and the
    linear maps between them induced by the associativity constraint, without choosing bases, and
    they also record the unit constraints. Here the unit constraints are fixed by the normalization
    at the unit. The objects of their category are families of finite-dimensional vector spaces
    [tambara1998tensor; pp. 696–697](@cite); here they are families of finite sets, that is, of
    vector spaces with a basis.

## Classification

**Theorem.**

1. If skeletal data $D$ and $D'$ as in the theorem on the category of skeletal data are equivalent,
   then their categories are equivalent by a $K$-linear monoidal equivalence.
2. Two categories $\mathcal C$ and $\mathcal C'$ as in the theorem on split semisimple categories
   are equivalent by a $K$-linear monoidal equivalence if and only if their skeletal data are
   equivalent.

```lean-decl
TensorCategory.SkeletalData.Cat.exists_monoidal_equivalence
TensorCategory.nonempty_monoidal_equivalence_iff
```

For 1, let $\delta_c$ be the object of the category of $D$ with one index at $c$ and none
elsewhere. The indices of $\delta_a\otimes\delta_b$ at $c$ give a fusion basis on the $\delta_c$,
normalized at the unit, whose skeletal data are $D$. Relabeling it and changing it by the gauge
transformation that turns the relabeled data into $D'$ gives a fusion basis with data $D'$, again
normalized at the unit: a gauge transformation between data normalized at the unit is the same
scalar on all the spaces $\operatorname{Hom}(X_b,X_1\otimes X_b)$ and
$\operatorname{Hom}(X_a,X_a\otimes X_1)$. Its functor is a monoidal equivalence from the category
of $D'$ to that of $D$.

For 2, a fully faithful $K$-linear monoidal functor maps a fusion basis to a fusion basis with the
same F-matrices. An equivalence $\mathcal C\to\mathcal C'$ maps the representatives of the simple
objects of $\mathcal C$ to objects isomorphic to the representatives of $\mathcal C'$, so the
skeletal data are equivalent by part 2 of the theorem on fusion bases. The converse is 1 combined
with the equivalence $\Phi$.

## Checking skeletal data

TensorCategories.jl stores pivotal structures and braidings by P-symbols and R-symbols. The
theorems of this page and of [Rigidity, pivotal structures and braidings](SkeletalStructures.md)
reduce the correctness of its output to finite computations with the data; TensorCategories.jl
implements these checks as `certify`. There are two checks.

**Skeletal data.** If skeletal data satisfy the pentagon equation, have invertible F-matrices, are
normalized at the unit and are rigid, their category is a fusion category. Nonzero P-symbols that
satisfy the pivotal equations for all entries are those of exactly one pivotal structure, and
R-symbols defining a braiding give a braiding.

**A skeleton of a category.** Let $\mathcal C$ be semisimple with finitely many simple objects, let
$X_i$ be objects with scalar endomorphisms and $\operatorname{Hom}(X_i,X_j)=0$ for $i\neq j$, such
that every simple object is isomorphic to some $X_i$, and let $s_\mu$, $p_\mu$ be a fusion basis on
the $X_i$ normalized at the unit. If its F-matrices are the F-matrices of skeletal data $D$, the
functor of the basis is a monoidal equivalence from the category of $D$ to $\mathcal C$. If
$\mathcal C$ is braided and the R-symbols of the basis are the R-symbols of $D$, the equivalence is
braided. If $\mathcal C$ is rigid, the data $D$ are rigid, because the equivalence pulls back the
duals of $\mathcal C$. If $\mathcal C$ is moreover pivotal, the P-symbols of its pivotal structure
in this basis are $p_a=\varphi_a\dim X_a$. If the category of $D$ carries the pivotal structure with
these P-symbols, the equivalence preserves left traces and is a pivotal functor (see
[Pivotal functors](@ref)).

The trace of an endomorphism $f$ is the sum of its diagonal entries $f_c[v,v]$ weighted by
$\dim X_c$, on both sides, and $\dim X_c=p_c/\varphi_c$ on both sides because the two bases have the
same F-matrices. So the equivalence preserves traces, in particular the dimensions of the simple
objects, which are nonzero. The dimension criterion for pivotal functors applies.

```lean-decl
TensorCategory.SkeletalData.Cat.isFusion
TensorCategory.SkeletalData.Cat.pivotalEquiv
TensorCategory.SkeletalData.Cat.braided
TensorCategory.FusionBasis.functor_isEquivalence
TensorCategory.FusionBasis.monoidal
TensorCategory.FusionBasis.functorBraided
TensorCategory.FusionBasis.isRigid_of_isNormalized
TensorCategory.FusionBasis.leftTrace_functor_map
TensorCategory.FusionBasis.functor_isPivotalFunctor
```
