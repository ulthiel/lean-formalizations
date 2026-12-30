# Skeletal data

A split semisimple monoidal category with simple unit and finitely many simple objects is described
by linear algebra: by the multiplicities of the simple objects in tensor products of simple
objects, and by the matrices of the associativity constraint in bases of the morphism spaces
between them [tambara1998tensor; Section 2](@cite). TensorCategories.jl stores fusion categories by
such data. This page defines the data, shows that the data of a category satisfy the pentagon
equation and are unique up to a change of bases, and that a category is monoidally equivalent to
the category built from its data, following [tambara1998tensor; Section 2](@cite) with the
indexing of [bonderson2007nonabelian](@citet). Two such categories are therefore monoidally
equivalent if and only if their data agree up to a renaming of the labels and a change of bases.
The subpage [Rigidity, pivotal structures and braidings](SkeletalStructures.md) describes these
structures by the data and turns the results into finite checks for the output of
TensorCategories.jl. Twists and modular data are not treated.

## Setting

Let $K$ be a field and let $\mathcal C$ be a $K$-linear abelian monoidal category with bilinear
tensor product, with associativity constraint $\alpha$ and unit constraints $\lambda$, $\rho$.

## Skeletal data and the pentagon equation

Skeletal data record, for every three simple objects, how the associativity constraint relates
the two decompositions of their tensor product into simple objects.

**Definition.** Let $I$ be a finite set of labels with a unit label $1$, and let
$N_{ab}^c\in\mathbb N$ for $a,b,c\in I$. For $a,b,c,d\in I$, a *left path* is a triple
$(e,\alpha,\beta)$ with $e\in I$, $\alpha\in\{1,\dots,N_{ab}^e\}$ and
$\beta\in\{1,\dots,N_{ec}^d\}$, and a *right path* is a triple $(f,\mu,\nu)$ with
$\mu\in\{1,\dots,N_{bc}^f\}$ and $\nu\in\{1,\dots,N_{af}^d\}$. *Skeletal data* consist of the
unit label, the numbers $N_{ab}^c$ and for all $a,b,c,d$ an F-matrix $F^{abc}_d$ with rows indexed
by left paths and columns indexed by right paths. The data satisfy the *pentagon equation* if
```math
\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]\,F^{abl}_e[(f,\alpha,\delta),(k,\mu,\kappa)]
=\sum_{h,\psi,\sigma,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]\,
F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\kappa)]\,F^{bcd}_k[(h,\psi,\rho),(l,\nu,\mu)]
```
for all labels and indices for which both sides are defined. They are *normalized at the unit*
if $N_{1b}^c=N_{b1}^c=\delta_{bc}$ and $F^{abc}_d$ is the identity matrix whenever $a$, $b$ or
$c$ is the unit label.

The indexing is that of [bonderson2007nonabelian; Equation (2.6)](@cite), the normalization that of
[bonderson2007nonabelian; pp. 13, 15](@cite). The pentagon equation corrects
[bonderson2007nonabelian; Equation (2.9)](@cite); see the
[correction](../Literature/bonderson2007nonabelian.md#correction-equation-2.9).

```lean-decl
TensorCategory.SkeletalData
TensorCategory.SkeletalData.Pentagon
TensorCategory.SkeletalData.UnitNormalized
```

## Gauge equivalence

Skeletal data depend on choices of bases, which gauge transformations change.

**Definition.** A *gauge transformation* is a family of invertible matrices
$u^{ab}_c\in\mathrm{GL}_{N_{ab}^c}(K)$; it acts on the F-matrices by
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
TensorCategory.SkeletalData.GaugeEquivalent
TensorCategory.SkeletalData.Equivalent
```

## Fusion bases

A fusion basis is the choice that produces skeletal data from a category.

**Definition.** A *fusion basis* consists of objects $X_i$, $i\in I$, with
$\operatorname{End}(X_i)=K$ and $\operatorname{Hom}(X_i,X_j)=0$ for $i\ne j$, and of morphisms
$s^{ab}_{c,\mu}\colon X_c\to X_a\otimes X_b$ and $p^{ab}_{c,\mu}\colon X_a\otimes X_b\to X_c$ for
$\mu=1,\dots,N_{ab}^c$ with $p_\nu s_\mu=\delta_{\mu\nu}$ and
$\sum_{c,\mu}s^{ab}_{c,\mu}p^{ab}_{c,\mu}=1_{X_a\otimes X_b}$. The left paths give the morphisms
$(s_\alpha\otimes1)s_\beta\colon X_d\to(X_a\otimes X_b)\otimes X_c$ and the right paths the
morphisms $(1\otimes s_\mu)s_\nu\colon X_d\to X_a\otimes(X_b\otimes X_c)$, and the F-matrix of
the basis is defined by
```math
\alpha_{X_a,X_b,X_c}(s_\alpha\otimes1)s_\beta
=\sum_{f,\mu,\nu}F^{abc}_d[(e,\alpha,\beta),(f,\mu,\nu)]\,(1\otimes s_\mu)s_\nu.
```

Fusion bases replace the basis-free description of [tambara1998tensor; Section 2](@cite); see the
[comment](../Literature/tambara1998tensor.md#comment-section-2). The F-matrix is that of
[bonderson2007nonabelian; Equation (2.6)](@cite). Then $N_{ab}^c=\dim\operatorname{Hom}(X_c,X_a\otimes X_b)$.

```lean-decl
TensorCategory.FusionBasis
TensorCategory.FusionBasis.Fmat
```

## The F-matrices of a fusion basis

A fusion basis gives skeletal data in the sense above, which depend on the basis only up to gauge
equivalence.

**Theorem.** Let $B$ be a fusion basis.

1. The F-matrices of $B$ satisfy the pentagon equation and are invertible.
2. If $B'$ is a fusion basis on objects $Y_i\cong X_i$, then the F-matrices of $B$ and $B'$
   differ by a gauge transformation. Conversely, every gauge transformation of the F-matrices of
   $B$ is realized by a change of the morphisms $s_\mu$, $p_\mu$.
3. Let $\varepsilon\colon X_1\to\mathbf 1$ be an isomorphism. Rescaling the $s_\mu$ and $p_\mu$
   gives a fusion basis with $s^{1b}_b=(\varepsilon^{-1}\otimes1)\lambda_{X_b}^{-1}$ and
   $s^{a1}_a=(1\otimes\varepsilon^{-1})\rho_{X_a}^{-1}$, and the F-matrices of such a basis are
   normalized at the unit.

Part 3 is [bonderson2007nonabelian; p. 15, footnote 2](@cite).

```lean-decl
TensorCategory.FusionBasis.data_pentagon
TensorCategory.FusionBasis.gaugeEquivalent_of_iso
TensorCategory.FusionBasis.normalize_isNormalized
```

*Idea of the proof.* The pentagon equation is the pentagon axiom of $\mathcal C$ applied to the
morphism $((s_\alpha\otimes1)s_\beta\otimes1)s_\gamma$ and expanded in the basis
$(1\otimes(1\otimes s_\nu)s_\mu)s_\kappa$: the two sides of the axiom give the two sides of the
equation, after inserting $\sum s_\mu p_\mu=1$ between the associativity constraints and removing
the terms that factor through $\operatorname{Hom}(X_i,X_j)=0$. The inverse of $F^{abc}_d$ is the
matrix of $\alpha^{-1}$ in the same bases. For part 2, the matrix $u^{ab}_c$ with entries
$p'_\nu s_\mu$ changes one basis into the other. For part 3,
$\operatorname{Hom}(X_b,X_1\otimes X_b)$ is one-dimensional, so $s^{1b}_b$ is a nonzero multiple
of the unit constraint; the F-matrices with a unit index reduce to the triangle axiom.

## Split semisimple categories

Every category of the kind considered here has a fusion basis.

**Theorem.** Let $\mathcal C$ be split semisimple with simple unit and finitely many isomorphism
classes of simple objects. Representatives $X_i$ of these classes, with $X_1\cong\mathbf 1$, carry
a fusion basis normalized at the unit. Its skeletal data satisfy the pentagon equation, have
invertible F-matrices and are normalized at the unit, and up to gauge transformations they do not
depend on the choices.

This is [tambara1998tensor; Section 2](@cite) in terms of fusion bases.

```lean-decl
TensorCategory.FusionBasis.ofSimpleClasses
TensorCategory.skeletalData
TensorCategory.skeletalData_spec
```

*Idea of the proof.* The morphisms $s_\mu$ and $p_\mu$ are the inclusions and projections of a
decomposition of $X_a\otimes X_b$ into simple objects; the rest is the previous theorem.

## The category of skeletal data

Conversely, skeletal data define a category.

**Definition.** Let the skeletal data satisfy the pentagon equation, have invertible F-matrices
and be normalized at the unit. Their *category* has as objects the families $V=(V_c)_{c\in I}$ of
finite sets; $V$ stands for $\bigoplus_cK^{V_c}\otimes X_c$. A morphism $V\to W$ is a family of
matrices $f_c\in K^{W_c\times V_c}$, and composition is the product of matrices. The tensor
product is
```math
(V\otimes W)_c=\coprod_{a,b\in I}V_a\times W_b\times\{1,\dots,N_{ab}^c\},
```
and $(f\otimes g)_c$ is block diagonal with the blocks $f_a\otimes g_b\otimes1$. The indices of
$(U\otimes V)\otimes W$ at $d$ are the tuples of labels $a,b,c$, elements of
$U_a\times V_b\times W_c$ and a left path, those of $U\otimes(V\otimes W)$ the same with a right
path. In these indices the associativity constraint has the matrix $1\otimes(F^{abc}_d)^{\mathsf T}$,
that is, it maps the left path $u$ to $\sum_vF^{abc}_d[u,v]\,v$. The unit object has one index at
the unit label, and the unit constraints are the identifications of the indices given by
$N_{1b}^c=N_{b1}^c=\delta_{bc}$.

**Theorem.** This is a $K$-linear monoidal category with bilinear tensor product.

The category is that of [tambara1998tensor; Section 2](@cite) with families of finite sets in
place of families of vector spaces.

```lean-decl
TensorCategory.SkeletalData.IsMonoidal
TensorCategory.SkeletalData.Cat
TensorCategory.SkeletalData.Cat.instMonoidalCategory
```

*Idea of the proof.* The axioms are identities of matrices. Functoriality of the tensor product
is that of Kronecker products. For the pentagon axiom, the indices of the five bracketings of
$W\otimes X\otimes Y\otimes Z$ are brought into a common normal form: labels $a,b,c,d$, elements
of $W_a\times X_b\times Y_c\times Z_d$, and a path through a tree with four leaves. In this form
the five morphisms of the axiom are $1\otimes M_i$ with matrices $M_i$ made from F-matrices, and
the entries of $M_3M_2M_1$ and $M_5M_4$ are the two sides of the pentagon equation. The triangle
axiom holds because $F^{a1c}_d$ is trivial.

## The equivalence with the category of skeletal data

A category and the category of its skeletal data are equivalent by the following functor. Let $\mathcal C$ be as in the theorem on [split semisimple categories](#Split-semisimple-categories),
and let $D$ be the skeletal data of the fusion basis normalized at the unit. The functor $\Phi$
from the category of $D$ to $\mathcal C$ sends $V$ to the biproduct $\bigoplus_c X_c^{\oplus V_c}$
and a family of matrices to the morphism with these entries. The tensor structure
$\Phi(V)\otimes\Phi(W)\to\Phi(V\otimes W)$ maps the summand $X_a\otimes X_b$ indexed by
$(v,w)\in V_a\times W_b$ to the summands $X_c$ indexed by $(v,w,\mu)$ by the projections $p_\mu$;
its inverse is given by the inclusions $s_\mu$.

**Theorem.** $\Phi$ is a $K$-linear monoidal equivalence. More generally, the functor and its
monoidal structure exist for every fusion basis normalized at the unit. The functor is fully
faithful, and it is an equivalence if every simple object of $\mathcal C$ is isomorphic to some
$X_i$.

The first claim is [tambara1998tensor; Section 2](@cite).

```lean-decl
TensorCategory.skeletalEquivalence
TensorCategory.FusionBasis.functor
TensorCategory.FusionBasis.functor_isEquivalence
```

*Idea of the proof.* $\Phi$ is fully faithful because $\operatorname{End}(X_c)=K$ and
$\operatorname{Hom}(X_c,X_d)=0$ for $c\neq d$, and essentially surjective because every object
is a finite direct sum of the $X_c$. A morphism out of $(X_a\otimes X_b)\otimes X_c$ is
determined by its composites with the left trees $X_d\to(X_a\otimes X_b)\otimes X_c$. On these,
both sides of the coherence of the tensor structure with the associativity constraints reduce to
the entries of the F-matrices, and the coherence with the unit constraints is the normalization
at the unit.

## Classification by skeletal data

Together, the two constructions classify the categories by their skeletal data.

**Theorem.**

1. If skeletal data $D$ and $D'$ as in the definition of the
   [category of skeletal data](#The-category-of-skeletal-data) are equivalent, then their
   categories are equivalent by a $K$-linear monoidal equivalence.
2. Two categories $\mathcal C$ and $\mathcal C'$ as in the theorem on
   [split semisimple categories](#Split-semisimple-categories) are equivalent by a $K$-linear
   monoidal equivalence if and only if their skeletal data are equivalent.

The theorem is our own.

```lean-decl
TensorCategory.SkeletalData.Cat.exists_monoidal_equivalence
TensorCategory.nonempty_monoidal_equivalence_iff
```

*Idea of the proof.* For part 1, let $\delta_c$ be the object of the category of $D$ with one
index at $c$ and none elsewhere. The indices of $\delta_a\otimes\delta_b$ at $c$ give a fusion
basis on the $\delta_c$, normalized at the unit, whose skeletal data are $D$. Relabeling it and
changing it by the gauge transformation that turns the relabeled data into $D'$ gives a fusion
basis with data $D'$, again normalized at the unit: a gauge transformation between data
normalized at the unit is the same scalar on all the spaces
$\operatorname{Hom}(X_b,X_1\otimes X_b)$ and $\operatorname{Hom}(X_a,X_a\otimes X_1)$. Its
functor is a monoidal equivalence from the category of $D'$ to that of $D$. For part 2, a fully
faithful $K$-linear monoidal functor maps a fusion basis to a fusion basis with the same
F-matrices. An equivalence $\mathcal C\to\mathcal C'$ maps the representatives of the simple
objects of $\mathcal C$ to objects isomorphic to the representatives of $\mathcal C'$, so the
skeletal data are equivalent by part 2 of the theorem on
[the F-matrices of a fusion basis](#The-F-matrices-of-a-fusion-basis). The converse is part 1
combined with the equivalence $\Phi$.
