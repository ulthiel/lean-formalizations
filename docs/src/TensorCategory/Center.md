# The center

Let $\mathcal C$ be a monoidal category. We use the Drinfeld center
$\mathcal Z(\mathcal C)$ in Mathlib. This page states its conventions.

A *half-braiding* of an object $X$ is a family of isomorphisms
```math
\gamma_Y\colon X\otimes Y\longrightarrow Y\otimes X,
```
natural in $Y$, such that
```math
a_{Y,Z,X}\circ\gamma_{Y\otimes Z}\circ a_{X,Y,Z}
=(\operatorname{id}_Y\otimes\gamma_Z)\circ a_{Y,X,Z}\circ(\gamma_Y\otimes\operatorname{id}_Z)
```
for all $Y$ and $Z$ [maurer2024computing; (1.3)](@cite).

```lean-decl
TensorCategory.Center.halfBraiding_hexagon
```

The objects of $\mathcal Z(\mathcal C)$ are the pairs $(X,\gamma)$. The braiding of
$(X,\gamma)$ and $(Y,\delta)$ is $\gamma_Y$.

```lean-decl
TensorCategory.Center.braiding_hom_f
```

!!! warning "Difference to EGNO"
    In [EGNO; Definition 7.13.1](@citet) a half-braiding is of the form
    $Y\otimes X\to X\otimes Y$. The two conventions are related by taking inverses. Under
    this identification, the braiding in [EGNO; Proposition 8.5.1](@citet) is the reverse
    of ours. Our convention is the one of TensorCategories.jl and of
    [maurer2024computing](@citet).

```result
source: EGNO
item: Definition 7.13.1
status: formalized

The Drinfeld center $\mathcal Z(\mathcal C)$. Our half-braidings are the inverses of those of EGNO.
```

```result
source: EGNO
item: Proposition 8.5.1
status: formalized

The braiding of $\mathcal Z(\mathcal C)$. Under the identification of the half-braidings it is the
reverse of ours.
```

## Linear and abelian structure

Let $\mathcal C$ be a $k$-linear abelian monoidal category in which every object has a left and
a right dual and $\otimes$ is $k$-bilinear on morphisms.

**Theorem.** $\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category with
$k$-bilinear tensor product. The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ is
$k$-linear, faithful and exact [bruguieres2013center; Section 1J](@cite).

```lean-decl
TensorCategory.Center.linear
TensorCategory.Center.monoidalLinear
TensorCategory.Center.abelian
TensorCategory.Center.faithful_forget
TensorCategory.Center.linear_forget
TensorCategory.Center.preservesFiniteLimits_forget
TensorCategory.Center.preservesFiniteColimits_forget
```

```result
source: bruguieres2013center
item: Section 1J
status: formalized

$\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category, the forgetful functor is
$k$-linear, faithful and exact, and it preserves traces and dimensions.
```

Sums and scalar multiples of morphisms are formed in $\mathcal C$. Let
$f\colon(X,\gamma)\to(Y,\delta)$ be a morphism in $\mathcal Z(\mathcal C)$ and
$\iota\colon K\to X$ a kernel of $f$ in $\mathcal C$. The functors $-\otimes U$ and $U\otimes-$
have left and right adjoints, given by tensoring with duals, and are therefore exact
[EGNO; Proposition 4.2.1](@cite). So $\iota\otimes\operatorname{id}_U$ is a kernel of
$f\otimes\operatorname{id}_U$, and $\operatorname{id}_U\otimes\iota$ is a kernel of
$\operatorname{id}_U\otimes f$. Since $f$ is a morphism in $\mathcal Z(\mathcal C)$, $\gamma_U$ and $\delta_U$ identify these
two morphisms. This gives an isomorphism $K\otimes U\cong U\otimes K$ compatible with
$\gamma_U$. These isomorphisms form a half-braiding of $K$, and $(K,\iota)$ is a kernel of $f$
in $\mathcal Z(\mathcal C)$. Cokernels are dual. The half-braiding of $X\oplus Y$ is the direct
sum of $\gamma$ and $\delta$.

```lean-decl
TensorCategory.Center.kernelObj
TensorCategory.Center.kernelIsLimit
TensorCategory.Center.cokernelObj
TensorCategory.Center.cokernelIsColimit
TensorCategory.Center.biprodObj
```

!!! note "Comparison with the literature"
    [bruguieres2013center; Section 1J](@citet) state the theorem without proof.
    [EGNO; Exercise 7.13.7](@citet) asks to show that the center of an indecomposable
    multitensor category is abelian. We need neither finiteness nor
    $\operatorname{End}(\mathbf 1)=k$.

```result
source: EGNO
item: Exercise 7.13.7
status: formalized

The center of an indecomposable multitensor category is abelian.
```

## Duals

Let $\mathcal C$ be a monoidal category in which every object has a left and a right dual, and
let $(X,\gamma)$ be an object of $\mathcal Z(\mathcal C)$. Define
```math
\gamma^*_U\colon X^*\otimes U\xrightarrow{\operatorname{id}\otimes\operatorname{coev}_X}
X^*\otimes U\otimes X\otimes X^*\xrightarrow{\operatorname{id}\otimes\gamma_U^{-1}\otimes\operatorname{id}}
X^*\otimes X\otimes U\otimes X^*\xrightarrow{\operatorname{ev}_X\otimes\operatorname{id}}U\otimes X^*,
```
omitting associativity and unit constraints. This morphism is natural in $U$ and satisfies the
hexagon. A family of morphisms $K\otimes U\to U\otimes K$ with these properties, which is the
identity for $U=\mathbf 1$, is invertible at every $U$ that has a dual. So $\gamma^*$ is a
half-braiding of $X^*$. The evaluation and coevaluation of $X$ are morphisms in
$\mathcal Z(\mathcal C)$, so $(X^*,\gamma^*)$ is a dual of $(X,\gamma)$. Duals on the other side
are treated in the same way.

**Theorem.** $\mathcal Z(\mathcal C)$ is rigid, and the forgetful functor maps the duals of
$\mathcal Z(\mathcal C)$ to those of $\mathcal C$.

```lean-decl
TensorCategory.Center.dualHalfBraiding
TensorCategory.Center.leftHalfBraiding
TensorCategory.Center.rigidCategory
```

```result
source: EGNO
item: Section 7.13
status: formalized

$\mathcal Z(\mathcal C)$ is rigid.
```

!!! note "Comparison with the literature"
    [EGNO; Section 7.13](@citet) define the half-braiding of $X^*$ at $U$ as the dual of
    $\gamma_{U^*}^{-1}$ and state without proof that $\mathcal Z(\mathcal C)$ is rigid. The formula
    above needs no dual of $U$. It agrees with the one of EGNO: $\gamma^*_{U^*}$ is the dual of
    $\gamma_U$.

```lean-decl
TensorCategory.Center.dualσ_rightDual
```

## Pivotal structure

**Theorem.** Let $a$ be a pivotal structure on $\mathcal C$. For every object $(X,\gamma)$ of
$\mathcal Z(\mathcal C)$, the isomorphism $a_X\colon X\to X^{**}$ is a morphism in
$\mathcal Z(\mathcal C)$. The resulting isomorphisms form a pivotal structure on
$\mathcal Z(\mathcal C)$ [EGNO; Exercise 7.13.6](@cite). The forgetful functor preserves traces
and dimensions [bruguieres2013center; Section 1J](@cite). In particular,
$\mathcal Z(\mathcal C)$ is spherical if $\mathcal C$ is.

```lean-decl
TensorCategory.Center.pivot_comm
TensorCategory.Center.pivotalCategory
TensorCategory.Center.leftTrace_f
TensorCategory.Center.rightTrace_f
TensorCategory.Center.leftDim_f
TensorCategory.Center.isSpherical
```

```result
source: EGNO
item: Exercise 7.13.6
status: formalized

A pivotal structure on $\mathcal C$ gives a pivotal structure on $\mathcal Z(\mathcal C)$.
```

For the proof, apply the formula $\gamma^*_{U^*}=(\gamma_U)^*$ twice: the half-braiding of
$X^{**}$ at $U^{**}$ is $\gamma_U^{**}$, up to the monoidal structure of $X\mapsto X^{**}$. Since
$a$ is natural and monoidal, $a_X\otimes a_U$ intertwines $\gamma_U$ and the half-braiding of
$X^{**}$ at $U^{**}$. Naturality of this half-braiding with respect to $a_U$ gives the claim.

```correction
source: maurer2024computing
item: Theorem 2.1
status: not formalized

The paper states that $\mathcal Z(\mathcal C)$ is pre-modular, which includes that its pivotal
structure is spherical. For the pivotal structure inherited from $\mathcal C$ this holds if
$\mathcal C$ is spherical, by the theorem on the pivotal structure of $\mathcal Z(\mathcal C)$, but not otherwise: $I(X)$ and its dual have the
dimensions $\dim(X)\dim(\mathcal C)$ and $\dim(X^*)\dim(\mathcal C)$. The paper does not use that
$\mathcal Z(\mathcal C)$ is pre-modular. Relatedly, Section 2.7 assumes $\mathcal C$ spherical and
Assumption 4.1 only pivotal; the results of Section 4 hold under Assumption 4.1.
```

## Semisimplicity

In an abelian category with finite-dimensional morphism spaces in which every monomorphism has a
left inverse, every object is a finite direct sum of simple objects. In a semisimple category every
monomorphism has a left inverse.

```lean-decl
TensorCategory.isSemisimple_of_exists_retraction
TensorCategory.exists_retraction
```

Let $\mathcal C$ be a pivotal fusion category over a field $k$ with simple objects
$X_1,\dots,X_n$ up to isomorphism. Its dimension is
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ [EGNO; Definition 7.21.3](@cite),
[maurer2024computing; (2.4)](@cite). Let $(X,\gamma)$ and $(Y,\delta)$ be objects of
$\mathcal Z(\mathcal C)$. If $\dim(\mathcal C)\neq0$, the average of $f\colon X\to Y$ is
```math
E(f)=\frac1{\dim(\mathcal C)}\sum_i\dim(X_i^*)\,
\operatorname{ptr}_{X_i}\bigl(\delta_{X_i}^{-1}\circ(\operatorname{id}_{X_i}\otimes f)\circ
\gamma_{X_i}\bigr),
```
where $\operatorname{ptr}_{X_i}$ is the partial trace over $X_i$. The weight $\dim(X_i^*)$ is the
right dimension of $X_i$.

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over a field $k$ with
$\dim(\mathcal C)\neq0$.

1. $E(f)$ is a morphism in $\mathcal Z(\mathcal C)$, $E(\operatorname{id})=\operatorname{id}$, and
   $E(f\circ g)=E(f)\circ g$ for morphisms $g$ in $\mathcal Z(\mathcal C)$. Hence $E$ is a
   projection onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$
   [maurer2024computing; Lemma 4.5](@cite), with corrected weights.
2. $\mathcal Z(\mathcal C)$ is semisimple, its morphism spaces are finite-dimensional, and its
   unit object is simple [bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Center.globalDim
TensorCategory.Center.average
TensorCategory.Center.average_comm
TensorCategory.Center.average_id
TensorCategory.Center.average_comp_left
TensorCategory.Center.average_eq_self
TensorCategory.Center.isSemisimple_center
TensorCategory.Center.finiteDimensional_hom
TensorCategory.Center.simple_unit_center
```

```result
source: EGNO
item: Definition 7.21.3
status: formalized

The dimension $\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ of a pivotal fusion category.
```

```result
source: maurer2024computing
item: Lemma 4.5
status: formalized with correction

The averaging operator onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$.
```

```result
source: bruguieres2013center
item: Corollary 2.3
status: formalized

The center of a pivotal fusion category with $\dim(\mathcal C)\neq0$ is semisimple, with
finite-dimensional morphism spaces and simple unit object.
```

The second statement follows from the first: a monomorphism $\iota$ in
$\mathcal Z(\mathcal C)$ has a left inverse $r$ in $\mathcal C$, and $E(r)$ is a left inverse in
$\mathcal Z(\mathcal C)$. The first statement rests on a sliding lemma: the loop
$\sum_i\dim(X_i^*)X_i$ around $f$ can be moved across any strand $U$. For the proof, decompose
$U\otimes X_j$ into simple objects and move each summand across by Frobenius reciprocity. The
resulting families of morphisms are dual up to the factor $\dim(X_i^*)/\dim(X_j^*)$, which is
computed with traces and matches the weights. Since the partial trace of $\operatorname{id}_{X_i}$
is $\dim(X_i)$, we get $E(\operatorname{id})=\operatorname{id}$ from
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$.

```lean-decl
TensorCategory.Center.sum_sandwich_eq
```

!!! note "Comparison with the literature"
    [bruguieres2013center; Corollary 2.3](@citet) prove semisimplicity for pivotal fusion
    categories, with Hopf monads and a Maschke criterion. We average directly.

```correction
source: maurer2024computing
item: Lemma 4.5
status: formalized

The paper states the averaging operator for pivotal $\mathcal C$ with the weights $\dim(X_i)$.
Unless $\mathcal C$ is spherical, the weights have to be the right dimensions $\dim(X_i^*)$. In both
versions each summand, applied to the identity of a central object, is $\dim(X_i)$ times the
identity, so $E(\operatorname{id})=\operatorname{id}$ needs
$\sum_iw_i\dim(X_i)=\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ for the weights $w_i$. For the
pivotal structure on $\operatorname{Vec}_{\mathbb Z/3}$ with dimensions $1,\zeta,\zeta^2$, for a
primitive third root of unity $\zeta$, the weights $\dim(X_i)$ give
$\sum_i\dim(X_i)^2=1+\zeta^2+\zeta^4=0$, so the average of the identity is $0$, while
$\dim(\mathcal C)=3$. The right dimensions are the weights $\dim_R(X_i)$ of (4.4).
```

### The dimension in characteristic zero

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over a field $k$ of characteristic
zero. Then $\dim(\mathcal C)\neq0$ [EGNO; Theorem 7.21.12](@cite). More precisely, for every
simple object $X$ and every embedding into $\mathbb C$ of the algebraic numbers in $k$, the image
of $\dim(X)\dim(X^*)$ is a positive real number. Hence the results of this section hold for every
pivotal fusion category in characteristic zero.

```lean-decl
TensorCategory.fusionMatrix
TensorCategory.fusionMatrix_eigen
TensorCategory.fusionMatrix_dual
TensorCategory.squaredNorm_pos
TensorCategory.globalDim_ne_zero
TensorCategory.isWeakFusion_center_of_charZero
```

```result
source: EGNO
item: Theorem 7.21.12
status: formalized with changes

$\dim(\mathcal C)\neq0$ for a fusion category in characteristic zero. Formalized for pivotal fusion
categories over any field of characteristic zero.
```

```result
source: maurer2024computing
item: Section 2.5
status: formalized

$\dim(\mathcal C)\neq0$ in characteristic zero.
```

Let $N_X$ be the matrix of multiplicities of $X_l$ in $X\otimes X_j$ and $d$ the vector of the
dimensions $\dim(X_j)$. Then $N_Xd=\dim(X)d$, and $N_{X^*}$ is the transpose of $N_X$ by
Frobenius reciprocity. The dimensions are algebraic integers, so we can apply an embedding into
$\mathbb C$. There $d\neq0$ is an eigenvector of the positive semidefinite matrix $N_XN_X^{t}$ with
eigenvalue $\dim(X)\dim(X^*)$, which is therefore a non-negative real number, and it is nonzero
since $\dim(X)\neq0$ for simple $X$. So $\dim(\mathcal C)$ is a sum of positive real numbers.

!!! note "Comparison with the literature"
    [EGNO; Theorem 7.21.12](@citet) state the result for every fusion category over an
    algebraically closed field of characteristic zero. They prove the pivotal case as above, after
    realizing $\mathcal C$ over a subfield of $\mathbb C$, and reduce the general case to it by
    pivotalization. We treat pivotal fusion categories over any field of characteristic zero and
    only embed the dimensions, which are algebraic, into $\mathbb C$. In positive characteristic
    $\dim(\mathcal C)$ can vanish, for instance for $\operatorname{Vec}_{\mathbb Z/p}$ in
    characteristic $p$.

## The induction functor

Let $\mathcal C$ be a fusion category over a field $k$. The forgetful functor
$F\colon\mathcal Z(\mathcal C)\to\mathcal C$ has a right adjoint $I$, the induction functor
[EGNO; Section 9.2](@cite), with
```math
F(I(V))=\bigoplus_j(X_j\otimes V)\otimes X_j^*
```
[EGNO; Proposition 9.2.2](@cite). We define $I(V)$ with the half-braiding of
[maurer2024computing; (4.3)](@cite): its component from the summand $i$ to the summand $j$ at $W$ is
$\sum(f\otimes\operatorname{id}_V)\otimes g$, where $f$ runs through a basis of
$\operatorname{Hom}(X_i,W\otimes X_j)$ and $g$ corresponds to the dual basis of
$\operatorname{Hom}(W\otimes X_j,X_i)$ under
$\operatorname{Hom}(W\otimes X_j,X_i)\cong\operatorname{Hom}(X_i^*\otimes W,X_j^*)$. The sum does not
depend on the bases, and the bases may come from any decomposition of $W\otimes X_j$ into simple
objects.

```lean-decl
TensorCategory.Decomp.sum_bilin_eq
TensorCategory.Induction.halfBraiding
TensorCategory.Induction.induced
TensorCategory.Induction.induced_halfBraiding_component
```

```result
source: EGNO
item: Proposition 9.2.2
status: formalized

$F(I(V))=\bigoplus_j(X_j\otimes V)\otimes X_j^*$.
```

```result
source: maurer2024computing
item: (4.3)
status: formalized

The half-braiding of $I(V)$.
```

**Theorem.** $I$ is a functor, and it is right adjoint to $F$ [EGNO; Section 9.2](@cite). For an
object $(Z,\gamma)$ of $\mathcal Z(\mathcal C)$, the bijection
$\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$ sends $p$
to the morphism with components
$Z\to X_j\otimes X_j^*\otimes Z\to X_j\otimes Z\otimes X_j^*\to X_j\otimes V\otimes X_j^*$, built
from the coevaluation, $\gamma_{X_j^*}^{-1}$ and $p$. Its inverse takes the component at the summand
of $\mathbf 1$.

```lean-decl
TensorCategory.Induction.inductionFunctor
TensorCategory.Induction.adjEquiv
TensorCategory.Induction.adjunction
TensorCategory.Induction.adjunction_homEquiv_symm_apply
```

```result
source: EGNO
item: Section 9.2
status: formalized

The induction functor $I$ is right adjoint to the forgetful functor $F$.
```

The main point is that a morphism $Z\to I(V)$ in $\mathcal Z(\mathcal C)$ is determined by its
component at $\mathbf 1$. This follows from the half-braiding at $X_j$: its component from the summand
$j$ to the summand $\mathbf 1$ is, up to isomorphisms, the evaluation of $X_j$.

```lean-decl
TensorCategory.Induction.eq_zero_of_unit_component
```

**Theorem.** Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of $I(X_i)$ for some
$i$ [maurer2024computing; Lemma 4.2](@cite).

```lean-decl
TensorCategory.Induction.exists_mono_induced
```

```result
source: maurer2024computing
item: Lemma 4.2
status: formalized

Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of some $I(X_i)$.
```

For a simple object $Z$, the object $F(Z)$ has a simple quotient $X_i$, and the adjunction turns
$F(Z)\to X_i$ into a nonzero morphism $Z\to I(X_i)$, which is a monomorphism since $Z$ is simple.

**Theorem.** If $\mathcal Z(\mathcal C)$ is semisimple, it has only finitely many simple objects up
to isomorphism: every simple object is a summand of some $I(X_i)$. Hence, if $\mathcal C$ is a
pivotal fusion category with $\dim(\mathcal C)\neq0$, then $\mathcal Z(\mathcal C)$ is a weak
fusion category [maurer2024computing; Theorem 2.1](@cite), [bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Induction.hasFinitelyManySimples_center
TensorCategory.Induction.isWeakFusion_center
```

```result
source: maurer2024computing
item: Theorem 2.1
status: formalized with correction

$\mathcal Z(\mathcal C)$ is a braided pivotal weak fusion category, spherical if $\mathcal C$ is, of
dimension $\dim(\mathcal C)^2$; it is modular if $\mathcal C$ is spherical and
$\mathcal Z(\mathcal C)$ splits, and weak modular in general. The other parts are in the sections on
the pivotal structure, the dimension of the center and modular categories.
```

**Theorem.** Let $\mathcal C$ be a pivotal fusion category with $\dim(\mathcal C)\neq0$. Then
$I$ is also left adjoint to $F$ [bruguieres2013center; Theorem 2.1](@cite). The bijection
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)\to\operatorname{Hom}_{\mathcal C}(V,F(Y))$
restricts a morphism to the summand of $\mathbf 1$.

```lean-decl
TensorCategory.Induction.res
TensorCategory.Induction.res_bijective
TensorCategory.Induction.adjunctionLeft
TensorCategory.Induction.adjunctionLeft_homEquiv_apply
```

```result
source: bruguieres2013center
item: Theorem 2.1
status: formalized with changes

$I$ is left adjoint to $F$, $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$, and
$\mathcal Z(\mathcal C)$ is modular, for pivotal fusion categories over a commutative ring.
Formalized over a field with $\dim(\mathcal C)\neq0$, with modularity in the sense of the trace
pairing, for spherical $\mathcal C$ over a perfect field; see also the sections on the dimension of
the center and on modular categories.
```

A morphism $I(V)\to Y$ in $\mathcal Z(\mathcal C)$ is determined by its restriction to the summand
of $\mathbf 1$. This follows from the half-braiding at the left dual ${}^*X_j$. Since
$\operatorname{Hom}(\mathbf 1,{}^*X_j\otimes X_l)$ is one-dimensional for $l=j$ and zero otherwise,
its component from the summand of $\mathbf 1$ to the summand $j$ is a single term
$(f\otimes\operatorname{id}_V)\otimes g$, with $f$ the coevaluation of ${}^*X_j$, and its
components to the other summands vanish. Hence the restriction is injective. Both
sides have the same dimension, since $\mathcal C$ and $\mathcal Z(\mathcal C)$ are semisimple and
$\dim\operatorname{Hom}(A,B)=\dim\operatorname{Hom}(B,A)$ in a semisimple category:
```math
\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)
=\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Y,I(V))
=\dim\operatorname{Hom}_{\mathcal C}(F(Y),V)
=\dim\operatorname{Hom}_{\mathcal C}(V,F(Y)).
```

```lean-decl
TensorCategory.Induction.eq_zero_of_unit_component_left
TensorCategory.finrank_hom_symm
```

!!! note "Comparison with the literature"
    [EGNO; Section 9.2](@citet) define $I$ as a right adjoint and do not write down its
    half-braiding. [maurer2024computing; Section 4.1](@citet) use $I$ as a two-sided adjoint and give
    the other adjunction. The half-braidings of EGNO are inverse to ours.
    [bruguieres2013center; Theorem 2.1](@citet) show that $I$ is left adjoint to $F$ for every
    pivotal fusion category, and [maurer2024computing; (4.4)](@citet) give the bijection
    $\operatorname{Hom}_{\mathcal C}(V,F(Y))\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Y)$
    explicitly, with weights $\dim_R(X_i)$. Our proof of the adjunction does not use this formula;
    the formula is proved in the next subsection. Our proof needs the semisimplicity of
    $\mathcal Z(\mathcal C)$, hence the assumption $\dim(\mathcal C)\neq0$.

```correction
source: maurer2024computing
item: Inverses after (4.4) and (4.6)
status: formalized

The paper gives the inverses of the bijections (4.4) and (4.6) as $g\mapsto p_1\circ g$ and
$g\mapsto\iota_1\circ g$. The projection $p_1$ and the inclusion $\iota_1$ are interchanged: the
inverse of (4.4) restricts a morphism $I(V)\to Y$ to the summand of $\mathbf 1$, and the inverse of
(4.6) takes the component of a morphism $Z\to I(V)$ at this summand, as in the theorems on the
induction functor.
```

### Explicit formulas for the adjunctions

Let $\iota_i$ and $p_i$ be the inclusion and projection of the summand $(X_i\otimes V)\otimes X_i^*$
of $F(I(V))$, let $X_1=\mathbf 1$, so that $p_1$ is the projection onto the summand of $\mathbf 1$,
identified with $V$, and let $(Z,\gamma)$ be an object of $\mathcal Z(\mathcal C)$. For $f\colon Z\to V$ let
```math
\sigma_i(f)\colon Z\to Z\otimes(X_i\otimes X_i^*)\to(Z\otimes X_i)\otimes X_i^*
\to(X_i\otimes Z)\otimes X_i^*\to(X_i\otimes V)\otimes X_i^*
```
be built from the coevaluation of $X_i$, the associator, $\gamma_{X_i}$ and $f$. If $\mathcal C$ is
pivotal, for $f\colon V\to Z$ let
```math
\varphi_i(f)\colon(X_i\otimes V)\otimes X_i^*\to(X_i\otimes Z)\otimes X_i^*
\to(Z\otimes X_i)\otimes X_i^*\to Z\otimes(X_i\otimes X_i^*)\to Z
```
be built from $f$, $\gamma_{X_i}^{-1}$, the associator and the pivotal evaluation of $X_i$.

**Theorem.** Let $\mathcal C$ be a fusion category.

1. The bijection $\operatorname{Hom}_{\mathcal C}(Z,V)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,I(V))$
   of $F\dashv I$ is $f\mapsto\sum_i\iota_i\circ\sigma_i(f)$ [maurer2024computing; (4.6), (4.7)](@cite).
2. If $\mathcal C$ is pivotal with $\dim(\mathcal C)\neq0$, the bijection
   $\operatorname{Hom}_{\mathcal C}(V,Z)\to\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(V),Z)$ of
   $I\dashv F$ is $f\mapsto\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$
   [maurer2024computing; (4.4), (4.5)](@cite).

```lean-decl
TensorCategory.Induction.sigmaMT
TensorCategory.Induction.adjunction_homEquiv_f
TensorCategory.Induction.phiMT
TensorCategory.Induction.adjunctionLeft_homEquiv_symm_f
```

```result
source: maurer2024computing
item: (4.4)–(4.7)
status: formalized

The bijections of the adjunctions $F\dashv I$ and $I\dashv F$.
```

Part 1 unfolds the construction of the bijection. For part 2, the morphism
$\sum_i\dim(X_i^*)\,\varphi_i(f)\circ p_i$ is $\dim(\mathcal C)\,E(f\circ p_1)$, with $E$ the
average of the section on semisimplicity, so it is a morphism in $\mathcal Z(\mathcal C)$. The
$i$-th summand of $E(f\circ p_1)$ vanishes on the summands $j\neq i$ and is
$\dim(\mathcal C)^{-1}\dim(X_i^*)\,\varphi_i(f)$ on the summand $i$. Restricted to the summand of
$\mathbf 1$ the morphism is $f$, so it is the image of $f$.

```lean-decl
TensorCategory.Induction.globalDim_smul_average
TensorCategory.Induction.ι_loop_self
```

## Computing the simple objects

Let $\mathcal C$ be a fusion category. Every simple object of $\mathcal Z(\mathcal C)$ is a
subobject of some $I(X_i)$, see the section on the induction functor, so the simple objects of
$\mathcal Z(\mathcal C)$ can be found among the simple subobjects of the objects $I(X_i)$.
[maurer2024computing; Section 4](@citet) turn this into algorithms. We prove that they are correct.
Their subroutines, the decomposition of $I(X_i)$ into simple subobjects and bases of Hom-spaces,
are not formalized; their results are inputs.

A list $S_1,\dots,S_l$ of objects of $\mathcal C$ is *center-generating* if every simple object of
$\mathcal Z(\mathcal C)$ is a subobject of some $I(S_i)$ [maurer2024computing; Definition 4.3](@cite).
A simple object $Z$ of $\mathcal Z(\mathcal C)$ is a subobject of $I(V)$ if and only if
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\neq0$, by the adjunction $F\dashv I$.

**Theorem.** Suppose that for each $i$ we are given a list of pairwise non-isomorphic simple
subobjects of $I(X_i)$, respectively $I(S_i)$ for a center-generating list $S$, that contains every
simple subobject up to isomorphism.

1. Algorithm 1 runs through the $X_i$ and keeps a simple subobject of $I(X_i)$ unless it is
   isomorphic to one kept before [maurer2024computing; Algorithm 1](@cite).
2. Algorithm 2 runs through the $S_i$ and keeps a simple subobject $Z$ of $I(S_i)$ if
   $\operatorname{Hom}_{\mathcal C}(F(Z),S_t)=0$ for all $t<i$ [maurer2024computing; Algorithm 2](@cite).

In both cases the output is a list of pairwise non-isomorphic simple objects of
$\mathcal Z(\mathcal C)$ that contains every simple object up to isomorphism.

```lean-decl
TensorCategory.CenterAlgorithm.algorithm1
TensorCategory.CenterAlgorithm.algorithm1_correct
TensorCategory.CenterAlgorithm.IsCenterGenerating
TensorCategory.CenterAlgorithm.algorithm2
TensorCategory.CenterAlgorithm.algorithm2_correct
TensorCategory.CenterAlgorithm.exists_mono_induced_iff
```

```result
source: maurer2024computing
item: Algorithm 1
status: formalized
sort: 4.2.1

Computes the simple objects of $\mathcal Z(\mathcal C)$ from the simple subobjects of the $I(X_i)$.
```

```result
source: maurer2024computing
item: Definition 4.3
status: formalized with changes

Center-generating lists, with subobjects instead of subquotients.
```

```result
source: maurer2024computing
item: Algorithm 2
status: formalized
sort: 4.4.1

Computes the simple objects of $\mathcal Z(\mathcal C)$ from a center-generating list.
```

The algorithms are modelled as functions on lists, and the theorem is about these functions. They
need neither a pivotal structure nor $\dim(\mathcal C)\neq0$. The decomposition of $I(X_i)$,
however, is computed from its endomorphism algebra, which needs $\mathcal Z(\mathcal C)$ to be
semisimple, for instance $\mathcal C$ pivotal with $\dim(\mathcal C)\neq0$.

An object $J$ of $\mathcal C$ is *invertible* if its evaluation and coevaluation are isomorphisms
[EGNO; Definition 2.11.1](@cite).

**Theorem.** If $J$ is invertible and $W\cong J\otimes V\otimes J^*$, then $I(V)\cong I(W)$
[maurer2024computing; Lemma 4.4](@cite). Hence, if every simple object of $\mathcal C$ is isomorphic
to $J\otimes S_t\otimes J^*$ for some invertible $J$ and some $t$, then $S$ is center-generating.

```lean-decl
TensorCategory.CenterAlgorithm.IsInvertible
TensorCategory.CenterAlgorithm.inducedIsoOfConj
TensorCategory.CenterAlgorithm.isCenterGenerating_of_conj
```

```result
source: EGNO
item: Definition 2.11.1
status: formalized

Invertible objects.
```

```result
source: maurer2024computing
item: Lemma 4.4
status: formalized with changes

$I(V)\cong I(J\otimes V\otimes J^*)$ for invertible $J$, with the definition of invertibility of
EGNO.
```

By the adjunction $F\dashv I$ and the Yoneda lemma it suffices to give bijections
$\operatorname{Hom}_{\mathcal C}(F(Z),V)\cong\operatorname{Hom}_{\mathcal C}(F(Z),J\otimes V\otimes J^*)$
natural in $Z$. They come from the isomorphism $F(Z)\cong J\otimes F(Z)\otimes J^*$ given by
the coevaluation of $J$ and the half-braiding at $J$, and from $J\otimes-\otimes J^*$ being
bijective on morphisms.

**Theorem.** Let $\mathcal Z(\mathcal C)$ be semisimple and $S$ center-generating, and for each $j$
let $A_j$ and $B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,I(S_j))$ and
$\operatorname{Hom}_{\mathcal Z(\mathcal C)}(I(S_j),Y)$. Then the composites $b\circ a$ with
$a\in A_j$ and $b\in B_j$ span $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$
[maurer2024computing; Algorithm 3](@cite).

```lean-decl
TensorCategory.CenterAlgorithm.algorithm3_correct
```

```result
source: maurer2024computing
item: Algorithm 3
status: formalized
sort: 4.4.2

Computes Hom-spaces of $\mathcal Z(\mathcal C)$ through the objects $I(S_j)$.
```

Write $X$ as a direct sum of simple objects. Each simple summand embeds into some $I(S_j)$, and the
embedding has a left inverse, so the component of a morphism $X\to Y$ at the summand factors through
$I(S_j)$.

!!! note "Comparison with the literature"
    [maurer2024computing; Definition 4.3](@citet) ask for subquotients instead of subobjects. If
    $\mathcal Z(\mathcal C)$ is semisimple, a simple subquotient is a subobject; this is not
    formalized. They call $J$ invertible if $J\otimes J^*\cong\mathbf 1$; we have not formalized
    that this agrees with [EGNO; Definition 2.11.1](@citet) in a fusion category. Their proof of
    Lemma 4.4 compares the half-braidings of $I(V)$ and $I(J\otimes V\otimes J^*)$ summand by
    summand.

## Half-braidings from their values on simple objects

In a semisimple category a half-braiding is determined by its values on the simple objects. This
reduces the description of an object of $\mathcal Z(\mathcal C)$ to finitely many morphisms in
$\mathcal C$.

**Theorem.** Let $\mathcal C$ be a semisimple rigid monoidal category over $k$, let $X_i$, $i\in\Gamma$,
be objects of $\mathcal C$ such that every simple object is isomorphic to some $X_i$, and let
$X_0\cong\mathbf 1$. Let $Z$ be an object of $\mathcal C$. Restriction to the $X_i$ is a bijection
between half-braidings on $Z$ and families of morphisms $\gamma_i\colon Z\otimes X_i\to X_i\otimes Z$
such that $\gamma_0$ is given by the unitors and for all $i,j,l\in\Gamma$ and
$t\colon X_l\to X_i\otimes X_j$
```math
(\mathrm{id}_{X_i}\otimes\gamma_j)\circ a_{X_i,Z,X_j}\circ(\gamma_i\otimes\mathrm{id}_{X_j})\circ
a^{-1}_{Z,X_i,X_j}\circ(\mathrm{id}_Z\otimes t)=a_{X_i,X_j,Z}\circ(t\otimes\mathrm{id}_Z)\circ\gamma_l.
```
Both sides are linear in $t$, so it suffices to check this for $t$ in a basis of
$\operatorname{Hom}(X_l,X_i\otimes X_j)$.

```lean-decl
TensorCategory.halfBraidingEquiv
TensorCategory.hexagonFamily_of_span
TensorCategory.familyDecomp_of_simples
```

```result
source: maurer2024computing
item: Lemma 3.1
status: formalized

A half-braiding is determined by its values on the simple objects, and values satisfying the
equations (3.3) define a half-braiding.
```

```result
source: mueger2003subfactors2
item: Lemma 3.3
status: formalized with changes

A half-braiding is determined by its values on the simple objects.
```

The condition with $X_j\cong\mathbf 1$ says that the $\gamma_i$ are natural with respect to
morphisms $X_i\to X_j$. For an object $Y$ choose morphisms $p_m\colon Y\to X_{a(m)}$ and
$q_m\colon X_{a(m)}\to Y$ with $\sum_m q_m\circ p_m=\mathrm{id}_Y$, and put
$\gamma_Y=\sum_m(q_m\otimes\mathrm{id}_Z)\circ\gamma_{a(m)}\circ(\mathrm{id}_Z\otimes p_m)$. Then
$\gamma_Y\circ(\mathrm{id}_Z\otimes f)=(f\otimes\mathrm{id}_Z)\circ\gamma_i$ for every
$f\colon X_i\to Y$, and a morphism out of $Z\otimes Y$ is determined by its composites with all
$\mathrm{id}_Z\otimes f$. This gives that $\gamma$ is natural, unital and satisfies the hexagon, the
last after decomposing $X_i\otimes X_j$. A natural, monoidal and unital family is invertible at
every object with a dual, see [Duals](Center.md#Duals), so $\gamma$ is a half-braiding.

!!! note "Comparison with the literature"
    [mueger2003subfactors2; Lemma 3.3](@citet) has no unit condition and relates the families
    above to natural families satisfying the hexagon, invertible or not. His proof uses that the
    endomorphisms of a simple object are scalars, over an algebraically closed field, to obtain the
    naturality on the simple objects. We obtain it from the unit condition.
    [maurer2024computing; Remark 3.2](@citet) say that the algebraically closed base field plays
    no role in Müger's proof; it is used there for this naturality. Lemma 3.1 of
    [maurer2024computing](@cite) holds over every field, since it contains the unit condition.

## A certificate for the simple objects

The simple objects of $\mathcal Z(\mathcal C)$ can be certified by linear algebra in
$\mathcal Z(\mathcal C)$, a test that finite-dimensional algebras are division algebras, and
arithmetic with the fusion rules of $\mathcal C$. Let $\mathcal C$ be a pivotal fusion
category over $k$ with $\dim(\mathcal C)\neq0$ and simple objects $X_1,\dots,X_n$. For an object $A$
of $\mathcal C$ write $[A:X_i]=\dim_k\operatorname{Hom}_{\mathcal C}(X_i,A)$. The center need not be
split over $k$: a simple object of $\mathcal Z(\mathcal C)$ can have an endomorphism ring larger
than $k$.

**Theorem.** Let $Z_1,\dots,Z_m$ be objects of $\mathcal Z(\mathcal C)$ and
$d_a=\dim_k\operatorname{End}_{\mathcal Z(\mathcal C)}(Z_a)$, such that

1. $\operatorname{End}_{\mathcal Z(\mathcal C)}(Z_a)$ is a division ring for all $a$: $d_a\neq0$, and
   every nonzero endomorphism of $Z_a$ is an isomorphism;
2. $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,Z_b)=0$ for $a\neq b$;
3. $\sum_a\sum_i[F(Z_a):X_i]^2/d_a=\sum_i[F(I(X_i)):X_i]$.

Then $Z_1,\dots,Z_m$ are representatives of the isomorphism classes of simple objects of
$\mathcal Z(\mathcal C)$.

```lean-decl
TensorCategory.Induction.certificate
```

In particular $\mathcal Z(\mathcal C)$ is split if and only if $d_a=1$ for all $a$. In that case
condition 1 holds automatically and 3 reads $\sum_a\sum_i[F(Z_a):X_i]^2=\sum_i[F(I(X_i)):X_i]$.

```lean-decl
TensorCategory.Induction.certificate_split
```

The right side of 3 depends only on $\mathcal C$:
$[F(I(X_i)):X_i]=\sum_j[(X_j\otimes X_i)\otimes X_j^*:X_i]$.

```lean-decl
TensorCategory.Induction.mult_obj
```

By 1 and the semisimplicity of $\mathcal Z(\mathcal C)$ each $Z_a$ is simple, and by 2 the $Z_a$
are pairwise non-isomorphic. By the adjunction $F\dashv I$,
$\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,I(X_i))=[F(Z_a):X_i]$ and
$\dim\operatorname{End}_{\mathcal Z(\mathcal C)}(I(X_i))=[F(I(X_i)):X_i]$. Let $X$ be an object of
$\mathcal Z(\mathcal C)$, $X\cong\bigoplus_pT_p$ with simple $T_p$, and let $c_a$ be the number of
$T_p$ isomorphic to $Z_a$. Then $\dim\operatorname{Hom}(Z_a,X)=c_ad_a$, so
$\sum_a\dim\operatorname{Hom}(Z_a,X)^2/d_a=\sum_ac_a^2d_a$. This is the part of
$\dim\operatorname{End}(X)=\sum_{p,q}\dim\operatorname{Hom}(T_p,T_q)$ coming from the $T_p$ that are
isomorphic to some $Z_a$. Hence
$\sum_a\dim\operatorname{Hom}(Z_a,X)^2/d_a\le\dim\operatorname{End}(X)$, with strict inequality if
$X$ has a simple summand that is not isomorphic to any $Z_a$. Every simple object of
$\mathcal Z(\mathcal C)$ is a summand of some $I(X_i)$, so 3 excludes a simple object that is not
isomorphic to any $Z_a$.

```lean-decl
TensorCategory.simple_of_isIso_of_ne_zero
TensorCategory.sum_sq_div_finrank_le
TensorCategory.Induction.finrank_hom_induced
```

Condition 1 cannot be weakened to a condition on $d_a$ alone: for a simple $Z$, the object
$Z\oplus Z$ satisfies 2 and contributes to 3 exactly as $Z$ does.

The theorem takes the $Z_a$ as objects of $\mathcal Z(\mathcal C)$. A computer program produces
objects $Z_a$ of $\mathcal C$ together with the values $\gamma_{a,i}\colon Z_a\otimes X_i\to
X_i\otimes Z_a$ of their half-braidings on the simple objects. In these terms the certificate reads
as follows. Let $X_{i_0}\cong\mathbf 1$.

**Theorem.** Let $Z_1,\dots,Z_m$ be objects of $\mathcal C$ and
$\gamma_{a,i}\colon Z_a\otimes X_i\to X_i\otimes Z_a$ morphisms. Let $E_a$ be the algebra of
morphisms $f\colon Z_a\to Z_a$ with
$(\mathrm{id}_{X_i}\otimes f)\circ\gamma_{a,i}=\gamma_{a,i}\circ(f\otimes\mathrm{id}_{X_i})$ for all
$i$, and $d_a=\dim_kE_a$. Suppose that

1. the $\gamma_{a,i}$ satisfy the equations of the previous section for $t$ in a basis of each
   $\operatorname{Hom}(X_l,X_i\otimes X_j)$, and $\gamma_{a,i_0}$ is given by the unitors;
2. $E_a$ is a division algebra: $d_a\neq0$, and every nonzero element of $E_a$ is an isomorphism;
3. for $a\neq b$, the only morphism $f\colon Z_a\to Z_b$ with
   $(\mathrm{id}_{X_i}\otimes f)\circ\gamma_{a,i}=\gamma_{b,i}\circ(f\otimes\mathrm{id}_{X_i})$ for
   all $i$ is $0$;
4. $\sum_a\sum_i[Z_a:X_i]^2/d_a=\sum_i[F(I(X_i)):X_i]$.

Then the $\gamma_{a,i}$ extend to unique half-braidings on the $Z_a$, and the resulting objects are
representatives of the isomorphism classes of simple objects of $\mathcal Z(\mathcal C)$. For a
split center, 2 is replaced by $d_a=1$ and 4 by $\sum_a\sum_i[Z_a:X_i]^2=\sum_i[F(I(X_i)):X_i]$.

```lean-decl
TensorCategory.Induction.certificate_of_families
TensorCategory.Induction.certificate_of_families_split
TensorCategory.centerHomEquiv
```

By the previous section the $\gamma_{a,i}$ extend uniquely to half-braidings. A morphism of
$\mathcal C$ between two central objects is a morphism in $\mathcal Z(\mathcal C)$ if it commutes
with the half-braidings at the simple objects, since both sides are natural, and its inverse in
$\mathcal C$ is then a morphism in $\mathcal Z(\mathcal C)$ as well. So 2 and 3 are conditions 1
and 2 of the previous theorem.

## The dimension of the center

**Theorem.** Let $\mathcal C$ be a pivotal fusion category with $\dim(\mathcal C)\neq0$. If
$\mathcal Z(\mathcal C)$ is split, then $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$
[bruguieres2013center; Theorem 2.1](@cite). For every algebraically closed field $K\supseteq k$,
$\dim(\mathcal Z(\mathcal C\boxtimes K))=\dim(\mathcal C)^2$.

```lean-decl
TensorCategory.Center.globalDim_center
TensorCategory.Center.globalDim_center_scalarExt
```

Write $d^*(X)=\dim(X^*)$ for the right dimension. Dimensions and right dimensions in
$\mathcal Z(\mathcal C)$ are computed in $\mathcal C$. Let $R$ run through the simple objects of
$\mathcal Z(\mathcal C)$. By the adjunction $\operatorname{Hom}(R,I(X_i))\cong\operatorname{Hom}(F(R),X_i)$
and semisimplicity, the multiplicity of $R$ in $I(X_i)$ is that of $X_i$ in $F(R)$. Hence
```math
\dim(\mathcal Z(\mathcal C))=\sum_R\dim(R)\,d^*(R)
=\sum_i\dim(X_i)\sum_R[I(X_i):R]\,d^*(R)=\sum_i\dim(X_i)\,d^*(I(X_i)).
```
Since $I(X_i)=\bigoplus_jX_j\otimes X_i\otimes X_j^*$, its right dimension is
$\sum_jd^*(X_j)\,d^*(X_i)\dim(X_j)=\dim(\mathcal C)\,d^*(X_i)$, and the sum is
$\dim(\mathcal C)\sum_i\dim(X_i)\,d^*(X_i)=\dim(\mathcal C)^2$.

The formula $\sum_i\dim(X_i)\dim(X_i^*)$ defines the dimension only for split categories. For
an arbitrary pivotal category with a coend, the dimension is the left dimension of the coend, see
below; for a fusion category the two agree.

### The dimension via the coend

The *coend* of a rigid category $\mathcal D$ is the coend of the functor
$(X,Y)\mapsto X^*\otimes Y$ [bruguieres2013center; Section 3C](@cite): an object $C$ with morphisms
$\iota_X\colon X^*\otimes X\to C$ such that $(f^*\otimes1)\iota_X=(1\otimes f)\iota_Y$ for every
$f\colon X\to Y$, universal with this property. If $\mathcal D$ is pivotal and has a coend, its
dimension is $\dim(\mathcal D)=\dim(C)$ [bruguieres2013center; Section 3D](@cite),
[maurer2024computing; (2.3)](@cite).

**Theorem.** Let $\mathcal D$ be a semisimple rigid category with finitely many simple objects
$X_i$ and finite-dimensional morphism spaces, for instance a weak fusion category.
1. $\bigoplus_iX_i^*\otimes_{\operatorname{End}(X_i)}X_i$ is a coend of $\mathcal D$. Here
   $X_i^*\otimes_{\operatorname{End}(X_i)}X_i$ is the cokernel of the relations $b^*\otimes1-1\otimes b$ on
   $X_i^*\otimes X_i$, for $b$ in a basis of $\operatorname{End}(X_i)$. If $\mathcal D$ is split, the
   coend is $\bigoplus_iX_i^*\otimes X_i$ [maurer2024computing; (2.2)](@cite), and the dimension is
   $\sum_i\dim(X_i)\dim(X_i^*)$ [maurer2024computing; (2.4)](@cite).
2. For a field extension $K/k$ with $\mathcal D\boxtimes K$ abelian, for instance $k$ perfect, the
   image of the coend of $\mathcal D$ is a coend of $\mathcal D\boxtimes K$. Hence the dimension of
   $\mathcal D\boxtimes K$ is the image of that of $\mathcal D$.
3. Let $\mathcal C$ be a spherical fusion category over a perfect field with $\dim(\mathcal C)\neq0$.
   Then $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$ [bruguieres2013center; Theorem 2.1](@cite).

```lean-decl
TensorCategory.dualTensor
TensorCategory.coendDim
TensorCategory.coendDim_eq
TensorCategory.Weak.isColimitCowedge
TensorCategory.Weak.hasCoend
TensorCategory.Split.isColimitCowedge
TensorCategory.Split.coendDim_eq_globalDim
TensorCategory.ScalarExt.isColimitCowedgeK
TensorCategory.ScalarExt.coendDim_scalarExt
TensorCategory.globalDim_eq_of_equivalence
TensorCategory.coendDim_center
```

```result
source: bruguieres2013center
item: Sections 3C and 3D
status: formalized

The coend of a rigid category and the dimension of a pivotal category with a coend.
```

```result
source: maurer2024computing
item: Sections 2.2 and 2.3
status: formalized

The coend of a fusion category and of a weak fusion category, and the dimension defined by the
coend.
```

The structure morphism at an object $X$ is $\sum_{i,a}(v_a^*\otimes u_a)$ followed by the projection
to the summand $i$, for dual bases $v_a\colon X_i\to X$, $u_a\colon X\to X_i$ from a decomposition of
$X$. It satisfies the coend condition because the relations make $(v,u)\mapsto v^*\otimes u$
balanced over $\operatorname{End}(X_i)$. A cowedge $(E,\kappa)$ factors through the coend by the
maps induced by $\kappa_{X_i}$, which kill the relations. For part 2, the projections onto
$X_i^*\otimes_{\operatorname{End}(X_i)}X_i$ split in $\mathcal D$, and the complement of the splitting
factors through the relations, which every cowedge of $\mathcal D\boxtimes K$ kills. For part 3,
let $K$ be an algebraic closure of $k$. By part 2, $\dim(\mathcal Z(\mathcal C))$ maps to
$\dim(\mathcal Z(\mathcal C)\boxtimes K)$. This category is split, and by part 1 its dimension is
$\sum_i\dim(X_i)^2$ over its simple objects. The equivalence
$\mathcal Z(\mathcal C)\boxtimes K\simeq\mathcal Z(\mathcal C\boxtimes K)$ preserves dimensions of
objects, so this is $\dim(\mathcal Z(\mathcal C\boxtimes K))=\dim(\mathcal C)^2$ by the theorem
above.

!!! note "Comparison with the literature"
    [bruguieres2013center; Section 3C](@citet) use the functor $(X,Y)\mapsto{}^\vee X\otimes Y$ with
    EGNO's right dual, and [maurer2024computing; (2.2)](@citet) write the coend of a fusion category
    as $\bigoplus_iX_i\otimes X_i^*$. We use Mathlib's right dual $X^*$, which is EGNO's left dual.
    The coends are isomorphic via the pivotal structure, and the dimension is the same. MT define
    the dimension through the coend for spherical categories; part 3 assumes $\mathcal C$ spherical
    for this reason and because the proof uses that $\mathcal Z(\mathcal C)\boxtimes K$ is
    spherical. [bruguieres2013center; Theorem 2.1](@citet) prove part 3 for pivotal fusion
    categories over any commutative ring, without a condition on $\dim(\mathcal C)$.
