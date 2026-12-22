```result
source: EGNO
item: Definition 7.13.1
status: formalized
lean: TensorCategory.Center.halfBraiding_hexagon

The Drinfeld center $\mathcal Z(\mathcal C)$. Our half-braidings are the inverses of those of EGNO.
```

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

```result
source: EGNO
item: Proposition 8.5.1
status: formalized
lean: TensorCategory.Center.braiding_hom_f

The braiding of $\mathcal Z(\mathcal C)$. Under the identification of the half-braidings it is the
reverse of ours.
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

## Linear and abelian structure

Let $\mathcal C$ be a $k$-linear abelian monoidal category in which every object has a left and
a right dual and $\otimes$ is $k$-bilinear on morphisms.

```result
source: bruguieres2013center
item: Section 1J
status: formalized
lean: TensorCategory.Center.linear
lean: TensorCategory.Center.monoidalLinear
lean: TensorCategory.Center.abelian
lean: TensorCategory.Center.faithful_forget
lean: TensorCategory.Center.linear_forget
lean: TensorCategory.Center.preservesFiniteLimits_forget
lean: TensorCategory.Center.preservesFiniteColimits_forget

$\mathcal Z(\mathcal C)$ is a $k$-linear abelian monoidal category, the forgetful functor is
$k$-linear, faithful and exact.
```

```result
source: EGNO
item: Exercise 7.13.7
status: formalized
lean: TensorCategory.Center.linear
lean: TensorCategory.Center.monoidalLinear
lean: TensorCategory.Center.abelian
lean: TensorCategory.Center.faithful_forget
lean: TensorCategory.Center.linear_forget
lean: TensorCategory.Center.preservesFiniteLimits_forget
lean: TensorCategory.Center.preservesFiniteColimits_forget

The center of an indecomposable multitensor category is abelian.
```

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

```result
source: EGNO
item: Section 7.13
status: formalized
lean: TensorCategory.Center.dualHalfBraiding
lean: TensorCategory.Center.leftHalfBraiding
lean: TensorCategory.Center.rigidCategory

$\mathcal Z(\mathcal C)$ is rigid.
```

**Theorem.** $\mathcal Z(\mathcal C)$ is rigid, and the forgetful functor maps the duals of
$\mathcal Z(\mathcal C)$ to those of $\mathcal C$.

```lean-decl
TensorCategory.Center.dualHalfBraiding
TensorCategory.Center.leftHalfBraiding
TensorCategory.Center.rigidCategory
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

```result
source: EGNO
item: Exercise 7.13.6
status: formalized
lean: TensorCategory.Center.pivot_comm
lean: TensorCategory.Center.pivotalCategory

A pivotal structure on $\mathcal C$ gives a pivotal structure on $\mathcal Z(\mathcal C)$.
```

```result
source: bruguieres2013center
item: Section 1J
status: formalized
lean: TensorCategory.Center.leftTrace_f
lean: TensorCategory.Center.rightTrace_f
lean: TensorCategory.Center.leftDim_f

The forgetful functor $\mathcal Z(\mathcal C)\to\mathcal C$ preserves traces and dimensions.
```

```result
source: maurer2024computing
item: Theorem 2.1
sort: 2.1.2
status: formalized with correction
lean: TensorCategory.Center.isSpherical

$\mathcal Z(\mathcal C)$ is pre-modular. Corrected: its pivotal structure is spherical if $\mathcal C$
is.
```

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
