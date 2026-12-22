# The dimension of the center

The dimension of the center of a pivotal fusion category $\mathcal C$ is $\dim(\mathcal C)^2$
[bruguieres2013center; Theorem 2.1](@cite). If $\mathcal Z(\mathcal C)$ is split, this follows
from the formula $\dim=\sum\dim(X)\dim(X^*)$ over the simple objects and the induction functor.
In general, $\mathcal Z(\mathcal C)$ need not be split, and its dimension is defined through a
coend; we reduce this case to the split one by scalar extension, see
[Scalar extension](ScalarExtension.md).

**Theorem.** Let $\mathcal C$ be a pivotal fusion category with $\dim(\mathcal C)\neq0$. If
$\mathcal Z(\mathcal C)$ is split, then $\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$
[bruguieres2013center; Theorem 2.1](@cite). For every algebraically closed field $K\supseteq k$,
$\dim(\mathcal Z(\mathcal C\boxtimes K))=\dim(\mathcal C)^2$.

```lean-decl
TensorCategory.Center.globalDim_center
TensorCategory.Center.globalDim_center_scalarExt
```

Write $d^*(X)=\dim(X^*)$ for the right dimension. Dimensions and right dimensions in
$\mathcal Z(\mathcal C)$ are computed in $\mathcal C$. Let $X_i$ and $R$ run through the simple
objects of $\mathcal C$ and of $\mathcal Z(\mathcal C)$, and let $[A:B]$ be the multiplicity of
$B$ in $A$. By the adjunction $\operatorname{Hom}(R,I(X_i))\cong\operatorname{Hom}(F(R),X_i)$
and semisimplicity, the multiplicity of $R$ in $I(X_i)$ is that of $X_i$ in $F(R)$. Hence
```math
\dim(\mathcal Z(\mathcal C))=\sum_R\dim(R)\,d^*(R)
=\sum_i\dim(X_i)\sum_R[I(X_i):R]\,d^*(R)=\sum_i\dim(X_i)\,d^*(I(X_i)).
```
Since $I(X_i)=\bigoplus_jX_j\otimes X_i\otimes X_j^*$, its right dimension is
$\sum_jd^*(X_j)\,d^*(X_i)\dim(X_j)=\dim(\mathcal C)\,d^*(X_i)$, and the sum is
$\dim(\mathcal C)\sum_i\dim(X_i)\,d^*(X_i)=\dim(\mathcal C)^2$.

## The dimension via the coend

The *coend* of a rigid category $\mathcal D$ is the coend of the functor
$(X,Y)\mapsto X^*\otimes Y$ [bruguieres2013center; Section 3C](@cite): an object $C$ with morphisms
$\iota_X\colon X^*\otimes X\to C$ such that $(f^*\otimes1)\iota_X=(1\otimes f)\iota_Y$ for every
$f\colon X\to Y$, universal with this property. If $\mathcal D$ is pivotal and has a coend, its
dimension is $\dim(\mathcal D)=\dim(C)$ [bruguieres2013center; Section 3D](@cite),
[maurer2024computing; (2.3)](@cite).

```result
source: bruguieres2013center
item: Sections 3C and 3D
status: formalized
lean: TensorCategory.dualTensor
lean: TensorCategory.coendDim
lean: TensorCategory.coendDim_eq

The coend of a rigid category and the dimension of a pivotal category with a coend.
```

```result
source: maurer2024computing
item: Sections 2.2 and 2.3
status: formalized
lean: TensorCategory.Weak.isColimitCowedge
lean: TensorCategory.Weak.hasCoend
lean: TensorCategory.Split.isColimitCowedge
lean: TensorCategory.Split.coendDim_eq_globalDim

The coend of a fusion category and of a weak fusion category, and the dimension defined by the
coend.
```

```result
source: bruguieres2013center
item: Theorem 2.1
sort: 2.1.2
status: formalized with changes
lean: TensorCategory.coendDim_center

$\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$. Formalized for spherical $\mathcal C$ over a perfect
field instead of pivotal $\mathcal C$ over a commutative ring.
```

```result
source: maurer2024computing
item: Theorem 2.1
sort: 2.1.3
status: formalized with changes
lean: TensorCategory.coendDim_center

$\dim(\mathcal Z(\mathcal C))=\dim(\mathcal C)^2$. Formalized for spherical $\mathcal C$ over a perfect
field.
```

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
TensorCategory.coendDim
TensorCategory.Weak.isColimitCowedge
TensorCategory.ScalarExt.coendDim_scalarExt
TensorCategory.coendDim_center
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

!!! note "Difference to Bruguières–Virelizier"
    [bruguieres2013center; Theorem 2.1](@citet) prove part 3 for pivotal fusion categories over any
    commutative ring, without a condition on $\dim(\mathcal C)$. Part 3 assumes in addition that
    $\mathcal C$ is spherical, $k$ perfect and $\dim(\mathcal C)\neq0$. Sphericity is used because
    the proof needs $\mathcal Z(\mathcal C)\boxtimes K$ to be spherical; [maurer2024computing](@citet)
    define the dimension through the coend for spherical categories.

!!! note "Comparison with the literature"
    [bruguieres2013center; Section 3C](@citet) use the functor $(X,Y)\mapsto{}^\vee X\otimes Y$ with
    EGNO's right dual, and [maurer2024computing; (2.2)](@citet) write the coend of a fusion category
    as $\bigoplus_iX_i\otimes X_i^*$. We use Mathlib's right dual $X^*$, which is EGNO's left dual.
    The coends are isomorphic via the pivotal structure, and the dimension is the same.
