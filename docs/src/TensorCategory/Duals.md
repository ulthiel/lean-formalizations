# Duals

Duals underlie rigid, pivotal and fusion categories. This page fixes the names of left and right
duals, which differ from Mathlib's, and shows that the duals of a simple object are simple.

Let $\mathcal C$ be a monoidal category with associator $a$ and unit constraints $l$, $r$, see
[Conventions](Conventions.md).

```result
source: EGNO
item: Definition 2.10.1
status: formalized
lean: TensorCategory.leftDual
lean: TensorCategory.ev
lean: TensorCategory.coev

Left duals.
```

## Left duals

A *left dual* of an object $X$ is an object $X^*$ together with morphisms
```math
\operatorname{ev}_X\colon X^*\otimes X\longrightarrow\mathbf 1,\qquad
\operatorname{coev}_X\colon\mathbf 1\longrightarrow X\otimes X^*,
```
the *evaluation* and the *coevaluation*, such that the triangle identities below
hold [EGNO; Definition 2.10.1](@cite).

```lean-decl
TensorCategory.leftDual
TensorCategory.ev
TensorCategory.coev
```

The triangle identities are
```math
(\operatorname{id}_X\otimes\operatorname{ev}_X)\circ a_{X,X^*,X}\circ
(\operatorname{coev}_X\otimes\operatorname{id}_X)=r_X^{-1}\circ l_X
```
and
```math
(\operatorname{ev}_X\otimes\operatorname{id}_{X^*})\circ a^{-1}_{X^*,X,X^*}\circ
(\operatorname{id}_{X^*}\otimes\operatorname{coev}_X)=l_{X^*}^{-1}\circ r_{X^*}.
```
If the units are strict, the right hand sides are the identity.

```lean-decl
TensorCategory.coev_ev
TensorCategory.ev_coev
```

```result
source: EGNO
item: Definition 2.10.2
status: formalized
lean: TensorCategory.rightDual
lean: TensorCategory.rightEv
lean: TensorCategory.rightCoev

Right duals.
```

## Right duals

A *right dual* of $X$ is an object ${}^*X$ together with morphisms
```math
X\otimes{}^*X\longrightarrow\mathbf 1,\qquad
\mathbf 1\longrightarrow{}^*X\otimes X
```
satisfying the analogous identities [EGNO; Definition 2.10.2](@cite).

```lean-decl
TensorCategory.rightDual
TensorCategory.rightEv
TensorCategory.rightCoev
```

The names refer to the position of the dual in the evaluation: in $X^*\otimes X\to\mathbf 1$ the
left dual stands to the left of $X$, in $X\otimes{}^*X\to\mathbf 1$ the right dual stands to the
right. The star is placed on the opposite side, the one facing $X$ in the evaluation.

```result
source: EGNO
item: Definition 2.10.11
status: formalized
lean: CategoryTheory.RigidCategory

Rigid monoidal categories.
```

A monoidal category is *rigid* if every object has a left and a right dual
[EGNO; Definition 2.10.11](@cite). In Lean, duals are chosen. This is no restriction,
since duals are unique up to unique isomorphism.

!!! warning "Difference to Mathlib"
    Mathlib calls $X^*$ the right dual of $X$, and it calls ${}^*X$ the left dual. The
    objects are the same, only the names are different: Mathlib names a dual by its position in
    the coevaluation.

## Duals of simple objects

**Theorem.** Let $\mathcal C$ be a rigid monoidal category which is abelian and in which the
tensor product is additive. Let $X^*$ be a left dual of $X$. Then $X$ is simple if and only if
$X^*$ is simple. In particular, both duals of a simple object are simple.

```lean-decl
TensorCategory.simple_iff_of_exactPairing
TensorCategory.simple_leftDual
TensorCategory.simple_rightDual
```

The proof uses mates. If $X^*$ and $Y^*$ are left duals of $X$ and $Y$, then every morphism
$f\colon X\to Y$ has a mate $f^*\colon Y^*\to X^*$, and $(g\circ f)^*=f^*\circ g^*$. The map
$f\mapsto f^*$ is bijective. Its inverse is given by mates with respect to right duals, since $X$
is a right dual of $X^*$. Hence, a subobject $Z\hookrightarrow X^*$ is the mate of an epimorphism
$X\to{}^*Z$, and a subobject $Z\hookrightarrow X$ has as mate an epimorphism $X^*\to Z^*$.
