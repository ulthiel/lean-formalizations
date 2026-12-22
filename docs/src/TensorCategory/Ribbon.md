# Ribbon categories

A ribbon structure on a braided rigid category is a twist compatible with duality. Braided fusion
categories with a ribbon structure are the pre-modular categories, and Vafa's theorem says that
the twists of their simple objects are roots of unity.

Let $\mathcal C$ be a braided monoidal category with braiding $c$.

```result
source: EGNO
item: Definition 8.10.1
status: formalized
lean: TensorCategory.TwistStructure
lean: TensorCategory.RibbonStructure

Twists and ribbon structures.
```

```result
source: EGNO
item: Definition 8.13.1
status: formalized
lean: TensorCategory.TwistStructure
lean: TensorCategory.RibbonStructure

Pre-modular categories.
```

## Twists

A *twist* on $\mathcal C$ is an automorphism $\theta$ of the identity functor of
$\mathcal C$ such that
```math
\theta_{X\otimes Y}=(\theta_X\otimes\theta_Y)\circ c_{Y,X}\circ c_{X,Y}
```
for all objects $X,Y$. If $\mathcal C$ is rigid, a twist is a *ribbon structure* if
$(\theta_X)^*=\theta_{X^*}$ for all $X$ [EGNO; Definition 8.10.1](@cite).

```lean-decl
TensorCategory.TwistStructure
TensorCategory.RibbonStructure
```

A *pre-modular category* is a fusion category with a braiding and a ribbon structure
[EGNO; Definition 8.13.1](@cite). In Lean, these are separate assumptions.

## Vafa's theorem

Let $\mathcal C$ be a multifusion category over a field $k$ with a braiding and a ribbon structure.
Since $\mathcal C$ is split, $\theta_X$ is a scalar for every simple object $X$.

```result
source: EGNO
item: Corollary 8.18.2 (i)
status: formalized with changes
lean: TensorCategory.vafa

Vafa's theorem: the twists of the simple objects are roots of unity. Formalized over an arbitrary
field without a bound on the order.
```

**Theorem** (Vafa). There is $N\ge1$ such that $\theta_X^N=1$ for all simple objects $X$.

```lean-decl
TensorCategory.vafa
```

**Corollary.** For every simple object $X$ the automorphism $c_{X,X}$ is of finite order.

```lean-decl
TensorCategory.exists_braiding_pow
```

!!! note "Difference to EGNO"
    The theorem is part of [EGNO; Corollary 8.18.2(i)](@citet). There, the ground field is
    algebraically closed of characteristic zero, and the order is bounded in terms of the
    dimension of $\mathcal C$. We do not bound the order, but $k$ is an arbitrary field and the
    unit object need not be simple.

```result
source: EGNO
item: Theorem 8.18.1
status: formalized
lean: TensorCategory.anderson_moore_vafa

The formula of Anderson, Moore and Vafa.
```

The proof uses the following formula. For objects $R,A,B,D$ on which the twist is a
scalar, let $m=\dim_k\operatorname{Hom}(R,(A\otimes B)\otimes D)$. Then
```math
(\theta_R\theta_A\theta_B\theta_D)^m=
\det(\theta_{A\otimes D}\otimes\operatorname{id}_B)\,
\det(\operatorname{id}_A\otimes\theta_{B\otimes D})\,
\det(\theta_{A\otimes B}\otimes\operatorname{id}_D),
```
where the determinants are those of the operators on the spaces of morphisms from $R$. For simple
objects this is the formula of Anderson, Moore, and Vafa
[EGNO; Theorem 8.18.1](@cite).

```lean-decl
TensorCategory.anderson_moore_vafa
```

We apply it to $\operatorname{Hom}(X,(X\otimes X^*)\otimes X)$. The space is nonzero and the left hand side is
$\theta_X^{4m}$. Every determinant on the right hand side is a product of $m$ twists
of simple objects. Suppose that some twist is not a root of unity. Then there is a group morphism
$\varphi\colon k^\times\to\mathbb Q$ which is nonzero on it. For a simple object $X$ for which
$M=|\varphi(\theta_X)|$ is maximal, we get $4mM\le3mM$. This is a contradiction.
