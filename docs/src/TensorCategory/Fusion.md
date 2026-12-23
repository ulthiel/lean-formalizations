# Fusion categories

Fusion categories are usually defined over an algebraically closed field. Over an arbitrary field
one has to decide whether the endomorphism ring of a simple object must be the ground field. We
keep both variants: fusion categories require it for every simple object, weak fusion categories
only for the unit object.

Let $k$ be a field and let $\mathcal C$ be a $k$-linear abelian category.

```result
source: EGNO
item: Definition 1.5.1
status: formalized
lean: TensorCategory.IsSemisimple

Semisimple categories.
```

## Semisimple and split categories

The category $\mathcal C$ is *semisimple* if every object is a finite direct sum of
simple objects [EGNO; Definition 1.5.1](@cite).

```lean-decl
TensorCategory.IsSemisimple
```

We will also need that there are only finitely many simple objects up to isomorphism.

```lean-decl
TensorCategory.HasFinitelyManySimples
```

An object $X$ is *scalar* if the canonical map
```math
k\longrightarrow\operatorname{End}(X),\qquad a\longmapsto a\cdot\operatorname{id}_X,
```
is bijective. The category is *split* if all simple objects are scalar
[EGNO; Section 4.16](@cite), [maurer2024computing; Section 2.1](@cite).

```lean-decl
TensorCategory.IsScalar
TensorCategory.IsSplit
```

**Lemma.** In a semisimple category every scalar object is simple.

```lean-decl
TensorCategory.IsScalar.simple
```

```result
source: EGNO
item: Section 4.16
status: formalized
lean: TensorCategory.IsWeakMultifusion
lean: TensorCategory.IsWeakFusion

Fusion categories over an arbitrary field; these are our weak fusion categories.
```

```result
source: maurer2024computing
item: Section 2.1
status: formalized with correction
lean: TensorCategory.IsMultifusion
lean: TensorCategory.IsFusion

Split categories and (weak) fusion categories.
```

## Definitions

Now, suppose that $\mathcal C$ is in addition a rigid monoidal category and that the
tensor product is $k$-bilinear on morphisms. Then $\mathcal C$ is called

- *weak multifusion* if it is semisimple, has only finitely many simple objects up to
  isomorphism, and all Hom-spaces are finite-dimensional;
- *weak fusion* if it is weak multifusion and the unit object $\mathbf 1$ is scalar, that is,
  $\operatorname{End}(\mathbf 1)=k$;
- *multifusion* if it is weak multifusion and split;
- *fusion* if it is weak fusion and split.

A weak fusion category is a fusion category in the sense of [EGNO; Section 4.16](@citet), a
fusion category is one in the sense of [bruguieres2013center; Section 1G](@citet). The word
weak refers to splitness: the
Grothendieck ring of a weak fusion category is a weak fusion ring, see
[EGNO; Section 3.8](@citet).

```lean-decl
TensorCategory.IsWeakMultifusion
TensorCategory.IsWeakFusion
TensorCategory.IsMultifusion
TensorCategory.IsFusion
```

```result
source: EGNO
item: Example 4.1.2
status: formalized
lean: TensorCategory.Vec.isFusion

Finite-dimensional vector spaces form a fusion category.
```

**Example.** The category of finite-dimensional vector spaces over $k$ is a fusion
category [EGNO; Example 4.1.2](@cite).

```lean-decl
TensorCategory.Vec.isFusion
```

## Comparison with the literature

[EGNO; Definition 4.1.1](@citet) define a multifusion category as a finite semisimple
multitensor category, and a fusion category as a multifusion category with
$\operatorname{End}(\mathbf 1)\cong k$. They assume that $k$ is algebraically closed. In
this case the definitions agree with ours by the following two theorems.

```result
source: EGNO
item: Definition 4.1.1
status: formalized
lean: TensorCategory.isWeakFusion_iff_isFusion

Multifusion and fusion categories; over an algebraically closed field they agree with ours.
```

**Theorem.** If $k$ is algebraically closed, then $\mathcal C$ is weak fusion if and
only if it is fusion.

```lean-decl
TensorCategory.isWeakFusion_iff_isFusion
```

**Theorem.** The category $\mathcal C$ is fusion if and only if it is multifusion and
$\mathbf 1$ is scalar.

```lean-decl
TensorCategory.isFusion_iff
```

Over an arbitrary field, there are the following differences.

- [EGNO; Section 4.16](@citet) use the wording of their Definition 4.1.1. So, there a
  fusion category need not be split. In our terminology, this is a weak fusion category.
  For example, the category of real representations of a cyclic group of order three is
  of this kind, and it is not a fusion category in our sense.
- [sanford2025fusion; Definition 2.9](@citet) only requires that $\mathbf 1$ is simple. Then $\operatorname{End}(\mathbf 1)$ is a field
  that may be larger than $k$. For example, let $L/k$ be a finite separable field extension
  with $L\ne k$. The finite-dimensional $L$-bimodules on which $k$ acts in the same way from
  both sides form such a category with the tensor product over $L$, and
  $\operatorname{End}(\mathbf 1)=L$. We exclude this, as EGNO and
  [bruguieres2013center; Section 1G](@citet) do; with it, scalar extension does not
  preserve the simplicity of $\mathbf 1$.
- Over an imperfect field, some authors require in addition that the category is
  separable, see [sanford2025fusion; Definition 2.9](@citet). We do not.

The examples in this list are not formalized.

```correction
source: maurer2024computing
item: Section 2.1
status: formalized

The definition of a weak fusion category only requires that $\mathbf 1$ is simple. But (5.3) uses
$\operatorname{End}(\mathbf 1)=k$ for weak fusion categories, and Section 5.1 needs it: for
$\mathcal C=\operatorname{Vec}_{\mathbb Q(i)}$ over $\mathbb Q$ the unit is simple with
$\operatorname{End}(\mathbf 1)=\mathbb Q(i)$, and $\mathcal C\boxtimes\mathbb Q(i)$ has a unit with
two simple summands, since $\mathbb Q(i)\otimes_{\mathbb Q}\mathbb Q(i)\cong\mathbb Q(i)^2$. The
definition should require $\operatorname{End}(\mathbf 1)=k$, as [EGNO; Section 4.16](@citet) and
[bruguieres2013center; Section 1G](@citet) do; this is the definition used here. It does not exclude
non-split categories such as the representations of a finite group over $\mathbb Q$. The example is
not formalized.
```
