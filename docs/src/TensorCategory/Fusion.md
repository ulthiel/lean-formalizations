# Fusion categories

Fusion categories are usually defined over an algebraically closed field. Over an arbitrary field
one has to decide whether the endomorphism ring of a simple object must be the ground field. We
keep both variants: fusion categories require it for every simple object, weak fusion categories
only for the unit object.

Let $k$ be a field and let $\mathcal C$ be a $k$-linear abelian category.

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

## Definitions

Now, suppose that $\mathcal C$ is in addition a rigid monoidal category and that the
tensor product is $k$-bilinear on morphisms. Then $\mathcal C$ is called

- *weak multifusion* if it is semisimple, has only finitely many simple objects up to
  isomorphism, and all Hom-spaces are finite-dimensional;
- *weak fusion* if it is weak multifusion and the unit object $\mathbf 1$ is scalar, that is,
  $\operatorname{End}(\mathbf 1)=k$;
- *multifusion* if it is weak multifusion and split;
- *fusion* if it is weak fusion and split.

Weak fusion categories are the fusion categories of [EGNO; Section 4.16](@cite) over an arbitrary
field, renamed (see the [comment](../Literature/EGNO.md#comment-section-4.16)); fusion categories
are those of [bruguieres2013center; Section 1G](@cite). The word weak refers to splitness: the
Grothendieck ring of a weak fusion category is a weak fusion ring, see
[EGNO; Section 3.8](@citet).

```lean-decl
TensorCategory.IsWeakMultifusion
TensorCategory.IsWeakFusion
TensorCategory.IsMultifusion
TensorCategory.IsFusion
```

**Example.** The category of finite-dimensional vector spaces over $k$ is a fusion
category [EGNO; Example 4.1.2](@cite).

```lean-decl
TensorCategory.Vec.isFusion
```

## Algebraically closed fields

If $k$ is algebraically closed, weak fusion and fusion categories agree, and they are the fusion
categories of [EGNO; Definition 4.1.1](@cite).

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
