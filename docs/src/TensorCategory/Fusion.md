# Fusion categories

Fusion categories are the semisimple rigid monoidal categories with finitely many simple objects
and a simple unit object. They are usually defined over an algebraically closed field
[EGNO; Definition 4.1.1](@cite). Over an arbitrary field one has to decide whether the
endomorphism ring of a simple object must be the ground field. This page keeps both variants:
fusion categories require it for every simple object, weak fusion categories only for the unit
object, and the two agree over an algebraically closed field.

## Setting

Let $k$ be a field and let $\mathcal C$ be a $k$-linear abelian category.

## Semisimple and split categories

Splitness replaces the assumption that $k$ is algebraically closed.

**Definition.** The category $\mathcal C$ is *semisimple* if every object is a finite direct sum
of simple objects. An object $X$ is *scalar* if the canonical map
$k\to\operatorname{End}(X)$, $a\mapsto a\cdot\operatorname{id}_X$, is bijective, and
$\mathcal C$ is *split* if all simple objects are scalar.

Semisimplicity is [EGNO; Definition 1.5.1](@cite), splitness is
[maurer2024computing; Section 2.1](@cite); see also [EGNO; Section 4.16](@cite). In a semisimple
category every scalar object is simple.

```lean-decl
TensorCategory.IsSemisimple
TensorCategory.IsSplit
TensorCategory.IsScalar.simple
```

## Fusion and weak fusion categories

**Definition.** Suppose that $\mathcal C$ is in addition a rigid monoidal category whose tensor
product is $k$-bilinear on morphisms. Then $\mathcal C$ is

1. *weak multifusion* if it is semisimple, has only finitely many simple objects up to
   isomorphism, and all Hom-spaces are finite-dimensional;
2. *weak fusion* if it is weak multifusion and the unit object $\mathbf 1$ is scalar, that is,
   $\operatorname{End}(\mathbf 1)=k$;
3. *multifusion* if it is weak multifusion and split;
4. *fusion* if it is weak fusion and split.

Fusion categories are those of [bruguieres2013center; Section 1G](@cite) and
[maurer2024computing; Section 2.1](@cite). Weak fusion categories are the fusion categories of
[EGNO; Section 4.16](@cite) over an arbitrary field, renamed; see the
[comment](../Literature/EGNO.md#comment-section-4.16). They correct the weak fusion categories of
[maurer2024computing; Section 2.1](@cite), which require only that $\mathbf 1$ is simple; see the
[correction](../Literature/maurer2024computing.md#correction-section-2.1). The word weak refers to splitness: the
Grothendieck ring of a weak fusion category is a weak fusion ring in the sense of
[EGNO; Section 3.8](@cite). The category of finite-dimensional vector spaces over $k$ is a fusion
category [EGNO; Example 4.1.2](@cite).

```lean-decl
TensorCategory.IsWeakFusion
TensorCategory.IsFusion
TensorCategory.Vec.isFusion
```

## Fusion categories over algebraically closed fields

Over an algebraically closed field the two notions agree, and they are the fusion categories of
[EGNO; Definition 4.1.1](@cite).

**Proposition.** Let $\mathcal C$ be as in the previous definition.

1. If $k$ is algebraically closed, then $\mathcal C$ is weak fusion if and only if it is fusion.
2. $\mathcal C$ is fusion if and only if it is multifusion and $\mathbf 1$ is scalar.

Part 1 is noted in [maurer2024computing; Section 2.1](@cite).

```lean-decl
TensorCategory.isWeakFusion_iff_isFusion
TensorCategory.isFusion_iff
```

*Idea of the proof.* Over an algebraically closed field, the endomorphism ring of a simple object
is a finite-dimensional division algebra over $k$, hence $k$.
