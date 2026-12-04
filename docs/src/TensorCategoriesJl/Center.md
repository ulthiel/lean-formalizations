# The center

This page gives conditions on the output of the computation of the center in
[TensorCategories.jl](https://github.com/TensorCategories/TensorCategories.jl) that can be checked
by linear algebra and integer arithmetic, and proves that they imply that the output is correct.
The search itself, including the decomposition of objects, is not certified. The conventions are
those of [Conventions](../TensorCategory/Conventions.md).

Let $\mathcal C$ be a pivotal fusion category over a field $k$ with $\dim(\mathcal C)\neq0$, let
$X_1,\dots,X_n$ be its simple objects up to isomorphism, $F\colon\mathcal Z(\mathcal C)\to\mathcal C$
the forgetful functor and $I$ the induction functor, see [The center](../TensorCategory/Center.md).
For an object $A$ of $\mathcal C$ write $[A:X_i]=\dim_k\operatorname{Hom}_{\mathcal C}(X_i,A)$.

## The checking recipe

**Theorem.** Let $Z_1,\dots,Z_m$ be objects of $\mathcal Z(\mathcal C)$ such that

1. $\dim_k\operatorname{End}_{\mathcal Z(\mathcal C)}(Z_a)=1$ for all $a$;
2. $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,Z_b)=0$ for $a\neq b$;
3. $\sum_a\sum_i[F(Z_a):X_i]^2=\sum_i[F(I(X_i)):X_i]$.

Then $Z_1,\dots,Z_m$ are representatives of the isomorphism classes of simple objects of
$\mathcal Z(\mathcal C)$. In particular $\mathcal Z(\mathcal C)$ is split.

```lean-decl
TensorCategory.Induction.certificate
```

The right side of 3 is computed from $\mathcal C$ alone, since
$F(I(X_i))=\bigoplus_j(X_j\otimes X_i)\otimes X_j^*$, so
$[F(I(X_i)):X_i]=\sum_j[(X_j\otimes X_i)\otimes X_j^*:X_i]$.

```lean-decl
TensorCategory.Induction.mult_obj
```

The proof: by 1 and the semisimplicity of $\mathcal Z(\mathcal C)$ each $Z_a$ is simple, and by 2
the $Z_a$ are pairwise non-isomorphic. By the adjunction $F\dashv I$,
$\dim\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z_a,I(X_i))=[F(Z_a):X_i]$ and
$\dim\operatorname{End}_{\mathcal Z(\mathcal C)}(I(X_i))=[F(I(X_i)):X_i]$. For every object $X$ of
$\mathcal Z(\mathcal C)$,
$\sum_a\dim\operatorname{Hom}(Z_a,X)^2\le\dim\operatorname{End}(X)$, with strict inequality if $X$
has a simple summand that is not isomorphic to any $Z_a$. Every simple object of
$\mathcal Z(\mathcal C)$ is a subobject of some $I(X_i)$
[maurer2024computing; Lemma 4.2](@cite), so 3 excludes a simple object that is not isomorphic to
any $Z_a$.

```lean-decl
TensorCategory.simple_of_finrank_end_eq_one
TensorCategory.sum_sq_finrank_le
TensorCategory.Induction.finrank_hom_induced
```

## Implementation

Each condition is to be checked by one function of TensorCategories.jl. The Hom-spaces in 1 and 2
are Hom-spaces in $\mathcal Z(\mathcal C)$, that is, solutions of the linear equations
$\gamma_Y(W)\circ(f\otimes\operatorname{id}_W)=(\operatorname{id}_W\otimes f)\circ\gamma_X(W)$ for
the simple objects $W$ of $\mathcal C$ [maurer2024computing; Section 4.3](@cite).

| Condition | Lean hypothesis | TensorCategories.jl |
|:--|:--|:--|
| 1 | `hEnd` | not yet implemented |
| 2 | `hHom` | not yet implemented |
| 3 | `hcount` | not yet implemented |

## Not covered

* In the theorem the $Z_a$ are objects of $\mathcal Z(\mathcal C)$. TensorCategories.jl gives a
  half-braiding by its values on the simple objects of $\mathcal C$. That these values satisfy
  the equations (3.3) of [maurer2024computing](@cite) and therefore define a half-braiding is
  [maurer2024computing; Lemma 3.1](@cite), which is not yet formalized.
* The recipe assumes that the input $\mathcal C$ is a pivotal fusion category with
  $\dim(\mathcal C)\neq0$. Checking the input is not part of the recipe.
