# Frobenius–Perron dimension

The Frobenius–Perron dimension assigns to every object of a fusion category a positive real
number, multiplicative under the tensor product. It is defined for fusion rings and passed to
fusion categories through the Grothendieck ring. The definitions and results are those of
[EGNO; Sections 3.2 and 3.3](@cite), over an arbitrary field.

## Setting

Let $A$ be a fusion ring with basis $(b_i)_{i\in I}$, unit $b_e$ and structure constants
$N_{ij}^l$, as on the page [The Grothendieck ring](GrothendieckRing.md#Multifusion-rings). Let
$N_i$ be the matrix $(N_{ij}^l)_{l,j}$ of left multiplication by $b_i$; its entries are
nonnegative.

## The Frobenius–Perron theorem for symmetric matrices

The existence of the Frobenius–Perron dimension rests on a Perron vector. For a fusion ring, the
matrix of right multiplication by $\sum_i b_i$ is symmetric with strictly positive entries, so the
following special case of the Frobenius–Perron theorem suffices.

**Theorem.** Let $M$ be a real symmetric matrix with strictly positive entries. Then $M$ has a
positive eigenvalue $r$ with an eigenvector $v$ with strictly positive entries. Every real
eigenvector of $M$ for $r$ is a multiple of $v$, and every nonzero eigenvector of $M$ with
nonnegative entries has eigenvalue $r$.

This is part of [EGNO; Theorem 3.2.1](@cite) for symmetric matrices, with a different proof; see
the [comment](../Literature/EGNO.md#comment-theorem-3.2.1-2).

```lean-decl
Matrix.exists_pos_eigenvector_of_isSymm
Matrix.eq_smul_of_mulVec_eq
Matrix.eigenvalue_eq_of_nonneg
```

*Idea of the proof.* A maximum $x$ of $\langle Mx,x\rangle$ on the unit sphere is an
eigenvector, and since $M$ has nonnegative entries, the vector $|x|$ of absolute values is again
a maximum.

## The Frobenius–Perron dimension of a fusion ring

**Definition.** The *Frobenius–Perron dimension* $\operatorname{FPdim}(b_i)$ is the largest
nonnegative eigenvalue of $N_i$, and $\operatorname{FPdim}$ is extended to $A$ by additivity.

This is [EGNO; Definition 3.3.3](@cite). In Lean, $\operatorname{FPdim}$ is defined as the unique
ring homomorphism $A\to\mathbb R$ which is nonnegative on the basis; the following theorem shows
that the two definitions agree.

**Theorem.**

1. There is a unique ring homomorphism $A\to\mathbb R$ which is nonnegative on the basis.
2. Its value $\operatorname{FPdim}(b_i)$ is an eigenvalue of $N_i$ with an eigenvector with
   strictly positive entries, and $|\mu|\le\operatorname{FPdim}(b_i)$ for every complex
   eigenvalue $\mu$ of $N_i$. So $\operatorname{FPdim}(b_i)$ is the largest nonnegative
   eigenvalue of $N_i$.

Part 1 is [EGNO; Proposition 3.3.6](@cite), with the proof given there; part 2 is our own.

```lean-decl
TensorCategory.MultifusionRing.fpdimHom
TensorCategory.MultifusionRing.eq_fpdimHom
TensorCategory.MultifusionRing.norm_le_fpdim
```

## Bounds and integrality

**Proposition.** For every $i\in I$, $\operatorname{FPdim}(b_i)\ge1$,
$\operatorname{FPdim}(b_i)$ is an algebraic integer, and
$\operatorname{FPdim}(b_{i^*})=\operatorname{FPdim}(b_i)$.

This is [EGNO; Propositions 3.3.4 and 3.3.9](@cite); the bound $\operatorname{FPdim}(b_i)\ge1$
has a different proof, see the [comment](../Literature/EGNO.md#comment-proposition-3.3.4-2).

```lean-decl
TensorCategory.MultifusionRing.one_le_fpdim
TensorCategory.MultifusionRing.isIntegral_fpdim
TensorCategory.MultifusionRing.fpdim_dual
```

## The regular element

**Proposition.** For every $i\in I$,
$b_i\sum_j\operatorname{FPdim}(b_j)\,b_j=\operatorname{FPdim}(b_i)\sum_j\operatorname{FPdim}(b_j)\,b_j$.
If $\operatorname{FPdim}(b_i)=1$, then $b_ib_{i^*}=1$.

This is [EGNO; Proposition 3.3.11 and Corollary 3.3.10](@cite).

```lean-decl
TensorCategory.MultifusionRing.sum_N_fpdim
TensorCategory.MultifusionRing.N_self_dual_of_fpdim_eq_one
```

## The Frobenius–Perron dimension of a fusion category

**Definition.** Let $\mathcal C$ be a fusion category over a field $k$, with simple objects
$(X_i)_{i\in I}$ up to isomorphism. The *Frobenius–Perron dimension* of an object $X$ is
$\operatorname{FPdim}([X])$, where $[X]$ is the class of $X$ in the
[Grothendieck ring](GrothendieckRing.md#The-Grothendieck-ring-of-a-multifusion-category). The
Frobenius–Perron dimension of $\mathcal C$ is
$\operatorname{FPdim}(\mathcal C)=\sum_i\operatorname{FPdim}(X_i)^2$.

This is [EGNO; Section 4.5 and Definition 3.3.12](@cite).

```lean-decl
TensorCategory.fpdim
TensorCategory.fpdimCat
```

**Theorem.** Let $\mathcal C$ be a fusion category over a field $k$. Then
$\operatorname{FPdim}(X\otimes Y)=\operatorname{FPdim}(X)\operatorname{FPdim}(Y)$,
$\operatorname{FPdim}(\mathbf 1)=1$ and
$\operatorname{FPdim}(X)=\sum_i[X:X_i]\operatorname{FPdim}(X_i)$. For simple $X$,
$\operatorname{FPdim}(X)\ge1$ is an algebraic integer, and
$\operatorname{FPdim}(X^*)=\operatorname{FPdim}(X)$.

This follows from the results for fusion rings, since $X\mapsto[X]$ is multiplicative.

```lean-decl
TensorCategory.fpdim_tensor
TensorCategory.fpdim_eq_sum
TensorCategory.fpdim_dual
```
