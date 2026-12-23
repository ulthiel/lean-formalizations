# Frobenius–Perron dimension

The Frobenius–Perron dimension assigns to every object of a fusion category a positive real
number, multiplicative under the tensor product. It is defined for fusion rings and passed to
fusion categories through the Grothendieck ring.

## Fusion rings

Let $A$ be a fusion ring with basis $(b_i)_{i\in I}$, unit $b_e$ and structure constants
$N_{ij}^l$, see [The Grothendieck ring](GrothendieckRing.md). Let $N_i$ be the matrix
$(N_{ij}^l)_{l,j}$ of left multiplication by $b_i$. Its entries are nonnegative. The
*Frobenius–Perron dimension* $\operatorname{FPdim}(b_i)$ is the largest nonnegative eigenvalue
of $N_i$, and $\operatorname{FPdim}$ is extended to $A$ by additivity
[EGNO; Definition 3.3.3](@cite).

In Lean, $\operatorname{FPdim}$ is defined as the unique ring homomorphism $A\to\mathbb R$
which is nonnegative on the basis. It exists by the Perron vector of the matrix of right
multiplication by $\sum_i b_i$, as in the proof of [EGNO; Proposition 3.3.6](@cite). Part 2 of the
following theorem shows that this agrees with the definition above.

```result
source: EGNO
item: Definition 3.3.3
status: formalized with changes
lean: TensorCategory.MultifusionRing.fpdim
lean: TensorCategory.MultifusionRing.exists_pos_eigenvector_leftMat
lean: TensorCategory.MultifusionRing.norm_le_fpdim

The Frobenius–Perron dimension, for fusion rings.
```

```result
source: EGNO
item: Proposition 3.3.6
status: formalized with changes
lean: TensorCategory.MultifusionRing.fpdimHom
lean: TensorCategory.MultifusionRing.eq_fpdimHom

$\operatorname{FPdim}$ is the unique ring homomorphism to $\mathbb R$ that is nonnegative on the
basis, for fusion rings.
```

```result
source: EGNO
item: Proposition 3.3.4
status: formalized with changes
lean: TensorCategory.MultifusionRing.one_le_fpdim
lean: TensorCategory.MultifusionRing.isIntegral_fpdim

$\operatorname{FPdim}(b_i)\ge1$ is an algebraic integer, for fusion rings.
```

```result
source: EGNO
item: Proposition 3.3.9
status: formalized with changes
lean: TensorCategory.MultifusionRing.fpdim_dual

$\operatorname{FPdim}(b_{i^*})=\operatorname{FPdim}(b_i)$, for fusion rings.
```

```result
source: EGNO
item: Proposition 3.3.11
status: formalized with changes
lean: TensorCategory.MultifusionRing.sum_N_fpdim

The regular element is an eigenvector of left multiplication, for fusion rings.
```

```result
source: EGNO
item: Corollary 3.3.10
status: formalized with changes
lean: TensorCategory.MultifusionRing.N_self_dual_of_fpdim_eq_one

If $\operatorname{FPdim}(b_i)=1$, then $b_ib_{i^*}=1$, for fusion rings.
```

**Theorem.** Let $A$ be a fusion ring.

1. $\operatorname{FPdim}\colon A\to\mathbb R$ is a ring homomorphism, and it is the unique ring
   homomorphism $A\to\mathbb R$ which is nonnegative on the basis
   [EGNO; Proposition 3.3.6](@cite).
2. $\operatorname{FPdim}(b_i)$ is an eigenvalue of $N_i$ with an eigenvector with strictly
   positive entries, and $|\mu|\le\operatorname{FPdim}(b_i)$ for every complex eigenvalue $\mu$
   of $N_i$. So $\operatorname{FPdim}(b_i)$ is the largest nonnegative eigenvalue of $N_i$.
3. $\operatorname{FPdim}(b_i)\ge1$, and $\operatorname{FPdim}(b_i)$ is an algebraic integer
   [EGNO; Proposition 3.3.4](@cite).
4. $\operatorname{FPdim}(b_{i^*})=\operatorname{FPdim}(b_i)$
   [EGNO; Proposition 3.3.9](@cite).
5. $b_i\sum_j\operatorname{FPdim}(b_j)\,b_j=\operatorname{FPdim}(b_i)\sum_j
   \operatorname{FPdim}(b_j)\,b_j$ [EGNO; Proposition 3.3.11](@cite).
6. If $\operatorname{FPdim}(b_i)=1$, then $b_ib_{i^*}=1$ [EGNO; Corollary 3.3.10](@cite).

```lean-decl
TensorCategory.MultifusionRing.fpdim
TensorCategory.MultifusionRing.fpdimHom
TensorCategory.MultifusionRing.eq_fpdimHom
TensorCategory.MultifusionRing.exists_pos_eigenvector_leftMat
TensorCategory.MultifusionRing.norm_le_fpdim
TensorCategory.MultifusionRing.one_le_fpdim
TensorCategory.MultifusionRing.isIntegral_fpdim
TensorCategory.MultifusionRing.fpdim_dual
TensorCategory.MultifusionRing.sum_N_fpdim
TensorCategory.MultifusionRing.N_self_dual_of_fpdim_eq_one
```

!!! note "Differences to EGNO"
    EGNO define $\operatorname{FPdim}$ for transitive unital $\mathbb Z_+$-rings. We only
    consider fusion rings. EGNO prove $\operatorname{FPdim}(b_i)\ge1$ with the norm of the
    algebraic integer $\operatorname{FPdim}(b_i)$. We use
    $\operatorname{FPdim}(b_i)^2=\operatorname{FPdim}(b_ib_{i^*})\ge\operatorname{FPdim}(1)=1$
    instead.

The existence of the Perron vector rests on the following special case of the
Frobenius–Perron theorem [EGNO; Theorem 3.2.1](@cite).

```result
source: EGNO
item: Theorem 3.2.1
status: formalized with changes
lean: Matrix.exists_pos_eigenvector_of_isSymm
lean: Matrix.eq_smul_of_mulVec_eq
lean: Matrix.eigenvalue_eq_of_nonneg

The Frobenius–Perron theorem, for real symmetric matrices with strictly positive entries.
```

**Theorem.** Let $M$ be a real symmetric matrix with strictly positive entries. Then $M$ has a
positive eigenvalue $r$ with an eigenvector $v$ with strictly positive entries. Every real
eigenvector of $M$ for $r$ is a multiple of $v$, and every nonzero eigenvector of $M$ with
nonnegative entries has eigenvalue $r$.

```lean-decl
Matrix.exists_pos_eigenvector_of_isSymm
Matrix.eq_smul_of_mulVec_eq
Matrix.eigenvalue_eq_of_nonneg
```

For a fusion ring, the matrix of right multiplication by $\sum_i b_i$ is symmetric, so this case
suffices. EGNO prove existence with the Brouwer fixed point theorem. For symmetric $M$, a maximum
$x$ of $\langle Mx,x\rangle$ on the unit sphere is an eigenvector, and since $M$ has nonnegative
entries, the vector $|x|$ of absolute values is again a maximum.

## Fusion categories

Let $\mathcal C$ be a fusion category over a field $k$. The Frobenius–Perron dimension of an
object $X$ is $\operatorname{FPdim}([X])$, where $[X]$ is the class of $X$ in the Grothendieck
ring [EGNO; Section 4.5](@cite). The Frobenius–Perron dimension of $\mathcal C$ is
$\operatorname{FPdim}(\mathcal C)=\sum_i\operatorname{FPdim}(X_i)^2$, the sum over the simple
objects up to isomorphism [EGNO; Definition 3.3.12](@cite).

```result
source: EGNO
item: Definition 3.3.12
status: formalized
lean: TensorCategory.fpdimCat

The Frobenius–Perron dimension of a fusion category.
```

**Theorem.** Let $\mathcal C$ be a fusion category over a field $k$. Then
$\operatorname{FPdim}(X\otimes Y)=\operatorname{FPdim}(X)\operatorname{FPdim}(Y)$,
$\operatorname{FPdim}(\mathbf 1)=1$ and
$\operatorname{FPdim}(X)=\sum_i[X:X_i]\operatorname{FPdim}(X_i)$. For simple $X$,
$\operatorname{FPdim}(X)\ge1$ is an algebraic integer, and
$\operatorname{FPdim}(X^*)=\operatorname{FPdim}(X)$.

```lean-decl
TensorCategory.fpdim
TensorCategory.fpdimCat
TensorCategory.fpdim_tensor
TensorCategory.fpdim_eq_sum
TensorCategory.one_le_fpdim
TensorCategory.isIntegral_fpdim
TensorCategory.fpdim_dual
```
