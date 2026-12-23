# Semisimplicity of the center

The center of a pivotal fusion category $\mathcal C$ is semisimple if the dimension of
$\mathcal C$ is nonzero. We prove this by averaging a morphism of $\mathcal C$ between central
objects to a morphism of $\mathcal Z(\mathcal C)$, as in Maschke's theorem. In characteristic
zero the dimension is always nonzero.

Let $\mathcal C$ be a pivotal fusion category over a field $k$ with simple objects
$X_1,\dots,X_n$ up to isomorphism. Its dimension is
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ [EGNO; Definition 7.21.3](@cite),
[maurer2024computing; (2.4)](@cite). Let $(X,\gamma)$ and $(Y,\delta)$ be objects of
$\mathcal Z(\mathcal C)$. If $\dim(\mathcal C)\neq0$, the average of $f\colon X\to Y$ is
```math
E(f)=\frac1{\dim(\mathcal C)}\sum_i\dim(X_i^*)\,
\operatorname{ptr}_{X_i}\bigl(\delta_{X_i}^{-1}\circ(\operatorname{id}_{X_i}\otimes f)\circ
\gamma_{X_i}\bigr),
```
where $\operatorname{ptr}_{X_i}$ is the partial trace over $X_i$. The weight $\dim(X_i^*)$ is the
right dimension of $X_i$.

```result
source: EGNO
item: Definition 7.21.3
status: formalized
lean: TensorCategory.Center.globalDim

The dimension $\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ of a pivotal fusion category.
```

```result
source: maurer2024computing
item: Lemma 4.5
status: formalized with correction
lean: TensorCategory.Center.average
lean: TensorCategory.Center.average_comm
lean: TensorCategory.Center.average_id
lean: TensorCategory.Center.average_comp_left
lean: TensorCategory.Center.average_eq_self

The averaging operator onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$.
```

```result
source: bruguieres2013center
item: Corollary 2.3
status: formalized with changes
lean: TensorCategory.Center.isSemisimple_center
lean: TensorCategory.Center.finiteDimensional_hom
lean: TensorCategory.Center.simple_unit_center

The center of a pivotal fusion category is semisimple if and only if $\dim(\mathcal C)\neq0$.
Formalized: the direction "if", with finite-dimensional morphism spaces and simple unit object.
```

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over a field $k$ with
$\dim(\mathcal C)\neq0$.

1. $E(f)$ is a morphism in $\mathcal Z(\mathcal C)$, $E(\operatorname{id})=\operatorname{id}$, and
   $E(f\circ g)=E(f)\circ g$ for morphisms $g$ in $\mathcal Z(\mathcal C)$. Hence $E$ is a
   projection onto $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$
   [maurer2024computing; Lemma 4.5](@cite), with corrected weights.
2. $\mathcal Z(\mathcal C)$ is semisimple, its morphism spaces are finite-dimensional, and its
   unit object is simple [bruguieres2013center; Corollary 2.3](@cite).

```lean-decl
TensorCategory.Center.globalDim
TensorCategory.Center.average
TensorCategory.Center.isSemisimple_center
```

The second statement follows from the first. A monomorphism $\iota$ in $\mathcal Z(\mathcal C)$
has a left inverse $r$ in the semisimple category $\mathcal C$, and $E(r)$ is a left inverse in
$\mathcal Z(\mathcal C)$. An abelian category with finite-dimensional morphism spaces in which
every monomorphism has a left inverse is semisimple. The first statement rests on a sliding lemma:
the loop $\sum_i\dim(X_i^*)X_i$ around $f$ can be moved across any strand $U$. For the proof, decompose
$U\otimes X_j$ into simple objects and move each summand across by Frobenius reciprocity. The
resulting families of morphisms are dual up to the factor $\dim(X_i^*)/\dim(X_j^*)$, which is
computed with traces and matches the weights. Since the partial trace of $\operatorname{id}_{X_i}$
is $\dim(X_i)$, we get $E(\operatorname{id})=\operatorname{id}$ from
$\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$.

!!! note "Comparison with the literature"
    [bruguieres2013center; Corollary 2.3](@citet) prove that the center of a pivotal fusion category
    is semisimple if and only if $\dim(\mathcal C)\neq0$, with Hopf monads and a Maschke criterion.
    We average directly. Only the direction "if" is formalized.

```correction
source: maurer2024computing
item: Lemma 4.5
status: formalized

The paper states the averaging operator for pivotal $\mathcal C$ with the weights $\dim(X_i)$.
Unless $\mathcal C$ is spherical, the weights have to be the right dimensions $\dim(X_i^*)$. In both
versions each summand, applied to the identity of a central object, is $\dim(X_i)$ times the
identity, so $E(\operatorname{id})=\operatorname{id}$ needs
$\sum_iw_i\dim(X_i)=\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$ for the weights $w_i$. For the
pivotal structure on $\operatorname{Vec}_{\mathbb Z/3}$ with dimensions $1,\zeta,\zeta^2$, for a
primitive third root of unity $\zeta$, the weights $\dim(X_i)$ give
$\sum_i\dim(X_i)^2=1+\zeta^2+\zeta^4=0$, so the average of the identity is $0$, while
$\dim(\mathcal C)=3$. The right dimensions are the weights $\dim_R(X_i)$ of (4.4).
```

## The dimension in characteristic zero

```result
source: EGNO
item: Theorem 7.21.12
status: formalized with changes
lean: TensorCategory.fusionMatrix
lean: TensorCategory.fusionMatrix_eigen
lean: TensorCategory.fusionMatrix_dual
lean: TensorCategory.squaredNorm_pos
lean: TensorCategory.globalDim_ne_zero
lean: TensorCategory.isWeakFusion_center_of_charZero

$\dim(\mathcal C)\neq0$ for a fusion category in characteristic zero. Formalized for pivotal fusion
categories over any field of characteristic zero.
```

```result
source: maurer2024computing
item: Section 2.5
status: formalized
lean: TensorCategory.fusionMatrix
lean: TensorCategory.fusionMatrix_eigen
lean: TensorCategory.fusionMatrix_dual
lean: TensorCategory.squaredNorm_pos
lean: TensorCategory.globalDim_ne_zero
lean: TensorCategory.isWeakFusion_center_of_charZero

$\dim(\mathcal C)\neq0$ in characteristic zero.
```

**Theorem.** Let $\mathcal C$ be a pivotal fusion category over a field $k$ of characteristic
zero. Then $\dim(\mathcal C)\neq0$ [EGNO; Theorem 7.21.12](@cite). More precisely, for every
simple object $X$ and every embedding into $\mathbb C$ of the algebraic numbers in $k$, the image
of $\dim(X)\dim(X^*)$ is a positive real number. Hence, in characteristic zero,
$\mathcal Z(\mathcal C)$ is semisimple for every pivotal fusion category $\mathcal C$.

```lean-decl
TensorCategory.squaredNorm_pos
TensorCategory.globalDim_ne_zero
TensorCategory.isWeakFusion_center_of_charZero
```

Let $N_X$ be the matrix of multiplicities of $X_l$ in $X\otimes X_j$ and $d$ the vector of the
dimensions $\dim(X_j)$. Then $N_Xd=\dim(X)d$, and $N_{X^*}$ is the transpose of $N_X$ by
Frobenius reciprocity. The dimensions are algebraic integers, so we can apply an embedding into
$\mathbb C$. There $d\neq0$ is an eigenvector of the positive semidefinite matrix $N_XN_X^{t}$ with
eigenvalue $\dim(X)\dim(X^*)$, which is therefore a non-negative real number, and it is nonzero
since $\dim(X)\neq0$ for simple $X$. So $\dim(\mathcal C)$ is a sum of positive real numbers.

!!! note "Comparison with the literature"
    [EGNO; Theorem 7.21.12](@citet) state the result for every fusion category over an
    algebraically closed field of characteristic zero. They prove the pivotal case as above, after
    realizing $\mathcal C$ over a subfield of $\mathbb C$, and reduce the general case to it by
    pivotalization. The theorem above needs a pivotal structure, and it embeds only the dimensions,
    which are algebraic, into $\mathbb C$. In positive characteristic
    $\dim(\mathcal C)$ can vanish, for instance for $\operatorname{Vec}_{\mathbb Z/p}$ in
    characteristic $p$.
