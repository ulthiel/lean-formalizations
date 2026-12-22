# Modularity of centers

We use the notions of [Modular categories](Modular.md).

## The center of a spherical fusion category

```result
source: mueger2003subfactors2
item: Theorem 1.2
status: formalized
lean: TensorCategory.Center.isWeakModular_center
lean: TensorCategory.Center.isModular_center
lean: TensorCategory.Center.isModular_scalarExt_center

The center of a spherical fusion category with $\dim(\mathcal C)\neq0$ over an algebraically closed
field is modular.
```

```result
source: bruguieres2013center
item: Theorem 2.1
sort: 2.1.3
status: formalized with changes
lean: TensorCategory.Center.isWeakModular_center
lean: TensorCategory.Center.isModular_center
lean: TensorCategory.Center.isModular_scalarExt_center

$\mathcal Z(\mathcal C)$ is modular. Formalized for spherical $\mathcal C$ over a perfect field instead
of pivotal $\mathcal C$ over a commutative ring: $\mathcal Z(\mathcal C)$ is weak modular, and
modular if it is split.
```

```result
source: maurer2024computing
item: Theorem 2.1
sort: 2.1.4
status: formalized with correction
lean: TensorCategory.Center.isWeakModular_center
lean: TensorCategory.Center.isModular_center
lean: TensorCategory.Center.isModular_scalarExt_center

If $\mathcal Z(\mathcal C)$ splits, it is modular. Corrected: this needs $\mathcal C$ spherical;
formalized over a perfect field, together with weak modularity in general.
```

**Theorem.** Let $\mathcal C$ be a spherical fusion category over a perfect field $k$ with
$\dim(\mathcal C)\neq0$. Then $\mathcal Z(\mathcal C)$ is weak modular. If
$\mathcal Z(\mathcal C)$ is split, it is modular, and $\mathcal Z(\mathcal C)\boxtimes K$ is modular
for every algebraically closed field $K\supseteq k$.

```lean-decl
TensorCategory.Center.isWeakModular_center
TensorCategory.Center.isModular_center
TensorCategory.Center.isModular_scalarExt_center
```

In characteristic zero both assumptions hold automatically, since $\dim(\mathcal C)\neq0$ there
(see [The center](Center.md)): the center of every spherical fusion category is weak modular.

```lean-decl
TensorCategory.Center.isWeakModular_center_of_charZero
```

For algebraically closed $k$ this is due to [mueger2003subfactors2; Theorem 1.2](@citet).
[bruguieres2013center; Theorem 2.1](@citet) prove it for pivotal fusion categories over any
commutative ring, without a condition on $\dim(\mathcal C)$, with modularity defined by the coend.

The proof uses neither splitting nor the S-matrix. Let $x$ be in the radical of the trace pairing.

1. The trace space is a commutative algebra under $[f]\cdot[g]=[f\otimes g]$, and
   $s([f]\cdot[g],[h])=s([f],[\varphi_W(g)h])$ for an endomorphism $\varphi_W(g)$ of $W$, the
   partial trace of the double braiding with $g$. Hence the radical is an ideal. Moreover
   $s(x,[h])=\operatorname{Tr}(\varphi_W(x)h)$, and since the trace form on $\operatorname{End}(W)$ is
   nondegenerate in a semisimple category with simple unit, $\varphi_W(x)=0$ for every $W$.
2. Take $W=I(V)$, the induced object, and consider the component of $\varphi_{I(V)}$ from the summand
   $V$ at $\mathbf 1$ to itself. The corresponding component of the half-braiding of $I(V)$ at an
   object $U$ is natural in $U$, vanishes at simple objects other than $\mathbf 1$ and is the unitor
   at $\mathbf 1$. So it is $\sum_ab'_a\otimes b_a$ for dual bases $b_a\colon\mathbf 1\to U$,
   $b'_a\colon U\to\mathbf 1$. For $x=[g]$ with $g\in\operatorname{End}(Z)$, the trace of the
   component is $\sum_ab_a\,g\,\ell_V(b'_a)$. Here $\ell_V(b')\colon Z\to\mathbf 1$ is the partial
   trace over $V$ of $\gamma_{Z,V}$ followed by $\operatorname{id}_V\otimes b'$, the $V$-summand of the
   averaging operator of [Semisimplicity of the center](CenterSemisimple.md).
3. Summing over the simple objects $X_i$ with weights $\dim(X_i^*)$ turns the loops into the averaging
   operator $E$, and gives $\dim(\mathcal C)$ times the trace $t(x)$ of $h\mapsto gh$ on
   $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,\mathbf 1)$. So $t(x)=0$.
4. By 1, also $t(x\cdot y)=0$ for all $y$. The form $(x,y)\mapsto t(x\cdot y)$ is nondegenerate: over
   a splitting field it is the permutation matrix of duality, and it descends along scalar extension.
   Hence $x=0$. This is the only step that uses that $k$ is perfect.

```lean-decl
TensorCategory.traceMul
TensorCategory.tracePairing_traceMul_eq_zero
TensorCategory.eq_zero_of_leftTrace_comp_eq_zero
TensorCategory.sActL_eq_zero
TensorCategory.Induction.δ₁₁_eq
TensorCategory.Center.killing_cls
TensorCategory.unitTrace_traceMul_nondegenerate
TensorCategory.ScalarExt.unitTrace_traceMul_nondegenerate_of_scalarExt
```

```correction
source: maurer2024computing
item: Section 2.4
status: formalized

The paper defines a modular category as a pre-modular weak fusion category with invertible S-matrix
$S$. For a weak fusion category, this n×n matrix is the Gram matrix of the trace pairing on the span
of the classes $[\operatorname{id}_{X_i}]$, which is a proper subspace of
$\operatorname{HH}_0(\mathcal C)$ if the center of some $\operatorname{End}(X_i)$ is larger than
$k$. For the center of the Ising category over $\mathbb Q(\sqrt2)$ in Theorem 1.1, $S$ is a 5×5
matrix, while the center has nine simple objects over $\mathbb Q(\xi_{16})$ and hence a
nine-dimensional trace space. We do not know whether the invertibility of $S$ is equivalent to weak
modularity. The statement after (2.5) that a modular category in the sense of the paper is modular
in the sense of [bruguieres2013center; Section 3E](@citet) is covered by [bruguieres2013center;
Remark 3.4](@cite) only for split categories.

We use the full trace pairing. Weak modularity is modularity after scalar extension to a splitting
field, by the theorem in the section on scalar extension, and for a fusion category it is modularity.
```

!!! note "Comparison with the literature"
    For us a modular category is split, as fusion categories are.
    [bruguieres2013center; Section 3E](@citet) define modularity over any commutative ring by the
    nondegeneracy of a Hopf pairing on the coend, following Lyubashenko. For fusion categories this
    is equivalent to the invertibility of the S-matrix [bruguieres2013center; Remark 3.4](@cite).
    The coend is formalized, see [The center](Center.md), but not its Hopf algebra structure or
    this pairing.

## The center of a nondegenerate category

Let $\mathcal C$ be a braided pivotal fusion category. Two objects $X$ and $Y$ *centralize* each
other if $c_{Y,X}\circ c_{X,Y}=\operatorname{id}_{X\otimes Y}$ [EGNO; Definition 8.20.1](@cite). An
object is *transparent* if it centralizes every object.

```result
source: EGNO
item: Definition 8.20.1
status: formalized
lean: TensorCategory.IsTransparent

Objects that centralize each other; transparent objects centralize every object.
```

```result
source: EGNO
item: Theorem 8.20.7
status: formalized with changes
lean: TensorCategory.iso_unit_of_isTransparent

A nondegenerate braided fusion category has no transparent simple objects other than $\mathbf 1$.
```

**Theorem.** If the trace pairing of $\mathcal C$ is nondegenerate, every transparent simple object
is isomorphic to $\mathbf 1$.

```lean-decl
TensorCategory.IsTransparent
TensorCategory.iso_unit_of_isTransparent
```

Let $X$ be simple and transparent, and let $d\in k$ be its left dimension. For every endomorphism
$h$ of an object $W$ the double braiding of $X$ and $W$ is the identity, so the pairing of
$[\operatorname{id}_X]$ with $[h]$ is $\operatorname{Tr}(\operatorname{id}_X\otimes h)=d\operatorname{Tr}(h)$,
which is the pairing of $d[\operatorname{id}_{\mathbf 1}]$ with $[h]$. So
$[\operatorname{id}_X]-d[\operatorname{id}_{\mathbf 1}]$ lies in the radical of the trace pairing and is
zero. The classes of the identities of non-isomorphic simple objects are
linearly independent, so $X\cong\mathbf 1$.

The braiding defines two kinds of central objects. With our convention for half-braidings, see
[The center](Center.md), $X\mapsto(X,c_{X,-})$ is a braided functor
$\mathcal C\to\mathcal Z(\mathcal C)$, and $X\mapsto(X,c_{-,X}^{-1})$ is a braided functor
$\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$. After inverting half-braidings these are the
two functors of [EGNO; Proposition 8.6.1](@cite).

```result
source: EGNO
item: Proposition 8.20.12
status: formalized with changes
lean: TensorCategory.ModularCenter.obj
lean: TensorCategory.ModularCenter.center_simples
lean: TensorCategory.ModularCenter.center_simples_of_isModular
lean: TensorCategory.ModularCenter.center_simples_of_charZero

The functor $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$ of a nondegenerate
category is bijective on simple objects.
```

**Theorem.** Let $\mathcal C$ be a braided pivotal fusion category with simple objects $X_i$,
nondegenerate trace pairing and $\dim(\mathcal C)\neq0$. Then the central objects
```math
(X_i,c_{X_i,-})\otimes(X_j,c_{-,X_j}^{-1})
```
are simple and pairwise non-isomorphic, and every simple object of $\mathcal Z(\mathcal C)$ is
isomorphic to one of them. This holds in particular for a modular category with
$\dim(\mathcal C)\neq0$, and in characteristic zero for every modular category.

```lean-decl
TensorCategory.ModularCenter.obj
TensorCategory.ModularCenter.center_simples
TensorCategory.ModularCenter.center_simples_of_isModular
TensorCategory.ModularCenter.center_simples_of_charZero
```

We check the conditions of the certificate in [The center](Center.md).

1. Let $P$ be a central object whose half-braiding is the braiding and $Q$ one whose half-braiding is
   the reverse braiding. Then every morphism $f\colon P\to Q$ of $\mathcal Z(\mathcal C)$ satisfies
   $(c_{U,Q}\circ c_{Q,U})\circ(f\otimes\operatorname{id}_U)=f\otimes\operatorname{id}_U$. If the
   composite of $f$ with a projection $Q\to X_i$ is nonzero, it is split epi, and then $X_i$ is
   transparent. So $X_i\cong\mathbf 1$, and $f$ factors through the summands of $Q$ isomorphic to
   $\mathbf 1$.
2. By duality in $\mathcal Z(\mathcal C)$,
   $\operatorname{Hom}(A\otimes B,A'\otimes B')\cong\operatorname{Hom}(A'^*\otimes A,B'\otimes B^*)$.
   For the objects of the theorem, $A'^*\otimes A$ has the braiding and $B'\otimes B^*$ the reverse
   braiding as half-braiding. By 1 the dimension of the Hom-space is at most
   $\dim\operatorname{Hom}(X_k^*\otimes X_i,\mathbf 1)\cdot\dim\operatorname{Hom}(\mathbf 1,X_l\otimes X_j^*)
   =\delta_{ik}\delta_{jl}$. The endomorphism spaces are nonzero; they contain the composite of
   evaluation and coevaluation.
3. $\sum_l[F(I(X_l)):X_l]=\sum_{j,l}\dim\operatorname{Hom}(X_l\otimes X_j,X_j\otimes X_l)
   =\sum_{i,j,m}[X_i\otimes X_j:X_m]^2$, using the braiding $X_l\otimes X_j\cong X_j\otimes X_l$.

```lean-decl
TensorCategory.ModularCenter.hom_transparent
TensorCategory.ModularCenter.eq_sum_unit
TensorCategory.ModularCenter.homEquiv
TensorCategory.ModularCenter.sum_mult_sq
```

!!! note "Comparison with the literature"
    [EGNO; Proposition 8.20.12](@citet) is stated over an algebraically closed field, with
    nondegeneracy defined by the matrix $\tilde S$ [EGNO; Definition 8.19.2](@cite), and says
    that the functor $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$ is an
    equivalence. We prove only the statement on simple objects, and we assume
    $\dim(\mathcal C)\neq0$, which the certificate needs. EGNO deduce the proposition from
    [EGNO; Theorem 8.20.7](@cite), that $\mathcal C$ is nondegenerate if and only if it has no
    transparent simple objects other than $\mathbf 1$, and from
    $\operatorname{FPdim}(\mathcal Z(\mathcal C))=\operatorname{FPdim}(\mathcal C)^2$. Of
    Theorem 8.20.7 we prove only the direction that is needed. The count of Frobenius–Perron
    dimensions is replaced by the count of multiplicities in 3.
