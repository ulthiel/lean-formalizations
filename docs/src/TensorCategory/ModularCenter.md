# Modularity of centers

Two theorems relate centers and modularity. The center $\mathcal Z(\mathcal C)$ of a spherical
fusion category is modular, and for a modular category $\mathcal C$ the simple objects of
$\mathcal Z(\mathcal C)$ are the products of simple objects of $\mathcal C$ and of
$\mathcal C^{\mathrm{rev}}$. We use the notions of [Modular categories](Modular.md) and
[The center](Center.md).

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

In characteristic zero, $k$ is perfect and $\dim(\mathcal C)\neq0$, see
[Semisimplicity of the center](CenterSemisimple.md).
So the center of every spherical fusion category is weak modular.

```lean-decl
TensorCategory.Center.isWeakModular_center_of_charZero
```

!!! note "Comparison with the literature"
    For algebraically closed $k$ the theorem is due to [mueger2003subfactors2; Theorem 1.2](@citet).
    [bruguieres2013center; Theorem 2.1](@citet) prove it for pivotal fusion categories over any
    commutative ring, without a condition on $\dim(\mathcal C)$, with modularity defined by the
    coend, see [Modular categories](Modular.md). The proof below is our own.

The proof uses neither splitting nor the S-matrix. Let $x$ be in the radical of the trace pairing.

1. The trace space is a commutative algebra under $[f]\cdot[g]=[f\otimes g]$, and
   $s([f]\cdot[g],[h])=s([f],[\varphi_W(g)h])$ for an endomorphism $\varphi_W(g)$ of $W$, the
   partial trace of the double braiding with $g$. Hence the radical is an ideal. Moreover
   $s(x,[h])=\operatorname{Tr}(\varphi_W(x)h)$ for $h\in\operatorname{End}(W)$, and since the trace form
   on $\operatorname{End}(W)$ is nondegenerate in a semisimple category with simple unit,
   $\varphi_W(x)=0$ for every $W$.
2. Take for $W$ the induced object $I(V)$. The component of its half-braiding from the summand $V$ at
   $\mathbf 1$ to itself is natural, vanishes at simple objects other than $\mathbf 1$ and is the
   unitor at $\mathbf 1$, so it is given by dual bases of $\operatorname{Hom}(\mathbf 1,U)$ and
   $\operatorname{Hom}(U,\mathbf 1)$. For $x=[g]$ with $g\in\operatorname{End}(Z)$, the trace of the
   corresponding component of $\varphi_{I(V)}(x)$ is a sum, over these dual bases, of composites of $g$
   with loops around $V$. These loops are the $V$-summands of the averaging operator of
   [Semisimplicity of the center](CenterSemisimple.md).
3. Summing over the simple objects $X_i$ with weights $\dim(X_i^*)$ turns the loops into the averaging
   operator $E$, and gives $\dim(\mathcal C)$ times the trace $t(x)$ of $h\mapsto gh$ on
   $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,\mathbf 1)$. So $t(x)=0$.
4. By 1, also $t(x\cdot y)=0$ for all $y$. The form $(x,y)\mapsto t(x\cdot y)$ is nondegenerate: over
   a splitting field it is the permutation matrix of duality, and it descends along scalar extension.
   Hence $x=0$. This is the only step that uses that $k$ is perfect.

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

We check the conditions of the certificate of [Computing the simple objects](CenterSimples.md) with
$d_a=1$.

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
