# Modular categories

Let $\mathcal C$ be a braided pivotal category over a field $k$: a $k$-linear abelian rigid monoidal
category with $k$-bilinear tensor product, a braiding $c$ and a pivotal structure. Traces are left
traces, see [Pivotal and spherical categories](Pivotal.md).

If $\mathcal C$ is fusion with simple objects $X_1,\dots,X_n$, its S-matrix has the entries
$S_{ij}=\operatorname{Tr}(c_{X_j,X_i}c_{X_i,X_j})$ [EGNO; Definition 8.13.2](@cite). If
$\mathcal C$ is only weak fusion, an endomorphism of a simple object need not be a multiple of the
identity, and the identities of the simple objects no longer determine all traces. We therefore
work with the space in which traces take their values.

## The trace space

The *trace space* $\operatorname{HH}_0(\mathcal C)$ is the quotient of
$\bigoplus_X\operatorname{End}(X)$ by the span of all $fg-gf$ with $f\colon X\to Y$ and
$g\colon Y\to X$. We write $[f]$ for the class of $f\in\operatorname{End}(X)$. Every trace, and more
generally every family of linear maps $\operatorname{End}(X)\to M$ with $t(fg)=t(gf)$, factors
through $\operatorname{HH}_0(\mathcal C)$.

If $\mathcal C$ is semisimple, $\operatorname{HH}_0(\mathcal C)$ is spanned by the classes of
endomorphisms of simple objects: an endomorphism of $\bigoplus_qS_q$ has the same class as the sum
of its diagonal components. In particular $\operatorname{HH}_0(\mathcal C)$ is finite-dimensional
if $\mathcal C$ is weak fusion. If $\mathcal C$ is fusion, the classes $[\operatorname{id}_{X_i}]$
form a basis. They are linearly independent because the linear form
$[f]\mapsto\operatorname{tr}(h\mapsto fh\text{ on }\operatorname{Hom}(X_i,X))$ takes the value
$\delta_{ij}$ on $[\operatorname{id}_{X_j}]$.

```lean-decl
TensorCategory.TraceSpace
TensorCategory.TraceSpace.finiteDimensional
TensorCategory.TraceSpace.span_cls_id
TensorCategory.TraceSpace.linearIndependent_cls_id
```

## The trace pairing

The *trace pairing* is the bilinear form on $\operatorname{HH}_0(\mathcal C)$ with values in
$\operatorname{End}(\mathbf 1)$ given by
```math
s([f],[g])=\operatorname{Tr}\bigl(c_{Y,X}\circ c_{X,Y}\circ(f\otimes g)\bigr),\qquad
f\in\operatorname{End}(X),\ g\in\operatorname{End}(Y).
```
It is well defined since the double braiding is natural and the trace is cyclic, and it is
symmetric. It is *nondegenerate* if $s(x,y)=0$ for all $y$ implies $x=0$. If $\mathcal C$ is
fusion, the Gram matrix of $s$ in the basis $[\operatorname{id}_{X_i}]$ is the S-matrix.

```lean-decl
TensorCategory.tracePairing
TensorCategory.tracePairing_symm
TensorCategory.IsNondegenerate
```

## Modular and weak modular categories

A pivotal structure is *trace spherical* if left and right traces agree
[bruguieres2013center; Section 1E](@cite). For fusion categories this is the same as being spherical
in the sense $\dim(X)=\dim(X^*)$ [EGNO; Theorem 4.7.15](@cite). If $\operatorname{End}(\mathbf 1)=k$,
the component $a_{\mathbf 1}$ of the pivotal structure is the canonical isomorphism
$\mathbf 1\to\mathbf 1^{**}$, and trace sphericity means $\operatorname{Tr}(f)=\operatorname{Tr}(f^*)$
for all $f$.

A braided pivotal fusion category is *modular* if it is spherical and its S-matrix is invertible
[EGNO; Definition 8.13.4](@cite), [maurer2024computing; Section 2.4](@cite). A braided pivotal weak
fusion category is *weak modular* if it is trace spherical and its trace pairing is nondegenerate.

```result
source: bruguieres2013center
item: Section 1E
status: formalized
lean: TensorCategory.IsTraceSpherical
lean: TensorCategory.pivot_unit_of_isScalar
lean: TensorCategory.isTraceSpherical_iff_isSpherical

Trace spherical pivotal structures.
```

```result
source: EGNO
item: Definition 8.13.2
status: formalized
lean: TensorCategory.sMatrix

The S-matrix of a braided pivotal fusion category.
```

```result
source: EGNO
item: Definition 8.13.4
status: formalized
lean: TensorCategory.IsModular

Modular categories.
```

```result
source: maurer2024computing
item: Section 2.4
status: formalized with correction
lean: TensorCategory.IsWeakModular
lean: TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero
lean: TensorCategory.isWeakModular_iff_isModular

Modular categories; for weak fusion categories we use weak modularity.
```

**Theorem.** For a braided pivotal fusion category the trace pairing is nondegenerate if and only if
the S-matrix is invertible. Hence a fusion category is weak modular if and only if it is modular.

```lean-decl
TensorCategory.IsTraceSpherical
TensorCategory.isTraceSpherical_iff_isSpherical
TensorCategory.sMatrix
TensorCategory.IsModular
TensorCategory.IsWeakModular
TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero
TensorCategory.isWeakModular_iff_isModular
```

```correction
source: maurer2024computing
item: Section 2.4
status: formalized

The paper defines a modular category as a pre-modular weak fusion category with invertible S-matrix
$S$. For a weak fusion category with simple objects $X_1,\dots,X_n$, this $n\times n$ matrix is the
Gram matrix of the trace pairing on the span of the classes $[\operatorname{id}_{X_i}]$, which is a
proper subspace of $\operatorname{HH}_0(\mathcal C)$ if the center of some $\operatorname{End}(X_i)$
is larger than $k$. For the center of the Ising category over $\mathbb Q(\sqrt2)$ in Theorem 1.1 of
the paper, $S$ is a 5×5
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
    The coend is formalized, see [The dimension of the center](CenterDimension.md), but not its
    Hopf algebra structure or this pairing.

## Scalar extension

Let $K/k$ be a field extension and let $\mathcal C$ be a braided pivotal weak fusion category such
that $\mathcal C\boxtimes K$ is weak fusion, for instance $k$ perfect, see
[Scalar extension](ScalarExtension.md).

**Theorem.** $\mathcal C$ is weak modular if and only if $\mathcal C\boxtimes K$ is. If
$\mathcal C\boxtimes K$ is split, for instance $K$ algebraically closed, then $\mathcal C$ is weak
modular if and only if $\mathcal C\boxtimes K$ is modular.

```lean-decl
TensorCategory.ScalarExt.iota
TensorCategory.ScalarExt.isWeakModular_iff
TensorCategory.ScalarExt.isWeakModular_iff_isModular
TensorCategory.ScalarExt.isWeakModular_iff_isModular_of_isAlgClosed
```

The functor $\mathcal C\to\mathcal C\boxtimes K$ induces a $k$-linear map
$\iota\colon\operatorname{HH}_0(\mathcal C)\to\operatorname{HH}_0(\mathcal C\boxtimes K)$. Its image
spans over $K$: an endomorphism $f$ of $(X,p)$ has the same class as the endomorphism $pfp$ of
$(X,1)$, which is a $K$-linear combination of morphisms of $\mathcal C$. It is injective: a linear
form $\varphi$ on $\operatorname{HH}_0(\mathcal C)$ extends to the linear form
$a\otimes f\mapsto a\varphi([f])$ on $\operatorname{HH}_0(\mathcal C\boxtimes K)$. Since traces
and braidings of $\mathcal C\boxtimes K$ are computed in $\mathcal C$, $\iota$ is compatible with
the trace pairings. If the pairing of $\mathcal C\boxtimes K$ is nondegenerate, so is that of
$\mathcal C$, since $\iota$ is injective and its image spans. Conversely, choose a basis $(b_j)$ of
$\operatorname{HH}_0(\mathcal C)$ and, by nondegeneracy, elements $e_l$ with $s(b_j,e_l)=\delta_{jl}$.
If $z=\sum_ja_j\iota(b_j)$ pairs trivially with everything, then $0=s(z,\iota(e_l))=a_l$.
