# Modular categories

A braided spherical fusion category is modular if its S-matrix is invertible
[EGNO; Definition 8.13.4](@cite). Over a field that is not algebraically closed, the
[center](Center.md) of a fusion category may be only weak fusion: an endomorphism of a simple
object need not be a multiple of the identity, and the identities of the simple objects no longer
determine all traces. This page therefore works with the space in which traces take their values,
the trace space, and defines a category to be weak modular if the trace pairing on it is
nondegenerate. For fusion categories this is modularity, and weak modularity is invariant under
scalar extension. The definition of weak modularity and these results are our own.

## Setting

Let $\mathcal C$ be a braided pivotal category over a field $k$: a $k$-linear abelian rigid
monoidal category with $k$-bilinear tensor product, a braiding $c$ and a pivotal structure. Traces
are left traces, as on the page [Pivotal and spherical categories](Pivotal.md#Traces-and-dimensions).

## The trace space

**Definition.** The *trace space* $\operatorname{HH}_0(\mathcal C)$ is the quotient of
$\bigoplus_X\operatorname{End}(X)$ by the span of all $fg-gf$ with $f\colon X\to Y$ and
$g\colon Y\to X$. Write $[f]$ for the class of $f\in\operatorname{End}(X)$.

Every trace, and more generally every family of linear maps $\operatorname{End}(X)\to M$ with
$t(fg)=t(gf)$, factors through $\operatorname{HH}_0(\mathcal C)$.

**Proposition.** If $\mathcal C$ is semisimple, $\operatorname{HH}_0(\mathcal C)$ is spanned by
the classes of endomorphisms of simple objects; in particular it is finite-dimensional if
$\mathcal C$ is weak fusion. If $\mathcal C$ is fusion with simple objects $X_1,\dots,X_n$, the
classes $[\operatorname{id}_{X_i}]$ form a basis.

The proof is our own.

```lean-decl
TensorCategory.TraceSpace
TensorCategory.TraceSpace.finiteDimensional
TensorCategory.TraceSpace.linearIndependent_cls_id
```

*Idea of the proof.* An endomorphism of $\bigoplus_qS_q$ has the same class as the sum of its
diagonal components. The classes $[\operatorname{id}_{X_i}]$ are linearly independent because
the linear form $[f]\mapsto\operatorname{tr}(h\mapsto fh\text{ on }\operatorname{Hom}(X_i,X))$
takes the value $\delta_{ij}$ on $[\operatorname{id}_{X_j}]$.

## The trace pairing

**Definition.** The *trace pairing* is the bilinear form on $\operatorname{HH}_0(\mathcal C)$
with values in $\operatorname{End}(\mathbf 1)$ given by
```math
s([f],[g])=\operatorname{Tr}\bigl(c_{Y,X}\circ c_{X,Y}\circ(f\otimes g)\bigr),\qquad
f\in\operatorname{End}(X),\ g\in\operatorname{End}(Y).
```
It is *nondegenerate* if $s(x,y)=0$ for all $y$ implies $x=0$.

The pairing is well defined since the double braiding is natural and the trace is cyclic, and it
is symmetric.

```lean-decl
TensorCategory.tracePairing
TensorCategory.tracePairing_symm
TensorCategory.IsNondegenerate
```

## Trace spherical structures

Modularity needs left and right traces to agree, which for a weak fusion category is a condition
on all endomorphisms, not only on dimensions.

**Definition.** A pivotal structure is *trace spherical* if left and right traces agree.

**Proposition.** A pivotal fusion category is trace spherical if and only if it is spherical,
that is, $\dim(X)=\dim(X^*)$ for all $X$.

The definition is [bruguieres2013center; Section 1E](@cite); the proposition is
[EGNO; Theorem 4.7.15](@cite) together with its converse, as in
[bruguieres2013center; Section 1G](@cite). If $\operatorname{End}(\mathbf 1)=k$, the component
$a_{\mathbf 1}$ of the pivotal structure is the canonical isomorphism, and trace sphericity means
$\operatorname{Tr}(f)=\operatorname{Tr}(f^*)$ for all $f$.

```lean-decl
TensorCategory.IsTraceSpherical
TensorCategory.isTraceSpherical_iff_isSpherical
```

## Modular and weak modular categories

**Definition.** Let $\mathcal C$ be a braided pivotal fusion category with simple objects
$X_1,\dots,X_n$. Its *S-matrix* has the entries
$S_{ij}=\operatorname{Tr}(c_{X_j,X_i}c_{X_i,X_j})$, and $\mathcal C$ is *modular* if it is
spherical and its S-matrix is invertible. A braided pivotal weak fusion category is *weak modular*
if it is trace spherical and its trace pairing is nondegenerate.

The S-matrix is [EGNO; Definition 8.13.2](@cite) and [maurer2024computing; Equation (2.5)](@cite),
modularity [EGNO; Definition 8.13.4](@cite). Weak modularity replaces the modularity of weak
fusion categories in [maurer2024computing; Section 2.4](@cite); see the
[comment](../Literature/maurer2024computing.md#comment-section-2.4) and the
[correction](../Literature/maurer2024computing.md#correction-section-2.4). For the modularity of
[bruguieres2013center; Section 3E](@cite), defined by a Hopf pairing on the coend, see the
[comment](../Literature/bruguieres2013center.md#comment-section-3e).

```lean-decl
TensorCategory.sMatrix
TensorCategory.IsModular
TensorCategory.IsWeakModular
```

**Theorem.** For a braided pivotal fusion category the trace pairing is nondegenerate if and only
if the S-matrix is invertible. Hence a fusion category is weak modular if and only if it is
modular.

The theorem is our own.

```lean-decl
TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero
TensorCategory.isWeakModular_iff_isModular
```

*Idea of the proof.* The classes $[\operatorname{id}_{X_i}]$ form a basis of
$\operatorname{HH}_0(\mathcal C)$, and in this basis the Gram matrix of the trace pairing is the
S-matrix.

## Modularity under scalar extension

**Theorem.** Let $K/k$ be a field extension and let $\mathcal C$ be a braided pivotal weak fusion
category such that [$\mathcal C\boxtimes K$](ScalarExtension.md) is weak fusion, for instance
$k$ perfect. Then $\mathcal C$ is weak modular if and only if $\mathcal C\boxtimes K$ is. If
$\mathcal C\boxtimes K$ is split, for instance $K$ algebraically closed, then $\mathcal C$ is weak
modular if and only if $\mathcal C\boxtimes K$ is modular.

The theorem is our own.

```lean-decl
TensorCategory.ScalarExt.iota
TensorCategory.ScalarExt.isWeakModular_iff
TensorCategory.ScalarExt.isWeakModular_iff_isModular
```

*Idea of the proof.* The functor $\mathcal C\to\mathcal C\boxtimes K$ induces a $k$-linear map
$\iota\colon\operatorname{HH}_0(\mathcal C)\to\operatorname{HH}_0(\mathcal C\boxtimes K)$. Its
image spans over $K$: an endomorphism $f$ of $(X,p)$ has the same class as the endomorphism $pfp$
of $(X,1)$, which is a $K$-linear combination of morphisms of $\mathcal C$. It is injective: a
linear form $\varphi$ on $\operatorname{HH}_0(\mathcal C)$ extends to the linear form
$a\otimes f\mapsto a\varphi([f])$ on $\operatorname{HH}_0(\mathcal C\boxtimes K)$. Since traces
and braidings of $\mathcal C\boxtimes K$ are computed in $\mathcal C$, $\iota$ is compatible with
the trace pairings. If the pairing of $\mathcal C\boxtimes K$ is nondegenerate, so is that of
$\mathcal C$, since $\iota$ is injective and its image spans. Conversely, choose a basis $(b_j)$
of $\operatorname{HH}_0(\mathcal C)$ and, by nondegeneracy, elements $e_l$ with
$s(b_j,e_l)=\delta_{jl}$. If $z=\sum_ja_j\iota(b_j)$ pairs trivially with everything, then
$0=s(z,\iota(e_l))=a_l$.
