# The Grothendieck ring

The Grothendieck ring of a multifusion category records how tensor products of simple objects
decompose. Its combinatorial structure is that of a multifusion ring. This page defines
multifusion rings, shows that the Grothendieck ring of a multifusion category over an arbitrary
field is one, and that simple objects are isomorphic to their double duals. The definitions and
results are those of [EGNO; Chapters 3 and 4](@cite).

## Setting

Let $k$ be a field. Fusion and multifusion categories over $k$ are defined on the page
[Fusion categories](Fusion.md#Fusion-and-weak-fusion-categories).

## Multifusion rings

**Definition.** Let $A$ be a ring which is free of finite rank as a $\mathbb Z$-module, with a
basis $(b_i)_{i\in I}$. Write
```math
b_ib_j=\sum_{l\in I}N_{ij}^l\,b_l,\qquad 1=\sum_{i\in I}u_i\,b_i ,
```
and let $\tau\colon A\to\mathbb Z$ be the linear map with $\tau(b_i)=1$ if $u_i\neq0$ and
$\tau(b_i)=0$ otherwise. Then $A$ is a *multifusion ring* if

1. all $N_{ij}^l$ and $u_i$ are nonnegative,
2. there is an involution $i\mapsto i^*$ of $I$ whose linear extension is an anti-involution of
   $A$,
3. $\tau(b_ib_j)=1$ if $i=j^*$, and $\tau(b_ib_j)=0$ otherwise.

It is a *fusion ring* if in addition $1$ is a basis element.

This is [EGNO; Definitions 3.1.1, 3.1.3 and 3.1.7](@cite). The ring is determined by the numbers
$N_{ij}^l$ and $u_i$, so in Lean a multifusion ring is given by these numbers and the involution,
and the ring is constructed on $\mathbb Z^I$. The condition on the involution then reads
$N_{j^*i^*}^{l^*}=N_{ij}^l$.

```lean-decl
TensorCategory.MultifusionRing
TensorCategory.MultifusionRing.Elem
TensorCategory.MultifusionRing.IsUnital
```

## The unit and the cyclic symmetry

**Proposition.** In a multifusion ring, every $u_i$ is $0$ or $1$, and $N_{ij}^{k^*}$ is
invariant under cyclic permutations of $i,j,k$.

This is [EGNO; Propositions 3.1.4 and 3.1.6](@cite).

```lean-decl
TensorCategory.MultifusionRing.unit_eq
TensorCategory.MultifusionRing.N_cyclic
```

## Multiplicities

Multiplicities of simple objects are defined by dimensions of morphism spaces, which makes them
computable from the category.

**Definition.** Let $\mathcal C$ be a $k$-linear abelian category with finite-dimensional
morphism spaces which is semisimple and split, with simple objects $(X_i)_{i\in I}$ up to
isomorphism. The *multiplicity* of $X_i$ in an object $X$ is
$[X:X_i]=\dim_k\operatorname{Hom}(X_i,X)$.

**Proposition.** For all objects $X,Y$ of $\mathcal C$,
```math
\dim_k\operatorname{Hom}(X,Y)=\sum_{i\in I}[X:X_i]\,[Y:X_i].
```
In particular, $\dim_k\operatorname{Hom}(X,Y)=\dim_k\operatorname{Hom}(Y,X)$.

The proof is our own.

```lean-decl
TensorCategory.mult
TensorCategory.finrank_hom_eq_sum
TensorCategory.finrank_hom_comm
```

## The Grothendieck ring of a multifusion category

**Theorem.** Let $\mathcal C$ be a multifusion category over $k$, with simple objects
$(X_i)_{i\in I}$ up to isomorphism. Then the numbers
```math
N_{ij}^l=[X_i\otimes X_j:X_l],\qquad u_i=[\mathbf 1:X_i],
```
together with the involution $i\mapsto i^*$ given by $X_{i^*}\cong X_i^*$, form a multifusion
ring, the *Grothendieck ring* of $\mathcal C$. If $\mathcal C$ is a fusion category, it is a
fusion ring. The class $[X]=\sum_i[X:X_i]\,b_i$ of an object satisfies $[X\otimes Y]=[X][Y]$ and
$[\mathbf 1]=1$.

This is [EGNO; Definition 4.5.2 and Proposition 4.9.1](@cite). The numbers $N_{ij}^l$ are the
*fusion rules* of $\mathcal C$ [EGNO; Remark 4.5.3](@cite).

```lean-decl
TensorCategory.grothendieckRing
TensorCategory.isUnital_grothendieckRing
TensorCategory.toElem_tensor
```

*Idea of the proof.* The proof rests on the $k$-linear isomorphisms
```math
\operatorname{Hom}(Y^*\otimes X,Z)\cong\operatorname{Hom}(X,Y\otimes Z),\qquad
\operatorname{Hom}(X\otimes Y,Z)\cong\operatorname{Hom}(X,Z\otimes Y^*)
```
of [EGNO; Proposition 2.10.8](@cite) and on the symmetry of $\dim_k\operatorname{Hom}$. That a
simple object occurs at most once in $\mathbf 1$ follows from the commutativity of
$\operatorname{End}(\mathbf 1)$.

## Double duals of simple objects

**Proposition.** Let $\mathcal C$ be a multifusion category. Then $X^{**}\cong X$ for every
simple object $X$.

This is [EGNO; Proposition 4.8.1](@cite).

```lean-decl
TensorCategory.nonempty_iso_dual_dual
```

*Idea of the proof.* By the same isomorphisms,
$\dim_k\operatorname{Hom}(X,X^{**})=\dim_k\operatorname{End}(X^*)=1$. Since $X^{**}$ is simple
by [Duals of simple objects](Duals.md#Duals-of-simple-objects), a nonzero morphism
$X\to X^{**}$ is an isomorphism.
