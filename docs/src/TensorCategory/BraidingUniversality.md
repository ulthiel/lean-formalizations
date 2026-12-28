# Braiding universality

In a unitary braided fusion category, the braid group $B_n$ acts on the $n$-th tensor power of an
object by unitary automorphisms. The question is how large the closure of its image is. This page
gives the criterion of [thiel2026braiding; Theorem 1.2](@cite), in terms of $B_3$ and $B_4$, for
this closure to contain the special unitary groups of all spaces $\operatorname{Hom}(T,X^{\otimes n})$
independently, for all $n\ge4$, and a version that can be checked in a braided category
equivalent to a unitary one [thiel2026braiding; Lemma 2.6](@cite). The proof follows
[thiel2026braiding](@citet).

## Setting

Let $\mathcal C$ be a unitary braided fusion category over $\mathbb C$, as on the page
[Unitary categories](Unitary.md), and let $X$ be an object of $\mathcal C$. Here
$X^{\otimes n}=(\cdots((\mathbf 1\otimes X)\otimes X)\cdots)\otimes X$ is bracketed to the left and
starts with the unit object. The generator $\sigma_i$ of $B_n$ acts by the braiding $c_{X,X}$ of
the factors $i$ and $i+1$, conjugated by associators, as on the page
[Braid group actions](BraidGroup.md#The-action-on-tensor-powers). A *braid* on $n$ strands is a
composition of generators and their inverses, and $G_{X,n}$ is the closure of the set of braids in
$\operatorname{End}(X^{\otimes n})$, a finite-dimensional complex vector space.

For a simple object $T$ let $V(T,n)=\operatorname{Hom}(T,X^{\otimes n})$. This is a Hermitian
space with the form given by $f^\dagger g=\langle f,g\rangle\operatorname{id}_T$, and $B_n$ acts
on it by unitary transformations. Since
$\operatorname{End}(X^{\otimes n})=\prod_T\operatorname{End}(V(T,n))$, where $T$ runs over the
simple objects up to isomorphism, $G_{X,n}$ is contained in $\prod_T\mathrm U(V(T,n))$. Let
$\mathrm{SU}_X(n)$ be the group of unitary automorphisms of $X^{\otimes n}$ which act with
determinant one on $V(T,n)$ for every simple object $T$; under the isomorphism above,
$\mathrm{SU}_X(n)=\prod_T\mathrm{SU}(V(T,n))$.

In Lean, `rp X P n` is $P\otimes X^{\otimes n}$, `gen X P n i` is $\sigma_{i+1}$ on $n+2$
strands, and `braidClosure X n` is $G_{X,n+4}$.

```lean-decl
TensorCategory.BraidingUniversality.IsBraid
TensorCategory.BraidingUniversality.braidClosure
TensorCategory.BraidingUniversality.SUnitary
```

## The conditions of the criterion

The criterion has three conditions on a set $\mathcal S$ of simple objects. The second compares
spaces on three and four strands. If a simple object $T$ occurs exactly once in $S\otimes X$, then
$V(S,3)$ is a subspace of $V(T,4)$: for a nonzero $g\colon T\to S\otimes X$, the map
$\iota_g\colon V(S,3)\to V(T,4)$, $f\mapsto(f\otimes\operatorname{id}_X)\circ g$, is injective,
and its image does not depend on $g$.

**Definition.**

1. (Start) If $S\in\mathcal S$, then $\dim V(S,3)\ge3$ and $G_{X,3}$ contains
   $\mathrm{SU}(V(S,3))$, acting trivially on $V(T,3)$ for all simple objects $T\not\cong S$.
2. (Connection) For every simple object $T$ there is $S\in\mathcal S$ such that $T$ occurs in
   $S\otimes X$ and the subspace $\sigma_3V(S,3)$ of $V(T,4)$ is not orthogonal to $V(S,3)$.
3. (Separation) The representations $V(T,4)$ of $B_4$, for $T$ simple, are irreducible and
   pairwise non-isomorphic for non-isomorphic $T$.

These are the conditions of [thiel2026braiding; Theorem 1.2](@cite). In Lean, (2) says that
$\iota_g(f')^\dagger\circ\sigma_3\circ\iota_g(f)\ne0$ for some $g$ and $f,f'\in V(S,3)$.

```lean-decl
TensorCategory.BraidingUniversality.StartCondition
TensorCategory.BraidingUniversality.Connected
TensorCategory.BraidingUniversality.FourStrands
```

## The universality criterion

**Theorem.** Let $X$ be a self-dual simple object of $\mathcal C$. Suppose that every simple
object occurs in $X^{\otimes3}$, and that every simple object occurs at most once in $S\otimes X$
for every simple object $S$. Suppose moreover that there is a set $\mathcal S$ of simple objects
such that conditions (1), (2) and (3) hold. Then, for all $n\ge4$,
```math
\mathrm{SU}_X(n)\subseteq G_{X,n}\quad\text{and}\quad G_{X,n}^\circ=\mathrm{SU}_X(n),
```
where $G_{X,n}^\circ$ is the identity component of $G_{X,n}$.

This is [thiel2026braiding; Theorem 1.2](@cite).

```lean-decl
TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure
TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq
```

*Idea of the proof.*

1. Since every simple object occurs at most once in $S\otimes X$, the restriction of $V(T,n)$ to
   the braid group on the first $n-1$ strands is the orthogonal direct sum of the subspaces
   $V(S,n-1)$, where $S$ runs over the simple objects such that $T$ occurs in $S\otimes X$.
2. By (3), the braids span $\operatorname{End}(X^{\otimes4})$, hence
   $\operatorname{End}(X^{\otimes n})$ for all $n\ge4$ by the
   [span of the braids](#The-span-of-the-braids).
3. For $n=4$ and $S\in\mathcal S$, condition (1) gives $\mathfrak{sl}(V(S,3))$, acting on the
   subspace $V(S,3)$ of each $V(T,4)$, in the complexified Lie algebra $\mathfrak l$ of
   $G_{X,4}$. With (2) and (3), the associative algebra generated by the commutators of elements
   of $\mathfrak l$ is all of $\operatorname{End}(X^{\otimes4})$
   [thiel2026braiding; Lemma 2.2](@cite). It follows that $\mathfrak l$ contains
   $\mathfrak{sl}(V(T,4))$ for every $T$ [thiel2026braiding; Lemma 2.3](@cite), hence
   $\mathrm{SU}_X(4)\subseteq G_{X,4}$.
4. In the step from $n$ to $n+1$, the associative algebra generated by the commutators contains
   $\operatorname{End}(X^{\otimes n})$ and is stable under conjugation by braids, so it contains
   the image of $B_{n+1}$ and is all of $\operatorname{End}(X^{\otimes(n+1)})$ by step 2. Lemma
   2.3 applies as before, with $\mathfrak{sl}(V(S,n))$ in place of $\mathfrak{sl}(V(S,3))$.
5. By [Vafa's theorem](Ribbon.md#Vafa's-theorem), $c_{X,X}$ has finite order, so the
   determinants of all elements of $G_{X,n}$ on all $V(T,n)$ are roots of unity of a common
   order. Hence $G_{X,n}^\circ\subseteq\mathrm{SU}_X(n)$, and equality holds since
   $\mathrm{SU}_X(n)$ is connected.

## The span of the braids

Step 2 of the proof needs no unitary structure and no bound on multiplicities.

**Proposition.** Let $\mathcal C$ be a semisimple abelian braided monoidal category, linear over
$\mathbb C$ with bilinear tensor product, and let $X$ be a self-dual object such that every
simple object occurs in $X^{\otimes n}$ for all $n\ge3$. If the braids on four strands span
$\operatorname{End}(X^{\otimes4})$, then the braids on $n$ strands span
$\operatorname{End}(X^{\otimes n})$ for all $n\ge4$.

This generalizes [thiel2026braiding; Lemma 2.1](@cite).

```lean-decl
TensorCategory.BraidingUniversality.forall_br_of_forall_br_two
```

## The start on three strands

Condition (1) can be checked on $B_3$ alone. Let $S$ be a simple object and $V=V(S,3)$. The group
$B_3$ acts on $\operatorname{End}(V)$ by conjugation, and on its subspace $\mathfrak{sl}(V)$ of
endomorphisms of trace zero.

**Proposition.** Suppose that the image of $B_3$ in $\mathrm{PU}(V)$ is infinite, that the
representation $\mathfrak{sl}(V)$ of $B_3$ is irreducible, and that it does not occur in
$\operatorname{End}(V(T,3))$ for any simple object $T\not\cong S$. Then $G_{X,3}$ contains
$\mathrm{SU}(V)$, acting trivially on $V(T,3)$ for all simple objects $T\not\cong S$.

This is [thiel2026braiding; Lemma 2.5](@cite). In Lean, the last hypothesis says that every
$B_3$-equivariant linear map $\mathfrak{sl}(V)\to\operatorname{End}(V(T,3))$ is zero; this is
equivalent since $\mathfrak{sl}(V)$ is irreducible.

```lean-decl
TensorCategory.BraidingUniversality.StartHypotheses
TensorCategory.BraidingUniversality.mem_braidClosureThree_of_startHypotheses
TensorCategory.BraidingUniversality.startCondition_of_startHypotheses
```

*Idea of the proof.* The hypotheses give $\mathfrak{sl}(V)\subseteq\mathfrak l_3$ for the
complexified Lie algebra $\mathfrak l_3$ of $G_{X,3}$, and the statement follows by
exponentiating.

## Conditions without a unitary structure

The conditions of the criterion can be checked in a braided category without a unitary
structure. Let $F\colon\mathcal D\to\mathcal C$ be a $\mathbb C$-linear braided monoidal
equivalence from a braided fusion category $\mathcal D$ over $\mathbb C$ to $\mathcal C$, and let
$X$ be an object of $\mathcal D$ such that every simple object $T$ occurs at most once in
$S\otimes X$ for every simple object $S$. The spaces $V_X(T,n)=\operatorname{Hom}(T,X^{\otimes n})$
carry representations of $B_n$ as before. Conditions (1) and (2) and the hypotheses on three
strands involve the dagger, so they are replaced by conditions (1') and (2') below.

Condition (2') uses a decomposition of $V_X(T,4)$ for a simple object $T$. For every simple object
$S'$ such that $T$ occurs in $S'\otimes X$, fix a nonzero $g_{S'}\colon T\to S'\otimes X$. Then
$f\mapsto(f\otimes\operatorname{id}_X)\circ g_{S'}$ embeds $V_X(S',3)$ into $V_X(T,4)$, and $V_X(T,4)$
is the direct sum of these images, where $S'$ runs over the simple objects up to isomorphism; this
is a decomposition as a representation of $B_3$. Let $\pi_S\colon V_X(T,4)\to V_X(S,3)$ be the
projection along the other summands.

**Definition.**

- (1') If $S\in\mathcal S$, then $\dim V_X(S,3)\ge3$, the image of $B_3$ in
  $\mathrm{PGL}(V_X(S,3))$ is infinite, and $\mathfrak{sl}(V_X(S,3))$ is irreducible and does not
  occur in $\operatorname{End}(V_X(T,3))$ for $T\not\cong S$.
- (2') For every simple object $T$ there is $S\in\mathcal S$ such that $T$ occurs in $S\otimes X$
  and $\pi_S\sigma_3$ is nonzero on $V_X(S,3)$.
- (3') The representations $V_X(T,4)$ of $B_4$, for $T$ simple, are irreducible and pairwise
  non-isomorphic for non-isomorphic $T$.

```lean-decl
TensorCategory.BraidingUniversality.StartHypothesesNoDagger
TensorCategory.BraidingUniversality.branchMap
TensorCategory.BraidingUniversality.branchProj
```

**Proposition.**

1. For an isomorphism $e\colon F(T)\to T'$, the map $f\mapsto J_n\circ F(f)\circ e^{-1}$, where
   $J_n\colon F(X^{\otimes n})\to F(X)^{\otimes n}$ is the isomorphism given by the monoidal
   structure of $F$, is an isomorphism $V_X(T,n)\to V_{F(X)}(T',n)$ of representations of $B_n$,
   compatible with the decomposition along $V_X(S,n-1)$. The representations $V_X(T,n)$,
   $\operatorname{End}(V_X(T,n))$ and $\mathfrak{sl}(V_X(T,n))$ of $B_n$ are semisimple.
2. Let $X$ be self-dual and simple, and suppose that every simple object occurs in
   $X^{\otimes3}$. Let $\mathcal S$ be a set of simple objects of $\mathcal D$ such that (1'),
   (2') and (3') hold. Then $F(X)$ and $F(\mathcal S)$ satisfy the hypotheses of the
   universality criterion, so $\mathrm{SU}_{F(X)}(n)\subseteq G_{F(X),n}$ and
   $G_{F(X),n}^\circ=\mathrm{SU}_{F(X)}(n)$ for all $n\ge4$.

This is [thiel2026braiding; Lemma 2.6](@cite).

```lean-decl
TensorCategory.BraidingUniversality.homTransport_gen
TensorCategory.BraidingUniversality.hypotheses_of_equivalence
TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq_of_equivalence
```

*Idea of the proof.* Conditions (1'), (2') and (3') are transported along $F$. Condition (2') is
transported in a form without projections: there are morphisms $g\colon T\to S\otimes X$,
$p\colon S\otimes X\to T$, $f\colon S\to X^{\otimes3}$ and $q\colon X^{\otimes3}\to S$ such that
$p\circ(q\otimes\operatorname{id}_X)\circ\sigma_3\circ(f\otimes\operatorname{id}_X)\circ g\ne0$.
This is equivalent to (2') because composition with $E\otimes\operatorname{id}_X$, for the
idempotent $E$ of $X^{\otimes3}$ onto the sum of its simple summands isomorphic to $S$, is the
projection of $V_X(T,4)$ onto the image of $V_X(S,3)$. In $\mathcal C$, the decomposition of
$V(T,4)$
is orthogonal, which gives condition (2), and condition (1) follows from the
[start on three strands](#The-start-on-three-strands).
