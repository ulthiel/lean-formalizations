# Braiding universality

Let $\mathcal C$ be a unitary braided fusion category over $\mathbb C$, see
[Unitary categories](Unitary.md), and let $X$ be an object of $\mathcal C$. The braid group $B_n$ acts on
$X^{\otimes n}$ by unitary automorphisms, see [Braid group actions](BraidGroup.md). For a simple object $T$
let $V(T,n)=\operatorname{Hom}(T,X^{\otimes n})$. This is a Hermitian space with the form given by
$f^\dagger g=\langle f,g\rangle\operatorname{id}_T$, and $B_n$ acts on it by unitary transformations. Since
$\operatorname{End}(X^{\otimes n})=\prod_T\operatorname{End}(V(T,n))$, where $T$ runs over the simple objects up to
isomorphism, the closure $G_{X,n}$ of the image of $B_n$ is contained in $\prod_T\mathrm U(V(T,n))$. The question
is how large it is. [thiel2026braiding; Theorem 1.2](@cite) gives a criterion, in terms of $B_3$ and $B_4$, for
$G_{X,n}$ to contain $\prod_T\mathrm{SU}(V(T,n))$ for all $n\ge4$.

## Braids and their closures

Here $X^{\otimes n}=(\cdots((\mathbf 1\otimes X)\otimes X)\cdots)\otimes X$ is bracketed to the left and starts
with the unit object; it differs from the tensor power $P_n$ of [Braid group actions](BraidGroup.md) by the
factor $\mathbf 1$. The generator $\sigma_i$ acts by the braiding $c_{X,X}$ of the factors $i$ and $i+1$, conjugated
by associators. A *braid* on $n$ strands is a composition of generators and their inverses, and $G_{X,n}$ is the
closure of the set of braids in $\operatorname{End}(X^{\otimes n})$, a finite-dimensional complex vector space.
Let $\mathrm{SU}_X(n)$ be the set of unitary automorphisms of $X^{\otimes n}$ which act with determinant one on
$V(T,n)$ for every simple object $T$. Under the isomorphism above, $\mathrm{SU}_X(n)=\prod_T\mathrm{SU}(V(T,n))$.

In Lean, `rp X P n` is $P\otimes X^{\otimes n}$, `gen X P n i` is $\sigma_{i+1}$ on $n+2$ strands, and
`braidClosure X n` is $G_{X,n+4}$.

```lean-decl
TensorCategory.BraidingUniversality.rp
TensorCategory.BraidingUniversality.gen
TensorCategory.BraidingUniversality.IsBraid
TensorCategory.BraidingUniversality.braidClosure
TensorCategory.BraidingUniversality.braidClosureThree
TensorCategory.BraidingUniversality.SUnitary
```

## The theorem

The theorem has three conditions on a set $\mathcal S$ of simple objects. If a simple object $T$ occurs exactly
once in $S\otimes X$, then $V(S,3)$ is a subspace of $V(T,4)$: for a nonzero $g\colon T\to S\otimes X$, the map
$\iota_g\colon V(S,3)\to V(T,4)$, $f\mapsto(f\otimes\operatorname{id}_X)\circ g$, is injective, and its image does
not depend on $g$.

1. (Start) If $S\in\mathcal S$, then $\dim V(S,3)\ge3$ and $G_{X,3}$ contains $\mathrm{SU}(V(S,3))$, acting
   trivially on $V(T,3)$ for all simple objects $T\not\cong S$.
2. (Connection) For every simple object $T$ there is $S\in\mathcal S$ such that $T$ occurs in $S\otimes X$ and
   the subspace $\sigma_3V(S,3)$ of $V(T,4)$ is not orthogonal to $V(S,3)$.
3. (Separation) The representations $V(T,4)$ of $B_4$, for $T$ simple, are irreducible and pairwise
   non-isomorphic for non-isomorphic $T$.

In Lean, (2) says that $\iota_g(f')^\dagger\circ\sigma_3\circ\iota_g(f)\ne0$ for some $g$ and
$f,f'\in V(S,3)$.

```lean-decl
TensorCategory.BraidingUniversality.StartCondition
TensorCategory.BraidingUniversality.Connected
TensorCategory.BraidingUniversality.FourStrands
```

```result
source: thiel2026braiding
item: Theorem 1.2
sort: 1.2
status: formalized
lean: TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure
lean: TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq

The closures of the braid group images contain the special unitary groups of the spaces $V(T,n)$
independently, for $n\ge4$, and they are their identity components.
```

**Theorem.** Let $X$ be a self-dual simple object of $\mathcal C$. Suppose that every simple object occurs in
$X^{\otimes3}$, and that every simple object occurs at most once in $S\otimes X$ for every simple object $S$.
Suppose moreover that there is a set $\mathcal S$ of simple objects such that (1), (2) and (3) hold. Then, for all
$n\ge4$,
```math
\mathrm{SU}_X(n)\subseteq G_{X,n}\quad\text{and}\quad G_{X,n}^\circ=\mathrm{SU}_X(n),
```
where $G_{X,n}^\circ$ is the identity component of $G_{X,n}$.

```lean-decl
TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure
TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq
```

```result
source: thiel2026braiding
item: Lemma 2.1
sort: 2.1
status: formalized
lean: TensorCategory.BraidingUniversality.forall_br_of_forall_br_two

If the braids on four strands span $\operatorname{End}(X^{\otimes4})$, they span $\operatorname{End}(X^{\otimes n})$
for all $n\ge4$.
```

```result
source: thiel2026braiding
item: Lemma 2.2
sort: 2.2
status: formalized
lean: UnitaryGroup.derivedAlgebra_eq_top
lean: TensorCategory.BraidingUniversality.BraidTower.derivedAlgebra_eq_top

The commutators of the complexified Lie algebra of $G_{X,n}$ generate $\operatorname{End}(X^{\otimes n})$ for
$n\ge4$.
```

```result
source: thiel2026braiding
item: Lemma 2.3
sort: 2.3
status: formalized
lean: UnitaryGroup.SUFam_subset_of_derivedAlgebra_eq_top

A Lie algebra lemma: a Lie algebra containing $\mathfrak{sl}(W)$ whose commutators generate everything contains
$\mathfrak{sl}(V_j)$.
```

The proof follows [thiel2026braiding](@citet).

1. Choose representatives of the simple objects. Since every simple object occurs at most once in
   $S\otimes X$, orthonormal bases of the spaces $V(T,n)$ are given by paths in the fusion graph of $X$, and in
   these bases $\sigma_1,\dots,\sigma_{n-2}$ act by the block diagonal matrices of the action on $n-1$ strands.
   So $G_{X,n}$ becomes a closed group of families of unitary matrices.
2. By (3), the braids span $\operatorname{End}(X^{\otimes4})$. Since $X$ is self-dual and every simple object
   occurs in $X^{\otimes3}$, a rigidity argument shows that they span $\operatorname{End}(X^{\otimes n})$ for all
   $n\ge4$ [thiel2026braiding; Lemma 2.1](@cite).
3. For $n=4$, condition (1) gives the matrices of trace zero on $V(S,3)$, embedded block diagonally, in the
   complexified Lie algebra $\mathfrak l$ of $G_{X,4}$, and (2) says that the generators have nonzero diagonal
   blocks there. With step 2, the associative algebra generated by the commutators of elements of $\mathfrak l$
   is all of $\operatorname{End}(X^{\otimes4})$ [thiel2026braiding; Lemma 2.2](@cite). It follows that
   $\mathfrak l$ contains all matrices of trace zero [thiel2026braiding; Lemma 2.3](@cite), hence
   $\mathrm{SU}_X(4)\subseteq G_{X,4}$.
4. The step from $n$ to $n+1$ is the same argument, where $\mathrm{SU}_X(n)$ embedded block diagonally takes the
   place of (1).
5. By Vafa's theorem, $c_{X,X}$ has finite order, so the determinants of all elements of $G_{X,n}$ on all
   $V(T,n)$ are roots of unity of a common order. Hence $G_{X,n}^\circ\subseteq\mathrm{SU}_X(n)$, and equality holds
   since $\mathrm{SU}_X(n)$ is connected.

```lean-decl
TensorCategory.BraidingUniversality.forall_br_of_forall_br_two
UnitaryGroup.derivedAlgebra_eq_top
TensorCategory.BraidingUniversality.BraidTower.derivedAlgebra_eq_top
UnitaryGroup.SUFam_subset_of_derivedAlgebra_eq_top
```

[thiel2026braiding](@citet) proves Lemma 2.3 with the representation theory of $\mathfrak{sl}$; the formal proof
uses matrix units instead, and so do the formal proofs of Lemma 2.2 and of the step from $n$ to $n+1$, which work
with matrices in orthonormal bases given by paths.

## The start on three strands

The next lemma gives a criterion for condition (1) of the theorem in terms of $B_3$. Let $S$ be a simple object
and $V=V(S,3)$. The group $B_3$ acts on $\operatorname{End}(V)$ by conjugation, and on its subspace
$\mathfrak{sl}(V)$ of endomorphisms of trace zero.

```result
source: thiel2026braiding
item: Lemma 2.5
sort: 2.5
status: formalized
lean: TensorCategory.BraidingUniversality.StartHypotheses
lean: TensorCategory.BraidingUniversality.mem_braidClosureThree_of_startHypotheses
lean: TensorCategory.BraidingUniversality.startCondition_of_startHypotheses

A criterion for condition (1) of Theorem 1.2 in terms of the braid group on three strands.
```

**Lemma.** Suppose that the image of $B_3$ in $\mathrm{PU}(V)$ is infinite, that the representation
$\mathfrak{sl}(V)$ of $B_3$ is irreducible, and that it does not occur in $\operatorname{End}(V(T,3))$ for any
simple object $T\not\cong S$. Then $G_{X,3}$ contains $\mathrm{SU}(V)$, acting trivially on $V(T,3)$ for all simple
objects $T\not\cong S$.

In Lean, the last hypothesis says that every $B_3$-equivariant linear map
$\mathfrak{sl}(V)\to\operatorname{End}(V(T,3))$ is zero; this is equivalent since $\mathfrak{sl}(V)$ is irreducible.

```lean-decl
TensorCategory.BraidingUniversality.StartHypotheses
TensorCategory.BraidingUniversality.mem_braidClosureThree_of_startHypotheses
TensorCategory.BraidingUniversality.startCondition_of_startHypotheses
```

The hypotheses give $\mathfrak{sl}(V)\subseteq\mathfrak l_3$ for the complexified Lie algebra $\mathfrak l_3$ of
$G_{X,3}$, and the lemma follows by exponentiating. [thiel2026braiding](@citet) proves the inclusion with the
decomposition of $\operatorname{End}(X^{\otimes3})$ into irreducible representations of $B_3$; the formal proof
uses matrix units instead.

## Braided equivalences

The conditions of the theorem can be checked in a braided category without a unitary structure. Let
$F\colon\mathcal D\to\mathcal C$ be a $\mathbb C$-linear braided monoidal equivalence from a braided fusion category
$\mathcal D$ over $\mathbb C$ to $\mathcal C$, and let $X$ be an object of $\mathcal D$ such that every simple object
$T$ occurs at most once in $S\otimes X$ for every simple object $S$. The spaces $V_X(T,n)=\operatorname{Hom}(T,X^{\otimes n})$
carry representations of $B_n$ as before. Since conditions (1) and (2) and the hypotheses of the lemma above
involve the dagger, they are replaced by conditions (1') and (2') below.

Condition (2') uses a decomposition of $V(T,4)$ for a simple object $T$. For every simple object $S'$ such that $T$
occurs in $S'\otimes X$, fix a nonzero $g_{S'}\colon T\to S'\otimes X$. Then
$f\mapsto(f\otimes\operatorname{id}_X)\circ g_{S'}$ embeds $V(S',3)$ into $V(T,4)$, and $V(T,4)$ is the direct sum
of these images, where $S'$ runs over the simple objects up to isomorphism; this is a decomposition as a
representation of $B_3$. Let $\pi_S\colon V(T,4)\to V(S,3)$ be the projection along the other summands.

- (1') If $S\in\mathcal S$, then $\dim V_X(S,3)\ge3$, the image of $B_3$ in $\mathrm{PGL}(V_X(S,3))$ is
  infinite, and $\mathfrak{sl}(V_X(S,3))$ is irreducible and does not occur in $\operatorname{End}(V_X(T,3))$ for
  $T\not\cong S$.
- (2') For every simple object $T$ there is $S\in\mathcal S$ such that $T$ occurs in $S\otimes X$ and
  $\pi_S\sigma_3$ is nonzero on $V_X(S,3)$.
- (3') The representations $V_X(T,4)$ of $B_4$, for $T$ simple, are irreducible and pairwise non-isomorphic for
  non-isomorphic $T$.

```lean-decl
TensorCategory.BraidingUniversality.StartHypothesesNoDagger
TensorCategory.BraidingUniversality.branchMap
TensorCategory.BraidingUniversality.branchProj
```

```result
source: thiel2026braiding
item: Lemma 2.6 (1)
sort: 2.6.1
status: formalized
lean: TensorCategory.BraidingUniversality.homTransport_gen
lean: TensorCategory.BraidingUniversality.homTransport_branch
lean: TensorCategory.BraidingUniversality.exists_braid_invariant_compl
lean: TensorCategory.BraidingUniversality.exists_conj_invariant_compl
lean: TensorCategory.BraidingUniversality.exists_conj_invariant_compl_sl

A braided equivalence induces isomorphisms of the representations $V_X(T,n)$ of $B_n$, compatible
with the branching, and these representations, their endomorphism spaces and their
$\mathfrak{sl}$ are semisimple.
```

```result
source: thiel2026braiding
item: Lemma 2.6 (2)
sort: 2.6.2
status: formalized
lean: TensorCategory.BraidingUniversality.hypotheses_of_equivalence

Conditions (1'), (2') and (3') in a braided category equivalent to a unitary one imply the
hypotheses of Theorem 1.2.
```

**Lemma.**
1. For an isomorphism $e\colon F(T)\to T'$, the map $f\mapsto J_n\circ F(f)\circ e^{-1}$, where
   $J_n\colon F(X^{\otimes n})\to F(X)^{\otimes n}$ is the isomorphism given by the monoidal structure of $F$, is an
   isomorphism $V_X(T,n)\to V_{F(X)}(T',n)$ of representations of $B_n$, compatible with the decomposition along
   $V_X(S,n-1)$. The representations $V_X(T,n)$, $\operatorname{End}(V_X(T,n))$ and
   $\mathfrak{sl}(V_X(T,n))$ of $B_n$ are semisimple.
2. Let $X$ be self-dual and simple, and suppose that every simple object occurs in $X^{\otimes3}$. Let
   $\mathcal S$ be a set of simple objects of $\mathcal D$ such that (1'), (2') and (3') hold. Then $F(X)$ and $F(\mathcal S)$
   satisfy the hypotheses of the theorem.

```lean-decl
TensorCategory.BraidingUniversality.homTransport_gen
TensorCategory.BraidingUniversality.homTransport_branch
TensorCategory.BraidingUniversality.exists_braid_invariant_compl
TensorCategory.BraidingUniversality.exists_conj_invariant_compl
TensorCategory.BraidingUniversality.exists_conj_invariant_compl_sl
TensorCategory.BraidingUniversality.hypotheses_of_equivalence
TensorCategory.BraidingUniversality.sUnitary_subset_braidClosure_of_equivalence
TensorCategory.BraidingUniversality.connectedComponentIn_braidClosure_eq_of_equivalence
```

In the proof of (2), condition (2') is first rewritten without projections: it holds if and only if there are
morphisms $g\colon T\to S\otimes X$, $p\colon S\otimes X\to T$, $f\colon S\to X^{\otimes3}$ and
$q\colon X^{\otimes3}\to S$ such that $p\circ(q\otimes\operatorname{id}_X)\circ\sigma_3\circ(f\otimes\operatorname{id}_X)\circ g\ne0$.
This form is transported along $F$. To prove the equivalence, let $e$ be the endomorphism of $X^{\otimes3}$ which is
the identity on the simple summands isomorphic to $S$ and zero on the others, for a decomposition of $X^{\otimes3}$
into simple objects. Composition with $e\otimes\operatorname{id}_X$ is the projection of $V(T,4)$ to the image of
$V(S,3)$, and $q\circ e=q$ for every $q\colon X^{\otimes3}\to S$. If $\pi_S\sigma_3$ is nonzero on $V(S,3)$, then
$(q\otimes\operatorname{id}_X)\circ\sigma_3\circ(f\otimes\operatorname{id}_X)\circ g\ne0$ for some $f$ and one of the
projections $q$ to the summands of $e$; since $T$ is simple and $\mathcal D$ is semisimple, some $p$ gives a nonzero
composition. The converse follows from $q\circ e=q$.

```lean-decl
TensorCategory.BraidingUniversality.ConnectedNoDagger
TensorCategory.BraidingUniversality.connectedNoDagger_iff_branchProj
```
