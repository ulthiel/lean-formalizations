# Primitive reflection groups of rank at least three

This page carries out the steps of the proof of the
[Shephard–Todd classification](ShephardTodd.md#Idea-of-the-proof) that concern the primitive
groups of rank at least $3$: reflections have order $2$ or $3$; without reflections of order $3$
the group is the group of a $k$-system, classified on the page
[Line systems](ShephardToddLineSystems.md); with reflections of order $3$ it is one of three groups $W(L_3)$, $W(M_3)$, $W(L_4)$. It then shows
that the groups found are primitive reflection groups, that groups of different types are not
conjugate, and that groups of one type are. The reduction to line systems follows
[lehrer2009unitary; Chapter 8](@cite), with the bounds on orders proved directly from Blichfeldt's
theorem; existence and conjugacy are proved here by other means than the computations of the
source.

## Setting

Let $V$ be as on the [main page](ShephardTodd.md#Setting), of dimension $n\ge3$. Line systems,
the reflections $r_\ell$, the groups $W(L)$ and the set $\mathcal L(G)$ of root lines of the
reflections in a group $G$ are defined on the page [Line systems](ShephardToddLineSystems.md#Setting),
primitive groups on the page [Finite primitive unitary groups](PrimitiveUnitaryGroups.md#Setting).

```lean-decl
ComplexReflectionGroup.rootLines
```

## Orders of reflections

Blichfeldt's theorem restricts the reflections of a primitive group so much that, in rank at
least $3$, only two orders remain.

**Theorem.** Let $G\le U(V)$ be a finite primitive group.

1. If $\dim V\ge2$, every reflection in $G$ has order $2$, $3$, $4$ or $5$.
2. If $\dim V\ge3$, every reflection in $G$ has order $2$ or $3$, and the product of two
   reflections of order $2$ in $G$ has order at most $5$.

Part 1 is [lehrer2009unitary; Theorem 8.3](@cite), the first statement of part 2 is
[lehrer2009unitary; Theorem 8.4 (ii)](@cite), and the bound on products is part of the proof of
[lehrer2009unitary; Corollary 8.6](@cite), which is proved differently there; see the
[comment](Literature/lehrer2009unitary.md#comment-corollary-8.6).

```lean-decl
ComplexReflectionGroup.orderOf_isReflection
ComplexReflectionGroup.orderOf_isReflection_le_three
ComplexReflectionGroup.orderOf_mul_le_five_of_orderOf_eq_two
```

*Idea of the proof.* All three bounds come from the proposition on
[orders of elements with few eigenvalues](PrimitiveUnitaryGroups.md#Orders-of-elements-with-few-eigenvalues).
A reflection has the eigenvalues $1$ and $\zeta$, so its order is at most $5$. In dimension at
least $3$, a product of two reflections fixes a nonzero subspace, and if its determinant is $1$,
its other eigenvalues are $\mu$ and $\mu^{-1}$; so it has order at most $5$. For a reflection $r$
of order $m\in\{4,5\}$ with root $a$, primitivity gives $g\in G$ with $0<|(a,ga)|<1$, and a
suitable product $r^i(grg^{-1})^{m-i}$, of determinant $1$, violates this bound.

## Root lines form a k-system

Without reflections of order $3$, the group is determined by its root lines.

**Theorem.** Let $G$ be a primitive unitary reflection group of rank $n\ge3$ without reflections
of order $3$. Then $\mathcal L(G)$ is a finite indecomposable $k$-system for some $3\le k\le5$,
and $G=W(\mathcal L(G))$.

This is [lehrer2009unitary; Corollary 8.6](@cite) together with
[lehrer2009unitary; Theorem 7.9](@cite).

```lean-decl
ComplexReflectionGroup.isKSystem_rootLines_of_primitive
```

*Idea of the proof.* By the theorem on [orders of reflections](#Orders-of-reflections), all
reflections have order $2$, and products of two of them have order at most $5$. The set
$\mathcal L(G)$ is star-closed since $G$ permutes the root lines, and $G=W(\mathcal L(G))$ by the
theorem on [line systems and reflection groups](ShephardToddLineSystems.md#Line-systems-and-reflection-groups).
If $\mathcal L(G)$ were decomposable, the spans of its components would form a system of
imprimitivity.

## Roots of reflections of order three

Reflections of order $3$ are controlled by the angles between their roots.

**Proposition.** Let $G\le U(V)$ be a finite primitive group with $\dim V\ge3$, and let $s,t\in G$
be reflections of order $3$ with unit roots $a,b$ that span distinct lines and are not
orthogonal. Then $|(a,b)|^2=\frac13$.

This is the statement on inner products in [lehrer2009unitary; Lemma 8.19 (i)](@cite), proved
there with the classification in rank $2$; see the
[comment](Literature/lehrer2009unitary.md#comment-lemma-8.19-i).

```lean-decl
ComplexReflectionGroup.norm_inner_sq_of_order_three
```

*Idea of the proof.* The proposition on
[orders of elements with few eigenvalues](PrimitiveUnitaryGroups.md#Orders-of-elements-with-few-eigenvalues),
applied to the product of $s$ and a power of $t$ of determinant $1$, allows two values of
$|(a,b)|^2$. Applied to $s$ and a power of $tst^{-1}$, whose root is $t(a)$, it gives
a second condition, and only $|(a,b)|^2=\frac13$ satisfies both.

## Ternary systems

The root lines of the reflections of order $3$ form a configuration of their own. Let
$\omega=e^{2\pi i/3}$. A *tall root* of a line is a vector $a$ on it with $(a,a)=3$, and it defines
the reflection $t_ax=x+\frac13(\omega-1)(x,a)a$ of order $3$.

**Definition.** A line system $M$ is a *ternary system* if $t_a(m)\in M$ for every tall root $a$
of a line of $M$ and every $m\in M$, and if tall roots of distinct lines of $M$ are orthogonal or
satisfy $|(a,b)|^2=3$. For tall roots $a,b$ with $|(a,b)|^2=3$, let $L_2(a,b)$ be the set of lines
spanned by $a$, $b$, $t_ab$, $t_a^2b$. For an orthonormal family $f_0,f_1,f_2$, let $L_3(f)$ be the
set of the lines $\mathbb Cf_i$ and $\mathbb C(f_0+\omega^pf_1+\omega^qf_2)$. For an orthonormal
family $f_0,\dots,f_3$, let $L_4(f)$ be the union of $L_3(f_0,f_1,f_2)$ and the three systems
$L_3(f_{i+1},-f_{i+2},-f_3)$, indices modulo $3$.

The first condition is [lehrer2009unitary; Definition 8.20 (i)](@cite), the second the conclusion
of the [proposition](#Roots-of-reflections-of-order-three) above.

**Theorem.** A nonempty indecomposable ternary system is a single line, $L_2(a,b)$ for tall roots
$a,b$ with $|(a,b)|^2=3$, or $L_3(f)$ or $L_4(f)$ for an orthonormal family $f$.

This is the content of [lehrer2009unitary; Lemmas 8.22–8.25](@cite), with the systems given in
explicit frames instead of up to equivalence.

```lean-decl
ComplexReflectionGroup.IsTernarySystem
ComplexReflectionGroup.ternarySystem_classification
```

*Idea of the proof.* A tall root outside $L_2(a,b)$ is orthogonal to one of its lines
[lehrer2009unitary; Lemma 8.22](@cite). Three tall roots $a,b,c$ with $(a,c)=0$ and
$|(a,b)|^2=|(b,c)|^2=3$ determine an orthonormal frame in which they span lines of $L_3$
[lehrer2009unitary; Lemma 8.23](@cite). The coordinates of a further tall root in this frame
give $L_4$ [lehrer2009unitary; Lemma 8.24](@cite), and $L_4$ has no proper extension
[lehrer2009unitary; Lemma 8.25](@cite).

## Groups with reflections of order three

The reflections of order $3$ in a primitive group of rank at least $3$ have root lines in $L_3$ or
$L_4$, and this determines the group.

**Definition.** For line systems $T$ and $D$, let $W(T,D)$ be the group generated by the
reflections of order $3$ with root lines in $T$ and the reflections $r_\ell$, $\ell\in D$. For an
orthonormal family $f$, let $W(L_3)=W(L_3(f),\emptyset)$,
$W(M_3)=W(L_3(f),D_3^{(3)}(f))$ and $W(L_4)=W(L_4(f),\emptyset)$.

**Theorem.** Let $G$ be a primitive unitary reflection group of rank $n\ge3$ containing a
reflection of order $3$. Then $G$ is $W(L_3)$ or $W(M_3)$ with respect to an orthonormal family
$f_0,f_1,f_2$, or $W(L_4)$ with respect to an orthonormal family $f_0,\dots,f_3$.

This is [lehrer2009unitary; Theorem 8.26](@cite), proved differently; see the
[comment](Literature/lehrer2009unitary.md#comment-theorem-8.26).

```lean-decl
ComplexReflectionGroup.reflGroup
ComplexReflectionGroup.eq_reflGroup_of_order_three
```

*Idea of the proof.* The root lines of the reflections of order $3$ in $G$ form a ternary system
that is indecomposable and spans $V$, hence $L_3(f)$ or $L_4(f)$. For a unit root $a$ of a
reflection of order $3$ and a unit root $b$ of a reflection of order $2$, the
[proposition](#Roots-of-reflections-of-order-three) applied to a reflection with root $a$ and its
conjugate by the reflection with root $b$ leaves few values of $|(a,b)|^2$. In the coordinates of
$f$, only the roots of $D_3^{(3)}(f)$ remain for $L_3(f)$, and none for $L_4(f)$.

## Existence

The classifications so far give candidates. This section shows that they are primitive reflection
groups.

**Definition.** A group of *type* $A_n$, $E_6$, $E_7$, $E_8$, $K_5$, $K_6$, $J_3^{(4)}$, $F_4$,
$N_4$, $O_4$, $H_3$, $J_3^{(5)}$ or $H_4$ is the group $W(L)$ of a line system $L$ of this name in
the classifications of the [$3$-systems](ShephardToddLineSystems.md#The-indecomposable-3-systems),
[$4$-systems](ShephardToddLineSystems.md#The-indecomposable-4-systems) and
[$5$-systems](ShephardToddLineSystems.md#The-indecomposable-5-systems), with the parameters
given there, such that the vectors defining $L$ span $V$; for $H_3$ and $J_3^{(5)}$ we require
$\dim V=3$, for $H_4$ $\dim V=4$. A group of type $L_3$, $M_3$ or $L_4$ is the group $W(L_3)$,
$W(M_3)$ or $W(L_4)$ with respect to an orthonormal basis of $V$.

**Theorem.** A group of one of these types, where $n\ge4$ for $A_n$, is a primitive irreducible
unitary reflection group.

The proof is our own. For $A_n$ the primitivity is
[lehrer2009unitary; Example 2.11 (ii)](@cite); see also the
[correction](Literature/thiel2023complex.md#correction-proposition-2.48-theorem-2.50-1) to
[thiel2023complex](@cite). [lehrer2009unitary; Sections 7.6 and 8.5](@cite) define the exceptional systems
by lists of vectors and take their properties from computation; see the
[comment](Literature/lehrer2009unitary.md#comment-section-7.6).

```lean-decl
ComplexReflectionGroup.IsPrimGroup
ComplexReflectionGroup.isPrimGroup_spec
ComplexReflectionGroup.isPrimitive_of_isPrimGroup
```

*Idea of the proof.*

**Finiteness from lattices.** Except for $F_4$ and $N_4$, which are star-closed subsystems of
$O_4$, each line system is the set of lines of the roots of an
[integral lattice](ShephardToddLineSystems.md#Line-systems-of-lattices), and so it is star-closed
and finite. For $J_3^{(5)}$ a lattice over $\mathbb Z[\frac12(1+\sqrt5),\omega]$ gives a
$5$-system, which the classification of the $5$-systems identifies with $J_3^{(5)}$. For $L_3$ and
$L_4$, lattices over $\mathbb Z[\omega]$ with inner products in $(\omega-\omega^2)\mathbb Z[\omega]$
are preserved by the reflections of order $3$ in their vectors of norm $\sqrt3$. The groups then
permute a finite spanning set of vectors, so they are finite.

**Primitivity.** If $W(L)$ were imprimitive, $L$ would lie in $D_n^{(m)}$ together with the lines
of an orthonormal basis, and the angles between lines of $L$, realness and the numbers of lines
exclude this. A reflection of order $3$ in an imprimitive group has a coordinate line as root
line, while $L_3$ contains distinct lines that are not orthogonal.

## Non-conjugacy

Groups of different types are distinguished by invariants of their root lines.

**Theorem.** If a group of type $t$ and a group of type $t'$ are conjugate in $U(V)$, then
$t=t'$. A group of one of these types, where $n\ge4$ for $A_n$, is not conjugate to a group
$G(m,p,n)$.

The proof is our own.

```lean-decl
ComplexReflectionGroup.primType_eq_of_conj
ComplexReflectionGroup.map_conj_ne_monomialGroup_of_isPrimGroup
```

*Idea of the proof.* Conjugation maps root lines to root lines. The root lines of each group are
the lines of its model, since no unit vector is orthogonal or at $45^\circ$ to all lines of the
model. The types are separated by the dimension; by whether there are reflections of order $3$,
and of order $2$; by the maximal order of $r_\ell r_m$ for root lines
$\ell,m$; by whether the root lines are spanned by vectors with real inner products; by triples of
root lines pairwise at $45^\circ$; and by the maximal number of pairwise orthogonal root lines.
The groups $G(m,p,n)$ are imprimitive, the groups of the types are primitive.

## Groups of one type are conjugate

Two groups of one type differ only by the choice of the frame.

**Theorem.** Two groups of the same type are conjugate in $U(V)$, and a conjugate of a group of
type $t$ has type $t$. In particular, for an orthonormal family $g$ and
$\lambda=-\frac12(1+i\sqrt7)$, the line system $J_3^{(4)}(g,\lambda)$ is
$J_3^{(4)}(g',\bar\lambda)$ for another orthonormal family $g'$.

The proof is our own. [lehrer2009unitary; Section 7.6.2](@cite) show the equivalence of $J_3^{(4)}$
and its conjugate by an explicit unitary matrix.

```lean-decl
ComplexReflectionGroup.exists_conj_of_isPrimGroup
ComplexReflectionGroup.isPrimGroup_map_conj
ComplexReflectionGroup.j3Model_j3Swap
```

*Idea of the proof.* Two frames of the same type have the same Gram matrix, so a unitary
transformation maps one to the other, and conjugation by it maps the group of the first model to
the group of the second. The parameters $c$ of $N_4$ and $\varepsilon$ of $O_4$ are normalized by
rescaling a vector of the frame. For $J_3^{(4)}$, the family $g'=T(g)/\sqrt2$ with
$T(g)_i=g_i+\frac\lambda2\sum_{j\ne i}g_j$ consists of roots of $J_3^{(4)}(g,\lambda)$, and one
inclusion of line systems together with $\bar T(T(g))=2g$ gives equality.
