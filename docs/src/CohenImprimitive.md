# Imprimitive symplectic reflection groups

This page carries out step 4 of the proof of the [Cohen classification](CohenClassification.md#Idea-of-the-proof):
the symplectically irreducible symplectic reflection groups that permute a decomposition of $V$
into quaternionic lines. In rank at least three they are the monomial groups $G_n(K,H)$
[cohen1980finite; Theorem 2.9](@cite), in rank two the groups $G(K,H,\alpha)$
[cohen1980finite; Theorem 2.2](@cite). The groups of rank two are classified by the finite group
$K$ of unit quaternions: for $K=T,O,I$ from the normal subgroups and automorphisms of $K$, as in
[cohen1980finite; Theorem 2.6](@cite), and for $K=D_m$ by Waldron's reflection systems
[waldron2025elementary; Theorems 5.1 and 5.2](@cite). Cohen's Table I has several errors; see the
[corrections](Literature/cohen1980finite.md#Corrections).

## Setting

Notation is that of the page [The Cohen classification](CohenClassification.md#Setting), in
particular the groups $G_n(K,H)$, $G(A)$ and $G(K,H,\alpha)$ of
[The groups of the list](CohenClassification.md#The-groups-of-the-list). Systems of imprimitivity
are defined on the page [Finite primitive unitary groups](PrimitiveUnitaryGroups.md#Setting). A
symplectic reflection group is *imprimitive* here if it has a system of imprimitivity whose
members are $J$-stable. For $G(K,H,\alpha)$ let
$L_\alpha=\{x\in K:\alpha(xH)=x^{-1}H\}$ [cohen1980finite; Notation 2.1](@cite); the elements of
$G(K,H,\alpha)$ that interchange $e_1$ and $e_2$ and are symplectic reflections are the maps
$e_1\mapsto xe_2$, $e_2\mapsto x^{-1}e_1$ with $x^{-1}\in L_\alpha$.

## The monomial groups

**Proposition.** Let $[K,K]\le H\le K$ be finite groups of unit quaternions and $n\ge1$. Then
$G_n(K,H)$ is a symplectic reflection group of order $n!\,|H|\,|K|^{n-1}$.

This is [cohen1980finite; Notation 2.8](@cite); see the [correction](Literature/cohen1980finite.md#correction-notation-2.8)
of a misprint there.

```lean-decl
SymplecticReflectionGroup.isSymplecticReflectionGroup_monomialGroup
SymplecticReflectionGroup.card_monomialGroup
```

## Imprimitive groups of rank at least three

**Theorem.** Let $G$ be a symplectically irreducible symplectic reflection group with a system of
imprimitivity of at least three $J$-stable subspaces. Then $G=G_n(K,H)$ for a quaternionic frame
of unit vectors in the members of the system and finite groups $[K,K]\le H\le K$ of unit
quaternions. If $n\ge3$ and $G_n(K,H)$ is conjugate to $G_n(K',H')$ by a unitary map commuting
with $J$, then $K'=rKr^{-1}$ and $H'=rHr^{-1}$ for some $r\in\mathbb H^\times$.

This is [cohen1980finite; Theorem 2.9](@cite), with a corrected proof; see the
[corrections](Literature/cohen1980finite.md#correction-theorem-2.9).

```lean-decl
SymplecticReflectionGroup.eq_monomialGroup
SymplecticReflectionGroup.conj_of_monomialGroup_conj
```

*Idea of the proof.* $H$ consists of the $h$ with $\operatorname{diag}(h,1,\dots,1)\in G$, and $K$
of the $x$ with $\operatorname{diag}(x,y,1,\dots,1)\in G$ for some $y$. With three lines, the
commutator of $\operatorname{diag}(a,a^{-1},1,\dots)$ and $\operatorname{diag}(b,1,b^{-1},\dots)$
is $\operatorname{diag}([b^{-1},a^{-1}],1,\dots,1)$, so $[K,K]\le H$. For the uniqueness, if $H$
contains an element $h$ with $h^2\ne1$, a conjugating map sends the lines of one frame to the lines
of the other. Otherwise $K$ is cyclic or conjugate to $D_2$, and the orders and the property of
being complex decide.

## The groups G(K,H,α)

**Proposition.** Let $H\le K$ be finite groups of unit quaternions with $H$ normal in $K$, and
$\alpha$ an automorphism of $K/H$ with $\alpha^2=1$.

1. $G(K,H,\alpha)$ has order $2|K|\,|H|$.
2. If $L_\alpha$ generates $K$, then $G(K,H,\alpha)$ is a symplectic reflection group, and it is
   symplectically irreducible if moreover $K\ne C_1,C_2$.
3. If $K/H$ is abelian and $L_\alpha$ generates $K$, then $\alpha$ is the inversion. If $K$ is
   cyclic, then $G(K,H,\alpha)$ is complex.

Parts 1 and 2 are [cohen1980finite; Notation 2.1](@cite), part 3 is part of
[cohen1980finite; Remark 2.5](@cite).

```lean-decl
SymplecticReflectionGroup.card_cohenGroup
SymplecticReflectionGroup.isSymplecticReflectionGroup_cohenGroup
SymplecticReflectionGroup.isSymplecticallyIrreducible_cohenGroup
```

## Imprimitive groups of rank two

**Theorem.** A symplectically irreducible symplectic reflection group with a system of
imprimitivity of two $J$-stable subspaces is $G(K,H,\alpha)$ with respect to a quaternionic frame
of unit vectors in the two members, for a finite group $K$ of unit quaternions, a normal subgroup
$H$ of $K$ and an automorphism $\alpha$ of $K/H$ with $\alpha^2=1$ such that $L_\alpha$
generates $K$.

This is [cohen1980finite; Theorem 2.2](@cite).

```lean-decl
SymplecticReflectionGroup.eq_cohenGroup
```

## Conjugacy of groups of rank two

Different parameters can give conjugate groups. The following criterion restricts this.

**Theorem.** Let $A$ and $A'$ be groups of pairs of unit quaternions of finite order, closed under
exchanging the entries, and let $H=\{h:(h,1)\in A\}$. If $G(A)$ and $G(A')$ are conjugate by a
unitary map commuting with $J$, then $A'=\{(rxr^{-1},sys^{-1}):(x,y)\in A\}$ for some unit
quaternions $r$, $s$, or $H\subseteq\{\pm1\}$. Moreover, the group $G(O,1,\varepsilon)$ of
[cohen1980finite; Table I](@cite) is conjugate to $G(T,C_2,c_{o_0})$.

The first statement corrects [cohen1980finite; Lemma 2.3](@cite); see the
[correction](Literature/cohen1980finite.md#correction-lemma-2.3). The conjugacy of
$G(O,1,\varepsilon)$ and $G(T,C_2,c_{o_0})$ was found by Yamagishi
[yamagishi2018smoothness; pp. 628, 631](@cite); see the
[correction](Literature/cohen1980finite.md#correction-theorem-2.6-table-i-3).

```lean-decl
SymplecticReflectionGroup.conj_pairGroup_cases
SymplecticReflectionGroup.conj_cohenGroup_cases
SymplecticReflectionGroup.conj_sgnPairs_signedGraph
```

## Groups of rank two with dicyclic K

For $K=D_m$ the quotients $K/H$ and their automorphisms are too many to treat one by one; Waldron's
reflection systems give a uniform parametrization.

**Theorem.** Let $m\ge2$ and let $A$ be a group of pairs, closed under exchanging the entries, with
first projection $D_m$, such that the $x$ with $(x,x^{-1})\in A$ generate $D_m$. Let
$H=\{h:(h,1)\in A\}$.

Then one of the following holds.

1. $G(A)$ is complex.
2. $G(A)$ is conjugate to $G_m(a,b,r)$ with $a\le b$, $a,b\mid m$, $\gcd(a,b)=1$, $r=2ab$ or
   $r=ab$ with $ab$ odd, and $(b,r)\ne(m,2m)$.
3. $C_m\subseteq H\subseteq D_m$, $H\not\subseteq C_{2m}$ and
   $A=\{(x,y)\in D_m\times D_m:xy\in H\}$.

Moreover, $G_m(a,b,r)$ and $G_m(b,a,r)$ are conjugate.

This is [waldron2025elementary; Theorems 5.1 and 5.2](@cite) and the case $K=D_m$ of
[cohen1980finite; Theorem 2.6](@cite), where Table I misses groups; see the
[correction](Literature/waldron2025elementary.md#correction-theorem-5.2) and the
[corrections](Literature/cohen1980finite.md#correction-theorem-2.6-table-i) to Table I. The
conjugacy of $G_m(a,b,r)$ and $G_m(b,a,r)$ is [waldron2025elementary; Equation (5.27)](@cite).

```lean-decl
SymplecticReflectionGroup.classification_cohenD
SymplecticReflectionGroup.map_dicPairs
SymplecticReflectionGroup.dicPairs
```

*Idea of the proof.* Let $L=\{x:(x,x^{-1})\in A\}$, and suppose $H\subseteq C_{2m}$. Then
$L\cap C_{2m}$ is generated by some $\omega^a$, the $c\in C_{2m}$ with $(c,c)\in A$ by some
$\omega^b$, and $H$ by some $\omega^r$. The group $A$ is generated by the pairs $(x,x^{-1})$ for
$x=\omega^a,tk,\omega^btk$ with $t\in C_{2m}$ and by $(\omega^r,1)$, $(1,\omega^r)$
[waldron2025elementary; Lemma 5.2](@cite), and a conjugation replaces $tk$ by $k$.

Taylor parametrizes the same groups as $G(D_m,C_\ell,\psi_r)$
[taylor2025systems; Definition 4.13](@cite). Under the conditions of
[taylor2025systems; Theorem 4.14](@cite) these are the groups $G_m(\kappa,\nu,n)$ of the list,
with $\kappa=n/\gcd(n,r+1)$ and $\nu=n/\gcd(n,r-1)$; see the
[comment](Literature/taylor2025systems.md#comment-theorem-4.14).

```lean-decl
SymplecticReflectionGroup.taylorPairs
SymplecticReflectionGroup.taylor_params
```

## The imprimitive groups of rank two

**Theorem.** Let $G$ be a symplectically irreducible symplectic reflection group with a system of
imprimitivity of two $J$-stable subspaces. Then $G$ is complex, or $G$ is conjugate by a unitary
map commuting with $J$ to exactly one of the following groups with respect to a quaternionic frame:
$G_m(a,b,r)$ with the conditions of
[family 2 of the Cohen list](CohenClassification.md#The-Cohen-list), $G(D_m,H,\iota)$ with $\iota$
the inversion, $m\ge2$, $C_m\subseteq H\subseteq D_m$ and $H\not\subseteq C_{2m}$,
$G(T,C_2,c_{o_0})$, $G(T,D_2,\iota)$, $G(T,T,1)$, $G(O,C_2,1)$, $G(O,D_2,1)$, $G(O,T,1)$,
$G(O,O,1)$, $G(I,1,\alpha_I)$, $G(I,C_2,1)$, $G(I,C_2,\alpha_I)$ and $G(I,I,1)$.

This is [cohen1980finite; Theorem 2.6](@cite) with Table I corrected; see the
[corrections](Literature/cohen1980finite.md#correction-theorem-2.6-table-i). That no two groups of
the list are conjugate is proved with the
[non-conjugacy](CohenClassification.md#Non-conjugacy) of the whole classification.

```lean-decl
SymplecticReflectionGroup.cohen_rankTwo
SymplecticReflectionGroup.IsCohenRankTwo
SymplecticReflectionGroup.classification_cohenT
```

*Idea of the proof.* By [the previous theorem](#Imprimitive-groups-of-rank-two), $G=G(K,H,\alpha)$.
By [Groups of rank one](CohenClassification.md#Groups-of-rank-one), $K$ may be taken to be
$C_m$, $D_m$, $T$, $O$ or $I$. Cyclic $K$ gives complex groups, and $K=D_m$ is the
[previous section](#Groups-of-rank-two-with-dicyclic-K). For $K=T,O,I$ the normal subgroups $H$
of $K$ and the automorphisms $\alpha$ of $K/H$ with $\alpha^2=1$ for which $L_\alpha$ generates
$K$ are few, and the [conjugacy criterion](#Conjugacy-of-groups-of-rank-two) sorts them into the
listed groups.
