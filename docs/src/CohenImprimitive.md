# Imprimitive groups

This page treats step 4 of the [Cohen classification](CohenClassification.md): the imprimitive
symplectic reflection groups, which are the groups $G_n(K,H)$ for $n\ge3$ and $G(K,H,\alpha)$ for
$n=2$. Notation and the list are those of the [Cohen classification](CohenClassification.md).

## Departures from Cohen

```result
source: cohen1980finite
item: 2.8
status: formalized
lean: SymplecticReflectionGroup.monomialGroup
lean: SymplecticReflectionGroup.isSymplecticReflectionGroup_monomialGroup
lean: SymplecticReflectionGroup.card_monomialGroup

The groups G_n(K, H) are irreducible imprimitive symplectic reflection groups of order |H| |K|^(n-1) n!.
```

```result
source: cohen1980finite
item: Theorem 2.9
status: formalized
lean: SymplecticReflectionGroup.eq_monomialGroup
lean: SymplecticReflectionGroup.conj_of_monomialGroup_conj

Imprimitive groups of rank at least three are G_n(K, H), with K and H unique up to conjugacy.
```

```result
source: cohen1980finite
item: Theorem 2.2
status: formalized
lean: SymplecticReflectionGroup.eq_cohenGroup

Imprimitive groups of rank two are G(K, H, α) with L_α generating K.
```

```result
source: cohen1980finite
item: 2.1
status: formalized
lean: SymplecticReflectionGroup.card_cohenGroup
lean: SymplecticReflectionGroup.isSymplecticReflectionGroup_cohenGroup
lean: SymplecticReflectionGroup.isSymplecticallyIrreducible_cohenGroup

G(K, H, α) has order 2|K||H| and is an irreducible reflection group if L_α generates K and K ≠ C₁, C₂.
```

```result
source: cohen1980finite
item: Lemma 2.4
status: formalized with changes
lean: SymplecticReflectionGroup.exists_conj_cohenGroup
lean: SymplecticReflectionGroup.exists_conj_cohenGroup_twist
lean: SymplecticReflectionGroup.conj_pairGroup_cases

Conjugations (i), (ii); (iii) in the corrected form that K and K' are conjugate or H ⊆ {±1}.
```

```result
source: cohen1980finite
item: Remark 2.5
status: formalized with changes
lean: SymplecticReflectionGroup.eq_inv_of_comm
lean: SymplecticReflectionGroup.isComplex_cohenGroup_cyclicQ

For abelian K/H, α is the inversion; for cyclic K the group is complex (identification with G(mr, r, 2) not formalized).
```

```result
source: cohen1980finite
item: Theorem 2.6, Table I
sort: 2.6.1
status: formalized with correction
lean: SymplecticReflectionGroup.classification_cohenT

Rows for K = T only: four groups up to conjugacy, one of them complex.
```

```result
source: cohen1980finite
item: Theorem 2.6, Table I
sort: 2.6.2
status: formalized with correction
lean: SymplecticReflectionGroup.classification_cohenO

Rows for K = O: six groups, one complex and one conjugate to G(T, C₂, c_{o₀}).
```

```result
source: cohen1980finite
item: Theorem 2.6, Table I
sort: 2.6.3
status: formalized with correction
lean: SymplecticReflectionGroup.classification_cohenI

Rows for K = I: four proper groups and one complex group.
```

```result
source: cohen1980finite
item: Theorem 2.6, Table I
sort: 2.6.4
status: formalized with correction
lean: SymplecticReflectionGroup.classification_cohenD

Rows for K = D_m: one complex group, and the groups G_m(a, b, ab), ab odd, 1 < ab < m, are missing.
```

```result
source: waldron2025elementary
item: Theorems 5.1, 5.2
status: formalized with changes
lean: SymplecticReflectionGroup.classification_cohenD

The groups with K = D_n are the G_n(a, b, r) and G(D_n, D_n), G(D_n, D_{n/2}); with r the exponent of the generator of H.
```

```result
source: waldron2025elementary
item: (5.27)
status: formalized
lean: SymplecticReflectionGroup.map_dicPairs

The groups for the reflection systems L(a,b) and L(b,a) are conjugate.
```

```result
source: cohen1980finite
item: Theorem 2.6, Table I
sort: 2.6.5
status: formalized with correction
lean: SymplecticReflectionGroup.cohen_rankTwo

Imprimitive irreducible groups of rank two are complex or conjugate to exactly one group of the corrected list.
```

**Imprimitive groups.** For $n\ge3$, Cohen's proof that $K$ is unique fails when $|H|$ is odd,
and a step of the existence proof fails for $W(D_n)$; both statements are proved differently. For
$n=2$, Cohen's Lemma 2.3 is false, and Table I has wrong rows and misses groups. The groups
$G(K,H,\alpha)$ are therefore classified anew: for $K=T,O,I$ from the normal subgroups and
automorphisms of $K$, and for $K=D_m$ by Waldron's parametrization by reflection systems instead
of automorphisms. The proofs use Waldron's explicit generators [waldron2025elementary](@cite), (5.35),
which is why the list uses the groups $G_m(a,b,r)$ of Waldron.

```lean-decl
SymplecticReflectionGroup.eq_monomialGroup
SymplecticReflectionGroup.conj_of_monomialGroup_conj
SymplecticReflectionGroup.eq_cohenGroup
SymplecticReflectionGroup.conj_pairGroup_cases
SymplecticReflectionGroup.cohen_rankTwo
```

```result
source: taylor2025systems
item: Definition 4.13, Theorem 4.14
status: formalized with changes
lean: SymplecticReflectionGroup.taylorPairs
lean: SymplecticReflectionGroup.mem_taylorPairs_iff
lean: SymplecticReflectionGroup.taylor_params
lean: SymplecticReflectionGroup.exists_taylor_param
lean: SymplecticReflectionGroup.mem_taylorPairs_sub_iff
lean: SymplecticReflectionGroup.taylorPairs_twelve

The groups $G(D_m,C_\ell,\psi_r)$ under the conditions of Theorem 4.14 are Waldron's groups $G_m(a,b,n)$ of the list, and conversely.
```

**Comparison with Taylor.** Taylor revises the same part of Cohen's list in Cohen's notation
$G(K,H,\varphi)$, by determining the groups with more than one system of imprimitivity
[taylor2025systems](@cite), Table 5. For $K=D_m$ and $H=C_\ell$ with $2m=n\ell$ (Taylor's $n$, not
the rank), Taylor's groups are $G(D_m,C_\ell,\psi_r)$, where $\psi_r$ raises the image of $C_{2m}$ in
$D_m/H$ to the $r$-th power and inverts the image of $k$ [taylor2025systems](@cite), Definition
4.13. Under Taylor's conditions $\gcd(r,n)=\gcd(\kappa,\nu)=1$ with $\kappa=n/\gcd(n,r+1)$ and
$\nu=n/\gcd(n,r-1)$ [taylor2025systems](@cite), Theorem 4.14, this group is Waldron's group
$G_m(\kappa,\nu,n)$, and every group $G_m(a,b,n)$ of the list arises in this way; replacing $r$ by
$n-r$ exchanges $a$ and $b$. The rows of Table 5 with $K=T,O,I$ are the groups of the list with
these $K$.

```lean-decl
SymplecticReflectionGroup.taylorPairs
SymplecticReflectionGroup.taylor_params
SymplecticReflectionGroup.exists_taylor_param
```

## Corrections

```correction
source: cohen1980finite
item: Theorem 2.9
status: formalized

Cohen proves the uniqueness of $K$ by observing that $C_2\le H$, so that the system of
imprimitivity of $G_n(K,H)$ is the only orbit of root lines of cardinality $n$. The assumption
$C_2\le H$ fails if $|H|$ is odd, for instance for $H=1$, or for $K=D_m$ with $m$ odd and
$H=[K,K]=C_m$. The statement is correct: if $H$ has an element $h$ with $h^2\ne1$, the square of
the reflection $\operatorname{diag}(h,1,\dots,1)$ maps every line of a system of imprimitivity
onto itself, which forces the lines to be the coordinate lines; if $H\subseteq\{\pm1\}$, then
$K$ is cyclic or $D_2$, and the groups are told apart by being complex or not and by their
orders. For $H=1$ the system of imprimitivity is not unique in general: $G_4(C_2,1)$ also permutes
the lines spanned by $e_1\pm e_2\pm e_3\pm e_4$ with an even number of minus signs.
```

```correction
source: cohen1980finite
item: Theorem 2.9 (existence)
status: formalized

In the existence part of the proof, Cohen takes the subgroup $G_1$ generated by the reflections
that fix $V_3+\dots+V_n$ pointwise and asserts that it is an irreducible imprimitive reflection
group $G(K,H,\alpha)$ of rank $2$. It can be reducible: for $G=G_n(C_2,C_1)$, the group $W(D_n)$
regarded over $\mathbb H$, the group $G_1$ consists of $\pm1$ and $\pm s$ on $V_1+V_2$, where $s$
exchanges $e_1$ and $e_2$, and it maps the quaternionic lines $\mathbb H(e_1+e_2)$ and
$\mathbb H(e_1-e_2)$ to themselves. The statement of the theorem is correct; the formalization
proves it without this step.
```

```correction
source: cohen1980finite
item: Sections 2.6, 2.8 and proof of Theorem 2.9
status: formalized

Three misprints: in Section 2.6, case $(O,C_2)$, the automorphisms of $\mathrm{Sym}(4)$ lead to
groups conjugate to $G(O,C_2,1)$, not $G(O,1,1)$; in Section 2.8, $G_n(C_{mr},C_m)$ is the
Shephard–Todd group $G(mr,r,n)$, not $G(m,r,n)$; in the proof of Theorem 2.9, the computation
shows $D(K)\le H$, that is, $K/H$ is abelian, not that $D(K)$ is abelian.
```

```correction
source: cohen1980finite
item: Lemma 2.3
status: formalized

Cohen states, without proof, that $G(K,H,\alpha)$ and $G(K',H',\beta)$ are not conjugate if $K$
and $K'$ are not conjugate. This is false [waldron2025elementary](@cite), Example 4.4:
$G(O,1,\varepsilon)$ is conjugate to $G(T,C_2,c_{o_0})$, where $\varepsilon$ is the identity on
$T$ and $x\mapsto-x$ on $O\setminus T$, and $c_{o_0}$ is the conjugation by $o_0=(i+j)/\sqrt2$.
The correct statement is that conjugate groups have conjugate $K$ unless $H\subseteq\{\pm1\}$: a conjugating transformation that does not preserve
the pair of lines $\mathbb He_1,\mathbb He_2$ forces $h^2=1$ for all $h\in H$.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I lists a group with $K=T$, $H=1$ and $\alpha$ the conjugation by $i-j$, of order
$48$, among the proper quaternionic reflection groups. Every group $G(T,1,\alpha)$ with $L_\alpha$
generating $T$ is complex: the complex subspace $\{ae_1+(iao^{-1})e_2 : a\in\mathbb H\}$ is
invariant, where $\alpha$ is the conjugation by $o$. This group is isomorphic to the complex
reflection group $G_{12}$ [taylor2025systems](@cite), Theorem 7.3.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I lists a group with $K=O$, $H=1$ and $\alpha=c_b$, $b=-k$, of order $96$, among the
proper quaternionic reflection groups. Since $b^2=-1$, the complex subspace
$\{ae_1+(iab^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex. It is conjugate to
$G(O,1,c_{o_0})$, which is isomorphic to the complex reflection group $G_{13}$
[taylor2025systems](@cite), Theorem 7.3.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I lists $G(O,1,\varepsilon)$ and $G(T,C_2,c_{o_0})$, both of order $96$, as nonconjugate
groups; here $\varepsilon$ (Cohen's $\sigma$) is the identity on $T$ and $x\mapsto-x$ on
$O\setminus T$. They are conjugate: in the basis $f_1=(e_1+e_2)/\sqrt2$,
$f_2=o_0(e_1-e_2)/\sqrt2$ with $o_0=(i+j)/\sqrt2$, every element of $G(O,1,\varepsilon)$ has the
form of an element of $G(T,C_2,c_{o_0})$, and the orders agree [waldron2025elementary](@cite), Example 4.4. Yamagishi
found this conjugacy first: the two groups are the types $(Q)$ and $(J)$ there
[yamagishi2018smoothness](@cite), pp. 628, 631.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I lists a group with $K=I$, $H=1$ and $\alpha=c_j$, of order $240$, among the proper
quaternionic reflection groups. Since $j^2=-1$, the complex subspace
$\{ae_1+(iaj^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex. It is isomorphic to
the complex reflection group $G_{22}$ [taylor2025systems](@cite), Theorem 7.3.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I gives the order $14400$ for $G(I,I,1)$. The order of $G(K,H,\alpha)$ is $2|K||H|$, so
$|G(I,I,1)|=2\cdot120\cdot120=28800$ [waldron2025elementary](@cite), Example 4.5.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: not formalized

Table I gives $|L_1|=14$ for $G(O,C_2,1)$. Here $L_1=\{x\in O : x^2\in C_2\}$ consists of $\pm1$
and the $18$ elements of order $4$ of $O$; they map onto the identity, the six transpositions and
the three double transpositions of $O/C_2\cong\mathrm{Sym}(4)$, each with two preimages. So
$|L_1|=20$, as in [waldron2025elementary](@cite), Example 4.3.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I lists the group $G(D_m,1,\beta_r)$ with $r=1$, where $\beta_1$ fixes $\omega$ and maps
$k$ to $-k$, among the proper quaternionic reflection groups; $r=1$ satisfies the conditions of
the row. Its pairs are $(x,ixi^{-1})$, $x\in D_m$, and since $i^2=-1$ the complex subspace
$\{ae_1+(iai^{-1})e_2 : a\in\mathbb H\}$ is invariant, so the group is complex. Yamagishi observed
this for the type $(G)_{l,1}$ [yamagishi2018smoothness](@cite), pp. 628, 631.
```

```correction
source: cohen1980finite
item: Theorem 2.6, Table I
status: formalized

Table I misses the groups $G_m(a,b,ab)$ with $ab$ odd and $1<ab<m$, as found by Waldron
[waldron2025elementary](@cite), (5.43) and Example 5.3, and Taylor [taylor2025systems](@cite),
Table 5. Here $G_m(a,b,r)$ is Waldron's group with $H=\langle\omega^r\rangle$,
$\omega=e^{\pi i/m}$, as in the classification theorem on the page of the Cohen classification.
The first is $G_6(1,3,3)$, of order $192$ with $H=C_4$. These groups are proper symplectic
reflection groups with $K=D_m$ and $H$ cyclic of order $2m/ab$, and $4\le 2m/ab<2m$. A group
$G(K',H',\beta)$ conjugate to one of them has $K'$ conjugate to $D_m$, since $|H|>2$ (corrected
Lemma 2.3), and then $H'$ conjugate to $H$. The rows of Table I with $K=D_m$ and $H$ cyclic have
$|H|=2m$, $|H|$ dividing $m$, $|H|=2$ or $H=1$, and $2m/ab$ does not divide $m$ since $ab$ is
odd.
```

### Waldron's groups

```correction
source: waldron2025elementary
item: (5.35)
status: formalized

Waldron defines $G_n(a,b,r)$ as the group with reflection system $L_{(a,b)}$ and $H$ generated by
$\omega^r$. In the index set $\Lambda_n$ (5.34), and in the order $8nr$ stated after (5.35), $r$ is
the order of $H$, so $H$ is generated by $\omega^{2n/r}$. For example, the base group with $a=b=1$
has $r=n$ and $H=C_n=\langle\omega^2\rangle$, not $\langle\omega^n\rangle=\{\pm1\}$.
```

```correction
source: waldron2025elementary
item: Theorem 5.2
status: formalized

A misprint: Theorem 5.2 states $H_L=C_{2n/ab}=\langle\omega^{2b}\rangle$ for the higher order
group. The element $\omega^{2b}$ has order $n/b$, so this should be
$H_L=C_{2n/ab}=\langle\omega^{ab}\rangle$.
```
