# Primitive groups

This page treats steps 5 and 6 of the [Cohen classification](CohenClassification.md): the
primitive symplectic reflection groups that are imprimitive over $\mathbb C$, which are the
groups $E(H)$ of rank $2$, and those that are primitive over $\mathbb C$, which are the groups of
Table II. Notation and the list are those of the
[Cohen classification](CohenClassification.md).

## Departures from Cohen

```result
source: cohen1980finite
item: Lemma 3.3
status: formalized with changes
lean: SymplecticReflectionGroup.cohenH
lean: SymplecticReflectionGroup.exists_eq_cohenH
lean: SymplecticReflectionGroup.exists_eq_cohenE

Coordinate-free form of G = E(H) and of the list of H: H = {x ∈ HS : det(x)^(m/2) = ε(x)} with Cohen's conditions on m.
```

```result
source: cohen1980finite
item: Lemma 3.2
status: formalized with correction
lean: SymplecticReflectionGroup.cohenE
lean: SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH
lean: SymplecticReflectionGroup.exists_det_sq_ne_one

The groups E(H) are primitive symplectic reflection groups, except for H = G₁₂, G₁₃, G₂₂.
```

```result
source: waldron2026imprimitive
item: Lemma 2.4
status: formalized
lean: SymplecticReflectionGroup.cohenE
lean: SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH
lean: SymplecticReflectionGroup.exists_det_sq_ne_one

E(H) is imprimitive exactly for H = G₁₂, G₁₃, G₂₂ among the groups of Lemma 3.3.
```

```result
source: cohen1980finite
item: Theorem 3.6
status: formalized
lean: SymplecticReflectionGroup.classification_complexImprimitive

A primitive proper group with imprimitive complexification has rank 2 and is a group E(H) of Lemma 3.3.
```

```result
source: waldron2026imprimitive
item: Theorem 2.1
status: formalized with changes
lean: SymplecticReflectionGroup.classification_complexImprimitive

Classification of the primitive groups with imprimitive complexification, in coordinate-free form.
```

```result
source: waldron2026imprimitive
item: Lemma 2.1 (ii)
status: formalized with changes
lean: SymplecticReflectionGroup.exists_apply_eq_smul_apply

Reflections interchanging W and JW have order 2 and are scalar multiples of each other on W. The
second statement is formalized, without coordinates.
```

**Groups $E(H)$.** Cohen's proof of Theorem 3.6 has a gap. It is replaced by a block argument:
being interchanged by a reflection is an equivalence relation on the members of a minimal system
of imprimitivity, and its classes are blocks. The groups $H$ of Lemma 3.3 are described without
coordinates by the determinant condition above. Contrary to Cohen's Lemma 3.2, $E(H)$ is
imprimitive for $H=G_{12},G_{13},G_{22}$, and only for these; they are the parameters $d=1$, and
$d=2$ with $\chi=1$, excluded in family 4.

```lean-decl
SymplecticReflectionGroup.cohenH
SymplecticReflectionGroup.cohenE
SymplecticReflectionGroup.classification_complexImprimitive
```

```result
source: cohen1980finite
item: Proposition 4.1
status: formalized with changes
lean: SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two
lean: SymplecticReflectionGroup.finrank_le_ten
lean: SymplecticReflectionGroup.OrderThree.IsQFrame.axes_and_orders

Groups with primitive complexification: n ≤ 5, and reflections of order at least 3 only for n = 2; the descriptions (O)–(U) of the groups are not formalized.
```

```result
source: cohen1980finite
item: Theorem 4.2
status: formalized with changes
lean: SymplecticReflectionGroup.classification_primitive
lean: SymplecticReflectionGroup.classification_high
lean: SymplecticReflectionGroup.CohenPrimType.eq_of_conj

Groups with primitive complexification: thirteen groups, existing, primitive and pairwise non-conjugate; given by own models, compared with Table II.
```

```result
source: cohen1980finite
item: Corollary 1.8 (ii), (iii)
status: formalized
lean: SymplecticReflectionGroup.unitStab_map
lean: SymplecticReflectionGroup.unitStab_qsmul

The groups K_a are invariant under the group and conjugated by scalars.
```

```result
source: cohen1980finite
item: Table II (O₁)
status: formalized with correction
sort: 4.2.1
lean: SymplecticReflectionGroup.Witting.ccrd_image_o1

Root lines of O₁: in a suitable frame the roots of the reflections of order 3 of O₁ are 𝒪₁; the corrected list has 10 lines, and H_a, K_a are conjugate to C₃, D₃ for every root.
```

```result
source: cohen1980finite
item: Table II (O₂)
status: formalized
sort: 4.2.2
lean: SymplecticReflectionGroup.Witting.ccrd_image_o2
lean: SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2

Root lines of O₂: in the same frame the roots of O₂ are 𝒪₂, which has 20 lines; in rank 2 the roots of reflections of order 3 form 𝒪₁ or 𝒪₂; H_a, K_a are conjugate to C₃, D₃ for every root.
```

```result
source: cohen1980finite
item: Table II (Q)
status: formalized with changes
sort: 4.2.3
lean: SymplecticReflectionGroup.reflClosure_cohenQ

Root lines of Q: in a suitable frame their reflections generate the group of the coordinate system Q, there are 63 lines, H = C₂ and K = D₃.
```

```result
source: cohen1980finite
item: Table II (S₂)
status: formalized with changes
sort: 4.2.4
lean: SymplecticReflectionGroup.reflClosure_cohenS2

Root lines of S₂: they are the lines of the coordinate system S₂, whose group they generate, there are 72 lines, H = C₂ and K = T.
```

```result
source: cohen1980finite
item: Table II (S₃)
status: formalized with changes
sort: 4.2.5
lean: SymplecticReflectionGroup.reflClosure_cohenS3

Root lines of S₃: they are the lines of the coordinate system S₃, whose group they generate, there are 180 lines, H = C₂ and K = T.
```

```result
source: cohen1980finite
item: Table II (S₁)
status: formalized with changes
sort: 4.2.6
lean: SymplecticReflectionGroup.reflClosure_cohenS1

Root lines of S₁: in a suitable frame their reflections generate the group of the coordinate system S₁, there are 36 lines, H = C₂ and K = T.
```

```result
source: cohen1980finite
item: Table II (U)
status: formalized with changes
sort: 4.2.7
lean: SymplecticReflectionGroup.reflClosure_cohenU

Root lines of U: in a suitable frame their reflections generate the group of the coordinate system U, there are 165 lines, H = C₂ and K = T.
```

```result
source: cohen1980finite
item: Table II (R)
status: formalized with changes
sort: 4.2.8
lean: SymplecticReflectionGroup.reflClosure_cohenR

Root lines of R: in a suitable frame their reflections generate the group of the coordinate system R, there are 315 lines, H = C₂ and K = I.
```

```result
source: cohen1980finite
item: Table II (T)
status: formalized with correction
sort: 4.2.9
lean: SymplecticReflectionGroup.reflClosure_cohenT

Root lines of T (with n = 4): in a suitable frame their reflections generate the group of the coordinate system T, there are 180 lines, H = C₂ and K = I.
```

```result
source: cohen1980finite
item: Table II (P₁)
status: formalized
sort: 4.2.10
lean: SymplecticReflectionGroup.OrderThree.reflClosure_cohenP1

Root system P₁ with H = ⟨j⟩, K = D₂: in every quaternionic frame its reflections generate P(πD₅π⁻¹), it has 10 lines, and H_a, K_a are conjugate to ⟨j⟩, D₂ for every root.
```

```result
source: cohen1980finite
item: Table II (P₂)
status: formalized
sort: 4.2.11
lean: SymplecticReflectionGroup.OrderThree.reflClosure_cohenP2

Root system P₂ with H = D₂, K = T: in every quaternionic frame its reflections generate P(A₅), it has 10 lines, and H_a, K_a are conjugate to D₂, T for every root.
```

```result
source: cohen1980finite
item: Table II (P₃)
status: formalized
sort: 4.2.12
lean: SymplecticReflectionGroup.OrderThree.reflClosure_cohenP3

Root system P₃ with H = C₂, K = O: in every quaternionic frame its reflections generate P(S₅), it has 40 lines, H_a = C₂, and K_a is conjugate to O for every root.
```

```result
source: cohen1980finite
item: Table II (O₃)
status: formalized with correction
sort: 4.2.13
lean: SymplecticReflectionGroup.OrderThree.reflClosure_cohenO3

Root system O₃ with H = C₂, K = T and γᵐ in the second family: in every quaternionic frame its reflections generate O₃, it has 30 lines, H_a = C₂, and K_a is conjugate to T for every root.
```

**Groups primitive over $\mathbb C$.** Cohen reads these groups off the classifications of
Huffman, Wales and Blichfeldt, which are not formalized. The proof here follows the proof of the
Shephard–Todd classification by Lehrer and Taylor instead: Blichfeldt's bound and the traces of
products of two reflections restrict the reflection orders ($2$ for $n\ge3$; $2$, $3$ or $4$ for
$n=2$) and the angles between roots; the roots form quaternionic line systems, which are
classified; and each group preserves a lattice and is therefore finite. In rank $2$ the covering
$\operatorname{Sp}(2)\to\operatorname{SO}(5)$ turns the roots of reflections of order $2$ into a
line system in $\mathbb R^5$. The Shephard–Todd classification itself is used only for complex
groups. The groups are given by own models; the reflections in the root lines of Table II,
corrected for $O_1$ and $O_3$, generate these models in explicit frames.

```lean-decl
SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two
SymplecticReflectionGroup.OrderThree.IsQFrame.axes_and_orders
SymplecticReflectionGroup.classification_high
```

## Corrections

### Groups $E(H)$

```correction
source: cohen1980finite
item: Theorem 3.6 (proof)
status: formalized

For a system of lines, after excluding reflections of other types, Cohen takes a reflection $r$
acting as $(12)(34)$ on the lines and asserts the existence of a reflection $q$ acting as
$(13)(hl)$. This is not justified: primitivity of the permutation group gives a conjugate of $r$
moving $1$, but not necessarily one interchanging $1$ with $3$, and Cohen does not reduce a
conjugate acting as, for instance, $(15)(36)$ to the cases treated there. The statement holds: being
interchanged by a reflection is an equivalence relation on the lines whose classes are blocks,
and for a minimal system this replaces the case analysis.
```

```correction
source: cohen1980finite
item: Lemma 3.2
status: formalized

Lemma 3.2 asserts that $E(\mu_dH_0)$ is primitive for every primitive complex reflection group
$H_0$ of rank $2$. This fails for $H=G_{12}$, $G_{13}$ and $G_{22}$: here $\det(h)^2=1$ for all
$h\in H$, so $s$ commutes up to sign with every element of $E(H)$, and its two eigenspaces are
$J$-stable planes forming a system of imprimitivity [taylor2025systems](@cite), Section 5 and
Theorem 7.9; [waldron2026imprimitive](@cite), Lemma 2.4. The
proof assumes that the projections of the members of such a system onto $W$ are lines; they can be
all of $W$. For the groups $H$ of Lemma 3.3, $E(H)$ is primitive if and only if $\det(h)^2\ne1$
for some $h\in H$, which excludes exactly these three groups.
```

### Table II

```correction
source: cohen1980finite
item: Table II (O₁)
status: formalized

Table II gives the root lines $(0,\gamma-1)$, $(j\sqrt2,\gamma^l)$, $(\delta j\sqrt2,\gamma^l)$ and
$(\delta j/\sqrt2,\gamma^l)(1-k)$, $l=0,1,2$, for $O_1$, with $\gamma=(-1+i\sqrt3)/2$ and
$\delta=(-1+j\sqrt3)/2$. The lines $v=(j\sqrt2,1)$ and $w=(\delta j/\sqrt2,1)(1-k)$ satisfy
$(v\mid v)=(w\mid w)=3$ and $|(v\mid w)|^2=2$, so their squared quaternionic angle is $\frac29$.
Roots of symplectic reflections of order $3$ in a finite group which is primitive over
$\mathbb C$ never have this angle. The last family must be $(-\delta^2j/\sqrt2,\gamma^l)(1-k)$,
the family $l=2$ of the root lines of $O_2$ in the same table; with it the ten lines are those of
$\mathcal O_1$.
```

```correction
source: cohen1980finite
item: Table II (O₃)
status: formalized

Table II gives $30$ root lines for $O_3$, as six families of vectors in $\mathbb H^2$ with
$l,m=0,1,2$, the lines being the right multiples of these vectors. Let $\gamma=(-1+i\sqrt3)/2$
and $\delta=(-1+j\sqrt3)/2$. The second family, $(\delta^l(1+\sqrt3),\gamma j\sqrt2)(1+i)/\sqrt2$,
contains no $m$ and gives at most three lines. The last four families are right multiples of the
vectors $(\delta^l(1\pm k)/\sqrt2,\pm\gamma^m)$, and since $\delta(1+k)=(1+k)\gamma$ and
$\delta(1-k)=(1-k)\gamma^2$ these are right multiples of $((1\pm k)/\sqrt2,\pm\gamma^{m'})$; so
each of them gives at most three lines. The printed list therefore has at most $9+3+4\cdot3=24$
lines. With $\gamma^m$ in place of $\gamma$ in the second family the reflections of the list
generate the group $O_3$, and the corrected list has $30$ lines.
```

```correction
source: cohen1980finite
item: Table II (T)
status: formalized

Table II gives $n=5$ for the root system $T$. Its root lines are vectors in $\mathbb H^4$, such as
$(\cos(\pi/5),\cos(3\pi/5),-\frac12,0)$ and $(1,0,0,0)$, which span $\mathbb H^4$; so $n=4$.
```
