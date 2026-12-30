# On restricted rational Cherednik algebras

The formalization covers Theorem 15.54 of [thiel2014restricted](@citet) and results of Section 15
that its proof uses; see [Reflection representations](../ReflectionRepresentations.md). It also
covers part of Proposition 13.32 on the centre of a reflection group; see
[Invariants of finite reflection groups](../InvariantTheory.md#The-degrees).

## Results

**Proposition 13.32.** If $G$ is absolutely irreducible and $K[V]^G$ is polynomial, then $Z(G)$ is cyclic of order dividing the greatest common divisor $d$ of the degrees, and of order $d$ if $K$ contains a primitive $d$-th root of unity.\
Status: Partially formalized (over $\mathbb C$, the order of the group of scalars in $G$)\
Manual: [Invariants of finite reflection groups › The degrees](../InvariantTheory.md#The-degrees)\
Lean: [`InvariantTheory.ncard_scalars_eq_gcd`](@lean)

**Lemma 15.28.** The groups $G(m,p,n)$ with parameters of the Shephard–Todd list are pairwise non-isomorphic as abstract groups.\
Status: Partially formalized (part (b) and the uniqueness part, for the parameters of the Shephard–Todd list)\
Manual: [Reflection representations › Groups G(m,p,n) with different parameters](../ReflectionRepresentations.md#Groups-G(m,p,n)-with-different-parameters)\
Lean: [`ComplexReflectionGroup.monomial_params_eq_of_mulEquiv`](@lean), [`ComplexReflectionGroup.monomialGroup_two_one_eq`](@lean)

**Fact 15.52.** The equivalence classes of irreducible imprimitive reflection groups over $\mathbb C$ are labelled by the triples $(m,p,n)$ with $m,n>1$, $p\mid m$, $(m,p,n)\neq(2,2,2)$, where $(2,1,2)$ and $(4,4,2)$ give the same class, represented by $G(m,p,n)$.\
Status: Formalized\
Manual: [The Shephard–Todd classification › Conjugacy among the groups G(m,p,n)](../ShephardTodd.md#Conjugacy-among-the-groups-G(m,p,n))\
Lean: [`ComplexReflectionGroup.exists_eq_monomialGroup`](@lean), [`ComplexReflectionGroup.monomialGroup_eq_of_conj`](@lean), [`ComplexReflectionGroup.monomialGroup_two_one_eq`](@lean)

**Fact 15.53.** A finite irreducible reflection group over a field of characteristic zero lies in exactly one of the classes: cyclic groups of order $m\ge2$, $S_{n+1}^{\mathrm{ref}}$ with $n\ge4$, $G(m,p,n)$ as in Fact 15.52, and $G_4,\dots,G_{37}$.\
Status: Partially formalized (over $\mathbb C$)\
Manual: [The Shephard–Todd classification › Classification up to conjugacy](../ShephardTodd.md#Classification-up-to-conjugacy)\
Lean: [`ComplexReflectionGroup.existsUnique_stClass`](@lean)

**Theorem 15.54.** Isomorphic irreducible reflection groups are of the same type.\
Status: Partially formalized (for unitary reflection groups over $\mathbb C$)\
Manual: [Reflection representations › Isomorphic reflection groups have the same type](../ReflectionRepresentations.md#Isomorphic-reflection-groups-have-the-same-type)\
Lean: [`ComplexReflectionGroup.stClass_eq_of_mulEquiv`](@lean), [`ComplexReflectionGroup.nonempty_mulEquiv_iff_conj`](@lean)

```comment
item: Lemma 15.28

For the statement that there are no further isomorphisms, the thesis refers to
[geck2006reflection; Section 1.13](@cite). The formalized proof is our own. The diagonal subgroup of
$G(m,p,n)$ is its own centralizer and, apart from five parameters whose groups have pairwise
distinct orders, contains every abelian normal subgroup. So an isomorphism maps it onto the
diagonal subgroup of the other group, and the parameters can be read off from its exponent and
order.

Lean: [`ComplexReflectionGroup.monomial_params_eq_of_mulEquiv`](@lean), [`ComplexReflectionGroup.le_diagonalPart_of_isAbelianNormal`](@lean).
```

```comment
item: Theorem 15.54

The thesis states the theorem over fields of characteristic zero; it is formalized for unitary
reflection groups over $\mathbb C$. The proof in the thesis takes the orders and centres of the
exceptional groups from the literature and separates the remaining cases by abelianizations,
character fields and computer calculations. The formalized proof compares abelian normal subgroups
for the cyclic and imprimitive types; for the primitive types it compares the orders, computed
with Steinberg's theorem, and the centres.

Lean: [`ComplexReflectionGroup.stClass_eq_of_mulEquiv`](@lean).
```
