# Quaternion algebras

The formalization uses definitions and results of the book [voight2021quaternion](@citet) on orders in
quaternion algebras, to write symplectic reflection groups by matrices over maximal orders; see
[Realization over maximal orders](../SymplecticMaximalOrders.md).

## Results

**Definition 10.2.1.** An $R$-order in an algebra $B$ over the fraction field of a domain $R$.\
Status: Partially formalized (for $R=\mathbb Z$)\
Manual: [Realization over maximal orders › Setting](../SymplecticMaximalOrders.md#Setting)\
Lean: [`Subring.IsOrder`](@lean)

**Lemma 10.2.7.** The left order of a lattice is an order.\
Status: Partially formalized (for $R=\mathbb Z$)\
Manual: [Realization over maximal orders › Setting](../SymplecticMaximalOrders.md#Setting)\
Lean: [`Subring.isOrder_leftOrder`](@lean)

**Definition 10.2.8.** The left and the right order of a lattice.\
Status: Partially formalized (the left order, for $R=\mathbb Z$)\
Manual: [Realization over maximal orders › Setting](../SymplecticMaximalOrders.md#Setting)\
Lean: [`Subring.leftOrder`](@lean)

**Definition 10.4.1.** Maximal orders.\
Status: Partially formalized (for $R=\mathbb Z$)\
Manual: [Realization over maximal orders › Setting](../SymplecticMaximalOrders.md#Setting)\
Lean: [`Subring.IsMaximalOrder`](@lean)

**Paragraph 10.4.2.** A separable algebra has a maximal order.\
Status: Partially formalized (for division algebras over $\mathbb Q$)\
Manual: [Realization over maximal orders › Setting](../SymplecticMaximalOrders.md#Setting)\
Lean: [`Subring.IsOrder.exists_isMaximalOrder`](@lean), [`Subring.exists_isMaximalOrder_of_fg`](@lean)

**Proposition 11.3.4.** Every right ideal of the Hurwitz order is principal.\
Status: Formalized more generally (for every order that is Euclidean for a multiplicative norm, with left ideals in place of right ideals)\
Manual: [Realization over maximal orders › Lattices over Euclidean orders](../SymplecticMaximalOrders.md#Lattices-over-Euclidean-orders)\
Lean: [`Subring.hasPrincipalLeftIdeals_of_norm`](@lean)

```comment
item: Paragraph 11.3.1

The book shows that every rational quaternion has a Hurwitz quaternion at distance less than $1$, which
gives the division with remainder in the Hurwitz order. In the formalization this is a step in the proof
that every finite group with character field $\mathbb Q$ and quaternion algebra $(-1,-1)$ can be written
over a maximal order; see
[Euclidean orders for five quaternion algebras](../SymplecticMaximalOrders.md#Euclidean-orders-for-five-quaternion-algebras).
```

```comment
item: Paragraphs 11.5.4 and 11.5.7

The book shows that the binary octahedral group and the binary icosahedral group generate maximal
orders in $(-1,-1)$ over $\mathbb Q(\sqrt2)$ and $\mathbb Q(\sqrt5)$. The formalization shows that the
orders they generate are Euclidean for the absolute value of the norm to $\mathbb Q$, and does not
use that they are maximal; see
[Euclidean orders for five quaternion algebras](../SymplecticMaximalOrders.md#Euclidean-orders-for-five-quaternion-algebras).
```

```comment
item: Exercise 25.6

The exercise shows that a definite quaternion order over $\mathbb Z$ that is Euclidean for the reduced
norm is maximal, and that this happens exactly for the discriminants $2$, $3$ and $5$. The
formalization gives one Euclidean order in each of these three algebras, and proves neither the
maximality nor that there are no others.
```
