# Braid group actions

A braiding lets the braid group $B_n$ act on the $n$-th tensor power of every object. In a category
that is not strict, the action depends on how the tensor powers are bracketed. This page fixes the
conventions of TensorCategories.jl for this action and computes the action of the full twist in
terms of a twist. The braid group and its action are those of
[EGNO; Example 8.2.4 and Remark 8.2.5](@cite); the computation of the full twist is our own.

## Setting

Let $\mathcal C$ be a braided monoidal category with braiding $c$ and associator
$a_{X,Y,Z}\colon(X\otimes Y)\otimes Z\to X\otimes(Y\otimes Z)$, as on the page
[Conventions](Conventions.md), and let $X$ be an object of $\mathcal C$.

## The braid group

**Definition.** For $n\ge0$ the *braid group* $B_n$ is the group with generators
$\sigma_1,\dots,\sigma_{n-1}$ and relations
```math
\sigma_i\sigma_j=\sigma_j\sigma_i\quad(|i-j|>1),\qquad
\sigma_i\sigma_{i+1}\sigma_i=\sigma_{i+1}\sigma_i\sigma_{i+1}.
```
The *full twist* is $\Delta_n^2=(\sigma_1\cdots\sigma_{n-1})^n$.

For $n\ge2$ this is the presentation of the group of braids on $n$ strands in
[EGNO; Example 8.2.4](@cite); for $n\le1$ the group is trivial. In Lean, generators are indexed
from $0$: `BraidGroup.σ n i` is $\sigma_{i+1}$ for $i<n-1$.

```lean-decl
TensorCategory.BraidGroup
TensorCategory.BraidGroup.σ
TensorCategory.BraidGroup.fullTwist
```

## The action on tensor powers

**Definition.** The *left-bracketed tensor power* of $X$ is $P_0=\mathbf 1$, $P_1=X$ and
$P_n=P_{n-1}\otimes X$ for $n\ge2$. For $1\le i\le n-1$, the crossing $\gamma_i=\gamma_i^{(n)}$
of the factors $i$ and $i+1$ is the automorphism of $P_n$ defined recursively by
$\gamma_1^{(2)}=c_{X,X}$ and, for $n\ge3$,
```math
\gamma_i^{(n)}=\gamma_i^{(n-1)}\otimes\mathrm{id}_X\quad(i<n-1),\qquad
\gamma_{n-1}^{(n)}=a_{P_{n-2},X,X}^{-1}\circ(\mathrm{id}_{P_{n-2}}\otimes c_{X,X})\circ a_{P_{n-2},X,X}.
```

These are the conventions of TensorCategories.jl. In Lean, $\gamma_i$ on $P_n$ is
`braidGenerator X n (i - 1)`.

**Theorem.** The crossings satisfy the relations of $B_n$, so there is a group morphism
$B_n\to\operatorname{Aut}(P_n)$ with $\sigma_i\mapsto\gamma_i$. A product
$\sigma_{i_1}\cdots\sigma_{i_k}$ acts by $\gamma_{i_1}\circ\cdots\circ\gamma_{i_k}$. For an
object $T$, the group $B_n$ therefore acts on $\operatorname{Hom}(T,P_n)$ by postcomposition; if
$\mathcal C$ is linear over a commutative ring $k$, this is a representation of $B_n$ over $k$.

For a strict category this is the action of [EGNO; Remark 8.2.5](@cite).

```lean-decl
TensorCategory.braidGenerator
TensorCategory.braidAction
TensorCategory.braidRepresentation
```

*Idea of the proof.* The relation $\gamma_i\gamma_{i+1}\gamma_i=\gamma_{i+1}\gamma_i\gamma_{i+1}$
follows from the Yang–Baxter equation [EGNO; Equation (8.6)](@cite) on $(X\otimes X)\otimes X$, tensored
with $P_{i-1}$ and with identities. The other relation follows from the naturality of the
associator.

## The action of the full twist

A twist on $\mathcal C$ determines the action of the full twist, which is central in $B_n$. Let
$\theta$ be a [twist](Ribbon.md#Twists-and-ribbon-structures) on $\mathcal C$. For an endomorphism $f$ of $X$, let $f^{\otimes n}$ be the endomorphism of $P_n$ given by
$f^{\otimes 0}=\mathrm{id}$, $f^{\otimes1}=f$ and $f^{\otimes n}=f^{\otimes(n-1)}\otimes f$.

**Theorem.**

1. The full twist acts on $P_n$ by $\theta_{P_n}\circ(\theta_X^{-1})^{\otimes n}$.
2. Let $\mathcal C$ be linear over a commutative ring $k$, and suppose that
   $\theta_T=t\,\mathrm{id}_T$ and $\theta_X=x\,\mathrm{id}_X$ with a unit $x\in k$. Then
   $\Delta_n^2$ acts on $\operatorname{Hom}(T,P_n)$ by the scalar $t\,x^{-n}$.

Part 2 applies to simple objects $T$ and $X$ if $\mathcal C$ is split. The theorem is our own.

```lean-decl
TensorCategory.tensorPowHom
TensorCategory.braidAction_fullTwist
TensorCategory.fullTwist_smul
```

*Idea of the proof.* By induction on $n$. In $B_n$,
```math
(\sigma_1\cdots\sigma_{n-1})^n
=(\sigma_1\cdots\sigma_{n-2})^{n-1}\,\sigma_{n-1}\cdots\sigma_1\,\sigma_1\cdots\sigma_{n-1}.
```
By the hexagon identities, $\sigma_1\cdots\sigma_{n-1}$ acts on $P_n=P_{n-1}\otimes X$ by
$c_{P_{n-1},X}$ followed by associators, and $\sigma_{n-1}\cdots\sigma_1$ by the inverse
associators followed by $c_{X,P_{n-1}}$. So the product of the two acts by
$c_{X,P_{n-1}}\circ c_{P_{n-1},X}$, and the defining identity
$\theta_{P_{n-1}\otimes X}=(\theta_{P_{n-1}}\otimes\theta_X)\circ c_{X,P_{n-1}}\circ c_{P_{n-1},X}$
of a twist completes the induction.
