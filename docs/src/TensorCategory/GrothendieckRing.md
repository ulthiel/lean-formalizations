# The Grothendieck ring

The Grothendieck ring of a multifusion category records how tensor products of simple objects
decompose. Its combinatorial structure is that of a multifusion ring.

```result
source: EGNO
item: Definitions 3.1.1, 3.1.3 and 3.1.7
status: formalized
sort: 3.1.1
lean: TensorCategory.MultifusionRing
lean: TensorCategory.MultifusionRing.Elem
lean: TensorCategory.MultifusionRing.IsUnital

Multifusion and fusion rings.
```

## Multifusion rings

Let $A$ be a ring which is free of finite rank as a $\mathbb Z$-module, with a basis
$(b_i)_{i\in I}$. Write
```math
b_ib_j=\sum_{l\in I}N_{ij}^l\,b_l,\qquad 1=\sum_{i\in I}u_i\,b_i .
```
Let $\tau\colon A\to\mathbb Z$ be the linear map with $\tau(b_i)=1$ if $u_i\neq0$ and
$\tau(b_i)=0$ otherwise. Then $A$ is a *multifusion ring* if

* all $N_{ij}^l$ and $u_i$ are nonnegative,
* there is an involution $i\mapsto i^*$ of $I$ whose linear extension is an anti-involution of
  $A$,
* $\tau(b_ib_j)=1$ if $i=j^*$, and $\tau(b_ib_j)=0$ otherwise,

see [EGNO; Definitions 3.1.1, 3.1.3 and 3.1.7](@cite). It is a *fusion ring* if in addition
$1$ is a basis element.

The ring is determined by the numbers $N_{ij}^l$ and $u_i$. So in Lean a multifusion ring is given
by these numbers and the involution, and the ring is constructed on $\mathbb Z^I$. The condition
on the involution then reads $N_{j^*i^*}^{l^*}=N_{ij}^l$.

```lean-decl
TensorCategory.MultifusionRing
TensorCategory.MultifusionRing.Elem
TensorCategory.MultifusionRing.IsUnital
```

```result
source: EGNO
item: Proposition 3.1.4
status: formalized
lean: TensorCategory.MultifusionRing.unit_eq

In a multifusion ring every $u_i$ is $0$ or $1$.
```

```result
source: EGNO
item: Proposition 3.1.6
status: formalized
lean: TensorCategory.MultifusionRing.N_cyclic

$N_{ij}^{k^*}$ is invariant under cyclic permutations.
```

**Proposition.** In a multifusion ring, every $u_i$ is $0$ or $1$
[EGNO; Proposition 3.1.4](@cite), and $N_{ij}^{k^*}$ is invariant under cyclic permutations of
$i,j,k$ [EGNO; Proposition 3.1.6](@cite).

```lean-decl
TensorCategory.MultifusionRing.unit_eq
TensorCategory.MultifusionRing.N_cyclic
```

## Multiplicities

Let $\mathcal C$ be a $k$-linear abelian category with finite-dimensional morphism spaces which
is semisimple and split, that is, $\operatorname{End}(X)=k$ for every simple object $X$. Let
$(X_i)_{i\in I}$ be representatives of the isomorphism classes of simple objects. Then
$\dim_k\operatorname{Hom}(X_i,X)$ is the multiplicity $[X:X_i]$ of $X_i$ in $X$, and we take
this as the definition of $[X:X_i]$.

**Proposition.** For all objects $X,Y$ of $\mathcal C$,
```math
\dim_k\operatorname{Hom}(X,Y)=\sum_{i\in I}[X:X_i]\,[Y:X_i].
```
In particular, $\dim_k\operatorname{Hom}(X,Y)=\dim_k\operatorname{Hom}(Y,X)$.

```lean-decl
TensorCategory.mult
TensorCategory.finrank_hom_eq_sum
TensorCategory.finrank_hom_comm
```

## The Grothendieck ring of a multifusion category

```result
source: EGNO
item: Proposition 4.9.1
status: formalized with changes
lean: TensorCategory.grothendieckRing
lean: TensorCategory.isUnital_grothendieckRing
lean: TensorCategory.toElem
lean: TensorCategory.toElem_tensor
lean: TensorCategory.toElem_unit

The Grothendieck ring of a (multi)fusion category is a (multi)fusion ring.
```

**Theorem.** Let $\mathcal C$ be a multifusion category over a field $k$, with simple objects
$(X_i)_{i\in I}$ up to isomorphism. Then the numbers
```math
N_{ij}^l=[X_i\otimes X_j:X_l],\qquad u_i=[\mathbf 1:X_i],
```
together with the involution $i\mapsto i^*$ given by $X_{i^*}\cong X_i^*$, form a multifusion
ring, the *Grothendieck ring* of $\mathcal C$ [EGNO; Definition 4.5.2, Proposition 4.9.1](@cite).
If $\mathcal C$ is a fusion category, it is a fusion ring. The class
$[X]=\sum_i[X:X_i]\,b_i$ of an object satisfies $[X\otimes Y]=[X][Y]$ and
$[\mathbf 1]=1$.

```lean-decl
TensorCategory.grothendieckRing
TensorCategory.isUnital_grothendieckRing
TensorCategory.toElem
TensorCategory.toElem_tensor
```

The numbers $N_{ij}^l$ are the *fusion rules* of $\mathcal C$ [EGNO; Remark 4.5.3](@cite).
The proof rests on the $k$-linear isomorphisms
```math
\operatorname{Hom}(Y^*\otimes X,Z)\cong\operatorname{Hom}(X,Y\otimes Z),\qquad
\operatorname{Hom}(X\otimes Y,Z)\cong\operatorname{Hom}(X,Z\otimes Y^*),
```
see [EGNO; Proposition 2.10.8](@cite), and on the symmetry of $\dim_k\operatorname{Hom}$. That a
simple object occurs at most once in $\mathbf 1$ follows from the commutativity of
$\operatorname{End}(\mathbf 1)$.

!!! note "Difference to EGNO"
    EGNO define the Grothendieck ring for every multiring category, through composition series.
    We only consider multifusion categories.

```result
source: EGNO
item: Proposition 4.8.1
status: formalized with changes
lean: TensorCategory.nonempty_iso_dual_dual

$X^{**}\cong X$ for simple $X$, for multifusion categories.
```

**Proposition.** Let $\mathcal C$ be a multifusion category. Then $X^{**}\cong X$ for every
simple object $X$ [EGNO; Proposition 4.8.1](@cite).

By the same isomorphisms, $\dim_k\operatorname{Hom}(X,X^{**})=\dim_k\operatorname{End}(X^*)=1$.
Since $X^{**}$ is simple, see [Duals](Duals.md), a nonzero morphism $X\to X^{**}$ is an isomorphism.

```lean-decl
TensorCategory.nonempty_iso_dual_dual
```

