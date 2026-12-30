# Modularity of centers

Two theorems relate centers and modularity. The center $\mathcal Z(\mathcal C)$ of a spherical
fusion category with nonzero dimension is modular, by Müger's theorem
[mueger2003subfactors2; Theorem 1.2](@cite); here it is proved over a perfect field, where the
center is weak modular, with a proof of our own that uses neither splitting nor the S-matrix. For
a nondegenerate braided category $\mathcal C$, the simple objects of $\mathcal Z(\mathcal C)$ are
the products of simple objects of $\mathcal C$ and of $\mathcal C^{\mathrm{rev}}$, which is the
statement on simple objects of [EGNO; Proposition 8.20.12](@cite).

## Setting

Let $k$ be a field. Modular and weak modular categories, the trace space and the trace pairing are
those of the page [Modular categories](Modular.md); the center, its half-braidings and its
pivotal structure are those of the page [The Drinfeld center](Center.md).

## The center of a spherical fusion category

**Theorem** (Müger). Let $\mathcal C$ be a spherical fusion category over a perfect field $k$
with $\dim(\mathcal C)\neq0$. Then $\mathcal Z(\mathcal C)$ is weak modular. If
$\mathcal Z(\mathcal C)$ is split, it is modular, and $\mathcal Z(\mathcal C)\boxtimes K$ is
modular for every algebraically closed field $K\supseteq k$. In characteristic zero, $k$ is
perfect and $\dim(\mathcal C)\neq0$ by
[the dimension in characteristic zero](CenterSemisimple.md#The-dimension-in-characteristic-zero),
so the center of every spherical fusion category is weak modular.

This generalizes [mueger2003subfactors2; Theorem 1.2](@cite), which assumes an algebraically
closed field, and proves [bruguieres2013center; Theorem 2.1](@cite) for $\dim(\mathcal C)\neq0$;
see the comments on [Müger](../Literature/mueger2003subfactors2.md#comment-theorem-1.2) and on
[Bruguières–Virelizier](../Literature/bruguieres2013center.md#comment-theorem-2.1).

```lean-decl
TensorCategory.Center.isWeakModular_center
TensorCategory.Center.isModular_center
TensorCategory.Center.isWeakModular_center_of_charZero
```

*Idea of the proof.* Let $x$ be in the radical of the trace pairing.

1. **The radical is an ideal.** The trace space is a commutative algebra under
   $[f]\cdot[g]=[f\otimes g]$, and $s([f]\cdot[g],[h])=s([f],[\varphi_W(g)h])$ for an
   endomorphism $\varphi_W(g)$ of $W$, the partial trace of the double braiding with $g$. Hence
   the radical is an ideal. Moreover $s(x,[h])=\operatorname{Tr}(\varphi_W(x)h)$ for
   $h\in\operatorname{End}(W)$, and since the trace form on $\operatorname{End}(W)$ is
   nondegenerate in a semisimple category with simple unit, $\varphi_W(x)=0$ for every $W$.
2. **Induced objects.** Take for $W$ the induced object $I(V)$. The component of its
   half-braiding from the summand $V$ at $\mathbf 1$ to itself is natural, vanishes at simple
   objects other than $\mathbf 1$ and is the unitor at $\mathbf 1$, so it is given by dual bases
   of $\operatorname{Hom}(\mathbf 1,U)$ and $\operatorname{Hom}(U,\mathbf 1)$. For $x=[g]$ with
   $g\in\operatorname{End}(Z)$, the trace of the corresponding component of
   $\varphi_{I(V)}(x)$ is a sum, over these dual bases, of composites of $g$ with loops around
   $V$.
3. **Averaging.** Summing over the simple objects $X_i$ with weights $\dim(X_i^*)$ turns the
   loops into the [averaging operator](CenterSemisimple.md#The-averaging-operator) $E$, and gives
   $\dim(\mathcal C)$ times the trace $t(x)$ of $h\mapsto gh$ on
   $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(Z,\mathbf 1)$. So $t(x)=0$.
4. **A Frobenius form.** By step 1, also $t(x\cdot y)=0$ for all $y$. The form
   $(x,y)\mapsto t(x\cdot y)$ is nondegenerate: over a splitting field it is the permutation
   matrix of duality, and it descends along [scalar extension](ScalarExtension.md). Hence $x=0$.
   This is the only step that uses that $k$ is perfect.

## Transparent objects

Nondegeneracy excludes objects that the braiding cannot distinguish from the unit.

**Definition.** Let $\mathcal C$ be a braided pivotal fusion category. Two objects $X$ and $Y$
*centralize* each other if $c_{Y,X}\circ c_{X,Y}=\operatorname{id}_{X\otimes Y}$. An object is
*transparent* if it centralizes every object.

**Proposition.** If the trace pairing of $\mathcal C$ is nondegenerate, every transparent simple
object is isomorphic to $\mathbf 1$.

The definition is [EGNO; Definition 8.20.1](@cite); the proposition is one direction of
[EGNO; Theorem 8.20.7](@cite), for simple objects; see the
[comment](../Literature/EGNO.md#comment-theorem-8.20.7).

```lean-decl
TensorCategory.IsTransparent
TensorCategory.iso_unit_of_isTransparent
```

*Idea of the proof.* Let $X$ be simple and transparent with left dimension $d$. For every
endomorphism $h$ of an object $W$ the double braiding of $X$ and $W$ is the identity, so the
pairing of $[\operatorname{id}_X]$ with $[h]$ is
$\operatorname{Tr}(\operatorname{id}_X\otimes h)=d\operatorname{Tr}(h)$, the pairing of
$d[\operatorname{id}_{\mathbf 1}]$ with $[h]$. So
$[\operatorname{id}_X]-d[\operatorname{id}_{\mathbf 1}]$ lies in the radical and is zero. The
classes of the identities of non-isomorphic simple objects are linearly independent, so
$X\cong\mathbf 1$.

## The center of a nondegenerate category

The braiding defines two kinds of central objects. With the half-braidings of the center,
$X\mapsto(X,c_{X,-})$ is a braided functor $\mathcal C\to\mathcal Z(\mathcal C)$, and
$X\mapsto(X,c_{-,X}^{-1})$ is a braided functor $\mathcal C^{\mathrm{rev}}\to\mathcal Z(\mathcal C)$.
They are the two functors of [EGNO; Proposition 8.6.1](@cite), with the inverse half-braidings of
the [comment](../Literature/EGNO.md#comment-definition-7.13.1).

**Theorem.** Let $\mathcal C$ be a braided pivotal fusion category with simple objects $X_i$,
nondegenerate trace pairing and $\dim(\mathcal C)\neq0$. Then the central objects
```math
(X_i,c_{X_i,-})\otimes(X_j,c_{-,X_j}^{-1})
```
are simple and pairwise non-isomorphic, and every simple object of $\mathcal Z(\mathcal C)$ is
isomorphic to one of them. This holds in particular for a modular category with
$\dim(\mathcal C)\neq0$, and in characteristic zero for every modular category.

This is the statement on simple objects of [EGNO; Proposition 8.20.12](@cite), with a different
proof; see the [comment](../Literature/EGNO.md#comment-proposition-8.20.12).

```lean-decl
TensorCategory.ModularCenter.obj
TensorCategory.ModularCenter.center_simples
TensorCategory.ModularCenter.center_simples_of_charZero
```

*Idea of the proof.* The conditions of the
[certificate for the simple objects](CenterSimples.md#A-certificate-for-the-simple-objects) are
checked with $d_a=1$.

1. **Morphisms between the two kinds.** Let $P$ be a central object whose half-braiding is the
   braiding and $Q$ one whose half-braiding is the reverse braiding. Then every morphism
   $f\colon P\to Q$ of $\mathcal Z(\mathcal C)$ satisfies
   $(c_{U,Q}\circ c_{Q,U})\circ(f\otimes\operatorname{id}_U)=f\otimes\operatorname{id}_U$. If the
   composite of $f$ with a projection $Q\to X_i$ is nonzero, it is split epi, and then $X_i$ is
   transparent. So $X_i\cong\mathbf 1$, and $f$ factors through the summands of $Q$ isomorphic
   to $\mathbf 1$.
2. **Hom-spaces.** By duality in $\mathcal Z(\mathcal C)$,
   $\operatorname{Hom}(A\otimes B,A'\otimes B')\cong\operatorname{Hom}(A'^*\otimes A,B'\otimes B^*)$.
   For the objects of the theorem, $A'^*\otimes A$ has the braiding and $B'\otimes B^*$ the
   reverse braiding as half-braiding. By step 1 the dimension of the Hom-space is at most
   $\dim\operatorname{Hom}(X_k^*\otimes X_i,\mathbf 1)\cdot\dim\operatorname{Hom}(\mathbf 1,X_l\otimes X_j^*)
   =\delta_{ik}\delta_{jl}$. The endomorphism spaces are nonzero; they contain the composite of
   evaluation and coevaluation.
3. **Counting.**
   $\sum_l[F(I(X_l)):X_l]=\sum_{j,l}\dim\operatorname{Hom}(X_l\otimes X_j,X_j\otimes X_l)
   =\sum_{i,j,m}[X_i\otimes X_j:X_m]^2$, using the braiding
   $X_l\otimes X_j\cong X_j\otimes X_l$. This is condition 3 of the certificate.
