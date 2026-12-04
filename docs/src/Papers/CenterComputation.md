# Computing the center of a fusion category

This page certifies [maurer2024computing](@cite). It lists the statements, explicit formulas and
algorithms of the paper on which the paper and its implementation in TensorCategories.jl rely,
together with their status. A statement is *formalized* if Lean checks it in the form of the paper,
and *formalized with correction* if the form in the paper had to be changed; the corrections are
at the end of this page. Each entry links to the section of the manual that states the result,
sketches the proof and lists the Lean declarations.

Throughout, $\mathcal C$ is a pivotal fusion category over a field $k$ with
$\dim(\mathcal C)\neq0$ [maurer2024computing; Assumption 4.1](@cite), $F$ is the forgetful functor
from the center $\mathcal Z(\mathcal C)$ and $I$ the induction functor.

The output of the implementation can be checked independently of the algorithms by the
[certificate for the simple objects of the center](../TensorCategory/Center.md#A-certificate-for-the-simple-objects).

## Results of the paper

* **Sections 2.2 and 2.3** (formalized). The coend of a fusion and of a weak fusion category, and
  the dimension defined by the coend. [The center](../TensorCategory/Center.md#The-dimension-via-the-coend)
* **Section 2.4** (formalized). Modular categories; for weak fusion categories we use weak
  modularity. [Modular categories](../TensorCategory/Modular.md#Modular-and-weak-modular-categories)
* **Equation (4.3)** (formalized). The half-braiding of $I(V)$.
  [The center](../TensorCategory/Center.md#The-induction-functor)
* **Formulas (4.4)–(4.7)** (formalized). The bijections of the adjunctions $F\dashv I$ and
  $I\dashv F$. [The center](../TensorCategory/Center.md#Explicit-formulas-for-the-adjunctions)
* **Definition 4.3 and Algorithms 1 and 2** (formalized). Center-generating lists and the
  computation of the simple objects of $\mathcal Z(\mathcal C)$.
  [The center](../TensorCategory/Center.md#Computing-the-simple-objects)
* **Lemma 4.4** (formalized). $I(V)\cong I(J\otimes V\otimes J^*)$ for invertible $J$.
  [The center](../TensorCategory/Center.md#Computing-the-simple-objects)
* **Algorithm 3** (formalized). Hom-spaces of $\mathcal Z(\mathcal C)$ through the objects
  $I(S_j)$. [The center](../TensorCategory/Center.md#Computing-the-simple-objects)
* **Section 5.1** (formalized with correction). Scalar extension
  $\mathcal D\boxtimes K=\operatorname{Kar}(\mathcal D\otimes K)$ of a weak fusion category, and
  that non-isomorphic simple objects of a fusion category remain non-isomorphic.
  [Scalar extension](../TensorCategory/ScalarExtension.md)
* **The category computed by Algorithm 4** (formalized). $\mathcal Z(\mathcal C)\boxtimes K$ is
  equivalent to $\mathcal Z(\mathcal C\boxtimes K)$, and $\mathcal C\boxtimes K$ is again pivotal
  with $\dim(\mathcal C\boxtimes K)=\dim(\mathcal C)$. The paper does not discuss this.
  [Scalar extension](../TensorCategory/ScalarExtension.md)

Not yet formalized:

* in Section 5.1, that summands of non-isomorphic simple objects of a non-split weak fusion
  category are non-isomorphic after scalar extension;
* Remark 5.1, the correctness of Algorithms 4 and 5, Proposition 5.2;
* Theorem 1.1, which is a computer calculation.

## Results from the literature used in the paper

* **Theorem 2.1** (formalized with correction), after [bruguieres2013center](@cite).
  $\mathcal Z(\mathcal C)$ is a braided pivotal weak fusion category, spherical if $\mathcal C$
  is; [The center](../TensorCategory/Center.md#Semisimplicity), [The center](../TensorCategory/Center.md#Pivotal-structure). It is modular if
  $\mathcal C$ is spherical and $\mathcal Z(\mathcal C)$ splits, and weak modular in general;
  [Modular categories](../TensorCategory/Modular.md#The-center). Its dimension is
  $\dim(\mathcal C)^2$; [The center](../TensorCategory/Center.md#The-dimension-of-the-center).
* **Dimension in characteristic zero** (formalized). Section 2.5: $\dim(\mathcal C)\neq0$ in
  characteristic zero. [The center](../TensorCategory/Center.md#The-dimension-in-characteristic-zero)
* **Lemma 3.1** [mueger2003subfactors2; Lemma 3.3](@cite) (not yet formalized). A half-braiding is
  determined by its values on the simple objects.
* **Lemma 4.2** (formalized). Every simple object of $\mathcal Z(\mathcal C)$ is a subobject of
  some $I(X_i)$. [The center](../TensorCategory/Center.md#The-induction-functor)
* **Adjunctions** (formalized with correction). $F\dashv I$ [EGNO; Section 9.2](@cite) and
  $I\dashv F$ [bruguieres2013center; Theorem 2.1](@cite), with the inverses of the bijections.
  [The center](../TensorCategory/Center.md#The-induction-functor)
* **Lemma 4.5** (formalized with correction). The averaging operator onto
  $\operatorname{Hom}_{\mathcal Z(\mathcal C)}(X,Y)$. [The center](../TensorCategory/Center.md#Semisimplicity)

## Corrections

!!! note "Theorem 2.1"
    The paper states that $\mathcal Z(\mathcal C)$ is pre-modular, which includes that its pivotal
    structure is spherical. For the pivotal structure inherited from $\mathcal C$ this holds if
    $\mathcal C$ is spherical, but not otherwise: $I(X)$ and its dual have the dimensions
    $\dim(X)\dim(\mathcal C)$ and $\dim(X^*)\dim(\mathcal C)$. This argument is not formalized. The
    paper does not use that $\mathcal Z(\mathcal C)$ is pre-modular. Relatedly, Section 2.7 assumes
    $\mathcal C$ spherical and Assumption 4.1 only pivotal; the results above hold under
    Assumption 4.1.

!!! note "Lemma 4.5"
    The paper uses the weights $\dim(X_i)$. Unless $\mathcal C$ is spherical, the weights have
    to be the right dimensions $\dim(X_i^*)$. Applied to the identity of a central object, the
    $i$-th summand is $\dim(X_i)$ times the identity, so $E(\operatorname{id})=\operatorname{id}$
    needs $\sum_iw_i\dim(X_i)=\dim(\mathcal C)=\sum_i\dim(X_i)\dim(X_i^*)$. For the pivotal
    structure on $\operatorname{Vec}_{\mathbb Z/3}$ with dimensions $1,\zeta,\zeta^2$, $\zeta$ a
    primitive third root of unity, the weights $\dim(X_i)$ give $E(\operatorname{id})=0$. The
    corrected weights are those of (4.4).

!!! note "Section 2.1"
    The definition of a weak fusion category requires that $\mathbf 1$ is simple. Section 5.3
    uses $\operatorname{End}(\mathbf 1)=k$ for weak fusion categories in (5.3), and Section 5.1
    needs it: for
    $\mathcal C=\operatorname{Vec}_{\mathbb Q(i)}$ over $\mathbb Q$ the unit is simple with
    $\operatorname{End}(\mathbf 1)=\mathbb Q(i)$, and $\mathcal C\boxtimes\mathbb Q(i)$ has a
    unit with two simple summands, since $\mathbb Q(i)\otimes_{\mathbb Q}\mathbb Q(i)\cong
    \mathbb Q(i)^2$. The definition should require $\operatorname{End}(\mathbf 1)=k$, as
    [EGNO; Section 4.16](@citet) and [bruguieres2013center; Section 1G](@citet) do; this is the
    definition used here. It does not exclude non-split categories such as the representations
    of a finite group over $\mathbb Q$.

!!! note "Section 5.1"
    The paper states that $\operatorname{Kar}(\mathcal C\otimes K)$ is semisimple for every
    semisimple $\mathcal C$. This needs that the endomorphism algebras of $\mathcal C$ remain
    semisimple under base change, which holds if $k$ is perfect but not in general: for
    $k=\mathbb F_p(t)$, $L=k(t^{1/p})$ and $\mathcal C=\operatorname{Vec}_L$, the algebra
    $\operatorname{End}(\mathbf 1)\otimes_kL=L\otimes_kL$ has nonzero nilpotent elements. The
    statement holds for perfect $k$, and for arbitrary $k$ if $\mathcal C$ is split; both cases
    are formalized.

!!! note "Section 2.4"
    For a weak fusion category, the n×n matrix $S$ is the Gram matrix of the trace pairing on the
    span of the classes $[\operatorname{id}_{X_i}]$, which is a proper subspace if the center of some
    $\operatorname{End}(X_i)$ is larger than $k$. For the center of the Ising category over
    $\mathbb Q(\sqrt2)$ in Theorem 1.1, $S$ is a 5×5 matrix, while the center has nine simple
    objects over $\mathbb Q(\xi_{16})$ and hence a nine-dimensional trace space. We do not know whether the
    invertibility of $S$ is equivalent to modularity after scalar extension. The paper's statement
    after (2.5) that a modular category in its sense is modular in the sense of
    [bruguieres2013center; Section 3E](@citet) is covered by [bruguieres2013center; Remark 3.4](@cite)
    only for split categories.

!!! note "Inverses after (4.4) and (4.6)"
    The paper gives the inverses as $g\mapsto p_1\circ g$ after (4.4) and $g\mapsto\iota_1\circ g$
    after (4.6). The projection $p_1$ and the inclusion $\iota_1$ are interchanged; the correct
    inverses are in [The center](../TensorCategory/Center.md#The-induction-functor).
