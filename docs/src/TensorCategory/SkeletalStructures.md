# Rigidity, pivotal structures and braidings

This page carries out, for [skeletal data](Skeletal.md), the description of rigidity, pivotal
structures and braidings of a split semisimple category with simple unit and finitely many simple
objects: rigidity by a condition on the F-matrices, pivotal structures by P-symbols and braidings
by R-symbols. The conventions are those of [bonderson2007nonabelian](@citet) for R-symbols and of
[vercleyen2024low](@citet) for P-symbols. The last two sections turn the results into finite
checks for the output of TensorCategories.jl.

## Setting

Let $K$ be a field. Skeletal data, fusion bases, their normalization at the unit and the category
of skeletal data are those of the page [Skeletal data](Skeletal.md). Let $\mathcal C$ be a
$K$-linear abelian monoidal category as in the theorem on
[split semisimple categories](Skeletal.md#Split-semisimple-categories), with representatives
$X_a$ of the simple objects.

## Rigid skeletal data

Rigidity is a condition on finitely many entries of the F-matrices.

**Definition.** Skeletal data are *rigid* if every label $a$ has a dual label $a'$ with
$N_{aa'}^1=N_{a'a}^1=1$ such that the entries of $F^{aa'a}_a$ and $F^{a'aa'}_{a'}$ at the left
and right paths through the unit label are nonzero.

This is the condition behind the conjugate charges and the quantum dimension
$d_a=|[F^{a\bar aa}_a]_{11}|^{-1}$ of [bonderson2007nonabelian; p. 13, Equation (2.11)](@cite).

**Theorem.**

1. $\mathcal C$ is rigid if and only if its skeletal data are rigid.
2. The category of skeletal data satisfying the pentagon equation, with invertible F-matrices and
   normalized at the unit, is abelian and split semisimple, with simple unit, finitely many simple
   objects and finite-dimensional morphism spaces. It is rigid if and only if the data are rigid,
   and it is then a fusion category.

The theorem is our own.

```lean-decl
TensorCategory.SkeletalData.IsRigid
TensorCategory.nonempty_rigidCategory_iff
TensorCategory.SkeletalData.Cat.isFusion
```

*Idea of the proof.* For a fusion basis normalized at the unit, the composite
$\rho_{X_a}(1\otimes p^{a'a}_1)\,\alpha\,(s^{aa'}_1\otimes1)\lambda_{X_a}^{-1}$, with the
identification $X_1\cong\mathbf 1$, is the entry of $F^{aa'a}_a$ at the unit labels times the
identity. If this entry is nonzero, dividing $s^{aa'}_1$ by it gives a coevaluation and an
evaluation that satisfy one zigzag identity; the other zigzag composite is a scalar, which agrees
with the first after composing with the evaluation. Conversely, an exact pairing of $X_a$ and
$X_{a'}\cong X_a^*$ makes $\operatorname{Hom}(\mathbf 1,X_a\otimes X_{a'})$ and
$\operatorname{Hom}(X_{a'}\otimes X_a,\mathbf 1)$ one-dimensional, spanned by the coevaluation and
the evaluation, and the entry of the F-matrix is a product of two nonzero scalars. The pairing of
$X_{a'}$ and $X_a$ comes from $X_a\cong X_a^{**}$, which holds because
$\operatorname{Hom}(X_a\otimes X_a^*,\mathbf 1)\neq0$. For part 2, sending $V$ to the family of
vector spaces $K^{V_c}$ is an equivalence with the category of $I$-indexed families of
finite-dimensional vector spaces, and the argument for part 1 applies.

## P-symbols

A pivotal structure is determined by one scalar for each label, compared with the double dual
given by the fusion basis.

**Definition.** Let $B$ be a fusion basis normalized at the unit whose skeletal data are rigid,
and let $a'$ be the dual label of $a$. The spaces $\operatorname{Hom}(X_1,X_a\otimes X_{a'})$ and
$\operatorname{Hom}(X_{a'}\otimes X_a,X_1)$ are one-dimensional; their basis vectors carry the
index $1$. Let
```math
\varphi_a=F^{aa'a}_a[(1,1,1),(1,1,1)],\qquad \varphi'_a=F^{a'aa'}_{a'}[(1,1,1),(1,1,1)].
```
The coevaluation $s^{aa'}_1/\varphi_a$ and the evaluation $p^{a'a}_1$ form an exact pairing of
$X_a$ and $X_{a'}$, and $s^{a'a}_1/\varphi'_a$ and $p^{aa'}_1$ one of $X_{a'}$ and $X_a$. The
first pairing identifies $X_{a'}$ with $X_a^*$, the second $X_a$ with $X_{a'}^*$, and together
they give an isomorphism $\kappa_a\colon X_a\to X_a^{**}$. For a
[pivotal structure](Pivotal.md#Pivotal-structures) $a_X\colon X\to X^{**}$, the *P-symbol*
$p_a\in K$ is defined by $a_{X_a}=p_a\kappa_a$. For labels $a,b,c$ and
$\alpha,\beta\in\{1,\dots,N_{ab}^c\}$ let
```math
M^{ab}_c[\alpha,\beta]=\sum_{\mu,\kappa}F^{abc'}_1[(c,\alpha,1),(a',\mu,1)]\,
F^{bc'a}_1[(a',\mu,1),(b',\kappa,1)]\,F^{c'ab}_1[(b',\kappa,1),(c,\beta,1)],
```
the sum over $\mu\in\{1,\dots,N_{bc'}^{a'}\}$ and $\kappa\in\{1,\dots,N_{c'a}^{b'}\}$.

P-symbols are the pivotal coefficients of [vercleyen2024low; Definition 2.2.1](@cite), as
nonzero elements of $K$; see the
[comment](../Literature/vercleyen2024low.md#comment-definition-2.2.1). The matrix $M^{ab}_c$ is
the sum of [vercleyen2024low; Equation (2.17)](@cite).

```lean-decl
TensorCategory.FusionBasis.pSymbol
TensorCategory.FusionBasis.Fsum
```

## The pivotal equations

The P-symbols of pivotal structures are the solutions of equations in the F-matrices.

**Theorem.** Let $\mathcal C$ be rigid and $B$ as above.

1. The matrix $M^{ab}_c$ satisfies
   $\dfrac{\varphi_a\varphi_b\varphi'_c}{\varphi_c\varphi'_a\varphi'_b}\,(M^{ab}_c)^2=1$.
2. Let $\mathcal C$ be pivotal. Its P-symbols are nonzero and satisfy the *pivotal equations*
   ```math
   \frac{p_c}{p_ap_b}\,\delta_{\alpha\beta}=M^{ab}_c[\alpha,\beta]
   ```
   for all $a,b,c,\alpha,\beta$. Moreover $p_1=1$, $p_{a'}=p_a^{-1}$, and the dimension of $X_a$
   is $p_a/\varphi_a$.
3. If every object of $\mathcal C$ is a finite direct sum of the $X_a$, taking P-symbols is a
   bijection from the pivotal structures on $\mathcal C$ to the families $(p_a)$ of nonzero
   elements of $K$ that satisfy the pivotal equations. This holds in particular for the category
   of rigid skeletal data.

Part 1 is a skeletal form of [fuchs2023tetrahedral; Lemma 3.7 (ii)](@cite), with its proof; see
the [comment](../Literature/fuchs2023tetrahedral.md#comment-lemma-3.7-iii).
Part 2 is [vercleyen2024low; Definition 2.2.1, Equations (2.15)–(2.18)](@cite), with the pivotal
equations for all entries.

```lean-decl
TensorCategory.FusionBasis.Fsum_sq
TensorCategory.FusionBasis.pSymbol_eq_vercleyen
TensorCategory.FusionBasis.pivotalEquiv
```

*Idea of the proof.* The double dual maps $\operatorname{Hom}(X_c,X_a\otimes X_b)$ to itself,
after the identifications by the $\kappa$. Bending the legs of a vertex $s^{ab}_c$ with the cups
and caps of the basis rotates it; three rotations bring it back, and the coefficients of the
three rotations are the F-entries in $M^{ab}_c$. The double dual therefore has the matrix
$rM^{ab}_c$ with $r=\frac{\varphi_a\varphi_b\varphi'_c}{\varphi_c\varphi'_a\varphi'_b}$, and its
square is $r$ times the identity: closing $p\,s$ for $s\colon X_c\to X_a\otimes X_b$ and
$p\colon X_a\otimes X_b\to X_c$ on the left and on the right gives scalars, which can be computed
by closing one tensor factor at a time, and the closures are cyclic up to the double dual. This
proves part 1 and needs no pivotal structure. For part 2, naturality of $a$ and
$a_{X\otimes Y}=a_X\otimes a_Y$ show that the double dual acts on
$\operatorname{Hom}(X_c,X_a\otimes X_b)$ as the scalar $\lambda=p_ap_b/p_c$. So $rM^{ab}_c$ is
$\lambda$ times the identity, and part 1 gives that $M^{ab}_c$ is $\lambda^{-1}$ times the
identity, which are the pivotal equations. Those at $(1,1,1)$ and at $(a,a',1)$ have $M=1$ and
give $p_1=1$ and $p_ap_{a'}=1$. The dimension is the trace of $p_a\kappa_a$, computed with the
pairing above. For part 3, a family $(p_a)$ defines $p_a\kappa_a$ on $X_a$, which extends to all
objects through their decompositions; compatibility with the tensor product reduces to vertices
$X_c\to X_a\otimes X_b$, where it is the pivotal equation. A pivotal structure is determined by
its components on the $X_a$.

## Spherical structures and change of basis

Sphericality, and the dependence of the P-symbols on the basis, are read off from the P-symbols.

**Theorem.** Let $\mathcal C$ be pivotal, with every object a finite direct sum of the $X_a$, and
$B$ as above.

1. The pivotal structure is [spherical](Pivotal.md#Spherical-structures) if and only if
   $p_a/\varphi_a=p_{a'}/\varphi_{a'}$ for every label $a$, if and only if
   $p_a^2=\varphi_a/\varphi'_a$ for every label $a$.
2. Let $u$ be a gauge transformation such that the changed basis is again normalized at the
   unit. For the changed basis, the P-symbols of the same pivotal structure are
   $p_a\,u^{aa'}_1/u^{a'a}_1$.

Part 1 is the sphericality condition of [vercleyen2024low; Definition 2.2.1](@cite), part 2
[vercleyen2024low; Equation (2.19)](@cite).

```lean-decl
TensorCategory.FusionBasis.isSpherical_iff
TensorCategory.SkeletalData.Cat.isSpherical_iff
TensorCategory.FusionBasis.pSymbol_rebase
```

*Idea of the proof.* For part 1, $X_a^*\cong X_{a'}$, and the dimension is additive over
decompositions, so it suffices to compare $\dim X_a=p_a/\varphi_a$ with
$\dim X_{a'}=p_{a'}/\varphi_{a'}$. By part 2 of the previous theorem and $\varphi_{a'}=\varphi'_a$,
this is $p_a^2=\varphi_a/\varphi'_a$. For part 2, $p_a/\varphi_a$ is the dimension of $X_a$ and
does not depend on the basis, and the gauge transformation multiplies $\varphi_a$ by
$u^{aa'}_1/u^{a'a}_1$: the factors $u^{1a}_a$ and $u^{a1}_a$ agree, as in the proof of the
[classification](Skeletal.md#Classification-by-skeletal-data).

## R-symbols and the hexagon equation

A braiding is determined by its matrices on the spaces $\operatorname{Hom}(X_c,X_a\otimes X_b)$.

**Definition.** Let skeletal data be given. *R-symbols* are matrices
$R^{ab}_c\in K^{N_{ab}^c\times N_{ba}^c}$ for $a,b,c\in I$. For a fusion basis of a braided
category they are defined by
```math
\beta_{X_a,X_b}\,s^{ab}_{c,\mu}=\sum_\nu R^{ab}_c[\mu,\nu]\,s^{ba}_{c,\nu}.
```
The R-symbols satisfy the *hexagon equation* if
```math
\sum_{\kappa,\mu}R^{ca}_e[\alpha,\kappa]\,F^{acb}_d[(e,\kappa,\beta),(g,\mu,\gamma)]\,R^{cb}_g[\mu,\nu]
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)]\,R^{cf}_d[\delta,\psi]\,
F^{abc}_d[(f,\sigma,\psi),(g,\nu,\gamma)]
```
for all labels and indices for which both sides are defined. The R-symbols are *invertible* if
all $R^{ab}_c$ are, and they define a *braiding* if they are invertible and both $R$ and the
reverse R-symbols $\bar R^{ab}_c=(R^{ba}_c)^{-1}$ satisfy the hexagon equation. A gauge
transformation $u$ acts on the R-symbols by
$R^{ab}_c\mapsto(u^{ab}_c)^{\mathsf T}R^{ab}_c\,((u^{ba}_c)^{-1})^{\mathsf T}$.

The R-symbols are those of [bonderson2007nonabelian; Equation (2.54)](@cite). The hexagon equations
correct [bonderson2007nonabelian; Equations (2.57) and (2.58)](@cite); see the
[correction](../Literature/bonderson2007nonabelian.md#correction-equations-2.57-and-2.58).

```lean-decl
TensorCategory.SkeletalData.RSymbols
TensorCategory.SkeletalData.Hexagon
TensorCategory.SkeletalData.IsBraiding
```

## The R-symbols of a fusion basis

The R-symbols of a braided category are braidings of its skeletal data, unique up to gauge.

**Theorem.** Let $B$ be a fusion basis of a braided category.

1. The R-symbols of $B$ define a braiding of its skeletal data.
2. If $B'$ is a fusion basis on objects $Y_i\cong X_i$, then the F- and R-symbols of $B$ and $B'$
   differ by the same gauge transformation.

Part 1 is [bonderson2007nonabelian; Equations (2.57) and (2.58)](@cite) in corrected form.

```lean-decl
TensorCategory.FusionBasis.Rmat
TensorCategory.FusionBasis.Rmat_isBraiding
TensorCategory.FusionBasis.braidedGaugeEquivalent_of_iso
```

*Idea of the proof.* The hexagon equation is the hexagon axiom of $\mathcal C$ applied to the
left tree $(s_\alpha\otimes1)s_\beta\colon X_d\to(X_c\otimes X_a)\otimes X_b$ and expanded in the
right trees of $X_a\otimes(X_b\otimes X_c)$. The inverse of $R^{ba}_c$ is the matrix of
$\beta^{-1}_{X_b,X_a}$, and the reverse R-symbols satisfy the hexagon equation because they are
the R-symbols of the reverse braiding $\beta'_{X,Y}=\beta_{Y,X}^{-1}$.

## The braided category of skeletal data

Conversely, R-symbols define a braiding of the category of skeletal data. Let skeletal data as in
the definition of the [category of skeletal data](Skeletal.md#The-category-of-skeletal-data)
carry R-symbols defining a braiding. Let the braiding $V\otimes W\to W\otimes V$ map the index
$(v,w,\mu)$ to $\sum_\nu R^{ab}_c[\mu,\nu]\,(w,v,\nu)$, for $v\in V_a$ and $w\in W_b$.

**Theorem.**

1. This is a braiding of the category of skeletal data.
2. If $\mathcal C$ is braided, the monoidal equivalence $\Phi$ of the
   [equivalence with the category of skeletal data](Skeletal.md#The-equivalence-with-the-category-of-skeletal-data)
   is braided for the braiding defined by the R-symbols of $\mathcal C$.

Part 1 is the braided category of [bonderson2007nonabelian; Section 2.3](@cite).

```lean-decl
TensorCategory.SkeletalData.Cat.braided
TensorCategory.skeletalFunctor_braided
```

*Idea of the proof.* As for the pentagon axiom, the indices of the six bracketings in the hexagon
axiom are brought into a common normal form, in which the six morphisms are block matrices of F-
and R-symbols; the two sides of the axiom are then the two sides of the hexagon equation. The
inverse braiding is given by the reverse R-symbols, and the second hexagon axiom is the first one
for the reverse R-symbols, inverted. That $\Phi$ is braided is the definition of the R-symbols.
For rigid data, the category of skeletal data with this braiding is thus a braided fusion
category.

## Classification of braided categories by skeletal data

As monoidal categories, braided categories are classified by their data.

**Definition.** Skeletal data with R-symbols $R$ on $I$ and $R'$ on $I'$ are *equivalent* if,
for some bijection $\sigma\colon I'\to I$, the same gauge transformation turns the data relabeled
by $\sigma$ into the second data and the R-symbols $R^{\sigma(a)\sigma(b)}_{\sigma(c)}$ into $R'$.

**Theorem.**

1. Every braiding of skeletal data as in the definition of the category of skeletal data
   satisfies $R^{1b}_b=R^{a1}_a=1$.
2. If skeletal data with braidings $R$ and $R'$ are equivalent, then their braided categories
   are equivalent by a $K$-linear braided monoidal equivalence.
3. Two braided categories $\mathcal C$ and $\mathcal C'$ as in the theorem on split semisimple
   categories are equivalent by a $K$-linear braided monoidal equivalence if and only if their
   skeletal data and R-symbols are equivalent.

Part 1 is [bonderson2007nonabelian; Equation (2.59)](@cite); parts 2 and 3 are our own.

```lean-decl
TensorCategory.SkeletalData.BraidedEquivalent
TensorCategory.SkeletalData.Cat.R_unit
TensorCategory.nonempty_braided_equivalence_iff
```

*Idea of the proof.* The R-symbols of the fusion basis on the objects $\delta_c$ are $R$. For a
fusion basis normalized at the unit, $s^{1b}_b$ and $s^{b1}_b$ are the unit constraints, and
$\beta_{\mathbf 1,X}$ composed with the left unit constraint is the right unit constraint; this
gives part 1. Parts 2 and 3 are proved as the
[classification by skeletal data](Skeletal.md#Classification-by-skeletal-data): a change of basis
changes the R-symbols by the gauge transformation, and a braided functor does not change them.
The inverse of a braided equivalence is braided.

## Checking skeletal data

TensorCategories.jl stores fusion categories by skeletal data, pivotal structures by P-symbols and
braidings by R-symbols, and implements the following checks as `certify`.

**Theorem.** Let skeletal data satisfy the pentagon equation, have invertible F-matrices, be
normalized at the unit and be rigid. Then their category is a fusion category. Nonzero P-symbols
that satisfy the pivotal equations for all entries are those of exactly one pivotal structure on
it, and R-symbols defining a braiding give a braiding.

This combines the theorems on [rigid skeletal data](#Rigid-skeletal-data),
[the pivotal equations](#The-pivotal-equations) and
[the braided category of skeletal data](#The-braided-category-of-skeletal-data).

```lean-decl
TensorCategory.SkeletalData.Cat.isFusion
TensorCategory.SkeletalData.Cat.pivotalEquiv
TensorCategory.SkeletalData.Cat.braided
```

## Checking a skeleton of a category

**Theorem.** Let $\mathcal C$ be semisimple with finitely many simple objects, let $X_i$ be
objects with scalar endomorphisms and $\operatorname{Hom}(X_i,X_j)=0$ for $i\neq j$, such that
every simple object is isomorphic to some $X_i$, and let $s_\mu$, $p_\mu$ be a fusion basis on the
$X_i$ normalized at the unit. Suppose its F-matrices are the F-matrices of skeletal data $D$.

1. The functor of the basis is a monoidal equivalence from the category of $D$ to $\mathcal C$.
2. If $\mathcal C$ is braided and the R-symbols of the basis are the R-symbols of $D$, the
   equivalence is braided.
3. If $\mathcal C$ is rigid, the data $D$ are rigid.
4. If $\mathcal C$ is pivotal, the P-symbols of its pivotal structure in this basis are
   $p_a=\varphi_a\dim X_a$. If the category of $D$ carries the pivotal structure with these
   P-symbols, the equivalence preserves left traces and is a
   [pivotal functor](Pivotal.md#Pivotal-functors).

The theorem is our own.

```lean-decl
TensorCategory.FusionBasis.functorBraided
TensorCategory.FusionBasis.isRigid_of_isNormalized
TensorCategory.FusionBasis.functor_isPivotalFunctor
```

*Idea of the proof.* Part 1 is the
[equivalence with the category of skeletal data](Skeletal.md#The-equivalence-with-the-category-of-skeletal-data),
and part 3 holds because the equivalence pulls back the duals of $\mathcal C$. For part 4, the
trace of an endomorphism $f$ is the sum of its diagonal entries $f_c[v,v]$ weighted by
$\dim X_c$, on both sides, and $\dim X_c=p_c/\varphi_c$ on both sides because the two bases have
the same F-matrices. So the equivalence preserves traces, in particular the dimensions of the
simple objects, which are nonzero, and the
[dimension criterion for pivotal functors](Pivotal.md#A-dimension-criterion-for-pivotal-functors)
applies.
