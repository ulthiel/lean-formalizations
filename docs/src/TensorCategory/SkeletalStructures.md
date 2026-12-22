# Rigidity, pivotal structures and braidings

We use the notation of [Skeletal data](Skeletal.md).

## Rigidity

Skeletal data are *rigid* if every label $a$ has a dual label $a'$ with $N_{aa'}^1=N_{a'a}^1=1$
such that the entries of $F^{aa'a}_a$ and $F^{a'aa'}_{a'}$ at the left and right paths through the
unit label are nonzero. This is the condition behind the conjugate charges and the quantum dimension
$d_a=|[F^{a\bar aa}_a]_{11}|^{-1}$ of [bonderson2007nonabelian; p. 13, Eq. (2.11)](@cite).

**Theorem.**

1. A category $\mathcal C$ as in the theorem on split semisimple categories is rigid if and only if
   its skeletal data are rigid.
2. The category of skeletal data as in the theorem on the category of skeletal data is abelian and
   split semisimple, with simple unit, finitely many simple objects and finite-dimensional
   morphism spaces. It is rigid if and only if the data are rigid, and it is then a fusion
   category.

```lean-decl
TensorCategory.SkeletalData.IsRigid
TensorCategory.FusionBasis.IsNormalized.zigzag_eq
TensorCategory.FusionBasis.IsNormalized.isRigid
TensorCategory.nonempty_rigidCategory_iff
TensorCategory.exactPairingOfSum
TensorCategory.SkeletalData.Cat.rigidCategory
TensorCategory.SkeletalData.Cat.abelian
TensorCategory.SkeletalData.Cat.simple_simple
TensorCategory.SkeletalData.Cat.nonempty_rigidCategory_iff
TensorCategory.SkeletalData.Cat.isFusion
```

For a fusion basis normalized at the unit, the composite
$\rho_{X_a}(1\otimes p^{a'a}_1)\,\alpha\,(s^{aa'}_1\otimes1)\lambda_{X_a}^{-1}$, with the
identification $X_1\cong\mathbf 1$, is the entry of $F^{aa'a}_a$ at the unit labels times the
identity. If this entry is nonzero, dividing $s^{aa'}_1$ by it gives a coevaluation and an
evaluation that satisfy one zigzag identity. The other zigzag composite is a scalar, and the two
scalars agree because both give the same morphism after composing with the evaluation. For
rigid data this gives exact pairings of $X_a$ and $X_{a'}$. Conversely, an exact pairing of $X_a$ and
$X_{a'}\cong X_a^*$ makes
$\operatorname{Hom}(\mathbf 1,X_a\otimes X_{a'})$ and
$\operatorname{Hom}(X_{a'}\otimes X_a,\mathbf 1)$ one-dimensional,
spanned by the coevaluation and the evaluation. The entry of the F-matrix is then a product of two
nonzero scalars. The pairing of $X_{a'}$ and $X_a$ comes from $X_a\cong X_a^{**}$, which holds
because $\operatorname{Hom}(X_a\otimes X_a^*,\mathbf 1)\neq0$. This proves 1, and the same
argument applies to the category of skeletal data once it is known to be abelian with the
simple objects $\delta_c$.

For 2, sending $V$ to the family of vector spaces $K^{V_c}$ is an equivalence with the category of
$I$-indexed families of finite-dimensional vector spaces, so the category of skeletal data is
abelian. The object $\delta_c$ is simple: a nonzero monomorphism $f\colon Y\to\delta_c$ composed
with some inclusion $\delta_c\to Y$ of an index of $Y$ is a nonzero scalar, so $f$ is a split
epimorphism. Every object is the direct sum of copies of the $\delta_c$, one for each index, so
every simple object is isomorphic to some $\delta_c$. The duals of the objects of rigid data are
built from the pairings on the $\delta_c$ given by the F-matrices, and from direct sums of them.

## Pivotal structures

Let $B$ be a fusion basis normalized at the unit whose skeletal data are rigid, and let $a'$ be the
dual label of $a$. The spaces $\operatorname{Hom}(X_1,X_a\otimes X_{a'})$ and
$\operatorname{Hom}(X_{a'}\otimes X_a,X_1)$ are one-dimensional; their basis vectors carry the
index $1$. Write

```math
\varphi_a=F^{aa'a}_a[(1,1,1),(1,1,1)],\qquad \varphi'_a=F^{a'aa'}_{a'}[(1,1,1),(1,1,1)].
```

As in the previous section, the coevaluation $s^{aa'}_1/\varphi_a$ and the evaluation $p^{a'a}_1$
form an exact pairing of $X_a$ and $X_{a'}$, and $s^{a'a}_1/\varphi'_a$ and $p^{aa'}_1$ one of
$X_{a'}$ and $X_a$. The first pairing identifies $X_{a'}$ with $X_a^*$, the second $X_a$ with
$X_{a'}^*$, and together they give an isomorphism $\kappa_a\colon X_a\to X_a^{**}$. For a pivotal
structure $a_X\colon X\to X^{**}$ [EGNO; Definition 4.7.7](@cite), the *P-symbol* $p_a\in K$ is
defined by $a_{X_a}=p_a\kappa_a$. For labels $a,b,c$ and $\alpha,\beta\in\{1,\dots,N_{ab}^c\}$ let

```math
M^{ab}_c[\alpha,\beta]=\sum_{\mu,\kappa}F^{abc'}_1[(c,\alpha,1),(a',\mu,1)]\,
F^{bc'a}_1[(a',\mu,1),(b',\kappa,1)]\,F^{c'ab}_1[(b',\kappa,1),(c,\beta,1)],
```

the sum over $\mu\in\{1,\dots,N_{bc'}^{a'}\}$ and $\kappa\in\{1,\dots,N_{c'a}^{b'}\}$.

```result
source: fuchs2023tetrahedral
item: Lemma 3.7 (ii)
status: formalized with changes
lean: TensorCategory.FusionBasis.Fsum
lean: TensorCategory.FusionBasis.Fsum_sq

The double dual on $\operatorname{Hom}(X_c,X_a\otimes X_b)$ is an involution, up to a factor
given by entries of F-matrices.
```

```result
source: vercleyen2024low
item: Definition 2.2.1, Eq. (2.17)
sort: 2.2.1.17
status: formalized
lean: TensorCategory.FusionBasis.pSymbol_eq_vercleyen

The pivotal coefficients of a pivotal fusion category satisfy the pivotal equations.
```

```result
source: vercleyen2024low
item: Definition 2.2.1, Eqs. (2.15), (2.16)
sort: 2.2.1.15
status: formalized
lean: TensorCategory.FusionBasis.pSymbol_unit
lean: TensorCategory.FusionBasis.pSymbol_dualL

$p_1=1$ and $p_{a^*}=p_a^{-1}$.
```

```result
source: vercleyen2024low
item: Definition 2.2.1, Eq. (2.18)
sort: 2.2.1.18
status: formalized
lean: TensorCategory.FusionBasis.leftDim_eq

The quantum dimension $d_a=p_a/[F^{aa^*a}_a]_{11}$ is the dimension of $X_a$.
```

**Theorem.** Let $\mathcal C$ be rigid and $B$ as above.

1. The matrix $M^{ab}_c$ satisfies
   $\dfrac{\varphi_a\varphi_b\varphi'_c}{\varphi_c\varphi'_a\varphi'_b}\,(M^{ab}_c)^2=1$.
2. Let $\mathcal C$ be pivotal. Its P-symbols are nonzero and satisfy the *pivotal equations*
   ```math
   \frac{p_c}{p_ap_b}\,\delta_{\alpha\beta}=M^{ab}_c[\alpha,\beta]
   ```
   for all $a,b,c,\alpha,\beta$. Moreover $p_1=1$, $p_{a'}=p_a^{-1}$, and the dimension of $X_a$ is
   $p_a/\varphi_a$.
3. If every object of $\mathcal C$ is a finite direct sum of the $X_a$, taking P-symbols is a
   bijection from the pivotal structures on $\mathcal C$ to the families $(p_a)$ of nonzero
   elements of $K$ that satisfy the pivotal equations. This holds in particular for the category of
   rigid skeletal data.

```lean-decl
TensorCategory.kappa
TensorCategory.FusionBasis.phiL
TensorCategory.FusionBasis.phiR
TensorCategory.FusionBasis.Fsum
TensorCategory.FusionBasis.Fsum_sq
TensorCategory.FusionBasis.pSymbol
TensorCategory.FusionBasis.pSymbol_eq_vercleyen
TensorCategory.FusionBasis.pSymbol_unit
TensorCategory.FusionBasis.pSymbol_dualL
TensorCategory.FusionBasis.leftDim_eq
TensorCategory.FusionBasis.pivotalEquiv
TensorCategory.SkeletalData.Cat.pivotalEquiv
```

The double dual maps $\operatorname{Hom}(X_c,X_a\otimes X_b)$ to itself, after the identifications
by the $\kappa$. Bending the legs of a vertex $s^{ab}_c$ with the cups and caps of the basis
rotates it; three rotations bring it back, and the coefficients of the three rotations are the
F-entries in $M^{ab}_c$. The double dual therefore has the matrix
$\frac{\varphi_a\varphi_b\varphi'_c}{\varphi_c\varphi'_a\varphi'_b}M^{ab}_c$. Its square is the
identity: closing $p\,s$ for $s\colon X_c\to X_a\otimes X_b$ and $p\colon X_a\otimes X_b\to X_c$
on the left and on the right gives scalars, which can be computed by closing one tensor factor at a
time, and the closures are cyclic up to the double dual. This is the argument of
[fuchs2023tetrahedral; Lemma 3.7](@cite); it proves 1 and needs no pivotal structure. For 2,
naturality of $a$ and $a_{X\otimes Y}=a_X\otimes a_Y$ show that the double dual acts on
$\operatorname{Hom}(X_c,X_a\otimes X_b)$ as the scalar $\lambda=p_ap_b/p_c$. Its matrix is
therefore $\lambda$ times the identity, and 1 gives $M^{ab}_c=\lambda^{-1}$ times the identity,
which are the pivotal equations. Those at
$(1,1,1)$ and at $(a,a',1)$ have $M=1$ and give $p_1=1$ and $p_ap_{a'}=1$. The dimension is the
trace of $p_a\kappa_a$, computed with the pairing above. For 3, a family $(p_a)$ defines $p_a\kappa_a$
on $X_a$; this extends to all objects through their decompositions, naturally because
$\operatorname{Hom}(X_a,X_b)=0$ for $a\ne b$. Compatibility with the tensor product reduces to
vertices $X_c\to X_a\otimes X_b$, where it is the pivotal equation. A pivotal structure is
determined by its components on the $X_a$.

Vercleyen works over $\mathbb C$, requires $p_a\in U(1)$, and takes $p_1=1$ and $p_{a'}=p_a^{-1}$
as axioms; here they follow from the pivotal equations. He states the pivotal equations for the
diagonal entries $\alpha=\beta$. Part 2 shows that the off-diagonal entries of $M^{ab}_c$ vanish as
well, and part 3 uses the equations for all entries; without multiplicities there is no
difference. Fuchs and Grøsfjeld prove the analogue of 1 for their matrix (3.40), which is built
from entries of F-matrices and of their inverses; Lean checks it for $M^{ab}_c$.

```result
source: vercleyen2024low
item: Definition 2.2.1, sphericality
sort: 2.2.1.19
status: formalized
lean: TensorCategory.FusionBasis.isSpherical_iff
lean: TensorCategory.FusionBasis.isSpherical_iff_sq
lean: TensorCategory.SkeletalData.Cat.isSpherical_iff

A pivotal structure is spherical if and only if $d_a=d_{a^*}$ for all labels.
```

```result
source: vercleyen2024low
item: Eq. (2.19)
sort: 2.2.1.20
status: formalized
lean: TensorCategory.FusionBasis.pSymbol_rebase

A gauge transformation multiplies $p_a$ by $[G^{aa^*}_1]_{11}/[G^{a^*a}_1]_{11}$.
```

**Theorem.** Let $\mathcal C$ be pivotal, with every object a finite direct sum of the $X_a$, and
$B$ as above.

1. The pivotal structure is spherical, that is, $\dim X=\dim X^*$ for every object $X$
   [EGNO; Definition 4.7.14](@cite), if and only if $p_a/\varphi_a=p_{a'}/\varphi_{a'}$ for every
   label $a$, if and only if $p_a^2=\varphi_a/\varphi'_a$ for every label $a$.
2. Let $u$ be a gauge transformation such that the changed basis is again normalized at the unit.
   For the changed basis, the P-symbols of the same pivotal structure are
   $p_a\,u^{aa'}_1/u^{a'a}_1$.

```lean-decl
TensorCategory.FusionBasis.isSpherical_iff
TensorCategory.FusionBasis.isSpherical_iff_sq
TensorCategory.SkeletalData.Cat.isSpherical_iff
TensorCategory.FusionBasis.pSymbol_rebase
```

For 1, $X_a^*\cong X_{a'}$, and the dimension is additive over decompositions, so it suffices to
compare $\dim X_a=p_a/\varphi_a$ with $\dim X_{a'}=p_{a'}/\varphi_{a'}$. By part 2 of the previous
theorem and $\varphi_{a'}=\varphi'_a$, this is $p_a^2=\varphi_a/\varphi'_a$. For 2, $p_a/\varphi_a$
is the dimension of $X_a$ and does not depend on the basis, and the gauge transformation multiplies
$\varphi_a$ by $u^{aa'}_1/u^{a'a}_1$: the factors $u^{1a}_a$ and $u^{a1}_a$ agree, as in the proof
of the classification.

Vercleyen obtains Eq. (2.19) from the requirement that quantum dimensions are invariant under gauge
transformations; part 2 proves it.

## Braidings

Let skeletal data be given. *R-symbols* are matrices $R^{ab}_c\in K^{N_{ab}^c\times N_{ba}^c}$ for
$a,b,c\in I$. For a fusion basis of a braided category they are defined by

```math
\beta_{X_a,X_b}\,s^{ab}_{c,\mu}=\sum_\nu R^{ab}_c[\mu,\nu]\,s^{ba}_{c,\nu}
```

[bonderson2007nonabelian; Eq. (2.54)](@cite). The R-symbols satisfy the *hexagon equation* if

```math
\sum_{\kappa,\mu}R^{ca}_e[\alpha,\kappa]\,F^{acb}_d[(e,\kappa,\beta),(g,\mu,\gamma)]\,R^{cb}_g[\mu,\nu]
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)]\,R^{cf}_d[\delta,\psi]\,
F^{abc}_d[(f,\sigma,\psi),(g,\nu,\gamma)]
```

for all labels and indices for which both sides are defined. The R-symbols are *invertible* if all
$R^{ab}_c$ are, and they define a *braiding* if they are invertible and both $R$ and the reverse
R-symbols $\bar R^{ab}_c=(R^{ba}_c)^{-1}$ satisfy the hexagon equation
[bonderson2007nonabelian; Eqs. (2.57), (2.58)](@cite). A gauge transformation $u$ acts on the
R-symbols by $R^{ab}_c\mapsto(u^{ab}_c)^{\mathsf T}R^{ab}_c\,((u^{ba}_c)^{-1})^{\mathsf T}$.

```lean-decl
TensorCategory.SkeletalData.RSymbols
TensorCategory.SkeletalData.Hexagon
TensorCategory.SkeletalData.reverseR
TensorCategory.SkeletalData.IsBraiding
TensorCategory.gaugeR
TensorCategory.SkeletalData.BraidedGaugeEquivalent
```

```correction
source: bonderson2007nonabelian
item: Eqs. (2.57), (2.58)
status: formalized

The hexagon equation (2.57) is stated as
$\sum_{\lambda,\gamma}[R^{ca}_e]_{\alpha\lambda}F^{acb}_d[(e,\lambda,\beta),(g,\mu,\gamma)][R^{cb}_g]_{\gamma\nu}
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)][R^{cf}_d]_{\sigma\psi}
F^{abc}_d[(f,\delta,\psi),(g,\mu,\nu)]$. With the indexing of Eq. (2.6), $\gamma$ is then both a
vertex $a\otimes g\to d$ and a vertex $c\otimes b\to g$, $\sigma$ both $a\otimes b\to f$ and
$c\otimes f\to d$, $\delta$ both $c\otimes f\to d$ and $a\otimes b\to f$, and $\mu$ is
$c\otimes b\to g$ on the left and $b\otimes c\to g$ on the right. The correct equation is
$\sum_{\lambda,\mu}[R^{ca}_e]_{\alpha\lambda}F^{acb}_d[(e,\lambda,\beta),(g,\mu,\gamma)][R^{cb}_g]_{\mu\nu}
=\sum_{f,\sigma,\delta,\psi}F^{cab}_d[(e,\alpha,\beta),(f,\sigma,\delta)][R^{cf}_d]_{\delta\psi}
F^{abc}_d[(f,\sigma,\psi),(g,\nu,\gamma)]$, with $\lambda\colon a\otimes c\to e$,
$\mu\colon c\otimes b\to g$, $\nu\colon b\otimes c\to g$, $\gamma\colon a\otimes g\to d$,
$\sigma\colon a\otimes b\to f$, $\delta\colon c\otimes f\to d$ and $\psi\colon f\otimes c\to d$.
Eq. (2.58) has the same indices with $R$ replaced by the inverse matrices and needs the same
correction. These are the equations that the R-symbols of a fusion basis satisfy.
```

```result
source: bonderson2007nonabelian
item: Eqs. (2.57), (2.58)
status: formalized with correction
lean: TensorCategory.FusionBasis.Rmat
lean: TensorCategory.FusionBasis.Rmat_isBraiding

The F- and R-symbols of a braided fusion category satisfy the hexagon equations.
```

**Theorem.** Let $B$ be a fusion basis of a braided category.

1. The R-symbols of $B$ define a braiding of its skeletal data.
2. If $B'$ is a fusion basis on objects $Y_i\cong X_i$, then the F- and R-symbols of $B$ and $B'$
   differ by the same gauge transformation.

```lean-decl
TensorCategory.FusionBasis.Rmat
TensorCategory.FusionBasis.Rmat_isBraiding
TensorCategory.FusionBasis.Rmat_eq_gaugeR
TensorCategory.FusionBasis.braidedGaugeEquivalent_of_iso
TensorCategory.skeletalR
TensorCategory.skeletalR_isBraiding
```

The hexagon equation is the hexagon axiom of $\mathcal C$ applied to the left tree
$(s_\alpha\otimes1)s_\beta\colon X_d\to(X_c\otimes X_a)\otimes X_b$ and expanded in the right trees
of $X_a\otimes(X_b\otimes X_c)$. The inverse of $R^{ba}_c$ is the matrix of $\beta^{-1}_{X_b,X_a}$,
and the reverse R-symbols satisfy the hexagon equation because they are the R-symbols of the
reverse braiding $\beta'_{X,Y}=\beta_{Y,X}^{-1}$.

Conversely, let skeletal data as in the theorem on the category of skeletal data carry R-symbols
defining a braiding. The braiding $V\otimes W\to W\otimes V$ of their category maps the index
$(v,w,\mu)$ to $\sum_\nu R^{ab}_c[\mu,\nu]\,(w,v,\nu)$, for $v\in V_a$ and $w\in W_b$.

**Theorem.**

1. This is a braiding of the category of skeletal data.
2. If $\mathcal C$ is braided, the monoidal equivalence $\Phi$ of the previous section is braided
   for the braiding defined by the R-symbols of $\mathcal C$.

```lean-decl
TensorCategory.SkeletalData.Cat.brHom
TensorCategory.SkeletalData.Cat.braided
TensorCategory.skeletalFunctor_braided
TensorCategory.FusionBasis.μ_braiding
```

As for the pentagon axiom, the indices of the six bracketings in the hexagon axiom are brought into
a common normal form, in which the six morphisms are block matrices of F- and R-symbols; the two
sides of the axiom are then the two sides of the hexagon equation. The inverse braiding is given by
the reverse R-symbols, and the second hexagon axiom is the first one for the reverse R-symbols,
inverted. That $\Phi$ is braided is the definition of the R-symbols. For rigid data, the category
of skeletal data with this braiding is thus a braided fusion category.

Skeletal data with R-symbols $R$ on $I$ and $R'$ on $I'$ are *equivalent* if, for some bijection
$\sigma\colon I'\to I$, the same gauge transformation turns the data relabeled by $\sigma$ into
the second data and the R-symbols $R^{\sigma(a)\sigma(b)}_{\sigma(c)}$ into $R'$.

```result
source: bonderson2007nonabelian
item: Eq. (2.59)
status: formalized
lean: TensorCategory.SkeletalData.Cat.R_unit
lean: TensorCategory.skeletalR_unit

Braiding with the vacuum is trivial: $R^{1b}_b=R^{a1}_a=1$.
```

**Theorem.**

1. Every braiding of skeletal data as in the theorem on the category of skeletal data satisfies
   $R^{1b}_b=R^{a1}_a=1$.
2. If skeletal data with braidings $R$ and $R'$ are equivalent, then their braided categories are
   equivalent by a $K$-linear braided monoidal equivalence.
3. Two braided categories $\mathcal C$ and $\mathcal C'$ as in the theorem on split semisimple
   categories are equivalent by a $K$-linear braided monoidal equivalence if and only if their
   skeletal data and R-symbols are equivalent.

```lean-decl
TensorCategory.SkeletalData.relabelR
TensorCategory.SkeletalData.BraidedEquivalent
TensorCategory.SkeletalData.Cat.catBasis_Rmat
TensorCategory.SkeletalData.Cat.R_unit
TensorCategory.skeletalR_unit
TensorCategory.SkeletalData.Cat.exists_braided_equivalence
TensorCategory.FusionBasis.image_Rmat
TensorCategory.nonempty_braided_equivalence_iff
```

The R-symbols of the fusion basis on the objects $\delta_c$ are $R$. For a fusion basis
normalized at the unit, $s^{1b}_b$ and $s^{b1}_b$ are the unit constraints, and
$\beta_{\mathbf 1,X}$ composed with the left unit constraint is the right unit constraint; this
gives 1. Parts 2 and 3 are proved as in the previous section: a change of basis changes the
R-symbols by the gauge transformation, and a braided functor does not change them. The inverse of
a braided equivalence is braided.

