# Skeletal data

Let $K$ be a field and let $\mathcal C$ be a $K$-linear abelian monoidal category with bilinear
tensor product. A split semisimple such category with finitely many simple objects is described by
linear algebra [tambara1998tensor; Section 2](@cite): by the multiplicities of the simple objects
in tensor products of simple objects, and by the matrices of the associativity constraint in bases
of the morphism spaces between them. This page defines these data, extracts them from a category,
shows that they satisfy the pentagon equation and are unique up to a change of bases, builds a
monoidal category from such data, and shows that the category is monoidally equivalent to the
category built from its data. Two such categories are then monoidally equivalent if and only if
their data agree up to a renaming of the labels and a change of bases, and a category is rigid if
and only if its data satisfy a condition on the F-matrices; the category built from such data is
then a fusion category. The last two sections describe pivotal structures by P-symbols and
braidings by R-symbols. Twists and modular data are not treated.

## The data

Let $I$ be a finite set of labels with a unit label $1$, and let $N_{ab}^c\in\mathbb N$ for
$a,b,c\in I$. For $a,b,c,d\in I$, a *left path* is a triple $(e,\alpha,\beta)$ with $e\in I$,
$\alpha\in\{1,\dots,N_{ab}^e\}$ and $\beta\in\{1,\dots,N_{ec}^d\}$, and a *right path* is a triple
$(f,\mu,\nu)$ with $\mu\in\{1,\dots,N_{bc}^f\}$ and $\nu\in\{1,\dots,N_{af}^d\}$. *Skeletal data*
consist of the unit label, the numbers $N_{ab}^c$ and for all $a,b,c,d$ an F-matrix
$F^{abc}_d$ with rows indexed by left paths and columns indexed by right paths. We index them as
[bonderson2007nonabelian; Eq. (2.6)](@citet).

The data satisfy the *pentagon equation* if

```math
\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]\,F^{abl}_e[(f,\alpha,\delta),(k,\mu,\kappa)]
=\sum_{h,\psi,\sigma,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]\,
F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\kappa)]\,F^{bcd}_k[(h,\psi,\rho),(l,\nu,\mu)]
```

for all labels and indices for which both sides are defined. They are *normalized at the unit* if
$N_{1b}^c=N_{b1}^c=\delta_{bc}$ and $F^{abc}_d$ is the identity matrix whenever $a$, $b$ or $c$ is
the unit label [bonderson2007nonabelian; pp. 13, 15](@cite). A *gauge transformation* is a family of
invertible matrices $u^{ab}_c\in\mathrm{GL}_{N_{ab}^c}(K)$; it acts on the F-matrices by

```math
F^{abc}_d[(e,\alpha,\beta),(f,\mu,\nu)]\mapsto\sum_{\alpha',\beta',\mu',\nu'}
(u^{af}_d)^{-1}_{\nu\nu'}(u^{bc}_f)^{-1}_{\mu\mu'}\,(u^{ab}_e)_{\alpha'\alpha}(u^{ec}_d)_{\beta'\beta}\,
F^{abc}_d[(e,\alpha',\beta'),(f,\mu',\nu')].
```

Skeletal data that differ by a gauge transformation are *gauge equivalent*. A bijection
$\sigma\colon I'\to I$ turns skeletal data on $I$ into skeletal data on $I'$ with unit label
$\sigma^{-1}(1)$, multiplicities $N_{\sigma(a)\sigma(b)}^{\sigma(c)}$ and F-matrices
$F^{\sigma(a)\sigma(b)\sigma(c)}_{\sigma(d)}$. Skeletal data $D$ on $I$ and $D'$ on $I'$ are
*equivalent* if $D'$ is gauge equivalent to $D$ relabeled by some bijection $I'\to I$.

```lean-decl
TensorCategory.SkeletalData
TensorCategory.SkeletalData.Pentagon
TensorCategory.SkeletalData.FInvertible
TensorCategory.SkeletalData.UnitNormalized
TensorCategory.SkeletalData.gauge
TensorCategory.SkeletalData.GaugeEquivalent
TensorCategory.SkeletalData.relabel
TensorCategory.SkeletalData.Equivalent
```

```correction
source: bonderson2007nonabelian
item: Eq. (2.9)
status: formalized

The pentagon equation (2.9) is stated as
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\delta,\nu)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\sigma,\psi)]F^{ahd}_e[(g,\sigma,\gamma),(k,\lambda,\rho)]
F^{bcd}_k[(h,\psi,\rho),(l,\mu,\nu)]$. With the indexing of Eq. (2.6), $\delta$ is then both a
vertex $c\otimes d\to l$ and a vertex $f\otimes l\to e$, and similarly $\lambda$, $\mu$, $\nu$,
$\sigma$, $\psi$ and $\rho$ get two different types. The correct equation is
$\sum_\delta F^{fcd}_e[(g,\beta,\gamma),(l,\nu,\delta)]F^{abl}_e[(f,\alpha,\delta),(k,\lambda,\mu)]
=\sum_{h,\sigma,\psi,\rho}F^{abc}_g[(f,\alpha,\beta),(h,\psi,\sigma)]F^{ahd}_e[(g,\sigma,\gamma),(k,\rho,\mu)]
F^{bcd}_k[(h,\psi,\rho),(l,\nu,\lambda)]$, with $\nu\colon c\otimes d\to l$,
$\delta\colon f\otimes l\to e$, $\lambda\colon b\otimes l\to k$, $\mu\colon a\otimes k\to e$,
$\psi\colon b\otimes c\to h$, $\sigma\colon a\otimes h\to g$ and $\rho\colon h\otimes d\to k$.
It is the equation that the F-matrices of a fusion basis satisfy.
```

## Fusion bases

A *fusion basis* consists of objects $X_i$, $i\in I$, with $\operatorname{End}(X_i)=K$ and
$\operatorname{Hom}(X_i,X_j)=0$ for $i\ne j$, and of morphisms
$s^{ab}_{c,\mu}\colon X_c\to X_a\otimes X_b$ and $p^{ab}_{c,\mu}\colon X_a\otimes X_b\to X_c$ for
$\mu=1,\dots,N_{ab}^c$ with $p_\nu s_\mu=\delta_{\mu\nu}$ and
$\sum_{c,\mu}s^{ab}_{c,\mu}p^{ab}_{c,\mu}=1_{X_a\otimes X_b}$ [tambara1998tensor; Section 2](@cite).
Then $N_{ab}^c=\dim\operatorname{Hom}(X_c,X_a\otimes X_b)$. The left paths give the morphisms
$(s_\alpha\otimes1)s_\beta\colon X_d\to(X_a\otimes X_b)\otimes X_c$ and the right paths the morphisms
$(1\otimes s_\mu)s_\nu\colon X_d\to X_a\otimes(X_b\otimes X_c)$, and the F-matrix is defined by

```math
\alpha_{X_a,X_b,X_c}(s_\alpha\otimes1)s_\beta
=\sum_{f,\mu,\nu}F^{abc}_d[(e,\alpha,\beta),(f,\mu,\nu)]\,(1\otimes s_\mu)s_\nu.
```

**Theorem.** Let $B$ be a fusion basis.

1. The F-matrices of $B$ satisfy the pentagon equation and are invertible.
2. If $B'$ is a fusion basis on objects $Y_i\cong X_i$, then the F-matrices of $B$ and $B'$ differ
   by a gauge transformation. Conversely, every gauge transformation of the F-matrices of $B$ is
   realized by a change of the morphisms $s_\mu$, $p_\mu$.
3. Let $\varepsilon\colon X_1\to\mathbf 1$ be an isomorphism. Rescaling the $s_\mu$ and $p_\mu$
   gives a fusion basis with $s^{1b}_b=(\varepsilon^{-1}\otimes1)\lambda_{X_b}^{-1}$ and
   $s^{a1}_a=(1\otimes\varepsilon^{-1})\rho_{X_a}^{-1}$, and the F-matrices of such a basis are
   normalized at the unit.

```lean-decl
TensorCategory.FusionBasis
TensorCategory.FusionBasis.Fmat
TensorCategory.FusionBasis.N_eq_finrank
TensorCategory.FusionBasis.data_pentagon
TensorCategory.FusionBasis.data_FInvertible
TensorCategory.FusionBasis.Fmat_eq_gaugeF
TensorCategory.FusionBasis.gaugeEquivalent_of_iso
TensorCategory.FusionBasis.data_gauge
TensorCategory.FusionBasis.normalize_isNormalized
TensorCategory.FusionBasis.IsNormalized.data_unitNormalized
```

The pentagon equation is the pentagon axiom of $\mathcal C$ applied to the morphism
$((s_\alpha\otimes1)s_\beta\otimes1)s_\gamma$ and expanded in the basis
$(1\otimes(1\otimes s_\nu)s_\mu)s_\kappa$: the two sides of the axiom give the two sides of the
equation, after inserting $\sum s_\mu p_\mu=1$ between the associativity constraints and removing
the terms that factor through $\operatorname{Hom}(X_i,X_j)=0$. The inverse of $F^{abc}_d$ is the
matrix of $\alpha^{-1}$ in the same bases. For 2, the matrix $u^{ab}_c$ with entries
$p'_\nu s_\mu$ changes one basis into the other. For 3, $\operatorname{Hom}(X_b,X_1\otimes X_b)$
is one-dimensional, so $s^{1b}_b$ is a nonzero multiple of the unit constraint; the F-matrices with
a unit index reduce to the triangle axiom.

```result
source: bonderson2007nonabelian
item: Eq. (2.9)
status: formalized with correction

The F-matrices of a fusion basis satisfy the pentagon equation.
```

```result
source: bonderson2007nonabelian
item: p. 15, footnote 2
status: formalized

The F-matrices can be made trivial whenever one of $a$, $b$, $c$ is the unit by a gauge choice.
```

## Split semisimple categories

**Theorem.** Let $\mathcal C$ be split semisimple with simple unit and finitely many isomorphism
classes of simple objects. Representatives $X_i$ of these classes, with $X_1\cong\mathbf 1$, carry a
fusion basis normalized at the unit. Its skeletal data satisfy the pentagon equation, have
invertible F-matrices and are normalized at the unit, and up to gauge transformations they do not
depend on the choices.

```lean-decl
TensorCategory.FusionBasis.ofSimpleClasses
TensorCategory.skeletalData
TensorCategory.skeletalData_spec
```

The morphisms $s_\mu$ and $p_\mu$ are the inclusions and projections of a decomposition of
$X_a\otimes X_b$ into simple objects. Rigidity is not needed.

## The category of skeletal data

Let the skeletal data satisfy the pentagon equation, have invertible F-matrices and be normalized
at the unit. Their category has as objects the families $V=(V_c)_{c\in I}$ of finite sets; $V$
stands for $\bigoplus_cK^{V_c}\otimes X_c$. A morphism $V\to W$ is a family of matrices
$f_c\in K^{W_c\times V_c}$, and composition is the product of matrices. The tensor product is

```math
(V\otimes W)_c=\coprod_{a,b\in I}V_a\times W_b\times\{1,\dots,N_{ab}^c\},
```

and $(f\otimes g)_c$ is block diagonal with the blocks $f_a\otimes g_b\otimes1$. The indices of
$(U\otimes V)\otimes W$ at $d$ are the tuples of labels $a,b,c$, elements of $U_a\times V_b\times W_c$
and a left path, those of $U\otimes(V\otimes W)$ the same with a right path. In these indices the
associativity constraint has the matrix $1\otimes(F^{abc}_d)^{\mathsf T}$, that is, it maps the left
path $u$ to $\sum_vF^{abc}_d[u,v]\,v$. The unit object has one index at the unit label, and the
unit constraints are the identifications of the indices given by $N_{1b}^c=N_{b1}^c=\delta_{bc}$.

**Theorem.** This is a $K$-linear monoidal category with bilinear tensor product.

```lean-decl
TensorCategory.SkeletalData.IsMonoidal
TensorCategory.SkeletalData.Cat
TensorCategory.SkeletalData.Cat.tensorObj
TensorCategory.SkeletalData.Cat.assocMat
TensorCategory.SkeletalData.Cat.instMonoidalCategory
TensorCategory.SkeletalData.Cat.instMonoidalLinear
```

The axioms are identities of matrices. Functoriality of the tensor product is that of Kronecker
products. For the pentagon axiom, the indices of the five bracketings of $W\otimes X\otimes Y\otimes Z$
are brought into a common normal form: labels $a,b,c,d$, elements of
$W_a\times X_b\times Y_c\times Z_d$, and a path through a tree with four leaves. In this form the
five morphisms of the axiom are $1\otimes M_i$ with matrices $M_i$ made from F-matrices, and the
entries of $M_3M_2M_1$ and $M_5M_4$ are the two sides of the pentagon equation. The triangle axiom
holds because $F^{a1c}_d$ is trivial.

## The equivalence

Let $\mathcal C$ be as in the theorem on split semisimple categories, and let $D$ be the skeletal
data of the fusion basis normalized at the unit. The functor $\Phi$ from the category of $D$ to
$\mathcal C$ sends $V$ to the biproduct $\bigoplus_c X_c^{\oplus V_c}$ and a family of matrices to
the morphism with these entries. The tensor structure
$\Phi(V)\otimes\Phi(W)\to\Phi(V\otimes W)$ maps the summand $X_a\otimes X_b$ indexed by
$(v,w)\in V_a\times W_b$ to the summands $X_c$ indexed by $(v,w,\mu)$ by the projections $p_\mu$;
its inverse is given by the inclusions $s_\mu$.

**Theorem.** $\Phi$ is a $K$-linear monoidal equivalence.

```lean-decl
TensorCategory.skeletalFunctor
TensorCategory.skeletalFunctor_monoidal
TensorCategory.skeletalFunctor_linear
TensorCategory.skeletalFunctor_isEquivalence
TensorCategory.skeletalEquivalence
```

$\Phi$ is fully faithful because $\operatorname{End}(X_c)=K$ and $\operatorname{Hom}(X_c,X_d)=0$
for $c\neq d$, and essentially surjective because every object is a finite direct sum of the
$X_c$. A morphism out of $(X_a\otimes X_b)\otimes X_c$ is determined by its composites with the
left trees $X_d\to(X_a\otimes X_b)\otimes X_c$. On these, both sides of the coherence of the tensor
structure with the associativity constraints reduce to the coefficients of the associativity
constraint in the right trees, which are the entries of the F-matrices. The coherence with the unit constraints is the normalization at the
unit. More generally, the functor and its monoidal structure exist for every fusion basis
normalized at the unit. The functor is fully faithful, and it is an equivalence if every simple
object of $\mathcal C$ is isomorphic to some $X_i$: a decomposition of an object into simple
objects becomes one into the $X_i$.

```lean-decl
TensorCategory.FusionBasis.functor
TensorCategory.FusionBasis.coreMonoidal
TensorCategory.FusionBasis.fullyFaithful
TensorCategory.FusionBasis.functor_isEquivalence
```

```result
source: tambara1998tensor
item: Section 2
status: formalized with changes

A split semisimple tensor category gives triangular spaces with tetrahedral transformations
satisfying the pentagon equation; such data define a monoidal category, and the category is
monoidally equivalent to the one built from its data.
```

Tambara and Yamagami work with the spaces $\operatorname{Hom}(X_a\otimes X_b,X_c)$ and the linear
maps between them induced by the associativity constraint, without choosing bases, and they also
record the unit constraints. Here the unit constraints are fixed by the normalization at the unit.
The objects of their category are families of finite-dimensional vector spaces
[tambara1998tensor; pp. 696–697](@cite); here they are families of finite sets, that is, of vector
spaces with a basis.

## Classification

**Theorem.**

1. If skeletal data $D$ and $D'$ as in the theorem on the category of skeletal data are equivalent,
   then their categories are equivalent by a $K$-linear monoidal equivalence.
2. Two categories $\mathcal C$ and $\mathcal C'$ as in the theorem on split semisimple categories
   are equivalent by a $K$-linear monoidal equivalence if and only if their skeletal data are
   equivalent.

```lean-decl
TensorCategory.SkeletalData.Cat.catBasis
TensorCategory.SkeletalData.Cat.catBasis_data
TensorCategory.SkeletalData.Cat.exists_monoidal_equivalence
TensorCategory.FusionBasis.image
TensorCategory.FusionBasis.image_Fmat
TensorCategory.nonempty_monoidal_equivalence_iff
```

For 1, let $\delta_c$ be the object of the category of $D$ with one index at $c$ and none
elsewhere. The indices of $\delta_a\otimes\delta_b$ at $c$ are the $\mu=1,\dots,N_{ab}^c$, and
picking them gives a fusion basis on the $\delta_c$ whose skeletal data are $D$; it is normalized
at the unit. Relabel this basis and change it by the gauge transformation $u$ that turns the
relabeled data into $D'$. The new basis is again normalized at the unit, after rescaling
$\varepsilon$: since $D$ and $D'$ are both normalized at the unit, the entries $F^{11b}_b$ and
$F^{a11}_a$ show that $u^{1b}_b$ and $u^{a1}_a$ are all equal to the scalar $u^{11}_1$. The functor
of the previous section for this basis is a monoidal equivalence from the category of $D'$ to that
of $D$; it is essentially surjective because every object is a direct sum of the $\delta_c$.

For 2, a fully faithful $K$-linear monoidal functor $G$ maps a fusion basis on objects $X_i$ to a
fusion basis on the $G(X_i)$ with the same F-matrices. If $G\colon\mathcal C\to\mathcal C'$ is
an equivalence, it induces a bijection between the classes of simple objects, and the images of
the representatives of $\mathcal C$ are isomorphic to the representatives of $\mathcal C'$. The
skeletal data are therefore equivalent by part 2 of the theorem on fusion bases. The converse is 1
combined with the equivalence $\Phi$.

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

```result
source: vercleyen2024low
item: Definition 2.2.1, Eq. (2.17)
sort: 2.2.1.17
status: formalized

The pivotal coefficients of a pivotal fusion category satisfy the pivotal equations.
```

```result
source: vercleyen2024low
item: Definition 2.2.1, Eqs. (2.15), (2.16)
sort: 2.2.1.15
status: formalized

$p_1=1$ and $p_{a^*}=p_a^{-1}$.
```

```result
source: vercleyen2024low
item: Definition 2.2.1, Eq. (2.18)
sort: 2.2.1.18
status: formalized

The quantum dimension $d_a=p_a/[F^{aa^*a}_a]_{11}$ is the dimension of $X_a$.
```

```result
source: fuchs2023tetrahedral
item: Lemma 3.7 (ii)
status: formalized with changes

The double dual on $\operatorname{Hom}(X_c,X_a\otimes X_b)$ is an involution, up to a factor
given by entries of F-matrices.
```

Vercleyen works over $\mathbb C$, requires $p_a\in U(1)$, and takes $p_1=1$ and $p_{a'}=p_a^{-1}$
as axioms; here they follow from the pivotal equations. He states the pivotal equations for the
diagonal entries $\alpha=\beta$. Part 2 shows that the off-diagonal entries of $M^{ab}_c$ vanish as
well, and part 3 uses the equations for all entries; without multiplicities there is no
difference. Fuchs and Grøsfjeld prove the analogue of 1 for their matrix (3.40), which is built
from entries of F-matrices and of their inverses; Lean checks it for $M^{ab}_c$.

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

```result
source: vercleyen2024low
item: Definition 2.2.1, sphericality
sort: 2.2.1.19
status: formalized

A pivotal structure is spherical if and only if $d_a=d_{a^*}$ for all labels.
```

```result
source: vercleyen2024low
item: Eq. (2.19)
sort: 2.2.1.20
status: formalized

A gauge transformation multiplies $p_a$ by $[G^{aa^*}_1]_{11}/[G^{a^*a}_1]_{11}$.
```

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

```result
source: bonderson2007nonabelian
item: Eqs. (2.57), (2.58)
status: formalized with correction

The F- and R-symbols of a braided fusion category satisfy the hexagon equations.
```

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

```result
source: bonderson2007nonabelian
item: Eq. (2.59)
status: formalized

Braiding with the vacuum is trivial: $R^{1b}_b=R^{a1}_a=1$.
```

## Checking skeletal data

The theorems above give two checks by finite computations; TensorCategories.jl implements them as
`certify`.

**Skeletal data.** If skeletal data satisfy the pentagon equation, have invertible F-matrices, are
normalized at the unit and are rigid, their category is a fusion category. Nonzero P-symbols that
satisfy the pivotal equations for all entries are those of exactly one pivotal structure, and
R-symbols defining a braiding give a braiding.

**A skeleton of a category.** Let $\mathcal C$ be semisimple with finitely many simple objects, let
$X_i$ be objects with scalar endomorphisms and $\operatorname{Hom}(X_i,X_j)=0$ for $i\neq j$, such
that every simple object is isomorphic to some $X_i$, and let $s_\mu$, $p_\mu$ be a fusion basis on
the $X_i$ normalized at the unit. If its F-matrices are the F-matrices of skeletal data $D$, the
functor of the basis is a monoidal equivalence from the category of $D$ to $\mathcal C$. If
$\mathcal C$ is braided and the R-matrices of the basis are the R-symbols of $D$, the equivalence is
braided. If $\mathcal C$ is rigid, the data $D$ are rigid, because the equivalence pulls back
the duals of $\mathcal C$. If $\mathcal C$ is moreover pivotal, the P-symbols of its pivotal
structure in this basis are $p_a=\varphi_a\dim X_a$. If the category of $D$ carries the pivotal structure with these
P-symbols, the equivalence is a pivotal functor (see [Pivotal functors](@ref)); in particular it
preserves left traces.

The trace of an endomorphism $f$ is the sum of its diagonal entries $f_c[v,v]$ weighted by
$\dim X_c$, on both sides, and $\dim X_c=p_c/\varphi_c$ on both sides because the two bases have the
same F-matrices. So the equivalence preserves traces, in particular the dimensions of the simple
objects, which are nonzero. The dimension criterion for pivotal functors applies.

```lean-decl
TensorCategory.SkeletalData.IsMonoidal
TensorCategory.SkeletalData.IsRigid
TensorCategory.SkeletalData.Cat.isFusion
TensorCategory.SkeletalData.Cat.pivotalEquiv
TensorCategory.SkeletalData.Cat.braided
TensorCategory.FusionBasis.functor_isEquivalence
TensorCategory.FusionBasis.monoidal
TensorCategory.FusionBasis.functorBraided
TensorCategory.FusionBasis.isRigid_of_isNormalized
TensorCategory.FusionBasis.leftDim_eq
TensorCategory.FusionBasis.leftTrace_functor_map
TensorCategory.FusionBasis.functor_isPivotalFunctor
```
