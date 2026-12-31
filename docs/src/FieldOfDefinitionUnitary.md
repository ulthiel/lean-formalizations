# Unitary models

A unitary reflection group is defined over its field of definition; see
[Reflection groups over their field of definition](FieldOfDefinition.md#Reflection-groups-over-their-field-of-definition).
The basis found there need not be orthonormal, and over a subfield $K$ of $\mathbb C$ a hermitian
form need not have an orthonormal basis [lehrer2009unitary; page 20](@cite). This subpage of
[Fields and rings of definition](FieldOfDefinition.md) describes the obstruction by the invariant
hermitian form: a finite group defined over $K$ has a positive definite invariant form with values
in $K$, generalizing [feit1974integral; Section 3](@cite); for an irreducible group this form is
unique up to a positive factor in $K$, generalizing [nebe1999root; Section 2](@cite); and the group
has a unitary model over $K$ exactly when a multiple of the form is isometric over $K$ to the
standard form. The example $G(3,3,2)$ shows that there need not be a smallest field with a unitary
model. The proofs and the example are our own.

## Setting

Let $V$ and $U(V)$ be as on the page [Fields and rings of definition](FieldOfDefinition.md#Setting),
let $G\le U(V)$ and let $K$ be a subfield of $\mathbb C$. A form on $V$ is given by its matrix $H$
in a basis $b$ of $V$; it is *invariant* under $G$ if $M^*HM=H$ for the matrix $M$ of every
element of $G$ in $b$.

**Definition.** The group $G$ has a *unitary model* over $K$ if some orthonormal basis of $V$
gives every element of $G$ a matrix with entries in $K$.

```lean-decl
ComplexReflectionGroup.HasUnitaryModel
```

## The invariant form

A basis in which $G$ has matrices over $K$ carries an invariant form with values in $K$.

**Theorem.** The field of definition of $G$ is closed under complex conjugation. Let $G$ be
finite and $b$ a basis of $V$ in which every element of $G$ has its matrix entries in a field $K$
closed under complex conjugation. Then there is a positive definite matrix $H$ with entries in $K$
that is invariant under the matrices of $G$ in $b$.

The second statement generalizes the existence statement of
[feit1974integral; Section 3](@cite), where $K$ is a number field. With
[lehrer2009unitary; Corollary 1.40](@cite), it gives such a form for every finite unitary
reflection group over its field of definition.

```lean-decl
ComplexReflectionGroup.star_mem_fieldOfDefinition
ComplexReflectionGroup.exists_posDef_invariant
ComplexReflectionGroup.exists_basis_posDef_invariant_mem_fieldOfDefinition
```

*Idea of the proof.* The trace of $g^{-1}$ is the complex conjugate of the trace of $g$. The form
$H=\sum_{g\in G}M_g^*M_g$ is invariant and positive definite.

## Uniqueness of the invariant form

**Theorem.** Let $G$ act irreducibly on $V$, and let $b$ be a basis of $V$. Every matrix
invariant under the matrices of $G$ in $b$ is a multiple of the Gram matrix of $b$. If $H$ and
$H'$ are positive definite invariant matrices with entries in $K$, then $H'=cH$ for a real number
$c>0$ in $K$.

The second statement generalizes the uniqueness statement of [nebe1999root; Section 2](@cite),
where $K$ is an abelian number field.

```lean-decl
ComplexReflectionGroup.exists_eq_smul_gram
ComplexReflectionGroup.exists_pos_mem_eq_smul_of_posDef
```

*Idea of the proof.* An invariant form defines an endomorphism commuting with $G$, which is a
scalar by Schur's lemma.

## Criterion for unitary models

**Theorem.** Let $G$ be finite and act irreducibly on $V$, let $b$ be a basis of $V$ in which every
element of $G$ has its matrix entries in $K$, and let $H$ be a positive definite matrix invariant
under these matrices. Then $G$ has a unitary model over $K$ if and only if $P^*HP=c\cdot1$ for an
invertible matrix $P$ with entries in $K$ and a real number $c>0$, that is, if and only if a
positive multiple of the form $H$ is isometric over $K$ to the standard form.

```lean-decl
ComplexReflectionGroup.hasUnitaryModel_iff
```

*Idea of the proof.* If $P$ exists, its columns, scaled by $c^{-1/2}$, form an orthonormal basis,
and the scalar $c^{-1/2}$ cancels in the matrices of $G$. Conversely, let $B$ be an orthonormal
basis in which $G$ has matrices over $K$. The average of $geg^{-1}$ over $G$, for a map $e$ whose
matrix from $B$ to $b$ has entries in $K$ and whose trace is nonzero, is a nonzero multiple $s$ of
the identity. So the vectors $sB_j$ have coordinates in $K$ with respect to $b$, and their Gram
matrix is a positive multiple of the identity.

## The group G(3,3,2)

The group $G(3,3,2)$ on $\mathbb C^2$ shows that the field of definition does not suffice for a
unitary model, and that the fields with a unitary model have no smallest element.

**Theorem.** The group $G(3,3,2)$ has field of definition $\mathbb Q$. It has no unitary model over
a field $K$ closed under complex conjugation in which $3$ is not of the form $z\bar z$; in
particular, it has none over $\mathbb Q$ or $\mathbb Q(i)$. It has unitary models over
$\mathbb Q(\sqrt{-3})$ and over $\mathbb Q(\sqrt3)$. Hence no field over which $G(3,3,2)$ has a
unitary model is contained in every such field.

```lean-decl
ComplexReflectionGroup.fieldOfDefinition_g332
ComplexReflectionGroup.not_hasUnitaryModel_g332
ComplexReflectionGroup.not_exists_least_hasUnitaryModel_g332
```

*Idea of the proof.* Let $s$ be the transposition of the coordinates and
$d=\operatorname{diag}(\omega,\omega^{-1})$ with $\omega=e^{2\pi i/3}$. In an orthonormal basis in
which $s$ and $d$ have matrices over $K$, take a basis vector $x$ with $sx\ne x$, and put
$v=sx-x$ and $w=dv$. The determinant $D$ of the coordinates of $v$ and $w$ satisfies
$D\bar D=\frac34\|v\|^4$, so $z=2D/\|v\|^2$ lies in $K$ and $z\bar z=3$. In $\mathbb Q(i)$,
$z\bar z$ is a sum of two rational squares, which $3$ is not. The standard basis is a unitary
model over $\mathbb Q(\sqrt{-3})$, and $\mathbb Q(\sqrt3)\cap\mathbb Q(\sqrt{-3})=\mathbb Q$.
