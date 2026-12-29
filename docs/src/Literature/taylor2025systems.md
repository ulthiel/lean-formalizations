# Systems of imprimitivity for rank two quaternionic reflection groups

[taylor2025systems](@citet) determines the rank two quaternionic reflection groups with more than
one system of imprimitivity and revises the imprimitive part of Cohen's list in Cohen's notation
$G(K,H,\varphi)$. The formalization classifies the groups with $K=D_m$ in Waldron's
parametrization instead, see
[Imprimitive symplectic reflection groups](../CohenImprimitive.md#Groups-of-rank-two-with-dicyclic-K),
and relates the two.

## Results

**Definition 4.13, Theorem 4.14.** The groups $G(D_m,C_\ell,\psi_r)$ under the conditions of Theorem 4.14 are Waldron's groups $G_m(a,b,n)$ of the list, and conversely.\
Status: Formalized\
Manual: [Imprimitive symplectic reflection groups › Groups of rank two with dicyclic K](../CohenImprimitive.md#Groups-of-rank-two-with-dicyclic-K)\
Lean: [`SymplecticReflectionGroup.taylorPairs`](@lean), [`SymplecticReflectionGroup.mem_taylorPairs_iff`](@lean), [`SymplecticReflectionGroup.taylor_params`](@lean), [`SymplecticReflectionGroup.exists_taylor_param`](@lean), [`SymplecticReflectionGroup.mem_taylorPairs_sub_iff`](@lean), [`SymplecticReflectionGroup.taylorPairs_twelve`](@lean)

**Theorem 7.3 (i).** The groups $G(T,\mathbf 1,\rho(\delta))$, $G(O,\mathbf 1,\rho(\delta))$ and $G(I,\mathbf 1,\rho(j))$ are conjugate to the complex reflection groups $G_{12}$, $G_{13}$ and $G_{22}$.\
Status: Partially formalized (only that $G(T,\mathbf 1,\rho(\delta))$ is complex)\
Manual: [Imprimitive symplectic reflection groups › The imprimitive groups of rank two](../CohenImprimitive.md#The-imprimitive-groups-of-rank-two)\
Lean: [`SymplecticReflectionGroup.isComplex_of_cohenT_one`](@lean)

**Theorem 7.7.** For odd $m$, the groups $G(D_m,C_2,\psi_1)$ and $G(D_{2m},1,\psi_{2m-1})$ are conjugate in $\operatorname{U}_2(\mathbb H)$.\
Status: Formalized\
Manual: [The Cohen classification › Non-conjugacy](../CohenClassification.md#Non-conjugacy)\
Lean: [`SymplecticReflectionGroup.conj_dicPairs_odd`](@lean)

**Theorem 7.9.** The primitive complex reflection groups $C_4\boxdot O$, $C_4\boxdot_2O$ and $C_4\boxdot I$ are, as quaternionic groups, conjugate to $G(O,C_2,1)$, $G(O,1,\beta)$ and $G(I,C_2,1)$.\
Status: Partially formalized (only that the three groups are imprimitive)\
Manual: [Primitive symplectic reflection groups › The groups E(H)](../CohenPrimitive.md#The-groups-E(H))\
Lean: [`SymplecticReflectionGroup.exists_det_sq_ne_one`](@lean)

**Table 5.** The revised list of the proper irreducible imprimitive quaternionic reflection groups of rank two.\
Status: Partially formalized (the rows with $K=D_m$ and $H$ cyclic, through Theorem 4.14)\
Manual: [Imprimitive symplectic reflection groups › Groups of rank two with dicyclic K](../CohenImprimitive.md#Groups-of-rank-two-with-dicyclic-K)\
Lean: [`SymplecticReflectionGroup.exists_taylor_param`](@lean), [`SymplecticReflectionGroup.taylorPairs_twelve`](@lean)

```comment
item: Theorem 4.14

Theorem 4.14 is not formalized in Taylor's form. For $K=D_m$ and $H=C_\ell$ with $2m=n\ell$,
Taylor's group $G(D_m,C_\ell,\psi_r)$ (Definition 4.13) is formalized with $k$ in place of
Taylor's $j$. Under the conditions of Theorem 4.14, $\gcd(r,n)=\gcd(\kappa,\nu)=1$ with
$\kappa=n/\gcd(n,r+1)$ and $\nu=n/\gcd(n,r-1)$, the formalization proves that this group is Waldron's group
$G_m(\kappa,\nu,n)$, indexed as on [The Cohen classification](../CohenClassification.md) by the
exponent of the generator of $H$, and that every group $G_m(a,b,n)$ of the list arises in this way;
replacing $r$ by $n-r$ exchanges $a$ and $b$. Together with the classification of the groups with
$K=D_m$ on [Imprimitive symplectic reflection groups](../CohenImprimitive.md#Groups-of-rank-two-with-dicyclic-K), this gives the classification of
Theorem 4.14 in Waldron's parameters.

Lean: [`SymplecticReflectionGroup.taylor_params`](@lean), [`SymplecticReflectionGroup.exists_taylor_param`](@lean), [`SymplecticReflectionGroup.mem_taylorPairs_iff`](@lean), [`SymplecticReflectionGroup.mem_taylorPairs_sub_iff`](@lean).
```

```comment
item: Table 5

The rows of Table 5 with $K=T,O,I$ are the groups of the list on
[The Cohen classification](../CohenClassification.md) with these $K$. The rows with $K=D_m$ and
$H$ cyclic are the groups $G_m(a,b,n)$ of the list, by Theorem 4.14.

Lean: [`SymplecticReflectionGroup.taylorPairs_twelve`](@lean).
```
