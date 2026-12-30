# The quaternionic reflection groups with imprimitive complexifications

[waldron2026imprimitive](@citet) classifies the primitive quaternionic reflection groups whose
complexification is imprimitive. The formalization uses this classification, in coordinate-free
form, for the groups $E(H)$, see
[Primitive symplectic reflection groups](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers).

## Results

**Lemma 2.1 (ii).** Reflections interchanging W and JW have order 2 and are scalar multiples of each other on W.\
Status: Partially formalized (two such reflections agree on W up to a scalar)\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.exists_apply_eq_smul_apply`](@lean)

**Equation (2.9).** For $s=\begin{pmatrix}0&j\\-j&0\end{pmatrix}$ and $g\in\operatorname{U}(\mathbb C^2)$, $sgs^{-1}=\det(g^*)g$.\
Status: Partially formalized (as an identity on $W$, for elements preserving $W$)\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.apply_eq_det_smul`](@lean), [`SymplecticReflectionGroup.IsCohenSwap.conj_mem`](@lean)

**Lemma 2.4.** $E(H)$ is imprimitive exactly for $H=G_{12},G_{13},G_{22}$ among the groups of [cohen1980finite; Lemma 3.3](@cite).\
Status: Formalized\
Manual: [Primitive symplectic reflection groups › The groups E(H)](../CohenPrimitive.md#The-groups-E(H))\
Lean: [`SymplecticReflectionGroup.cohenE`](@lean), [`SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH`](@lean), [`SymplecticReflectionGroup.exists_det_sq_ne_one`](@lean)

**Theorem 2.1.** Classification of the primitive groups with imprimitive complexification.\
Status: Partially formalized (the groups of rank two, in coordinate-free form)\
Manual: [Primitive symplectic reflection groups › Primitive groups that are imprimitive over the complex numbers](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)\
Lean: [`SymplecticReflectionGroup.classification_complexImprimitive`](@lean)
