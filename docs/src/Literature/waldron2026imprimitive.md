# The quaternionic reflection groups with imprimitive complexifications

[waldron2026imprimitive](@citet) classifies the primitive quaternionic reflection groups whose
complexification is imprimitive. The formalization uses this classification, in coordinate-free
form, for the groups $E(H)$, see
[Primitive symplectic reflection groups](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers).

## Results

* **Lemma 2.1 (ii)** (partially formalized: two such reflections agree on W up to a scalar): Reflections interchanging W and JW have order 2 and are scalar multiples of each other on W.
  [Manual](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers), [`SymplecticReflectionGroup.exists_apply_eq_smul_apply`](@lean)
* **Theorem 2.1** (partially formalized: the groups of rank two, in coordinate-free form): Classification of the primitive groups with imprimitive complexification.
  [Manual](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers)), [`SymplecticReflectionGroup.classification_complexImprimitive`](@lean)
* **Lemma 2.4** (formalized): $E(H)$ is imprimitive exactly for $H=G_{12},G_{13},G_{22}$ among the groups of [cohen1980finite; Lemma 3.3](@cite).
  [Manual](../CohenPrimitive.md#The-groups-E(H))), [`SymplecticReflectionGroup.cohenE`](@lean), [`SymplecticReflectionGroup.IsCohenSwap.cohenE_cohenH`](@lean), [`SymplecticReflectionGroup.exists_det_sq_ne_one`](@lean)
* **(2.9)** (partially formalized: as an identity on $W$, for elements preserving $W$): For $s=\begin{pmatrix}0&j\\-j&0\end{pmatrix}$ and $g\in\operatorname{U}(\mathbb C^2)$, $sgs^{-1}=\det(g^*)g$.
  [Manual](../CohenPrimitive.md#Primitive-groups-that-are-imprimitive-over-the-complex-numbers), [`SymplecticReflectionGroup.apply_eq_det_smul`](@lean), [`SymplecticReflectionGroup.IsCohenSwap.conj_mem`](@lean)

