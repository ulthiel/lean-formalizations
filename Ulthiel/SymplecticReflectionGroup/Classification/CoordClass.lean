/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CoordR
public import Ulthiel.SymplecticReflectionGroup.Classification.CoordOcta

/-!
# Coordinate systems in rank 3 and 4

A coordinate system in `ℍ³` is, after a change of frame by a common unit, one of the systems `Q`
and `R`. A coordinate system in `ℍ⁴` is, after a diagonal change of frame by units, one of the
systems `S₂` and `S₃`. The proof normalizes the phase group to `{±1}`, `{±1, ±i}` or `Q₈` and
treats the cases separately.

For a primitive symplectic reflection group with two roots at angle `1/2`, the coordinates of the
roots of order 2 in a suitable orthonormal frame therefore form one of these four systems.

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

namespace SymplecticReflectionGroup

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup

/-- **Coordinate systems in `ℍ³`.** -/
theorem IsCoordSystem.eq_qSet_or_rSet {S : Set (Fin 3 → ℍ)} (hS : IsCoordSystem 3 S) :
    ∃ c : ℍ, normSq c = 1 ∧ (rmulSet S (fun _ => c) = qSet ∨ rmulSet S (fun _ => c) = rSet) := by
  obtain ⟨c, hc, hS', hP | hP | hP⟩ := hS.exists_normal le_rfl
  · exact (hS'.not_phC2 fun u => by rw [← hP]; rfl).elim
  · obtain ⟨c', hc', h⟩ := hS'.eq_qSet hP
    refine ⟨c' * c, by rw [map_mul, hc', hc, one_mul], Or.inl ?_⟩
    rw [← h, rmulSet_rmulSet]
  · obtain ⟨c', hc', h⟩ := hS'.eq_rSet hP
    refine ⟨c' * c, by rw [map_mul, hc', hc, one_mul], Or.inr ?_⟩
    rw [← h, rmulSet_rmulSet]

/-- **Coordinate systems in `ℍ⁴`.** -/
theorem IsCoordSystem.eq_s2Set_or_s3Set {S : Set (Fin 4 → ℍ)} (hS : IsCoordSystem 4 S) :
    ∃ d : Fin 4 → ℍ, (∀ i, normSq (d i) = 1) ∧ (rmulSet S d = s2Set ∨ rmulSet S d = s3Set) := by
  obtain ⟨c, hc, hS', hP | hP | hP⟩ := hS.exists_normal (by norm_num)
  · obtain ⟨c', hc', h⟩ := hS'.eq_s2Set hP
    refine ⟨fun _ => c' * c, fun _ => by rw [map_mul, hc', hc, one_mul], Or.inl ?_⟩
    rw [← h, rmulSet_rmulSet]
  · exact (hS'.false_of_phC4 hP).elim
  · obtain ⟨δ, hδ, h⟩ := hS'.eq_s3Set hP
    have hδn : normSq δ = 1 := by
      rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [normSq_def', qI, qJ, qK]
    refine ⟨fun i => (if i = 3 then δ else 1) * c, fun i => ?_, Or.inr ?_⟩
    · rw [map_mul, hc, mul_one]; split_ifs
      · exact hδn
      · simp
    · rw [← h, rmulSet_rmulSet]

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {k : ℕ} {f : Fin k → V}

theorem fcomb_rmul (d w : Fin k → ℍ) :
    fcomb J (fun i => J.qsmul (d i) (f i)) w = fcomb J f fun i => w i * d i := by
  simp only [fcomb, mul_qsmul]

/-- **Changing the frame by units.** Multiplying the vectors of an orthonormal spanning frame by
units `dᵢ` gives an orthonormal spanning frame, and the coordinates change by `w ↦ w d⁻¹`. -/
theorem frame_rmul (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
    (hspan : ∀ v, fproj J f v = v) {d : Fin k → ℍ} (hd : ∀ i, normSq (d i) = 1) (R : Set V) :
    (∀ i j, J.qinner (J.qsmul (d i) (f i)) (J.qsmul (d j) (f j)) = if i = j then 1 else 0) ∧
      (∀ v, fproj J (fun i => J.qsmul (d i) (f i)) v = v) ∧
      {w | fcomb J (fun i => J.qsmul (d i) (f i)) w ∈ R} = rmulSet {w | fcomb J f w ∈ R} d := by
  have hds : ∀ i, star (d i) * d i = 1 := fun i => by rw [star_mul_self, hd, Quaternion.coe_one]
  refine ⟨fun i j => ?_, fun v => ?_, ?_⟩
  · rw [qinner_qsmul_left, qinner_qsmul_right, hf]
    split_ifs with h
    · subst h; rw [mul_one, self_mul_star, hd, Quaternion.coe_one]
    · simp
  · rw [fproj, fcomb_rmul]
    simp only [qinner_qsmul_left, mul_assoc, hds, mul_one]
    exact hspan v
  · ext w; simp only [Set.mem_ofPred_eq, fcomb_rmul]; rfl

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- **The roots in coordinates.** If `G` acts primitively with `dim_ℂ V > 4` and two roots of
order 2 have angle `1/2`, then in a suitable orthonormal frame of three or four vectors the
coordinate vectors of the roots of order 2 form one of the systems `Q`, `R` (three vectors) or
`S₂`, `S₃` (four vectors). -/
theorem roots2_eq_coordSystem (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) :
    (∃ f : Fin 3 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧
      ({w | fcomb J f w ∈ roots2 J G} = qSet ∨ {w | fcomb J f w ∈ roots2 J G} = rSet)) ∨
    (∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J f v = v) ∧
      ({w | fcomb J f w ∈ roots2 J G} = s2Set ∨ {w | fcomb J f w ∈ roots2 J G} = s3Set)) := by
  obtain ⟨k, hk | hk, f, hf, hspan, hS⟩ := exists_isCoordSystem_of_half hG hprim hV ha hb hab
  · subst hk
    obtain ⟨c, hc, h⟩ := hS.eq_qSet_or_rSet
    obtain ⟨hf', hspan', heq⟩ := frame_rmul hf hspan (d := fun _ => c) (fun _ => hc) (roots2 J G)
    exact Or.inl ⟨_, hf', hspan', by rwa [heq]⟩
  · subst hk
    obtain ⟨d, hd, h⟩ := hS.eq_s2Set_or_s3Set
    obtain ⟨hf', hspan', heq⟩ := frame_rmul hf hspan hd (roots2 J G)
    exact Or.inr ⟨_, hf', hspan', by rwa [heq]⟩

end Frame

end SymplecticReflectionGroup
