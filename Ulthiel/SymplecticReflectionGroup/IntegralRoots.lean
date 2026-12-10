module

public import Ulthiel.SymplecticReflectionGroup.TSystemGroup

/-!
# Groups from integral root systems

Let `O` be a subring of `ℍ` with only finitely many elements of norm at most `4`, for example the
Hurwitz quaternions. Let `B` be a set of unit vectors in `ℍᵏ` containing the coordinate vectors
such that `2 ⟨c, a⟩ ∈ O` for all `a, c ∈ B`. The vectors `y` of norm `1` with `2 ⟨b, y⟩ ∈ O` for
all `b ∈ B` form a finite set that spans `ℍᵏ` and that the reflections in the vectors of `B` map
into itself. Transported to `V` by an orthonormal frame, the reflections in the unit multiples of
the vectors of `B` therefore generate a symplectic reflection group
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_of_integral`). This replaces the
verification that a system of roots is closed under its reflections by the integrality of finitely
many inner products.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure Submodule
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {k : ℕ}

/-! ### Coordinates -/

theorem cinner_self_eq_coe (y : Fin k → ℍ) : cinner y y = ((∑ i, normSq (y i) : ℝ) : ℍ) := by
  simp only [cinner, Quaternion.self_mul_star]
  rw [← Quaternion.algebraMap_def, map_sum]

theorem sum_normSq_crefl {a : Fin k → ℍ} (ha : ∑ i, normSq (a i) = 1) (y : Fin k → ℍ) :
    ∑ i, normSq (crefl a y i) = ∑ i, normSq (y i) := by
  have h := cinner_crefl_crefl ha y y
  rw [cinner_self_eq_coe, cinner_self_eq_coe] at h
  exact Quaternion.coe_injective h

theorem two_cinner_crefl (a b c : Fin k → ℍ) :
    2 * cinner c (crefl a b) = 2 * cinner c b - (2 * cinner a b) * (2 * cinner c a) := by
  rw [cinner_crefl_right]; noncomm_ring

/-- The integral vectors of norm one with respect to `O` and `B`. -/
def intUnits (O : Subring ℍ) (B : Set (Fin k → ℍ)) : Set (Fin k → ℍ) :=
  {y | ∑ i, normSq (y i) = 1 ∧ ∀ b ∈ B, 2 * cinner b y ∈ O}

variable {O : Subring ℍ} {B : Set (Fin k → ℍ)}

theorem finite_intUnits (hO : {q : ℍ | q ∈ O ∧ normSq q ≤ 4}.Finite) (hB : ∀ i, cbasis i ∈ B) :
    (intUnits O B).Finite := by
  have hpi := Set.Finite.pi (t := fun _ : Fin k => {q : ℍ | q ∈ O ∧ normSq q ≤ 4}) fun _ => hO
  refine (hpi.preimage (f := fun y i => 2 * y i) ?_).subset ?_
  · intro y _ z _ h
    funext i
    have := congrFun h i
    have h2 : (2 : ℍ) ≠ 0 := by
      rw [two_eq_coe]; exact fun h => absurd (Quaternion.coe_injective h) (by norm_num)
    exact mul_left_cancel₀ h2 this
  · rintro y ⟨hy1, hyB⟩
    refine fun i _ => ⟨?_, ?_⟩
    · have := hyB _ (hB i); rwa [cinner_cbasis] at this
    · have hle : normSq (y i) ≤ 1 := le_of_le_of_eq (Finset.single_le_sum
        (f := fun i => normSq (y i)) (fun i _ => normSq_nonneg) (Finset.mem_univ i)) hy1
      simp only [map_mul]
      have : normSq (2 : ℍ) = 4 := by rw [two_eq_coe, normSq_coe]; norm_num
      rw [this]; linarith

theorem crefl_mem_intUnits (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O) {a : Fin k → ℍ}
    (haB : a ∈ B) (ha : ∑ i, normSq (a i) = 1) {y : Fin k → ℍ} (hy : y ∈ intUnits O B) :
    crefl a y ∈ intUnits O B := by
  refine ⟨by rw [sum_normSq_crefl ha]; exact hy.1, fun c hc => ?_⟩
  rw [two_cinner_crefl]
  exact O.sub_mem (hy.2 c hc) (O.mul_mem (hy.2 a haB) (hBO a haB c hc))

/-! ### Transport to `V` -/

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {f : Fin k → V}

theorem qrefl_fcomb (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
    (a b : Fin k → ℍ) : qrefl J (fcomb J f a) (fcomb J f b) = fcomb J f (crefl a b) := by
  show _ = fcomb J f (fun i => b i - 2 * cinner a b * a i)
  rw [fcomb_sub, ← qsmul_fcomb, ← qinner_fcomb_fcomb hf]
  rfl

theorem span_fcomb_eq_top (hspan : ∀ v, fproj J f v = v) {Y : Set (Fin k → ℍ)} {p : ℍ}
    (hp : QuaternionicStructure.snd p ≠ 0) (hY : ∀ i, cbasis i ∈ Y)
    (hYJ : ∀ i, (fun j => p * cbasis i j) ∈ Y) :
    span ℂ (fcomb J f '' Y) = ⊤ := by
  have hfμ : ∀ μ, f μ ∈ span ℂ (fcomb J f '' Y) := fun μ =>
    Submodule.subset_span ⟨cbasis μ, hY μ, fcomb_cbasis μ⟩
  have hJμ : ∀ μ, J (f μ) ∈ span ℂ (fcomb J f '' Y) := fun μ => by
    have h1 : J.qsmul p (f μ) ∈ span ℂ (fcomb J f '' Y) := by
      refine Submodule.subset_span ⟨_, hYJ μ, ?_⟩
      rw [← qsmul_fcomb, fcomb_cbasis]
    rw [qsmul_def] at h1
    have h2 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (QuaternionicStructure.fst p) (hfμ μ))
    rw [add_sub_cancel_left] at h2
    have h3 := Submodule.smul_mem _ (QuaternionicStructure.snd p)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at h3
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← hspan v, fproj, fcomb]
  refine Submodule.sum_mem _ fun μ _ => ?_
  rw [qsmul_def]
  exact add_mem (smul_mem _ _ (hfμ μ)) (smul_mem _ _ (hJμ μ))

variable [FiniteDimensional ℂ V]

/-- **Groups from integral roots.** Let `O` be a subring of `ℍ` containing a unit `p ∉ ℂ` with only
finitely many elements of norm at most `4`, and let `B` be a set of unit vectors containing the
coordinate vectors with `2 ⟨c, a⟩ ∈ O` for all `a, c ∈ B`. Let `X` be a set of vectors each of
which has a unit multiple in `B`, and `f` an orthonormal frame spanning `V`. Then the reflections
in the vectors with coordinates in `X` generate a symplectic reflection group, and these vectors
are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_of_integral
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    (hO : {q : ℍ | q ∈ O ∧ normSq q ≤ 4}.Finite) {p : ℍ} (hpO : p ∈ O)
    (hp : QuaternionicStructure.snd p ≠ 0) (hp1 : normSq p = 1)
    (hB : ∀ i, cbasis i ∈ B) (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O) {X : Set (Fin k → ℍ)}
    (hX : ∀ w ∈ X, ∃ q : ℍ, normSq q = 1 ∧ (fun i => q * w i) ∈ B) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' X)) ∧
      fcomb J f '' X ⊆ roots2 J (reflClosure J (fcomb J f '' X)) := by
  have hBY : ∀ b ∈ B, b ∈ intUnits O B := fun b hb => ⟨hBnorm b hb, fun c hc => hBO b hb c hc⟩
  refine isSymplecticReflectionGroup_reflClosure_of_mapsTo (Y := fcomb J f '' intUnits O B) ?_
    ((finite_intUnits hO hB).image _) (span_fcomb_eq_top hspan hp (fun i => hBY _ (hB i)) ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq, hqw⟩ := hX w hw
    have h1 : ‖J.qsmul q (fcomb J f w)‖ = 1 := by
      rw [qsmul_fcomb]
      have := norm_fcomb_sq hf (fun i => q * w i)
      rw [hBnorm _ hqw] at this
      nlinarith [norm_nonneg (fcomb J f fun i => q * w i)]
    have hq1 : ‖q‖ = 1 := by
      rw [normSq_eq_norm_mul_self] at hq; nlinarith [norm_nonneg q]
    rwa [norm_qsmul, hq1, one_mul] at h1
  · intro i
    refine ⟨?_, fun c hc => ?_⟩
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hBnorm _ (hB i))
      show normSq (p * cbasis i j) = _
      rw [map_mul, hp1, one_mul]
    · rw [show cinner c (fun j => p * cbasis i j) = p * cinner c (cbasis i) by
          simp only [cinner, Finset.mul_sum, mul_assoc], ← mul_assoc,
        (Commute.ofNat_right p 2).eq.symm, mul_assoc]
      exact O.mul_mem hpO (hBO _ (hB i) c hc)
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq, hqw⟩ := hX w hw
    rw [← qrefl_qsmul q hq, qsmul_fcomb, qrefl_fcomb hf]
    exact ⟨_, crefl_mem_intUnits hBO hqw (hBnorm _ hqw) hy, rfl⟩

end Group

end SymplecticReflectionGroup
