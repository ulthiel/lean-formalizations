/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.TSystemGroup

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

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the groups of the
systems `Q`, `S₁`, `S₂`, `S₃` and `U` are finite by this criterion, that of `R` by its variant in
`Ulthiel.SymplecticReflectionGroup.Classification.GaloisRoots`. The arguments are our own.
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

/-! ### Closing under reflections -/

theorem crefl_sub_smul (a u c : Fin k → ℍ) (β : ℍ) :
    crefl a (fun i => u i - β * c i) = fun i => crefl a u i - β * crefl a c i := by
  have h : cinner a (fun i => u i - β * c i) = cinner a u - β * cinner a c := by
    simp only [cinner, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  funext i
  simp only [crefl, h]
  have : (2 : ℍ) * β = β * 2 := (Commute.ofNat_left 2 β).eq
  rw [mul_sub, sub_mul, ← mul_assoc 2 β, this]
  noncomm_ring

/-- **Conjugate reflections.** For a unit vector `a`, the reflection in `s_a(c)` is
`s_a s_c s_a`. -/
theorem crefl_crefl_conj {a : Fin k → ℍ} (ha : ∑ i, normSq (a i) = 1) (c y : Fin k → ℍ) :
    crefl (crefl a c) y = crefl a (crefl c (crefl a y)) := by
  have ha' : cinner a a = 1 := by rw [cinner_self_eq_coe, ha, Quaternion.coe_one]
  have e : cinner c (crefl a y) = cinner (crefl a c) y := by
    rw [← cinner_crefl_crefl ha c (crefl a y), crefl_crefl ha']
  rw [show crefl c (crefl a y) = fun i => crefl a y i - (2 * cinner c (crefl a y)) * c i from
      funext fun i => by rw [crefl, mul_assoc], crefl_sub_smul, crefl_crefl ha', e]
  funext i; rw [crefl, mul_assoc]

theorem crefl_lsmul {a : Fin k → ℍ} {q : ℍ} (hq : normSq q = 1) (y : Fin k → ℍ) :
    crefl (fun i => q * a i) y = crefl a y := by
  have h : cinner (fun i => q * a i) y = cinner a y * star q := by
    simp only [cinner, star_mul, Finset.sum_mul, mul_assoc]
  funext i
  simp only [crefl, h]
  rw [mul_assoc, mul_assoc, ← mul_assoc (star q), star_mul_self, hq, Quaternion.coe_one, one_mul,
    mul_assoc]

/-- The vectors obtained from `B` by unit multiples and reflections in vectors already obtained. -/
inductive ReflGen (B : Set (Fin k → ℍ)) : (Fin k → ℍ) → Prop
  | base {b} : b ∈ B → ReflGen B b
  | lsmul {w} (q : ℍ) : normSq q = 1 → ReflGen B w → ReflGen B (fun i => q * w i)
  | refl {a c} : ReflGen B a → ReflGen B c → ReflGen B (crefl a c)

theorem ReflGen.mono {B' : Set (Fin k → ℍ)} (h : B ⊆ B') {w : Fin k → ℍ} (hw : ReflGen B w) :
    ReflGen B' w := by
  induction hw with
  | base hb => exact .base (h hb)
  | lsmul q hq _ ih => exact .lsmul q hq ih
  | refl _ _ iha ihc => exact .refl iha ihc

/-- If the reflections in the vectors of `B` map a set `Y` into itself, so do the reflections in
all vectors obtained from `B`. -/
theorem ReflGen.mapsTo' {Y : Set (Fin k → ℍ)}
    (hbase : ∀ b ∈ B, ∑ i, normSq (b i) = 1 ∧ ∀ y ∈ Y, crefl b y ∈ Y) {w : Fin k → ℍ}
    (hw : ReflGen B w) : ∑ i, normSq (w i) = 1 ∧ ∀ y ∈ Y, crefl w y ∈ Y := by
  induction hw with
  | base hb => exact hbase _ hb
  | lsmul q hq _ ih =>
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [map_mul, hq, one_mul]; exact ih.1
    · rw [crefl_lsmul hq]; exact ih.2 y hy
  | refl _ _ iha ihc =>
    refine ⟨by rw [sum_normSq_crefl iha.1]; exact ihc.1, fun y hy => ?_⟩
    rw [crefl_crefl_conj iha.1]
    exact iha.2 _ (ihc.2 _ (iha.2 y hy))

theorem ReflGen.mapsTo (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O) {w : Fin k → ℍ} (hw : ReflGen B w) :
    ∑ i, normSq (w i) = 1 ∧ ∀ y ∈ intUnits O B, crefl w y ∈ intUnits O B :=
  hw.mapsTo' fun _ hb => ⟨hBnorm _ hb, fun _ hy => crefl_mem_intUnits hBO hb (hBnorm _ hb) hy⟩

theorem crefl_cbasis (i : Fin k) (w : Fin k → ℍ) :
    crefl (cbasis i) w = fun j => if j = i then -w j else w j := by
  funext j
  rw [crefl, cinner_cbasis]
  by_cases hj : j = i
  · subst hj; simp [cbasis]; noncomm_ring
  · simp [cbasis, hj]

/-- Sign changes of coordinates preserve `ReflGen B` if `B` contains the coordinate vectors. -/
theorem ReflGen.signs (hB : ∀ i, cbasis i ∈ B) {w : Fin k → ℍ} (hw : ReflGen B w)
    {w' : Fin k → ℍ} (h : ∀ j, w' j = w j ∨ w' j = -w j) : ReflGen B w' := by
  suffices H : ∀ s : Finset (Fin k), ∀ w' : Fin k → ℍ, (∀ j, w' j = w j ∨ w' j = -w j) →
      (∀ j ∉ s, w' j = w j) → ReflGen B w' from H Finset.univ w' h (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w' _ h0
    convert hw using 1; funext j; exact h0 j (by simp)
  | insert i s _ ih =>
    intro w' h1 h2
    have hw'' : ReflGen B (fun j => if j = i then w j else w' j) := by
      refine ih _ (fun j => ?_) (fun j hj => ?_)
      · by_cases hj : j = i
        · simp [hj]
        · simpa [hj] using h1 j
      · by_cases hji : j = i
        · simp [hji]
        · simpa [hji] using h2 j (by simp [hji, hj])
    rcases h1 i with hi' | hi'
    · convert hw'' using 1; funext j; by_cases hj : j = i <;> simp [hj, hi']
    · convert ReflGen.refl (ReflGen.base (hB i)) hw'' using 1
      rw [crefl_cbasis]; funext j; by_cases hj : j = i <;> simp [hj, hi']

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

/-- **Groups from coordinates.** Let `f` be an orthonormal frame spanning `V` and `Y` a finite set
of coordinate vectors containing the `eᵢ` and the `p eᵢ` for a quaternion `p ∉ ℂ`. If the
reflections in the vectors of `B` map `Y` into itself, then the reflections in the vectors with
coordinates in a set `X` of vectors obtained from `B` generate a symplectic reflection group, and
these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_of_reflGen
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    {Y : Set (Fin k → ℍ)} (hY : Y.Finite) {p : ℍ} (hp : QuaternionicStructure.snd p ≠ 0)
    (hYb : ∀ i, cbasis i ∈ Y) (hYp : ∀ i, (fun j => p * cbasis i j) ∈ Y)
    (hbase : ∀ b ∈ B, ∑ i, normSq (b i) = 1 ∧ ∀ y ∈ Y, crefl b y ∈ Y) {X : Set (Fin k → ℍ)}
    (hX : ∀ w ∈ X, ReflGen B w) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' X)) ∧
      fcomb J f '' X ⊆ roots2 J (reflClosure J (fcomb J f '' X)) := by
  refine isSymplecticReflectionGroup_reflClosure_of_mapsTo (Y := fcomb J f '' Y) ?_
    (hY.image _) (span_fcomb_eq_top hspan hp hYb hYp) ?_
  · rintro _ ⟨w, hw, rfl⟩
    have := norm_fcomb_sq hf w
    rw [((hX w hw).mapsTo' hbase).1] at this
    nlinarith [norm_nonneg (fcomb J f w)]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [qrefl_fcomb hf]
    exact ⟨_, ((hX w hw).mapsTo' hbase).2 y hy, rfl⟩

/-- **Groups from integral roots.** Let `O` be a subring of `ℍ` containing a unit `p ∉ ℂ` with only
finitely many elements of norm at most `4`, and let `B` be a set of unit vectors containing the
coordinate vectors with `2 ⟨c, a⟩ ∈ O` for all `a, c ∈ B`. Let `X` be a set of vectors obtained
from `B` by unit multiples and reflections (`SymplecticReflectionGroup.ReflGen`), and `f` an
orthonormal frame spanning `V`. Then the reflections
in the vectors with coordinates in `X` generate a symplectic reflection group, and these vectors
are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_of_integral
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    (hO : {q : ℍ | q ∈ O ∧ normSq q ≤ 4}.Finite) {p : ℍ} (hpO : p ∈ O)
    (hp : QuaternionicStructure.snd p ≠ 0) (hp1 : normSq p = 1)
    (hB : ∀ i, cbasis i ∈ B) (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O) {X : Set (Fin k → ℍ)}
    (hX : ∀ w ∈ X, ReflGen B w) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' X)) ∧
      fcomb J f '' X ⊆ roots2 J (reflClosure J (fcomb J f '' X)) := by
  have hBY : ∀ b ∈ B, b ∈ intUnits O B := fun b hb => ⟨hBnorm b hb, fun c hc => hBO b hb c hc⟩
  refine isSymplecticReflectionGroup_of_reflGen hf hspan (finite_intUnits hO hB) hp
    (fun i => hBY _ (hB i)) (fun i => ⟨?_, fun c hc => ?_⟩)
    (fun _ hb => ⟨hBnorm _ hb, fun _ hy => crefl_mem_intUnits hBO hb (hBnorm _ hb) hy⟩) hX
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hBnorm _ (hB i))
    show normSq (p * cbasis i j) = _
    rw [map_mul, hp1, one_mul]
  · rw [show cinner c (fun j => p * cbasis i j) = p * cinner c (cbasis i) by
        simp only [cinner, Finset.mul_sum, mul_assoc], ← mul_assoc,
      (Commute.ofNat_right p 2).eq.symm, mul_assoc]
    exact O.mul_mem hpO (hBO _ (hB i) c hc)

/-- A vector with a unit multiple in `B` is obtained from `B`. -/
theorem ReflGen.of_lsmul_mem {B : Set (Fin k → ℍ)} {w : Fin k → ℍ} {q : ℍ} (hq : normSq q = 1)
    (hw : (fun i => q * w i) ∈ B) : ReflGen B w := by
  have h := ReflGen.lsmul (star q) (by rw [normSq_star, hq]) (ReflGen.base hw)
  have hqq : star q * q = 1 := by rw [star_mul_self, hq, Quaternion.coe_one]
  convert h using 1; funext i; rw [← mul_assoc, hqq, one_mul]

end Group

end SymplecticReflectionGroup
