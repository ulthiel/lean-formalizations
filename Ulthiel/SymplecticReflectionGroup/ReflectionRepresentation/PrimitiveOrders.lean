/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootStabilizersT
import Mathlib.Tactic.NormNum.Prime

/-!
# Orders of the primitive groups of rank greater than two

For the groups of the systems `Q`, `S₁`, `S₂`, `S₃`, `T` and `U` of [Coh80, Table II] we determine
enough of the prime factorization of the order to tell these groups apart. The groups of the three
systems of type `S` are contained in each other, and their orders are distinct
(`SymplecticReflectionGroup.card_reflClosure_s`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem IsCohenPrimitiveOf.finite {t : CohenPrimType} (h : IsCohenPrimitiveOf J G t) : Finite G :=
  (isPrimitive_of_isCohenPrimitiveOf h).1.1

omit [FiniteDimensional ℂ V] in
theorem IsRootFrame.ncard_coordLines_eq_of {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} {κ : ℕ}
    (h : IsRootFrame J G f X κ) {ι : Type*} {φ : ι → Fin k → ℍ} (hφ : IsRepSystem φ X) :
    (coordLines J f X).ncard = Nat.card ι :=
  h.ncard_coordLines_eq φ hφ.mem hφ.exists_eq hφ.inj

theorem not_dvd_mul_mul {p a b c : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) :
    ¬ p ∣ a * (b * c) := by
  rw [hp.dvd_mul, hp.dvd_mul]; tauto

/-- The order of `Q` is divisible by `756` and not by `5`. -/
theorem IsCohenPrimitiveOf.card_six_zero (h : IsCohenPrimitiveOf J G (.six 0)) :
    756 ∣ Nat.card G ∧ ¬ 5 ∣ Nat.card G := by
  have := h.finite
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_six
  have hf : IsRootFrame J G f qSet 12 := hf
  have h0 : cbasis 0 ∈ qSet := ⟨1, normSq.map_one, Or.inl ⟨0, by simp⟩⟩
  have hc := hf.card_eq h0
  rw [hf.ncard_coordLines_eq_of isRepSystem_qLineRep, natCard_qLineRep] at hc
  rw [hc]
  exact ⟨⟨Nat.card (fixVec G (fcomb J f (cbasis 0))), by ring⟩,
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num) hf.five_not_dvd_of_qSet⟩

/-- The order of `T` is divisible by `21600` and by neither `7` nor `11`. -/
theorem IsCohenPrimitiveOf.card_eight_three (h : IsCohenPrimitiveOf J G (.eight 3)) :
    21600 ∣ Nat.card G ∧ ¬ 7 ∣ Nat.card G ∧ ¬ 11 ∣ Nat.card G := by
  have := h.finite
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_eight (by decide)
  have hf : IsRootFrame J G f tSet 120 := hf
  have hc := hf.card_eq (cbasis_mem_tSet 0)
  rw [hf.ncard_coordLines_tSet] at hc
  rw [hc]
  exact ⟨⟨Nat.card (fixVec G (fcomb J f (cbasis 0))), by ring⟩,
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num) (hf.not_dvd_of_tSet (Or.inl rfl)),
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num) (hf.not_dvd_of_tSet (Or.inr rfl))⟩

/-- The order of `U` is divisible by `11` and not by `7`. -/
theorem IsCohenPrimitiveOf.card_ten (h : IsCohenPrimitiveOf J G .ten) :
    11 ∣ Nat.card G ∧ ¬ 7 ∣ Nat.card G := by
  have := h.finite
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_ten
  have hc := hf.card_eq (cbasis_mem_uSet (Fin.last 4))
  rw [hf.ncard_coordLines_eq_of isRepSystem_uLineRep, natCard_uLineRep] at hc
  rw [hc]
  exact ⟨⟨15 * (24 * Nat.card (fixVec G (fcomb J f (cbasis (Fin.last 4))))), by ring⟩,
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num) hf.seven_not_dvd_of_uSet⟩

/-- The order of `S₃` is divisible by none of `25`, `7` and `11`. -/
theorem IsCohenPrimitiveOf.card_eight_two (h : IsCohenPrimitiveOf J G (.eight 2)) :
    ¬ 25 ∣ Nat.card G ∧ ¬ 7 ∣ Nat.card G ∧ ¬ 11 ∣ Nat.card G := by
  have := h.finite
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_eight (by decide)
  have hf : IsRootFrame J G f s3Set 24 := hf
  have hc := hf.card_eq (cbasis_mem_s3Set 0)
  rw [hf.ncard_coordLines_eq_of isRepSystem_s3LineRep, natCard_s3LineRep] at hc
  rw [hc]
  refine ⟨fun h25 => hf.not_dvd_of_s3Set (Or.inl rfl) ?_,
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num)
      (hf.not_dvd_of_s3Set (Or.inr (Or.inl rfl))),
    not_dvd_mul_mul (by norm_num) (by norm_num) (by norm_num)
      (hf.not_dvd_of_s3Set (Or.inr (Or.inr rfl)))⟩
  generalize Nat.card (fixVec G (fcomb J f (cbasis 0))) = n at h25
  omega

omit [FiniteDimensional ℂ V] in
/-- The stabilizer of a root of `S₁` has order divisible by `8`. -/
theorem IsRootFrame.eight_dvd_of_sSet [Finite G] {f : Fin 4 → V}
    (h : IsRootFrame J G f sSet 24) : 8 ∣ Nat.card (fixVec G (fcomb J f (cbasis 0))) := by
  classical
  have hb : ∀ i, (cbasis i : Fin 4 → ℍ) ∈ sSet := fun i =>
    ⟨1, normSq.map_one, _, Or.inl ⟨i, rfl⟩, by simp⟩
  -- the reflections in the frame vectors
  have hr : ∀ i, ∃ r ∈ G, ∀ j, r (f j) = if j = i then -f j else f j := fun i => by
    obtain ⟨-, r, hr, hrv⟩ := (h.mem_iff _).mpr (hb i)
    refine ⟨r, hr, fun j => ?_⟩
    rw [hrv, fcomb_cbasis, qproj_eq_qsmul, h.frame.1]
    by_cases hj : j = i
    · subst hj; simp [two_smul]
    · simp [hj, Ne.symm hj]
  choose r hrG hr using hr
  have ext : ∀ {g k : V ≃ₗᵢ[ℂ] V}, g ∈ G → k ∈ G → (∀ j, g (f j) = k (f j)) → g = k :=
    fun {g k} hg hk e => LinearIsometryEquiv.ext fun v => by
      rw [← h.frame.2 v]
      simp only [fproj, fcomb, map_sum, J.map_qsmul g (h.comm g hg), J.map_qsmul k (h.comm k hk), e]
  have hfn : ∀ j, f j ≠ -f j := fun j e => by
    have h1 := h.frame.1 j j
    have h2 : f j = 0 := by
      have : (2 : ℂ) • f j = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [h2] at h1; simp at h1
  -- the subgroup of sign changes fixing the first frame vector
  let D : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {g | g ∈ G ∧ g (f 0) = f 0 ∧ ∀ j, g (f j) = f j ∨ g (f j) = -f j}
      one_mem' := ⟨G.one_mem, rfl, fun _ => Or.inl rfl⟩
      mul_mem' := fun {g k} hg hk => ⟨G.mul_mem hg.1 hk.1, by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hk.2.1, hg.2.1], fun j => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
        rcases hk.2.2 j with e | e <;> rcases hg.2.2 j with e' | e' <;> simp [e, e']⟩
      inv_mem' := fun {g} hg => by
        have hi : ∀ {x y : V}, g x = y → g⁻¹ y = x := fun {x y} e => by
          rw [← e]; show (g⁻¹ * g) x = x; rw [inv_mul_cancel]; rfl
        refine ⟨G.inv_mem hg.1, hi hg.2.1, fun j => ?_⟩
        rcases hg.2.2 j with e | e
        · exact Or.inl (hi e)
        · right; have := hi e; rw [_root_.map_neg] at this; rw [← this, neg_neg, this] }
  have hD : D ≤ fixVec G (fcomb J f (cbasis 0)) := fun g hg => ⟨hg.1, by
    rw [fcomb_cbasis]; exact hg.2.1⟩
  have hDG : Finite D := Finite.of_injective _ (Subgroup.inclusion_injective (hD.trans
      (fixVec_le _)))
  have hp : IsPGroup 2 D := fun g => ⟨1, Subtype.ext (ext (G.pow_mem g.2.1 _) G.one_mem fun j => by
    change ((g : V ≃ₗᵢ[ℂ] V) ^ (2 ^ 1)) (f j) = f j
    rw [pow_one, pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rcases g.2.2.2 j with e | e <;> simp [e])⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hrD : ∀ i : Fin 3, r i.succ ∈ D := fun i => ⟨hrG _, by
    rw [hr]; simp [(Fin.succ_ne_zero i).symm], fun j => by
    rw [hr]; split_ifs <;> simp⟩
  -- eight sign changes
  let φ : (Fin 3 → Bool) → D := fun b =>
    ⟨(if b 0 then r 1 else 1) * (if b 1 then r 2 else 1) * (if b 2 then r 3 else 1), by
      refine D.mul_mem (D.mul_mem ?_ ?_) ?_ <;> split_ifs
      exacts [hrD 0, D.one_mem, hrD 1, D.one_mem, hrD 2, D.one_mem]⟩
  have hφ : ∀ b (i : Fin 3), ((φ b : V ≃ₗᵢ[ℂ] V)) (f i.succ) = if b i then -f i.succ else f i.succ
      := by
    intro b i
    simp only [φ, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    fin_cases i <;> cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> simp [hr, h0, h1, h2]
  have hinj : Function.Injective φ := fun b b' e => funext fun i => by
    have := hφ b i
    rw [e, hφ b' i] at this
    cases hb : b i <;> cases hb' : b' i <;> simp [hb, hb'] at this ⊢
    · exact hfn _ this.symm
    · exact hfn _ this
  have h8 := Nat.card_le_card_of_injective φ hinj
  have h8' : Nat.card (Fin 3 → Bool) = 8 := by simp
  rw [h8', hn] at h8
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show n ≤ 2 by omega)
    omega
  exact (pow_dvd_pow 2 hn3).trans (hn ▸ Subgroup.card_dvd_of_le hD)

/-- The order of `S₁` is divisible by `6912 = 2⁸ · 3³`. -/
theorem IsCohenPrimitiveOf.card_eight_zero (h : IsCohenPrimitiveOf J G (.eight 0)) :
    6912 ∣ Nat.card G := by
  have := h.finite
  obtain ⟨f, hf⟩ := h.exists_isRootFrame_eight (by decide)
  have hf : IsRootFrame J G f sSet 24 := hf
  have hc := hf.card_eq (w := cbasis 0) ⟨1, normSq.map_one, _, Or.inl ⟨0, rfl⟩, by simp⟩
  rw [hf.ncard_coordLines_eq_of isRepSystem_s1LineRep, natCard_s1LineRep] at hc
  obtain ⟨m, hm⟩ := hf.eight_dvd_of_sSet
  rw [hc, hm]
  exact ⟨m, by ring⟩

/-- **The three systems of type `S`.** In every frame, the order of `S₁` divides that of `S₂`, which
divides that of `S₃`, and these orders are distinct. -/
theorem card_reflClosure_s {f : Fin 4 → V} (hf : IsSpanningFrame J f) :
    Nat.card (reflClosure J (fcomb J f '' sSet)) ∣ Nat.card (reflClosure J (fcomb J f '' s2Set)) ∧
    Nat.card (reflClosure J (fcomb J f '' s2Set)) ∣ Nat.card (reflClosure J (fcomb J f '' s3Set)) ∧
    Nat.card (reflClosure J (fcomb J f '' sSet)) ≠ Nat.card (reflClosure J (fcomb J f '' s2Set)) ∧
    Nat.card (reflClosure J (fcomb J f '' s2Set)) ≠
      Nat.card (reflClosure J (fcomb J f '' s3Set)) := by
  have cH := card_eq_of_map_conj (reflClosure_pmap hf (Equiv.refl _) normSq_s2Units s2Set)
  change _ = Nat.card (reflClosure J (fcomb J f '' (s2Map '' s2Set))) at cH
  have hle := sSet_le_s2Map hf
  have := finite_s2Map hf
  have : Finite (reflClosure J (fcomb J f '' s3Set)) := (models_high.2.1 f hf s3Set (by simp)).1.1
  have h23 : reflClosure J (fcomb J f '' s2Set) ≤ reflClosure J (fcomb J f '' s3Set) :=
    Subgroup.closure_mono (by
      rintro r ⟨a, ⟨x, hx, rfl⟩, hr⟩; exact ⟨_, ⟨x, s2Set_subset_s3Set hx, rfl⟩, hr⟩)
  refine ⟨cH ▸ Subgroup.card_dvd_of_le hle, Subgroup.card_dvd_of_le h23, fun h => ?_, fun h => ?_⟩
  · exact sSet_ne_s2Map hf (Subgroup.eq_of_le_of_card_ge hle (by omega))
  · exact reflClosure_s2Set_ne_s3Set hf.1 (Subgroup.eq_of_le_of_card_ge h23 (by omega))

/-- The orders of `S₁`, `S₂`, `S₃` are divisible by `6912` and by none of `25`, `7` and `11`. -/
theorem IsCohenPrimitiveOf.card_eight_s {i : Fin 4} (hi : i ≠ 3)
    (h : IsCohenPrimitiveOf J G (.eight i)) :
    6912 ∣ Nat.card G ∧ ¬ 25 ∣ Nat.card G ∧ ¬ 7 ∣ Nat.card G ∧ ¬ 11 ∣ Nat.card G := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨h12, h23, -, -⟩ := card_reflClosure_s hf
  have h1 := IsCohenPrimitiveOf.card_eight_zero (J := J) ⟨f, hf, rfl⟩
  have h3 := IsCohenPrimitiveOf.card_eight_two (J := J) ⟨f, hf, rfl⟩
  have key : ∀ X : Set (Fin 4 → ℍ),
      Nat.card (reflClosure J (fcomb J f '' sSet)) ∣ Nat.card (reflClosure J (fcomb J f '' X)) →
      Nat.card (reflClosure J (fcomb J f '' X)) ∣ Nat.card (reflClosure J (fcomb J f '' s3Set)) →
      6912 ∣ Nat.card (reflClosure J (fcomb J f '' X)) ∧
      ¬ 25 ∣ Nat.card (reflClosure J (fcomb J f '' X)) ∧
      ¬ 7 ∣ Nat.card (reflClosure J (fcomb J f '' X)) ∧
      ¬ 11 ∣ Nat.card (reflClosure J (fcomb J f '' X)) := fun X hX hX' =>
    ⟨h1.trans hX, fun h => h3.1 (h.trans hX'), fun h => h3.2.1 (h.trans hX'),
      fun h => h3.2.2 (h.trans hX')⟩
  fin_cases i
  · exact key sSet dvd_rfl (h12.trans h23)
  · exact key s2Set h12 h23
  · exact key s3Set (h12.trans h23) dvd_rfl
  · exact absurd rfl hi

/-- The order separates `S₁`, `S₂`, `S₃` in the same space. -/
theorem IsCohenPrimitiveOf.eight_eq_of_card {G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {i j : Fin 4} (hi : i ≠ 3)
    (hj : j ≠ 3) (h : IsCohenPrimitiveOf J G (.eight i)) (h' : IsCohenPrimitiveOf J G' (.eight j))
    (e : Nat.card G = Nat.card G') : i = j := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', rfl⟩ := h'
  rw [← card_eq_of_map_conj (reflClosure_frameIso hf hf' (eightSets j))] at e
  obtain ⟨h12, h23, n12, n23⟩ := card_reflClosure_s hf
  have hS3 : 0 < Nat.card (reflClosure J (fcomb J f '' s3Set)) := by
    have : Finite (reflClosure J (fcomb J f '' s3Set)) := (models_high.2.1 f hf s3Set (by simp)).1.1
    exact Nat.card_pos
  have l23 := Nat.le_of_dvd hS3 h23
  have l12 := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h23 hS3) h12
  have e0 : eightSets 0 = sSet := rfl
  have e1 : eightSets 1 = s2Set := rfl
  have e2 : eightSets 2 = s3Set := rfl
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | (exfalso; rw [e0, e1] at e; omega)
      | (exfalso; rw [e0, e2] at e; omega)
      | (exfalso; rw [e1, e2] at e; omega)

end SymplecticReflectionGroup
