/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenH3

/-!
# Impure golden root systems contain a real `H₃`

Let `R` be a root system without the squared angle `1/2`. If a root `x` has the value
`(5 ± √5)/10` for `|⟨fᵢ, x⟩|² + |⟨fⱼ, x⟩|²` with respect to two vectors of a `μ₅`-frame, then
`R` contains a real root system of type `H₃`: orthonormal vectors `e₁, e₂, e₃` such that the
fifteen lines of `H₃` in the coordinates `e₁, e₂, e₃` are spanned by roots.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V}

/-! ### Reflections of real combinations -/

theorem h3v_sub_smul (e : Fin 3 → V) (r b1 b2 b3 a1 a2 a3 : ℝ) :
    h3v J e b1 b2 b3 - J.qsmul (r : ℍ) (h3v J e a1 a2 a3) =
      h3v J e (b1 - r * a1) (b2 - r * a2) (b3 - r * a3) := by
  simp only [h3v, fcomb, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, qsmul_add, ← mul_qsmul,
    Quaternion.coe_sub, Quaternion.coe_mul, sub_qsmul]
  abel

variable {e : Fin 3 → V}

/-- The reflection in a real combination of an orthonormal family, applied to another one. -/
theorem h3v_step (hR : IsRootSystem J R)
    (he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0) {a1 a2 a3 b1 b2 b3 : ℝ}
    (ha : h3v J e a1 a2 a3 ∈ R) (hb : h3v J e b1 b2 b3 ∈ R) {c1 c2 c3 : ℝ}
    (h1 : b1 - 2 * (a1 * b1 + a2 * b2 + a3 * b3) * a1 = c1)
    (h2 : b2 - 2 * (a1 * b1 + a2 * b2 + a3 * b3) * a2 = c2)
    (h3 : b3 - 2 * (a1 * b1 + a2 * b2 + a3 * b3) * a3 = c3) : h3v J e c1 c2 c3 ∈ R := by
  have h := hR.qrefl_mem _ ha _ hb
  rwa [qrefl, qinner_h3v_h3v he, show (2 : ℍ) * ((a1 * b1 + a2 * b2 + a3 * b3 : ℝ) : ℍ) =
      ((2 * (a1 * b1 + a2 * b2 + a3 * b3) : ℝ) : ℍ) by push_cast; rfl, h3v_sub_smul, h1, h2,
    h3] at h

/-- Proves the coordinate identities of `h3v_step`. -/
macro "h3s" : tactic => `(tactic| first
  | ring1
  | (simp only [gh, gl]; ring_nf; try simp only [sqrt5_sq, sqrt5_cube, sqrt5_four] <;> ring_nf)
  | (ring_nf; try simp only [sqrt5_sq, sqrt5_cube, sqrt5_four] <;> ring_nf))

/-- **`H₃` from three roots.** If `e₁`, `e₃` and `gh e₁ + gl e₂ + e₃/2` are roots, then all
fifteen lines of `H₃` are spanned by roots. -/
theorem isH3_of_gen (hR : IsRootSystem J R)
    (he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0) (v0 : h3v J e 1 0 0 ∈ R)
    (v1 : h3v J e 0 0 1 ∈ R) (v2 : h3v J e gh gl (1 / 2) ∈ R) : IsH3 J R e := by
  have st := @h3v_step V _ _ J R e hR he
  have v3 := st v0 v0 (c1 := -1) (c2 := 0) (c3 := 0) (by h3s) (by h3s) (by h3s)
  have v4 := st v0 v2 (c1 := -gh) (c2 := gl) (c3 := 1 / 2) (by h3s) (by h3s) (by h3s)
  have v5 := st v1 v1 (c1 := 0) (c2 := 0) (c3 := -1) (by h3s) (by h3s) (by h3s)
  have v6 := st v1 v2 (c1 := gh) (c2 := gl) (c3 := -1 / 2) (by h3s) (by h3s) (by h3s)
  have v7 := st v2 v0 (c1 := -gl) (c2 := -1 / 2) (c3 := -gh) (by h3s) (by h3s) (by h3s)
  have v8 := st v2 v1 (c1 := -gh) (c2 := -gl) (c3 := 1 / 2) (by h3s) (by h3s) (by h3s)
  have v12 := st v0 v8 (c1 := gh) (c2 := -gl) (c3 := 1 / 2) (by h3s) (by h3s) (by h3s)
  have v15 := st v2 v3 (c1 := gl) (c2 := 1 / 2) (c3 := gh) (by h3s) (by h3s) (by h3s)
  have v16 := st v2 v4 (c1 := -gl) (c2 := 1 / 2) (c3 := gh) (by h3s) (by h3s) (by h3s)
  have v18 := st v4 v8 (c1 := 1 / 2) (c2 := -gh) (c3 := -gl) (by h3s) (by h3s) (by h3s)
  have v19 := st v6 v3 (c1 := gl) (c2 := 1 / 2) (c3 := -gh) (by h3s) (by h3s) (by h3s)
  have v20 := st v6 v4 (c1 := 1 / 2) (c2 := gh) (c3 := -gl) (by h3s) (by h3s) (by h3s)
  have v22 := st v7 v5 (c1 := 1 / 2) (c2 := gh) (c3 := gl) (by h3s) (by h3s) (by h3s)
  have v24 := st v0 v19 (c1 := -gl) (c2 := 1 / 2) (c3 := -gh) (by h3s) (by h3s) (by h3s)
  have v26 := st v1 v18 (c1 := 1 / 2) (c2 := -gh) (c3 := gl) (by h3s) (by h3s) (by h3s)
  have v28 := st v4 v20 (c1 := 0) (c2 := 1) (c3 := 0) (by h3s) (by h3s) (by h3s)
  refine ⟨he, fun x y z hv => ?_⟩
  rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  exacts [v0, v28, v1, v22, v24, v4, v26, v15, v8, v18, v19, v2, v20, v16, v12]

/-- **`H₃` from three roots, second form.** If `e₁`, `e₂` and `gh e₁ + gl e₂ + e₃/2` are roots,
then all fifteen lines of `H₃` are spanned by roots. -/
theorem isH3_of_gen' (hR : IsRootSystem J R)
    (he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0) (v0 : h3v J e 1 0 0 ∈ R)
    (v1 : h3v J e 0 1 0 ∈ R) (v2 : h3v J e gh gl (1 / 2) ∈ R) : IsH3 J R e := by
  have st := @h3v_step V _ _ J R e hR he
  have v4 := st v0 v2 (c1 := -gh) (c2 := gl) (c3 := 1 / 2) (by h3s) (by h3s) (by h3s)
  have v6 := st v1 v2 (c1 := gh) (c2 := -gl) (c3 := 1 / 2) (by h3s) (by h3s) (by h3s)
  exact isH3_of_gen hR he v0
    (st v4 v6 (c1 := 0) (c2 := 0) (c3 := 1) (by h3s) (by h3s) (by h3s)) v2

/-! ### Frames from three roots -/

/-- The real combination `α a + β b + γ Q`. -/
noncomputable def abq (J : QuaternionicStructure V) (a b Q : V) (α β γ : ℝ) : V :=
  J.qsmul (α : ℍ) a + J.qsmul (β : ℍ) b + J.qsmul (γ : ℍ) Q

section ABQ

variable {a b Q : V} {s t : ℝ} (haa : J.qinner a a = 1) (hbb : J.qinner b b = 1)
  (hQQ : J.qinner Q Q = 1) (hab : J.qinner a b = 0) (haQ : J.qinner a Q = (s : ℍ))
  (hbQ : J.qinner b Q = (t : ℍ))
include haa hbb hQQ hab haQ hbQ

theorem qinner_abq (α β γ α' β' γ' : ℝ) :
    J.qinner (abq J a b Q α β γ) (abq J a b Q α' β' γ') =
      ((α * α' + β * β' + γ * γ' + (α * γ' + γ * α') * s + (β * γ' + γ * β') * t : ℝ) : ℍ) := by
  have hba : J.qinner b a = 0 := by rw [J.qinner_comm, hab, star_zero]
  have hQa : J.qinner Q a = (s : ℍ) := by rw [J.qinner_comm, haQ, Quaternion.star_coe]
  have hQb : J.qinner Q b = (t : ℍ) := by rw [J.qinner_comm, hbQ, Quaternion.star_coe]
  have h1 : (1 : ℍ) = ((1 : ℝ) : ℍ) := Quaternion.coe_one.symm
  have h0 : (0 : ℍ) = ((0 : ℝ) : ℍ) := Quaternion.coe_zero.symm
  simp only [abq, qinner_add_left, qinner_add_right, qinner_qsmul_left, qinner_qsmul_right, haa,
    hbb, hQQ, hab, hba, haQ, hQa, hbQ, hQb, Quaternion.star_coe, h1, h0, ← Quaternion.coe_mul,
    ← Quaternion.coe_add]
  congr 1; ring

end ABQ

theorem coe_ite_eq {X : ℝ} {p : Prop} [Decidable p] (h : X = if p then 1 else 0) :
    (X : ℍ) = if p then 1 else 0 := by
  split_ifs at h ⊢ <;> simp [h]

theorem h3v_abq_eq (a b Q : V) {α0 β0 γ0 α1 β1 γ1 α2 β2 γ2 x y z α β γ : ℝ}
    (h1 : x * α0 + y * α1 + z * α2 = α) (h2 : x * β0 + y * β1 + z * β2 = β)
    (h3 : x * γ0 + y * γ1 + z * γ2 = γ) :
    h3v J ![abq J a b Q α0 β0 γ0, abq J a b Q α1 β1 γ1, abq J a b Q α2 β2 γ2] x y z =
      abq J a b Q α β γ := by
  subst h1 h2 h3
  simp only [h3v, fcomb, abq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, qsmul_add, Quaternion.coe_add,
    Quaternion.coe_mul, add_qsmul, mul_qsmul]
  abel

theorem abq_100 (a b Q : V) : abq J a b Q 1 0 0 = a := by simp [abq]
theorem abq_010 (a b Q : V) : abq J a b Q 0 1 0 = b := by simp [abq]
theorem abq_001 (a b Q : V) : abq J a b Q 0 0 1 = Q := by simp [abq]

/-- **`H₃` from three roots at the angles of `H₃`.** Let `a, b, Q` be roots with `⟨a, b⟩ = 0`,
`⟨a, Q⟩ = gh` and `⟨b, Q⟩ = gl`. Then `R` contains a real `H₃` with `e₁ = a`, `e₂ = b`. -/
theorem exists_isH3_of_gl (hR : IsRootSystem J R) {a b Q : V} (ha : a ∈ R) (hb : b ∈ R)
    (hQ : Q ∈ R) (hab : J.qinner a b = 0) (haQ : J.qinner a Q = (gh : ℍ))
    (hbQ : J.qinner b Q = (gl : ℍ)) : ∃ e : Fin 3 → V, IsH3 J R e := by
  have ip := qinner_abq (hR.qinner_self ha) (hR.qinner_self hb) (hR.qinner_self hQ) hab haQ hbQ
  set e := ![abq J a b Q 1 0 0, abq J a b Q 0 1 0, abq J a b Q (-2 * gh) (-2 * gl) 2]
  have he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ip] <;>
      (refine coe_ite_eq ?_; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; h3s)
  refine ⟨e, isH3_of_gen' hR he ?_ ?_ ?_⟩
  · rw [h3v_abq_eq a b Q (α := 1) (β := 0) (γ := 0) (by ring) (by ring) (by ring), abq_100]
    exact ha
  · rw [h3v_abq_eq a b Q (α := 0) (β := 1) (γ := 0) (by ring) (by ring) (by ring), abq_010]
    exact hb
  · rw [h3v_abq_eq a b Q (α := 0) (β := 0) (γ := 1) (by ring) (by ring) (by ring), abq_001]
    exact hQ

/-- **`H₃` from three roots at the angles of `H₃`, second form.** Let `a, c, Q` be roots with
`⟨a, c⟩ = 0`, `⟨a, Q⟩ = gh` and `⟨c, Q⟩ = 1/2`. Then `R` contains a real `H₃` with `e₁ = a`,
`e₃ = c`. -/
theorem exists_isH3_of_half (hR : IsRootSystem J R) {a c Q : V} (ha : a ∈ R) (hc : c ∈ R)
    (hQ : Q ∈ R) (hac : J.qinner a c = 0) (haQ : J.qinner a Q = (gh : ℍ))
    (hcQ : J.qinner c Q = ((1 / 2 : ℝ) : ℍ)) : ∃ e : Fin 3 → V, IsH3 J R e := by
  have ip := qinner_abq (hR.qinner_self ha) (hR.qinner_self hc) (hR.qinner_self hQ) hac haQ hcQ
  set e := ![abq J a c Q 1 0 0, abq J a c Q (-4 * gh * gh) (-2 * gh) (4 * gh),
    abq J a c Q 0 1 0]
  have he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ip] <;>
      (refine coe_ite_eq ?_; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; h3s)
  refine ⟨e, isH3_of_gen hR he ?_ ?_ ?_⟩
  · rw [h3v_abq_eq a c Q (α := 1) (β := 0) (γ := 0) (by ring) (by ring) (by ring), abq_100]
    exact ha
  · rw [h3v_abq_eq a c Q (α := 0) (β := 1) (γ := 0) (by ring) (by ring) (by ring), abq_010]
    exact hc
  · rw [h3v_abq_eq a c Q (α := 0) (β := 0) (γ := 1) (by h3s) (by h3s) (by h3s), abq_001]
    exact hQ

/-! ### A root at `(5 ± √5)/10` -/

theorem cv_one_add_mul_star_mul_star_eq (hv : IsPureUnit v) (q : ℍ) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    cv v (1 + c) s * (star ((q - q * cv v c s) * isq) * star (v * star q)) =
      ((2 * s * normSq q : ℝ) : ℍ) * isq := by
  have e1 : star ((q - q * cv v c s) * isq) = isq * (cv v (1 - c) s * star q) := by
    rw [star_mul, star_isq, star_sub, star_mul, star_cv hv,
      show star q - cv v c (-s) * star q = (1 - cv v c (-s)) * star q by noncomm_ring]
    congr 2; simp only [cv]; push_cast; noncomm_ring
  have e2 : star (v * star q) = q * -v := by rw [star_mul, star_star, hv.star_eq]
  have e3 : cv v (1 + c) s * cv v (1 - c) s = ((2 * s : ℝ) : ℍ) * v := by
    rw [cv_mul hv, show (1 + c) * (1 - c) - s * s = 0 by linear_combination -hcs,
      show (1 + c) * s + s * (1 - c) = 2 * s by ring]
    simp [cv]
  rw [e1, e2]
  simp only [isq, ← mul_assoc]
  rw [mul_assoc _ (star q) q, Quaternion.star_mul_self, mul_assoc (cv v (1 + c) s),
    ← Quaternion.coe_commutes, mul_assoc ((normSq q : ℝ) : ℍ), ← mul_assoc (cv v (1 + c) s),
    ← Quaternion.coe_commutes, mul_assoc _ (cv v (1 + c) s), e3]
  simp only [mul_assoc, mul_neg, hv.mul_self, neg_neg, mul_one, ← Quaternion.coe_mul]
  congr 1; ring

theorem coe_mul_cv_one_add_mul_half_one_add_cv (hv : IsPureUnit v) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (k : ℝ) :
    (k : ℍ) * cv v (1 + c) s * (((1 / 2 : ℝ) : ℍ) * (1 + cv v c (-s))) =
      ((k * (1 + c) : ℝ) : ℍ) := by
  have e : 1 + cv v c (-s) = cv v (1 + c) (-s) := by simp only [cv]; push_cast; noncomm_ring
  rw [e, mul_assoc (k : ℍ), ← mul_assoc (cv v (1 + c) s), ← Quaternion.coe_commutes,
    mul_assoc _ (cv v (1 + c) s), cv_mul hv,
    show (1 + c) * (1 + c) - s * -s = 2 * (1 + c) by linear_combination hcs,
    show (1 + c) * -s + s * (1 + c) = 0 by ring]
  simp only [cv, Quaternion.coe_zero, zero_mul, add_zero, ← mul_assoc, ← Quaternion.coe_mul]
  congr 1; ring


theorem qinner_fw_fw_one {g₁ g₂ : V} (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1)
    (h12 : J.qinner g₁ g₂ = 0) (u : ℍ) :
    J.qinner (fw J g₁ g₂ 1) (fw J g₁ g₂ u) = ((1 / 2 : ℝ) : ℍ) * (1 + u) := by
  have h21 : J.qinner g₂ g₁ = 0 := by rw [J.qinner_comm, h12, star_zero]
  rw [qinner_fw_left]
  simp only [fw, qinner_qsmul_right, qinner_sub_right, h11, h12, h21, h22, star_one, mul_one,
    mul_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
  rw [show isq + isq * u = isq * (1 + u) by noncomm_ring, mul_assoc, isq,
    ← Quaternion.coe_commutes, ← mul_assoc, ← isq, isq_mul_isq]


theorem exists_isH3_of_eq (hR : IsRootSystem J R) (hv : IsPureUnit v) {g₁ g₂ : V}
    (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1) (h12 : J.qinner g₁ g₂ = 0)
    (hw : ∀ n : ℕ, fw J g₁ g₂ (zeta v ^ n) ∈ R) {x : V} (hx : x ∈ R) {q : ℍ}
    (h1 : J.qinner g₁ x = q) (h2 : J.qinner g₂ x = q)
    (hm : 2 * normSq q = (5 - Real.sqrt 5) / 10 ∨ 2 * normSq q = (5 + Real.sqrt 5) / 10) :
    ∃ e : Fin 3 → V, IsH3 J R e := by
  have h5 := sqrt5_sq
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  set N := normSq q with hNdef
  have hN : 0 < N := by rcases hm with h | h <;> nlinarith
  set r := (Real.sqrt N)⁻¹ with hr
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  -- the normalized root `b`
  set c := v * star q * (r : ℍ)
  have hc : normSq c = 1 := by
    rw [normSq.map_mul, normSq.map_mul, normSq_star, hv.normSq_eq, Quaternion.normSq_coe, hr,
      inv_pow, hsN, one_mul, mul_inv_cancel₀ hN.ne']
  have hb := hR.qsmul_mem _ hx _ hc
  -- the roots `a` and `Q`
  have ha : fw J g₁ g₂ 1 ∈ R := by have := hw 0; rwa [pow_zero] at this
  have hy : fw J g₁ g₂ (cv v cosA (-sinA)) ∈ R := by rw [← zeta_pow_four hv]; exact hw 4
  set k : ℝ := (Real.sqrt 5 - 1) / 2
  set c₁ := (k : ℍ) * cv v (1 + cosA) sinA
  have hcs := cosA_sq_add_sinA_sq
  have hc₁ : normSq c₁ = 1 := by
    rw [normSq.map_mul, Quaternion.normSq_coe, normSq_cv hv]
    have : (1 + cosA) ^ 2 + sinA ^ 2 = 2 + 2 * cosA := by linear_combination hcs
    rw [this, cosA]; simp only [k]; linear_combination ((Real.sqrt 5 + 1) / 8) * h5
  have hQ := hR.qsmul_mem _ hy _ hc₁
  have h21 : J.qinner g₂ g₁ = 0 := by rw [J.qinner_comm, h12, star_zero]
  have hab : J.qinner (fw J g₁ g₂ 1) (J.qsmul c x) = 0 := by
    rw [qinner_qsmul_right, qinner_fw_left, h1, h2, star_one, mul_one, sub_self, zero_mul,
      mul_zero]
  have haQ : J.qinner (fw J g₁ g₂ 1) (J.qsmul c₁ (fw J g₁ g₂ (cv v cosA (-sinA)))) =
      (gh : ℍ) := by
    rw [qinner_qsmul_right, qinner_fw_fw_one h11 h22 h12,
      coe_mul_cv_one_add_mul_half_one_add_cv hv hcs k]
    congr 1; simp only [k, cosA, gh]; h3s
  set κ : ℝ := k * r * (2 * sinA * N) * (Real.sqrt 2)⁻¹ with hκ
  have hbQ : J.qinner (J.qsmul c x) (J.qsmul c₁ (fw J g₁ g₂ (cv v cosA (-sinA)))) =
      (κ : ℍ) := by
    rw [qinner_qsmul_right, qinner_qsmul_left, J.qinner_comm _ x, qinner_fw_left, h1, h2,
      star_cv hv, neg_neg]
    have hsc : star c = (r : ℍ) * star (v * star q) := by
      simp only [c]; rw [star_mul, Quaternion.star_coe]
    rw [hsc, ← mul_assoc (star _) (r : ℍ), ← Quaternion.coe_commutes, mul_assoc (r : ℍ),
      mul_assoc (k : ℍ), ← mul_assoc (cv v (1 + cosA) sinA) (r : ℍ),
      ← Quaternion.coe_commutes, mul_assoc (r : ℍ), cv_one_add_mul_star_mul_star_eq hv q hcs]
    simp only [isq, ← mul_assoc, ← Quaternion.coe_mul]
    congr 1; ring
  have hk : 0 < k := by simp only [k]; linarith
  have hκ0 : 0 < κ := mul_pos (mul_pos (mul_pos hk (inv_pos.mpr hsN0))
    (mul_pos (mul_pos two_pos sinA_pos) hN)) (by positivity)
  have hκ2 : κ ^ 2 = k ^ 2 * sinA ^ 2 * (2 * N) := by
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hκ, mul_pow, mul_pow, mul_pow, h2, hr, inv_pow, hsN]
    field_simp
  rcases hm with h | h
  · refine exists_isH3_of_gl hR ha hb hQ hab haQ (hbQ.trans ?_)
    congr 1
    refine (pow_left_inj₀ hκ0.le (by simp only [gl]; linarith) two_ne_zero).mp ?_
    rw [hκ2, h, sinA_sq]; simp only [k]; h3s
  · refine exists_isH3_of_half hR ha hb hQ hab haQ (hbQ.trans ?_)
    congr 1
    refine (pow_left_inj₀ hκ0.le (by norm_num) two_ne_zero).mp ?_
    rw [hκ2, h, sinA_sq]; simp only [k]; h3s

/-- **A root at `(5 ± √5)/10` in a `μ₅`-plane.** If the coordinates `p, q` of a root with respect
to two vectors of a `μ₅`-frame satisfy `|p|² + |q|² = (5 ± √5)/10`, then `R` contains a real
`H₃`. -/
theorem exists_isH3_of_pair (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) (hv : IsPureUnit v) {g₁ g₂ : V}
    (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1) (h12 : J.qinner g₁ g₂ = 0)
    (hw : ∀ n : ℕ, fw J g₁ g₂ (zeta v ^ n) ∈ R) {x : V} (hx : x ∈ R)
    (hm : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = (5 - Real.sqrt 5) / 10 ∨
      normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = (5 + Real.sqrt 5) / 10) :
    ∃ e : Fin 3 → V, IsH3 J R e := by
  set p := J.qinner g₁ x
  set q := J.qinner g₂ x
  set m := normSq p + normSq q
  set α := (p * star q).re
  set β := (p * v * star q).re
  set Q : ℕ → ℝ := fun n => normSq (J.qinner (fw J g₁ g₂ (zeta v ^ n)) x) with hQ
  have hG : ∀ n, IsGAngle (Q n) := fun n =>
    isGAngle_of_isAngle (hR.angle _ (hw n) _ hx) (hno _ (hw n) _ hx)
  have hval : ∀ n c s, zeta v ^ n = cv v c s → Q n = m / 2 - c * α - s * β := by
    intro n c s e
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [← normSq_cv hv, ← e, normSq_zeta_pow hv]
    simp only [hQ]; rw [e, normSq_qinner_fw_cv hv _ _ hcs]
  have q0 := hval 0 1 0 (by rw [pow_zero, cv_one_zero])
  have q1 := hval 1 cosA sinA (by rw [pow_one, zeta])
  have q4 := hval 4 cosA (-sinA) (zeta_pow_four hv)
  have q2 := hval 2 _ _ (zeta_sq hv)
  have q3 := hval 3 _ _ (zeta_pow_three hv)
  have h5 := sqrt5_sq
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have hsum : Q 0 + Q 1 + Q 4 + Q 2 + Q 3 = 5 * m / 2 := by
    rw [q0, q1, q4, q2, q3, cosA]; ring
  -- some root of the `μ₅`-plane is orthogonal to `x`
  obtain ⟨n, hn⟩ : ∃ n, Q n = 0 := by
    rcases five_cases (hG 0) (hG 1) (hG 4) (hG 2) (hG 3)
      (by rw [q1, q4, q2, q3, cosA]; ring)
      (by rw [q0, q1, q4, q2, q3, cosA]; linear_combination (α / 4) * h5)
      (by rw [hsum]; rcases hm with h | h <;> rw [h] <;> linarith) with
      h | ⟨e1, e2, e3, e4, h⟩ | ⟨hs, -⟩ | ⟨-, h⟩
    · exfalso; have : m = 0 := by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
      rcases hm with h' | h' <;> rw [h'] at this <;> linarith
    · exfalso
      have : m = 2 * Q 0 := by linarith
      rcases hm with h' | h' <;> rcases h with h | h <;> rw [h', h] at this <;> nlinarith
    · exfalso; have : m = 1 := by linarith
      rcases hm with h' | h' <;> rw [h'] at this <;> linarith
    · rcases h with h | h | h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨4, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  -- rephase `g₂` so that both coordinates of `x` agree
  set u := zeta v ^ n
  have hu : normSq u = 1 := normSq_zeta_pow hv n
  have hpq : p = q * star u := by
    have h0 : J.qinner (fw J g₁ g₂ u) x = 0 := normSq_eq_zero.mp hn
    rw [qinner_fw_left] at h0
    have hisq : isq ≠ 0 := by
      intro h; have := isq_mul_isq; rw [h, zero_mul] at this
      exact absurd (Quaternion.coe_injective this.symm) (by norm_num)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hisq)
  refine exists_isH3_of_eq hR hv (g₂ := J.qsmul u g₂) h11 ?_ ?_ (fun l => ?_) hx (q := p) rfl
    ?_ ?_
  · rw [qinner_qsmul_left, qinner_qsmul_right, h22, mul_one, mul_star_self_of_normSq hu]
  · rw [qinner_qsmul_right, h12, mul_zero]
  · rw [fw, ← mul_qsmul, ← pow_add]; exact hw _
  · rw [qinner_qsmul_left, hpq]
  · have : normSq p = normSq q := by rw [hpq, normSq.map_mul, normSq_star, hu, mul_one]
    have e : 2 * normSq p = m := by simp only [m]; rw [this]; ring
    rw [e]; exact hm

/-- **Impure golden root systems contain a real `H₃`.** -/
theorem exists_isH3_of_not_isPure (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) (hv : IsPureUnit v)
    (h : ¬ IsPure J R v) : ∃ e : Fin 3 → V, IsH3 J R e := by
  simp only [IsPure, not_forall, not_and_or, not_not] at h
  obtain ⟨k, f, hf, i, j, hij, x, hx, hm⟩ := h
  exact exists_isH3_of_pair hR hno hv (hf.qinner_self i) (hf.qinner_self j) (hf.qinner_ne hij)
    (hf.diag i j hij) hx hm

end SymplecticReflectionGroup
