/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenImpure

/-!
# Golden root systems with a real `H₃` have rank four

Let `R` be the root system of a primitive symplectic reflection group on `V` with
`dim_ℂ V > 4`, without the squared angle `1/2`, and suppose that `R` contains a real `H₃`. Then
`dim_ℂ V = 8`.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Arithmetic -/

/-- Closes a goal or refutes a hypothesis `h` that is a polynomial identity in `√5`. -/
macro "sqrt5_refute" h:ident : tactic => `(tactic| (
  ring_nf at $h:ident
  try simp only [sqrt5_sq, sqrt5_cube, sqrt5_four] at $h:ident
  try ring_nf at $h:ident
  nlinarith [sqrt5_lo, sqrt5_hi, sqrt5_sq]))

/-- A fourth coordinate next to a trace `3/4` or `(5 ± √5)/8` vanishes or completes the trace
to `1`. -/
theorem fourth_arith {t y : ℝ}
    (ht : t = 3 / 4 ∨ t = (5 + Real.sqrt 5) / 8 ∨ t = (5 - Real.sqrt 5) / 8) (hy : IsGAngle y)
    (hs : IsGAngle ((1 - 2 * (t + y)) ^ 2)) (hle : t + y ≤ 1) : y = 0 ∨ t + y = 1 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rcases ht with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | (right; ring_nf; done)
    | (exfalso; linarith)
    | (exfalso; rcases hs with h | h | h | h | h <;> sqrt5_refute h)

/-- If `y` and `y/4` are squared angles other than `1/2`, then `y ∈ {0, 1}`. -/
theorem quarter_arith {y : ℝ} (hy : IsGAngle y) (hq : IsGAngle (y / 4)) : y = 0 ∨ y = 1 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; rcases hq with h | h | h | h | h <;> sqrt5_refute h)

/-! ### A real `H₃` -/

section Four

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V} {e : Fin 3 → V}

theorem h3v_100 (e : Fin 3 → V) : h3v J e 1 0 0 = e 0 := by simp [h3v, fcomb, Fin.sum_univ_three]
theorem h3v_010 (e : Fin 3 → V) : h3v J e 0 1 0 = e 1 := by simp [h3v, fcomb, Fin.sum_univ_three]
theorem h3v_001 (e : Fin 3 → V) : h3v J e 0 0 1 = e 2 := by simp [h3v, fcomb, Fin.sum_univ_three]

theorem IsH3.mem_e (hH : IsH3 J R e) : ∀ i, e i ∈ R
  | 0 => by rw [← h3v_100 (J := J) e]; exact hH.mem _ _ _ (by simp [IsH3Vec])
  | 1 => by rw [← h3v_010 (J := J) e]; exact hH.mem _ _ _ (by simp [IsH3Vec])
  | 2 => by rw [← h3v_001 (J := J) e]; exact hH.mem _ _ _ (by simp [IsH3Vec])

theorem tr_formOf (e : Fin 3 → V) (x : V) :
    (formOf J e x).tr = ∑ i, normSq (J.qinner (e i) x) := by
  simp [Sym3.tr, formOf, Fin.sum_univ_three]

/-- A root with a value `1` on a line of `H₃` is a unit multiple of that line. -/
theorem IsH3.of_hasOne (hH : IsH3 J R e) (hR : IsRootSystem J R) {x : V} (hx : x ∈ R)
    (h : HasOne (formOf J e x)) :
    ∃ a b c : ℝ, a * a + b * b + c * c = 1 ∧ ∃ s : ℍ, normSq s = 1 ∧
      J.qsmul s x = h3v J e a b c := by
  obtain ⟨a, b, c, hv, hq⟩ := h
  rw [← normSq_qinner_h3v] at hq
  have hu := hH.mem a b c hv
  have hxe := eq_qsmul_of_normSq (hR.norm_eq _ hu) (hR.norm_eq _ hx) hq
  refine ⟨a, b, c, ?_, star (J.qinner (h3v J e a b c) x), by rwa [normSq_star], ?_⟩
  · have := hR.qinner_self hu
    rw [qinner_h3v_h3v hH.orth] at this
    simpa using congrArg (·.re) this
  · have h' : J.qsmul (star (J.qinner (h3v J e a b c) x))
        (J.qsmul (J.qinner (h3v J e a b c) x) (h3v J e a b c)) = h3v J e a b c := by
      rw [← mul_qsmul, star_mul_self_of_normSq hq, one_qsmul]
    rwa [← hxe] at h'

theorem IsH3.tr_of_hasOne (hH : IsH3 J R e) (hR : IsRootSystem J R) {x : V} (hx : x ∈ R)
    (h : HasOne (formOf J e x)) : (formOf J e x).tr = 1 := by
  obtain ⟨a, b, c, habc, s, hs, hsx⟩ := hH.of_hasOne hR hx h
  have key : ∀ i, normSq (J.qinner (e i) x) = normSq (J.qinner (e i) (J.qsmul s x)) := fun i => by
    rw [qinner_qsmul_right, normSq.map_mul, hs, one_mul]
  rw [tr_formOf, Fin.sum_univ_three, key, key, key, hsx, ← h3v_100 (J := J) e,
    ← h3v_010 (J := J) e, ← h3v_001 (J := J) e,
    qinner_h3v_h3v hH.orth, qinner_h3v_h3v hH.orth, qinner_h3v_h3v hH.orth]
  simp only [Quaternion.normSq_coe]
  linear_combination habc

/-! ### The trick -/

theorem qinner_qrefl_qrefl' (hR : IsRootSystem J R) {x : V} (hx : x ∈ R) (d b : V) :
    J.qinner b (qrefl J x (qrefl J d x)) =
      ((4 * normSq (J.qinner d x) - 1 : ℝ) : ℍ) * J.qinner b x -
        2 * J.qinner d x * J.qinner b d := by
  rw [qinner_qrefl, qinner_qrefl, qinner_qrefl, hR.qinner_self hx, J.qinner_comm d x,
    mul_assoc (2 : ℍ) (J.qinner d x) (star (J.qinner d x)), Quaternion.self_mul_star]
  push_cast
  rw [show ((4 : ℝ) : ℍ) = 4 by norm_cast]
  noncomm_ring

/-- **A root at trace `3/4`.** A root with trace `3/4`, or with trace `(5 ± √5)/8` and a diagonal
entry `(3 ± √5)/8`, gives a root `x̃` with trace `3/4` such that every vector orthogonal to the
`eᵢ` and to `x` is orthogonal to `x̃`. -/
theorem IsH3.exists_threeq (hH : IsH3 J R e) (hR : IsRootSystem J R) {x : V} (hx : x ∈ R)
    (hc : (formOf J e x).tr = 3 / 4 ∨
      ((formOf J e x).tr = (5 + Real.sqrt 5) / 8 ∧ ((formOf J e x).a = (3 + Real.sqrt 5) / 8 ∨
        (formOf J e x).b = (3 + Real.sqrt 5) / 8 ∨ (formOf J e x).c = (3 + Real.sqrt 5) / 8)) ∨
      ((formOf J e x).tr = (5 - Real.sqrt 5) / 8 ∧ ((formOf J e x).a = (3 - Real.sqrt 5) / 8 ∨
        (formOf J e x).b = (3 - Real.sqrt 5) / 8 ∨ (formOf J e x).c = (3 - Real.sqrt 5) / 8))) :
    ∃ y ∈ R, (formOf J e y).tr = 3 / 4 ∧
      ∀ u, (∀ j, J.qinner u (e j) = 0) → J.qinner u x = 0 → J.qinner u y = 0 := by
  -- the reflection trick at the coordinate `i` with value `g`
  have trick : ∀ (i : Fin 3) (g : ℝ), normSq (J.qinner (e i) x) = g →
      (4 * g - 1) ^ 2 * (formOf J e x).tr + ((4 * g - 3) ^ 2 - (4 * g - 1) ^ 2) * g = 3 / 4 →
      ∃ y ∈ R, (formOf J e y).tr = 3 / 4 ∧
        ∀ u, (∀ j, J.qinner u (e j) = 0) → J.qinner u x = 0 → J.qinner u y = 0 := by
    intro i g hg hval
    refine ⟨_, hR.qrefl_mem _ hx _ (hR.qrefl_mem _ (hH.mem_e i) _ hx), ?_, fun u hu hux => ?_⟩
    · rw [← hval, tr_formOf, tr_formOf, Finset.mul_sum]
      have hj : ∀ j, normSq (J.qinner (e j) (qrefl J x (qrefl J (e i) x))) =
          (4 * g - 1) ^ 2 * normSq (J.qinner (e j) x) +
            if j = i then ((4 * g - 3) ^ 2 - (4 * g - 1) ^ 2) * g else 0 := fun j => by
        rw [qinner_qrefl_qrefl' hR hx, hg, hH.orth]
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, mul_one]
          rw [
            show ((4 * g - 1 : ℝ) : ℍ) * J.qinner (e j) x - 2 * J.qinner (e j) x =
              ((4 * g - 3 : ℝ) : ℍ) * J.qinner (e j) x by
                rw [two_eq_coe, ← sub_mul, ← Quaternion.coe_sub]
                congr 2; ring,
            normSq.map_mul, Quaternion.normSq_coe, hg]
          ring
        · simp only [hji, ite_false, mul_zero, sub_zero, normSq.map_mul, Quaternion.normSq_coe,
            add_zero]
      simp only [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [qinner_qrefl_qrefl' hR hx, hux, hu, mul_zero, mul_zero, sub_zero]
  have h5 := sqrt5_sq
  rcases hc with h | ⟨ht, h⟩ | ⟨ht, h⟩
  · exact ⟨x, hx, h, fun u _ h => h⟩
  · rcases h with h | h | h
    · exact trick 0 _ h (by rw [ht]; h3s)
    · exact trick 1 _ h (by rw [ht]; h3s)
    · exact trick 2 _ h (by rw [ht]; h3s)
  · rcases h with h | h | h
    · exact trick 0 _ h (by rw [ht]; h3s)
    · exact trick 1 _ h (by rw [ht]; h3s)
    · exact trick 2 _ h (by rw [ht]; h3s)

/-! ### The fourth root -/

theorem qinner_signFlip_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (x : V) : J.qinner (f i) (signFlip J f S x) = -J.qinner (f i) x := by
  rw [signFlip, qinner_sub_right, qinner_sum_right,
    Finset.sum_eq_single i (fun j _ hji => by simp [qinner_qsmul_right, hf, Ne.symm hji])
      (fun h => absurd hi h), qinner_qsmul_right, hf, ite_eq_left_iff.mpr (fun h => absurd rfl h),
    mul_one, two_mul]
  abel

theorem fproj_sub {ι : Type*} [Fintype ι] (f : ι → V) (a b : V) :
    fproj J f (a - b) = fproj J f a - fproj J f b := by
  simp only [fproj, fcomb, qinner_sub_right, sub_qsmul, Finset.sum_sub_distrib]

/-- **The fourth root.** For a root `w` with trace `3/4`, the root
`e₄ = r_w(w - 2 ∑ ⟨eᵢ, w⟩ eᵢ) = 2(w - ∑ ⟨eᵢ, w⟩ eᵢ)` is orthogonal to the `eᵢ`, and
`⟨e₄, w⟩ = 1/2`. -/
theorem IsH3.fourth (hH : IsH3 J R e) (hR : IsRootSystem J R) {w : V} (hw : w ∈ R)
    (htw : (formOf J e w).tr = 3 / 4) :
    qrefl J w (signFlip J e Finset.univ w) ∈ R ∧
      (∀ i, J.qinner (e i) (qrefl J w (signFlip J e Finset.univ w)) = 0) ∧
      J.qinner (qrefl J w (signFlip J e Finset.univ w)) w = ((1 / 2 : ℝ) : ℍ) := by
  have hsf := qinner_signFlip (f := e) hR Finset.univ hw
  rw [← tr_formOf, htw, show (1 - 2 * (3 / 4 : ℝ)) = -1 / 2 by norm_num] at hsf
  have h2 : (2 : ℍ) * ((-1 / 2 : ℝ) : ℍ) = -1 := by
    rw [two_eq_coe, ← Quaternion.coe_mul]; norm_num
  refine ⟨hR.qrefl_mem _ hw _ (signFlip_mem hH.orth hR hH.mem_e _ hw), fun i => ?_, ?_⟩
  · rw [qinner_qrefl, qinner_signFlip_of_mem hH.orth (Finset.mem_univ i), hsf, h2]
    noncomm_ring
  · rw [J.qinner_comm, qinner_qrefl, hR.qinner_self hw, hsf, h2, mul_one, sub_neg_eq_add,
      ← Quaternion.coe_one, ← Quaternion.coe_add, Quaternion.star_coe]
    norm_num

/-- The orthonormal family `e₁, e₂, e₃, e₄`. -/
noncomputable def frame4 (e : Fin 3 → V) (e₄ : V) : Fin 4 → V := ![e 0, e 1, e 2, e₄]

section Frame4

variable (hH : IsH3 J R e) (hR : IsRootSystem J R)
  (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {w e₄ : V} (hw : w ∈ R)
  (hw3 : (formOf J e w).tr = 3 / 4) (he₄ : e₄ ∈ R) (he₄o : ∀ i, J.qinner (e i) e₄ = 0)
  (hwe : J.qinner e₄ w = ((1 / 2 : ℝ) : ℍ))

include hH hR he₄ he₄o in
theorem frame4_orth : ∀ i j, J.qinner (frame4 e e₄ i) (frame4 e e₄ j) = if i = j then 1 else 0 := by
  have h4 : ∀ i, J.qinner e₄ (e i) = 0 := fun i => by rw [J.qinner_comm, he₄o, star_zero]
  have h44 := hR.qinner_self he₄
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame4, hH.orth, he₄o, h4, h44]

include hH he₄ in
theorem frame4_mem : ∀ i, frame4 e e₄ i ∈ R := by
  intro i
  fin_cases i <;> simp [frame4, hH.mem_e, he₄]

theorem sum_frame4 (x : V) :
    ∑ i, normSq (J.qinner (frame4 e e₄ i) x) =
      (formOf J e x).tr + normSq (J.qinner e₄ x) := by
  simp [frame4, Fin.sum_univ_four, tr_formOf, Fin.sum_univ_three, add_assoc]

include hH hR hno he₄ he₄o in
/-- The fourth coordinate of a root with trace `3/4` or `(5 ± √5)/8` vanishes or completes the
trace to `1`. -/
theorem fourth_cases {x : V} (hx : x ∈ R)
    (ht : (formOf J e x).tr = 3 / 4 ∨ (formOf J e x).tr = (5 + Real.sqrt 5) / 8 ∨
      (formOf J e x).tr = (5 - Real.sqrt 5) / 8) :
    normSq (J.qinner e₄ x) = 0 ∨ (formOf J e x).tr + normSq (J.qinner e₄ x) = 1 := by
  have hf := frame4_orth hH hR he₄ he₄o
  have hp := isGAngle_partial hR hno hf (frame4_mem hH he₄) Finset.univ hx
  rw [sum_frame4] at hp
  have hle := sum_normSq_le hf x
  rw [sum_frame4, hR.norm_eq x hx, one_pow] at hle
  exact fourth_arith ht (isGAngle_of_isAngle (hR.angle _ he₄ _ hx) (hno _ he₄ _ hx)) hp hle

include hH hR he₄ he₄o in
/-- A root lies in the span of the frame if its coordinates there sum to `1`. -/
theorem fproj_frame4_eq {x : V} (hx : x ∈ R)
    (h : (formOf J e x).tr + normSq (J.qinner e₄ x) = 1) : fproj J (frame4 e e₄) x = x := by
  have := norm_sub_fproj_sq (frame4_orth hH hR he₄ he₄o) x
  rw [sum_frame4, h, hR.norm_eq x hx] at this
  have h0 : ‖x - fproj J (frame4 e e₄) x‖ = 0 := by nlinarith [norm_nonneg (x - fproj J (frame4 e e₄) x)]
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

theorem normSq_half : normSq (((1 / 2 : ℝ) : ℍ)) = 1 / 4 := by
  rw [Quaternion.normSq_coe]; norm_num

include hH hR hno hw hw3 he₄ he₄o hwe in
/-- A root orthogonal to `e₁, e₂, e₃` has the fourth coordinate `0` or `1`. -/
theorem fourth_of_perp {x : V} (hx : x ∈ R) (h0 : ∀ i, J.qinner (e i) x = 0) :
    normSq (J.qinner e₄ x) = 0 ∨ normSq (J.qinner e₄ x) = 1 := by
  have hW := fproj_frame4_eq hH hR he₄ he₄o hw
    (by rw [hw3, hwe, normSq_half]; norm_num)
  have e1 : J.qinner w x = J.qinner e₄ x * ((1 / 2 : ℝ) : ℍ) := by
    rw [← hW, fproj, qinner_fcomb_left, Fin.sum_univ_four]
    simp [frame4, h0, hwe]
  have ha := isGAngle_of_isAngle (hR.angle _ hw _ hx) (hno _ hw _ hx)
  rw [e1, normSq.map_mul, normSq_half, mul_one_div] at ha
  exact quarter_arith (isGAngle_of_isAngle (hR.angle _ he₄ _ hx) (hno _ he₄ _ hx)) ha

include hH hR hno hw hw3 he₄ he₄o hwe in
/-- A root `w'` in the span of the frame with fourth coordinate of squared length `1/4` is
orthogonal to every root `x̃` with trace `3/4` and fourth coordinate `0`. -/
theorem orth_of_frame4 {w' : V} (hw' : w' ∈ R)
    (hw'1 : (formOf J e w').tr + normSq (J.qinner e₄ w') = 1)
    (hw'e : normSq (J.qinner e₄ w') = 1 / 4) {y : V} (hy : y ∈ R) (hy3 : (formOf J e y).tr = 3 / 4)
    (hye : J.qinner e₄ y = 0) : J.qinner y w' = 0 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have hf := frame4_orth hH hR he₄ he₄o
  set s := qrefl J y w' with hsdef
  have hs : s ∈ R := hR.qrefl_mem _ hy _ hw'
  have hes : J.qinner e₄ s = J.qinner e₄ w' := by
    rw [hsdef, qinner_qrefl, hye, mul_zero, sub_zero]
  -- the reflected root lies in the span of the frame
  have hs1 : (formOf J e s).tr + normSq (J.qinner e₄ s) = 1 := by
    have hle := sum_normSq_le hf s
    rw [sum_frame4, hR.norm_eq s hs, one_pow] at hle
    rw [hes, hw'e] at hle ⊢
    rcases (hH.form hR hno hs).cases with ⟨ha, hb, hc⟩ | h | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩
    · exfalso
      have h0 : ∀ i, J.qinner (e i) s = 0 := fun i => by
        rw [← normSq_eq_zero]
        fin_cases i
        exacts [ha, hb, hc]
      rcases fourth_of_perp hH hR hno hw hw3 he₄ he₄o hwe hs h0 with h | h <;>
        rw [hes, hw'e] at h <;> norm_num at h
    · rw [hH.tr_of_hasOne hR hs h] at hle; linarith
    all_goals
      rcases fourth_cases hH hR hno he₄ he₄o hs (by simp only [ht]; norm_num) with h | h <;>
        rw [hes, hw'e] at h
      · norm_num at h
      · exact h
  -- compare the parts outside the span
  have hW' := fproj_frame4_eq hH hR he₄ he₄o hw' hw'1
  have hS := fproj_frame4_eq hH hR he₄ he₄o hs hs1
  set c := 2 * J.qinner y w'
  have hcy : J.qsmul c y = w' - s := by rw [hsdef, qrefl]; abel
  have key := norm_sub_fproj_sq hf (J.qsmul c y)
  rw [hcy, fproj_sub, hW', hS, sub_self, norm_zero, ← hcy, sum_frame4] at key
  simp only [formOf, Sym3.tr, qinner_qsmul_right, normSq.map_mul] at key
  have hn : ‖c‖ ^ 2 = normSq c := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  rw [norm_qsmul, hR.norm_eq y hy, mul_one, hn, hye, _root_.map_zero, mul_zero, add_zero] at key
  have h3 : normSq (J.qinner (e 0) y) + normSq (J.qinner (e 1) y) + normSq (J.qinner (e 2) y) =
      3 / 4 := hy3
  have hc0 : normSq c = 0 := by nlinarith
  rw [normSq_eq_zero] at hc0
  exact (mul_eq_zero.mp hc0).resolve_left (by
    rw [two_eq_coe]; exact fun h => absurd (Quaternion.coe_injective h) (by norm_num))

include hH hR hno in
/-- A root with trace `3/4` has two nonzero coordinates. -/
theorem IsH3.pattern {x : V} (hx : x ∈ R) (ht : (formOf J e x).tr = 3 / 4) :
    ((formOf J e x).a ≠ 0 ∧ (formOf J e x).b ≠ 0) ∨ ((formOf J e x).a ≠ 0 ∧ (formOf J e x).c ≠ 0) ∨
      ((formOf J e x).b ≠ 0 ∧ (formOf J e x).c ≠ 0) := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  rcases (hH.form hR hno hx).cases with ⟨ha, hb, hc⟩ | h | ⟨-, h⟩ | ⟨ht', -⟩ | ⟨ht', -⟩
  · simp only [Sym3.tr, ha, hb, hc] at ht; norm_num at ht
  · rw [hH.tr_of_hasOne hR hx h] at ht; norm_num at ht
  · exact h
  all_goals rw [ht] at ht'; linarith

include hH hR hno hw hw3 he₄ he₄o hwe in
/-- **Every root lies in the span of `e₁, …, e₄` or is orthogonal to it.** -/
theorem frame4_cases {x : V} (hx : x ∈ R) :
    (formOf J e x).tr + normSq (J.qinner e₄ x) = 0 ∨
      (formOf J e x).tr + normSq (J.qinner e₄ x) = 1 := by
  have hlo := sqrt5_lo
  have hhi := sqrt5_hi
  have hf := frame4_orth hH hR he₄ he₄o
  have hle := sum_normSq_le hf x
  rw [sum_frame4, hR.norm_eq x hx, one_pow] at hle
  have hy0 : 0 ≤ normSq (J.qinner e₄ x) := Quaternion.normSq_nonneg
  -- a root of trace `3/4` or `(5 ± √5)/8` cannot have fourth coordinate `0`
  have bad : ((formOf J e x).tr = 3 / 4 ∨
      ((formOf J e x).tr = (5 + Real.sqrt 5) / 8 ∧ ((formOf J e x).a = (3 + Real.sqrt 5) / 8 ∨
        (formOf J e x).b = (3 + Real.sqrt 5) / 8 ∨ (formOf J e x).c = (3 + Real.sqrt 5) / 8)) ∨
      ((formOf J e x).tr = (5 - Real.sqrt 5) / 8 ∧ ((formOf J e x).a = (3 - Real.sqrt 5) / 8 ∨
        (formOf J e x).b = (3 - Real.sqrt 5) / 8 ∨ (formOf J e x).c = (3 - Real.sqrt 5) / 8))) →
      normSq (J.qinner e₄ x) ≠ 0 := by
    intro hc h0
    obtain ⟨y, hy, hy3, hperp⟩ := hH.exists_threeq hR hx hc
    have hye : J.qinner e₄ y = 0 :=
      hperp e₄ (fun j => by rw [J.qinner_comm, he₄o, star_zero]) (normSq_eq_zero.mp h0)
    have hwe' : normSq (J.qinner e₄ w) = 1 / 4 := by rw [hwe, normSq_half]
    have hyw := orth_of_frame4 hH hR hno hw hw3 he₄ he₄o hwe hw
      (by rw [hw3, hwe']; norm_num) hwe' hy hy3 hye
    -- reflect `w` in the `eᵢ`
    have prod : ∀ i, normSq (J.qinner (e i) w) * normSq (J.qinner (e i) y) = 0 := fun i => by
      have hsf : qrefl J (e i) w = signFlip J e {i} w := by
        simp [qrefl, signFlip]
      have hwi : qrefl J (e i) w ∈ R := hR.qrefl_mem _ (hH.mem_e i) _ hw
      have htr : (formOf J e (qrefl J (e i) w)).tr = (formOf J e w).tr := by
        rw [tr_formOf, tr_formOf]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsf]
        by_cases hji : j = i
        · rw [hji, qinner_signFlip_of_mem hH.orth (Finset.mem_singleton_self i), normSq_neg]
        · rw [qinner_signFlip_of_notMem hH.orth (by simpa using hji)]
      have h4 : J.qinner e₄ (qrefl J (e i) w) = J.qinner e₄ w := by
        rw [qinner_qrefl, J.qinner_comm (e i) e₄, he₄o, star_zero, mul_zero, sub_zero]
      have := orth_of_frame4 hH hR hno hw hw3 he₄ he₄o hwe hwi
        (by rw [htr, h4, hw3, hwe']; norm_num) (by rw [h4, hwe']) hy hy3 hye
      rw [qinner_qrefl, hyw, zero_sub, neg_eq_zero] at this
      have h2 : (2 : ℍ) ≠ 0 := by
        rw [two_eq_coe]; exact fun h => absurd (Quaternion.coe_injective h) (by norm_num)
      rcases mul_eq_zero.mp this with h | h
      · rw [(mul_eq_zero.mp h).resolve_left h2, _root_.map_zero, zero_mul]
      · rw [J.qinner_comm y (e i), h, star_zero, _root_.map_zero, mul_zero]
    have p0 := prod 0
    have p1 := prod 1
    have p2 := prod 2
    rcases hH.pattern hR hno hw hw3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases hH.pattern hR hno hy hy3 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [formOf] at a1 a2 b1 b2 <;>
    first
      | exact mul_ne_zero a1 b1 p0
      | exact mul_ne_zero a2 b1 p1
      | exact mul_ne_zero a2 b2 p2
      | exact mul_ne_zero a1 b2 p1
  rcases (hH.form hR hno hx).cases with ⟨ha, hb, hc⟩ | h | h | h | h
  · have h0 : ∀ i, J.qinner (e i) x = 0 := fun i => by
      rw [← normSq_eq_zero]
      fin_cases i
      exacts [ha, hb, hc]
    have htr : (formOf J e x).tr = 0 := by simp only [Sym3.tr, ha, hb, hc]; norm_num
    rcases fourth_of_perp hH hR hno hw hw3 he₄ he₄o hwe hx h0 with h | h <;> rw [htr, h] <;>
      norm_num
  · rw [hH.tr_of_hasOne hR hx h] at hle ⊢
    right; linarith
  all_goals
    rcases fourth_cases hH hR hno he₄ he₄o hx (by simp only [h.1]; norm_num) with h' | h'
    · exact absurd h' (bad (by tauto))
    · exact Or.inr h'

end Frame4

/-- A root with trace strictly between `0` and `1` with respect to a real `H₃` gives a root with
trace `3/4`. -/
theorem IsH3.exists_three_quarter (hH : IsH3 J R e) (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {z : V} (hz : z ∈ R)
    (h0 : 0 < (formOf J e z).tr) (h1 : (formOf J e z).tr < 1) :
    ∃ w ∈ R, (formOf J e w).tr = 3 / 4 := by
  obtain ⟨w, hw, hw3, -⟩ : ∃ y ∈ R, (formOf J e y).tr = 3 / 4 ∧
      ∀ u, (∀ j, J.qinner u (e j) = 0) → J.qinner u z = 0 → J.qinner u y = 0 := by
    rcases (hH.form hR hno hz).cases with ⟨ha, hb, hc⟩ | h | h | h | h
    · simp only [Sym3.tr, ha, hb, hc] at h0; norm_num at h0
    · rw [hH.tr_of_hasOne hR hz h] at h1; norm_num at h1
    all_goals exact hH.exists_threeq hR hz (by tauto)
  exact ⟨w, hw, hw3⟩

/-- **An orthonormal frame of four roots.** If some root has trace strictly between `0` and `1`
with respect to a real `H₃`, then there are four orthonormal roots such that every root lies in
their span or is orthogonal to them. -/
theorem IsH3.exists_frame4 (hH : IsH3 J R e) (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {z : V} (hz : z ∈ R)
    (h0 : 0 < (formOf J e z).tr) (h1 : (formOf J e z).tr < 1) :
    ∃ f : Fin 4 → V, (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧ (∀ i, f i ∈ R) ∧
      ∀ x ∈ R, ∑ i, normSq (J.qinner (f i) x) = 0 ∨ ∑ i, normSq (J.qinner (f i) x) = 1 := by
  obtain ⟨w, hw, hw3⟩ := hH.exists_three_quarter hR hno hz h0 h1
  obtain ⟨he₄, he₄o, hwe⟩ := hH.fourth hR hw hw3
  refine ⟨frame4 e _, frame4_orth hH hR he₄ he₄o, frame4_mem hH he₄, fun x hx => ?_⟩
  rw [sum_frame4]
  exact frame4_cases hH hR hno hw hw3 he₄ he₄o hwe hx

/-! ### Groups -/

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

open End UnitaryGroup in
/-- **A mixed root.** Let `G` be a symplectic reflection group acting primitively on `V` with
`dim_ℂ V > 4`, such that no two roots of reflections of order two have the squared angle `1/2`.
If these roots contain a real `H₃`, then some root has trace strictly between `0` and `1`. -/
theorem IsH3.exists_mixed (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    (hH : IsH3 J (roots2 J G) e) :
    ∃ z ∈ roots2 J G, 0 < (formOf J e z).tr ∧ (formOf J e z).tr < 1 := by
  have hR := isRootSystem_roots2 hG hprim hV
  rcases fproj_eq_or_mixed hG hprim hV hH.orth with hspan | ⟨z, hz, h0, h1⟩
  · -- every root lies on a line of `H₃`, so the coordinates are complex
    exfalso
    refine false_of_complex hG hprim hV hH.orth hspan fun x hx => ?_
    have htr : (formOf J e x).tr = 1 := by
      rw [tr_formOf]; exact sum_eq_of_fproj hH.orth hR hx (hspan x)
    have hone : HasOne (formOf J e x) := by
      rcases (hH.form hR hno hx).cases with ⟨ha, hb, hc⟩ | h | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩
      · simp [Sym3.tr, ha, hb, hc] at htr
      · exact h
      all_goals rw [htr] at ht; linarith [sqrt5_lo, sqrt5_hi]
    obtain ⟨a, b, c, -, s, hs, hsx⟩ := hH.of_hasOne hR hx hone
    refine ⟨s, hs, fun i => ?_⟩
    rw [hsx, h3v, qinner_fcomb hH.orth]
    fin_cases i <;> simp [IsCx]
  · rw [← tr_formOf] at h0 h1
    exact ⟨z, hz, h0, h1⟩

open End UnitaryGroup in
/-- **A real `H₃` forces rank four.** Let `G` be a symplectic reflection group acting primitively
on `V` with `dim_ℂ V > 4`, such that no two roots of reflections of order two have the squared
angle `1/2`. If these roots contain a real `H₃`, then `dim_ℂ V = 8`. -/
theorem finrank_eq_eight_of_isH3 (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    (hH : IsH3 J (roots2 J G) e) : finrank ℂ V = 8 := by
  have hR := isRootSystem_roots2 hG hprim hV
  obtain ⟨z, hz, h0, h1⟩ := hH.exists_mixed hG hprim hV hno
  obtain ⟨f, hf, -, hcases⟩ := hH.exists_frame4 hR hno hz h0 h1
  have hle : 8 ≤ finrank ℂ V := by simpa using card_le_finrank hf
  rcases fproj_eq_or_mixed hG hprim hV hf with hspan | ⟨x, hx, h0, h1⟩
  · have := finrank_le_of_fproj hspan
    simp only [Fintype.card_fin] at this
    omega
  · rcases hcases x hx with h | h <;> linarith

open End UnitaryGroup in
/-- **Golden roots force rank four.** Let `G` be a symplectic reflection group acting primitively
on `V` with `dim_ℂ V > 4`, such that no two roots of reflections of order two have the squared
angle `1/2`. If two of these roots have the squared angle `(3 + √5)/8`, then `dim_ℂ V = 8`. -/
theorem finrank_eq_eight_of_golden (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) : finrank ℂ V = 8 := by
  obtain ⟨e, hH⟩ := exists_isH3_of_not_isPure (isRootSystem_roots2 hG hprim hV) hno
    isPureUnit_qI (not_isPure hG hprim hV hno ha hb hab)
  exact finrank_eq_eight_of_isH3 hG hprim hV hno hH

end Four

end SymplecticReflectionGroup
