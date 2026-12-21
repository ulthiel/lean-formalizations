/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.FrameCoords

/-!
# The axis map `ℍ² → ℝ⁵`

For `w = (w₀, w₁) ∈ ℍ²` let `axis w = (|w₀|² - |w₁|², 2 w̄₀ w₁) ∈ ℝ × ℍ = ℝ⁵`. It is invariant
under left multiplication by units, so it is a function of the quaternionic line `ℍ w`. For
`w, w'` it satisfies `⟨axis w, axis w'⟩ = 2 |⟨w, w'⟩|² - |w|² |w'|²`
(`SymplecticReflectionGroup.dot_axis`). So for unit vectors the inner product of the axes is
`2c - 1`, where `c` is the angle of the two lines. The reflection `b ↦ b - 2 ⟨a, b⟩ a` in a unit
vector `a` becomes `y ↦ 2 ⟨axis a, y⟩ axis a - y` on axes (`SymplecticReflectionGroup.axis_refl`),
the negative of the reflection of `ℝ⁵` in `axis a`.

A `2 × 2` matrix `M` over `ℍ` acts on row vectors by `w ↦ w M`. The axis of `w` is read off from
the hermitian matrix `(w̄ᵢ wⱼ) = (|w|²/2) 1 + (1/2) ŷ` with `ŷ = [[t, h], [h̄, -t]]` for
`y = axis w = (t, h)`, and `(w M)` has the matrix `Mᴴ (w̄ᵢ wⱼ) M`. So if `Mᴴ M = 1`, then
`axis (w M) = ρ(M) (axis w)` for the linear map `ρ(M) y = read (Mᴴ ŷ M)`
(`SymplecticReflectionGroup.axis_vecMul`). If also `M Mᴴ = 1`, then `ρ(M)` is orthogonal
(`SymplecticReflectionGroup.dot_rho`), by the Clifford relation `ŷ ŷ' + ŷ' ŷ = 2 ⟨y, y'⟩`. This is
the classical homomorphism `Sp(2) → SO(5)`.

The axis map is the basis of the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The computations are our own.
-/

@[expose] public section

open Quaternion

/-- Expansion of quaternion expressions into real components. -/
macro "qexpand" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Quaternion.re_mul, Quaternion.imI_mul,
  Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
  Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
  Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star,
  Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
  Quaternion.imJ_coe, Quaternion.imK_coe, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
  QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, normSq_def'] $(loc)?)

namespace SymplecticReflectionGroup

/-- The axis `(|w₀|² - |w₁|², 2 w̄₀ w₁) ∈ ℝ⁵` of `w ∈ ℍ²`. -/
noncomputable def axis (w : Fin 2 → ℍ) : Fin 5 → ℝ :=
  ![normSq (w 0) - normSq (w 1), 2 * (star (w 0) * w 1).re, 2 * (star (w 0) * w 1).imI,
    2 * (star (w 0) * w 1).imJ, 2 * (star (w 0) * w 1).imK]

/-- The standard inner product of `ℝ⁵`. -/
def dot (y y' : Fin 5 → ℝ) : ℝ := ∑ i, y i * y' i

theorem dot_axis (w w' : Fin 2 → ℍ) :
    dot (axis w) (axis w') =
      2 * normSq (cinner w w') - (normSq (w 0) + normSq (w 1)) * (normSq (w' 0) + normSq (w' 1)) := by
  simp only [dot, axis, cinner, Fin.sum_univ_five, Fin.sum_univ_two, normSq_def']
  simp [Matrix.cons_val]
  ring

theorem star_mul_cinner_mul_add_star_mul_star_cinner_mul (a b : Fin 2 → ℍ) :
    star (b 0) * cinner a b * a 1 + star (a 0) * star (cinner a b) * b 1 =
      ((normSq (a 0) + normSq (a 1) : ℝ) : ℍ) * (star (b 0) * b 1) +
        ((normSq (b 0) + normSq (b 1) : ℝ) : ℍ) * (star (a 0) * a 1) := by
  simp only [cinner, Fin.sum_univ_two]
  ext <;> qexpand <;> ring

theorem re_star_mul_cinner_mul_sub_re_star_mul_cinner_mul (a b : Fin 2 → ℍ) :
    (star (b 0) * cinner a b * a 0).re - (star (b 1) * cinner a b * a 1).re =
      normSq (a 0) * normSq (b 0) - normSq (a 1) * normSq (b 1) := by
  simp only [cinner, Fin.sum_univ_two]
  qexpand
  ring

theorem axis_refl (a b : Fin 2 → ℍ) (ha : normSq (a 0) + normSq (a 1) = 1) :
    axis (fun i => b i - 2 * cinner a b * a i) =
      fun k => 2 * dot (axis a) (axis b) * axis a k - axis b k := by
  have k01 := star_mul_cinner_mul_add_star_mul_star_cinner_mul a b
  have k00 := re_star_mul_cinner_mul_sub_re_star_mul_cinner_mul a b
  rw [dot_axis, ha]
  generalize cinner a b = s at k01 k00 ⊢
  rw [ha] at k01
  have e := congrArg (fun q : ℍ => (q.re, q.imI, q.imJ, q.imK)) k01
  simp only [Prod.mk.injEq] at e
  qexpand at ha k00 e
  obtain ⟨e1, e2, e3, e4⟩ := e
  funext k
  fin_cases k
  · simp [axis]
    qexpand
    linear_combination (-4 : ℝ) * k00 - 2 * ((b 0).re ^ 2 + (b 0).imI ^ 2 + (b 0).imJ ^ 2 +
      (b 0).imK ^ 2 - ((b 1).re ^ 2 + (b 1).imI ^ 2 + (b 1).imJ ^ 2 + (b 1).imK ^ 2)) * ha
  · simp [axis]
    qexpand
    linear_combination (-4 : ℝ) * e1
  · simp [axis]
    qexpand
    linear_combination (-4 : ℝ) * e2
  · simp [axis]
    qexpand
    linear_combination (-4 : ℝ) * e3
  · simp [axis]
    qexpand
    linear_combination (-4 : ℝ) * e4

/-! ### Quaternionic matrices

A `2 × 2` matrix `M` over `ℍ` acts on row vectors, `w ↦ w M`; this commutes with left
multiplication by quaternions. It preserves `⟨·, ·⟩` if `M Mᴴ = 1`. -/

open Matrix

/-- The hermitian matrix `(w̄ᵢ wⱼ)` of `w ∈ ℍ²`. -/
def hm (w : Fin 2 → ℍ) : Matrix (Fin 2) (Fin 2) ℍ := of fun i j => star (w i) * w j

theorem hm_vecMul (w : Fin 2 → ℍ) (M : Matrix (Fin 2) (Fin 2) ℍ) :
    hm (w ᵥ* M) = Mᴴ * hm w * M := by
  refine Matrix.ext fun i j => ?_
  simp only [hm, of_apply, vecMul, dotProduct, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_two, star_add, star_mul]
  noncomm_ring

/-- The traceless hermitian matrix `[[t, h], [h̄, -t]]` of `y = (t, h) ∈ ℝ × ℍ`. -/
def hatL : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℍ where
  toFun y := !![(y 0 : ℍ), ⟨y 1, y 2, y 3, y 4⟩; star ⟨y 1, y 2, y 3, y 4⟩, ((-y 0 : ℝ) : ℍ)]
  map_add' y y' := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> ext <;> simp <;> ring
  map_smul' c y := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> ext <;> simp [Algebra.smul_def]

/-- Reading off `y` from `[[t, h], [h̄, -t]]`. -/
noncomputable def readL : Matrix (Fin 2) (Fin 2) ℍ →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun H := ![(H 0 0 - H 1 1).re / 2, (H 0 1).re, (H 0 1).imI, (H 0 1).imJ, (H 0 1).imK]
  map_add' H H' := by
    funext k; fin_cases k <;> simp; ring
  map_smul' c H := by
    funext k; fin_cases k <;> simp [Algebra.smul_def]; ring

theorem readL_hatL (y : Fin 5 → ℝ) : readL (hatL y) = y := by
  funext k; fin_cases k <;> simp [readL, hatL]

theorem readL_one : readL 1 = 0 := by
  funext k; fin_cases k <;> simp [readL]

theorem hm_eq (w : Fin 2 → ℍ) :
    hm w = ((normSq (w 0) + normSq (w 1)) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) +
      (1 / 2 : ℝ) • hatL (axis w) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [hm, hatL, axis] <;> (try rw [normSq_def', normSq_def']) <;> ring

theorem axis_eq_readL (w : Fin 2 → ℍ) : axis w = (2 : ℝ) • readL (hm w) := by
  rw [hm_eq, map_add, map_smul, map_smul, readL_one, readL_hatL, smul_zero, zero_add, smul_smul]
  norm_num

/-- The action `y ↦ read (Mᴴ ŷ M)` of `M` on `ℝ⁵`. -/
noncomputable def rho (M : Matrix (Fin 2) (Fin 2) ℍ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  readL ∘ₗ (LinearMap.mulLeft ℝ Mᴴ ∘ₗ LinearMap.mulRight ℝ M) ∘ₗ hatL

theorem rho_apply (M : Matrix (Fin 2) (Fin 2) ℍ) (y : Fin 5 → ℝ) :
    rho M y = readL (Mᴴ * hatL y * M) := by
  simp [rho, mul_assoc]

/-- **Equivariance.** -/
theorem axis_vecMul (w : Fin 2 → ℍ) {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : Mᴴ * M = 1) :
    axis (w ᵥ* M) = rho M (axis w) := by
  rw [axis_eq_readL, hm_vecMul, hm_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, hM, mul_smul_comm, smul_mul_assoc, map_add, map_smul, map_smul, readL_one,
    smul_zero, zero_add, smul_smul, rho_apply]
  norm_num

theorem cinner_vecMul (w w' : Fin 2 → ℍ) {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) :
    cinner (w ᵥ* M) (w' ᵥ* M) = cinner w w' := by
  have h : cinner (w ᵥ* M) (w' ᵥ* M) = ∑ k, ∑ l, w' k * (M * Mᴴ) k l * star (w l) := by
    simp only [cinner, vecMul, dotProduct, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, star_add, star_mul]
    noncomm_ring
  rw [h, hM]
  simp [cinner, Fin.sum_univ_two, Matrix.one_apply]

theorem re_trace_mul_comm (A B : Matrix (Fin 2) (Fin 2) ℍ) :
    (trace (A * B)).re = (trace (B * A)).re := by
  simp only [trace, diag, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_add]
  rw [re_mul_comm (A 0 0), re_mul_comm (A 0 1), re_mul_comm (A 1 0), re_mul_comm (A 1 1)]
  ring

/-- **The Clifford relation** `ŷ ŷ' + ŷ' ŷ = 2 ⟨y, y'⟩`. -/
theorem hatL_mul_add (y y' : Fin 5 → ℝ) :
    hatL y * hatL y' + hatL y' * hatL y = (2 * dot y y') • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hatL, dot, Fin.sum_univ_five] <;> ring

theorem hatL_conjTranspose (y : Fin 5 → ℝ) : (hatL y)ᴴ = hatL y := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hatL]

theorem hatL_apply (y : Fin 5 → ℝ) :
    hatL y = !![(y 0 : ℍ), ⟨y 1, y 2, y 3, y 4⟩; star ⟨y 1, y 2, y 3, y 4⟩, ((-y 0 : ℝ) : ℍ)] :=
  rfl

theorem readL_apply (H : Matrix (Fin 2) (Fin 2) ℍ) :
    readL H = ![(H 0 0 - H 1 1).re / 2, (H 0 1).re, (H 0 1).imI, (H 0 1).imJ, (H 0 1).imK] :=
  rfl

/-- A hermitian matrix with real trace `0` is `ŷ` for `y = read H`. -/
theorem hatL_readL {H : Matrix (Fin 2) (Fin 2) ℍ} (hH : Hᴴ = H) (ht : (trace H).re = 0) :
    hatL (readL H) = H := by
  have e : ∀ i j, star (H j i) = H i j := fun i j => by
    simpa using congrFun (congrFun hH i) j
  have c : ∀ i, (H i i).imI = 0 ∧ (H i i).imJ = 0 ∧ (H i i).imK = 0 := fun i => by
    have h := e i i
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun q : ℍ => q.imI) h; simp at this; linarith
    · have := congrArg (fun q : ℍ => q.imJ) h; simp at this; linarith
    · have := congrArg (fun q : ℍ => q.imK) h; simp at this; linarith
  simp only [trace, diag, Fin.sum_univ_two, Quaternion.re_add] at ht
  rw [hatL_apply, readL_apply]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · ext
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.zero_eta, Quaternion.re_coe, Quaternion.re_sub]
      linarith
    all_goals simp [(c 0).1, (c 0).2.1, (c 0).2.2, -Quaternion.coe_div, -Quaternion.coe_sub]
  · ext <;> simp
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [← e 0 1]; ext <;> simp
  · ext
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.mk_one, Quaternion.re_coe,
        Quaternion.re_sub]
      linarith
    all_goals simp [(c 1).1, (c 1).2.1, (c 1).2.2, -Quaternion.coe_div, -Quaternion.coe_sub]

theorem hatL_rho (y : Fin 5 → ℝ) {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) :
    hatL (rho M y) = Mᴴ * hatL y * M := by
  rw [rho_apply]
  apply hatL_readL
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hatL_conjTranspose,
      mul_assoc]
  · rw [mul_assoc, re_trace_mul_comm, mul_assoc, hM, mul_one]
    simp [trace, hatL]

/-- **`ρ(M)` is orthogonal** for `M Mᴴ = Mᴴ M = 1`. -/
theorem dot_rho (y y' : Fin 5 → ℝ) {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1)
    (hM' : Mᴴ * M = 1) : dot (rho M y) (rho M y') = dot y y' := by
  have h := hatL_mul_add (rho M y) (rho M y')
  rw [hatL_rho y hM, hatL_rho y' hM] at h
  have e : Mᴴ * hatL y * M * (Mᴴ * hatL y' * M) + Mᴴ * hatL y' * M * (Mᴴ * hatL y * M) =
      Mᴴ * (hatL y * hatL y' + hatL y' * hatL y) * M := by
    simp only [Matrix.mul_add, Matrix.add_mul, ← mul_assoc]
    rw [mul_assoc (Mᴴ * hatL y) M Mᴴ, hM, mul_one, mul_assoc (Mᴴ * hatL y') M Mᴴ, hM, mul_one]
  rw [e, hatL_mul_add, mul_smul_comm, smul_mul_assoc, mul_one, hM'] at h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℍ => (A 0 0).re) h
  simp at this
  linarith
