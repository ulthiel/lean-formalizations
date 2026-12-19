/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystems

/-!
# The quaternionic `3`-system of `36` lines

Let `R` be a quaternionic `3`-system (`SymplecticReflectionGroup.IsThreeSystem`) with a
configuration `a, b, c, d` (`SymplecticReflectionGroup.IsThreeSystem.HasConfig`): `b, c, d` are
neighbours of `a`, `2 ⟨c, d⟩ = 0`, and the values `x = 2 ⟨b, c⟩`, `y = 2 ⟨b, d⟩` are
non-commuting sixth roots of unity with `Re (x̄ y) = 0`. This file shows that the roots of `R` in
the quaternionic span of `a, b, c, d` form a system of `36` lines, and describes it explicitly.

Used for the case of angles in `{0, 1/4, 1}` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which leads to the systems `S₁` and
`U`. The arguments are our own.

## Normalization

The quaternions `x + y - 1`, `x y - y` and `x - x y` satisfy the relations of `i, j, k`, so the
pair `x, y` is conjugate to `e₁ = (1 + i + j + k)/2`, `e₂ = (1 + i - j - k)/2`
(`SymplecticReflectionGroup.exists_conj_sixth`). A conjugating quaternion is
`q_v = v - I v i - J v j - K v k` for a suitable `v ∈ {1, i, j, k}`; this is an elementary case
of the Skolem–Noether theorem. Multiplying `a, b, c, d` by a unit quaternion conjugates all inner
products, so the Gram matrix becomes `SymplecticReflectionGroup.sGram`
(`SymplecticReflectionGroup.IsThreeSystem.exists_isSConfig`).

## The `36` lines

For the normalized configuration the vectors `a`, `d - c*`, `X(b, c*) - X(b*, d)` and
`X(b, c) - X(b*, d*)` (with partners `p* = -a - p` and the reflected roots `X(P, Q)`) form an
orthonormal frame in `R` (`SymplecticReflectionGroup.IsSConfig.frame_orth`,
`SymplecticReflectionGroup.IsSConfig.mem_frame`). In frame coordinates, `-a - c`, `b`,
`X(b, c*)` and `X(b, c)` are `½ (-1, u₂, u₃, u₄)` with `(u₂, u₃, u₄)` equal to `(-1, j, k)`,
`(-i, -i, i)`, `(k, 1, j)` and `(j, -k, 1)` (`SymplecticReflectionGroup.sType`). The reflections
in the frame vectors change signs of coordinates, so the `32` sign changes lie in `R`
(`SymplecticReflectionGroup.IsSConfig.mem_S`).

Conversely, a root `y = ∑ zᵢ fᵢ` of `R` in the span has `|zᵢ|² ∈ {0, 1/4, 1}`, so it is a frame
line or all `|zᵢ|² = 1/4`. In the second case, if `y` is none of the `32` lines of a type, then
averaging `|⟨m, y⟩|²` over the eight sign changes `m` gives `Re (z₁ u₂ z̄₂) = 0`; since the four
values of `u₂` span `ℍ` over `ℝ`, this forces `z₁ z̄₂ = 0`, a contradiction
(`SymplecticReflectionGroup.eq_of_orth`, `SymplecticReflectionGroup.IsSConfig.eq_S`).

All computations with the configuration are done in coordinates with respect to `a, b, c, d`
(`SymplecticReflectionGroup.comb`): inner products are evaluated with the Gram matrix, and each
vector of the construction is checked to be a unit multiple of a reflected root.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Quaternion bases are conjugate -/

/-- The quaternion units `i`, `j`, `k`. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩
def qJ : ℍ := ⟨0, 0, 1, 0⟩
def qK : ℍ := ⟨0, 0, 0, 1⟩

/-- For quaternions `I, J'` with `I² = J'² = -1` and `I J' = -J' I`, and `K = I J'`, the
quaternion `q_v = v - I v i - J' v j - K v k` satisfies `q_v i = I q_v` and `q_v j = J' q_v`. -/
noncomputable def intertwiner (I J' v : ℍ) : ℍ := v - I * v * qI - J' * v * qJ - I * J' * v * qK

section Intertwiner

variable {I J' : ℍ} (hI : I * I = -1) (hJ : J' * J' = -1) (hIJ : I * J' = -(J' * I))
include hI hJ hIJ

omit hJ hIJ in
theorem intertwiner_mul_qI (v : ℍ) : intertwiner I J' v * qI = I * intertwiner I J' v := by
  have hii : qI * qI = -1 := by ext <;> simp [qI]
  have hji : qJ * qI = -qK := by ext <;> simp [qJ, qI, qK]
  have hki : qK * qI = qJ := by ext <;> simp [qJ, qI, qK]
  have h1 : I * (I * J') = -J' := by rw [← mul_assoc, hI, neg_one_mul]
  unfold intertwiner
  have l : (v - I * v * qI - J' * v * qJ - I * J' * v * qK) * qI =
      v * qI - I * v * (qI * qI) - J' * v * (qJ * qI) - I * J' * v * (qK * qI) := by noncomm_ring
  have r : I * (v - I * v * qI - J' * v * qJ - I * J' * v * qK) =
      I * v - (I * I) * v * qI - (I * J') * v * qJ - (I * (I * J')) * v * qK := by noncomm_ring
  rw [l, r, hii, hji, hki, hI, h1]
  noncomm_ring

omit hI in
theorem intertwiner_mul_qJ (v : ℍ) : intertwiner I J' v * qJ = J' * intertwiner I J' v := by
  have hij : qI * qJ = qK := by ext <;> simp [qJ, qI, qK]
  have hjj : qJ * qJ = -1 := by ext <;> simp [qJ]
  have hkj : qK * qJ = -qI := by ext <;> simp [qJ, qI, qK]
  have h1 : J' * I = -(I * J') := by rw [hIJ, neg_neg]
  have h2 : J' * (I * J') = I := by
    rw [← mul_assoc, h1, neg_mul, mul_assoc, hJ, mul_neg_one, neg_neg]
  unfold intertwiner
  have l : (v - I * v * qI - J' * v * qJ - I * J' * v * qK) * qJ =
      v * qJ - I * v * (qI * qJ) - J' * v * (qJ * qJ) - I * J' * v * (qK * qJ) := by noncomm_ring
  have r : J' * (v - I * v * qI - J' * v * qJ - I * J' * v * qK) =
      J' * v - (J' * I) * v * qI - (J' * J') * v * qJ - (J' * (I * J')) * v * qK := by
    noncomm_ring
  rw [l, r, hij, hjj, hkj, hJ, h1, h2]
  noncomm_ring

omit hI hJ hIJ in
/-- Some `q_v` is nonzero, since `q₁ - q_i i - q_j j - q_k k = 4`. -/
theorem exists_intertwiner_ne_zero (I J' : ℍ) : ∃ v, intertwiner I J' v ≠ 0 := by
  by_contra h
  push Not at h
  have e : intertwiner I J' 1 - intertwiner I J' qI * qI - intertwiner I J' qJ * qJ -
      intertwiner I J' qK * qK =
      (1 - qI * qI - qJ * qJ - qK * qK) -
        I * (qI - qI * qI * qI - qJ * qI * qJ - qK * qI * qK) -
        J' * (qJ - qI * qJ * qI - qJ * qJ * qJ - qK * qJ * qK) -
        I * J' * (qK - qI * qK * qI - qJ * qK * qJ - qK * qK * qK) := by
    unfold intertwiner; noncomm_ring
  have c0 : (1 : ℍ) - qI * qI - qJ * qJ - qK * qK = ((4 : ℝ) : ℍ) := by
    ext <;> simp [qI, qJ, qK]; norm_num
  have c1 : qI - qI * qI * qI - qJ * qI * qJ - qK * qI * qK = 0 := by
    ext <;> simp [qI, qJ, qK]
  have c2 : qJ - qI * qJ * qI - qJ * qJ * qJ - qK * qJ * qK = 0 := by
    ext <;> simp [qI, qJ, qK]
  have c3 : qK - qI * qK * qI - qJ * qK * qJ - qK * qK * qK = 0 := by
    ext <;> simp [qI, qJ, qK]
  rw [c0, c1, c2, c3, h, h, h, h] at e
  have := congrArg (·.re) e
  norm_num at this

end Intertwiner

/-! ### Normalizing a pair of sixth roots of unity -/

/-- The sixth roots of unity `e₁ = (1 + i + j + k)/2` and `e₂ = (1 + i - j - k)/2`. -/
noncomputable def e1 : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
noncomputable def e2 : ℍ := ⟨1 / 2, 1 / 2, -1 / 2, -1 / 2⟩

theorem e1_add_e1 : e1 + e1 = 1 + qI + qJ + qI * qJ := by
  ext <;> simp [e1, qI, qJ] <;> norm_num

theorem e2_add_e2 : e2 + e2 = 1 + qI - qJ - qI * qJ := by
  ext <;> simp [e2, qI, qJ] <;> norm_num

/-- **Pairs of sixth roots are conjugate.** Two sixth roots of unity `x, y` with
`Re (x̄ y) = 0` are simultaneously conjugate to `e₁, e₂`. -/
theorem exists_conj_sixth {x y : ℍ} (hx : IsSixth x) (hy : IsSixth y)
    (hxy : (star x * y).re = 0) : ∃ q : ℍ, q ≠ 0 ∧ q * e1 = x * q ∧ q * e2 = y * q := by
  have r1 : x * x = x - 1 := hx.mul_self
  have r2 : y * y = y - 1 := hy.mul_self
  have r3 : y * x = x + y - x * y := by
    have hsx : star x = 1 - x := by rw [← hx.add_star]; abel
    have hsy : star y = 1 - y := by rw [← hy.add_star]; abel
    have h0 : star x * y + star (star x * y) = 0 := by
      rw [Quaternion.self_add_star', hxy]; simp
    rw [star_mul, star_star, hsx, hsy] at h0
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; noncomm_ring
  have r4 : x * (y * x) = x + y - 1 := by
    rw [r3, show x * (x + y - x * y) = x * x + x * y - (x * x) * y by noncomm_ring, r1]
    noncomm_ring
  have r5 : y * (x * y) = x + y - 1 := by
    rw [← mul_assoc, r3, show (x + y - x * y) * y = x * y + y * y - x * (y * y) by noncomm_ring,
      r2]
    noncomm_ring
  have hI : (x + y - 1) * (x + y - 1) = -1 := by
    rw [show (x + y - 1) * (x + y - 1) = x * x + x * y + y * x + y * y - 2 * x - 2 * y + 1 by
      noncomm_ring, r1, r2, r3]
    noncomm_ring
  have hJ : (x * y - y) * (x * y - y) = -1 := by
    rw [show (x * y - y) * (x * y - y) = x * (y * (x * y)) - x * (y * y) - y * (x * y) + y * y by
      noncomm_ring, r5, r2, show x * (x + y - 1) = x * x + x * y - x by noncomm_ring, r1]
    noncomm_ring
  have hIJ' : (x + y - 1) * (x * y - y) = x - x * y := by
    rw [show (x + y - 1) * (x * y - y) =
      (x * x) * y - x * y + y * (x * y) - y * y - x * y + y by noncomm_ring, r1, r5, r2]
    noncomm_ring
  have hJI : (x * y - y) * (x + y - 1) = -(x - x * y) := by
    rw [show (x * y - y) * (x + y - 1) =
      x * (y * x) + x * (y * y) - x * y - y * x - y * y + y by noncomm_ring, r4, r2, r3]
    noncomm_ring
  have hIJ : (x + y - 1) * (x * y - y) = -((x * y - y) * (x + y - 1)) := by
    rw [hIJ', hJI, neg_neg]
  obtain ⟨v, hv⟩ := exists_intertwiner_ne_zero (x + y - 1) (x * y - y)
  have hqI := intertwiner_mul_qI (J' := x * y - y) hI v
  have hqJ := intertwiner_mul_qJ hJ hIJ v
  set q := intertwiner (x + y - 1) (x * y - y) v
  set I := x + y - 1
  set J' := x * y - y
  have hqK : q * (qI * qJ) = I * J' * q := by rw [← mul_assoc, hqI, mul_assoc, hqJ, mul_assoc]
  refine ⟨q, hv, ?_, ?_⟩
  · have h : q * (e1 + e1) = (x + x) * q := by
      rw [e1_add_e1, show x + x = 1 + I + J' + I * J' by rw [hIJ']; simp only [I, J']; noncomm_ring]
      simp only [mul_add, add_mul, hqI, hqJ, hqK, mul_one, one_mul]
    rw [mul_add, add_mul, ← two_mul, ← two_mul] at h
    exact mul_left_cancel₀ two_ne_zero_quat h
  · have h : q * (e2 + e2) = (y + y) * q := by
      rw [e2_add_e2, show y + y = 1 + I - J' - I * J' by rw [hIJ']; simp only [I, J']; noncomm_ring]
      simp only [mul_add, add_mul, mul_sub, sub_mul, hqI, hqJ, hqK, mul_one, one_mul]
    rw [mul_add, add_mul, ← two_mul, ← two_mul] at h
    exact mul_left_cancel₀ two_ne_zero_quat h

/-! ### Coordinates with respect to four vectors -/

section Comb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

open QuaternionicStructure

/-- The vector `∑ p k • g k`. -/
noncomputable def comb (J : QuaternionicStructure V) (g : Fin 4 → V) (p : Fin 4 → ℍ) : V :=
  J.qsmul (p 0) (g 0) + J.qsmul (p 1) (g 1) + J.qsmul (p 2) (g 2) + J.qsmul (p 3) (g 3)

theorem qinner_comb (g : Fin 4 → V) (p q : Fin 4 → ℍ) :
    J.qinner (comb J g p) (comb J g q) =
      ∑ k : Fin 4, ∑ l : Fin 4, q l * J.qinner (g k) (g l) * star (p k) := by
  simp only [comb, Fin.sum_univ_four, qinner_add_left, qinner_add_right, qinner_qsmul_left,
    qinner_qsmul_right, mul_assoc, mul_add]
  abel

theorem qsmul_qrefl_comb (g : Fin 4 → V) (px py : Fin 4 → ℍ) (u : ℍ) :
    J.qsmul u (qrefl J (comb J g px) (comb J g py)) =
      comb J g (fun k => u * (py k - 2 * J.qinner (comb J g px) (comb J g py) * px k)) := by
  simp only [qrefl, comb, mul_sub, sub_qsmul, mul_qsmul, qsmul_add, qsmul_sub]
  abel

theorem comb_ext (g : Fin 4 → V) {p q : Fin 4 → ℍ} (h : p = q) : comb J g p = comb J g q := by
  rw [h]

end Comb

/-- **Averaging over signs.** If the eight values `|A ± B ± C ± D|²` lie in `{0, 1/4}` and
`|A|² + |B|² + |C|² + |D|² = 1/4`, then `Re (A B̄) = 0`. -/
theorem re_mul_star_eq_zero_of_signs {A B C D : ℍ}
    (hv : ∀ s2 s3 s4 : ℍ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) → (s4 = 1 ∨ s4 = -1) →
      normSq (A + s2 * B + s3 * C + s4 * D) = 0 ∨ normSq (A + s2 * B + s3 * C + s4 * D) = 1 / 4)
    (hs : normSq A + normSq B + normSq C + normSq D = 1 / 4) : (A * star B).re = 0 := by
  have le : ∀ s2 s3 s4 : ℍ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) → (s4 = 1 ∨ s4 = -1) →
      normSq (A + s2 * B + s3 * C + s4 * D) ≤ 1 / 4 := by
    intro s2 s3 s4 h2 h3 h4
    rcases hv s2 s3 s4 h2 h3 h4 with h | h <;> rw [h]; norm_num
  have l1 := le 1 1 1 (by simp) (by simp) (by simp)
  have l2 := le 1 1 (-1) (by simp) (by simp) (by simp)
  have l3 := le 1 (-1) 1 (by simp) (by simp) (by simp)
  have l4 := le 1 (-1) (-1) (by simp) (by simp) (by simp)
  have l5 := le (-1) 1 1 (by simp) (by simp) (by simp)
  have l6 := le (-1) 1 (-1) (by simp) (by simp) (by simp)
  have l7 := le (-1) (-1) 1 (by simp) (by simp) (by simp)
  have l8 := le (-1) (-1) (-1) (by simp) (by simp) (by simp)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at l1 l2 l3 l4 l5 l6 l7 l8
  simp only [normSq_def', Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add,
    Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add,
    Quaternion.imK_sub] at l1 l2 l3 l4 l5 l6 l7 l8 hs
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  linarith [l1, l2, l3, l4, l5, l6, l7, l8, hs]


/-! ### Orthonormal quadruples -/

section Orth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

open QuaternionicStructure

variable {f : Fin 4 → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem qinner_comb_orth (z w : Fin 4 → ℍ) :
    J.qinner (comb J f z) (comb J f w) =
      w 0 * star (z 0) + w 1 * star (z 1) + w 2 * star (z 2) + w 3 * star (z 3) := by
  rw [qinner_comb]; simp [Fin.sum_univ_four, hf]

theorem qinner_orth_comb (i : Fin 4) (w : Fin 4 → ℍ) : J.qinner (f i) (comb J f w) = w i := by
  simp only [comb, qinner_add_right, qinner_qsmul_right, hf]
  fin_cases i <;> simp

theorem qrefl_orth_comb (i : Fin 4) (z : Fin 4 → ℍ) :
    qrefl J (f i) (comb J f z) = comb J f (Function.update z i (-z i)) := by
  rw [qrefl, qinner_orth_comb hf]
  fin_cases i <;>
    simp [comb, Function.update, two_mul, add_qsmul, neg_qsmul] <;> abel

omit hf in
theorem comb_update_eq (z : Fin 4 → ℍ) (i : Fin 4) :
    Function.update z i (z i) = z := Function.update_eq_self i z

/-- Changing signs of coordinates by the reflections in the `f i`. -/
theorem comb_mem_of_signs {R : Set V} (hR : IsThreeSystem J R) (hfR : ∀ i, f i ∈ R)
    {z : Fin 4 → ℍ} (hz : comb J f z ∈ R) (z' : Fin 4 → ℍ) (h : ∀ i, z' i = z i ∨ z' i = -z i) :
    comb J f z' ∈ R := by
  have step : ∀ (w : Fin 4 → ℍ) (i : Fin 4), comb J f w ∈ R → ∀ q, (q = w i ∨ q = -w i) →
      comb J f (Function.update w i q) ∈ R := by
    intro w i hw q hq
    rcases hq with rfl | rfl
    · rwa [comb_update_eq]
    · rw [← qrefl_orth_comb hf]; exact hR.qrefl_mem _ (hfR i) _ hw
  have e : z' = Function.update (Function.update (Function.update (Function.update z 0 (z' 0))
      1 (z' 1)) 2 (z' 2)) 3 (z' 3) := by
    funext k; fin_cases k <;> simp [Function.update]
  rw [e]
  refine step _ 3 (step _ 2 (step _ 1 (step _ 0 hz _ (h 0)) _ ?_) _ ?_) _ ?_
  · simpa [Function.update] using h 1
  · simpa [Function.update] using h 2
  · simpa [Function.update] using h 3

omit hf in
theorem re_qinner_self_comb {R : Set V} (hR : IsThreeSystem J R) (z : Fin 4 → ℍ)
    (hy : comb J f z ∈ R) (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) :
    normSq (z 0) + normSq (z 1) + normSq (z 2) + normSq (z 3) = 1 := by
  have h := qinner_comb_orth hf z z
  rw [qinner_self_of_norm (hR.norm_eq _ hy)] at h
  have := congrArg (·.re) h
  simp only [Quaternion.re_add, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.re_one]
    at this
  linarith

/-- **Roots in the span of an orthonormal quadruple.** Let `f` be an orthonormal quadruple in a
`3`-system `R`, and let `v t` (`t ∈ Fin 4`) be coordinate vectors with entries of norm `1/2`
whose sign changes give vectors of `R`. If the quaternions `v̄ t 0 · v t 1` span `ℍ` over `ℝ`,
then every vector of `R` in the span of `f` is a multiple of some `f i` or of one of these
vectors. -/
theorem eq_of_orth {R : Set V} (hR : IsThreeSystem J R) (hfR : ∀ i, f i ∈ R)
    (v : Fin 4 → Fin 4 → ℍ) (hvn : ∀ t i, normSq (v t i) = 1 / 4)
    (hS : ∀ t z', (∀ i, z' i = v t i ∨ z' i = -v t i) → comb J f z' ∈ R)
    (hspan : ∀ w : ℍ, (∀ t, (star (v t 0) * v t 1 * w).re = 0) → w = 0)
    {z : Fin 4 → ℍ} (hy : comb J f z ∈ R) :
    (∃ i, comb J f z = J.qsmul (z i) (f i)) ∨
      ∃ t z', (∀ i, z' i = v t i ∨ z' i = -v t i) ∧
        comb J f z = J.qsmul (J.qinner (comb J f z') (comb J f z)) (comb J f z') := by
  have hn := re_qinner_self_comb hR z hy hf
  have hz : ∀ i, normSq (z i) = 0 ∨ normSq (z i) = 1 / 4 ∨ normSq (z i) = 1 := by
    intro i; rw [← qinner_orth_comb hf i z]; exact hR.angle _ (hfR i) _ hy
  have nn : ∀ i, 0 ≤ normSq (z i) := fun _ => Quaternion.normSq_nonneg
  by_cases h1 : ∃ i, normSq (z i) = 1
  · left
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    have n0 := nn 0; have n1 := nn 1; have n2 := nn 2; have n3 := nn 3
    have e : ∀ j, normSq (z j) ≤ 0 → z j = 0 := fun j h => normSq_eq_zero.mp (le_antisymm h (nn j))
    fin_cases i
    · change normSq (z 0) = 1 at hi
      simp [comb, e 1 (by linarith), e 2 (by linarith), e 3 (by linarith)]
    · change normSq (z 1) = 1 at hi
      simp [comb, e 0 (by linarith), e 2 (by linarith), e 3 (by linarith)]
    · change normSq (z 2) = 1 at hi
      simp [comb, e 0 (by linarith), e 1 (by linarith), e 3 (by linarith)]
    · change normSq (z 3) = 1 at hi
      simp [comb, e 0 (by linarith), e 1 (by linarith), e 2 (by linarith)]
  push Not at h1
  have hq : ∀ i, normSq (z i) = 1 / 4 := by
    have h' : ∀ i, normSq (z i) ≤ 1 / 4 := by
      intro i; rcases hz i with h | h | h
      · rw [h]; norm_num
      · rw [h]
      · exact absurd h (h1 i)
    have m0 := h' 0; have m1 := h' 1; have m2 := h' 2; have m3 := h' 3
    intro i; fin_cases i
    · change normSq (z 0) = 1 / 4; linarith
    · change normSq (z 1) = 1 / 4; linarith
    · change normSq (z 2) = 1 / 4; linarith
    · change normSq (z 3) = 1 / 4; linarith
  by_contra hno
  push Not at hno
  have key : ∀ t, (star (v t 0) * v t 1 * (star (z 1) * z 0)).re = 0 := by
    intro t
    have hv : ∀ s2 s3 s4 : ℍ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) → (s4 = 1 ∨ s4 = -1) →
        normSq (z 0 * star (v t 0) + s2 * (z 1 * star (v t 1)) + s3 * (z 2 * star (v t 2)) +
          s4 * (z 3 * star (v t 3))) = 0 ∨
        normSq (z 0 * star (v t 0) + s2 * (z 1 * star (v t 1)) + s3 * (z 2 * star (v t 2)) +
          s4 * (z 3 * star (v t 3))) = 1 / 4 := by
      intro s2 s3 s4 h2 h3 h4
      set z' : Fin 4 → ℍ := ![v t 0, s2 * v t 1, s3 * v t 2, s4 * v t 3]
      have hz' : ∀ i, z' i = v t i ∨ z' i = -v t i := by
        intro i; fin_cases i
        · simp [z']
        · rcases h2 with rfl | rfl <;> simp [z']
        · rcases h3 with rfl | rfl <;> simp [z']
        · rcases h4 with rfl | rfl <;> simp [z']
      have hm := hS t z' hz'
      have hval : J.qinner (comb J f z') (comb J f z) =
          z 0 * star (v t 0) + s2 * (z 1 * star (v t 1)) + s3 * (z 2 * star (v t 2)) +
            s4 * (z 3 * star (v t 3)) := by
        rw [qinner_comb_orth hf]
        simp only [z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
        rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
          simp
      rw [← hval]
      rcases hR.angle _ hm _ hy with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (eq_qsmul_of_normSq (hR.norm_eq _ hm) (hR.norm_eq _ hy) h) (hno.2 t z' hz')
    have hs : normSq (z 0 * star (v t 0)) + normSq (z 1 * star (v t 1)) +
        normSq (z 2 * star (v t 2)) + normSq (z 3 * star (v t 3)) = 1 / 4 := by
      simp only [map_mul, Quaternion.normSq_star, hq, hvn]; norm_num
    have := re_mul_star_eq_zero_of_signs hv hs
    rw [star_mul, star_star, show z 0 * star (v t 0) * (v t 1 * star (z 1)) =
      z 0 * (star (v t 0) * v t 1 * star (z 1)) by noncomm_ring, re_mul_comm,
      show star (v t 0) * v t 1 * star (z 1) * z 0 = star (v t 0) * v t 1 * (star (z 1) * z 0) by
        noncomm_ring] at this
    exact this
  have h0 := congrArg normSq (hspan _ key)
  rw [map_mul, Quaternion.normSq_star, hq, hq, _root_.map_zero] at h0
  norm_num at h0

end Orth

/-- Evaluate an identity between explicit quaternions componentwise. -/
local macro "qnorm" : tactic =>
  `(tactic| ((try ext) <;> (try simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]) <;> norm_num))

/-! ### The normalized configuration -/

/-- The Gram matrix of the normalized configuration `a, b, c, d`. -/
noncomputable def sGram : Fin 4 → Fin 4 → ℍ :=
  ![![1, ⟨-1/2, 0, 0, 0⟩, ⟨-1/2, 0, 0, 0⟩, ⟨-1/2, 0, 0, 0⟩],
    ![⟨-1/2, 0, 0, 0⟩, 1, ⟨1/4, 1/4, 1/4, 1/4⟩, ⟨1/4, 1/4, -1/4, -1/4⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨1/4, -1/4, -1/4, -1/4⟩, 1, 0],
    ![⟨-1/2, 0, 0, 0⟩, ⟨1/4, -1/4, 1/4, 1/4⟩, 0, 1]]

section Config

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

open QuaternionicStructure

/-- Four vectors of `R` with Gram matrix `sGram`. -/
structure IsSConfig (J : QuaternionicStructure V) (R : Set V) (g : Fin 4 → V) : Prop where
  mem : ∀ k, g k ∈ R
  gram : ∀ k l, J.qinner (g k) (g l) = sGram k l

variable {R : Set V} {g : Fin 4 → V} (hg : IsSConfig J R g)
include hg

theorem IsSConfig.qinner_comb (p q : Fin 4 → ℍ) :
    J.qinner (comb J g p) (comb J g q) =
      ∑ k : Fin 4, ∑ l : Fin 4, q l * sGram k l * star (p k) := by
  rw [SymplecticReflectionGroup.qinner_comb]; simp only [hg.gram]

/-- A reflection followed by a unit, in coordinates. -/
theorem IsSConfig.mem_step (hR : IsThreeSystem J R) {px py pv : Fin 4 → ℍ} (u : ℍ)
    (hu : normSq u = 1) (hx : comb J g px ∈ R) (hy : comb J g py ∈ R)
    (h : pv = fun k => u * (py k -
      2 * (∑ k : Fin 4, ∑ l : Fin 4, py l * sGram k l * star (px k)) * px k)) :
    comb J g pv ∈ R := by
  rw [h, ← hg.qinner_comb, ← qsmul_qrefl_comb]
  exact hR.qsmul_mem _ (hR.qrefl_mem _ hx _ hy) u hu

omit hg in
theorem comb_single (k : Fin 4) : comb J g (Pi.single k 1) = g k := by
  fin_cases k <;> simp [comb]

/-! Coefficient vectors with respect to `a, b, c, d`. -/

/-- The partners `-a - c`, `-a - b`, `-a - d`. -/
noncomputable def pcs : Fin 4 → ℍ := ![-1, 0, -1, 0]
noncomputable def pbs : Fin 4 → ℍ := ![-1, -1, 0, 0]
noncomputable def pds : Fin 4 → ℍ := ![-1, 0, 0, -1]
/-- The reflected roots `X(b, c*)`, `X(b*, d)`, `X(b, c)`, `X(b*, d*)`. -/
noncomputable def pX1 : Fin 4 → ℍ := ![⟨-1/2, 1/2, 1/2, 1/2⟩, ⟨1/2, 1/2, 1/2, 1/2⟩,
  ⟨-1/2, 1/2, 1/2, 1/2⟩, 0]
noncomputable def pX2 : Fin 4 → ℍ := ![⟨-1/2, -1/2, 1/2, 1/2⟩, ⟨-1/2, -1/2, 1/2, 1/2⟩, 0,
  ⟨1/2, -1/2, 1/2, 1/2⟩]
noncomputable def pX3 : Fin 4 → ℍ := ![0, ⟨1/2, -1/2, -1/2, -1/2⟩, ⟨1/2, 1/2, 1/2, 1/2⟩, 0]
noncomputable def pX4 : Fin 4 → ℍ := ![-1, ⟨-1/2, 1/2, -1/2, -1/2⟩, 0, ⟨-1/2, -1/2, 1/2, 1/2⟩]
/-- The frame `a`, `d - c*`, `X(b, c*) - X(b*, d)`, `X(b, c) - X(b*, d*)`. -/
noncomputable def sFrame : Fin 4 → Fin 4 → ℍ :=
  ![![1, 0, 0, 0], ![1, 0, 1, 1],
    ![⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨-1/2, 1/2, 1/2, 1/2⟩, ⟨-1/2, 1/2, -1/2, -1/2⟩],
    ![1, ⟨1, -1, 0, 0⟩, ⟨1/2, 1/2, 1/2, 1/2⟩, ⟨1/2, 1/2, -1/2, -1/2⟩]]

/-- The four types of lines of `S` in frame coordinates: the coordinates of `-a - c`, `b`,
`X(b, c*)` and `X(b, c)`. -/
noncomputable def sType : Fin 4 → Fin 4 → ℍ :=
  ![![⟨-1/2, 0, 0, 0⟩, ⟨-1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 0, 1/2⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, 1/2, 0, 0⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨0, 0, 0, 1/2⟩, ⟨1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 0, -1/2⟩, ⟨1/2, 0, 0, 0⟩]]

/-- The frame coordinates of `a, b, c, d`. -/
noncomputable def sCoord : Fin 4 → Fin 4 → ℍ :=
  ![![1, 0, 0, 0],
    ![⟨-1/2, 0, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, 1/2, 0, 0⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨1/2, 0, 0, 0⟩, ⟨0, 0, -1/2, 0⟩, ⟨0, 0, 0, -1/2⟩],
    ![⟨-1/2, 0, 0, 0⟩, ⟨1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 0, 1/2⟩]]

local macro "gcalc" : tactic =>
  `(tactic| (funext k; fin_cases k <;>
    simp [Fin.sum_univ_four, sGram, pcs, pbs, pds, pX1, pX2, pX3, pX4, sFrame, sType, sCoord,
      Pi.single_apply] <;> qnorm))

section Mem

variable (hR : IsThreeSystem J R)
include hR

omit hR in
theorem IsSConfig.mem_single (k : Fin 4) : comb J g (Pi.single k 1) ∈ R := by
  rw [comb_single]; exact hg.mem k

theorem IsSConfig.mem_pcs : comb J g pcs ∈ R :=
  hg.mem_step hR (-1) (by simp) (hg.mem_single 0) (hg.mem_single 2) (by gcalc)

theorem IsSConfig.mem_pbs : comb J g pbs ∈ R :=
  hg.mem_step hR (-1) (by simp) (hg.mem_single 0) (hg.mem_single 1) (by gcalc)

theorem IsSConfig.mem_pds : comb J g pds ∈ R :=
  hg.mem_step hR (-1) (by simp) (hg.mem_single 0) (hg.mem_single 3) (by gcalc)

theorem IsSConfig.mem_pX1 : comb J g pX1 ∈ R :=
  hg.mem_step hR ⟨1/2, -1/2, -1/2, -1/2⟩ (by rw [normSq_def']; norm_num)
    (hg.mem_single 1) (hg.mem_pcs hR) (by gcalc)

theorem IsSConfig.mem_pX2 : comb J g pX2 ∈ R :=
  hg.mem_step hR ⟨1/2, -1/2, 1/2, 1/2⟩ (by rw [normSq_def']; norm_num)
    (hg.mem_pbs hR) (hg.mem_single 3) (by gcalc)

theorem IsSConfig.mem_pX3 : comb J g pX3 ∈ R :=
  hg.mem_step hR ⟨1/2, 1/2, 1/2, 1/2⟩ (by rw [normSq_def']; norm_num)
    (hg.mem_single 1) (hg.mem_single 2) (by gcalc)

theorem IsSConfig.mem_pX4 : comb J g pX4 ∈ R :=
  hg.mem_step hR ⟨1/2, 1/2, -1/2, -1/2⟩ (by rw [normSq_def']; norm_num)
    (hg.mem_pbs hR) (hg.mem_pds hR) (by gcalc)

theorem IsSConfig.mem_frame (i : Fin 4) : comb J g (sFrame i) ∈ R := by
  fin_cases i
  · exact hg.mem_step hR (-1) (by simp) (hg.mem_single 0) (hg.mem_single 0) (by gcalc)
  · exact hg.mem_step hR 1 (by simp) (hg.mem_pcs hR) (hg.mem_single 3) (by gcalc)
  · exact hg.mem_step hR 1 (by simp) (hg.mem_pX2 hR) (hg.mem_pX1 hR) (by gcalc)
  · exact hg.mem_step hR 1 (by simp) (hg.mem_pX4 hR) (hg.mem_pX3 hR) (by gcalc)

end Mem

set_option maxHeartbeats 1600000 in
theorem IsSConfig.frame_orth (i j : Fin 4) :
    J.qinner (comb J g (sFrame i)) (comb J g (sFrame j)) = if i = j then 1 else 0 := by
  rw [hg.qinner_comb]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, sGram, sFrame] <;> qnorm

omit hg in
theorem comb_frame (z : Fin 4 → ℍ) :
    comb J (fun i => comb J g (sFrame i)) z =
      comb J g (fun k => ∑ i : Fin 4, z i * sFrame i k) := by
  simp only [comb, Fin.sum_univ_four, qsmul_add, add_qsmul, mul_qsmul]; abel

omit hg in
theorem comb_qsmul_add (f : Fin 4 → V) (q : ℍ) (z w : Fin 4 → ℍ) :
    comb J f (fun i => q * z i + w i) = J.qsmul q (comb J f z) + comb J f w := by
  simp only [comb, add_qsmul, mul_qsmul, qsmul_add]; abel

omit hg in
theorem coord_comb (k : Fin 4) :
    comb J (fun i => comb J g (sFrame i)) (sCoord k) = g k := by
  rw [comb_frame]
  conv_rhs => rw [← comb_single (J := J) (g := g) k]
  exact comb_ext g (by fin_cases k <;> gcalc)

omit hg in
/-- The span of `a, b, c, d` lies in the span of the frame. -/
theorem comb_eq_comb_frame (p : Fin 4 → ℍ) :
    comb J g p = comb J (fun i => comb J g (sFrame i))
      (fun i => p 0 * sCoord 0 i +
        (p 1 * sCoord 1 i + (p 2 * sCoord 2 i + (p 3 * sCoord 3 i + 0)))) := by
  rw [comb_qsmul_add, comb_qsmul_add, comb_qsmul_add, comb_qsmul_add, coord_comb, coord_comb,
    coord_comb, coord_comb]
  simp [comb, add_assoc]

theorem IsSConfig.type_mem (hR : IsThreeSystem J R) (t : Fin 4) :
    comb J (fun i => comb J g (sFrame i)) (sType t) ∈ R := by
  rw [comb_frame]
  fin_cases t
  · rw [comb_ext g (q := pcs) (by gcalc)]; exact hg.mem_pcs hR
  · rw [comb_ext g (q := Pi.single 1 1) (by gcalc)]; exact hg.mem_single 1
  · rw [comb_ext g (q := pX1) (by gcalc)]; exact hg.mem_pX1 hR
  · rw [comb_ext g (q := pX3) (by gcalc)]; exact hg.mem_pX3 hR

omit hg in
theorem sType_normSq (t i : Fin 4) : normSq (sType t i) = 1 / 4 := by
  fin_cases t <;> fin_cases i <;> simp [sType, normSq_def'] <;> norm_num

omit hg in
theorem sType_span (w : ℍ) (h : ∀ t, (star (sType t 0) * sType t 1 * w).re = 0) : w = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [sType] at h0 h1 h2 h3
  ext <;> simp <;> linarith

/-- All sign changes of the four types lie in `R`. -/
theorem IsSConfig.mem_S (hR : IsThreeSystem J R) (t : Fin 4) (z' : Fin 4 → ℍ)
    (h : ∀ i, z' i = sType t i ∨ z' i = -sType t i) :
    comb J (fun i => comb J g (sFrame i)) z' ∈ R :=
  comb_mem_of_signs hg.frame_orth hR (hg.mem_frame hR) (hg.type_mem hR t) z' h

/-- **The roots of `R` in the span of the configuration.** Every vector of `R` in the
quaternionic span of `a, b, c, d` is a unit multiple of a frame vector or of a sign change of one
of the four types. -/
theorem IsSConfig.eq_S (hR : IsThreeSystem J R) {p : Fin 4 → ℍ} (hy : comb J g p ∈ R) :
    (∃ i, ∃ q : ℍ, comb J g p = J.qsmul q (comb J g (sFrame i))) ∨
      ∃ t z', (∀ i, z' i = sType t i ∨ z' i = -sType t i) ∧
        ∃ q : ℍ, comb J g p = J.qsmul q (comb J (fun i => comb J g (sFrame i)) z') := by
  rw [comb_eq_comb_frame] at hy ⊢
  rcases eq_of_orth hg.frame_orth hR (hg.mem_frame hR) sType sType_normSq (hg.mem_S hR)
    sType_span hy with ⟨i, h⟩ | ⟨t, z', hz', h⟩
  · exact Or.inl ⟨i, _, h⟩
  · exact Or.inr ⟨t, z', hz', _, h⟩

omit hg in
theorem qinner_qsmul_qsmul (u : ℍ) (v w : V) :
    J.qinner (J.qsmul u v) (J.qsmul u w) = u * J.qinner v w * star u := by
  rw [qinner_qsmul_right, qinner_qsmul_left, mul_assoc]

end Config

section Normalize

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

open QuaternionicStructure

/-- **Normalization.** A configuration `a, b, c, d` becomes, after multiplication by a unit
quaternion, a quadruple with Gram matrix `sGram`. -/
theorem IsThreeSystem.exists_isSConfig {R : Set V} (hR : IsThreeSystem J R) {a b c d : V}
    (ha : a ∈ R) (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (h : ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d)) (h0 : 2 * J.qinner c d = 0) :
    ∃ u : ℍ, normSq u = 1 ∧
      IsSConfig J R ![J.qsmul u a, J.qsmul u b, J.qsmul u c, J.qsmul u d] := by
  obtain ⟨hx, hy, hxy⟩ := hR.config_normal ha hb hc hd h h0
  obtain ⟨q, hq, hqx, hqy⟩ := exists_conj_sixth hx hy hxy
  obtain ⟨u, hu, hconj⟩ : ∃ u : ℍ, normSq u = 1 ∧
      ∀ {s e : ℍ}, q * e = s * q → u * s * star u = e := by
    have hN : 0 < normSq q :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hq (normSq_eq_zero.mp h.symm))
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 * normSq q = 1 :=
      ⟨(Real.sqrt (normSq q))⁻¹, by rw [inv_pow, Real.sq_sqrt hN.le]; exact inv_mul_cancel₀ hN.ne'⟩
    refine ⟨(r : ℍ) * star q, ?_, ?_⟩
    · rw [map_mul, Quaternion.normSq_star, Quaternion.normSq_coe]; exact hr
    · intro s e hse
      have h1 : star q * s * q = ((normSq q : ℝ) : ℍ) * e := by
        rw [mul_assoc, ← hse, ← mul_assoc, Quaternion.star_mul_self]
      rw [star_mul, star_star, Quaternion.star_coe,
        show (r : ℍ) * star q * s * (q * r) = (r : ℍ) * (star q * s * q) * r by noncomm_ring, h1,
        ← Quaternion.coe_commutes r]
      rw [show (r : ℍ) * ((r : ℍ) * (((normSq q : ℝ) : ℍ) * e)) =
          ((r ^ 2 * normSq q : ℝ) : ℍ) * e by
        push_cast; noncomm_ring, hr]
      simp
  have huu : u * star u = 1 := mul_star_self_of_normSq hu
  have hh : ((1 / 2 : ℝ) : ℍ) = ⟨1 / 2, 0, 0, 0⟩ := rfl
  have hreal : ∀ t : ℝ, u * (t : ℍ) * star u = t := by
    intro t; rw [← Quaternion.coe_commutes, mul_assoc, huu, mul_one]
  have h12 : ((1 / 2 : ℝ) : ℍ) * 2 = 1 := by
    rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num
  have half : ∀ {z w : ℍ}, 2 * z = w → z = ((1 / 2 : ℝ) : ℍ) * w := by
    intro z w hzw; rw [← hzw, ← mul_assoc, h12, one_mul]
  have e11 := qinner_self_of_norm (J := J) (hR.norm_eq a ha)
  have e22 := qinner_self_of_norm (J := J) (hR.norm_eq b hb.1)
  have e33 := qinner_self_of_norm (J := J) (hR.norm_eq c hc.1)
  have e44 := qinner_self_of_norm (J := J) (hR.norm_eq d hd.1)
  have e12 := half hb.2
  have e13 := half hc.2
  have e14 := half hd.2
  have e21 := half (qinner_swap_of_mem_nbr hb)
  have e31 := half (qinner_swap_of_mem_nbr hc)
  have e41 := half (qinner_swap_of_mem_nbr hd)
  have e23 := half (rfl : 2 * J.qinner b c = 2 * J.qinner b c)
  have e24 := half (rfl : 2 * J.qinner b d = 2 * J.qinner b d)
  have e32 : J.qinner c b = ((1 / 2 : ℝ) : ℍ) * star (2 * J.qinner b c) := by
    rw [← two_mul_star, ← mul_assoc, h12, one_mul, ← J.qinner_comm]
  have e42 : J.qinner d b = ((1 / 2 : ℝ) : ℍ) * star (2 * J.qinner b d) := by
    rw [← two_mul_star, ← mul_assoc, h12, one_mul, ← J.qinner_comm]
  have e34 := half h0
  have e43 : J.qinner d c = 0 := by
    rw [J.qinner_comm, ← star_zero ℍ]; congr 1
    have := e34; rw [mul_zero] at this; exact this
  have hcx : u * (2 * J.qinner b c) * star u = e1 := hconj hqx
  have hcy : u * (2 * J.qinner b d) * star u = e2 := hconj hqy
  have hcx' : u * star (2 * J.qinner b c) * star u = star e1 := by
    have := congrArg star hcx
    simp only [star_mul, star_star, mul_assoc] at this ⊢; exact this
  have hcy' : u * star (2 * J.qinner b d) * star u = star e2 := by
    have := congrArg star hcy
    simp only [star_mul, star_star, mul_assoc] at this ⊢; exact this
  have hmul : ∀ (t : ℝ) (z : ℍ), u * ((t : ℍ) * z) * star u = (t : ℍ) * (u * z * star u) := by
    intro t z; rw [← mul_assoc, ← Quaternion.coe_commutes t u]; noncomm_ring
  refine ⟨u, hu, ⟨?_, ?_⟩⟩
  · intro k; fin_cases k <;> simp <;> apply hR.qsmul_mem _ _ u hu
    exacts [ha, hb.1, hc.1, hd.1]
  · intro k l
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, qinner_qsmul_qsmul,
        sGram] <;>
      (first
        | rw [e11]
        | rw [e22]
        | rw [e33]
        | rw [e44]
        | rw [e12]
        | rw [e13]
        | rw [e14]
        | rw [e21]
        | rw [e31]
        | rw [e41]
        | rw [e23]
        | rw [e24]
        | rw [e32]
        | rw [e42]
        | rw [e34]
        | rw [e43]
        ) <;>
      (try rw [hmul]) <;>
      simp only [hcx, hcy, hcx', hcy', mul_one, huu, mul_neg, neg_mul, mul_zero, zero_mul, e1, e2,
        hh] <;>
      qnorm

/-- **A non-commuting pair of values gives a copy of `S`.** If two values `2 ⟨b, c⟩`,
`2 ⟨b, d⟩` at some `b ∈ nbr a` do not commute, then `R` contains four vectors with Gram matrix
`sGram`. -/
theorem IsThreeSystem.exists_isSConfig_of_not_commute {R : Set V} (hR : IsThreeSystem J R)
    {a b c d : V} (ha : a ∈ R) (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a) (hd : d ∈ nbr J R a)
    (h : ¬ Commute (2 * J.qinner b c) (2 * J.qinner b d)) : ∃ g, IsSConfig J R g := by
  obtain ⟨c', hc', d', hd', h', h0⟩ := hR.hasConfig ha hb hc hd h
  obtain ⟨u, -, hg⟩ := hR.exists_isSConfig ha hb hc' hd' h' h0
  exact ⟨_, hg⟩

end Normalize


end SymplecticReflectionGroup
