/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoP3

/-!
# Comparison with Cohen's Table II: the row `O₃`

Cohen's root system `O₃` [Coh80, Table II] consists of six families of vectors in `ℍ²` with
`δ = (-1 + j√3)/2` and `γ = (-1 + i√3)/2`, with `H = C₂` and `K = T`. Its second family lacks the
exponent `m`; we use `(δˡ(1 + √3), γᵐ j√2)(1 + i)/√2`. Every vector has the form
`(δˡ a, γᵐ b) c`, and its axis is the image of the axis of `(a, b)` under `y ↦ δˡ y γ̄ᵐ` on the
last four coordinates. These maps permute the six vertices of a regular simplex whose differences
are the axes of the six vectors `(a, b)`; so all axes are of type `A₅`, and the reflections
generate `o3Model`.

This is the row `O₃` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/
@[expose] public section

open Module Equiv Quaternion QuaternionicStructure Matrix

namespace SymplecticReflectionGroup

/-- Cohen's `γ = (-1 + i√3)/2` [Coh80, Table II]. -/
noncomputable def cγ : ℍ := ⟨-1 / 2, Real.sqrt 3 / 2, 0, 0⟩

/-- Cohen's `δ = (-1 + j√3)/2` [Coh80, Table II]. -/
noncomputable def cδ : ℍ := ⟨-1 / 2, 0, Real.sqrt 3 / 2, 0⟩

/-- Cohen's `τ = (2 + √3 + i + √3 j - k)/2` [Coh80, Table II]. -/
noncomputable def cτ : ℍ := ⟨(2 + Real.sqrt 3) / 2, 1 / 2, Real.sqrt 3 / 2, -1 / 2⟩

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem normSq_cγ : normSq cγ = 1 := by
  rw [normSq_def']; simp only [cγ]; nlinarith [sqrt3_sq]

theorem normSq_cδ : normSq cδ = 1 := by
  rw [normSq_def']; simp only [cδ]; nlinarith [sqrt3_sq]

/-- The point `(c, q)` of `ℝ ⊕ ℍ = ℝ⁵`. -/
def mk5 (c : ℝ) (q : ℍ) : Fin 5 → ℝ := ![c, q.re, q.imI, q.imJ, q.imK]

/-- The quaternion of the last four coordinates. -/
def q5 (y : Fin 5 → ℝ) : ℍ := ⟨y 1, y 2, y 3, y 4⟩

/-- Left multiplication by `p` on the last four coordinates. -/
def lmulM (p : ℍ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y := mk5 (y 0) (p * q5 y)
  map_add' y y' := by funext k; fin_cases k <;> simp [mk5, q5] <;> ring
  map_smul' c y := by funext k; fin_cases k <;> simp [mk5, q5] <;> ring

/-- Right multiplication by `p` on the last four coordinates. -/
def rmulM (p : ℍ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y := mk5 (y 0) (q5 y * p)
  map_add' y y' := by funext k; fin_cases k <;> simp [mk5, q5] <;> ring
  map_smul' c y := by funext k; fin_cases k <;> simp [mk5, q5] <;> ring

theorem lmulM_mul (p p' : ℍ) : lmulM (p * p') = lmulM p ∘ₗ lmulM p' :=
  LinearMap.ext fun y => by
    funext k; fin_cases k <;> simp [lmulM, mk5, q5] <;> ring

theorem rmulM_mul (p p' : ℍ) : rmulM (p * p') = rmulM p' ∘ₗ rmulM p :=
  LinearMap.ext fun y => by
    funext k; fin_cases k <;> simp [rmulM, mk5, q5] <;> ring

theorem lmulM_one : lmulM 1 = LinearMap.id :=
  LinearMap.ext fun y => by funext k; fin_cases k <;> simp [lmulM, mk5, q5]

theorem rmulM_one : rmulM 1 = LinearMap.id :=
  LinearMap.ext fun y => by funext k; fin_cases k <;> simp [rmulM, mk5, q5]

theorem nsq_mul2 {p r : ℍ} (hp : normSq p = 1) (hr : normSq r = 1) (a b : ℍ) :
    nsq (cconj ![p * a, r * b]) = nsq (cconj ![a, b]) := by
  simp [nsq, cconj, hp, hr]

theorem axis_mul2 {p r : ℍ} (hp : normSq p = 1) (hr : normSq r = 1) (a b : ℍ) :
    axis (cconj ![p * a, r * b]) = lmulM p (rmulM (star r) (axis (cconj ![a, b]))) := by
  funext k
  fin_cases k
  · simp [axis, cconj, lmulM, rmulM, mk5, hp, hr]
  all_goals simp [axis, cconj, lmulM, rmulM, mk5, q5]; ring

/-- The axis of `(p a, r b)` for unit quaternions `p`, `r`. -/
theorem zax_mul2 {p r : ℍ} (hp : normSq p = 1) (hr : normSq r = 1) (a b : ℍ) :
    zax (cconj ![p * a, r * b]) = lmulM p (rmulM (star r) (zax (cconj ![a, b]))) := by
  rw [zax, zax, axis_mul2 hp hr, nsq_mul2 hp hr, _root_.map_smul, _root_.map_smul]

/-- Reduction of polynomial identities modulo `√2² = 2` and `√3² = 3`. -/
macro "sqrt23" : tactic => `(tactic| (
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  have h2'' : Real.sqrt 2 ^ 4 = 4 := by nlinarith [h2]
  have h3'' : Real.sqrt 3 ^ 4 = 9 := by nlinarith [h3]
  first | ring1 | (ring_nf; simp only [h2, h3, h2', h3', h2'', h3'']; ring_nf)))

/-- The vertices `u₁, …, u₅` of the simplex of the axes of `O₃` (with `u₀ = 0`). -/
noncomputable def o3v : Fin 5 → Fin 5 → ℝ :=
  ![![-Real.sqrt 3 / 3, 0, 0, Real.sqrt 2 * Real.sqrt 3 / 3, 0],
    ![0, -Real.sqrt 2 / 4, -Real.sqrt 2 * Real.sqrt 3 / 4, Real.sqrt 2 * Real.sqrt 3 / 4,
      Real.sqrt 2 / 4],
    ![0, Real.sqrt 2 / 4, -Real.sqrt 2 * Real.sqrt 3 / 4, Real.sqrt 2 * Real.sqrt 3 / 4,
      -Real.sqrt 2 / 4],
    ![-Real.sqrt 3 / 3, Real.sqrt 2 / 4, -Real.sqrt 2 * Real.sqrt 3 / 4,
      Real.sqrt 2 * Real.sqrt 3 / 12, Real.sqrt 2 / 4],
    ![-Real.sqrt 3 / 3, -Real.sqrt 2 / 4, -Real.sqrt 2 * Real.sqrt 3 / 4,
      Real.sqrt 2 * Real.sqrt 3 / 12, -Real.sqrt 2 / 4]]

theorem o3v_gram (k l : Fin 5) : dot (o3v k) (o3v l) = if k = l then 1 else 1 / 2 := by
  fin_cases k <;> fin_cases l <;> simp [dot, Fin.sum_univ_five, o3v] <;> sqrt23

/-- The permutation `(0 3 2)(1 5 4)` induced by `δ`. -/
def πδ : Perm (Fin 6) := ⟨![3, 5, 0, 2, 1, 4], ![2, 4, 3, 0, 5, 1], by decide, by decide⟩

/-- The permutation `(0 3 2)(1 4 5)` induced by `γ̄`. -/
def πγ : Perm (Fin 6) := ⟨![3, 4, 0, 2, 5, 1], ![2, 5, 3, 0, 1, 4], by decide, by decide⟩

theorem lmulM_cδ : lmulM cδ = pmat o3v_gram πδ :=
  pmat_ext o3v_gram fun k => by
    rw [← uvec_succ (v := o3v) k, pmat_uvec]
    funext l
    fin_cases k <;> fin_cases l <;> simp [lmulM, mk5, q5, cδ, uvec, o3v, πδ] <;> sqrt23

theorem rmulM_cγ : rmulM (star cγ) = pmat o3v_gram πγ :=
  pmat_ext o3v_gram fun k => by
    rw [← uvec_succ (v := o3v) k, pmat_uvec]
    funext l
    fin_cases k <;> fin_cases l <;> simp [rmulM, mk5, q5, cγ, uvec, o3v, πγ] <;> sqrt23

theorem lmulM_cδ_pow (l : ℕ) : lmulM (cδ ^ l) = pmat o3v_gram (πδ ^ l) := by
  induction l with
  | zero => rw [pow_zero, pow_zero, lmulM_one, pmat_one]
  | succ l ih => rw [pow_succ, pow_succ, lmulM_mul, ih, lmulM_cδ, pmat_mul]

theorem rmulM_cγ_pow (m : ℕ) : rmulM (star (cγ ^ m)) = pmat o3v_gram (πγ ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, star_one, rmulM_one, pmat_one]
  | succ m ih => rw [pow_succ, star_mul, rmulM_mul, ih, rmulM_cγ, ← pmat_mul, ← pow_succ]

/-- The vectors `(a, b)` and the right factors `c` of the six families of `O₃`. -/
noncomputable def o3a : Fin 6 → ℍ :=
  ![Real.sqrt 2 • qJ, ((1 + Real.sqrt 3 : ℝ) : ℍ), (Real.sqrt 2)⁻¹ • (1 + qK),
    (Real.sqrt 2)⁻¹ • (1 - qK), (Real.sqrt 2)⁻¹ • (1 + qK), (Real.sqrt 2)⁻¹ • (1 - qK)]

noncomputable def o3b : Fin 6 → ℍ :=
  ![((1 + Real.sqrt 3 : ℝ) : ℍ), Real.sqrt 2 • qJ, 1, 1, -1, -1]

noncomputable def o3c : Fin 6 → ℍ :=
  ![1, (Real.sqrt 2)⁻¹ • (1 + qI), cτ, qJ * cτ, qK * cτ, qI * cτ]

/-- The endpoints of the axes of the six vectors `(a, b)`. -/
def o3i : Fin 6 → Fin 6 := ![1, 0, 4, 3, 5, 2]
def o3j : Fin 6 → Fin 6 := ![0, 1, 5, 2, 4, 3]

theorem o3i_ne (F : Fin 6) : o3i F ≠ o3j F := by fin_cases F <;> decide

theorem inv_sqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  linarith

/-- The axes of the six vectors `(a, b)` are differences of vertices of the simplex. -/
theorem zax_o3base (F : Fin 6) :
    zax (cconj ![o3a F, o3b F]) = uvec o3v (o3i F) - uvec o3v (o3j F) := by
  have hp3 : 0 < Real.sqrt 3 := by positivity
  fin_cases F
  · refine zax_eq (N := 6 + 2 * Real.sqrt 3) ?_ (by positivity) ?_
    · simp [nsq, cconj, o3a, o3b, normSq_def', qJ]; sqrt23
    · funext l; fin_cases l <;> simp [axis, cconj, o3a, o3b, o3i, o3j, uvec, o3v, qJ, normSq_def'] <;> sqrt23
  · refine zax_eq (N := 6 + 2 * Real.sqrt 3) ?_ (by positivity) ?_
    · simp [nsq, cconj, o3a, o3b, normSq_def', qJ]; sqrt23
    · funext l; fin_cases l <;> simp [axis, cconj, o3a, o3b, o3i, o3j, uvec, o3v, qJ, normSq_def'] <;> sqrt23
  all_goals
    refine zax_eq (N := 2) ?_ two_ne_zero ?_
    · simp [nsq, cconj, o3a, o3b, normSq_def', qK, inv_sqrt2]; sqrt23
    · funext l; fin_cases l <;> simp [axis, cconj, o3a, o3b, o3i, o3j, uvec, o3v, qK, normSq_def', inv_sqrt2] <;> sqrt23

/-- Cohen's vectors of the row `O₃` [Coh80, Table II], with `γᵐ` in the second family: for
`l, m = 0, 1, 2`, `(δˡ j√2, γᵐ(1 + √3))`, `(δˡ(1 + √3), γᵐ j√2)(1 + i)/√2`,
`(δˡ(1 + k)/√2, γᵐ)τ`, `(δˡ(1 - k)/√2, γᵐ)jτ`, `(δˡ(1 + k)/√2, -γᵐ)kτ` and
`(δˡ(1 - k)/√2, -γᵐ)iτ`; here `H = C₂` and `K = T`. -/
noncomputable def cohenO3 : Set (Fin 2 → ℍ) :=
  {x | ∃ F : Fin 6, ∃ l m : Fin 3,
    x = fun i => ![cδ ^ (l : ℕ) * o3a F, cγ ^ (m : ℕ) * o3b F] i * o3c F}

theorem cτ_ne_zero : cτ ≠ 0 := by
  intro h0
  have := congrArg (fun z : ℍ => z.re) h0
  simp [cτ] at this
  nlinarith [Real.sqrt_nonneg 3]

theorem o3c_ne_zero (F : Fin 6) : o3c F ≠ 0 := by
  have hJ : qJ ≠ 0 := fun h0 => by simpa [qJ] using congrArg (fun z : ℍ => z.imJ) h0
  have hK : qK ≠ 0 := fun h0 => by simpa [qK] using congrArg (fun z : ℍ => z.imK) h0
  have hI : qI ≠ 0 := fun h0 => by simpa [qI] using congrArg (fun z : ℍ => z.imI) h0
  fin_cases F
  · exact one_ne_zero
  · intro h0
    have := congrArg (fun z : ℍ => z.re) h0
    simp [o3c, qI] at this
  · exact cτ_ne_zero
  · exact mul_ne_zero hJ cτ_ne_zero
  · exact mul_ne_zero hK cτ_ne_zero
  · exact mul_ne_zero hI cτ_ne_zero

/-- The axis of a vector of `O₃`. -/
theorem zax_o3 (F : Fin 6) (l m : ℕ) :
    zax (cconj fun i => ![cδ ^ l * o3a F, cγ ^ m * o3b F] i * o3c F) =
      uvec o3v ((πδ ^ l) ((πγ ^ m) (o3i F))) - uvec o3v ((πδ ^ l) ((πγ ^ m) (o3j F))) := by
  have hδ : normSq (cδ ^ l) = 1 := by rw [map_pow, normSq_cδ, one_pow]
  have hγ : normSq (cγ ^ m) = 1 := by rw [map_pow, normSq_cγ, one_pow]
  rw [zax_rmul _ (o3c_ne_zero F), zax_mul2 hδ hγ, zax_o3base, rmulM_cγ_pow, lmulM_cδ_pow,
    pmat_sub, pmat_sub]

theorem exists_zax_o3 {x : Fin 2 → ℍ} (hx : x ∈ cohenO3) :
    ∃ i j : Fin 6, i ≠ j ∧ zax (cconj x) = uvec o3v i - uvec o3v j := by
  obtain ⟨F, l, m, rfl⟩ := hx
  exact ⟨_, _, fun e => o3i_ne F ((πγ ^ (m : ℕ)).injective ((πδ ^ (l : ℕ)).injective e)),
    zax_o3 F l m⟩

theorem nsq_ne_zero_of_o3 {x : Fin 2 → ℍ} (hx : x ∈ cohenO3) : nsq (cconj x) ≠ 0 := by
  obtain ⟨i, j, hij, e⟩ := exists_zax_o3 hx
  intro h0
  have h1 := dot_uvec_sub_self o3v_gram hij
  rw [← e, zax, h0, _root_.inv_zero, zero_smul] at h1
  simp [dot] at h1

theorem cmat_rmul_neg_one (w : Fin 2 → ℍ) {c : ℍ} (hc : c ≠ 0) :
    cmat (cconj fun i => w i * c) (-1) = cmat (cconj w) (-1) := by
  have e := cmat_cconj_mul w (Units.mk0 c hc) (-1)
  simp only [Units.val_mk0] at e
  rw [e]
  congr 1
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_neg_one, neg_mul, mul_inv_cancel₀ hc]

/-- The reflections in the orthogonal vectors `(s j, t)` and `(t, s j)` multiply to `-1`. -/
theorem cmat_orthJ (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cmat (cconj ![((t : ℝ) : ℍ), s • qJ]) (-1) * cmat (cconj ![s • qJ, ((t : ℝ) : ℍ)]) (-1) = -1 := by
  have hN : t ^ 2 + s ^ 2 ≠ 0 := by positivity
  refine Matrix.ext fun j k => ?_
  fin_cases j <;> fin_cases k <;>
    simp [cmat, lmat, nsq, cconj, Matrix.mul_apply, Fin.sum_univ_two, normSq_def',
      Matrix.one_apply, qJ] <;> ext <;> simp <;> field_simp <;> ring

/-- The permutations `(0 m)` generate the symmetric group. -/
theorem closure_starSwap_fin (n : ℕ) :
    Subgroup.closure {σ : Perm (Fin (n + 1)) | ∃ m, m ≠ 0 ∧ σ = swap 0 m} = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  by_cases ha : a = 0
  · subst ha; exact Subgroup.subset_closure ⟨b, hab.symm, rfl⟩
  by_cases hb : b = 0
  · subst hb; rw [swap_comm]; exact Subgroup.subset_closure ⟨a, ha, rfl⟩
  rw [← swap_mul_swap_mul_swap hb (Ne.symm hab), swap_comm b 0]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, ha, rfl⟩)
    (Subgroup.subset_closure ⟨b, hb, rfl⟩)) (Subgroup.subset_closure ⟨a, ha, rfl⟩)

theorem negRefl_neg' (z : Fin 5 → ℝ) : negRefl (-z) = negRefl z := by
  rw [← neg_one_smul ℝ z, negRefl_smul (by norm_num)]

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

theorem exists_negRefl_O3 (F : Fin 6) (l m : Fin 3) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenO3 cohenT (cyclicQ 2))),
      rho (qmat J a f g) = negRefl (uvec o3v ((πδ ^ (l : ℕ)) ((πγ ^ (m : ℕ)) (o3i F))) -
        uvec o3v ((πδ ^ (l : ℕ)) ((πγ ^ (m : ℕ)) (o3j F)))) := by
  have hx : (fun i => ![cδ ^ (l : ℕ) * o3a F, cγ ^ (m : ℕ) * o3b F] i * o3c F) ∈ cohenO3 :=
    ⟨F, l, m, rfl⟩
  have hu := nsq_ne_zero_of_o3 hx
  obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (K := cohenT) hx hu neg_one_mem_cyclicQ_two (by simp)
  refine ⟨g, hg, ?_⟩
  rw [e, val_neg_one_units, rho_cmat_neg_one hu, ← zax_o3]
  rfl

/-- The transposition `(0 m)` is induced, as `-P_{(0 m)}`, by a reflection of `O₃`. -/
theorem exists_swap_O3 {m : Fin 6} (hm : m ≠ 0) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenO3 cohenT (cyclicQ 2))),
      rho (qmat J a f g) = negRefl (uvec o3v 0 - uvec o3v m) := by
  fin_cases m
  · exact absurd rfl hm
  · obtain ⟨g, hg, e⟩ := exists_negRefl_O3 h hV 0 0 0
    refine ⟨g, hg, e.trans ?_⟩
    rw [← negRefl_neg', neg_sub]; rfl
  · obtain ⟨g, hg, e⟩ := exists_negRefl_O3 h hV 3 0 1
    refine ⟨g, hg, e.trans ?_⟩
    rw [← negRefl_neg', neg_sub]; rfl
  · obtain ⟨g, hg, e⟩ := exists_negRefl_O3 h hV 3 0 2
    exact ⟨g, hg, e⟩
  · obtain ⟨g, hg, e⟩ := exists_negRefl_O3 h hV 0 1 2
    refine ⟨g, hg, e.trans ?_⟩
    rw [← negRefl_neg', neg_sub]; rfl
  · obtain ⟨g, hg, e⟩ := exists_negRefl_O3 h hV 0 2 1
    refine ⟨g, hg, e.trans ?_⟩
    rw [← negRefl_neg', neg_sub]; rfl

/-- **Cohen's `O₃`.** In every quaternionic frame, the reflections of Cohen's root system `O₃`
[Coh80, Table II], with `γᵐ` in the second family, generate the group `o3Model` of the simplex
`o3v`. -/
theorem reflClosure_cohenO3 :
    Subgroup.closure (cohenRefls J a f (cohenSigma cohenO3 cohenT (cyclicQ 2))) =
      o3Model h hV o3v_gram := by
  set W := Subgroup.closure (cohenRefls J a f (cohenSigma cohenO3 cohenT (cyclicQ 2)))
  have hGJ : ∀ g ∈ W, ∀ x, J (g x) = g (J x) := fun g hg => comm_of_mem_closure hg
  have hle : W ≤ o3Model h hV o3v_gram := by
    rw [Subgroup.closure_le]
    rintro r ⟨hrJ, _, ⟨x, hx, t, -, η, hη, rfl⟩, hq⟩
    refine ⟨hrJ, ?_⟩
    show rho _ ∈ a5Group o3v_gram
    simp only at hq
    rw [hq, cmat_cconj_mul]
    rcases eq_or_eq_neg_of_mem_cyclicQ_two hη with rfl | rfl
    · rw [Units.val_one, mul_one, Units.mul_inv, cmat_one, rho_one]
      exact id_mem_a5Group o3v_gram
    · have hu := nsq_ne_zero_of_o3 hx
      obtain ⟨i, j, hij, e⟩ := exists_zax_o3 hx
      rw [val_neg_one_units, mul_neg_one, neg_mul, Units.mul_inv, rho_cmat_neg_one hu]
      rw [show (nsq (cconj x))⁻¹ • axis (cconj x) = zax (cconj x) from rfl, e]
      exact negRefl_mem_a5Group o3v_gram hij
  have hneg : LinearIsometryEquiv.neg ℂ ∈ W := by
    have hx : (fun i => ![cδ ^ ((0 : Fin 3) : ℕ) * o3a 0, cγ ^ ((0 : Fin 3) : ℕ) * o3b 0] i *
        o3c 0) ∈ cohenO3 := ⟨0, 0, 0, rfl⟩
    have hy : (fun i => ![cδ ^ ((0 : Fin 3) : ℕ) * o3a 1, cγ ^ ((0 : Fin 3) : ℕ) * o3b 1] i *
        o3c 1) ∈ cohenO3 := ⟨1, 0, 0, rfl⟩
    refine neg_mem_of_cmat h hV hx hy neg_one_mem_cyclicQ_two (nsq_ne_zero_of_o3 hx)
      (nsq_ne_zero_of_o3 hy) ?_
    rw [cmat_rmul_neg_one _ (o3c_ne_zero 0), cmat_rmul_neg_one _ (o3c_ne_zero 1)]
    have hp : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
    simpa [o3a, o3b] using cmat_orthJ (Real.sqrt 2) hp
  have hsw : ∀ σ ∈ {σ : Perm (Fin 6) | ∃ m, m ≠ 0 ∧ σ = swap 0 m}, ∃ k ∈ W,
      rho (qmat J a f k) = ((Perm.sign σ : ℤ) : ℝ) • pmat o3v_gram σ := by
    rintro σ ⟨m, hm, rfl⟩
    obtain ⟨k, hk, ek⟩ := exists_swap_O3 h hV hm
    refine ⟨k, hk, ?_⟩
    rw [ek, pmat_swap o3v_gram (Ne.symm hm), Perm.sign_swap (Ne.symm hm)]
    simp
  have key : ∀ π : Perm (Fin 6), ∃ k ∈ W,
      rho (qmat J a f k) = ((Perm.sign π : ℤ) : ℝ) • pmat o3v_gram π := by
    intro π
    have hπ : π ∈ Subgroup.closure {σ : Perm (Fin 6) | ∃ m, m ≠ 0 ∧ σ = swap 0 m} := by
      rw [closure_starSwap_fin 5]; exact Subgroup.mem_top π
    induction hπ using Subgroup.closure_induction'' with
    | mem σ hσ => exact hsw σ hσ
    | inv_mem σ hσ =>
      obtain ⟨m, hm, rfl⟩ := hσ
      rw [swap_inv]
      exact hsw _ ⟨m, hm, rfl⟩
    | one => exact ⟨1, W.one_mem, by rw [h.rho_one hV, pmat_one]; simp⟩
    | mul σ τ _ _ ihσ ihτ =>
      obtain ⟨k₁, hk₁, e₁⟩ := ihσ
      obtain ⟨k₂, hk₂, e₂⟩ := ihτ
      exact ⟨k₁ * k₂, W.mul_mem hk₁ hk₂, by
        rw [h.rho_mul hV (hGJ k₁ hk₁) (hGJ k₂ hk₂), e₁, e₂, sign_smul_pmat_mul]⟩
  refine le_antisymm hle fun g hg => ?_
  obtain ⟨π, e⟩ := (mem_o3Model h hV o3v_gram hg.1).mp hg
  obtain ⟨k, hk, ek⟩ := key π
  exact h.mem_of_rho_eq hV hGJ hneg hg.1 hk fun y => by rw [e, ek]

end OrderThree

end SymplecticReflectionGroup
