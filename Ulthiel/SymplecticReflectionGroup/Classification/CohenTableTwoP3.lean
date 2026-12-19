/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoP2

/-!
# Comparison with Cohen's Table II: the row `P₃`

Cohen's root system `P₃` [Coh80, Table II] consists of the vectors
`((1 ± p)/√2, q)(1 + (1 + p)/√2)`, `(1 + √2, q)` and `(q, 1 + √2)` for `q ∈ D₂` and
`p = i, j, k`, with `H = C₂` and `K = O`. All its reflections have order two, and their axes are
long roots `(±eₐ ± e_b)/√2` of `B₅`. In every quaternionic frame they generate `pModel S₅`.

This is the row `P₃` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/
@[expose] public section

open Module Equiv Quaternion QuaternionicStructure Matrix

namespace SymplecticReflectionGroup

/-- The unit vector in the line of `u`, through its axis: `axis(u)/|u|²`. -/
noncomputable def zax (u : Fin 2 → ℍ) : Fin 5 → ℝ := (nsq u)⁻¹ • axis u

/-- The quaternion `x` in the last four coordinates of `ℝ⁵`. -/
def qv (x : ℍ) : Fin 5 → ℝ := ![0, x.re, x.imI, x.imJ, x.imK]

theorem qv_smul (c : ℝ) (x : ℍ) : qv (c • x) = c • qv x := by
  funext l; fin_cases l <;> simp [qv]

/-- The elements of `D₂` are signed coordinate vectors. -/
theorem qv_phQ8 {x : ℍ} (hx : x ∈ phQ8) :
    ∃ m : Fin 5, m ≠ 0 ∧ ∃ c : ℝ, c ^ 2 = 1 ∧ qv x = c • e5 m := by
  simp only [phQ8, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, 1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5]⟩
  · exact ⟨1, by decide, -1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5]⟩
  · exact ⟨2, by decide, 1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qI]⟩
  · exact ⟨2, by decide, -1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qI]⟩
  · exact ⟨3, by decide, 1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qJ]⟩
  · exact ⟨3, by decide, -1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qJ]⟩
  · exact ⟨4, by decide, 1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qK]⟩
  · exact ⟨4, by decide, -1, by norm_num, by funext l; fin_cases l <;> simp [qv, e5, qK]⟩

/-- `-σ_z` for a long root `z = r (c₁ eₐ + c₂ e_b)` is a signed transposition. -/
theorem negRefl_long {a b : Fin 5} (hab : a ≠ b) {r : ℝ} (hr : r ^ 2 = 1 / 2) {c₁ c₂ : ℝ}
    (h1 : c₁ ^ 2 = 1) (h2 : c₂ ^ 2 = 1) :
    negRefl (r • (c₁ • e5 a + c₂ • e5 b)) =
      spm (Equiv.swap a b) (fun l => if l = a ∨ l = b then c₁ * c₂ else -1) :=
  linearMap_ext_e5 fun l => by
    have hs : ∀ c : ℝ, c ^ 2 = 1 → c = 1 ∨ c = -1 := fun c hc => by
      have h : (c - 1) * (c + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp h with h | h
      · left; linarith
      · right; linarith
    rw [negRefl_apply, spm_e5]
    simp only [dot_smul_left, dot_add_left, dot_e5]
    have hba : b ≠ a := Ne.symm hab
    funext m
    rcases hs _ h1 with rfl | rfl <;> rcases hs _ h2 with rfl | rfl <;>
    · by_cases hla : l = a
      · subst hla
        by_cases hm : m = l <;> by_cases hmb : m = b <;>
          simp [hab, hba, hm, hmb, e5] <;> subst_vars <;> simp_all <;>
          nlinarith [hr]
      by_cases hlb : l = b
      · subst hlb
        by_cases hm : m = l <;> by_cases hma : m = a <;>
          simp [hab, hba, hm, hma, e5] <;> subst_vars <;> simp_all <;>
          nlinarith [hr]
      · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]
        simp [hla, hlb, Ne.symm hla, Ne.symm hlb]

theorem isSigns_long {a b : Fin 5} {c₁ c₂ : ℝ} (h1 : c₁ ^ 2 = 1) (h2 : c₂ ^ 2 = 1) :
    IsSigns (fun l => if l = a ∨ l = b then c₁ * c₂ else -1) := fun l => by
  have : (c₁ * c₂) ^ 2 = 1 := by rw [mul_pow, h1, h2, one_mul]
  have h : (c₁ * c₂ - 1) * (c₁ * c₂ + 1) = 0 := by linear_combination this
  show (if l = a ∨ l = b then c₁ * c₂ else -1) = 1 ∨ (if l = a ∨ l = b then c₁ * c₂ else -1) = -1
  split_ifs
  · rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith
  · right; rfl

/-- A reflection of order two with a long axis is good for `S₅`. -/
theorem goodM_of_zax {u : Fin 2 → ℍ} (hu : nsq u ≠ 0) {a b : Fin 5} (hab : a ≠ b) {r : ℝ}
    (hr : r ^ 2 = 1 / 2) {c₁ c₂ : ℝ} (h1 : c₁ ^ 2 = 1) (h2 : c₂ ^ 2 = 1)
    (hz : zax u = r • (c₁ • e5 a + c₂ • e5 b)) : GoodM ⊤ (cmat u (-1)) :=
  ⟨_, Subgroup.mem_top _, _, isSigns_long h1 h2, by
    rw [rho_cmat_neg_one hu, show (nsq u)⁻¹ • axis u = zax u from rfl, hz, negRefl_long hab hr h1 h2]⟩

theorem zax_rmul (x : Fin 2 → ℍ) {c : ℍ} (hc : c ≠ 0) :
    zax (cconj fun i => x i * c) = zax (cconj x) := by
  have e : (cconj fun i => x i * c) = fun i => star c * cconj x i := by
    funext i; simp [cconj, star_mul]
  have hn : normSq (star c) ≠ 0 := by rw [normSq_star]; exact (normSq_ne_zero).mpr hc
  rw [e, zax, zax, OrderThree.axis_lmul, nsq_lmul, smul_smul, mul_inv, mul_comm _ (nsq _)⁻¹,
    mul_assoc, inv_mul_cancel₀ hn, mul_one]


theorem zax_eq {u : Fin 2 → ℍ} {N : ℝ} (hN : nsq u = N) (hN0 : N ≠ 0) {v : Fin 5 → ℝ}
    (h : axis u = N • v) : zax u = v := by
  rw [zax, hN, h, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Reduction of polynomial identities modulo `r² = 1/2`, `|q|² = 1`, `|p|² = 1` and `σ² = 1`. -/
macro "rreduce" : tactic => `(tactic| first | ring1 | (ring_nf; simp only [*]; ring_nf))

section
variable {r : ℝ} (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r)

include hr hr0 in
theorem zax_famB {q : ℍ} (hq : normSq q = 1) :
    zax (cconj ![((1 + 2 * r : ℝ) : ℍ), q]) = r • (e5 0 + qv (star q)) := by
  rw [normSq_def'] at hq
  have hq2 : q.re ^ 2 = 1 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by linarith
  have hr3 : r ^ 3 = r / 2 := by rw [pow_succ, hr]; ring
  refine zax_eq (N := 4 + 4 * r) ?_ ?_ ?_
  · simp [nsq, cconj, normSq_def']; rreduce
  · positivity
  · funext l
    simp only [Pi.add_apply, Pi.smul_apply, e5, Pi.single_apply, smul_eq_mul]
    fin_cases l <;> simp [axis, cconj, qv, normSq_def'] <;> rreduce

include hr hr0 in
theorem zax_famC {q : ℍ} (hq : normSq q = 1) :
    zax (cconj ![q, ((1 + 2 * r : ℝ) : ℍ)]) = r • (-e5 0 + qv q) := by
  rw [normSq_def'] at hq
  have hq2 : q.re ^ 2 = 1 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by linarith
  have hr3 : r ^ 3 = r / 2 := by rw [pow_succ, hr]; ring
  refine zax_eq (N := 4 + 4 * r) ?_ ?_ ?_
  · simp [nsq, cconj, normSq_def']; rreduce
  · positivity
  · funext l
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e5, Pi.single_apply, smul_eq_mul]
    fin_cases l <;> simp [axis, cconj, qv, normSq_def'] <;> rreduce

include hr in
theorem zax_famA {p q : ℍ} (hp0 : p.re = 0) (hp : normSq p = 1) (hq : normSq q = 1) {σ : ℝ}
    (hσ : σ ^ 2 = 1) :
    zax (cconj ![r • (1 + σ • p), q]) = r • (qv (star q) + σ • qv (p * star q)) := by
  rw [normSq_def'] at hq hp
  have hq2 : q.re ^ 2 = 1 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by linarith
  have hp2 : p.imI ^ 2 = 1 - p.imJ ^ 2 - p.imK ^ 2 := by rw [hp0] at hp; linarith
  have hr3 : r ^ 3 = r / 2 := by rw [pow_succ, hr]; ring
  have hσ3 : σ ^ 3 = σ := by rw [pow_succ, hσ, one_mul]
  refine zax_eq (N := 2) ?_ two_ne_zero ?_
  · simp [nsq, cconj, normSq_def', hp0]; rreduce
  · funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases l <;> simp [axis, cconj, qv, normSq_def', hp0] <;> rreduce

include hr0 in
/-- The reflections in the orthogonal vectors `(1 + 2r, 1)` and `(-1, 1 + 2r)` multiply to `-1`. -/
theorem cmat_orth :
    cmat (cconj ![-1, ((1 + 2 * r : ℝ) : ℍ)]) (-1) * cmat (cconj ![((1 + 2 * r : ℝ) : ℍ), 1]) (-1) =
      -1 := by
  have hN : (1 + 2 * r) ^ 2 + 1 ≠ 0 := by positivity
  refine Matrix.ext fun j k => ?_
  fin_cases j <;> fin_cases k <;>
    simp [cmat, lmat, nsq, cconj, Matrix.mul_apply, Fin.sum_univ_two, normSq_def',
      Matrix.one_apply] <;> ext <;> simp <;> field_simp <;> rreduce

end

/-! ### The root system `P₃` -/

theorem sqrt2_inv_pos : 0 < (Real.sqrt 2)⁻¹ := by positivity

theorem one_add_sqrt2 : (1 + Real.sqrt 2 : ℝ) = 1 + 2 * (Real.sqrt 2)⁻¹ := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  linarith

/-- Cohen's vectors of the row `P₃` [Coh80, Table II]: `((1 ± p)/√2, q)(1 + (1 + p)/√2)`,
`(1 + √2, q)` and `(q, 1 + √2)` for `q ∈ D₂` and `p = i, j, k`; here `H = C₂` and `K = O`. -/
noncomputable def cohenP3 : Set (Fin 2 → ℍ) :=
  {x | ∃ q ∈ phQ8, x = ![((1 + Real.sqrt 2 : ℝ) : ℍ), q] ∨ x = ![q, ((1 + Real.sqrt 2 : ℝ) : ℍ)] ∨
    ∃ p ∈ ({qI, qJ, qK} : Set ℍ), ∃ σ ∈ ({1, -1} : Set ℝ),
      x = fun i => ![(Real.sqrt 2)⁻¹ • (1 + σ • p), q] i * (1 + (Real.sqrt 2)⁻¹ • (1 + p))}

/-- A long root `(c₁ eₐ + c₂ e_b)/√2` of `B₅`. -/
def IsLong (z : Fin 5 → ℝ) : Prop :=
  ∃ a b : Fin 5, a ≠ b ∧ ∃ c₁ c₂ : ℝ, c₁ ^ 2 = 1 ∧ c₂ ^ 2 = 1 ∧
    z = (Real.sqrt 2)⁻¹ • (c₁ • e5 a + c₂ • e5 b)

theorem nsq_ne_zero_of_isLong {u : Fin 2 → ℍ} (h : IsLong (zax u)) : nsq u ≠ 0 := by
  obtain ⟨a, b, hab, c₁, c₂, h1, -, e⟩ := h
  intro h0
  have e' : zax u a = (Real.sqrt 2)⁻¹ * c₁ := by
    rw [e]; simp [e5, Ne.symm hab]
  rw [zax, h0, _root_.inv_zero, zero_smul, Pi.zero_apply] at e'
  have hc : c₁ ≠ 0 := by rintro rfl; norm_num at h1
  exact mul_ne_zero sqrt2_inv_pos.ne' hc e'.symm

theorem dot_qv_star {p : ℍ} (hp0 : p.re = 0) (q : ℍ) : dot (qv (star q)) (qv (p * star q)) = 0 := by
  simp only [dot, Fin.sum_univ_five, qv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
    zero_add]
  qexpand
  rw [hp0]
  ring

theorem isLong_of_mem {x : Fin 2 → ℍ} (hx : x ∈ cohenP3) : IsLong (zax (cconj x)) := by
  obtain ⟨q, hq, rfl | rfl | ⟨p, hp, σ, hσ, rfl⟩⟩ := hx
  · rw [one_add_sqrt2, zax_famB sqrt2_inv_sq sqrt2_inv_pos (normSq_of_mem_phQ8 hq)]
    obtain ⟨m, hm, c, hc, e⟩ := qv_phQ8 (isPhaseGroup_phQ8.star_mem q hq)
    exact ⟨0, m, hm.symm, 1, c, one_pow _, hc, by rw [e, one_smul]⟩
  · rw [one_add_sqrt2, zax_famC sqrt2_inv_sq sqrt2_inv_pos (normSq_of_mem_phQ8 hq)]
    obtain ⟨m, hm, c, hc, e⟩ := qv_phQ8 hq
    exact ⟨0, m, hm.symm, -1, c, by norm_num, hc, by rw [e, neg_one_smul]⟩
  · have hp' : p ∈ phQ8 := by
      rcases hp with rfl | rfl | rfl <;> simp [phQ8]
    have hp0 : p.re = 0 := by
      rcases hp with rfl | rfl | rfl <;> simp [qI, qJ, qK]
    have hσ2 : σ ^ 2 = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hc : (1 + (Real.sqrt 2)⁻¹ • (1 + p) : ℍ) ≠ 0 := by
      intro h0
      have := congrArg (fun z : ℍ => z.re) h0
      simp [hp0] at this
      nlinarith [sqrt2_inv_pos]
    rw [zax_rmul _ hc, zax_famA sqrt2_inv_sq hp0 (normSq_of_mem_phQ8 hp') (normSq_of_mem_phQ8 hq) hσ2]
    have hsq := isPhaseGroup_phQ8.star_mem q hq
    obtain ⟨a, -, c₁, h1, e1⟩ := qv_phQ8 hsq
    obtain ⟨b, -, c₂, h2, e2⟩ := qv_phQ8 (isPhaseGroup_phQ8.mul_mem p hp' _ hsq)
    refine ⟨a, b, ?_, c₁, σ * c₂, h1, by rw [mul_pow, hσ2, h2, one_mul], by rw [e1, e2, smul_smul]⟩
    rintro rfl
    have hd := dot_qv_star hp0 q
    rw [e1, e2, dot_smul_left, dot_smul_right, dot_e5] at hd
    have h1' : c₁ ≠ 0 := by rintro rfl; norm_num at h1
    have h2' : c₂ ≠ 0 := by rintro rfl; norm_num at h2
    simp [h1', h2'] at hd

theorem eq_or_eq_neg_of_mem_cyclicQ_two {η : ℍˣ} (hη : η ∈ cyclicQ 2) : η = 1 ∨ η = -1 := by
  obtain ⟨c, hc, e⟩ := hη
  have h : (c - 1) * (c + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp h with h | h
  · left; ext1; rw [e, show c = 1 by linear_combination h]; simp
  · right; ext1; rw [e, show c = -1 by linear_combination h]; ext <;> simp

theorem neg_one_mem_cyclicQ_two : (-1 : ℍˣ) ∈ cyclicQ 2 := ⟨-1, by norm_num, by ext <;> simp⟩

/-- Every reflection of `P₃` is good for `S₅`. -/
theorem goodSub_P3 {x : Fin 2 → ℍ} (hx : x ∈ cohenP3) :
    ∃ hu : nsq (cconj x) ≠ 0, ∀ t ∈ cohenO, ∀ η ∈ cyclicQ 2, t * η * t⁻¹ ∈ goodSub ⊤ hu := by
  have hl := isLong_of_mem hx
  refine ⟨nsq_ne_zero_of_isLong hl, fun t _ η hη => ?_⟩
  rcases eq_or_eq_neg_of_mem_cyclicQ_two hη with rfl | rfl
  · rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  · rw [mul_neg_one, neg_mul, mul_inv_cancel]
    obtain ⟨a, b, hab, c₁, c₂, h1, h2, e⟩ := hl
    exact ⟨by simp, by
      rw [val_neg_one_units]
      exact goodM_of_zax (nsq_ne_zero_of_isLong ⟨a, b, hab, c₁, c₂, h1, h2, e⟩) hab sqrt2_inv_sq h1 h2 e⟩

/-- The transpositions `(0 m)` generate `S₅`. -/
theorem closure_starSwap : Subgroup.closure {σ : Perm (Fin 5) | ∃ m, m ≠ 0 ∧ σ = swap 0 m} = ⊤ := by
  rw [eq_top_iff, ← closure_swap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  by_cases ha : a = 0
  · subst ha; exact Subgroup.subset_closure ⟨b, hab.symm, rfl⟩
  by_cases hb : b = 0
  · subst hb; rw [swap_comm]; exact Subgroup.subset_closure ⟨a, ha, rfl⟩
  rw [← swap_mul_swap_mul_swap hb (Ne.symm hab), swap_comm b 0]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, ha, rfl⟩)
    (Subgroup.subset_closure ⟨b, hb, rfl⟩)) (Subgroup.subset_closure ⟨a, ha, rfl⟩)

/-- Elements `q` of `D₂` with `q̄ = eₘ` in the last four coordinates. -/
def qst : Fin 5 → ℍ := ![1, 1, -qI, -qJ, -qK]

theorem qst_mem (m : Fin 5) : qst m ∈ phQ8 := by
  fin_cases m <;> simp [qst, phQ8]

theorem neg_qst_mem (m : Fin 5) : -qst m ∈ phQ8 := by
  fin_cases m <;> simp [qst, phQ8]

theorem qv_star_qst {m : Fin 5} (hm : m ≠ 0) : qv (star (qst m)) = e5 m := by
  fin_cases m
  · exact absurd rfl hm
  all_goals funext l; fin_cases l <;> simp [qst, qv, e5, qI, qJ, qK]

theorem qv_neg (x : ℍ) : qv (-x) = -qv x := by
  funext l; fin_cases l <;> simp [qv]

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit h hV [FiniteDimensional ℂ V] in
theorem comm_of_mem_closure {S : Set ((Fin 2 → ℍ) × ℍ)} {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ Subgroup.closure (cohenRefls J a f S)) : ∀ x, J (g x) = g (J x) :=
  (Subgroup.closure_le (centralizerJ J)).mpr (fun r (hr : r ∈ cohenRefls J a f S) => hr.1) hg

/-- `-1` is a product of two reflections of order two in orthogonal roots. -/
theorem neg_mem_of_cmat {P : Set (Fin 2 → ℍ)} {K H : Subgroup ℍˣ} {x y : Fin 2 → ℍ} (hx : x ∈ P)
    (hy : y ∈ P) (hH : (-1 : ℍˣ) ∈ H) (hux : nsq (cconj x) ≠ 0) (huy : nsq (cconj y) ≠ 0)
    (e : cmat (cconj y) (-1) * cmat (cconj x) (-1) = -1) :
    LinearIsometryEquiv.neg ℂ ∈ Subgroup.closure (cohenRefls J a f (cohenSigma P K H)) := by
  have hn : normSq ((-1 : ℍˣ) : ℍ) = 1 := by simp
  have hM0 := cmat_unitary hux hn
  have hM1 := cmat_unitary huy hn
  have e' : ofMat h hV _ hM0 * ofMat h hV _ hM1 = LinearIsometryEquiv.neg ℂ := by
    refine eq_neg_of_qcrd h hV fun v => ?_
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h.qcrd_ofMat hV, h.qcrd_ofMat hV,
      Matrix.vecMul_vecMul, val_neg_one_units, e, Matrix.vecMul_neg, Matrix.vecMul_one]
  rw [← e']
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (ofMat_mem_cohenRefls h hV hx hH hM0))
    (Subgroup.subset_closure (ofMat_mem_cohenRefls h hV hy hH hM1))

theorem exists_negRefl_P3 {x : Fin 2 → ℍ} (hx : x ∈ cohenP3) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = negRefl (zax (cconj x)) := by
  have hu := nsq_ne_zero_of_isLong (isLong_of_mem hx)
  obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (K := cohenO) hx hu neg_one_mem_cyclicQ_two (by simp)
  exact ⟨g, hg, by rw [e, val_neg_one_units, rho_cmat_neg_one hu]; rfl⟩

/-- The reflection in `(1 + √2, ±q)` with `q̄ = eₘ` is a signed transposition `(0 m)`. -/
theorem exists_long0 {m : Fin 5} (hm : m ≠ 0) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = spm (swap 0 m) (fun l => if l = 0 ∨ l = m then c else -1) := by
  rcases hc with rfl | rfl
  · obtain ⟨g, hg, e⟩ := exists_negRefl_P3 h hV (x := ![((1 + Real.sqrt 2 : ℝ) : ℍ), qst m])
      ⟨qst m, qst_mem m, Or.inl rfl⟩
    rw [one_add_sqrt2, zax_famB sqrt2_inv_sq sqrt2_inv_pos (normSq_of_mem_phQ8 (qst_mem m)),
      qv_star_qst hm, show e5 0 + e5 m = (1 : ℝ) • e5 0 + (1 : ℝ) • e5 m by simp,
      negRefl_long (Ne.symm hm) sqrt2_inv_sq (by norm_num) (by norm_num), mul_one] at e
    exact ⟨g, hg, e⟩
  · obtain ⟨g, hg, e⟩ := exists_negRefl_P3 h hV (x := ![((1 + Real.sqrt 2 : ℝ) : ℍ), -qst m])
      ⟨-qst m, neg_qst_mem m, Or.inl rfl⟩
    rw [one_add_sqrt2, zax_famB sqrt2_inv_sq sqrt2_inv_pos (normSq_of_mem_phQ8 (neg_qst_mem m)),
      star_neg, qv_neg, qv_star_qst hm, show e5 0 + -e5 m = (1 : ℝ) • e5 0 + (-1 : ℝ) • e5 m by simp,
      negRefl_long (Ne.symm hm) sqrt2_inv_sq (by norm_num) (by norm_num), one_mul] at e
    exact ⟨g, hg, e⟩

/-- The product of the reflections in `(1 + √2, ±q)` changes the signs of `e₀` and `eₘ`. -/
theorem exists_diag0 {m : Fin 5} (hm : m ≠ 0) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = spm 1 (fun l => if l = 0 ∨ l = m then -1 else 1) := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_long0 h hV hm (Or.inl rfl)
  obtain ⟨g₂, hg₂, e₂⟩ := exists_long0 h hV hm (Or.inr rfl)
  refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
  rw [h.rho_mul hV (comm_of_mem_closure hg₁) (comm_of_mem_closure hg₂), e₁, e₂, spm_comp,
    swap_mul_self]
  congr 1
  funext k
  by_cases h0 : k = 0
  · subst h0; simp
  by_cases h1 : k = m
  · subst h1; simp
  · simp [swap_apply_of_ne_of_ne h0 h1, h0, h1]

omit [FiniteDimensional ℂ V] in
theorem exists_diag_mul {ε δ : Fin 5 → ℝ}
    (hε : ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = spm 1 ε)
    (hδ : ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = spm 1 δ) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))),
      rho (qmat J a f g) = spm 1 (fun l => ε l * δ l) := by
  obtain ⟨g₁, hg₁, e₁⟩ := hε
  obtain ⟨g₂, hg₂, e₂⟩ := hδ
  exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, by
    rw [h.rho_mul hV (comm_of_mem_closure hg₁) (comm_of_mem_closure hg₂), e₁, e₂, spm_comp,
      one_mul]; rfl⟩

/-- **Cohen's `P₃`.** In every quaternionic frame, the reflections of Cohen's root system `P₃`
[Coh80, Table II] generate the group `pModel S₅`. -/
theorem reflClosure_cohenP3 :
    Subgroup.closure (cohenRefls J a f (cohenSigma cohenP3 cohenO (cyclicQ 2))) = pModel h hV ⊤ := by
  have hx : ![((1 + Real.sqrt 2 : ℝ) : ℍ), 1] ∈ cohenP3 := ⟨1, by simp [phQ8], Or.inl rfl⟩
  have hy : ![-1, ((1 + Real.sqrt 2 : ℝ) : ℍ)] ∈ cohenP3 :=
    ⟨-1, by simp [phQ8], Or.inr (Or.inl rfl)⟩
  refine h.closure_eq_pModel hV (fun r (hr : r ∈ cohenRefls J a f _) => hr.1)
    (rho_cohenRefls fun x hx => goodSub_P3 hx)
    (neg_mem_of_cmat h hV hx hy neg_one_mem_cyclicQ_two
      (nsq_ne_zero_of_isLong (isLong_of_mem hx)) (nsq_ne_zero_of_isLong (isLong_of_mem hy))
      (by rw [one_add_sqrt2]; exact cmat_orth sqrt2_inv_pos)) ?_ closure_starSwap ?_
  · intro k
    have d1 := exists_diag0 h hV (m := 1) (by decide)
    have d2 := exists_diag0 h hV (m := 2) (by decide)
    have d3 := exists_diag0 h hV (m := 3) (by decide)
    have d4 := exists_diag0 h hV (m := 4) (by decide)
    rw [negRefl_e5]
    fin_cases k
    · obtain ⟨g, hg, e⟩ := exists_diag_mul h hV (exists_diag_mul h hV (exists_diag_mul h hV d1 d2) d3) d4
      exact ⟨g, hg, e.trans (by congr 1; funext l; fin_cases l <;> simp)⟩
    · obtain ⟨g, hg, e⟩ := exists_diag_mul h hV (exists_diag_mul h hV d2 d3) d4
      exact ⟨g, hg, e.trans (by congr 1; funext l; fin_cases l <;> simp)⟩
    · obtain ⟨g, hg, e⟩ := exists_diag_mul h hV (exists_diag_mul h hV d1 d3) d4
      exact ⟨g, hg, e.trans (by congr 1; funext l; fin_cases l <;> simp)⟩
    · obtain ⟨g, hg, e⟩ := exists_diag_mul h hV (exists_diag_mul h hV d1 d2) d4
      exact ⟨g, hg, e.trans (by congr 1; funext l; fin_cases l <;> simp)⟩
    · obtain ⟨g, hg, e⟩ := exists_diag_mul h hV (exists_diag_mul h hV d1 d2) d3
      exact ⟨g, hg, e.trans (by congr 1; funext l; fin_cases l <;> simp)⟩
  · rintro s ⟨m, hm, rfl⟩
    obtain ⟨g, hg, e⟩ := exists_long0 h hV hm (Or.inl rfl)
    exact ⟨g, hg, _, fun l => by split_ifs <;> simp, e⟩

end OrderThree

end SymplecticReflectionGroup
