/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwo

/-!
# Comparison with Cohen's Table II: the system `R`

The reflections in Cohen's root lines of `R` [Coh80, Table II] generate the group of the
coordinate system `R` in the frame obtained by multiplying every coordinate by `i`. Cohen's root
lines arise from four vectors by permuting the coordinates and multiplying them by elements of
`Q₈`; these operations preserve the vectors obtained from the base vectors of `R`.

This is the row `R` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-- The base vectors of `R`. -/
noncomputable abbrev rB : Set (Fin 3 → ℍ) := cBase phQ8 ry

theorem qI_mem_phQ8 : qI ∈ phQ8 := Or.inr (Or.inr (Or.inl rfl))

theorem qI_mul_star_qI : qI * star qI = 1 := isPhaseGroup_phQ8.mul_star qI_mem_phQ8

/-! ### Symmetries -/

/-- Multiplying the coordinates `l` and `m` by `c` and `c̄` preserves the vectors obtained from the
base vectors of `R`. -/
theorem reflGen_twist {l m : Fin 3} (hlm : l ≠ m) {c : ℍ} (hc : c ∈ phQ8) {w : Fin 3 → ℍ}
    (hw : ReflGen rB w) :
    ReflGen rB (fun j => if j = l then w l * c else if j = m then w m * star c else w j) := by
  rw [← crefl_pv_one_pv hlm (isPhaseGroup_phQ8.normSq_eq c hc)]
  exact .refl (pv_reflGen hlm isPhaseGroup_phQ8.one_mem) (.refl (pv_reflGen hlm hc) hw)

/-- Multiplying the coordinates by `a, b, c ∈ Q₈` with `abc = ±1` preserves the vectors obtained
from the base vectors of `R`. -/
theorem reflGen_diag {a b c : ℍ} (ha : a ∈ phQ8) (hb : b ∈ phQ8) (h : a * b * c ∈ phC2)
    {w : Fin 3 → ℍ} (hw : ReflGen rB w) : ReflGen rB (fun j => w j * ![a, b, c] j) := by
  have hP := isPhaseGroup_phQ8
  have h1 := reflGen_twist (l := 0) (m := 1) (by decide) ha hw
  have h2 := reflGen_twist (l := 1) (m := 2) (by decide) (hP.mul_mem _ ha _ hb) h1
  have hab : star (a * b) * (a * b) = 1 := by
    rw [star_mul_self, map_mul, hP.normSq_eq a ha, hP.normSq_eq b hb]; simp
  have hc : c = star (a * b) * (a * b * c) := by rw [← mul_assoc, hab, one_mul]
  have haa : star a * a = 1 := by rw [star_mul_self, hP.normSq_eq a ha]; simp
  refine ReflGen.signs (fun i => Or.inl ⟨i, rfl⟩) h2 fun j => ?_
  fin_cases j
  · left; rfl
  · left
    show w 1 * b = w 1 * star a * (a * b)
    rw [mul_assoc, ← mul_assoc (star a), haa, one_mul]
  · show w 2 * c = w 2 * star (a * b) ∨ w 2 * c = -(w 2 * star (a * b))
    rcases h with e | e <;> rw [e] at hc <;> rw [hc]
    · left; rw [mul_one]
    · right; rw [mul_neg_one, mul_neg]

theorem reflGen_perm (σ : Equiv.Perm (Fin 3)) {w : Fin 3 → ℍ} (hw : ReflGen rB w) :
    ReflGen rB (fun j => w (σ j)) :=
  ReflGen.perm (fun _ _ hlm => pv_reflGen hlm isPhaseGroup_phQ8.neg_one_mem) σ hw

theorem rev_mem_phC2 {a b c : ℍ} (ha : a ∈ phQ8) (hb : b ∈ phQ8) (hc : c ∈ phQ8)
    (h : a * b * c ∈ phC2) : c * b * a ∈ phC2 := by
  have h1 : a * c * b ∈ phC2 := swap_mem_phC2' hb hc h
  have h2 : c * a * b ∈ phC2 := swap_mem_phC2 ha hc h1
  exact swap_mem_phC2' ha hb h2

theorem star_mul_qI_eq (x y : ℍ) : star (x * y) * qI = star y * qI * (star qI * star x * qI) := by
  rw [star_mul, show star y * qI * (star qI * star x * qI) = star y * (qI * star qI) * star x * qI
    by noncomm_ring, qI_mul_star_qI, mul_one]

/-- The image in the frame `(i fᵥ)ᵥ` of a vector `(a V₀, b V₁, c V₂)` with permuted coordinates. -/
theorem reflGen_image (σ : Equiv.Perm (Fin 3)) {a b c : ℍ} (ha : a ∈ phQ8) (hb : b ∈ phQ8)
    (hc : c ∈ phQ8) (h : a * b * c ∈ phC2) {V : Fin 3 → ℍ}
    (hX : ReflGen rB fun i => star (V i) * qI) :
    ReflGen rB (coordChange (dmat qI) (cconj fun j => ![a * V 0, b * V 1, c * V 2] (σ j))) := by
  have hP := isPhaseGroup_phQ8
  have hq := qI_mem_phQ8
  have mem : ∀ x ∈ phQ8, star qI * star x * qI ∈ phQ8 := fun x hx =>
    hP.mul_mem _ (hP.mul_mem _ (hP.star_mem _ hq) _ (hP.star_mem _ hx)) _ hq
  have hcond : star qI * star a * qI * (star qI * star b * qI) * (star qI * star c * qI) ∈ phC2 := by
    rw [show star qI * star a * qI * (star qI * star b * qI) * (star qI * star c * qI) =
      star qI * (star a * (qI * star qI) * star b * (qI * star qI) * star c) * qI by noncomm_ring,
      qI_mul_star_qI, mul_one, mul_one, ← star_mul, ← star_mul, ← mul_assoc]
    rcases star_mem_phC2 (rev_mem_phC2 ha hb hc h) with e | e <;> rw [e]
    · left; rw [mul_one, star_mul_self, normSq_qi, Quaternion.coe_one]
    · right; rw [mul_neg_one, neg_mul, star_mul_self, normSq_qi, Quaternion.coe_one]; rfl
  have := reflGen_perm σ (reflGen_diag (mem a ha) (mem b hb) hcond hX)
  convert this using 1
  funext ν
  rw [coordChange_dmat]
  simp only [cconj]
  generalize σ ν = i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    exact star_mul_qI_eq _ _

/-! ### Cohen's root lines -/

/-- The root lines of `R` in [Coh80, Table II], spanned by the printed vectors `(2, 0, 0)`,
`(1, p, 0) ᾱ`, `(p, q, r α)` and `(ρ p ω², σ q ω j, r)` with `p, q, r ∈ Q₈`, `pqr = ±1`, and their
coordinate permutations, each divided by its norm `2`, in Cohen's coordinates. Here
`α = (1 - i - j - √5 k)/2`, `ω = (-1 + i + j + k)/2`, `ρ = 2 cos(π/5)` and `σ = 2 cos(3π/5)`. -/
def cohenR : Set (Fin 3 → ℍ) :=
  {w | ∃ σ : Equiv.Perm (Fin 3), ∃ p q r : ℍ, p ∈ phQ8 ∧ q ∈ phQ8 ∧ r ∈ phQ8 ∧ p * q * r ∈ phC2 ∧
    ((w = fun j => ![1, 0, 0] (σ j)) ∨
      (w = fun j => ![half * star cohenAlpha, half * (p * star cohenAlpha), 0] (σ j)) ∨
      (w = fun j => ![half * p, half * q, half * (r * cohenAlpha)] (σ j)) ∨
      (w = fun j => ![half * (gr * (p * qω ^ 2)), half * ((1 - gr) * (q * qω * qJ)), half * r]
        (σ j)))}

theorem half_comm' (x : ℍ) : half * x = x * half := Quaternion.coe_commutes _ x

theorem gr_comm (x : ℍ) : (gr : ℍ) * x = x * gr := Quaternion.coe_commutes _ x

/-- The unit relating the fourth printed vector of `R` to a reflection. -/
noncomputable def rq4 : ℍ := ⟨0, (gr - 1) / 2, gr / 2, -1 / 2⟩

theorem normSq_rq4 : normSq rq4 = 1 := by
  have := gr_sq
  simp only [rq4, normSq_def']; nlinarith

/-- The permutation `(0 ↦ 2, 1 ↦ 0, 2 ↦ 1)`. -/
def rTau : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- Decides an identity of explicit quaternions with coordinates in `ℚ(√2, √5)`. -/
local macro "rnum" : tactic => `(tactic| ((ext <;> simp [cbasis, pv, crefl, cinner, Fin.sum_univ_three,
  cohenAlpha, qω, gr, ry, half, isq, qI, qJ, qK, rTau, rq4, Quaternion.coe_mul_eq_smul, sq, two_mul,
  QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat,
  QuaternionAlgebra.imK_ofNat, -Quaternion.coe_inv,
  -Quaternion.coe_div] <;> ring_nf <;>
  simp only [sqrt5_sq, sqrt5_cube, sqrt5_four, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)] <;> ring_nf) <;> done))

theorem cohenR_X1 : ReflGen rB fun i => star (![(1 : ℍ), 0, 0] i) * qI := by
  have := ReflGen.lsmul qI normSq_qi (ReflGen.base (cbasis_mem_cBase (P := phQ8) (y₀ := ry) 0))
  convert this using 1
  funext i; fin_cases i <;> simp [cbasis]

theorem cohenR_X2 :
    ReflGen rB fun i => star (![half * star cohenAlpha, half * star cohenAlpha, 0] i) * qI := by
  have hn : normSq (isq * cohenAlpha * qI) = 1 := by
    rw [map_mul, map_mul, normSq_cohenAlpha, normSq_qi, isq, normSq_coe, isq_sq_real]; norm_num
  have := ReflGen.lsmul _ hn (pv_reflGen (P := phQ8) (y₀ := ry) (l := 0) (m := 1) (by decide)
    isPhaseGroup_phQ8.one_mem)
  convert this using 1
  funext i; fin_cases i <;> rnum

theorem cohenR_X3 :
    ReflGen rB fun i => star (![half, half, half * cohenAlpha] i) * qI := by
  have := ReflGen.lsmul qI normSq_qi (base_reflGen (y₀ := ry) isPhaseGroup_phQ8
    isPhaseGroup_phQ8.one_mem (show -qK ∈ phQ8 by simp [phQ8]))
  convert this using 1
  funext i; fin_cases i <;> rnum

set_option maxHeartbeats 4000000 in
theorem cohenR_X4 :
    ReflGen rB fun i => star (![half * (gr * qω ^ 2), half * ((1 - gr) * (qω * qJ)), half] i) *
      qI := by
  have ha := reflGen_perm rTau (base_reflGen (y₀ := ry) isPhaseGroup_phQ8
    isPhaseGroup_phQ8.one_mem (show qK ∈ phQ8 by simp [phQ8]))
  have ht : ReflGen rB ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), ry] := ReflGen.base (Or.inr (Or.inr rfl))
  have := ReflGen.lsmul rq4 normSq_rq4 (ReflGen.refl ha ht)
  convert this using 1
  funext i; fin_cases i <;> rnum


theorem comm2 {c : ℍ} (hc : ∀ x, c * x = x * c) (p y : ℍ) : c * (p * y) = p * (c * y) := by
  rw [← mul_assoc, hc p, mul_assoc]

theorem one_sub_gr_comm' (x : ℍ) : (1 - (gr : ℍ)) * x = x * (1 - (gr : ℍ)) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, gr_comm]

/-- **Cohen's root lines of `R` give vectors obtained from the base vectors of `R`.** -/
theorem cohenR_reflGen {w : Fin 3 → ℍ} (hw : w ∈ coordChange (dmat qI) '' (cconj '' cohenR)) :
    ReflGen rB w := by
  have hP := isPhaseGroup_phQ8
  obtain ⟨_, ⟨_, ⟨σ, p, q, r, hp, hq, hr, h, h1 | h1 | h1 | h1⟩, rfl⟩, rfl⟩ := hw <;> subst h1
  · have e : (fun j => ![(1 : ℍ), 0, 0] (σ j)) =
        fun j => ![1 * ![(1 : ℍ), 0, 0] 0, 1 * ![(1 : ℍ), 0, 0] 1, 1 * ![(1 : ℍ), 0, 0] 2] (σ j) := by
      simp
    rw [e]; exact reflGen_image σ hP.one_mem hP.one_mem hP.one_mem (by simp [phC2]) cohenR_X1
  · set V : Fin 3 → ℍ := ![half * star cohenAlpha, half * star cohenAlpha, 0]
    have e : (fun j => ![half * star cohenAlpha, half * (p * star cohenAlpha), 0] (σ j)) =
        fun j => ![1 * V 0, p * V 1, star p * V 2] (σ j) := by
      funext j; generalize σ j = i
      fin_cases i <;> simp [V, comm2 half_comm']
    rw [e]
    exact reflGen_image σ hP.one_mem hp (hP.star_mem _ hp)
      (by rw [one_mul, hP.mul_star hp]; exact Or.inl rfl) cohenR_X2
  · set V : Fin 3 → ℍ := ![half, half, half * cohenAlpha]
    have e : (fun j => ![half * p, half * q, half * (r * cohenAlpha)] (σ j)) =
        fun j => ![p * V 0, q * V 1, r * V 2] (σ j) := by
      funext j; generalize σ j = i
      fin_cases i <;> simp [V, comm2 half_comm', half_comm']
    rw [e]; exact reflGen_image σ hp hq hr h cohenR_X3
  · set V : Fin 3 → ℍ := ![half * (gr * qω ^ 2), half * ((1 - gr) * (qω * qJ)), half]
    have e : (fun j => ![half * (gr * (p * qω ^ 2)), half * ((1 - gr) * (q * qω * qJ)), half * r]
        (σ j)) = fun j => ![p * V 0, q * V 1, r * V 2] (σ j) := by
      funext j; generalize σ j = i
      fin_cases i <;> simp only [V, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · rw [comm2 gr_comm, comm2 half_comm']
      · rw [mul_assoc q, comm2 one_sub_gr_comm', comm2 half_comm']
      · exact half_comm' r
    rw [e]; exact reflGen_image σ hp hq hr h cohenR_X4

/-! ### The base vectors from Cohen's root lines -/

theorem rB_subset_rSet : rB ⊆ rSet := by
  have hP := isPhaseGroup_phQ8
  rintro _ (⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | rfl)
  · exact Or.inl ⟨1, map_one _, Or.inl ⟨i, by simp⟩⟩
  · exact Or.inl ⟨isq * (1 + qI), normSq_isq_one_add isPureUnit_qI,
      Or.inr (Or.inl ⟨l, m, u, hlm, hu, pw3_eq l m u⟩)⟩
  · refine Or.inl ⟨1, map_one _, Or.inr (Or.inr ⟨1, 1, hP.one_mem, 1, hP.one_mem,
      funext fun ν => ?_⟩)⟩
    fin_cases ν <;> simp

theorem cbasis_mem_image (i : Fin 3) :
    cbasis i ∈ unitHull (coordChange (dmat qI) '' (cconj '' cohenR)) := by
  have hP := isPhaseGroup_phQ8
  refine ⟨star qI, by rw [normSq_star, normSq_qi], _, ⟨_, ⟨_, ⟨Equiv.swap 0 i, 1, 1, 1,
    hP.one_mem, hP.one_mem, hP.one_mem, by simp [phC2], Or.inl rfl⟩, rfl⟩, rfl⟩,
    funext fun ν => ?_⟩
  rw [coordChange_dmat]
  fin_cases i <;> fin_cases ν <;> simp [cconj, cbasis, Equiv.swap_apply_def, star_mul_self, normSq_qi]

theorem pw3_mem_image {l m n : Fin 3} (σ : Equiv.Perm (Fin 3)) (hl : σ l = 0) (hm : σ m = 1)
    (hn : σ n = 2) {u : ℍ} (hu : u ∈ phQ8) :
    pw3 l m u ∈ unitHull (coordChange (dmat qI) '' (cconj '' cohenR)) := by
  have hP := isPhaseGroup_phQ8
  have hq := qI_mem_phQ8
  set p := qI * star u * star qI with hpdef
  have hp : p ∈ phQ8 :=
    hP.mul_mem _ (hP.mul_mem _ hq _ (hP.star_mem _ hu)) _ (hP.star_mem _ hq)
  have hsq : star qI * qI = 1 := by rw [star_mul_self, normSq_qi, Quaternion.coe_one]
  have hα : star cohenAlpha * cohenAlpha * half = 1 := by
    rw [star_mul_self, normSq_cohenAlpha, half, ← Quaternion.coe_mul]; norm_num
  have hlm : l ≠ m := fun e => by rw [e, hm] at hl; exact absurd hl (by decide)
  have hln : l ≠ n := fun e => by rw [e, hn] at hl; exact absurd hl (by decide)
  have hmn : m ≠ n := fun e => by rw [e, hn] at hm; exact absurd hm (by decide)
  refine ⟨wq * star (cohenAlpha * qI), ?_, _, ⟨_, ⟨_, ⟨σ, p, 1, star p, hp, hP.one_mem,
    hP.star_mem _ hp, by rw [mul_one, hP.mul_star hp]; exact Or.inl rfl, Or.inr (Or.inl rfl)⟩,
    rfl⟩, rfl⟩, funext fun ν => ?_⟩
  · rw [map_mul, normSq_star, map_mul, normSq_wq, normSq_cohenAlpha, normSq_qi]; norm_num
  have hsh : star half = half := Quaternion.star_coe _
  have key_l : wq * star (cohenAlpha * qI) * (star (half * star cohenAlpha) * qI) = wq := by
    rw [star_mul, star_mul, star_star, hsh]
    rw [show wq * (star qI * star cohenAlpha) * (cohenAlpha * half * qI) =
      wq * (star qI * (star cohenAlpha * cohenAlpha * half) * qI) by noncomm_ring, hα, mul_one,
      hsq, mul_one]
  have key_m : wq * star (cohenAlpha * qI) * (star (half * (p * star cohenAlpha)) * qI) =
      wq * u := by
    have hsp : star p = qI * u * star qI := by rw [hpdef]; simp [star_mul, mul_assoc]
    rw [star_mul, star_mul, star_mul, star_star, hsp, hsh]
    calc wq * (star qI * star cohenAlpha) * (cohenAlpha * (qI * u * star qI) * half * qI)
        = wq * (star qI * star cohenAlpha) * (cohenAlpha * half * (qI * u * star qI) * qI) := by
          rw [mul_assoc cohenAlpha (qI * u * star qI) half, ← half_comm']; noncomm_ring
      _ = wq * (star qI * (star cohenAlpha * cohenAlpha * half) * qI) * u * (star qI * qI) := by
          noncomm_ring
      _ = wq * u := by rw [hα, mul_one, hsq, mul_one, mul_one]
  rw [coordChange_dmat]
  simp only [cconj]
  rcases fin3_cover hlm hln hmn ν with rfl | rfl | rfl
  · rw [hl]; simp only [Matrix.cons_val_zero]; rw [key_l]; simp [pw3, cbasis, hlm]
  · rw [hm]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [key_m]
    simp [pw3, cbasis, hlm.symm]
  · rw [hn]
    simp [pw3, cbasis, hln.symm, hmn.symm]

theorem t0_mem_image :
    ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), ry] ∈
      unitHull (coordChange (dmat qI) '' (cconj '' cohenR)) := by
  have hk : qK ∈ phQ8 := by simp [phQ8]
  refine ⟨qJ, normSq_qj, _, ⟨_, ⟨_, ⟨1, qK, qK, -1, hk, hk, isPhaseGroup_phQ8.neg_one_mem,
    by simp [phC2, qK, Quaternion.ext_iff], Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩, rfl⟩,
    funext fun ν => ?_⟩
  rw [coordChange_dmat]
  fin_cases ν <;> simp only [cconj, Equiv.Perm.coe_one, id] <;> rnum

theorem rB_subset_image : rB ⊆ unitHull (coordChange (dmat qI) '' (cconj '' cohenR)) := by
  rintro _ (⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | rfl)
  · exact cbasis_mem_image i
  · fin_cases l <;> fin_cases m <;> simp at hlm
    · exact pw3_mem_image (n := 2) 1 rfl rfl rfl hu
    · exact pw3_mem_image (n := 1) (Equiv.swap 1 2) rfl rfl rfl hu
    · exact pw3_mem_image (n := 2) (Equiv.swap 0 1) rfl rfl rfl hu
    · exact pw3_mem_image (n := 0) rTau rfl rfl rfl hu
    · exact pw3_mem_image (n := 1) rTau.symm rfl rfl rfl hu
    · exact pw3_mem_image (n := 0) (Equiv.swap 0 2) rfl rfl rfl hu
  · exact t0_mem_image

section GroupR

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-- **Cohen's `R`.** Let `f` be an orthonormal frame of three vectors spanning `V`. The reflections
in the vectors with coordinates in Cohen's root lines of `R` [Coh80, Table II] with respect to `f`
generate the group of the coordinate system `R` with respect to the frame `(i fᵥ)ᵥ`. -/
theorem reflClosure_cohenR {f : Fin 3 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v) :
    ∃ g : Fin 3 → V, (∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0) ∧
      (∀ v, fproj J g v = v) ∧
      reflClosure J (fcomb J f '' (cconj '' cohenR)) = reflClosure J (fcomb J g '' rSet) :=
  ⟨_, frameChange_orthonormal hf (dmat_col normSq_qi),
    frameChange_span (dmat_row normSq_qi) hf hspan (dmat_col normSq_qi),
    reflClosure_eq_of_frameChange' (dmat_row normSq_qi) hf hspan (dmat_col normSq_qi)
      (fun _ hb => sum_normSq_cBase isPhaseGroup_phQ8.normSq_eq normSq_ry hb)
      (fun w hw => by
        rcases hw with hw | ⟨a, ha, b, hb, rfl⟩
        · exact reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 hw
        · exact .refl (reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 ha)
            (reflGen_of_mem_coordSet3 isPhaseGroup_phQ8 hb))
      (rB_subset_rSet.trans (subset_unitHull _)) (fun _ hw => cohenR_reflGen hw)
      rB_subset_image⟩

end GroupR

end SymplecticReflectionGroup
