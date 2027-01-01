/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.SymplecticRepresentation

/-!
# The symmetric cube of the binary icosahedral group

The binary icosahedral group `I` is a subgroup of `SL₂(ℂ)`. We show that the third symmetric power
of its representation on `ℂ²` is an irreducible symplectic reflection representation of `I` on `ℂ⁴`
(`SymplecticReflectionGroup.SymmetricCube.isIrreducible_cubeRep`,
`SymplecticReflectionGroup.SymmetricCube.isSymplecticReflectionRepresentation_cubeRep`). An element
of order three has the eigenvalues `ω, ω⁻¹` on `ℂ²`, so it has the eigenvalues `1, ω, ω⁻¹, 1` on the
symmetric cube and is a symplectic reflection there.

The proofs are our own.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure ComplexReflectionGroup
open scoped ComplexConjugate

namespace SymplecticReflectionGroup

namespace SymmetricCube

/-! ### The symmetric cube -/

/-- The action of the matrix `(a, b; c, d)` on the cubic monomials `x³, x²y, xy², y³`. -/
def cubeMatrix (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a ^ 3, 3 * a ^ 2 * b, 3 * a * b ^ 2, b ^ 3;
     a ^ 2 * c, a ^ 2 * d + 2 * a * b * c, b ^ 2 * c + 2 * a * b * d, b ^ 2 * d;
     a * c ^ 2, b * c ^ 2 + 2 * a * c * d, a * d ^ 2 + 2 * b * c * d, b * d ^ 2;
     c ^ 3, 3 * c ^ 2 * d, 3 * c * d ^ 2, d ^ 3]

/-- The symmetric cube is multiplicative. -/
theorem cubeMatrix_mul (a b c d a' b' c' d' : ℂ) :
    cubeMatrix a b c d * cubeMatrix a' b' c' d' =
      cubeMatrix (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cubeMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The symmetric cube of the action of the quaternions on `ℂ²`: `q = a + b j` acts on `ℂ²` by
the matrix `(a, b; -b̄, ā)`. -/
noncomputable def cubeHom : ℍ →* Matrix (Fin 4) (Fin 4) ℂ where
  toFun q := cubeMatrix (fst q) (snd q) (-conj (snd q)) (conj (fst q))
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cubeMatrix]
  map_mul' p q := by
    rw [cubeMatrix_mul]
    congr 1
    · rw [fst_mul]; ring1
    · rw [snd_mul]
    · rw [snd_mul]; simp
    · rw [fst_mul]; simp; ring_nf

/-- The symplectic form on the cubic monomials which is invariant under `SL₂(ℂ)`. -/
def cubeForm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, -3, 0; 0, 3, 0, 0; -1, 0, 0, 0]

/-- The symmetric cube of a matrix of determinant `1` preserves the symplectic form `cubeForm`. -/
theorem cubeMatrix_transpose_mul (a b c d : ℂ) (h : a * d - b * c = 1) :
    (cubeMatrix a b c d).transpose * cubeForm * cubeMatrix a b c d = cubeForm := by
  have h3 : (a * d - b * c) ^ 3 = 1 := by rw [h, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cubeMatrix, cubeForm, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first
    | ring1
    | linear_combination h3
    | linear_combination -h3
    | linear_combination 3 * h3
    | linear_combination -3 * h3

/-- The trace of the symmetric cube of a matrix of determinant `1` and trace `t` is `t³ - 2t`. -/
theorem trace_cubeMatrix (a b c d : ℂ) (h : a * d - b * c = 1) :
    (cubeMatrix a b c d).trace = (a + d) ^ 3 - 2 * (a + d) := by
  simp [Matrix.trace, Fin.sum_univ_four, cubeMatrix]
  linear_combination (-2 * (a + d)) * h

theorem fst_mul_conj_add (q : ℍ) (hq : Quaternion.normSq q = 1) :
    fst q * conj (fst q) - snd q * -conj (snd q) = 1 := by
  rw [Quaternion.normSq_def'] at hq
  apply Complex.ext
  · simp [fst, snd]; nlinarith
  · simp [fst, snd]; ring

/-- The trace of the symmetric cube of a unit quaternion. -/
theorem trace_cubeHom {q : ℍ} (hq : Quaternion.normSq q = 1) :
    (cubeHom q).trace = (2 * q.re : ℝ) ^ 3 - 2 * (2 * q.re : ℝ) := by
  have h : fst q + conj (fst q) = ((2 * q.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [fst]; ring
  change (cubeMatrix _ _ _ _).trace = _
  rw [trace_cubeMatrix _ _ _ _ (fst_mul_conj_add q hq), h]

/-- The symmetric cube of the binary icosahedral group `I`. -/
noncomputable def cubeRep : Representation ℂ cohenI (Fin 4 → ℂ) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin 4) (Fin 4) ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom.comp
    cubeHom).comp ((Units.coeHom ℍ).comp cohenI.subtype)

theorem cubeRep_apply (q : cohenI) (v : Fin 4 → ℂ) :
    cubeRep q v = (cubeHom ((q : ℍˣ) : ℍ)).mulVec v := rfl

/-! ### Elements of order three -/

/-- For `q` with `|q| = 1` and `2 Re q = -1` the space `(1 - Sym³ q) ℂ⁴` has dimension two. -/
theorem finrank_range_one_sub {q : ℍ} (hq : Quaternion.normSq q = 1) (hr : 2 * q.re = -1) :
    finrank ℂ (LinearMap.range (1 - Matrix.toLinAlgEquiv' (cubeHom q))) = 2 := by
  set A : End ℂ (Fin 4 → ℂ) := Matrix.toLinAlgEquiv' (cubeHom q) with hA
  have h1 := sq_eq_two_re_mul_sub_one hq
  have h2 : q * q + q + 1 = 0 := by
    rw [h1, hr]; simp; abel
  have h3 : q ^ 3 = 1 := by
    have : q ^ 3 - 1 = (q - 1) * (q * q + q + 1) := by noncomm_ring
    rw [h2, mul_zero] at this
    exact sub_eq_zero.mp this
  have hA3 : A ^ 3 = 1 := by rw [hA, ← map_pow, ← map_pow, h3, map_one, map_one]
  have ht1 : LinearMap.trace ℂ _ A = 1 := by
    rw [hA]
    change LinearMap.trace ℂ _ (Matrix.toLin' (cubeHom q)) = 1
    rw [Matrix.trace_toLin'_eq, trace_cubeHom hq, hr]; norm_num
  have hq2 : Quaternion.normSq (q * q) = 1 := by rw [map_mul, hq, one_mul]
  have hr2 : 2 * (q * q).re = -1 := by
    rw [h1, hr]; simp; linarith
  have ht2 : LinearMap.trace ℂ _ (A ^ 2) = 1 := by
    rw [hA, ← map_pow, ← map_pow, pow_two]
    change LinearMap.trace ℂ _ (Matrix.toLin' (cubeHom (q * q))) = 1
    rw [Matrix.trace_toLin'_eq, trace_cubeHom hq2, hr2]; norm_num
  -- the projection onto the fixed space
  set P : End ℂ (Fin 4 → ℂ) := (3 : ℂ)⁻¹ • (1 + A + A ^ 2) with hP
  have hAP : A * P = P := by
    rw [hP, mul_smul_comm, mul_add, mul_add, mul_one, ← pow_succ', hA3, ← pow_two]
    congr 1; abel
  have hproj : LinearMap.IsProj (LinearMap.ker (1 - A)) P := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      exact (LinearMap.congr_fun hAP v).symm
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
      have hv2 : (A ^ 2) v = v := by
        rw [pow_two]; change A (A v) = v; rw [hv.symm, hv.symm]
      rw [hP, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply, hv2, hv.symm,
        one_apply_eq_self]
      module
  have h4 := hproj.trace
  rw [hP, _root_.map_smul, _root_.map_add, _root_.map_add, ht1, ht2, LinearMap.trace_one,
      finrank_fin_fun] at h4
  have h5 : finrank ℂ (LinearMap.ker (1 - A)) = 2 := by
    have : ((finrank ℂ (LinearMap.ker (1 - A)) : ℕ) : ℂ) = (2 : ℕ) := by
      rw [← h4]; norm_num
    exact_mod_cast this
  have h6 := LinearMap.finrank_range_add_finrank_ker (1 - A)
  rw [h5, finrank_fin_fun] at h6
  omega

/-- The group `I` is generated by its elements `q` with `2 Re q = -1`. -/
theorem closure_two_re_eq_neg_one :
    Subgroup.closure {q : cohenI | 2 * ((q : ℍˣ) : ℍ).re = -1} = ⊤ := by
  set N := (Subgroup.closure {q : cohenI | 2 * ((q : ℍˣ) : ℍ).re = -1}).map cohenI.subtype with hN
  have hre : ∀ x ∈ cohenI, 2 * (x : ℍ).re = -1 → x ∈ N := fun x hx h =>
    ⟨⟨x, hx⟩, Subgroup.subset_closure h, rfl⟩
  -- the element `(-1 - i + j - k) / 2`
  set w : ℍˣ := ju * ωu * ju⁻¹ with hw
  have hwI : w ∈ cohenI := cohenI.mul_mem (cohenI.mul_mem ju_mem_cohenI ωu_mem_cohenI)
    (cohenI.inv_mem ju_mem_cohenI)
  have hju : (ju⁻¹ : ℍˣ) = -ju := by
    rw [inv_eq_iff_mul_eq_one]
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_neg, val_ju, Units.val_one]
    ext <;> simp
  have hwv : (w : ℍ) = ⟨-1 / 2, -1 / 2, 1 / 2, -1 / 2⟩ := by
    rw [hw, hju]
    simp only [Units.val_mul, Units.val_neg, val_ju, ωu, Units.val_mk0, qω]
    ext <;> simp <;> ring
  have hwinv : ((w⁻¹ : ℍˣ) : ℍ) = ⟨-1 / 2, 1 / 2, -1 / 2, 1 / 2⟩ := by
    rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq (normSq_of_mem_cohenI hwI), hwv]
    ext <;> simp <;> ring
  have hwN : w ∈ N := hre w hwI (by rw [hwv]; norm_num)
  have key : ∀ x ∈ cohenI, 2 * ((w⁻¹ : ℍˣ) * (x : ℍ) : ℍ).re = -1 → x ∈ N := fun x hx h => by
    have h1 := N.mul_mem hwN (hre (w⁻¹ * x) (cohenI.mul_mem (cohenI.inv_mem hwI) hx)
      (by rw [Units.val_mul]; exact h))
    rwa [mul_inv_cancel_left] at h1
  have hi : iu ∈ N := key iu iu_mem_cohenI (by rw [hwinv, val_iu]; simp)
  have hσ : σu ∈ N := key σu σu_mem_cohenI (by rw [hwinv, σu, Units.val_mk0, qσ]; simp; ring)
  have hk : iu * ju ∈ N := key _ (cohenI.mul_mem iu_mem_cohenI ju_mem_cohenI) (by
    rw [hwinv, Units.val_mul, val_iu, val_ju]; simp)
  have hm : (-1 : ℍˣ) ∈ N := neg_one_mem_of hi
  have hneg : ∀ x ∈ N, -x ∈ N := fun x hx => by
    have := N.mul_mem hm hx; rwa [neg_one_mul] at this
  have hle : cohenI ≤ N := by
    rw [cohenI, Subgroup.closure_le]
    rintro x (⟨c, hc, hx⟩ | hx)
    · have hik : ((iu * ju : ℍˣ) : ℍ) = qk := by
        rw [Units.val_mul, val_iu, val_ju, qk]; ext <;> simp
      have hc' : ∃ y ∈ N, (y : ℍ) = (c : ℍ) := by
        rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
        · exact ⟨1, N.one_mem, by simp⟩
        · exact ⟨-1, hm, by ext <;> simp⟩
        · exact ⟨iu, hi, rfl⟩
        · exact ⟨-iu, hneg _ hi, by rw [Units.val_neg, val_iu]; ext <;> simp⟩
      obtain ⟨y, hy, hyc⟩ := hc'
      rcases hx with hx | hx
      · rw [show x = y from Units.ext (hx.trans hyc.symm)]; exact hy
      · rw [show x = y * (iu * ju) from
          Units.ext (by rw [Units.val_mul y, hik, hyc]; exact hx)]
        exact N.mul_mem hy hk
    · rw [Set.mem_singleton_iff.mp hx]; exact hσ
  refine eq_top_iff.mpr fun q _ => ?_
  obtain ⟨q', hq', h⟩ := hle q.2
  rwa [Subtype.ext h] at hq'

/-! ### Irreducibility -/

/-- The action of `i` on the symmetric cube. -/
theorem cubeHom_iu (v : Fin 4 → ℂ) : (cubeHom (iu : ℍ)).mulVec v =
    ![-Complex.I * v 0, Complex.I * v 1, -Complex.I * v 2, Complex.I * v 3] := by
  have h1 : fst (iu : ℍ) = Complex.I := by rw [val_iu]; apply Complex.ext <;> simp [fst]
  have h2 : snd (iu : ℍ) = 0 := by rw [val_iu]; apply Complex.ext <;> simp [snd]
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h4 : (-Complex.I) ^ 3 = Complex.I := by rw [Odd.neg_pow (by decide), h3, neg_neg]
  change (cubeMatrix _ _ _ _).mulVec v = _
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cubeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h3, h4]

/-- The action of `j` on the symmetric cube. -/
theorem cubeHom_ju (v : Fin 4 → ℂ) : (cubeHom (ju : ℍ)).mulVec v =
    ![v 3, -v 2, v 1, -v 0] := by
  have h1 : fst (ju : ℍ) = 0 := by rw [val_ju]; apply Complex.ext <;> simp [fst]
  have h2 : snd (ju : ℍ) = 1 := by rw [val_ju]; apply Complex.ext <;> simp [snd]
  have h3 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  change (cubeMatrix _ _ _ _).mulVec v = _
  rw [h1, h2]
  funext i
  fin_cases i <;> simp [cubeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h3]

theorem cubeHom_apply_zero (q : ℍ) (α β : ℂ) : (cubeHom q).mulVec ![α, 0, β, 0] 0 =
    fst q ^ 3 * α + 3 * fst q * snd q ^ 2 * β := by
  change (cubeMatrix _ _ _ _).mulVec _ 0 = _
  simp [cubeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem cubeHom_apply_two (q : ℍ) (α β : ℂ) : (cubeHom q).mulVec ![α, 0, β, 0] 2 =
    fst q * conj (snd q) ^ 2 * α +
      (fst q * conj (fst q) ^ 2 - 2 * snd q * conj (snd q) * conj (fst q)) * β := by
  change (cubeMatrix _ _ _ _).mulVec _ 2 = _
  simp [cubeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, -mul_eq_mul_right_iff,
    -mul_eq_mul_left_iff]
  ring

/-- The symmetric cube of `I` is irreducible. -/
theorem isIrreducible_cubeRep : IsIrreducible (Set.range cubeRep) := by
  intro E hE
  have hE' : ∀ q ∈ cohenI, ∀ v ∈ E, (cubeHom (q : ℍ)).mulVec v ∈ E := fun q hq v hv =>
    hE _ ⟨⟨q, hq⟩, rfl⟩ ⟨v, hv, rfl⟩
  have heven : ∀ v ∈ E, (![v 0, 0, v 2, 0] : Fin 4 → ℂ) ∈ E := fun v hv => by
    have h1 := E.smul_mem (1 / 2) (E.add_mem hv
      (E.smul_mem Complex.I (hE' iu iu_mem_cohenI v hv)))
    rw [cubeHom_iu] at h1
    convert h1 using 1
    funext i
    fin_cases i
    · change v 0 = 1 / 2 * (v 0 + Complex.I * (-Complex.I * v 0))
      linear_combination (v 0 / 2) * Complex.I_sq
    · change 0 = 1 / 2 * (v 1 + Complex.I * (Complex.I * v 1))
      linear_combination (-v 1 / 2) * Complex.I_sq
    · change v 2 = 1 / 2 * (v 2 + Complex.I * (-Complex.I * v 2))
      linear_combination (v 2 / 2) * Complex.I_sq
    · change 0 = 1 / 2 * (v 3 + Complex.I * (Complex.I * v 3))
      linear_combination (-v 3 / 2) * Complex.I_sq
  have hj : ∀ v ∈ E, (![v 3, -v 2, v 1, -v 0] : Fin 4 → ℂ) ∈ E := fun v hv => by
    have := hE' ju ju_mem_cohenI v hv
    rwa [cubeHom_ju] at this
  refine or_iff_not_imp_left.mpr fun hne => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨α, β, hαβ, hu⟩ : ∃ α β : ℂ, ¬ (α = 0 ∧ β = 0) ∧ (![α, 0, β, 0] : Fin 4 → ℂ) ∈ E := by
    by_cases h : v 0 = 0 ∧ v 2 = 0
    · refine ⟨v 3, v 1, fun h' => hv0 ?_, by simpa using heven _ (hj v hv)⟩
      funext i; fin_cases i
      · exact h.1
      · exact h'.2
      · exact h.2
      · exact h'.1
    · exact ⟨v 0, v 2, h, heven v hv⟩
  -- a group element which does not preserve the line of `(α, 0, β, 0)`
  have hD : ∃ q ∈ cohenI, α * (cubeHom (q : ℍ)).mulVec ![α, 0, β, 0] 2 -
      (cubeHom (q : ℍ)).mulVec ![α, 0, β, 0] 0 * β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon σu σu_mem_cohenI
    have h2 := hcon (ju * σu * ju⁻¹) (cohenI.mul_mem (cohenI.mul_mem ju_mem_cohenI σu_mem_cohenI)
      (cohenI.inv_mem ju_mem_cohenI))
    have hju : (ju⁻¹ : ℍˣ) = -ju := by
      rw [inv_eq_iff_mul_eq_one]
      refine Units.ext ?_
      simp only [Units.val_mul, Units.val_neg, val_ju, Units.val_one]
      ext <;> simp
    set a : ℂ := ⟨gr / 2, (1 - gr) / 2⟩ with ha
    have a1 : fst (σu : ℍ) = a := by apply Complex.ext <;> simp [σu, qσ, fst, a]
    have b1 : snd (σu : ℍ) = -1 / 2 := by apply Complex.ext <;> simp [σu, qσ, snd]
    have a2 : fst ((ju * σu * ju⁻¹ : ℍˣ) : ℍ) = conj a := by
      rw [hju]; apply Complex.ext <;> simp [σu, qσ, fst, a, val_ju]
    have b2 : snd ((ju * σu * ju⁻¹ : ℍˣ) : ℍ) = -1 / 2 := by
      rw [hju]; apply Complex.ext <;> simp [σu, qσ, snd, val_ju]
    rw [cubeHom_apply_zero, cubeHom_apply_two, a1, b1] at h1
    rw [cubeHom_apply_zero, cubeHom_apply_two, a2, b2] at h2
    have hc : conj (-1 / 2 : ℂ) = -1 / 2 := by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    rw [hc] at h1 h2
    rw [Complex.conj_conj] at h2
    have hn : a * conj a = 3 / 4 := by
      apply Complex.ext
      · simp [a]; nlinarith [gr_sq]
      · simp [a]; ring
    have hsub : a ^ 2 - conj a ^ 2 = (gr * (1 - gr) : ℝ) * Complex.I := by
      apply Complex.ext
      · simp [a, pow_two]
      · simp [a, pow_two]; ring
    have hne : a ^ 2 - conj a ^ 2 ≠ 0 := by
      rw [hsub]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero gr_pos.ne' ?_)) Complex.I_ne_zero
      intro h
      have := gr_sq
      rw [show gr = 1 by linarith] at this
      norm_num at this
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hn; norm_num at hn
    have h12 : (a ^ 2 - conj a ^ 2) * (α * β) = 0 := by
      linear_combination -(conj a) * h1 + a * h2 - 2 * ((a ^ 2 - conj a ^ 2) * (α * β)) * hn
    have hprod := (mul_eq_zero.mp h12).resolve_left hne
    have hq : a * (α ^ 2 - 3 * β ^ 2) = 0 := by
      linear_combination 4 * h1 - 4 * (a * conj a ^ 2 - conj a / 2 - a ^ 3) * hprod
    have hq' := (mul_eq_zero.mp hq).resolve_left ha0
    rcases mul_eq_zero.mp hprod with h | h
    · rw [h] at hq'
      have : β ^ 2 = 0 := by linear_combination (-1 / 3 : ℂ) * hq'
      exact hαβ ⟨h, pow_eq_zero_iff two_ne_zero |>.mp this⟩
    · rw [h] at hq'
      have : α ^ 2 = 0 := by linear_combination hq'
      exact hαβ ⟨pow_eq_zero_iff two_ne_zero |>.mp this, h⟩
  obtain ⟨q, hq, hD⟩ := hD
  have hu' := heven _ (hE' q hq _ hu)
  set α' := (cubeHom (q : ℍ)).mulVec ![α, 0, β, 0] 0
  set β' := (cubeHom (q : ℍ)).mulVec ![α, 0, β, 0] 2
  have he2 : (![0, 0, 1, 0] : Fin 4 → ℂ) ∈ E := by
    have h1 := E.smul_mem (α * β' - α' * β)⁻¹ (E.sub_mem (E.smul_mem α hu') (E.smul_mem α' hu))
    convert h1 using 1
    funext i
    fin_cases i <;> simp
    · right; ring
    · rw [inv_mul_cancel₀ hD]
  have he0 : (![1, 0, 0, 0] : Fin 4 → ℂ) ∈ E := by
    have h1 := E.smul_mem (α * β' - α' * β)⁻¹ (E.sub_mem (E.smul_mem β' hu) (E.smul_mem β hu'))
    convert h1 using 1
    funext i
    fin_cases i <;> simp
    · rw [mul_comm β' α, mul_comm β α', inv_mul_cancel₀ hD]
    · right; ring
  have he3 := hj _ he0
  have he1 := hj _ he2
  refine eq_top_iff.mpr fun x _ => ?_
  have h1 := E.sub_mem (E.add_mem (E.smul_mem (x 0) he0) (E.smul_mem (x 2) he2))
    (E.add_mem (E.smul_mem (x 1) he1) (E.smul_mem (x 3) he3))
  convert h1 using 1
  funext i
  fin_cases i <;> simp

/-! ### The symplectic form -/

/-- The symplectic form of the symmetric cube. -/
noncomputable def cubeBilin : LinearMap.BilinForm ℂ (Fin 4 → ℂ) := Matrix.toBilin' cubeForm

/-- The symplectic form of the symmetric cube in coordinates. -/
theorem cubeBilin_apply (x y : Fin 4 → ℂ) :
    cubeBilin x y = x 0 * y 3 - 3 * x 1 * y 2 + 3 * x 2 * y 1 - x 3 * y 0 := by
  rw [cubeBilin, Matrix.toBilin'_apply']
  simp [cubeForm, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- A matrix `M` with `Mᵀ B M = B` preserves the bilinear form of `B`. -/
theorem toBilin'_mulVec_mulVec {M B : Matrix (Fin 4) (Fin 4) ℂ} (h : M.transpose * B * M = B)
    (x y : Fin 4 → ℂ) : Matrix.toBilin' B (M.mulVec x) (M.mulVec y) = Matrix.toBilin' B x y := by
  conv_rhs => rw [← h]
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

/-- The symmetric cube of `I` is faithful. -/
theorem injective_cubeRep : Function.Injective cubeRep := by
  rw [injective_iff_map_eq_one]
  intro q hq
  have hn := fst_mul_conj_add _ (normSq_of_mem_cohenI q.2)
  have hM : cubeHom ((q : ℍˣ) : ℍ) = 1 := by
    have h1 : Matrix.toLinAlgEquiv' (cubeHom ((q : ℍˣ) : ℍ)) = 1 := hq
    exact Matrix.toLinAlgEquiv'.injective (by rw [h1, map_one])
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  have h11 := congrFun (congrFun hM 1) 1
  change cubeMatrix _ _ _ _ _ _ = _ at h00 h01 h11
  simp [cubeMatrix] at h00 h01 h11
  set a := fst ((q : ℍˣ) : ℍ)
  set b := snd ((q : ℍˣ) : ℍ)
  have ha : a ≠ 0 := fun h => by simp [h] at h00
  have hb : b = 0 := by tauto
  simp only [hb, mul_zero, zero_mul, neg_zero, add_zero, sub_zero] at h11 hn
  have ha1 : a = 1 := by
    have : a * (a * conj a) = 1 := by rw [← h11]; ring
    rwa [hn, mul_one] at this
  refine Subtype.ext (Units.ext ?_)
  have h1 := congrArg Complex.re ha1
  have h2 := congrArg Complex.im ha1
  have h3 := congrArg Complex.re hb
  have h4 := congrArg Complex.im hb
  simp [a, b, fst, snd] at h1 h2 h3 h4
  change ((q : ℍˣ) : ℍ) = 1
  ext <;> simp [h1, h2, h3, h4]

/-- The symmetric cube of `I` is a symplectic reflection representation. -/
theorem isSymplecticReflectionRepresentation_cubeRep :
    IsSymplecticReflectionRepresentation cubeBilin cubeRep where
  isAlt x := by rw [cubeBilin_apply]; ring
  nondegenerate := by
    have h : ∀ x : Fin 4 → ℂ, (∀ i, cubeBilin x (Pi.single i 1) = 0) → x = 0 := fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      rw [cubeBilin_apply] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      funext i; fin_cases i <;> simp_all
    have hs : ∀ x y, cubeBilin x y = -cubeBilin y x := fun x y => by
      rw [cubeBilin_apply, cubeBilin_apply]; ring
    exact ⟨fun x hx => h x fun i => hx _,
      fun y hy => h y fun i => by rw [hs, hy, neg_zero]⟩
  form_apply_apply q x y := by
    have h1 := cubeMatrix_transpose_mul _ _ _ _
      (fst_mul_conj_add _ (normSq_of_mem_cohenI q.2))
    exact toBilin'_mulVec_mulVec h1 x y
  injective := injective_cubeRep
  closure_eq_top := by
    refine eq_top_iff.mpr (closure_two_re_eq_neg_one ▸ Subgroup.closure_mono fun q hq => ?_)
    exact finrank_range_one_sub (normSq_of_mem_cohenI q.2) hq

end SymmetricCube

end SymplecticReflectionGroup
