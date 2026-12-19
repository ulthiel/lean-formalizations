/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoKQ
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoO3

/-!
# The rows `P₁`, `P₂`, `P₃` of Cohen's Table II: the group `K`

Cohen [Coh80, Table II] lists `K = D₂`, `T`, `O` for the root systems `P₁`, `P₂`, `P₃`. In a
quaternionic frame `(a, f)` their groups are `pModel T` for `T = πD₅π⁻¹`, `A₅`, `S₅`. A map with
`g a = λ a` has the matrix `diag(λ, μ)`, and `ρ(diag(λ, μ))` fixes `e₀` and acts by `q ↦ λ̄ q μ`
on `ℍ = ℝ⁴` (`rho_dmat`).

* For `S₅` the maps `q ↦ t̄ q t` with `t = i, j, ω, (-1 + i)/√2` are signed permutations, so
  `O ≤ K_a`, and `K_a = O` since `O` is a maximal finite subgroup of `ℍˣ`.
* For `A₅`: `T ≤ K_a ≤ O`, and `(-1 + i)/√2 ∉ K_a` because the signs have product `-1`.
* For `πD₅π⁻¹`: `D₂ ≤ K_a ≤ T`, and `ω ∉ K_a` since the only permutations fixing `0` are `1`
  and an involution.
* The roots of `P₁`, `P₂` have axes `±e_m`, which the model reaches from `e₀`. The roots of `P₃`
  have axes `(±e_p ± e_q)/√2`; the rotation by `π/4` in the plane of `e₀, e₁` commutes with the
  four signed permutations above, so its lift `u` has `K_{ua} = O`.

This checks three entries of the column `K` of Cohen's table (`CohenTableTwoK`). The computations
are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure Matrix Equiv

namespace SymplecticReflectionGroup

open OrderThree

/-! ### Diagonal matrices -/

/-- The diagonal matrix `diag(l, m)`. -/
def diagQ (l m : ℍ) : Matrix (Fin 2) (Fin 2) ℍ := !![l, 0; 0, m]

theorem dmat_unitary {l m : ℍ} (hl : normSq l = 1) (hm : normSq m = 1) :
    diagQ l m * (diagQ l m)ᴴ = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [diagQ, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.self_mul_star, hl, hm]

/-- The quaternion of the last four coordinates. -/
def qpart (y : Fin 5 → ℝ) : ℍ := ⟨y 1, y 2, y 3, y 4⟩

/-- **`ρ(diag(λ, μ))`** fixes the first coordinate and acts by `q ↦ λ̄ q μ` on `ℍ`. -/
theorem rho_dmat {l m : ℍ} (hl : normSq l = 1) (hm : normSq m = 1) (c : ℝ) (q : ℍ) :
    rho (diagQ l m) (mk5 c q) = mk5 c (star l * q * m) := by
  have hq : (⟨mk5 c q 1, mk5 c q 2, mk5 c q 3, mk5 c q 4⟩ : ℍ) = q := by ext <;> rfl
  rw [rho_apply, hatL_apply, hq, readL_apply]
  rw [normSq_def'] at hl hm
  funext k
  fin_cases k
  · simp [diagQ, Matrix.mul_apply, Fin.sum_univ_two, mk5]
    linear_combination (c / 2) * hl + (c / 2) * hm
  all_goals simp [diagQ, Matrix.mul_apply, Fin.sum_univ_two, mk5]

/-- The quaternions `0, 1, i, j, k` of the coordinates of `ℝ⁵`. -/
def qb : Fin 5 → ℍ := ![0, 1, qI, qJ, qK]

theorem e5_eq (k : Fin 5) : e5 k = mk5 (if k = 0 then 1 else 0) (qb k) := by
  funext l; fin_cases k <;> fin_cases l <;> simp [e5, mk5, qb, qI, qJ, qK]

theorem rho_dmat_e5 {l m : ℍ} (hl : normSq l = 1) (hm : normSq m = 1) (k : Fin 5) :
    rho (diagQ l m) (e5 k) = mk5 (if k = 0 then 1 else 0) (star l * qb k * m) := by
  rw [e5_eq, rho_dmat hl hm]

/-! ### Maps with diagonal matrix -/

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
/-- A map with `g a = λ a` has the matrix `diag(λ, μ)` with `|λ| = |μ| = 1`. -/
theorem IsQFrame.qmat_eq_dmat {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) {l : ℍ}
    (hga : g a = J.qsmul l a) :
    qmat J a f g = diagQ l (qmat J a f g 1 1) ∧ normSq l = 1 ∧ normSq (qmat J a f g 1 1) = 1 := by
  have U := h.qmat_mul_conjTranspose hV hg
  have e := h.qcrd_map hV hg a
  generalize qmat J a f g = M at U e ⊢
  rw [hga, qcrd_qsmul, h.qcrd_a] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp [vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
  have u00 := congrFun (congrFun U 0) 0
  have u10 := congrFun (congrFun U 1) 0
  have u11 := congrFun (congrFun U 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply] at u00 u10 u11
  rw [← e0, ← e1] at u00 u10
  simp only [star_zero, mul_zero, add_zero, Quaternion.self_mul_star, ite_true] at u00 u10
  have hl : normSq l = 1 := by simpa using congrArg QuaternionAlgebra.re u00
  have hl0 : star l ≠ 0 := by
    intro h0; rw [star_eq_zero] at h0; rw [h0, _root_.map_zero] at hl; exact zero_ne_one hl
  have h10 : M 1 0 = 0 := by
    have : M 1 0 * star l = 0 := by simpa using u10
    exact (mul_eq_zero.mp this).resolve_right hl0
  rw [h10] at u11
  simp only [star_zero, mul_zero, zero_add, Quaternion.self_mul_star, ite_true] at u11
  refine ⟨Matrix.ext fun i j => ?_, hl, by simpa using congrArg QuaternionAlgebra.re u11⟩
  fin_cases i <;> fin_cases j
  · exact e0.symm
  · exact e1.symm
  · exact h10
  · rfl

/-- The map with matrix `diag(λ, μ)` sends `a` to `λ a`. -/
theorem IsQFrame.ofMat_dmat_a {l m : ℍ} (hl : normSq l = 1) (hm : normSq m = 1) :
    ofMat h hV (diagQ l m) (dmat_unitary hl hm) a = J.qsmul l a := by
  rw [← h.fcomb_qcrd hV (ofMat h hV _ _ a), h.qcrd_ofMat hV, h.qcrd_a]
  conv_rhs => rw [← h.fcomb_qcrd hV a, h.qcrd_a, ← fcomb_lmul]
  congr 1
  funext k; fin_cases k <;> simp [vecMul, dotProduct, Fin.sum_univ_two, diagQ]

/-- `λ ∈ K_a(pModel T)` if `ρ(diag(λ, μ))` is a signed permutation with permutation in `T`. -/
theorem IsQFrame.mem_unitStab_pModel {T : Subgroup (Perm (Fin 5))} {u : ℍˣ} {m : ℍ}
    (hl : normSq (u : ℍ) = 1) (hm : normSq m = 1) (hT : rho (diagQ u m) ∈ spmSet T) :
    u ∈ unitStab J (pModel h hV T) a :=
  ⟨ofMat h hV _ (dmat_unitary hl hm), ⟨h.ofMat_comm hV _, by rw [h.qmat_ofMat hV]; exact hT⟩,
    h.ofMat_comm hV _, h.ofMat_dmat_a hV hl hm⟩

omit [FiniteDimensional ℂ V] in
/-- Conversely, every `λ ∈ K_a(pModel T)` comes from such a signed permutation. -/
theorem IsQFrame.exists_of_mem_unitStab_pModel {T : Subgroup (Perm (Fin 5))} {u : ℍˣ}
    (hu : u ∈ unitStab J (pModel h hV T) a) :
    normSq (u : ℍ) = 1 ∧ ∃ m : ℍ, normSq m = 1 ∧ rho (diagQ u m) ∈ spmSet T := by
  obtain ⟨g, hg, hgJ, hga⟩ := hu
  obtain ⟨e, hl, hm⟩ := h.qmat_eq_dmat hV hgJ hga
  exact ⟨hl, _, hm, e ▸ hg.2⟩

end OrderThree

/-! ### `O` is a maximal finite subgroup -/

/-- A finite group of unit quaternions containing a conjugate of `O` equals it. -/
theorem eq_of_map_conj_cohenO_le {K : Subgroup ℍˣ} [Finite K] (s : ℍˣ)
    (hle : cohenO.map (MulAut.conj s).toMonoidHom ≤ K) :
    K = cohenO.map (MulAut.conj s).toMonoidHom := by
  have hT := cohenT_lt_cohenO.le
  have hx := hle (mem_map_conj (r := s) (hT ωu_mem_cohenT))
  have hy := hle (mem_map_conj (r := s) (hT (cohenT.mul_mem (cohenT.mul_mem iu_mem_cohenT
    ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT))))
  have hxy : (s * ωu * s⁻¹) ^ 2 * (s * (iu * ωu * iu⁻¹) * s⁻¹) ^ 2 ≠
      (s * (iu * ωu * iu⁻¹) * s⁻¹) ^ 2 * (s * ωu * s⁻¹) ^ 2 := by
    intro e
    apply cohenT_sq_ne
    rw [conj_pow, conj_pow] at e
    have := congrArg (fun z => s⁻¹ * z * s) e
    simpa [mul_assoc] using this
  have hc := card_of_not_conj (K := K) fun r m => not_conj_of_sq_ne hx hy hxy r m
  have hcard : Nat.card (cohenO.map (MulAut.conj s).toMonoidHom) = 48 := by
    rw [Subgroup.card_map_of_injective (MulAut.conj s).injective, card_cohenO]
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [hcard] at hdvd
  have h48 : Nat.card K = 48 := by
    rcases hc with h | h | h <;> rw [h] at hdvd <;> omega
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [h48, hcard])).symm

theorem eq_cohenO_of_le {K : Subgroup ℍˣ} [Finite K] (hle : cohenO ≤ K) : K = cohenO := by
  have e : cohenO.map (MulAut.conj (1 : ℍˣ)).toMonoidHom = cohenO := by
    ext x; simp
  have := eq_of_map_conj_cohenO_le (K := K) 1 (by rw [e]; exact hle)
  rwa [e] at this

/-! ### The conjugations `q ↦ t̄ q t` -/

/-- The cyclic permutation `(2 3 4)` of the coordinates `i, j, k`. -/
def cyc234 : Perm (Fin 5) := ⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩

/-- The transposition `(3 4)` of the coordinates `j, k`. -/
def sw34 : Perm (Fin 5) := ⟨![0, 1, 2, 4, 3], ![0, 1, 2, 4, 3], by decide, by decide⟩

macro "conj_calc" : tactic => `(tactic| (
  refine linearMap_ext_e5 fun k => ?_
  rw [rho_dmat_e5 (by norm_num [normSq_def', val_iu', val_ju, val_ωu, val_ηu, qI]; try nlinarith [s2_sq])
    (by norm_num [normSq_def', val_iu', val_ju, val_ωu, val_ηu, qI]; try nlinarith [s2_sq]), spm_e5]
  funext l
  fin_cases k <;> fin_cases l <;>
    simp [mk5, e5, qb, cyc234, sw34, val_iu', val_ju, val_ωu, val_ηu, qI, qJ, qK, Pi.single_apply] <;>
    nlinarith [s2_sq]))

theorem rho_conj_iu : rho (diagQ iu iu) = spm 1 ![1, 1, 1, -1, -1] := by conj_calc
theorem rho_conj_ju : rho (diagQ ju ju) = spm 1 ![1, 1, -1, 1, -1] := by conj_calc
theorem rho_conj_ωu : rho (diagQ ωu ωu) = spm cyc234 ![1, 1, 1, 1, 1] := by conj_calc
theorem rho_conj_ηu : rho (diagQ ηu ηu) = spm sw34 ![1, 1, 1, 1, -1] := by conj_calc

/-- The sum of the coordinates; it is `1` on `1, i, j, k`. -/
def sQ (q : ℍ) : ℝ := q.re + q.imI + q.imJ + q.imK

theorem smul_mk5 (r c : ℝ) (q : ℍ) : r • mk5 c q = mk5 (r * c) ((r : ℍ) * q) := by
  funext k; fin_cases k <;> simp [mk5]

theorem mk5_inj {c c' : ℝ} {q q' : ℍ} (e : mk5 c q = mk5 c' q') : c = c' ∧ q = q' := by
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
  have e3 := congrFun e 3; have e4 := congrFun e 4
  simp [mk5] at e0 e1 e2 e3 e4
  exact ⟨e0, by ext <;> assumption⟩

/-- **Reading off `ρ(diag(λ, μ))` as a signed permutation:** it fixes `e₀`, and
`λ̄ q_k μ = ε_k q_{σ k}` for the coordinate quaternions `q_k`. -/
theorem spm_of_rho_diagQ {l m : ℍ} (hl : normSq l = 1) (hm : normSq m = 1) {σ : Perm (Fin 5)}
    {ε : Fin 5 → ℝ} (e : rho (diagQ l m) = spm σ ε) :
    σ 0 = 0 ∧ ε 0 = 1 ∧ ∀ k, k ≠ 0 → star l * qb k * m = (ε k : ℍ) * qb (σ k) := by
  have ek : ∀ k, mk5 (if k = 0 then 1 else 0) (star l * qb k * m) =
      mk5 (ε k * if σ k = 0 then 1 else 0) ((ε k : ℍ) * qb (σ k)) := fun k => by
    rw [← rho_dmat_e5 hl hm, e, spm_e5, e5_eq, smul_mk5]
  have h0 := (mk5_inj (ek 0)).1
  have hσ0 : σ 0 = 0 := by
    by_contra hne; simp [hne] at h0
  refine ⟨hσ0, by simpa [hσ0] using h0.symm, fun k _ => (mk5_inj (ek k)).2⟩

theorem sQ_smul_qb {c : ℝ} {n : Fin 5} (hn : n ≠ 0) : sQ ((c : ℍ) * qb n) = c := by
  fin_cases n <;> simp_all [sQ, qb, qI, qJ, qK]

/-! ### Affine permutations of `ℤ/5` -/

/-- The maps `x ↦ x + k` and `x ↦ k - x` of `ℤ/5`. -/
def affine5 : Subgroup (Perm (Fin 5)) where
  carrier := {σ | ∃ k : Fin 5, (∀ x, σ x = x + k) ∨ ∀ x, σ x = k - x}
  one_mem' := ⟨0, Or.inl fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨k, hk | hk⟩ ⟨l, hl | hl⟩
    · exact ⟨l + k, Or.inl fun x => by rw [Perm.mul_apply, hk, hl]; abel⟩
    · exact ⟨l + k, Or.inr fun x => by rw [Perm.mul_apply, hk, hl]; abel⟩
    · exact ⟨k - l, Or.inr fun x => by rw [Perm.mul_apply, hk, hl]; abel⟩
    · exact ⟨k - l, Or.inl fun x => by rw [Perm.mul_apply, hk, hl]; abel⟩
  inv_mem' := by
    rintro σ ⟨k, hk | hk⟩
    · refine ⟨-k, Or.inl fun x => ?_⟩
      rw [Perm.inv_eq_iff_eq, hk]; abel
    · refine ⟨k, Or.inr fun x => ?_⟩
      rw [Perm.inv_eq_iff_eq, hk]; abel

theorem dihedral5_le_affine5 : dihedral5 ≤ affine5 := by
  rw [dihedral5, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨1, Or.inl fun x => by simp⟩
  · exact ⟨0, Or.inr fun x => by simp⟩

/-- The permutations of `πD₅π⁻¹` fixing `0` are `1` and `π (x ↦ -x) π⁻¹`. -/
theorem eq_of_mem_dihedral5' {σ : Perm (Fin 5)} (hσ : σ ∈ dihedral5') (h0 : σ 0 = 0) :
    σ = 1 ∨ σ = π5 * Equiv.subLeft 0 * π5⁻¹ := by
  obtain ⟨τ, hτ, rfl⟩ := hσ
  obtain ⟨k, hk | hk⟩ := dihedral5_le_affine5 hτ
  · have hk0 : k = 0 := by
      have : τ 0 = 0 := by
        have e : π5 (τ (π5⁻¹ 0)) = 0 := h0
        rw [show π5⁻¹ 0 = 0 by decide] at e
        rw [← Perm.eq_inv_iff_eq] at e
        rw [e]; decide
      rw [hk, zero_add] at this; exact this
    left; ext x; simp [MulAut.conj_apply, hk, hk0]
  · have hk0 : k = 0 := by
      have : τ 0 = 0 := by
        have e : π5 (τ (π5⁻¹ 0)) = 0 := h0
        rw [show π5⁻¹ 0 = 0 by decide] at e
        rw [← Perm.eq_inv_iff_eq] at e
        rw [e]; decide
      rw [hk, sub_zero] at this; exact this
    right; ext x; simp [MulAut.conj_apply, hk, hk0, Equiv.subLeft]

theorem dihedral5'_le_alternatingGroup : dihedral5' ≤ alternatingGroup (Fin 5) := by
  rw [← closure_conj_subLeft, Subgroup.closure_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Perm.mem_alternatingGroup]
  revert k; decide

/-! ### The conjugations as quaternion identities -/

theorem normSq_ωu : normSq (ωu : ℍ) = 1 := by norm_num [normSq_def', val_ωu]
theorem normSq_ηu : normSq (ηu : ℍ) = 1 := by
  rw [normSq_def', val_ηu]; simp; nlinarith [s2_sq]

theorem conj_ηu_qI : star (ηu : ℍ) * qI * ηu = qI := by
  rw [val_ηu]; ext <;> simp [qI]; nlinarith [s2_sq]
theorem conj_ηu_qJ : star (ηu : ℍ) * qJ * ηu = qK := by
  rw [val_ηu]; ext <;> simp [qJ, qK]; nlinarith [s2_sq]
theorem conj_ηu_qK : star (ηu : ℍ) * qK * ηu = -qJ := by
  rw [val_ηu]; ext <;> simp [qJ, qK]; nlinarith [s2_sq]
theorem conj_ωu_qI : star (ωu : ℍ) * qI * ωu = qJ := by
  rw [val_ωu]; ext <;> simp [qI, qJ] <;> norm_num

/-- If `λ̄ q_k μ = ε_k q_{σ k}` with `|λ| = 1`, then `μ = λ ν` with `ν = ε₁ q_{σ 1}`. -/
theorem eq_mul_of_spm {l m : ℍ} (hl : normSq l = 1) {σ : Perm (Fin 5)} {ε : Fin 5 → ℝ}
    (hk : ∀ k, k ≠ 0 → star l * qb k * m = (ε k : ℍ) * qb (σ k)) :
    m = l * ((ε 1 : ℍ) * qb (σ 1)) := by
  rw [← hk 1 (by decide), show qb 1 = 1 from rfl, mul_one, ← mul_assoc, Quaternion.self_mul_star,
    hl]; simp

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.finite_unitStab_pModel (T : Subgroup (Perm (Fin 5))) :
    Finite (unitStab J (pModel h hV T) a) := by
  have : Finite (pModel h hV T) := finite_rhoPre h hV (finite_spmSet T)
  exact finite_unitStab fun h0 => by
    have := h.norm_a; rw [h0, norm_zero] at this; exact zero_ne_one this

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.unitStab_pModel_mono {T T' : Subgroup (Perm (Fin 5))} (hTT : T ≤ T') :
    unitStab J (pModel h hV T) a ≤ unitStab J (pModel h hV T') a := by
  rintro u ⟨g, ⟨hgJ', σ, hσ, rest⟩, hgJ, hga⟩
  exact ⟨g, ⟨hgJ', σ, hTT hσ, rest⟩, hgJ, hga⟩

theorem IsQFrame.iu_mem_unitStab_pModel (T : Subgroup (Perm (Fin 5))) :
    iu ∈ unitStab J (pModel h hV T) a :=
  h.mem_unitStab_pModel hV normSq_iu normSq_iu ⟨1, T.one_mem, _, by signs,
    by simp [Fin.prod_univ_five], rho_conj_iu⟩

theorem IsQFrame.ju_mem_unitStab_pModel (T : Subgroup (Perm (Fin 5))) :
    ju ∈ unitStab J (pModel h hV T) a :=
  h.mem_unitStab_pModel hV normSq_ju normSq_ju ⟨1, T.one_mem, _, by signs,
    by simp [Fin.prod_univ_five], rho_conj_ju⟩

theorem IsQFrame.ωu_mem_unitStab_pModel {T : Subgroup (Perm (Fin 5))} (hT : cyc234 ∈ T) :
    ωu ∈ unitStab J (pModel h hV T) a :=
  h.mem_unitStab_pModel hV normSq_ωu normSq_ωu ⟨cyc234, hT, _, by signs,
    by rw [show Perm.sign cyc234 = 1 by decide]; simp [Fin.prod_univ_five], rho_conj_ωu⟩

theorem IsQFrame.ηu_mem_unitStab_pModel {T : Subgroup (Perm (Fin 5))} (hT : sw34 ∈ T) :
    ηu ∈ unitStab J (pModel h hV T) a :=
  h.mem_unitStab_pModel hV normSq_ηu normSq_ηu ⟨sw34, hT, _, by signs,
    by rw [show Perm.sign sw34 = -1 by decide]; simp [Fin.prod_univ_five], rho_conj_ηu⟩

/-- **`K_a = O` for `pModel S₅`.** -/
theorem IsQFrame.unitStab_pModel_top : unitStab J (pModel h hV ⊤) a = cohenO := by
  have := h.finite_unitStab_pModel hV ⊤
  refine eq_cohenO_of_le ((Subgroup.closure_le _).2 (Set.union_subset ?_
    (Set.singleton_subset_iff.2 (h.ηu_mem_unitStab_pModel hV (Subgroup.mem_top _)))))
  exact cohenT_le (h.iu_mem_unitStab_pModel hV ⊤) (h.ju_mem_unitStab_pModel hV ⊤)
    (h.ωu_mem_unitStab_pModel hV (Subgroup.mem_top _))

omit [FiniteDimensional ℂ V] in
/-- `(−1 + i)/√2 ∉ K_a` for `pModel A₅`: the signs of `q ↦ λ̄ q μ` have product `-1`. -/
theorem IsQFrame.ηu_not_mem_unitStab_A5 :
    ηu ∉ unitStab J (pModel h hV (alternatingGroup (Fin 5))) a := by
  intro hη
  obtain ⟨hl, m, hm, σ, hσ, ε, hε, hd, e⟩ := h.exists_of_mem_unitStab_pModel hV hη
  obtain ⟨hσ0, hε0, hk⟩ := spm_of_rho_diagQ hl hm e
  rw [Perm.mem_alternatingGroup.mp hσ, Fin.prod_univ_five, hε0] at hd
  have hσk : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk0 e0 => hk0 (σ.injective (e0.trans hσ0.symm))
  have hεk : ∀ k, k ≠ 0 → ε k = sQ (star (ηu : ℍ) * qb k * m) := fun k hk0 => by
    rw [hk k hk0, sQ_smul_qb (hσk k hk0)]
  have hm' := eq_mul_of_spm hl hk
  have c : ∀ k, star (ηu : ℍ) * qb k * m = (star (ηu : ℍ) * qb k * ηu) * ((ε 1 : ℍ) * qb (σ 1)) :=
    fun k => by rw [hm']; noncomm_ring
  rw [hεk 2 (by decide), hεk 3 (by decide), hεk 4 (by decide), c, c, c] at hd
  simp only [qb, Matrix.cons_val] at hd
  rw [conj_ηu_qI, conj_ηu_qJ, conj_ηu_qK] at hd
  have h1 := hσk 1 (by decide)
  generalize σ 1 = n at h1 hd
  rcases hε 1 with e1 | e1 <;> rw [e1] at hd <;> fin_cases n <;>
    first | exact absurd rfl h1 | (simp [sQ, qI, qJ, qK] at hd; norm_num at hd)

/-- **`K_a = T` for `pModel A₅`.** -/
theorem IsQFrame.unitStab_pModel_A5 :
    unitStab J (pModel h hV (alternatingGroup (Fin 5))) a = cohenT := by
  have := h.finite_unitStab_pModel hV (alternatingGroup (Fin 5))
  set K := unitStab J (pModel h hV (alternatingGroup (Fin 5))) a
  have hle : K ≤ cohenO := (h.unitStab_pModel_top hV) ▸ h.unitStab_pModel_mono hV le_top
  have hge : cohenT ≤ K := cohenT_le (h.iu_mem_unitStab_pModel hV _)
    (h.ju_mem_unitStab_pModel hV _) (h.ωu_mem_unitStab_pModel hV (Perm.mem_alternatingGroup.mpr (by decide)))
  have h1 := Subgroup.card_dvd_of_le hle
  have h2 := Subgroup.card_dvd_of_le hge
  rw [card_cohenO] at h1
  rw [card_cohenT] at h2
  have hK : Nat.card K = 24 ∨ Nat.card K = 48 := by
    have := Nat.le_of_dvd (by norm_num) h1
    interval_cases hn : Nat.card K <;> simp_all
  rcases hK with hK | hK
  · exact (Subgroup.eq_of_le_of_card_ge hge (by rw [hK, card_cohenT])).symm
  · exfalso
    have e := Subgroup.eq_of_le_of_card_ge hle (by rw [hK, card_cohenO])
    exact h.ηu_not_mem_unitStab_A5 hV
      (show ηu ∈ K by rw [e]; exact Subgroup.subset_closure (Or.inr rfl))

omit [FiniteDimensional ℂ V] in
/-- `ω ∉ K_a` for `pModel (πD₅π⁻¹)`: the permutations fixing `0` are `1` and an involution. -/
theorem IsQFrame.ωu_not_mem_unitStab_D5 : ωu ∉ unitStab J (pModel h hV dihedral5') a := by
  intro hω
  obtain ⟨hl, m, hm, σ, hσ, ε, hε, -, e⟩ := h.exists_of_mem_unitStab_pModel hV hω
  obtain ⟨hσ0, -, hk⟩ := spm_of_rho_diagQ hl hm e
  have hm' := eq_mul_of_spm hl hk
  have e2 := hk 2 (by decide)
  rw [hm', show star (ωu : ℍ) * qb 2 * (ωu * ((ε 1 : ℍ) * qb (σ 1))) =
    (star (ωu : ℍ) * qI * ωu) * ((ε 1 : ℍ) * qb (σ 1)) by simp only [qb]; noncomm_ring,
    conj_ωu_qI] at e2
  rcases eq_of_mem_dihedral5' hσ hσ0 with rfl | rfl
  · have := congrArg QuaternionAlgebra.imJ e2
    rcases hε 1 with e1 | e1 <;> simp [qb, qI, qJ, e1] at this
  · have := congrArg QuaternionAlgebra.re e2
    rcases hε 1 with e1 | e1 <;>
      simp [qb, qI, qJ, qK, e1, show (π5 * Equiv.subLeft 0 * π5⁻¹ : Perm (Fin 5)) 1 = 3 by decide,
        show (π5 * Equiv.subLeft 0 * π5⁻¹ : Perm (Fin 5)) 2 = 4 by decide] at this

/-- **`K_a = D₂` for `pModel (πD₅π⁻¹)`.** -/
theorem IsQFrame.unitStab_pModel_D5 : unitStab J (pModel h hV dihedral5') a = dicyclicQ 2 := by
  have := h.finite_unitStab_pModel hV dihedral5'
  set K := unitStab J (pModel h hV dihedral5') a
  have hle : K ≤ cohenT :=
    (h.unitStab_pModel_A5 hV) ▸ h.unitStab_pModel_mono hV dihedral5'_le_alternatingGroup
  have hge : dicyclicQ 2 ≤ K :=
    dicyclicQ_two_le (h.iu_mem_unitStab_pModel hV _) (h.ju_mem_unitStab_pModel hV _)
  have h1 := Subgroup.card_dvd_of_le hle
  have h2 := Subgroup.card_dvd_of_le hge
  rw [card_cohenT] at h1
  rw [card_dicyclicQ_two] at h2
  have hK : Nat.card K = 8 ∨ Nat.card K = 24 := by
    have := Nat.le_of_dvd (by norm_num) h1
    interval_cases hn : Nat.card K <;> simp_all
  rcases hK with hK | hK
  · exact (Subgroup.eq_of_le_of_card_ge hge (by rw [hK, card_dicyclicQ_two])).symm
  · exfalso
    have e := Subgroup.eq_of_le_of_card_ge hle (by rw [hK, card_cohenT])
    exact h.ωu_not_mem_unitStab_D5 hV (show ωu ∈ K by rw [e]; exact ωu_mem_cohenT)

end OrderThree

/-! ### All roots of `P₁` and `P₂` -/

theorem exists_dihedral5' (m : Fin 5) : ∃ σ ∈ dihedral5', σ 0 = m :=
  ⟨_, conj_subLeft_mem (π5⁻¹ m), by revert m; decide⟩

macro "axis_calc" : tactic => `(tactic| (funext l; fin_cases l <;>
  norm_num [axis, e5, Pi.single_apply, nsq, cconj, normSq_def', cvec, cIm, cKm, qI, qJ, qK]))

theorem axis_cohenP1 {x : Fin 2 → ℍ} (hx : x ∈ cohenP1) :
    ∃ m : Fin 5, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ axis (cconj x) = (nsq (cconj x) * c) • e5 m := by
  simp only [cohenP1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, 1, Or.inl rfl, by axis_calc⟩, ⟨0, -1, Or.inr rfl, by axis_calc⟩,
    ⟨1, 1, Or.inl rfl, by axis_calc⟩, ⟨1, -1, Or.inr rfl, by axis_calc⟩,
    ⟨3, -1, Or.inr rfl, by axis_calc⟩, ⟨3, 1, Or.inl rfl, by axis_calc⟩,
    ⟨2, -1, Or.inr rfl, by axis_calc⟩, ⟨2, 1, Or.inl rfl, by axis_calc⟩,
    ⟨4, -1, Or.inr rfl, by axis_calc⟩, ⟨4, 1, Or.inl rfl, by axis_calc⟩]

theorem axis_cohenP2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) :
    ∃ m : Fin 5, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ axis (cconj x) = (nsq (cconj x) * c) • e5 m := by
  simp only [cohenP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, 1, Or.inl rfl, by axis_calc⟩, ⟨0, -1, Or.inr rfl, by axis_calc⟩,
    ⟨1, 1, Or.inl rfl, by axis_calc⟩, ⟨1, -1, Or.inr rfl, by axis_calc⟩,
    ⟨2, -1, Or.inr rfl, by axis_calc⟩, ⟨2, 1, Or.inl rfl, by axis_calc⟩,
    ⟨3, -1, Or.inr rfl, by axis_calc⟩, ⟨3, 1, Or.inl rfl, by axis_calc⟩,
    ⟨4, -1, Or.inr rfl, by axis_calc⟩, ⟨4, 1, Or.inl rfl, by axis_calc⟩]

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- Equality in the Cauchy–Schwarz inequality, for a unit vector `b`. -/
theorem eq_qsmul_of_normSq_eq {b c : V} (hb : ‖b‖ = 1) (h : normSq (J.qinner b c) = ‖c‖ ^ 2) :
    c = J.qsmul (J.qinner b c) b := by
  set s := J.qinner b c
  set w := c - J.qsmul s b
  have hw : J.qinner w w = 0 := by
    simp only [w, qinner_sub_left, qinner_sub_right, qinner_qsmul_left, qinner_qsmul_right,
      qinner_self_of_norm hb]
    rw [J.qinner_comm b c]
    rw [show J.qinner b c = s from rfl, one_mul, sub_self, mul_zero, sub_zero, self_mul_star, h]
    simp [qinner_self]
  have : ‖w‖ ^ 2 = 0 := by
    have h2 := congrArg (·.re) hw
    simp only [qinner_self, Quaternion.re_coe] at h2
    simpa using h2
  have : w = 0 := by simpa using this
  exact sub_eq_zero.mp this

variable [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- Every signed permutation of `spmSet T` is `ρ` of an element of `pModel T`. -/
theorem IsQFrame.exists_mem_pModel {T : Subgroup (Perm (Fin 5))}
    {A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (hA : A ∈ spmSet T) :
    ∃ g ∈ pModel h hV T, rho (qmat J a f g) = A := by
  obtain ⟨σ, hσ, ε, hε, hd, rfl⟩ := hA
  obtain ⟨g, hgJ, hdet, c, hc, e⟩ := h.exists_rho_eq hV (spm σ ε) (dot_spm hε)
  have e' : spm σ ε = c • rho (qmat J a f g) := LinearMap.ext fun y => by rw [e y]; rfl
  have hc1 : c = 1 := by
    have := congrArg LinearMap.det e'
    rw [det_spm, hd, LinearMap.det_smul, hdet, mul_one, Module.finrank_fin_fun] at this
    have h5 : c ^ 5 = c := by
      rw [show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, hc]; simp
    rw [h5] at this; exact this.symm
  have hr : rho (qmat J a f g) = spm σ ε := by rw [e', hc1, one_smul]
  exact ⟨g, ⟨hgJ, σ, hσ, ε, hε, hd, hr⟩, hr⟩

omit [FiniteDimensional ℂ V] in
/-- **Orbits of lines through axes.** If `g ∈ G` maps the axis of the unit vector `e` to `y` and
the axis of `v` is `‖v‖² y`, then `v` lies on the image of the line of `e`. -/
theorem IsQFrame.lineOrbit_of_rho {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {e v : V} (he : ‖e‖ = 1) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ G) (hgJ : ∀ x, J (g x) = g (J x))
    (hv : axis (qcrd J a f v) = ‖v‖ ^ 2 • rho (qmat J a f g) (axis (qcrd J a f e))) :
    LineOrbit J G e v := by
  have hnge : ‖g e‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he]
  rw [← h.axis_map hV hgJ] at hv
  have key := h.dot_axis hV (g e) v
  rw [hv, dot_smul_right, h.dot_axis_self hV hnge, hnge] at key
  have hN : normSq (J.qinner (g e) v) = ‖v‖ ^ 2 := by linarith
  exact ⟨g, hg, hgJ, _, eq_qsmul_of_normSq_eq hnge hN⟩

/-- **Lines with axis `±e_m`.** If `σ ∈ T` maps `0` to `m`, every vector whose axis is a multiple
of `±e_m` spans the image of the line of `a` under `pModel T`. -/
theorem IsQFrame.lineOrbit_pModel {T : Subgroup (Perm (Fin 5))} {m : Fin 5} {σ : Perm (Fin 5)}
    (hσ : σ ∈ T) (hσ0 : σ 0 = m) {c : ℝ} (hc : c = 1 ∨ c = -1) {v : V}
    (hv : axis (qcrd J a f v) = (‖v‖ ^ 2 * c) • e5 m) : LineOrbit J (pModel h hV T) a v := by
  set d : ℝ := ((Perm.sign σ : ℤ) : ℝ)
  have hd : d = 1 ∨ d = -1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [d, e]
  have hε : IsSigns ![c, c * d, 1, 1, 1] := by
    refine isSigns_vec hc ?_ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    rcases hc with rfl | rfl <;> rcases hd with e | e <;> rw [e] <;> norm_num
  have hprod : (∏ k, (![c, c * d, 1, 1, 1] : Fin 5 → ℝ) k) * Perm.sign σ = 1 := by
    rw [Fin.prod_univ_five]
    show c * (c * d) * 1 * 1 * 1 * d = 1
    rcases hc with rfl | rfl <;> rcases hd with e | e <;> rw [e] <;> norm_num
  obtain ⟨g, hg, hr⟩ := h.exists_mem_pModel hV ⟨σ, hσ, _, hε, hprod, rfl⟩
  refine h.lineOrbit_of_rho hV h.norm_a hg hg.1 ?_
  rw [hv, hr, h.qcrd_a,
    show axis ![(1 : ℍ), 0] = e5 0 by
      funext l; fin_cases l <;> norm_num [axis, e5, Pi.single_apply, normSq_def'],
    spm_e5, hσ0, smul_smul]; rfl

/-- **`K` for the roots of `P₁`** [Coh80, Table II]: for every root `x` of `P₁` and every
`v` with coordinates `x̄`, the group `K_v` is conjugate to `D₂`. -/
theorem unitStab_cohenP1 {x : Fin 2 → ℍ} (hx : x ∈ cohenP1) {v : V} (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (unitStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP1 (dicyclicQ 2) (Subgroup.zpowers ju)))) v).map
        (MulAut.conj s).toMonoidHom = dicyclicQ 2 := by
  rw [reflClosure_cohenP1 h hV]
  obtain ⟨m, c, hc, hax⟩ := axis_cohenP1 hx
  obtain ⟨σ, hσ, hσ0⟩ := exists_dihedral5' m
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hO := h.lineOrbit_pModel hV hσ hσ0 hc (by rw [hv, hn, hax])
  have hv0 : v ≠ 0 := fun e => by
    rw [e, norm_zero, nsqP1 hx] at hn; norm_num at hn
  obtain ⟨n, hn'⟩ := hO.unitStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [h.unitStab_pModel_D5 hV]; ext; simp)

/-- **`K` for the roots of `P₂`** [Coh80, Table II]: for every root `x` of `P₂` and every
`v` with coordinates `x̄`, the group `K_v` is conjugate to `T`. -/
theorem unitStab_cohenP2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) {v : V} (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (unitStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP2 cohenT (dicyclicQ 2)))) v).map
        (MulAut.conj s).toMonoidHom = cohenT := by
  rw [reflClosure_cohenP2 h hV]
  obtain ⟨m, c, hc, hax⟩ := axis_cohenP2 hx
  obtain ⟨σ, hσ, hσ0⟩ := exists_dihedral5' m
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hO := h.lineOrbit_pModel hV (dihedral5'_le_alternatingGroup hσ) hσ0 hc
    (by rw [hv, hn, hax])
  have hv0 : v ≠ 0 := fun e => by
    rw [e, norm_zero] at hn; exact (goodSub_P2 hx).1 (by rw [← hn]; norm_num)
  obtain ⟨n, hn'⟩ := hO.unitStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [h.unitStab_pModel_A5 hV]; ext; simp)

end OrderThree

/-! ### `P₃` -/

/-- The rotation by `π/4` in the plane of `e₀, e₁`. -/
noncomputable def rot45 : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  Matrix.toLin' !![s2, -s2, 0, 0, 0; s2, s2, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem rot45_apply (y : Fin 5 → ℝ) :
    rot45 y = ![s2 * y 0 - s2 * y 1, s2 * y 0 + s2 * y 1, y 2, y 3, y 4] := by
  funext l; fin_cases l <;> simp [rot45, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  ring

theorem dot_rot45 (y y' : Fin 5 → ℝ) : dot (rot45 y) (rot45 y') = dot y y' := by
  simp only [rot45_apply, dot, Fin.sum_univ_five]
  simp
  linear_combination (2 * (y 0 * y' 0 + y 1 * y' 1)) * s2_sq

theorem rot45_e5_zero : rot45 (e5 0) = s2 • (e5 0 + e5 1) := by
  rw [rot45_apply]; funext l; fin_cases l <;> simp [e5]

theorem cyc234_symm_apply (k : Fin 5) : cyc234.symm k = ![0, 1, 4, 2, 3] k := rfl
theorem sw34_symm_apply (k : Fin 5) : sw34.symm k = ![0, 1, 2, 4, 3] k := rfl
theorem one_symm_apply (k : Fin 5) : (1 : Perm (Fin 5)).symm k = k := rfl

/-- The rotation commutes with the conjugations by `i`, `j`, `ω`, `η`, which fix `e₀` and `e₁`. -/
macro "rot_calc" : tactic => `(tactic| (
  refine LinearMap.ext fun y => ?_
  funext l
  simp only [LinearMap.comp_apply, rot45_apply]
  simp only [spm_apply, cyc234_symm_apply, sw34_symm_apply, one_symm_apply]
  fin_cases l <;> simp [rot45_apply] <;> ring))

theorem rot45_comm_iu : rot45 ∘ₗ spm 1 ![1, 1, 1, -1, -1] = spm 1 ![1, 1, 1, -1, -1] ∘ₗ rot45 := by
  rot_calc
theorem rot45_comm_ju : rot45 ∘ₗ spm 1 ![1, 1, -1, 1, -1] = spm 1 ![1, 1, -1, 1, -1] ∘ₗ rot45 := by
  rot_calc
theorem rot45_comm_ωu : rot45 ∘ₗ spm cyc234 ![1, 1, 1, 1, 1] = spm cyc234 ![1, 1, 1, 1, 1] ∘ₗ rot45 := by
  rot_calc
theorem rot45_comm_ηu : rot45 ∘ₗ spm sw34 ![1, 1, 1, 1, -1] = spm sw34 ![1, 1, 1, 1, -1] ∘ₗ rot45 := by
  rot_calc

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- **A long axis with `K = O`.** There is a unit vector `b` with axis `±(e₀ + e₁)/√2` and
`K_b(pModel S₅) = O`. -/
theorem IsQFrame.exists_unitStab_pModel_top_long : ∃ b : V, ‖b‖ = 1 ∧
    (∃ c : ℝ, (c = 1 ∨ c = -1) ∧ axis (qcrd J a f b) = c • s2 • (e5 0 + e5 1)) ∧
    unitStab J (pModel h hV ⊤) b = cohenO := by
  obtain ⟨u, huJ, -, c, hc, e⟩ := h.exists_rho_eq hV rot45 dot_rot45
  have hc' : c = 1 ∨ c = -1 := by
    exact mul_self_eq_one_iff.mp (by rw [← sq]; exact hc)
  have hu : ∀ y, rho (qmat J a f u) y = c • rot45 y := fun y => by
    rw [e, smul_smul, ← sq, hc, one_smul]
  have huinv : ∀ y, rho (qmat J a f u) (rho (qmat J a f ⇑(u⁻¹)) y) = y := fun y => by
    rw [← h.rho_comp hV huJ (commJ_inv huJ),
      show (⇑u ∘ ⇑(u⁻¹) : V → V) = ⇑(LinearIsometryEquiv.refl ℂ V) by funext x; simp,
      h.rho_refl hV]; rfl
  -- conjugating a diagonal element whose `ρ` commutes with the rotation
  have key : ∀ (t : ℍˣ) (ht : normSq (t : ℍ) = 1) (A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)),
      A ∈ spmSet ⊤ → rho (diagQ t t) = A → rot45 ∘ₗ A = A ∘ₗ rot45 →
      t ∈ unitStab J (pModel h hV ⊤) (u a) := by
    intro t ht A hA hρ hcomm
    set g := ofMat h hV (diagQ t t) (dmat_unitary ht ht)
    have hgJ : ∀ x, J (g x) = g (J x) := h.ofMat_comm hV _
    have hρg : rho (qmat J a f g) = A := by rw [h.qmat_ofMat hV, hρ]
    have hJ : ∀ x, J ((u * g * u⁻¹) x) = (u * g * u⁻¹) (J x) :=
      commJ_mul (commJ_mul huJ hgJ) (commJ_inv huJ)
    refine ⟨u * g * u⁻¹, ⟨hJ, ?_⟩, hJ, ?_⟩
    · have : rho (qmat J a f ⇑(u * g * u⁻¹)) = A := LinearMap.ext fun y => by
        rw [show ⇑(u * g * u⁻¹) = ⇑u ∘ ⇑(g * u⁻¹) from rfl,
          h.rho_comp hV huJ (commJ_mul hgJ (commJ_inv huJ)),
          show ⇑(g * u⁻¹) = ⇑g ∘ ⇑(u⁻¹) from rfl, h.rho_comp hV hgJ (commJ_inv huJ), hρg, hu, ← LinearMap.comp_apply rot45, hcomm,
          LinearMap.comp_apply, ← _root_.map_smul, ← hu, huinv]
      rw [this]; exact hA
    · show u (g (u⁻¹ (u a))) = J.qsmul t (u a)
      rw [show u⁻¹ (u a) = a by simp, h.ofMat_dmat_a hV ht ht, map_qsmul J u huJ]
  refine ⟨u a, by rw [LinearIsometryEquiv.norm_map, h.norm_a], ⟨c, hc', ?_⟩, ?_⟩
  · rw [h.axis_map hV huJ, h.qcrd_a,
      show axis ![(1 : ℍ), 0] = e5 0 by
        funext l; fin_cases l <;> norm_num [axis, e5, Pi.single_apply, normSq_def'],
      hu, rot45_e5_zero]
  · have : Finite (pModel h hV ⊤) := finite_rhoPre h hV (finite_spmSet ⊤)
    have : Finite (unitStab J (pModel h hV ⊤) (u a)) := finite_unitStab fun h0 => by
      have := congrArg norm h0
      rw [LinearIsometryEquiv.norm_map, h.norm_a, norm_zero] at this; exact one_ne_zero this
    refine eq_cohenO_of_le ((Subgroup.closure_le _).2 (Set.union_subset ?_
      (Set.singleton_subset_iff.2 (key ηu normSq_ηu _
        ⟨sw34, Subgroup.mem_top _, _, by signs,
          by rw [show Perm.sign sw34 = -1 by decide]; simp [Fin.prod_univ_five], rfl⟩
        rho_conj_ηu rot45_comm_ηu))))
    exact cohenT_le
      (key iu normSq_iu _ ⟨1, Subgroup.mem_top _, _, by signs, by simp [Fin.prod_univ_five], rfl⟩
        rho_conj_iu rot45_comm_iu)
      (key ju normSq_ju _ ⟨1, Subgroup.mem_top _, _, by signs, by simp [Fin.prod_univ_five], rfl⟩
        rho_conj_ju rot45_comm_ju)
      (key ωu normSq_ωu _ ⟨cyc234, Subgroup.mem_top _, _, by signs,
        by rw [show Perm.sign cyc234 = 1 by decide]; simp [Fin.prod_univ_five], rfl⟩
        rho_conj_ωu rot45_comm_ωu)

omit [FiniteDimensional ℂ V] h hV in
theorem exists_perm_pair {p q : Fin 5} (hpq : p ≠ q) : ∃ σ : Perm (Fin 5), σ 0 = p ∧ σ 1 = q := by
  set r := Equiv.swap 0 p q
  have hr : r ≠ 0 := fun e => hpq (by
    have := congrArg (Equiv.swap 0 p) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this; exact this.symm)
  refine ⟨Equiv.swap 0 p * Equiv.swap 1 r, ?_, ?_⟩
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hr.symm, Equiv.swap_apply_left]
  · rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

omit [FiniteDimensional ℂ V] h hV in
/-- A signed permutation of determinant `1` with `e₀ ↦ c₁ e_p` and `e₁ ↦ c₂ e_q`. -/
theorem exists_spm_pair {p q : Fin 5} (hpq : p ≠ q) {c₁ c₂ : ℝ} (h₁ : c₁ = 1 ∨ c₁ = -1)
    (h₂ : c₂ = 1 ∨ c₂ = -1) : ∃ A ∈ spmSet ⊤, A (e5 0) = c₁ • e5 p ∧ A (e5 1) = c₂ • e5 q := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_pair hpq
  set d : ℝ := ((Perm.sign σ : ℤ) : ℝ)
  have hd : d = 1 ∨ d = -1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [d, e]
  refine ⟨spm σ ![c₁, c₂, c₁ * c₂ * d, 1, 1], ⟨σ, Subgroup.mem_top _, _,
    isSigns_vec h₁ h₂ ?_ (Or.inl rfl) (Or.inl rfl), ?_, rfl⟩, ?_, ?_⟩
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases hd with e | e <;> rw [e] <;>
      norm_num
  · rw [Fin.prod_univ_five]
    show c₁ * c₂ * (c₁ * c₂ * d) * 1 * 1 * d = 1
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases hd with e | e <;> rw [e] <;>
      norm_num
  · rw [spm_e5, h0]; rfl
  · rw [spm_e5, h1]; rfl

/-- The roots of `P₃` lie in the line orbit of every unit vector with a long axis
`±(e₀ + e₁)/√2`. -/
theorem lineOrbit_cohenP3 {b : V} (hb : ‖b‖ = 1) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hbax : axis (qcrd J a f b) = c • s2 • (e5 0 + e5 1)) {x : Fin 2 → ℍ} (hx : x ∈ cohenP3)
    {v : V} (hv : qcrd J a f v = cconj x) : LineOrbit J (pModel h hV ⊤) b v ∧ v ≠ 0 := by
  have hL := isLong_of_mem hx
  have hN := nsq_ne_zero_of_isLong hL
  obtain ⟨p, q, hpq, c₁, c₂, h₁, h₂, hz⟩ := hL
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have h₁' : c * c₁ = 1 ∨ c * c₁ = -1 := mul_self_eq_one_iff.mp (by
    rw [mul_mul_mul_comm, hcc, ← sq, h₁, one_mul])
  have h₂' : c * c₂ = 1 ∨ c * c₂ = -1 := mul_self_eq_one_iff.mp (by
    rw [mul_mul_mul_comm, hcc, ← sq, h₂, one_mul])
  obtain ⟨A, hA, hA0, hA1⟩ := exists_spm_pair hpq h₁' h₂'
  obtain ⟨g, hg, hr⟩ := h.exists_mem_pModel hV hA
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hv0 : v ≠ 0 := fun e => hN (by rw [← hn, e, norm_zero]; norm_num)
  have hax : axis (cconj x) = nsq (cconj x) • zax (cconj x) := by
    rw [zax, smul_smul, mul_inv_cancel₀ hN, one_smul]
  refine ⟨h.lineOrbit_of_rho hV hb hg hg.1 (by
    rw [hv, hr, hbax, hn, hax, hz, _root_.map_smul, _root_.map_smul, _root_.map_add, hA0, hA1]
    congr 1
    funext l
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, s2]
    linear_combination (-(Real.sqrt 2)⁻¹ * (c₁ * e5 p l + c₂ * e5 q l)) * hcc), hv0⟩

/-- **`K` for the roots of `P₃`** [Coh80, Table II]: for every root `x` of `P₃` and every
`v` with coordinates `x̄`, the group `K_v` is conjugate to `O`. -/
theorem unitStab_cohenP3 {x : Fin 2 → ℍ} (hx : x ∈ cohenP3) {v : V} (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (unitStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP3 cohenO (cyclicQ 2)))) v).map
        (MulAut.conj s).toMonoidHom = cohenO := by
  rw [reflClosure_cohenP3 h hV]
  obtain ⟨b, hb, ⟨c, hc, hbax⟩, hK⟩ := h.exists_unitStab_pModel_top_long hV
  obtain ⟨hO, hv0⟩ := lineOrbit_cohenP3 h hV hb hc hbax hx hv
  obtain ⟨n, hn'⟩ := hO.unitStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [hK]; ext; simp)

end OrderThree

end SymplecticReflectionGroup
