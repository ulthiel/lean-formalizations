/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenGeneratorsE

/-!
# Generating reflections of the models of `O₃`, `P₁`, `P₂`, `P₃`

The models of `O₃`, `P₁`, `P₂`, `P₃` on `ℂ⁴` are preimages under the axis map `ρ`
(`OrderThree.o3Model`, `OrderThree.pModel`). We give each by finitely many explicit reflections,
as complex `4 × 4` matrices `qToC M` of quaternionic `2 × 2` matrices `M`.

A reflection of order two whose axis is the unit vector `z ∈ ℝ⁵` has the quaternionic matrix
`[[-z₀, -q], [-q̄, z₀]]` with `q = z₁ + z₂ i + z₃ j + z₄ k` (`rho_axisRefl`). Conjugation of such
reflections is reflection of the axes (`axisRefl_conj`), and two of them with orthogonal axes
generate `-1` (`MemC.neg_of_orth`).

* `O₃`: five reflections of order two with the axes `v₀` and `(e₀ - e_m)/√2`, which `ρ` maps to
  the transpositions `(1 0)` and `(1 m+1)` of `S₆` (`o3Model_eq_closure`).
* `P₃`: five reflections of order two with the axes `e₀` and `(e₀ - e_m)/√2`
  (`pModel_top_eq_closure`).
* `P₁`: two reflections of order four with the roots `(1, 0)` and `(1, 1)`, whose `ρ` are the
  reflections `x ↦ -x` and `x ↦ 2 - x` of `D₅` (`pModel_dihedral5_eq_closure`).
* `P₂`: three reflections of order four, with eigenvalues `i` and `j` in the root `(1, 0)` and
  eigenvalue `i` in the root `(1, 1)`; their `ρ` are the involutions `(1 2)(3 4)`, `(1 3)(2 4)`,
  `(0 2)(3 4)` of `A₅` (`pModel_alternatingGroup_eq_closure`).

The coordinate reflections `-σ_{eₖ}` needed by the criterion `closure_eq_pModel` are obtained from
squares of generators by conjugation (`conj_negRefl`).

No minimality of these generating sets is claimed.

These reflections describe the models of `O₃`, `P₁`, `P₂`, `P₃` by matrices (`CohenGenerators`).
The generating sets are our own.
-/
@[expose] public section

open Module Equiv UnitaryGroup Quaternion QuaternionicStructure Matrix
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Quaternionic matrices in the standard basis -/

/-- The complex matrix in the standard basis of `ℂ⁴` of the map with quaternionic matrix `M` in
the standard frame (coordinates `w ↦ w M`): the quaternion `M i a = z + w j` gives the block
`(z, -w̄; w, z̄)` in the rows `a` and the columns `i`. -/
def qToC (M : Matrix (Fin 2) (Fin 2) ℍ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | .inl a, .inl i => fst (M i a)
  | .inr a, .inl i => snd (M i a)
  | .inl a, .inr i => -conj (snd (M i a))
  | .inr a, .inr i => conj (fst (M i a))

theorem frame_std_apply (i : Fin 2) : ![stdFrame 2 0, stdFrame 2 1] i = stdFrame 2 i := by
  rw [stdFrame_two]

theorem eucMatrix_eq_qToC {g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2}
    (hg : ∀ x, stdJ 2 (g x) = g (stdJ 2 x)) :
    eucMatrix g = qToC (OrderThree.qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) := by
  have hv : ∀ i : Fin 2, g (stdFrame 2 i) = fcomb (stdJ 2) (stdFrame 2)
      (fun j => OrderThree.qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g i j) := by
    intro i
    conv_lhs => rw [← isQFrame_std.fcomb_qcrd (finrank_qspace 2) (g (stdFrame 2 i))]
    rw [stdFrame_two]
    congr 1
    funext j
    rw [OrderThree.qmat, of_apply, OrderThree.qcrd_apply, ← stdFrame_two]
    simp only [frame_std_apply]
  refine Matrix.ext fun k l => ?_
  rw [eucMatrix_apply]
  rcases l with i | i
  · rw [show EuclideanSpace.single (Sum.inl i) (1 : ℂ) = stdFrame 2 i from rfl, hv,
      fcomb_stdFrame_apply]
    rcases k with a | a <;> rfl
  · rw [← stdJ_stdFrame, ← hg, hv]
    rcases k with a | a <;> simp [fcomb_stdFrame_apply, rootCoords, qToC]

theorem eucMatrix_ofMat {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) :
    eucMatrix (OrderThree.ofMat isQFrame_std (finrank_qspace 2) M hM) = qToC M := by
  rw [eucMatrix_eq_qToC (isQFrame_std.ofMat_comm (finrank_qspace 2) hM),
    isQFrame_std.qmat_ofMat (finrank_qspace 2)]

/-! ### Reflections of order two with a given axis -/

/-- The quaternion `z₁ + z₂ i + z₃ j + z₄ k`. -/
def zq (z : Fin 5 → ℝ) : ℍ := ⟨z 1, z 2, z 3, z 4⟩

/-- The quaternionic matrix `[[-z₀, -q], [-q̄, z₀]]`, `q = z₁ + z₂ i + z₃ j + z₄ k`, of the
reflection of order two with axis `z`. -/
noncomputable def axisRefl (z : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  !![-((z 0 : ℝ) : ℍ), -zq z; -star (zq z), ((z 0 : ℝ) : ℍ)]

theorem axisRefl_conjTranspose (z : Fin 5 → ℝ) : (axisRefl z)ᴴ = axisRefl z := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [axisRefl, conjTranspose_apply]

theorem axisRefl_mul_self {z : Fin 5 → ℝ} (hz : dot z z = 1) : axisRefl z * axisRefl z = 1 := by
  have hz' : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4 = 1 := by
    simpa [dot, Fin.sum_univ_five] using hz
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [axisRefl, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ext <;> simp [zq] <;> first | ring1 | linear_combination hz'

theorem axisRefl_unitary {z : Fin 5 → ℝ} (hz : dot z z = 1) :
    axisRefl z * (axisRefl z)ᴴ = 1 := by
  rw [axisRefl_conjTranspose, axisRefl_mul_self hz]

theorem axis_vecMul_axisRefl (z : Fin 5 → ℝ) (w : Fin 2 → ℍ) (l : Fin 5) :
    axis (w ᵥ* axisRefl z) l = 2 * dot z (axis w) * z l - dot z z * axis w l := by
  fin_cases l <;>
  · simp only [axis, vecMul, dotProduct, axisRefl, zq, dot, Fin.sum_univ_five, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val]
    simp only [mul_neg, neg_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe]
    ring

/-- **`ρ` of the reflection with axis `z`** is `-σ_z`. -/
theorem rho_axisRefl {z : Fin 5 → ℝ} (hz : dot z z = 1) : rho (axisRefl z) = negRefl z := by
  refine ext_axis fun w => ?_
  have hM : (axisRefl z)ᴴ * axisRefl z = 1 := by
    rw [axisRefl_conjTranspose, axisRefl_mul_self hz]
  rw [← axis_vecMul w hM, negRefl_apply]
  funext l
  rw [axis_vecMul_axisRefl, hz, one_mul]
  simp

/-! ### Groups generated by maps with given quaternionic matrices -/

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

theorem ofMat_mul {M N : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) (hN : N * Nᴴ = 1)
    (hNM : (N * M) * (N * M)ᴴ = 1) :
    ofMat h hV M hM * ofMat h hV N hN = ofMat h hV (N * M) hNM := by
  ext v
  show fcomb J ![a, f] (qcrd J a f (fcomb J ![a, f] (qcrd J a f v ᵥ* N)) ᵥ* M) =
    fcomb J ![a, f] (qcrd J a f v ᵥ* (N * M))
  rw [h.qcrd_fcomb, vecMul_vecMul]

theorem ofMat_eq_neg {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) (e : M = -1) :
    ofMat h hV M hM = LinearIsometryEquiv.neg ℂ := by
  subst e
  exact eq_neg_of_qcrd h hV fun v => by rw [h.qcrd_ofMat hV, vecMul_neg, vecMul_one]

end OrderThree

open OrderThree

/-- The maps of `ℂ⁴` whose matrices in the standard basis are `qToC M`, `M ∈ Ms`. -/
def qGens (Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)) : Set (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2) :=
  {g | eucMatrix g ∈ qToC '' Ms}

/-- The map of `ℂ⁴` with quaternionic matrix `M` in the standard frame. -/
noncomputable abbrev stdOfMat (M : Matrix (Fin 2) (Fin 2) ℍ) (hM : M * Mᴴ = 1) :
    QSpace 2 ≃ₗᵢ[ℂ] QSpace 2 :=
  ofMat isQFrame_std (finrank_qspace 2) M hM

theorem eq_stdOfMat {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)} (hMs : ∀ M ∈ Ms, M * Mᴴ = 1)
    {g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2} (hg : g ∈ qGens Ms) :
    ∃ M, ∃ hM : M ∈ Ms, g = stdOfMat M (hMs M hM) := by
  obtain ⟨M, hM, e⟩ := hg
  exact ⟨M, hM, eucMatrix_injective (e.symm.trans (eucMatrix_ofMat _).symm)⟩

theorem stdOfMat_mem {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)} {M : Matrix (Fin 2) (Fin 2) ℍ}
    (hM : M ∈ Ms) (hu : M * Mᴴ = 1) : stdOfMat M hu ∈ Subgroup.closure (qGens Ms) :=
  Subgroup.subset_closure ⟨M, hM, (eucMatrix_ofMat hu).symm⟩

theorem rho_stdOfMat {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) :
    rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) (stdOfMat M hM)) = rho M :=
  rho_ofMat isQFrame_std (finrank_qspace 2) hM

/-- **Criterion for `pModel`** with explicit generating matrices. -/
theorem closure_qGens_eq_pModel {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)}
    (hMs : ∀ M ∈ Ms, M * Mᴴ = 1) {T : Subgroup (Perm (Fin 5))}
    (hR : ∀ M ∈ Ms, ∃ σ ∈ T, ∃ ε, IsSigns ε ∧ rho M = spm σ ε)
    (hneg : LinearIsometryEquiv.neg ℂ ∈ Subgroup.closure (qGens Ms))
    (hsign : ∀ k, ∃ g ∈ Subgroup.closure (qGens Ms),
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 k))
    {S : Set (Perm (Fin 5))} (hST : Subgroup.closure S = T)
    (hS : ∀ s ∈ S, ∃ g ∈ Subgroup.closure (qGens Ms), ∃ δ, IsSigns δ ∧
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = spm s δ) :
    Subgroup.closure (qGens Ms) = pModel isQFrame_std (finrank_qspace 2) T := by
  refine isQFrame_std.closure_eq_pModel (finrank_qspace 2) (fun r hr => ?_) (fun r hr => ?_) hneg
    hsign hST hS
  · obtain ⟨M, hM, rfl⟩ := eq_stdOfMat hMs hr
    exact isQFrame_std.ofMat_comm (finrank_qspace 2) _
  · obtain ⟨M, hM, rfl⟩ := eq_stdOfMat hMs hr
    rw [rho_stdOfMat]
    exact hR M hM

/-! ### Membership of maps given by matrices -/

/-- `stdOfMat N` lies in `C` for every proof that `N` is unitary. -/
def MemC (C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)) (N : Matrix (Fin 2) (Fin 2) ℍ) : Prop :=
  ∀ hN : N * Nᴴ = 1, stdOfMat N hN ∈ C

theorem memC_of_mem {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)} {M : Matrix (Fin 2) (Fin 2) ℍ}
    (hM : M ∈ Ms) : MemC (Subgroup.closure (qGens Ms)) M := fun hu => stdOfMat_mem hM hu

theorem MemC.mul {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {M N : Matrix (Fin 2) (Fin 2) ℍ}
    (hM : MemC C M) (hN : MemC C N) (hMu : M * Mᴴ = 1) (hNu : N * Nᴴ = 1) : MemC C (N * M) :=
  fun hu => by
    show ofMat isQFrame_std (finrank_qspace 2) (N * M) hu ∈ C
    rw [← ofMat_mul isQFrame_std (finrank_qspace 2) hMu hNu hu]
    exact C.mul_mem (hM hMu) (hN hNu)

theorem MemC.neg_mem {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} (h : MemC C (-1)) :
    LinearIsometryEquiv.neg ℂ ∈ C := by
  have hu : (-1 : Matrix (Fin 2) (Fin 2) ℍ) * (-1)ᴴ = 1 := by simp
  rw [← ofMat_eq_neg isQFrame_std (finrank_qspace 2) hu rfl]
  exact h hu

theorem MemC.exists_rho {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {M : Matrix (Fin 2) (Fin 2) ℍ}
    (h : MemC C M) (hu : M * Mᴴ = 1) :
    ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = rho M :=
  ⟨_, h hu, rho_stdOfMat hu⟩

theorem perm_inv_apply_self {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := by simp

theorem perm_apply_inv_self {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := by simp

/-- **Conjugating `-σ_{eₖ}`.** If `ρ(g) = spm σ δ` and `ρ(r) = -σ_{eₖ}`, then
`ρ(g r g⁻¹) = -σ_{e_{σ k}}`. -/
theorem conj_negRefl {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)} (hMs : ∀ M ∈ Ms, M * Mᴴ = 1)
    {g r : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2} (hg : g ∈ Subgroup.closure (qGens Ms))
    (hr : r ∈ Subgroup.closure (qGens Ms)) {σ : Perm (Fin 5)} {δ : Fin 5 → ℝ} (hδ : IsSigns δ)
    (eg : rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = spm σ δ) {k : Fin 5}
    (er : rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) r) = negRefl (e5 k)) :
    ∃ x ∈ Subgroup.closure (qGens Ms),
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) x) = negRefl (e5 (σ k)) := by
  have hRJ : ∀ g ∈ qGens Ms, ∀ x, stdJ 2 (g x) = g (stdJ 2 x) := fun g hg => by
    obtain ⟨M, hM, rfl⟩ := eq_stdOfMat hMs hg
    exact isQFrame_std.ofMat_comm (finrank_qspace 2) _
  have hGJ : ∀ g ∈ Subgroup.closure (qGens Ms), ∀ x, stdJ 2 (g x) = g (stdJ 2 x) :=
    fun g hg => comm_of_mem_closure hRJ hg
  have hgr := Subgroup.mul_mem _ hg hr
  refine ⟨g * r * g⁻¹, Subgroup.mul_mem _ hgr (Subgroup.inv_mem _ hg), ?_⟩
  rw [isQFrame_std.rho_mul (finrank_qspace 2) (hGJ _ hgr) (hGJ _ (Subgroup.inv_mem _ hg)),
    isQFrame_std.rho_mul (finrank_qspace 2) (hGJ g hg) (hGJ r hr), eg, er,
    isQFrame_std.rho_inv_spm (finrank_qspace 2) (hGJ g hg) hδ eg, negRefl_e5, negRefl_e5,
    spm_comp, spm_comp, mul_one, mul_inv_cancel]
  congr 1
  funext l
  have h2 := hδ.mul_self (σ⁻¹ l)
  simp only [Perm.one_apply]
  by_cases hl : l = σ k
  · subst hl
    simp only [perm_inv_apply_self, ite_true] at h2 ⊢
    linear_combination h2
  · have hl' : σ⁻¹ l ≠ k := fun e => hl (by rw [← e, perm_apply_inv_self])
    simp only [hl, hl', ite_false]
    linear_combination -h2

/-! ### Products and conjugates of reflections of order two -/

theorem unitary_mul {A B : Matrix (Fin 2) (Fin 2) ℍ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    (A * B) * (A * B)ᴴ = 1 := by
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc B, hB, one_mul, hA]

theorem axisRefl_neg (z : Fin 5 → ℝ) : axisRefl (-z) = -axisRefl z := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [axisRefl, zq]

/-- **Conjugation of reflections:** `M_z M_{z'} M_z = M_{2 (z·z') z - (z·z) z'}`. -/
theorem axisRefl_conj (z z' : Fin 5 → ℝ) :
    axisRefl z * axisRefl z' * axisRefl z = axisRefl ((2 * dot z z') • z - dot z z • z') := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
  · simp only [axisRefl, zq, Matrix.mul_apply, Fin.sum_univ_two, dot, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ext <;>
    simp only [mul_neg, neg_mul, neg_neg, Quaternion.re_neg, Quaternion.imI_neg,
      Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe] <;>
    ring

theorem MemC.neg_of_orth {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {z z' : Fin 5 → ℝ}
    (hz : dot z z = 1) (hz' : dot z' z' = 1) (h0 : dot z z' = 0) (m : MemC C (axisRefl z))
    (m' : MemC C (axisRefl z')) : LinearIsometryEquiv.neg ℂ ∈ C := by
  have u := axisRefl_unitary hz
  have u' := axisRefl_unitary hz'
  have hP := m.mul (m'.mul (m.mul m' u u') u' (unitary_mul u' u)) u
    (unitary_mul (unitary_mul u' u) u')
  have e : axisRefl z * axisRefl z' * axisRefl z = -axisRefl z' := by
    rw [axisRefl_conj, h0, hz, ← axisRefl_neg]; norm_num
  have eP : axisRefl z' * axisRefl z * axisRefl z' * axisRefl z = -1 :=
    calc _ = axisRefl z' * (axisRefl z * axisRefl z' * axisRefl z) := by simp only [mul_assoc]
      _ = -1 := by rw [e, mul_neg, axisRefl_mul_self hz']
  rw [eP] at hP
  exact hP.neg_mem

theorem MemC.conj {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {z z' : Fin 5 → ℝ}
    (hz : dot z z = 1) (hz' : dot z' z' = 1) (m : MemC C (axisRefl z))
    (m' : MemC C (axisRefl z')) :
    MemC C (axisRefl ((2 * dot z z') • z - dot z z • z')) := by
  have u := axisRefl_unitary hz
  have u' := axisRefl_unitary hz'
  rw [← axisRefl_conj]
  exact m.mul (m'.mul m u' u) u (unitary_mul u u')

/-! ### The axes `(e₀ - e_m)/√2` -/

/-- The axis `(e₀ - e_m)/√2`. -/
noncomputable def shortAxis (m : Fin 5) : Fin 5 → ℝ := (√2 / 2) • e5 0 + (-(√2 / 2)) • e5 m

theorem sqrt2_half_sq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem dot_shortAxis {m : Fin 5} (hm : m ≠ 0) : dot (shortAxis m) (shortAxis m) = 1 := by
  simp only [shortAxis, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_e5,
    hm, Ne.symm hm, ite_true, ite_false]
  nlinarith [sqrt2_half_sq]

theorem dot_shortAxis_shortAxis {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    dot (shortAxis i) (shortAxis j) = 1 / 2 := by
  simp only [shortAxis, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_e5,
    hi, Ne.symm hj, hij, ite_true, ite_false]
  nlinarith [sqrt2_half_sq]

theorem dot_e5_self (k : Fin 5) : dot (e5 k) (e5 k) = 1 := by simp [dot_e5]

theorem dot_neg_e5_self (k : Fin 5) : dot (-e5 k) (-e5 k) = 1 := by
  rw [show -e5 k = (-1 : ℝ) • e5 k by simp, dot_smul_left, dot_smul_right, dot_e5_self]; norm_num

/-- If a group contains the reflections with the axes `(e₀ - e_m)/√2`, it contains `-1`: the axes
`(e₀ - e₁)/√2` and `(e₃ - e₂)/√2` are orthogonal, and the second is the axis of a conjugate. -/
theorem neg_mem_of_shortAxes {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)}
    (hm : ∀ k : Fin 5, k ≠ 0 → MemC C (axisRefl (shortAxis k))) :
    LinearIsometryEquiv.neg ℂ ∈ C := by
  have d23 := dot_shortAxis_shortAxis (i := 2) (j := 3) (by decide) (by decide) (by decide)
  have d12 := dot_shortAxis_shortAxis (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have d13 := dot_shortAxis_shortAxis (i := 1) (j := 3) (by decide) (by decide) (by decide)
  have mD := MemC.conj (dot_shortAxis (show (2 : Fin 5) ≠ 0 by decide))
    (dot_shortAxis (show (3 : Fin 5) ≠ 0 by decide)) (hm 2 (by decide)) (hm 3 (by decide))
  rw [d23, dot_shortAxis (by decide)] at mD
  norm_num at mD
  refine MemC.neg_of_orth (dot_shortAxis (show (1 : Fin 5) ≠ 0 by decide)) ?_ ?_
    (hm 1 (by decide)) mD
  · simp only [dot_sub_left, dot_sub_right, dot_comm (shortAxis 3) (shortAxis 2), d23,
      dot_shortAxis (show (2 : Fin 5) ≠ 0 by decide), dot_shortAxis (show (3 : Fin 5) ≠ 0 by decide)]
    norm_num
  · simp only [dot_sub_right, d12, d13]; norm_num

/-! ### The model of `P₃` -/

/-- The axes of the generating reflections of the model of `P₃`: `e₀` and `(e₀ - e_m)/√2`. -/
noncomputable def p3Axes : Set (Fin 5 → ℝ) :=
  {e5 0, shortAxis 1, shortAxis 2, shortAxis 3, shortAxis 4}

theorem dot_of_mem_p3Axes {z : Fin 5 → ℝ} (hz : z ∈ p3Axes) : dot z z = 1 := by
  simp only [p3Axes, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact dot_e5_self _
  all_goals exact dot_shortAxis (by decide)

theorem isSigns_e5 (k : Fin 5) : IsSigns (fun l => if l = k then 1 else -1) := fun l => by
  by_cases hl : l = k <;> simp [hl]

theorem isSigns_neg_one : IsSigns (fun _ => -1) := fun _ => Or.inr rfl

/-- Conjugating `e₀` by `(e₀ - e_k)/√2` gives `-e_k`. -/
theorem conj_shortAxis_e5 {k : Fin 5} (hk : k ≠ 0) :
    (2 * dot (shortAxis k) (e5 0)) • shortAxis k - dot (shortAxis k) (shortAxis k) • e5 0 =
      -e5 k := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [dot_shortAxis hk]
  simp only [shortAxis, dot_add_left, dot_smul_left, dot_e5, hk, ite_true, ite_false]
  funext l
  by_cases h0 : l = 0
  · subst h0; simp [e5, Ne.symm hk]; nlinarith [h2]
  · by_cases hl : l = k
    · subst hl; simp [e5, h0]; nlinarith [h2]
    · simp [e5, h0, hl]

/-- **The model of `P₃`** (`pModel S₅`) is generated by the five reflections of order two with
the axes `p3Axes`. -/
theorem pModel_top_eq_closure :
    pModel isQFrame_std (finrank_qspace 2) ⊤ =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' (axisRefl '' p3Axes)} := by
  set C := Subgroup.closure (qGens (axisRefl '' p3Axes))
  have hMs : ∀ M ∈ axisRefl '' p3Axes, M * Mᴴ = 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact axisRefl_unitary (dot_of_mem_p3Axes hz)
  have m0 : MemC C (axisRefl (e5 0)) := memC_of_mem ⟨_, Or.inl rfl, rfl⟩
  have ms : ∀ k : Fin 5, k ≠ 0 → MemC C (axisRefl (shortAxis k)) := fun k hk =>
    memC_of_mem ⟨shortAxis k, by fin_cases k <;> simp_all [p3Axes], rfl⟩
  refine (closure_qGens_eq_pModel hMs ?_ (neg_mem_of_shortAxes ms) ?_ closure_starSwap ?_).symm
  · rintro _ ⟨z, hz, rfl⟩
    rw [rho_axisRefl (dot_of_mem_p3Axes hz)]
    simp only [p3Axes, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Subgroup.mem_top _, _, isSigns_e5 _, negRefl_e5 _⟩
    all_goals exact ⟨_, Subgroup.mem_top _, _, isSigns_neg_one,
      negRefl_short (by decide) sqrt2_half_sq⟩
  · intro k
    by_cases hk : k = 0
    · subst hk
      obtain ⟨g, hg, e⟩ := m0.exists_rho (axisRefl_unitary (dot_e5_self 0))
      exact ⟨g, hg, by rw [e, rho_axisRefl (dot_e5_self 0)]⟩
    · have m := MemC.conj (dot_shortAxis hk) (dot_e5_self 0) (ms k hk) m0
      rw [conj_shortAxis_e5 hk] at m
      obtain ⟨g, hg, e⟩ := m.exists_rho (axisRefl_unitary (dot_neg_e5_self k))
      exact ⟨g, hg, by rw [e, rho_axisRefl (dot_neg_e5_self k), negRefl_neg]⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨g, hg, e⟩ := (ms m hm).exists_rho (axisRefl_unitary (dot_shortAxis hm))
    exact ⟨g, hg, _, isSigns_neg_one, by
      rw [e, rho_axisRefl (dot_shortAxis hm), shortAxis, negRefl_short (Ne.symm hm) sqrt2_half_sq]⟩

/-! ### Reflections of order four in the roots `(1, 0)`, `(1, q)` -/

/-- The roots `(1, 0)`, `(1, 1)`, `(1, i)`, `(1, j)`, `(1, k)` with the axes `e₀, …, e₄`. -/
noncomputable def qroot : Fin 5 → Fin 2 → ℍ := ![![1, 0], ![1, 1], ![1, qI], ![1, qJ], ![1, qK]]

theorem nsq_qroot (k : Fin 5) : nsq (qroot k) ≠ 0 := by
  fin_cases k <;> norm_num [qroot, nsq, normSq_def', qI, qJ, qK]

theorem normSq_qK : normSq qK = 1 := by norm_num [normSq_def', qK]

theorem qI_mul_qI : qI * qI = -1 := by ext <;> simp [qI]
theorem qK_mul_qK : qK * qK = -1 := by ext <;> simp [qK]

theorem zax_qroot (k : Fin 5) : (nsq (qroot k))⁻¹ • axis (qroot k) = e5 k := by
  fin_cases k <;> funext l <;> fin_cases l <;>
    norm_num [qroot, axis, e5, Pi.single_apply, nsq, normSq_def', qI, qJ, qK]

theorem rho_qroot_neg_one (k : Fin 5) : rho (cmat (qroot k) (-1)) = negRefl (e5 k) := by
  rw [rho_cmat_neg_one (nsq_qroot k), zax_qroot]

theorem cmat_sq {u : Fin 2 → ℍ} (hu : nsq u ≠ 0) {η : ℍ} (hη : η * η = -1) :
    cmat u η * cmat u η = cmat u (-1) := by
  rw [cmat_mul hu, hη]

/-- `ρ` of a reflection of order four with a coordinate root, by calculation. -/
macro "rho_cmat" : tactic => `(tactic| (
  refine rho_eq_spm (cmat_conjTranspose_mul (by norm_num [nsq, normSq_def', qI, qJ, qK])
    (by norm_num [normSq_def', qI, qJ, qK])) fun w => ?_
  funext l
  fin_cases l <;>
  · simp [axis, vecMul, dotProduct, cmat, lmat, nsq, normSq_def', inv5, Matrix.one_apply,
      qI, qJ, qK]
    try qexpand
    ring))

theorem rho_q0_I : rho (cmat (qroot 0) qI) =
    spm (inv5 ![0, 2, 1, 4, 3] (by decide)) ![1, 1, -1, 1, -1] := by simp only [qroot]; rho_cmat

theorem rho_q0_J : rho (cmat (qroot 0) qJ) =
    spm (inv5 ![0, 3, 4, 1, 2] (by decide)) ![1, 1, -1, -1, 1] := by simp only [qroot]; rho_cmat

theorem rho_q0_K : rho (cmat (qroot 0) qK) =
    spm (inv5 ![0, 4, 3, 2, 1] (by decide)) ![1, 1, 1, -1, -1] := by simp only [qroot]; rho_cmat

theorem rho_q1_I : rho (cmat (qroot 1) qI) =
    spm (inv5 ![2, 1, 0, 4, 3] (by decide)) ![-1, 1, 1, 1, -1] := by simp only [qroot]; rho_cmat

theorem cmat_qroot_unitary (k : Fin 5) {η : ℍ} (hη : normSq η = 1) :
    cmat (qroot k) η * (cmat (qroot k) η)ᴴ = 1 := cmat_unitary (nsq_qroot k) hη

theorem MemC.sq_qroot {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {k : Fin 5} {η : ℍ}
    (hη : normSq η = 1) (h2 : η * η = -1) (h : MemC C (cmat (qroot k) η)) :
    MemC C (cmat (qroot k) (-1)) := by
  have := h.mul h (cmat_qroot_unitary k hη) (cmat_qroot_unitary k hη)
  rwa [cmat_sq (nsq_qroot k) h2] at this

theorem cmat_qroot_neg_one (k : Fin 5) : cmat (qroot k) (-1) = axisRefl (e5 k) := by
  refine Matrix.ext fun i j => ?_
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [cmat, lmat, nsq, qroot, axisRefl, zq, e5, normSq_def', qI, qJ, qK] <;>
    ext <;> simp <;> norm_num

theorem MemC.neg_of_qroot {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {η η' : ℍ}
    (hη : normSq η = 1) (h2 : η * η = -1) (h0 : MemC C (cmat (qroot 0) η))
    (hη' : normSq η' = 1) (h2' : η' * η' = -1) (h1 : MemC C (cmat (qroot 1) η')) :
    LinearIsometryEquiv.neg ℂ ∈ C := by
  have m0 := h0.sq_qroot hη h2
  have m1 := h1.sq_qroot hη' h2'
  rw [cmat_qroot_neg_one] at m0 m1
  exact MemC.neg_of_orth (dot_e5_self 0) (dot_e5_self 1) (by simp [dot_e5]) m0 m1

theorem MemC.negRefl {C : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)} {k : Fin 5} {η : ℍ}
    (hη : normSq η = 1) (h2 : η * η = -1) (h : MemC C (cmat (qroot k) η)) :
    ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 k) := by
  obtain ⟨g, hg, e⟩ := (h.sq_qroot hη h2).exists_rho (cmat_qroot_unitary k (by simp))
  exact ⟨g, hg, by rw [e, rho_qroot_neg_one]⟩

/-! ### The model of `P₁` -/

theorem subLeft_mem_dihedral5 (k : Fin 5) : Equiv.subLeft k ∈ dihedral5 :=
  closure_subLeft ▸ Subgroup.subset_closure ⟨k, rfl⟩

theorem inv5_subLeft0 : inv5 ![0, 4, 3, 2, 1] (by decide) = Equiv.subLeft 0 :=
  Equiv.ext fun x => by fin_cases x <;> rfl
theorem inv5_subLeft2 : inv5 ![2, 1, 0, 4, 3] (by decide) = Equiv.subLeft 2 :=
  Equiv.ext fun x => by fin_cases x <;> rfl

/-- The generating reflections of order four of the model of `P₁`. -/
noncomputable def p1Mats : Set (Matrix (Fin 2) (Fin 2) ℍ) := {cmat (qroot 0) qK, cmat (qroot 1) qI}

/-- **The model of `P₁`** (`pModel D₅`) is generated by two reflections of order four. -/
theorem pModel_dihedral5_eq_closure :
    pModel isQFrame_std (finrank_qspace 2) dihedral5 =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' p1Mats} := by
  set C := Subgroup.closure (qGens p1Mats)
  have hMs : ∀ M ∈ p1Mats, M * Mᴴ = 1 := by
    intro M hM
    simp only [p1Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact cmat_qroot_unitary _ normSq_qK
    · exact cmat_qroot_unitary _ normSq_qI
  have h0 : MemC C (cmat (qroot 0) qK) := memC_of_mem (Or.inl rfl)
  have h1 : MemC C (cmat (qroot 1) qI) := memC_of_mem (Or.inr rfl)
  obtain ⟨g0, hg0, e0⟩ := h0.exists_rho (cmat_qroot_unitary 0 normSq_qK)
  obtain ⟨g1, hg1, e1⟩ := h1.exists_rho (cmat_qroot_unitary 1 normSq_qI)
  rw [rho_q0_K] at e0
  rw [rho_q1_I] at e1
  have s0 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 0) :=
    h0.negRefl normSq_qK qK_mul_qK
  have s1 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 1) :=
    h1.negRefl normSq_qI qI_mul_qI
  have s2 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 2) := by
    obtain ⟨r, hr, er⟩ := s0
    simpa [inv5] using conj_negRefl hMs hg1 hr (by signs) e1 er
  have s3 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 3) := by
    obtain ⟨r, hr, er⟩ := s2
    simpa [inv5] using conj_negRefl hMs hg0 hr (by signs) e0 er
  have s4 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 4) := by
    obtain ⟨r, hr, er⟩ := s1
    simpa [inv5] using conj_negRefl hMs hg0 hr (by signs) e0 er
  have hST : Subgroup.closure {inv5 ![0, 4, 3, 2, 1] (by decide), inv5 ![2, 1, 0, 4, 3] (by decide)}
      = dihedral5 := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro _ (rfl | rfl)
      · exact inv5_subLeft0 ▸ subLeft_mem_dihedral5 0
      · exact inv5_subLeft2 ▸ subLeft_mem_dihedral5 2
    · have m0 := Subgroup.subset_closure (k := {inv5 ![0, 4, 3, 2, 1] (by decide),
        inv5 ![2, 1, 0, 4, 3] (by decide)}) (Or.inl rfl)
      have m2 := Subgroup.subset_closure (k := {inv5 ![0, 4, 3, 2, 1] (by decide),
        inv5 ![2, 1, 0, 4, 3] (by decide)}) (Or.inr rfl)
      have hrot : finRotate 5 = (inv5 ![2, 1, 0, 4, 3] (by decide) *
          inv5 ![0, 4, 3, 2, 1] (by decide)) ^ 3 :=
        Equiv.ext fun x => by fin_cases x <;> rfl
      refine dihedral5_le ?_ m0 (k := 0) fun x => by fin_cases x <;> rfl
      rw [hrot]
      exact Subgroup.pow_mem _ (Subgroup.mul_mem _ m2 m0) _
  refine (closure_qGens_eq_pModel hMs ?_
    (h0.neg_of_qroot normSq_qK qK_mul_qK normSq_qI qI_mul_qI h1) ?_ hST ?_).symm
  · intro M hM
    simp only [p1Mats, Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact ⟨_, inv5_subLeft0 ▸ subLeft_mem_dihedral5 0, _, by signs, rho_q0_K⟩
    · exact ⟨_, inv5_subLeft2 ▸ subLeft_mem_dihedral5 2, _, by signs, rho_q1_I⟩
  · intro k
    fin_cases k
    exacts [s0, s1, s2, s3, s4]
  · rintro _ (rfl | rfl)
    · exact ⟨g0, hg0, _, by signs, e0⟩
    · exact ⟨g1, hg1, _, by signs, e1⟩

/-! ### The model of `P₂` -/

theorem inv5_mem_alternatingGroup {v : Fin 5 → Fin 5} (hv : ∀ x, v (v x) = x) (m : Fin 5)
    (hm : ∀ k, v k = k ↔ k = m) : inv5 v hv ∈ alternatingGroup (Fin 5) :=
  closure_invOne ▸ Subgroup.subset_closure ⟨Equiv.ext fun x => hv x, m, hm⟩

/-- The permutations `ρ` induced by the generators of the model of `P₂`. -/
def p2Perms : Set (Perm (Fin 5)) :=
  {inv5 ![0, 2, 1, 4, 3] (by decide), inv5 ![0, 3, 4, 1, 2] (by decide),
    inv5 ![2, 1, 0, 4, 3] (by decide)}

/-- The three involutions `(1 2)(3 4)`, `(1 3)(2 4)`, `(0 2)(3 4)` generate `A₅`: the group they
generate is transitive, and it is not conjugate to a subgroup of `D₅`, since it contains the
`3`-cycle `(0 2 1)`. -/
theorem closure_p2Perms : Subgroup.closure p2Perms = alternatingGroup (Fin 5) := by
  set T := Subgroup.closure p2Perms
  have mA : inv5 ![0, 2, 1, 4, 3] (by decide) ∈ T := Subgroup.subset_closure (Or.inl rfl)
  have mB : inv5 ![0, 3, 4, 1, 2] (by decide) ∈ T :=
    Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have mD : inv5 ![2, 1, 0, 4, 3] (by decide) ∈ T :=
    Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hA : T ≤ alternatingGroup (Fin 5) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ (rfl | rfl | rfl)
    · exact inv5_mem_alternatingGroup _ 0 (by decide)
    · exact inv5_mem_alternatingGroup _ 0 (by decide)
    · exact inv5_mem_alternatingGroup _ 1 (by decide)
  have h0 : ∀ j, ∃ σ ∈ T, σ 0 = j := by
    have mAD := T.mul_mem mA mD
    have mBAD := T.mul_mem mB mAD
    intro j
    fin_cases j
    · exact ⟨1, T.one_mem, rfl⟩
    · exact ⟨_, mAD, rfl⟩
    · exact ⟨_, mD, rfl⟩
    · exact ⟨_, mBAD, rfl⟩
    · exact ⟨_, T.mul_mem mA mBAD, rfl⟩
  have htr : ∀ i j, ∃ σ ∈ T, σ i = j := fun i j => by
    obtain ⟨σ, hσ, ei⟩ := h0 i
    obtain ⟨τ, hτ, ej⟩ := h0 j
    refine ⟨τ * σ⁻¹, T.mul_mem hτ (T.inv_mem hσ), ?_⟩
    rw [Perm.mul_apply, ← ei, perm_inv_apply_self, ej]
  have hinv : ∀ s ∈ p2Perms, s * s = 1 := by
    rintro _ (rfl | rfl | rfl) <;> exact Equiv.ext fun x => by fin_cases x <;> rfl
  rcases eq_alternatingGroup_or_conj_dihedral5 hA htr rfl hinv with e | ⟨π, hπ⟩
  · exact e
  exfalso
  set c := inv5 ![2, 1, 0, 4, 3] (by decide) * inv5 ![0, 2, 1, 4, 3] (by decide)
  have hc3 : ∀ x, c (c (c x)) = x := fun x => by fin_cases x <;> rfl
  have hc1 : c 0 ≠ 0 := by decide
  obtain ⟨k, hk | hk⟩ := dihedral5_le_affine5 ((hπ c).mp (T.mul_mem mD mA))
  · -- `π c π⁻¹` is a translation of order dividing `3`, hence trivial
    have hc' : ∀ x, π (c x) = π x + k := fun x => by
      have := hk (π x); simpa only [Perm.mul_apply, perm_inv_apply_self] using this
    have e3 : π 0 + k + k + k = π 0 := by rw [← hc', ← hc', ← hc', hc3]
    have hk0 : k = 0 := by
      have h3 : k + k + k = 0 := by
        rw [add_assoc, add_assoc, add_eq_left, ← add_assoc] at e3; exact e3
      have key : ∀ m : Fin 5, m + m + m = 0 → m = 0 := by decide
      exact key k h3
    exact hc1 (π.injective (by rw [hc', hk0, add_zero]))
  · -- `π c π⁻¹` is a reflection, of order dividing `2` and `3`, hence trivial
    have hc' : ∀ x, π (c x) = k - π x := fun x => by
      have := hk (π x); simpa only [Perm.mul_apply, perm_inv_apply_self] using this
    have e2 : ∀ x, c (c x) = x := fun x => π.injective (by rw [hc', hc']; abel)
    have := hc3 0
    rw [e2] at this
    exact hc1 this

/-- The generating reflections of order four of the model of `P₂`: eigenvalues `i` and `j` in the
root `(1, 0)`, and eigenvalue `i` in the root `(1, 1)`. -/
noncomputable def p2Mats : Set (Matrix (Fin 2) (Fin 2) ℍ) :=
  {cmat (qroot 0) qI, cmat (qroot 0) qJ, cmat (qroot 1) qI}

/-- **The model of `P₂`** (`pModel A₅`) is generated by three reflections of order four. -/
theorem pModel_alternatingGroup_eq_closure :
    pModel isQFrame_std (finrank_qspace 2) (alternatingGroup (Fin 5)) =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' p2Mats} := by
  set C := Subgroup.closure (qGens p2Mats)
  have hMs : ∀ M ∈ p2Mats, M * Mᴴ = 1 := by
    rintro M (rfl | rfl | rfl)
    · exact cmat_qroot_unitary _ normSq_qI
    · exact cmat_qroot_unitary _ normSq_qJ
    · exact cmat_qroot_unitary _ normSq_qI
  have hA : MemC C (cmat (qroot 0) qI) := memC_of_mem (Or.inl rfl)
  have hB : MemC C (cmat (qroot 0) qJ) := memC_of_mem (Or.inr (Or.inl rfl))
  have hD : MemC C (cmat (qroot 1) qI) := memC_of_mem (Or.inr (Or.inr rfl))
  obtain ⟨gA, hgA, eA⟩ := hA.exists_rho (cmat_qroot_unitary 0 normSq_qI)
  obtain ⟨gB, hgB, eB⟩ := hB.exists_rho (cmat_qroot_unitary 0 normSq_qJ)
  obtain ⟨gD, hgD, eD⟩ := hD.exists_rho (cmat_qroot_unitary 1 normSq_qI)
  rw [rho_q0_I] at eA
  rw [rho_q0_J] at eB
  rw [rho_q1_I] at eD
  have s0 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 0) :=
    hA.negRefl normSq_qI qI_mul_qI
  have s1 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 1) :=
    hD.negRefl normSq_qI qI_mul_qI
  have s2 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 2) := by
    obtain ⟨r, hr, er⟩ := s1
    simpa [inv5] using conj_negRefl hMs hgA hr (by signs) eA er
  have s3 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 3) := by
    obtain ⟨r, hr, er⟩ := s1
    simpa [inv5] using conj_negRefl hMs hgB hr (by signs) eB er
  have s4 : ∃ g ∈ C, rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl (e5 4) := by
    obtain ⟨r, hr, er⟩ := s2
    simpa [inv5] using conj_negRefl hMs hgB hr (by signs) eB er
  refine (closure_qGens_eq_pModel hMs ?_
    (hA.neg_of_qroot normSq_qI qI_mul_qI normSq_qI qI_mul_qI hD) ?_ closure_p2Perms ?_).symm
  · rintro M (rfl | rfl | rfl)
    · exact ⟨_, inv5_mem_alternatingGroup _ 0 (by decide), _, by signs, rho_q0_I⟩
    · exact ⟨_, inv5_mem_alternatingGroup _ 0 (by decide), _, by signs, rho_q0_J⟩
    · exact ⟨_, inv5_mem_alternatingGroup _ 1 (by decide), _, by signs, rho_q1_I⟩
  · intro k
    fin_cases k
    exacts [s0, s1, s2, s3, s4]
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨gA, hgA, _, by signs, eA⟩
    · exact ⟨gB, hgB, _, by signs, eB⟩
    · exact ⟨gD, hgD, _, by signs, eD⟩

/-! ### The model of `O₃` -/

/-- The transpositions `(c m)` generate the symmetric group. -/
theorem closure_starSwap_at {n : ℕ} (c : Fin n) :
    Subgroup.closure {σ : Perm (Fin n) | ∃ m, m ≠ c ∧ σ = swap c m} = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  by_cases ha : a = c
  · subst ha; exact Subgroup.subset_closure ⟨b, hab.symm, rfl⟩
  by_cases hb : b = c
  · subst hb; rw [swap_comm]; exact Subgroup.subset_closure ⟨a, ha, rfl⟩
  rw [← swap_mul_swap_mul_swap hb (Ne.symm hab), swap_comm b c]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, ha, rfl⟩)
    (Subgroup.subset_closure ⟨b, hb, rfl⟩)) (Subgroup.subset_closure ⟨a, ha, rfl⟩)

theorem a5Vec_sub {k : Fin 5} (hk : k ≠ 0) : a5Vec 0 - a5Vec k = shortAxis k := by
  funext l
  fin_cases k
  · exact absurd rfl hk
  all_goals fin_cases l <;> simp [a5Vec, shortAxis, e5]

theorem uvec_one_sub_zero : uvec a5Vec 1 - uvec a5Vec 0 = a5Vec 0 := by
  rw [uvec_zero, sub_zero]; rfl

theorem uvec_one_sub_succ {k : Fin 5} (hk : k ≠ 0) :
    uvec a5Vec 1 - uvec a5Vec k.succ = shortAxis k := by
  rw [uvec_succ, show uvec a5Vec 1 = a5Vec 0 from rfl, a5Vec_sub hk]

/-- The axes of the generating reflections of the model of `O₃`: `v₀ = a5Vec 0` and
`(e₀ - e_k)/√2 = v₀ - v_k`. -/
noncomputable def o3Axes : Set (Fin 5 → ℝ) :=
  {a5Vec 0, shortAxis 1, shortAxis 2, shortAxis 3, shortAxis 4}

theorem dot_of_mem_o3Axes {z : Fin 5 → ℝ} (hz : z ∈ o3Axes) : dot z z = 1 := by
  simp only [o3Axes, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · simp [dot_a5Vec]
  all_goals exact dot_shortAxis (by decide)

theorem mem_o3Axes {m : Fin 6} (hm : m ≠ 1) : uvec a5Vec 1 - uvec a5Vec m ∈ o3Axes := by
  fin_cases m
  · show uvec a5Vec 1 - uvec a5Vec 0 ∈ o3Axes
    rw [uvec_one_sub_zero]; exact Or.inl rfl
  · exact absurd rfl hm
  · show uvec a5Vec 1 - uvec a5Vec (Fin.succ 1) ∈ o3Axes
    rw [uvec_one_sub_succ (by decide)]; exact Or.inr (Or.inl rfl)
  · show uvec a5Vec 1 - uvec a5Vec (Fin.succ 2) ∈ o3Axes
    rw [uvec_one_sub_succ (by decide)]; exact Or.inr (Or.inr (Or.inl rfl))
  · show uvec a5Vec 1 - uvec a5Vec (Fin.succ 3) ∈ o3Axes
    rw [uvec_one_sub_succ (by decide)]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · show uvec a5Vec 1 - uvec a5Vec (Fin.succ 4) ∈ o3Axes
    rw [uvec_one_sub_succ (by decide)]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem exists_uvec_of_mem_o3Axes {z : Fin 5 → ℝ} (hz : z ∈ o3Axes) :
    ∃ m : Fin 6, m ≠ 1 ∧ uvec a5Vec 1 - uvec a5Vec m = z := by
  simp only [o3Axes, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, uvec_one_sub_zero⟩
  · exact ⟨Fin.succ 1, by decide, uvec_one_sub_succ (by decide)⟩
  · exact ⟨Fin.succ 2, by decide, uvec_one_sub_succ (by decide)⟩
  · exact ⟨Fin.succ 3, by decide, uvec_one_sub_succ (by decide)⟩
  · exact ⟨Fin.succ 4, by decide, uvec_one_sub_succ (by decide)⟩

/-- **The model of `O₃`** is generated by the five reflections of order two with the axes
`o3Axes`. -/
theorem o3Model_eq_closure :
    o3Model isQFrame_std (finrank_qspace 2) dot_a5Vec =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' (axisRefl '' o3Axes)} := by
  set Ms := axisRefl '' o3Axes
  set W := Subgroup.closure (qGens Ms)
  have hMs : ∀ M ∈ Ms, M * Mᴴ = 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact axisRefl_unitary (dot_of_mem_o3Axes hz)
  have hRJ : ∀ g ∈ qGens Ms, ∀ x, stdJ 2 (g x) = g (stdJ 2 x) := fun g hg => by
    obtain ⟨M, hM, rfl⟩ := eq_stdOfMat hMs hg
    exact isQFrame_std.ofMat_comm (finrank_qspace 2) _
  have hGJ : ∀ g ∈ W, ∀ x, stdJ 2 (g x) = g (stdJ 2 x) := fun g hg => comm_of_mem_closure hRJ hg
  have hgen : ∀ z ∈ o3Axes, ∃ g ∈ W,
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g) = negRefl z := fun z hz =>
    ⟨_, stdOfMat_mem (Ms := Ms) ⟨z, hz, rfl⟩ (axisRefl_unitary (dot_of_mem_o3Axes hz)),
      by rw [rho_stdOfMat, rho_axisRefl (dot_of_mem_o3Axes hz)]⟩
  have hsw : ∀ σ ∈ {σ : Perm (Fin 6) | ∃ m, m ≠ 1 ∧ σ = swap 1 m}, ∃ k ∈ W,
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) k) =
        ((Perm.sign σ : ℤ) : ℝ) • pmat dot_a5Vec σ := by
    rintro σ ⟨m, hm, rfl⟩
    obtain ⟨k, hk, ek⟩ := hgen _ (mem_o3Axes hm)
    refine ⟨k, hk, ?_⟩
    rw [ek, pmat_swap dot_a5Vec (Ne.symm hm), Perm.sign_swap (Ne.symm hm)]
    simp
  have hneg : LinearIsometryEquiv.neg ℂ ∈ W :=
    neg_mem_of_shortAxes fun k hk => memC_of_mem ⟨shortAxis k, by fin_cases k <;> simp_all [o3Axes], rfl⟩
  have key : ∀ π : Perm (Fin 6), ∃ k ∈ W,
      rho (qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) k) =
        ((Perm.sign π : ℤ) : ℝ) • pmat dot_a5Vec π := by
    intro π
    have hπ : π ∈ Subgroup.closure {σ : Perm (Fin 6) | ∃ m, m ≠ 1 ∧ σ = swap 1 m} := by
      rw [closure_starSwap_at 1]; exact Subgroup.mem_top π
    induction hπ using Subgroup.closure_induction'' with
    | mem σ hσ => exact hsw σ hσ
    | inv_mem σ hσ =>
      obtain ⟨m, hm, rfl⟩ := hσ
      rw [swap_inv]
      exact hsw _ ⟨m, hm, rfl⟩
    | one => exact ⟨1, W.one_mem, by rw [isQFrame_std.rho_one (finrank_qspace 2), pmat_one]; simp⟩
    | mul σ τ _ _ ihσ ihτ =>
      obtain ⟨k₁, hk₁, e₁⟩ := ihσ
      obtain ⟨k₂, hk₂, e₂⟩ := ihτ
      exact ⟨k₁ * k₂, W.mul_mem hk₁ hk₂, by
        rw [isQFrame_std.rho_mul (finrank_qspace 2) (hGJ k₁ hk₁) (hGJ k₂ hk₂), e₁, e₂,
          sign_smul_pmat_mul]⟩
  refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).mpr fun r hr => ?_)
  · obtain ⟨π, e⟩ := (mem_o3Model isQFrame_std (finrank_qspace 2) dot_a5Vec hg.1).mp hg
    obtain ⟨k, hk, ek⟩ := key π
    exact isQFrame_std.mem_of_rho_eq (finrank_qspace 2) hGJ hneg hg.1 hk fun y => by rw [e, ek]
  · obtain ⟨M, ⟨z, hz, rfl⟩, rfl⟩ := eq_stdOfMat hMs hr
    refine ⟨isQFrame_std.ofMat_comm (finrank_qspace 2) _, ?_⟩
    show rho _ ∈ a5Group dot_a5Vec
    rw [rho_stdOfMat, rho_axisRefl (dot_of_mem_o3Axes hz)]
    obtain ⟨m, hm, rfl⟩ := exists_uvec_of_mem_o3Axes hz
    exact negRefl_mem_a5Group dot_a5Vec (Ne.symm hm)

/-! ### The models of type `4` in the compact list -/

/-- **Generators of the model of `O₃`.** -/
theorem model_four_two_eq_closure :
    (QRType.primitive (.four 2)).model =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' (axisRefl '' o3Axes)} :=
  o3Model_eq_closure

/-- **Generators of the model of `P₃`.** -/
theorem model_four_three_eq_closure :
    (QRType.primitive (.four 3)).model =
      Subgroup.closure {g | eucMatrix g ∈ qToC '' (axisRefl '' p3Axes)} :=
  pModel_top_eq_closure

/-- **Generators of the model of `P₂`.** -/
theorem model_four_four_eq_closure :
    (QRType.primitive (.four 4)).model = Subgroup.closure {g | eucMatrix g ∈ qToC '' p2Mats} :=
  pModel_alternatingGroup_eq_closure

/-- **Generators of the model of `P₁`.** -/
theorem model_four_five_eq_closure :
    (QRType.primitive (.four 5)).model = Subgroup.closure {g | eucMatrix g ∈ qToC '' p1Mats} :=
  pModel_dihedral5_eq_closure

end SymplecticReflectionGroup
