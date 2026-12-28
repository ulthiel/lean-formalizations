/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.BlockFamily
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The identity component

Let `G` be a closed group of families of unitary matrices. If `G` contains all families of special unitary
matrices and its identity component is contained in them, then the determinants of every element of `G`
have finite order (`exists_det_pow_eq_one`). Conversely, if the determinants of all elements of `G` have a
common finite order, then the identity component of `G` is contained in the families of special unitary
matrices (`component_subset`), which form a connected set (`isPreconnected_SUFam`). These facts give the form
of [Thi26, Theorem 1.2] with identity components.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Pointwise

namespace UnitaryGroup

set_option linter.unusedSectionVars false

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ T, Fintype (m T)]
  [∀ T, DecidableEq (m T)]

/-- Families of scalar matrices of absolute value one. -/
def scalarFam (m : ι → Type*) [∀ T, Fintype (m T)] [∀ T, DecidableEq (m T)] (x : ι → ℝ) : Fam m :=
  fun T => Complex.exp (Complex.I * x T) • (1 : Matrix (m T) (m T) ℂ)

theorem scalarFam_zero : scalarFam m 0 = 1 := by
  funext T; simp [scalarFam]

theorem scalarFam_add (x y : ι → ℝ) : scalarFam m (x + y) = scalarFam m x * scalarFam m y := by
  funext T
  simp [scalarFam, mul_add, Complex.exp_add, smul_smul, mul_comm]

theorem star_scalarFam (x : ι → ℝ) : star (scalarFam m x) = scalarFam m (-x) := by
  funext T
  simp [scalarFam, ← Complex.exp_conj]

theorem continuous_scalarFam : Continuous (scalarFam m) := by
  unfold scalarFam
  fun_prop

theorem det_scalarFam (x : ι → ℝ) (T : ι) :
    (scalarFam m x T).det = Complex.exp (Complex.I * (Fintype.card (m T) * x T)) := by
  rw [scalarFam, det_smul, det_one, mul_one, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The parameters of the families of scalar matrices in a group. -/
def ClosedUnitaryGroup.scalars (G : ClosedUnitaryGroup (Fam m)) : AddSubgroup (ι → ℝ) where
  carrier := {x | scalarFam m x ∈ G.carrier}
  zero_mem' := by change scalarFam m 0 ∈ G.carrier; rw [scalarFam_zero]; exact G.one_mem
  add_mem' {x y} hx hy := by
    change scalarFam m (x + y) ∈ G.carrier; rw [scalarFam_add]; exact G.mul_mem hx hy
  neg_mem' {x} hx := by
    change scalarFam m (-x) ∈ G.carrier; rw [← star_scalarFam]; exact G.star_mem hx

theorem isClosed_scalars (G : ClosedUnitaryGroup (Fam m)) : IsClosed (G.scalars : Set (ι → ℝ)) :=
  G.isClosed.preimage continuous_scalarFam

/-- A closed subgroup of a finite-dimensional vector space with arbitrarily small nonzero elements
contains a line. -/
theorem exists_line (A : AddSubgroup (ι → ℝ)) (hA : IsClosed (A : Set (ι → ℝ))) (x : ℕ → ι → ℝ)
    (hxA : ∀ j, x j ∈ A) (hx0 : ∀ j, x j ≠ 0) (hx : Tendsto x atTop (𝓝 0)) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ A := by
  have hr : ∀ j, 0 < ‖x j‖ := fun j => norm_pos_iff.mpr (hx0 j)
  have hmem : ∀ j, ‖x j‖⁻¹ • x j ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    intro j
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hr j).ne']
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hmem
  refine ⟨v, ?_, fun t => ?_⟩
  · rintro rfl
    simp at hv
  · have hr0 : Tendsto (fun j => ‖x (φ j)‖) atTop (𝓝 0) := by
      have := (hx.comp hφ.tendsto_atTop).norm
      simpa using this
    have hfloor : Tendsto (fun j => (⌊t / ‖x (φ j)‖⌋ : ℝ) * ‖x (φ j)‖) atTop (𝓝 t) := by
      have h1 : Tendsto (fun j => t - ‖x (φ j)‖) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hr0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
      · intro j
        have h := Int.lt_floor_add_one (t / ‖x (φ j)‖)
        have h2 := (div_lt_iff₀ (hr (φ j))).mp h
        change t - ‖x (φ j)‖ ≤ _
        linarith
      · intro j
        have h := Int.floor_le (t / ‖x (φ j)‖)
        exact (le_div_iff₀ (hr (φ j))).mp h
    have hlim2 := hfloor.smul hlim
    refine hA.mem_of_tendsto hlim2 (Eventually.of_forall fun j => ?_)
    have : ((⌊t / ‖x (φ j)‖⌋ : ℝ) * ‖x (φ j)‖) • ((fun j => ‖x j‖⁻¹ • x j) ∘ φ) j =
        ⌊t / ‖x (φ j)‖⌋ • x (φ j) := by
      simp only [Function.comp, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ (hr (φ j)).ne', mul_one, Int.cast_smul_eq_zsmul]
    change ((⌊t / ‖x (φ j)‖⌋ : ℝ) * ‖x (φ j)‖) • ((fun j => ‖x j‖⁻¹ • x j) ∘ φ) j ∈ A
    rw [this]
    exact A.zsmul_mem (hxA _) _

theorem norm_det_of_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) : ‖U.det‖ = 1 := by
  have h := Unitary.mem_iff.mp (Matrix.det_of_mem_unitary hU)
  have h2 := congrArg norm h.1
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg U.det]

theorem ClosedUnitaryGroup.mem_unitary_apply (G : ClosedUnitaryGroup (Fam m)) {M : Fam m}
    (hM : M ∈ G.carrier) (T : ι) : M T ∈ unitary (Matrix (m T) (m T) ℂ) := by
  have h := Unitary.mem_iff.mp (G.mem_unitary hM)
  exact Unitary.mem_iff.mpr ⟨congrFun h.1 T, congrFun h.2 T⟩

/-- If the group contains all families of special unitary matrices, then an element only depends on its
determinants. -/
theorem mem_of_det_eq (G : ClosedUnitaryGroup (Fam m)) (hSU : SUFam m ⊆ G.carrier) {M : Fam m}
    (hM : M ∈ G.carrier) {Z : Fam m} (hZ : ∀ T, Z T ∈ unitary (Matrix (m T) (m T) ℂ))
    (hdet : ∀ T, (Z T).det = (M T).det) : Z ∈ G.carrier := by
  have h1 : Z * star M ∈ SUFam m := by
    intro T
    have hMT := G.mem_unitary_apply hM T
    refine ⟨mul_mem (hZ T) (Unitary.star_mem hMT), ?_⟩
    change (Z T * star (M T)).det = 1
    rw [det_mul, hdet, ← det_mul, Unitary.mul_star_self_of_mem hMT, det_one]
  have h2 : Z = Z * star M * M := by
    rw [mul_assoc, Unitary.star_mul_self_of_mem (G.mem_unitary hM), mul_one]
  rw [h2]
  exact G.mul_mem (hSU h1) hM

theorem exists_det_pow_eq_one [∀ T, Nonempty (m T)] (G : ClosedUnitaryGroup (Fam m))
    (hSU : SUFam m ⊆ G.carrier) (hcomp : connectedComponentIn G.carrier 1 ⊆ SUFam m) {M : Fam m}
    (hM : M ∈ G.carrier) : ∃ N : ℕ, 0 < N ∧ ∀ T, (M T).det ^ N = 1 := by
  by_contra! hcon
  have hcard : ∀ T, (Fintype.card (m T) : ℝ) ≠ 0 := fun T => by
    exact_mod_cast Fintype.card_ne_zero
  have hn : ∀ T, ‖(M T).det‖ = 1 := fun T => norm_det_of_unitary (G.mem_unitary_apply hM T)
  -- a convergent subsequence of the powers of the determinants
  have hmem : ∀ N : ℕ, (fun T => (M T).det ^ N) ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro N
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro T
    rw [norm_pow, hn, one_pow]
  obtain ⟨l, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq hmem
  let e : ℕ → ℕ := fun j => φ (j + 1) - φ j
  have he : ∀ j, 0 < e j := fun j => Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self j))
  have hw : ∀ T, Tendsto (fun j => (M T).det ^ e j) atTop (𝓝 1) := by
    intro T
    have h1 : Tendsto (fun j => (M T).det ^ φ j) atTop (𝓝 (l T)) := (tendsto_pi_nhds.mp hlim) T
    have hl : ‖l T‖ = 1 := by
      refine tendsto_nhds_unique h1.norm ?_
      simp [norm_pow, hn]
    have hl0 : l T ≠ 0 := by rw [← norm_pos_iff, hl]; exact one_pos
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).div h1 hl0
    rw [div_self hl0] at h2
    refine h2.congr fun j => ?_
    have hd : (M T).det ^ φ j ≠ 0 := pow_ne_zero _ (by rw [← norm_pos_iff, hn]; exact one_pos)
    change (M T).det ^ φ (j + 1) / (M T).det ^ φ j = (M T).det ^ e j
    rw [div_eq_iff hd, ← pow_add, Nat.sub_add_cancel (hφ (Nat.lt_succ_self j)).le]
  -- small scalars in the group
  let x : ℕ → ι → ℝ := fun j T => ((M T).det ^ e j).arg / Fintype.card (m T)
  have hdet : ∀ j T, (scalarFam m (x j) T).det = (M T).det ^ e j := by
    intro j T
    rw [det_scalarFam]
    have h1 : (Fintype.card (m T) : ℂ) * (x j T : ℂ) = (((M T).det ^ e j).arg : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      exact mul_div_cancel₀ _ (hcard T)
    have h2 := Complex.norm_mul_exp_arg_mul_I ((M T).det ^ e j)
    rw [norm_pow, hn, one_pow, Complex.ofReal_one, one_mul] at h2
    rw [h1, mul_comm, h2]
  have hxA : ∀ j, x j ∈ G.scalars := by
    intro j
    refine mem_of_det_eq G hSU (G.pow_mem hM (e j)) (fun T => ?_) (fun _ => ?_)
    · have h1 : star (scalarFam m (x j)) * scalarFam m (x j) = 1 := by
        rw [star_scalarFam, ← scalarFam_add, neg_add_cancel, scalarFam_zero]
      have h2 : scalarFam m (x j) * star (scalarFam m (x j)) = 1 := by
        rw [star_scalarFam, ← scalarFam_add, add_neg_cancel, scalarFam_zero]
      exact Unitary.mem_iff.mpr ⟨congrFun h1 T, congrFun h2 T⟩
    · rw [hdet, Pi.pow_apply, det_pow]
  have hx0 : ∀ j, x j ≠ 0 := by
    intro j h0
    obtain ⟨T, hT⟩ := hcon (e j) (he j)
    apply hT
    rw [← hdet, h0, scalarFam_zero, Pi.one_apply, det_one]
  have hx : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro T
    have h1 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp (hw T)
    rw [Complex.arg_one] at h1
    simpa using h1.div_const (Fintype.card (m T) : ℝ)
  obtain ⟨v, hv0, hv⟩ := exists_line G.scalars (isClosed_scalars G) x hxA hx0 hx
  -- the line lies in the identity component
  have hcont : Continuous fun t : ℝ => scalarFam m (t • v) :=
    continuous_scalarFam.comp (continuous_id.smul continuous_const)
  have hline : Set.range (fun t : ℝ => scalarFam m (t • v)) ⊆ SUFam m := by
    refine subset_trans ?_ hcomp
    refine (isPreconnected_range hcont).subset_connectedComponentIn ⟨0, ?_⟩ ?_
    · simp [scalarFam_zero]
    · rintro _ ⟨t, rfl⟩
      exact hv t
  obtain ⟨T, hT⟩ := Function.ne_iff.mp hv0
  have h1 := (hline ⟨Real.pi / (Fintype.card (m T) * v T), rfl⟩ T).2
  dsimp only at h1
  rw [det_scalarFam] at h1
  have h2 : (Fintype.card (m T) : ℂ) *
      (((Real.pi / (Fintype.card (m T) * v T)) • v) T : ℝ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have : v T ≠ 0 := hT
    have := hcard T
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h2, mul_comm, Complex.exp_pi_mul_I] at h1
  norm_num at h1

theorem one_mem_SUFam : (1 : Fam m) ∈ SUFam m := fun _ => ⟨one_mem _, det_one⟩

theorem isPreconnected_SUFam [∀ T, Nonempty (m T)] : IsPreconnected (SUFam m) := by
  refine isPreconnected_of_forall 1 fun U hU => ?_
  choose Z hZ1 hZ2 hZ3 using fun T => exists_exp_of_mem_SU (hU T)
  let _ : ∀ T, NormedAlgebra ℚ (Matrix (m T) (m T) ℂ) := fun T => .restrictScalars ℚ ℝ _
  have hcont : Continuous fun t : ℝ => (fun T => NormedSpace.exp (t • Z T) : Fam m) :=
    continuous_pi fun T => NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine ⟨Set.range fun t : ℝ => (fun T => NormedSpace.exp (t • Z T) : Fam m), ?_, ⟨0, ?_⟩,
    ⟨1, ?_⟩, isPreconnected_range hcont⟩
  · rintro _ ⟨t, rfl⟩ T
    refine exp_mem_SU ?_ ?_
    · rw [star_smul, hZ1]; simp
    · rw [trace_smul, hZ2, smul_zero]
  · funext T; simp
  · funext T; simp [hZ3]

/-- If all determinants have finite order, the identity component is contained in the special unitary
families. -/
theorem component_subset (G : ClosedUnitaryGroup (Fam m)) {N : ℕ} (hN : 0 < N)
    (hdet : ∀ M ∈ G.carrier, ∀ T, (M T).det ^ N = 1) :
    connectedComponentIn G.carrier 1 ⊆ SUFam m := by
  intro M hM T
  have hMG := connectedComponentIn_subset _ _ hM
  refine ⟨G.mem_unitary_apply hMG T, ?_⟩
  have hc : Continuous fun M : Fam m => (M T).det := (continuous_apply T).matrix_det
  have hpre := (isPreconnected_connectedComponentIn (x := (1 : Fam m)) (F := G.carrier)).image _
    hc.continuousOn
  have hfin : ((fun M : Fam m => (M T).det) '' connectedComponentIn G.carrier 1).Finite := by
    refine (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨M', hM', rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_nthRoots hN]
    exact hdet M' (connectedComponentIn_subset _ _ hM') T
  have h := hfin.countable.isTotallyDisconnected _ subset_rfl hpre ⟨M, hM, rfl⟩
    ⟨1, mem_connectedComponentIn G.one_mem, rfl⟩
  simpa using h

end

theorem det_blockDiagonal' {o : Type*} [Fintype o] [hd : DecidableEq o] {m' : o → Type*}
    [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)] (d : ∀ i, Matrix (m' i) (m' i) ℂ) :
    (blockDiagonal' d).det = ∏ i, (d i).det := by
  let e := Fintype.equivFin o
  let _ : LinearOrder o := LinearOrder.lift' e e.injective
  have hd' : hd = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst hd'
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let f : {x : Σ i, m' i // x.1 = i} ≃ m' i :=
    { toFun := fun x => x.2 ▸ x.1.2
      invFun := fun a => ⟨⟨i, a⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, a⟩, rfl⟩; rfl
      right_inv := fun a => rfl }
  rw [← det_reindex_self f.symm (d i)]
  congr 1
  ext ⟨⟨j, a⟩, hj⟩ ⟨⟨j', a'⟩, hj'⟩
  subst hj
  cases hj'
  simp [toSquareBlock, toSquareBlockProp, f]

end UnitaryGroup
