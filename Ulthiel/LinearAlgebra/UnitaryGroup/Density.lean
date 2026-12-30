/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.BlockFamily
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection

/-!
# Density

We consider families of matrices with the bilinear form given by the sum of the traces of the products. A
subspace which is stable under the adjoint has a complement with respect to this form. It follows that a
subalgebra with unit which is stable under the adjoint consists of all families of matrices if only the
scalars commute with it (`eq_top_of_intertwines`). This standard density argument is used in the proof of
[Thi26, Theorem 1.2] to show that the braids span the endomorphism algebras.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace UnitaryGroup

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ T, Fintype (m T)]
  [∀ T, DecidableEq (m T)]

/-- The trace form. -/
def trForm : LinearMap.BilinForm ℂ (Fam m) :=
  LinearMap.mk₂ ℂ (fun Y Z => ∑ T, (Y T * Z T).trace)
    (by intro Y Y' Z; simp [add_mul, Finset.sum_add_distrib])
    (by intro c Y Z; simp [Finset.mul_sum])
    (by intro Y Z Z'; simp [mul_add, Finset.sum_add_distrib])
    (by intro c Y Z; simp [Finset.mul_sum])

theorem trForm_apply (Y Z : Fam m) : trForm Y Z = ∑ T, (Y T * Z T).trace := rfl

theorem trForm_comm (Y Z : Fam m) : trForm Y Z = trForm Z Y := by
  simp only [trForm_apply]
  exact Finset.sum_congr rfl fun T _ => Matrix.trace_mul_comm _ _

theorem trForm_mul (X Y Z : Fam m) : trForm (X * Y) Z = trForm X (Y * Z) := by
  simp only [trForm_apply, Pi.mul_apply, mul_assoc]

theorem trForm_conj {g : Fam m} (hg : star g * g = 1) (Y Z : Fam m) :
    trForm (g * Y * star g) (g * Z * star g) = trForm Y Z := by
  simp only [trForm_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : star (g T) * g T = 1 := congrFun hg T
  change (g T * Y T * star (g T) * (g T * Z T * star (g T))).trace = _
  calc _ = (g T * Y T * (star (g T) * g T) * Z T * star (g T)).trace := by
        congr 1; noncomm_ring
    _ = (star (g T) * (g T * Y T * Z T)).trace := by
        rw [h, mul_one, Matrix.trace_mul_comm]
    _ = _ := by
        congr 1
        calc _ = (star (g T) * g T) * (Y T * Z T) := by noncomm_ring
          _ = _ := by rw [h, one_mul]

open scoped ComplexOrder in
theorem eq_zero_of_trForm_star {Z : Fam m} (h : trForm (star Z) Z = 0) : Z = 0 := by
  funext T
  rw [trForm_apply] at h
  have hnn : ∀ T ∈ Finset.univ, 0 ≤ ((star Z) T * Z T).trace := fun T _ =>
    (Matrix.posSemidef_conjTranspose_mul_self (Z T)).trace_nonneg
  have hT := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h T (Finset.mem_univ T)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hT

theorem isCompl_orthogonal (W : Submodule ℂ (Fam m)) (hW : ∀ Z ∈ W, star Z ∈ W) :
    IsCompl W (trForm.orthogonal W) := by
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (fun Y Z h => by rw [trForm_comm]; exact h) ⟨fun Z h => ?_, fun Z h => ?_⟩
  · refine Subtype.ext (eq_zero_of_trForm_star ?_)
    rw [trForm_comm]
    exact h ⟨star Z.1, hW _ Z.2⟩
  · exact Subtype.ext (eq_zero_of_trForm_star (h ⟨star Z.1, hW _ Z.2⟩))

/-- The matrices which intertwine the actions of a set of families on two components. -/
def Intertwines (𝓔 : Set (Fam m)) (T R : ι) (f : Matrix (m T) (m R) ℂ) : Prop :=
  ∀ E ∈ 𝓔, E T * f = f * E R

/-- A subalgebra which is stable under the adjoint and has only scalar intertwiners consists of all
families of matrices. -/
theorem eq_top_of_intertwines (𝓔 : Subalgebra ℂ (Fam m)) (hstar : ∀ E ∈ 𝓔, star E ∈ 𝓔)
    (hdiag : ∀ T f, Intertwines (𝓔 : Set (Fam m)) T T f → ∃ c : ℂ, f = c • 1)
    (hoff : ∀ T R f, T ≠ R → Intertwines (𝓔 : Set (Fam m)) T R f → f = 0) : 𝓔 = ⊤ := by
  let W := Subalgebra.toSubmodule 𝓔
  have hc := isCompl_orthogonal W hstar
  let P : Fam m →ₗ[ℂ] Fam m := W.projectionOnto _ hc |> fun p => W.subtype ∘ₗ p
  have hPmem : ∀ Z, P Z ∈ 𝓔 := fun Z => (W.projectionOnto _ hc Z).2
  have hPid : ∀ Z ∈ 𝓔, P Z = Z := by
    intro Z hZ
    have := Submodule.projectionOnto_apply_left hc ⟨Z, hZ⟩
    exact congrArg Subtype.val this
  have hPker : ∀ Z ∈ trForm.orthogonal W, P Z = 0 := by
    intro Z hZ
    have := (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr hZ
    exact congrArg Subtype.val this
  -- `P` commutes with left multiplication by elements of `𝓔`
  have hPE : ∀ E ∈ 𝓔, ∀ Z, P (E * Z) = E * P Z := by
    intro E hE Z
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      (show Z ∈ W ⊔ trForm.orthogonal W by rw [hc.sup_eq_top]; trivial)
    have hEb : E * b ∈ trForm.orthogonal W := by
      intro n hn
      change trForm n (E * b) = 0
      rw [← trForm_mul]
      exact hb _ (𝓔.mul_mem hn hE)
    rw [mul_add, map_add, map_add, hPid a ha, hPid _ (𝓔.mul_mem hE ha), hPker b hb, hPker _ hEb,
      add_zero, add_zero]
  -- the blocks of `P` are intertwiners
  have hblock : ∀ (T R : ι) (u : m T) (w : m R), Intertwines (𝓔 : Set (Fam m)) R T
      (Matrix.of fun y x => P (Pi.single T (Matrix.single x u 1)) R y w) := by
    intro T R u w E hE
    ext y x
    have hEs : E * Pi.single T (Matrix.single x u 1) =
        ∑ z, E T z x • (Pi.single T (Matrix.single z u 1) : Fam m) := by
      funext Q
      rw [Finset.sum_apply]
      by_cases hQ : Q = T
      · subst hQ
        ext a b
        simp only [Pi.mul_apply, Pi.single_eq_same, Pi.smul_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.single_apply, Matrix.mul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x (by intro v _ hv; simp [Ne.symm hv]) (by simp),
          Finset.sum_eq_single a (by intro v _ hv; simp [hv]) (by simp)]
        simp
      · simp [Pi.single_eq_of_ne hQ]
    have h := congrFun (congrFun (congrFun (hPE E hE (Pi.single T (Matrix.single x u 1))) R) y) w
    rw [hEs, map_sum] at h
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.mul_apply] at h
    rw [Matrix.mul_apply] at h ⊢
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  -- hence they commute with everything
  have hblock' : ∀ (T R : ι) (u : m T) (w : m R) (Y : Fam m),
      Y R * (Matrix.of fun y x => P (Pi.single T (Matrix.single x u 1)) R y w) =
      (Matrix.of fun y x => P (Pi.single T (Matrix.single x u 1)) R y w) * Y T := by
    intro T R u w Y
    by_cases hTR : R = T
    · subst hTR
      obtain ⟨c, hc⟩ := hdiag _ _ (hblock R R u w)
      rw [hc]; simp
    · rw [hoff _ _ _ hTR (hblock T R u w)]; simp
  have hPY : ∀ Y Z : Fam m, P (Y * Z) = Y * P Z := by
    intro Y Z
    have hZ : Z = ∑ T, ∑ x, ∑ u, Z T x u • (Pi.single T (Matrix.single x u 1) : Fam m) := by
      funext R
      rw [Finset.sum_apply, Finset.sum_eq_single R]
      · conv_lhs => rw [matrix_eq_sum_single (Z R)]
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.smul_apply, Pi.single_eq_same, Matrix.smul_single, smul_eq_mul, mul_one]
      · intro S _ hS
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hS), smul_zero]
      · simp
    rw [hZ]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hYs : Y * Pi.single T (Matrix.single x u 1) =
        ∑ z, Y T z x • (Pi.single T (Matrix.single z u 1) : Fam m) := by
      funext Q
      rw [Finset.sum_apply]
      by_cases hQ : Q = T
      · subst hQ
        ext a b
        simp only [Pi.mul_apply, Pi.single_eq_same, Pi.smul_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.single_apply, Matrix.mul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x (by intro v _ hv; simp [Ne.symm hv]) (by simp),
          Finset.sum_eq_single a (by intro v _ hv; simp [hv]) (by simp)]
        simp
      · simp [Pi.single_eq_of_ne hQ]
    rw [hYs, map_sum]
    funext R
    ext y w
    have h := congrFun (congrFun (hblock' T R u w Y) y) x
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [Matrix.of_apply] at h
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.mul_apply]
    rw [Matrix.mul_apply, h]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [eq_top_iff]
  intro Y _
  have h := hPY Y 1
  rw [mul_one, hPid 1 𝓔.one_mem, mul_one] at h
  rw [← h]
  exact hPmem Y

end UnitaryGroup
