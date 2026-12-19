/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisTransfer
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Signed permutations of `ℝ⁵`

The signed permutation `spm σ ε` maps `eₖ` to `εₖ e_{σ k}`. Its determinant is
`(∏ εₖ) · sign σ` (`det_spm`). An isometry mapping every `eₖ` to some `±eₗ` is a signed
permutation (`exists_eq_spm`). The maps `-σ_z` for `z = eₖ` and for `z = (eᵢ - eⱼ)/√2` are signed
permutations (`negRefl_e5`, `negRefl_short`), and the even sign changes are products of the
first kind (`exists_prod_negRefl`).

These facts serve the axes `A₁⁵` and `B₅` (`AxisPGroups`) in the classification of the primitive
groups of rank two (`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are
our own.
-/

@[expose] public section

open Equiv Module

namespace SymplecticReflectionGroup

/-- The signed permutation `eₖ ↦ εₖ e_{σ k}` of `ℝ⁵`. -/
def spm (σ : Perm (Fin 5)) (ε : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y l := ε (σ.symm l) * y (σ.symm l)
  map_add' y y' := by funext l; simp [mul_add]
  map_smul' c y := by funext l; simp; ring

theorem spm_apply (σ : Perm (Fin 5)) (ε y : Fin 5 → ℝ) (l : Fin 5) :
    spm σ ε y l = ε (σ.symm l) * y (σ.symm l) := rfl

theorem spm_e5 (σ : Perm (Fin 5)) (ε : Fin 5 → ℝ) (k : Fin 5) :
    spm σ ε (e5 k) = ε k • e5 (σ k) := by
  funext l
  simp only [spm_apply, e5, Pi.single_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

/-- Linear maps of `ℝ⁵` agreeing on the standard basis are equal. -/
theorem linearMap_ext_e5 {T T' : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (h : ∀ k, T (e5 k) = T' (e5 k)) :
    T = T' :=
  LinearMap.pi_ext fun i x => by
    have e : Pi.single i x = x • e5 i := by funext l; simp [e5, Pi.single_apply]
    rw [e, _root_.map_smul, _root_.map_smul, h]

theorem spm_comp (σ τ : Perm (Fin 5)) (ε δ : Fin 5 → ℝ) :
    spm σ ε ∘ₗ spm τ δ = spm (σ * τ) (fun k => ε (τ k) * δ k) :=
  linearMap_ext_e5 fun k => by
    rw [LinearMap.comp_apply, spm_e5, _root_.map_smul, spm_e5, spm_e5, smul_smul,
      Perm.mul_apply, mul_comm]

theorem spm_one_one : spm 1 (fun _ => 1) = LinearMap.id :=
  linearMap_ext_e5 fun k => by simp [spm_e5]

/-- **The determinant of a signed permutation.** -/
theorem det_spm (σ : Perm (Fin 5)) (ε : Fin 5 → ℝ) :
    LinearMap.det (spm σ ε) = (∏ k, ε k) * Perm.sign σ := by
  have e : LinearMap.toMatrix' (spm σ ε) =
      (σ.permMatrix ℝ).transpose * Matrix.diagonal ε := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
    change spm σ ε (e5 j) i = σ.toPEquiv.toMatrix j i * ε j
    rw [spm_e5, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Pi.smul_apply, e5, Pi.single_apply, smul_eq_mul, Option.mem_def, Option.some.injEq]
    split_ifs <;> simp_all
  rw [← LinearMap.det_toMatrix', e, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permutation,
    Matrix.det_diagonal, mul_comm]

/-- A sign vector: every entry is `±1`. -/
def IsSigns (ε : Fin 5 → ℝ) : Prop := ∀ k, ε k = 1 ∨ ε k = -1

theorem IsSigns.mul_self {ε : Fin 5 → ℝ} (hε : IsSigns ε) (k : Fin 5) : ε k * ε k = 1 := by
  rcases hε k with h | h <;> rw [h] <;> norm_num

theorem IsSigns.ne_zero {ε : Fin 5 → ℝ} (hε : IsSigns ε) (k : Fin 5) : ε k ≠ 0 := by
  rcases hε k with h | h <;> rw [h] <;> norm_num

theorem IsSigns.prod {ε : Fin 5 → ℝ} (hε : IsSigns ε) : (∏ k, ε k) = 1 ∨ (∏ k, ε k) = -1 := by
  have : (∏ k, ε k) * (∏ k, ε k) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ => hε.mul_self k
  have h2 : ((∏ k, ε k) - 1) * ((∏ k, ε k) + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h | h
  · left; linarith
  · right; linarith

theorem dot_spm {σ : Perm (Fin 5)} {ε : Fin 5 → ℝ} (hε : IsSigns ε) (y y' : Fin 5 → ℝ) :
    dot (spm σ ε y) (spm σ ε y') = dot y y' := by
  simp only [dot, spm_apply]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply]
  linear_combination (y k * y' k) * hε.mul_self k

/-- **Conjugating a signed permutation by a permutation matrix.** If `B ∘ P = P ∘ A` for
`P = ±spm π 1` and `A = spm τ δ`, then `B = spm (π τ π⁻¹) (δ ∘ π⁻¹)`. -/
theorem eq_spm_of_comp {A B : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {π τ : Perm (Fin 5)} {c : ℝ}
    {δ : Fin 5 → ℝ} (hc : c * c = 1) (hBP : B ∘ₗ (c • spm π (fun _ => 1)) =
      (c • spm π (fun _ => 1)) ∘ₗ A) (hA : A = spm τ δ) :
    B = spm (π * τ * π⁻¹) (fun l => δ (π⁻¹ l)) := by
  refine linearMap_ext_e5 fun l => ?_
  obtain ⟨k, rfl⟩ := π.surjective l
  have e := congrArg (fun T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) => T (e5 k)) hBP
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, spm_e5, hA, _root_.map_smul,
    one_smul] at e
  rw [spm_e5]
  have hk : π⁻¹ (π k) = k := by simp
  simp only [Perm.mul_apply, hk]
  have e2 := congrArg (fun y => c • y) e
  simp only [smul_smul, hc, one_smul] at e2
  rw [e2, show c * (δ k * c) = δ k by linear_combination δ k * hc]

/-- **The permutation of a signed permutation is unique.** -/
theorem perm_eq_of_spm_eq {σ σ' : Perm (Fin 5)} {ε ε' : Fin 5 → ℝ} (hε : ∀ k, ε k ≠ 0)
    (e : spm σ ε = spm σ' ε') : σ = σ' := by
  ext k
  have h1 := congrArg (fun T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) => T (e5 k)) e
  simp only [spm_e5] at h1
  have h2 := congrFun h1 (σ k)
  by_contra hne
  have hne' : σ k ≠ σ' k := fun h => hne (by rw [h])
  simp [e5, hne'] at h2
  exact hε k h2

theorem if_pos_rfl' {α : Type*} {k : Fin 5} {a b : α} : (if k = k then a else b) = a := by simp

/-- **Isometries permuting the lines `ℝeₖ` are signed permutations.** -/
theorem exists_eq_spm {T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (hT : ∀ y y', dot (T y) (T y') = dot y y')
    (h : ∀ k, T (e5 k) ∈ a1Set e5) : ∃ σ ε, IsSigns ε ∧ T = spm σ ε := by
  choose τ s hs e using h
  have hs' : IsSigns s := fun k => by
    have : (s k - 1) * (s k + 1) = 0 := by linear_combination hs k
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hinj : Function.Injective τ := by
    intro k k' hkk'
    by_contra hne
    have := hT (e5 k) (e5 k')
    rw [e, e, hkk', dot_smul_left, dot_smul_right, dot_e5, dot_e5, if_pos_rfl',
      ite_eq_right_iff.mpr (fun h => absurd h hne)] at this
    have h1 := hs'.ne_zero k
    have h2 := hs'.ne_zero k'
    simp at this
    rcases this with h | h <;> contradiction
  set σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  exact ⟨σ, s, hs', linearMap_ext_e5 fun k => by rw [e, spm_e5]; rfl⟩

theorem negRefl_smul {s : ℝ} (hs : s ^ 2 = 1) (z : Fin 5 → ℝ) : negRefl (s • z) = negRefl z :=
  LinearMap.ext fun y => by
    rw [negRefl_apply, negRefl_apply, dot_smul_left, smul_smul]
    congr 2
    linear_combination 2 * dot z y * hs

/-- `-σ_{eₖ}` changes all signs except the `k`-th. -/
theorem negRefl_e5 (k : Fin 5) :
    negRefl (e5 k) = spm 1 (fun l => if l = k then 1 else -1) :=
  linearMap_ext_e5 fun l => by
    rw [negRefl_apply, spm_e5, dot_e5]
    by_cases h : k = l
    · subst h; simp; funext m; simp [e5, Pi.single_apply]; split_ifs <;> norm_num
    · simp [h, Ne.symm h]

/-- `-σ_z` for `z = s eᵢ - s eⱼ`, `s² = 1/2`, swaps `eᵢ` and `eⱼ` and changes all signs. -/
theorem negRefl_short {i j : Fin 5} (hij : i ≠ j) {s : ℝ} (hs : s ^ 2 = 1 / 2) :
    negRefl (s • e5 i + (-s) • e5 j) = spm (Equiv.swap i j) (fun _ => -1) :=
  linearMap_ext_e5 fun l => by
    rw [negRefl_apply, spm_e5]
    simp only [dot_add_left, dot_smul_left, dot_e5]
    by_cases hi : i = l
    · subst hi
      simp only [ite_true, Equiv.swap_apply_left]
      funext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e5, Pi.single_apply]
      split_ifs <;> simp_all <;> nlinarith
    by_cases hj : j = l
    · subst hj
      simp only [ite_true, ite_eq_right_iff.mpr (fun h => absurd h hi), Equiv.swap_apply_right]
      funext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e5, Pi.single_apply]
      split_ifs <;> simp_all <;> nlinarith
    · simp only [ite_eq_right_iff.mpr (fun h => absurd h hi),
        ite_eq_right_iff.mpr (fun h => absurd h hj), Equiv.swap_apply_of_ne_of_ne (Ne.symm hi)
          (Ne.symm hj)]
      funext m
      simp

/-- **Products of the maps `-σ_{eₖ}`.** -/
theorem prod_negRefl (S : Finset (Fin 5)) :
    ∃ l : List (Fin 5), (∀ k ∈ l, k ∈ S) ∧ (l.map fun k => negRefl (e5 k)).prod =
      ((-1 : ℝ) ^ S.card) • spm 1 (fun m => if m ∈ S then -1 else 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, ?_⟩
    simp only [List.map_nil, List.prod_nil, Finset.card_empty, pow_zero, one_smul,
      Finset.notMem_empty, ite_false]
    rw [spm_one_one]; rfl
  | insert k S hk ih =>
    obtain ⟨l, hl, e⟩ := ih
    refine ⟨k :: l, fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hl m hm)
    rw [List.map_cons, List.prod_cons, e, Finset.card_insert_of_notMem hk, negRefl_e5]
    refine linearMap_ext_e5 fun m => ?_
    rw [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply, spm_e5, _root_.map_smul,
      _root_.map_smul, spm_e5, spm_e5, smul_smul, smul_smul, smul_smul]
    congr 1
    simp only [Perm.one_apply, Finset.mem_insert, pow_succ]
    by_cases hm : m = k
    · subst hm; simp [hk]
    · by_cases hmS : m ∈ S <;> simp [hm, hmS]

/-- **Even sign changes are products of the maps `-σ_{eₖ}`.** -/
theorem exists_prod_negRefl {δ : Fin 5 → ℝ} (hδ : IsSigns δ) (h1 : ∏ k, δ k = 1) :
    ∃ l : List (Fin 5), (l.map fun k => negRefl (e5 k)).prod = spm 1 δ := by
  classical
  set S := Finset.univ.filter fun k => δ k = -1
  obtain ⟨l, -, e⟩ := prod_negRefl S
  have hδS : (fun m => if m ∈ S then (-1 : ℝ) else 1) = δ := by
    funext m
    rcases hδ m with h | h
    · have : m ∉ S := by simp [S, h]; norm_num
      simp [this, h]
    · have : m ∈ S := by simp [S, h]
      simp [this, h]
  have hprod : ∏ k, δ k = (-1 : ℝ) ^ S.card := by
    rw [Finset.prod_congr rfl (fun k _ => (congrFun hδS k).symm), Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const]
  have hpow : (-1 : ℝ) ^ S.card = 1 := by rw [← hprod, h1]
  exact ⟨l, by rw [e, hpow, one_smul, hδS]⟩

/-- **An involution of `Fin 5` with exactly one fixed point is even.** -/
theorem sign_eq_one_of_involution {σ : Perm (Fin 5)} (h2 : σ * σ = 1) {m : Fin 5}
    (hfix : ∀ k, σ k = k ↔ k = m) : Perm.sign σ = 1 := by
  classical
  have hne : σ ≠ 1 := by
    intro h; subst h
    have h0 := (hfix 0).mp rfl
    have h1 := (hfix 1).mp rfl
    exact absurd (h0.trans h1.symm) (by decide)
  have hord : orderOf σ = 2 := orderOf_eq_prime (by rw [sq]; exact h2) hne
  have hsupp : σ.support = Finset.univ.erase m := by
    ext k; simp [Perm.mem_support, hfix]
  obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (σ := σ) (by rw [hord]; exact Nat.prime_two)
  have hsum := σ.sum_cycleType
  rw [hn, hord, hsupp, Multiset.sum_replicate, Finset.card_erase_of_mem (Finset.mem_univ _)] at hsum
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hn1 : n = 1 := by omega
  rw [Perm.sign_of_cycleType, hn, hord, hn1]
  simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
  decide

theorem a1Set_smul_spm {π : Perm (Fin 5)} {c : ℝ} (hc : c * c = 1) :
    a1Set (fun k => (c • spm π (fun _ => 1)) (e5 k)) = a1Set e5 := by
  ext y
  simp only [a1Set, LinearMap.smul_apply, spm_e5, one_smul, smul_smul]
  constructor
  · rintro ⟨k, s, hs, rfl⟩
    exact ⟨π k, s * c, by rw [mul_pow, hs, one_mul, sq, hc], rfl⟩
  · rintro ⟨k, s, hs, rfl⟩
    refine ⟨π⁻¹ k, s * c, by rw [mul_pow, hs, one_mul, sq, hc], ?_⟩
    rw [mul_assoc, hc, mul_one]; simp

end SymplecticReflectionGroup
