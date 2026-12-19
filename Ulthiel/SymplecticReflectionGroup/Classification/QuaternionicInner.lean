/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Frame

/-!
# The quaternionic inner product

Let `J` be a quaternionic structure on `V`, so that a quaternion `q = z + w j` acts on `V` as
`q • v = z v + w J v` (`QuaternionicStructure.qsmul`). The *quaternionic inner product* of `a` and
`v` is the quaternion `⟨a, v⟩ = ⟪a, v⟫ + ⟪J a, v⟫ j` (`QuaternionicStructure.qinner`). It is the
hermitian form of `V` as a module over the quaternions [Coh80, §1]:

* `⟨a, q • v⟩ = q ⟨a, v⟩` and `⟨q • a, v⟩ = ⟨a, v⟩ q̄`;
* `⟨v, a⟩ = ⟨a, v⟩‾` and `⟨a, a⟩ = ‖a‖²`;
* `|⟨a, v⟩|² = |⟪a, v⟫|² + |⟪J a, v⟫|²`;
* unitary maps commuting with `J` preserve it.

The orthogonal projection onto the quaternionic line of a unit vector `a` is `v ↦ ⟨a, v⟩ • a`.

Used throughout the classification, in particular for the reflections of order two and the angles
`|⟨a, b⟩|²` between roots.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion
open scoped InnerProductSpace ComplexConjugate

namespace QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- A quaternion is determined by its two complex components. -/
theorem ext_fst_snd {p q : ℍ} (h1 : fst p = fst q) (h2 : snd p = snd q) : p = q := by
  have := congrArg Complex.re h1; have := congrArg Complex.im h1
  have := congrArg Complex.re h2; have := congrArg Complex.im h2
  ext <;> simp_all [fst, snd]

theorem fst_star (p : ℍ) : fst (star p) = conj (fst p) := by
  apply Complex.ext <;> simp [fst]

theorem snd_star (p : ℍ) : snd (star p) = -snd p := by
  apply Complex.ext <;> simp [snd]

theorem fst_ofReal (r : ℝ) : fst (r : ℍ) = r := by apply Complex.ext <;> simp [fst]

theorem snd_ofReal (r : ℝ) : snd (r : ℍ) = 0 := by apply Complex.ext <;> simp [snd]

/-- `⟪a, J v⟫ = -⟪J a, v⟫‾`. -/
theorem inner_map_right (a v : V) : ⟪a, J v⟫_ℂ = -conj ⟪J a, v⟫_ℂ := by
  have h := J.inner_map_map (J a) v
  rw [J.map_map, inner_neg_left] at h
  rw [inner_conj_symm, ← h, neg_neg]

/-- `⟪J a, v⟫ = -⟪J v, a⟫`: the form `ω_J` is skew. -/
theorem inner_map_swap (a v : V) : ⟪J a, v⟫_ℂ = -⟪J v, a⟫_ℂ := by
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_map_right, _root_.map_neg, Complex.conj_conj]

/-- The quaternionic inner product `⟪a, v⟫ + ⟪J a, v⟫ j`. -/
noncomputable def qinner (a v : V) : ℍ :=
  ⟨(⟪a, v⟫_ℂ).re, (⟪a, v⟫_ℂ).im, (⟪J a, v⟫_ℂ).re, (⟪J a, v⟫_ℂ).im⟩

theorem fst_qinner (a v : V) : fst (J.qinner a v) = ⟪a, v⟫_ℂ := by apply Complex.ext <;> rfl

theorem snd_qinner (a v : V) : snd (J.qinner a v) = ⟪J a, v⟫_ℂ := by apply Complex.ext <;> rfl

theorem frameCoeff_eq {ι : Type*} (e : ι → V) (i : ι) (v : V) :
    J.frameCoeff e i v = J.qinner (e i) v := rfl

theorem qinner_add_right (a v w : V) : J.qinner a (v + w) = J.qinner a v + J.qinner a w :=
  ext_fst_snd (by simp [fst_qinner, inner_add_right]) (by simp [snd_qinner, inner_add_right])

theorem qinner_add_left (a b v : V) : J.qinner (a + b) v = J.qinner a v + J.qinner b v :=
  ext_fst_snd (by simp [fst_qinner, inner_add_left])
    (by simp [snd_qinner, J.map_add, inner_add_left])

@[simp] theorem qinner_zero_right (a : V) : J.qinner a 0 = 0 :=
  ext_fst_snd (by simp [fst_qinner]) (by simp [snd_qinner])

@[simp] theorem qinner_zero_left (v : V) : J.qinner 0 v = 0 :=
  ext_fst_snd (by simp [fst_qinner]) (by simp [snd_qinner])

theorem qinner_neg_right (a v : V) : J.qinner a (-v) = -J.qinner a v := by
  rw [eq_neg_iff_add_eq_zero, ← qinner_add_right, neg_add_cancel, qinner_zero_right]

theorem qinner_neg_left (a v : V) : J.qinner (-a) v = -J.qinner a v := by
  rw [eq_neg_iff_add_eq_zero, ← qinner_add_left, neg_add_cancel, qinner_zero_left]

theorem qinner_sub_right (a v w : V) : J.qinner a (v - w) = J.qinner a v - J.qinner a w := by
  rw [sub_eq_add_neg, qinner_add_right, qinner_neg_right, ← sub_eq_add_neg]

theorem qinner_sub_left (a b v : V) : J.qinner (a - b) v = J.qinner a v - J.qinner b v := by
  rw [sub_eq_add_neg, qinner_add_left, qinner_neg_left, ← sub_eq_add_neg]

/-- `⟨a, q • v⟩ = q ⟨a, v⟩`. -/
theorem qinner_qsmul_right (q : ℍ) (a v : V) : J.qinner a (J.qsmul q v) = q * J.qinner a v := by
  refine ext_fst_snd ?_ ?_
  · rw [fst_mul, fst_qinner, fst_qinner, snd_qinner, qsmul_def, inner_add_right, inner_smul_right,
      inner_smul_right, inner_map_right]
    ring
  · rw [snd_mul, snd_qinner, snd_qinner, fst_qinner, qsmul_def, inner_add_right, inner_smul_right,
      inner_smul_right, J.inner_map_map, ← inner_conj_symm, inner_conj_symm v a]

/-- `⟨v, a⟩ = ⟨a, v⟩‾`. -/
theorem qinner_comm (a v : V) : J.qinner v a = star (J.qinner a v) := by
  refine ext_fst_snd ?_ ?_
  · rw [fst_star, fst_qinner, fst_qinner, inner_conj_symm]
  · rw [snd_star, snd_qinner, snd_qinner, inner_map_swap]

/-- `⟨q • a, v⟩ = ⟨a, v⟩ q̄`. -/
theorem qinner_qsmul_left (q : ℍ) (a v : V) :
    J.qinner (J.qsmul q a) v = J.qinner a v * star q := by
  rw [qinner_comm, qinner_qsmul_right, star_mul, ← qinner_comm]

/-- `⟨a, a⟩ = ‖a‖²`. -/
theorem qinner_self (a : V) : J.qinner a a = ((‖a‖ ^ 2 : ℝ) : ℍ) := by
  refine ext_fst_snd ?_ ?_
  · rw [fst_qinner, fst_ofReal, inner_self_eq_norm_sq_to_K]; simp
  · rw [snd_qinner, snd_ofReal, J.inner_map_swap, ← inner_conj_symm, J.inner_self_map]; simp

/-- `|⟨a, v⟩|² = |⟪a, v⟫|² + |⟪J a, v⟫|²`. -/
theorem normSq_qinner (a v : V) :
    normSq (J.qinner a v) = ‖⟪a, v⟫_ℂ‖ ^ 2 + ‖⟪J a, v⟫_ℂ‖ ^ 2 := by
  rw [normSq_eq, fst_qinner, snd_qinner, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- Unitary maps commuting with `J` preserve the quaternionic inner product. -/
theorem qinner_map {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (a v : V) :
    J.qinner (g a) (g v) = J.qinner a v :=
  ext_fst_snd (by rw [fst_qinner, fst_qinner, g.inner_map_map])
    (by rw [snd_qinner, snd_qinner, hgJ, g.inner_map_map])

end QuaternionicStructure
