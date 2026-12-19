/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Extensions

/-!
# The lattices `D_n + ℤ h`

Let `f` be an orthonormal family of `n` vectors and `v` a vector orthogonal to `f` with
`|v|² = 2 - n/4`, `n ≤ 8`. The lattice `D_n + ℤ h`, `h = ½ ∑ f i + v`, is integral, and `h` is a
root. Its line system is `A_4`, `D_5`, `E_6`, `E_7`, `E_8`, `E_8` for `n = 3, …, 8`
([LT, proof of Theorem 7.21]). This file describes its roots and shows that they are generated
by `D_n` and `h`.

This is one case of [LT, Theorem 7.21] (`eq_latticeLines_dPlus_of_coords`); the full theorem is
`dTwo_extension` in `DThetaLattice`, used for the classification of the `3`-systems.
[LT] identify each extension with an explicit line system; here the extensions are described as
lattices.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} {v : V}

/-- The glue vector `h = ½ ∑ f i + v`. -/
noncomputable def dPlusVector (f : ι → V) (v : V) : V := ∑ i, (1 / 2 : ℂ) • f i + v

/-- The lattice `D_n + ℤ h`. -/
noncomputable def dPlusLattice (f : ι → V) (v : V) : Set V :=
  glue ⊥ (dLattice ⊥ 2 f) (dPlusVector f v)

theorem inner_dPlusVector_sum (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (x : ι → ℂ) :
    inner ℂ (dPlusVector f v) (∑ i, x i • f i) = (1 / 2 : ℂ) * ∑ i, x i := by
  have hvf : ∀ i, inner ℂ v (f i) = 0 := fun i => by rw [← inner_conj_symm, hfv, map_zero]
  rw [dPlusVector, inner_add_left, hf.inner_sum, inner_sum]
  simp only [inner_smul_right, hvf, mul_zero, Finset.sum_const_zero, add_zero, map_div₀,
    map_one, map_ofNat, Finset.mul_sum]

theorem inner_dPlusVector_self (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0) :
    inner ℂ (dPlusVector f v) (dPlusVector f v) =
      (Fintype.card ι : ℂ) / 4 + inner ℂ v v := by
  have h1 := inner_dPlusVector_sum hf hfv (fun _ => (1 / 2 : ℂ))
  rw [show dPlusVector f v = ∑ i, (1 / 2 : ℂ) • f i + v from rfl] at h1 ⊢
  rw [inner_add_right, h1, inner_add_left, sum_inner]
  simp only [inner_smul_left, hfv, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem isIntegralLattice_dPlusLattice (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (hh : inner ℂ (dPlusVector f v) (dPlusVector f v) = (2 : ℂ)) :
    IsIntegralLattice ⊥ (dPlusLattice f v) := by
  refine isIntegralLattice_glue conj_mem_bot (isIntegralLattice_dLattice conj_mem_bot 2 hf) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [inner_dPlusVector_sum hf hfv, hxc]
    convert hc using 1; ring
  · rw [hh]; exact int_mem_bot 2

section IntegerVectors

/-- An integral vector with `∑ z i² = 2` has exactly two entries `± 1`. -/
theorem exists_pair_of_sum_sq_eq_two {z : ι → ℤ} (h : ∑ i, z i ^ 2 = 2) :
    ∃ a b, a ≠ b ∧ (z a = 1 ∨ z a = -1) ∧ (z b = 1 ∨ z b = -1) ∧
      ∀ i, i ≠ a → i ≠ b → z i = 0 := by
  have hle : ∀ i, z i ^ 2 ≤ 2 := fun i => h ▸ Finset.single_le_sum (f := fun i => z i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : ∀ i, z i ^ 2 = 0 ∨ z i ^ 2 = 1 := fun i => by
    have h1 := hle i
    have : -1 ≤ z i ∧ z i ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h2, h3⟩ := this
    interval_cases (z i) <;> simp
  set S := Finset.univ.filter fun i => z i ≠ 0
  have hS : ∑ i ∈ S, z i ^ 2 = 2 := by
    rw [← h, Finset.sum_filter_of_ne fun i _ hi => by simpa using hi]
  have hS1 : ∑ i ∈ S, z i ^ 2 = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : z i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases hsq i with h0 | h1
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0) this
    · simp [h1]
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (by exact_mod_cast hS1.symm.trans hS)
  have hmem : ∀ i, z i ≠ 0 ↔ i = a ∨ i = b := fun i => by
    have := congrArg (i ∈ ·) hSab
    simpa [S] using this
  have hpm : ∀ i, z i ≠ 0 → (z i = 1 ∨ z i = -1) := fun i hi => by
    rcases hsq i with h0 | h1
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0) hi
    · have : (z i - 1) * (z i + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
  refine ⟨a, b, hab, hpm a ((hmem a).mpr (Or.inl rfl)), hpm b ((hmem b).mpr (Or.inr rfl)),
    fun i ha hb => ?_⟩
  by_contra hi
  rcases (hmem i).mp hi with h | h <;> contradiction

/-- An integral vector with `∑ z i² = 1` has exactly one entry `± 1`. -/
theorem exists_single_of_sum_sq_eq_one {z : ι → ℤ} (h : ∑ i, z i ^ 2 = 1) :
    ∃ a, (z a = 1 ∨ z a = -1) ∧ ∀ i, i ≠ a → z i = 0 := by
  have hle : ∀ i, z i ^ 2 ≤ 1 := fun i => h ▸ Finset.single_le_sum (f := fun i => z i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! h0
    simp [h0] at h
  have ha1 : z a ^ 2 = 1 := by
    have := hle a
    have : 0 < z a ^ 2 := by positivity
    omega
  refine ⟨a, ?_, fun i hi => ?_⟩
  · have : (z a - 1) * (z a + 1) = 0 := by linear_combination ha1
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha1] at h
    have h0 : ∑ j ∈ Finset.univ.erase a, z j ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (z j)).mp h0 i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- If all entries are odd and `∑ y i² = n`, then all entries are `± 1`. -/
theorem pm_one_of_odd_of_sum_sq {y : ι → ℤ} (hodd : ∀ i, Odd (y i))
    (h : ∑ i, y i ^ 2 ≤ Fintype.card ι) : ∀ i, y i = 1 ∨ y i = -1 := by
  have h1 : ∀ i, 1 ≤ y i ^ 2 := fun i => by
    obtain ⟨k, hk⟩ := hodd i
    rw [hk]; rcases le_or_gt 0 k with hk0 | hk0 <;> nlinarith
  have heq : ∀ i, y i ^ 2 = 1 := by
    have hsum : ∑ i, (y i ^ 2 - 1) = 0 := by
      have : ∑ i, (y i ^ 2 - 1) ≤ 0 := by
        rw [Finset.sum_sub_distrib]; simp; linarith
      exact le_antisymm this (Finset.sum_nonneg fun i _ => by linarith [h1 i])
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by linarith [h1 j]).mp hsum i
      (Finset.mem_univ i)
    linarith
  intro i
  have : (y i - 1) * (y i + 1) = 0 := by linear_combination heq i
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

end IntegerVectors

section Roots

/-- The roots `½ ∑ ±f i + v` with signs `-` on `S`. -/
noncomputable def dPlusCoset (f : ι → V) (v : V) (S : Finset ι) : V :=
  ∑ i, ((if i ∈ S then -1 else 1) / 2 : ℂ) • f i + v

omit [DecidableEq ι] in
/-- The norm of `∑ a i • f i + c • v` for real coefficients. -/
theorem inner_sum_add_smul_self (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (a : ι → ℝ) (c : ℝ) :
    inner ℂ (∑ i, (a i : ℂ) • f i + (c : ℂ) • v) (∑ i, (a i : ℂ) • f i + (c : ℂ) • v) =
      ((∑ i, a i ^ 2 : ℝ) : ℂ) + ((c ^ 2 : ℝ) : ℂ) * inner ℂ v v := by
  have hvf : ∀ i, inner ℂ v (f i) = 0 := fun i => by rw [← inner_conj_symm, hfv, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
  simp only [inner_smul_left, inner_smul_right, hfv, hvf, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Complex.conj_ofReal]
  push_cast
  ring_nf

/-- [LT, proof of Theorem 7.21] The roots of `D_n + ℤ h` span the lines of `D_n`, the lines of
the vectors `½ ∑ ±f i + v` with an even number of signs `-`, and, for `n = 6`, the line of `v`,
for `n = 7`, the lines of `f a ± 2v`. -/
theorem dPlus_root_lines (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (hv : inner ℂ v v = ((8 - Fintype.card ι : ℝ) / 4 : ℝ)) (hn : Fintype.card ι ≤ 8) {r : V}
    (hr : r ∈ latticeRoots (dPlusLattice f v)) :
    (ℂ ∙ r) ∈ dLines f 2 ∨ (∃ S : Finset ι, Even S.card ∧ (ℂ ∙ r) = ℂ ∙ dPlusCoset f v S) ∨
      (Fintype.card ι = 6 ∧ (ℂ ∙ r) = ℂ ∙ v) ∨
      (Fintype.card ι = 7 ∧ ∃ a, ∃ η : ℂ, η ^ 2 = 1 ∧ (ℂ ∙ r) = ℂ ∙ (f a - η • ((2 : ℂ) • v))) := by
  obtain ⟨⟨m, ⟨x, hx, ⟨d, hd, hxd⟩, rfl⟩, c, hc, rfl⟩, hrr⟩ := hr
  have hX : ∀ i, ∃ X : ℤ, (X : ℂ) = x i := fun i => Subring.mem_bot.mp (hx i)
  choose X hX using hX
  obtain ⟨D, rfl⟩ := Subring.mem_bot.mp hd
  obtain ⟨C, rfl⟩ := Subring.mem_bot.mp hc
  set n := Fintype.card ι
  have hsumX : ∑ i, X i = 2 * D := by
    have : ((∑ i, X i : ℤ) : ℂ) = ((2 * D : ℤ) : ℂ) := by
      push_cast; rw [← hxd]; exact Finset.sum_congr rfl fun i _ => hX i
    exact_mod_cast this
  set Y : ι → ℤ := fun i => 2 * X i + C
  -- The root in coordinates.
  have hrv : ∑ i, x i • f i + (C : ℂ) • dPlusVector f v =
      ∑ i, (((Y i : ℝ) / 2 : ℝ) : ℂ) • f i + ((C : ℝ) : ℂ) • v := by
    simp only [dPlusVector, smul_add, Finset.smul_sum, smul_smul, ← hX, Y]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1; push_cast; ring
  rw [hrv] at hrr ⊢
  rw [inner_sum_add_smul_self hf hfv, hv] at hrr
  -- The integral norm equation `∑ Y i² + C² (8 - n) = 8`.
  have heq : ∑ i, Y i ^ 2 + C ^ 2 * (8 - n) = (8 : ℤ) := by
    have h' : ∑ i, ((Y i : ℝ) / 2) ^ 2 + (C : ℝ) ^ 2 * ((8 - n) / 4) = 2 := by
      exact_mod_cast hrr
    have h'' : ∑ i, (Y i : ℝ) ^ 2 + (C : ℝ) ^ 2 * (8 - n) = 8 := by
      have : ∑ i, ((Y i : ℝ) / 2) ^ 2 = (∑ i, (Y i : ℝ) ^ 2) / 4 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this] at h'; linarith
    exact_mod_cast h''
  have hn' : (n : ℤ) ≤ 8 := by exact_mod_cast hn
  have hv0 : n = 8 → v = 0 := fun h8 => by
    have : inner ℂ v v = 0 := by rw [hv, h8]; simp
    exact inner_self_eq_zero.mp this
  rcases Int.even_or_odd C with hCe | hCo
  · -- `C` even: write `Y = 2 Z`.
    obtain ⟨C', rfl⟩ := hCe
    set Z : ι → ℤ := fun i => X i + C'
    have hYZ : ∀ i, Y i = 2 * Z i := fun i => by simp only [Y, Z]; ring
    simp only [hYZ] at heq
    rw [show ∑ i, (2 * Z i) ^ 2 = 4 * ∑ i, Z i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring] at heq
    have hZ : ∀ i, (((2 * Z i : ℤ) : ℝ) / 2 : ℝ) = (Z i : ℝ) := fun i => by push_cast; ring
    simp only [hYZ, hZ]
    have hpair : ∑ i, Z i ^ 2 = 2 → (ℂ ∙ (∑ i, ((Z i : ℝ) : ℂ) • f i)) ∈ dLines f 2 := by
      intro h2
      obtain ⟨a, b, hab, ha, hb, h0⟩ := exists_pair_of_sum_sq_eq_two h2
      rw [Fintype.sum_eq_add a b hab fun i ⟨hia, hib⟩ => by rw [h0 i hia hib]; simp]
      have hZa : ((Z a : ℝ) : ℂ) ≠ 0 := by rcases ha with h | h <;> simp [h]
      refine ⟨a, b, hab, -(((Z b : ℝ) : ℂ) / ((Z a : ℝ) : ℂ)), ?_, ?_⟩
      · rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']
      · rw [show ((Z a : ℝ) : ℂ) • f a + ((Z b : ℝ) : ℂ) • f b =
          ((Z a : ℝ) : ℂ) • (f a - -(((Z b : ℝ) : ℂ) / ((Z a : ℝ) : ℂ)) • f b) by
          rw [smul_sub, smul_smul, show ((Z a : ℝ) : ℂ) * -(((Z b : ℝ) : ℂ) / ((Z a : ℝ) : ℂ)) =
            -((Z b : ℝ) : ℂ) by field_simp, neg_smul, sub_neg_eq_add]]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hZa) _
    by_cases hC0 : C' + C' = 0
    · -- `C = 0`: a root of `D_n`.
      left
      rw [hC0] at heq ⊢
      simp only [Int.cast_zero, Complex.ofReal_zero, zero_smul, add_zero]
      exact hpair (by nlinarith)
    · have hC4 : 4 ≤ (C' + C') ^ 2 := by
        have : C' ≠ 0 := by omega
        have h1 : 1 ≤ |C'| := Int.one_le_abs this
        nlinarith [sq_abs C', abs_nonneg C']
      have hZnn : 0 ≤ ∑ i, Z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hn6 : 6 ≤ n := by
        by_contra h
        have : (n : ℤ) ≤ 5 := by omega
        nlinarith
      rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with h6 | h7 | h8
      · -- `n = 6`: the root is `± 2v`.
        right; right; left
        refine ⟨h6, ?_⟩
        rw [h6] at heq
        have hZ0 : ∑ i, Z i ^ 2 = 0 := by push_cast at heq; nlinarith
        have : ∀ i, Z i = 0 := fun i => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (Z j)).mp hZ0 i
            (Finset.mem_univ i)
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        simp only [this, Int.cast_zero, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
          zero_add]
        have hC : ((((C' + C' : ℤ) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hC0
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hC) _
      · -- `n = 7`: the root is `± f a ± 2v`.
        right; right; right
        refine ⟨h7, ?_⟩
        rw [h7] at heq
        have hC2 : (C' + C') ^ 2 = 4 := by
          push_cast at heq
          have h1 : (C' + C') ^ 2 ≤ 8 := by nlinarith
          have h2 : C' ^ 2 ≤ 2 := by nlinarith
          have : -1 ≤ C' ∧ C' ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          obtain ⟨h3, h4⟩ := this
          interval_cases C' <;> simp_all
        have hZ1 : ∑ i, Z i ^ 2 = 1 := by push_cast at heq; nlinarith
        obtain ⟨a, ha, h0⟩ := exists_single_of_sum_sq_eq_one hZ1
        rw [Fintype.sum_eq_single a fun i hi => by rw [h0 i hi]; simp]
        have hZa : ((Z a : ℝ) : ℂ) ≠ 0 := by rcases ha with h | h <;> simp [h]
        have hCpm : C' + C' = 2 ∨ C' + C' = -2 := by
          have : (C' + C' - 2) * (C' + C' + 2) = 0 := by linear_combination hC2
          rcases mul_eq_zero.mp this with h | h
          · left; linarith
          · right; linarith
        refine ⟨a, -((((C' + C' : ℤ) : ℝ) : ℂ) / (2 * ((Z a : ℝ) : ℂ))), ?_, ?_⟩
        · rcases ha with h | h <;> rcases hCpm with h' | h' <;> simp [h, h'] <;> norm_num
        · rw [show ((Z a : ℝ) : ℂ) • f a + (((C' + C' : ℤ) : ℝ) : ℂ) • v =
            ((Z a : ℝ) : ℂ) • (f a - -((((C' + C' : ℤ) : ℝ) : ℂ) / (2 * ((Z a : ℝ) : ℂ))) •
              ((2 : ℂ) • v)) by
            rw [smul_sub, smul_smul, smul_smul, show ((Z a : ℝ) : ℂ) *
              -((((C' + C' : ℤ) : ℝ) : ℂ) / (2 * ((Z a : ℝ) : ℂ))) * 2 =
              -(((C' + C' : ℤ) : ℝ) : ℂ) by field_simp, neg_smul, sub_neg_eq_add]]
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hZa) _
      · -- `n = 8`: `v = 0` and the root is a root of `D_8`.
        left
        rw [hv0 h8]
        simp only [smul_zero, add_zero]
        rw [h8] at heq
        exact hpair (by push_cast at heq; nlinarith)
  · -- `C` odd: all `Y i = ± 1`.
    have hYodd : ∀ i, Odd (Y i) := fun i => by
      simp only [Y]; exact Even.add_odd (even_two_mul _) hCo
    have hC1 : 1 ≤ C ^ 2 := by
      obtain ⟨k, rfl⟩ := hCo; rcases le_or_gt 0 k with h | h <;> nlinarith
    have hYle : ∑ i, Y i ^ 2 ≤ n := by nlinarith
    have hY := pm_one_of_odd_of_sum_sq hYodd hYle
    right; left
    set S := Finset.univ.filter fun i => Y i = -1
    have hYS : ∀ i, (((Y i : ℝ) / 2 : ℝ) : ℂ) = ((if i ∈ S then -1 else 1) / 2 : ℂ) := by
      intro i
      rcases hY i with h | h
      · have : i ∉ S := by simp [S, h]
        simp [this, h]
      · have : i ∈ S := by simp [S, h]
        simp [this, h]
    have hsumY : ∑ i, Y i = n - 2 * S.card := by
      have : ∀ i, Y i = 1 - 2 * (if i ∈ S then 1 else 0) := fun i => by
        rcases hY i with h | h
        · have : i ∉ S := by simp [S, h]
          simp [this, h]
        · have : i ∈ S := by simp [S, h]
          simp [this, h]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_boole]
      simp; rfl
    have hsumY' : ∑ i, Y i = 2 * (2 * D) + n * C := by
      simp only [Y, Finset.sum_add_distrib, ← Finset.mul_sum, hsumX, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]; rfl
    simp only [hYS]
    by_cases h8 : n = 8
    · refine ⟨S, ?_, ?_⟩
      · rw [h8] at hsumY hsumY'
        have : (S.card : ℤ) = 2 * (2 - D - 2 * C) := by push_cast at hsumY hsumY'; linarith
        exact ⟨(2 - D - 2 * C).toNat, by omega⟩
      · rw [hv0 h8, smul_zero]; rfl
    · have hCpm : C = 1 ∨ C = -1 := by
        have hY2 : ∑ i, Y i ^ 2 = n := by
          rw [Finset.sum_congr rfl fun i _ => show Y i ^ 2 = 1 by rcases hY i with h | h <;>
            simp [h]]
          simp; rfl
        have : C ^ 2 * (8 - n) = 8 - n := by linarith
        have h8' : (8 : ℤ) - n ≠ 0 := by omega
        have : C ^ 2 = 1 := by
          have := mul_right_cancel₀ h8' (this.trans (one_mul _).symm)
          exact this
        have : (C - 1) * (C + 1) = 0 := by linear_combination this
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hCpm with rfl | rfl
      · refine ⟨S, ?_, by simp [dPlusCoset]⟩
        have : (S.card : ℤ) = 2 * (-D) := by push_cast at hsumY'; linarith
        exact ⟨(-D).toNat, by omega⟩
      · refine ⟨Finset.univ \ S, ?_, ?_⟩
        · have hc : ((Finset.univ \ S).card : ℤ) = n - S.card := by
            rw [Finset.card_univ_diff]
            push_cast [Nat.cast_sub (Finset.card_le_univ S)]; rfl
          have : ((Finset.univ \ S).card : ℤ) = 2 * D := by push_cast at hsumY'; linarith
          exact ⟨D.toNat, by omega⟩
        · rw [show ∑ i, ((if i ∈ S then -1 else 1) / 2 : ℂ) • f i + (((-1 : ℤ) : ℝ) : ℂ) • v =
            (-1 : ℂ) • dPlusCoset f v (Finset.univ \ S) by
            simp only [dPlusCoset, smul_add, Finset.smul_sum, smul_smul, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ S <;> simp [hi, neg_div]
            · push_cast; rfl]
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num)) _

end Roots

section Generation

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem dPlusCoset_empty : dPlusCoset f v ∅ = dPlusVector f v := by
  simp [dPlusCoset, dPlusVector]

omit [FiniteDimensional ℂ V] in
theorem inner_f_dPlusCoset (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0) (a : ι)
    (S : Finset ι) : inner ℂ (f a) (dPlusCoset f v S) = (if a ∈ S then -1 else 1) / 2 := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  simp only [dPlusCoset, inner_add_right, inner_sum, inner_smul_right, hee, hfv, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]

omit [FiniteDimensional ℂ V] in
theorem inner_dPlusCoset_dPlusCoset (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (S T : Finset ι) :
    inner ℂ (dPlusCoset f v S) (dPlusCoset f v T) =
      (1 / 4 : ℂ) * ∑ i, (if i ∈ S then -1 else 1) * (if i ∈ T then -1 else 1) +
        inner ℂ v v := by
  have hvT : inner ℂ v (dPlusCoset f v T) = inner ℂ v v := by
    have hvf : ∀ i, inner ℂ v (f i) = 0 := fun i => by rw [← inner_conj_symm, hfv, map_zero]
    simp only [dPlusCoset, inner_add_right, inner_sum, inner_smul_right, hvf, mul_zero,
      Finset.sum_const_zero, zero_add]
  conv_lhs => rw [show dPlusCoset f v S = ∑ i, ((if i ∈ S then -1 else 1) / 2 : ℂ) • f i + v
    from rfl]
  rw [inner_add_left, hvT, sum_inner]
  simp only [inner_smul_left, inner_f_dPlusCoset hf hfv, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, map_ofNat] <;> ring

/-- [LT, proof of Theorem 7.21] The roots `½ ∑ ±f i + v` with an even number of signs `-` lie in
every star-closed `N` containing `D_n` and `h`. -/
theorem dPlusCoset_mem (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) (hDN : dLines f 2 ⊆ N)
    (hhN : ℂ ∙ dPlusVector f v ∈ N) : ∀ S : Finset ι, Even S.card → ℂ ∙ dPlusCoset f v S ∈ N := by
  have hplus : ∀ {a b : ι}, a ≠ b → ℂ ∙ (f a - (-1 : ℂ) • f b) ∈ N := fun hab =>
    hDN (mem_dLines_of_pow hab (by norm_num))
  have hplus2 : ∀ {a b : ι}, a ≠ b →
      inner ℂ (f a - (-1 : ℂ) • f b) (f a - (-1 : ℂ) • f b) = (2 : ℂ) := fun hab =>
    inner_self_sub_smul hf hab (by simp)
  intro S hS
  induction hn' : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [dPlusCoset_empty]; exact hhN
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
    by_contra! h
    have : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, h⟩
    rw [this] at hS; simp at hS
  set S' := (S.erase a).erase b
  have hS'card : S'.card + 2 = S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hb⟩),
      Finset.card_erase_of_mem ha]
    have : 2 ≤ S.card := by
      have : 1 < S.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, Ne.symm hba⟩
      omega
    omega
  have hS' := ih S'.card (by omega) S' (by
    rw [← hS'card] at hS; exact (Nat.even_add.mp hS).mpr even_two) rfl
  have haS' : a ∉ S' := by simp [S']
  have hbS' : b ∉ S' := by simp [S']
  have hinner : inner ℂ (f a - (-1 : ℂ) • f b) (dPlusCoset f v S') = 1 := by
    rw [inner_sub_left, inner_smul_left, inner_f_dPlusCoset hf hfv,
      inner_f_dPlusCoset hf hfv]
    simp [haS', hbS']; norm_num
  have := span_reflect_mem hN (hplus2 (Ne.symm hba)) (hplus (Ne.symm hba)) hS'
  rwa [hinner, one_smul, show dPlusCoset f v S' - (f a - (-1 : ℂ) • f b) =
    dPlusCoset f v S by
      simp only [dPlusCoset]
      rw [show f a - (-1 : ℂ) • f b = ∑ i, (if i = a ∨ i = b then (1 : ℂ) else 0) • f i by
        rw [Fintype.sum_eq_add a b (Ne.symm hba) fun i ⟨hia, hib⟩ => by simp [hia, hib]]
        simp [hba]]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      by_cases hia : i = a
      · subst hia; simp [haS', ha]; norm_num
      by_cases hib : i = b
      · subst hib; simp [hbS', hb, hia]; norm_num
      · have : i ∈ S ↔ i ∈ S' := by simp [S', hia, hib]
        simp [hia, hib, this]] at this

/-- [LT, proof of Theorem 7.21] The roots of `D_n + ℤ h` are generated by `D_n` and `h`. -/
theorem latticeLines_dPlusLattice_subset (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (hv : inner ℂ v v = ((8 - Fintype.card ι : ℝ) / 4 : ℝ)) (hn : Fintype.card ι ≤ 8)
    {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) (hDN : dLines f 2 ⊆ N)
    (hhN : ℂ ∙ dPlusVector f v ∈ N) : latticeLines (dPlusLattice f v) ⊆ N := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hvf : ∀ i, inner ℂ v (f i) = 0 := fun i => by rw [← inner_conj_symm, hfv, map_zero]
  -- The roots `f a + f b`.
  have hplus : ∀ {a b : ι}, a ≠ b → ℂ ∙ (f a - (-1 : ℂ) • f b) ∈ N := fun hab =>
    hDN (mem_dLines_of_pow hab (by norm_num))
  have hplus2 : ∀ {a b : ι}, a ≠ b →
      inner ℂ (f a - (-1 : ℂ) • f b) (f a - (-1 : ℂ) • f b) = (2 : ℂ) := fun hab =>
    inner_self_sub_smul hf hab (by simp)
  have hcoset := dPlusCoset_mem hf hfv hN hDN hhN
  rintro _ ⟨r, hr, rfl⟩
  show ℂ ∙ r ∈ N
  rcases dPlus_root_lines hf hfv hv hn hr with hD | ⟨S, hS, hrS⟩ | ⟨h6, hrv⟩ | ⟨h7, a, η, hη, hra⟩
  · exact hDN hD
  · rw [hrS]; exact hcoset S hS
  · -- `n = 6`: `h + coset(univ) = 2v`.
    rw [hrv]
    have huniv : Even (Finset.univ : Finset ι).card := by rw [Finset.card_univ, h6]; decide
    have hh2 : inner ℂ (dPlusCoset f v ∅) (dPlusCoset f v ∅) = (2 : ℂ) := by
      rw [inner_dPlusCoset_dPlusCoset hf hfv, hv]; simp [h6]; norm_num
    have := span_reflect_mem hN hh2 (dPlusCoset_empty (f := f) (v := v) ▸ hhN)
      (hcoset _ huniv)
    have hval : inner ℂ (dPlusCoset f v ∅) (dPlusCoset f v Finset.univ) = -1 := by
      rw [inner_dPlusCoset_dPlusCoset hf hfv, hv, h6]; simp [h6]; norm_num
    rw [hval, show dPlusCoset f v Finset.univ - (-1 : ℂ) • dPlusCoset f v ∅ = (2 : ℂ) • v by
      simp only [dPlusCoset, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false]
      rw [neg_one_smul, sub_neg_eq_add, add_add_add_comm, ← Finset.sum_add_distrib]
      simp only [← add_smul]; norm_num; module] at this
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))] at this
  · -- `n = 7`: `h + coset(univ \ {a}) = f a + 2v`, and a reflection gives `f a - 2v`.
    rw [hra]
    have hS : ∀ b : ι, Even (Finset.univ.erase b).card := fun b => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, h7]; decide
    have hh2 : inner ℂ (dPlusCoset f v ∅) (dPlusCoset f v ∅) = (2 : ℂ) := by
      rw [inner_dPlusCoset_dPlusCoset hf hfv, hv]; simp [h7]; norm_num
    have hpos : ∀ b : ι, ℂ ∙ (f b + (2 : ℂ) • v) ∈ N := by
      intro b
      have := span_reflect_mem hN hh2 (dPlusCoset_empty (f := f) (v := v) ▸ hhN) (hcoset _ (hS b))
      have hval : inner ℂ (dPlusCoset f v ∅) (dPlusCoset f v (Finset.univ.erase b)) = -1 := by
        rw [inner_dPlusCoset_dPlusCoset hf hfv, hv]
        have hterm : ∀ i, (if i ∈ (∅ : Finset ι) then (-1 : ℂ) else 1) *
            (if i ∈ Finset.univ.erase b then -1 else 1) = -1 + 2 * (if b = i then 1 else 0) := by
          intro i; by_cases h : i = b
          · subst h; simp; norm_num
          · simp [h, Ne.symm h]
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, h7]
        push_cast; norm_num
      rw [hval, show dPlusCoset f v (Finset.univ.erase b) - (-1 : ℂ) • dPlusCoset f v ∅ =
        f b + (2 : ℂ) • v by
        simp only [dPlusCoset, Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          ite_false]
        rw [neg_one_smul, sub_neg_eq_add, add_add_add_comm, ← Finset.sum_add_distrib]
        rw [Fintype.sum_eq_single b fun i hi => by simp [hi]; norm_num]
        simp; module] at this
      exact this
    obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
      by_contra! h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun i j => (h i).trans (h j).symm
      omega
    have hneg : ℂ ∙ (f a - (2 : ℂ) • v) ∈ N := by
      have := span_reflect_mem hN (hplus2 hb.symm) (hplus hb.symm) (hpos b)
      have hval : inner ℂ (f a - (-1 : ℂ) • f b) (f b + (2 : ℂ) • v) = 1 := by
        simp only [inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right, hee, hfv,
          hb.symm, hb, ite_true, ite_false]
        norm_num
      rw [hval, one_smul, show f b + (2 : ℂ) • v - (f a - (-1 : ℂ) • f b) =
        (-1 : ℂ) • (f a - (2 : ℂ) • v) by module] at this
      rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))] at this
    have : η = 1 ∨ η = -1 := by
      have : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases this with rfl | rfl
    · rwa [one_smul]
    · rw [neg_one_smul, sub_neg_eq_add]; exact hpos a

/-- `D_n` and `h = ½ ∑ f i + v` are lines of `D_n + ℤ h`. -/
theorem seeds_subset_latticeLines_dPlusLattice (hf : Orthonormal ℂ f)
    (hfv : ∀ i, inner ℂ (f i) v = 0) (hv : inner ℂ v v = ((8 - Fintype.card ι : ℝ) / 4 : ℝ)) :
    dLines f 2 ∪ {ℂ ∙ dPlusVector f v} ⊆ latticeLines (dPlusLattice f v) := by
  have hh : inner ℂ (dPlusVector f v) (dPlusVector f v) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfv, hv]; push_cast; ring
  rintro _ (⟨a, b, hab, η, hη, rfl⟩ | rfl)
  · have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
    refine ⟨f a - η • f b, ⟨⟨f a - η • f b, ⟨Pi.single a 1 + Pi.single b (-η), fun k => ?_,
      ⟨(1 - η) / 2, ?_, ?_⟩, ?_⟩, 0, Subring.zero_mem _, by simp⟩,
      inner_self_sub_smul hf hab hηn⟩, rfl⟩
    · have : η = 1 ∨ η = -1 := by
        have : (η - 1) * (η + 1) = 0 := by linear_combination hη
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      refine Subring.add_mem _ ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs <;>
        rcases this with rfl | rfl <;> simp [int_mem_bot 1, int_mem_bot (-1)] <;>
        first | exact int_mem_bot 1 | exact int_mem_bot (-1) | exact Subring.zero_mem _
    · have : η = 1 ∨ η = -1 := by
        have : (η - 1) * (η + 1) = 0 := by linear_combination hη
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      rcases this with rfl | rfl
      · simp
      · simpa using int_mem_bot 1
    · simp [Finset.sum_add_distrib, Finset.sum_pi_single']; ring
    · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, sub_eq_add_neg]
  · exact ⟨_, ⟨⟨0, ⟨0, fun _ => Subring.zero_mem _, ⟨0, Subring.zero_mem _, by simp⟩,
      by simp⟩, 1, Subring.one_mem _, by simp⟩, hh⟩, rfl⟩

/-- [LT, proof of Theorem 7.21] If `L` is the star-closure of `D_n` and `h = ½ ∑ f i + v`, then
`L` is the line system of `D_n + ℤ h`. -/
theorem eq_latticeLines_dPlusLattice (hf : Orthonormal ℂ f) (hfv : ∀ i, inner ℂ (f i) v = 0)
    (hv : inner ℂ v v = ((8 - Fintype.card ι : ℝ) / 4 : ℝ)) (hn : Fintype.card ι ≤ 8)
    {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L)
    (hL : L = starClosure L (dLines f 2 ∪ {ℂ ∙ dPlusVector f v})) :
    L = latticeLines (dPlusLattice f v) := by
  have hh : inner ℂ (dPlusVector f v) (dPlusVector f v) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfv, hv]; push_cast; ring
  have hΛ := isIntegralLattice_dPlusLattice hf hfv hh
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfv hv
  refine eq_of_eq_starClosure hL hLs (isStarClosed_latticeLines hΛ) hseeds ?_
  exact latticeLines_dPlusLattice_subset hf hfv hv hn isStarClosed_starClosure
    (fun ℓ hℓ => subset_starClosure (Or.inl hℓ)) (subset_starClosure (Or.inr rfl))

end Generation

section TypeI

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] [Fintype ι] in
/-- Multiplying the vectors of the family by `k`-th roots of unity does not change
`D_n^{(k)}`. -/
theorem dLines_smul_eq {ε : ι → ℂ} {k : ℕ} (hk : 0 < k) (hε : ∀ i, ε i ^ k = 1) :
    dLines (fun i => ε i • f i) k = dLines f k := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i h => by have := hε i; rw [h, zero_pow hk.ne'] at this; simp at this
  ext ℓ
  constructor
  · rintro ⟨a, b, hab, η, hη, rfl⟩
    refine ⟨a, b, hab, η * ε b / ε a, by rw [div_pow, mul_pow, hη, hε, hε, one_mul, div_one], ?_⟩
    rw [show ε a • f a - η • ε b • f b = ε a • (f a - (η * ε b / ε a) • f b) by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp [hε0 a]]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hε0 a)) _
  · rintro ⟨a, b, hab, η, hη, rfl⟩
    refine ⟨a, b, hab, η * ε a / ε b, by rw [div_pow, mul_pow, hη, hε, hε, one_mul, div_one], ?_⟩
    rw [show ε a • f a - (η * ε a / ε b) • ε b • f b = ε a • (f a - η • f b) by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp [hε0 b]]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hε0 a)) _).symm

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem orthonormal_smul_family (hf : Orthonormal ℂ f) {ε : ι → ℂ}
    (hε : ∀ i, starRingEnd ℂ (ε i) * ε i = 1) : Orthonormal ℂ fun i => ε i • f i := by
  classical
  rw [orthonormal_iff_ite] at hf ⊢
  intro i j
  rw [inner_smul_left, inner_smul_right, hf i j]
  by_cases h : i = j
  · subst h; simp [← mul_assoc, hε]
  · simp [h]

/-- [LT, proof of Theorem 7.21, case `k = n`] Let `L` be the star-closure of `D_n^{(2)}(f)` and
a root `x` with coordinates `α h = ± a`, `|a|² = 1/4`. Then `n ≤ 8`, and after changing the
signs of the `f h`, `L` is the line system of `D_n + ℤ (½ ∑ f h + w)` for a vector `w`
orthogonal to `f` with `|w|² = 2 - n/4`. -/
theorem eq_latticeLines_dPlus_of_coords (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hLs : IsStarClosed L) {x : V} (hx : inner ℂ x x = (2 : ℂ))
    (hL : L = starClosure L (dLines f 2 ∪ {ℂ ∙ x})) {a : ℂ} (ha : ‖a‖ ^ 2 = 1 / 4)
    (hα : ∀ h, inner ℂ (f h) x = a ∨ inner ℂ (f h) x = -a) :
    Fintype.card ι ≤ 8 ∧ ∃ ε : ι → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∃ w : V,
      (∀ i, inner ℂ (ε i • f i) w = 0) ∧
      inner ℂ w w = ((8 - Fintype.card ι : ℝ) / 4 : ℝ) ∧
      L = latticeLines (dPlusLattice (fun i => ε i • f i) w) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  -- The signs.
  have hε : ∀ h, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ inner ℂ (f h) x = e * a := fun h => by
    rcases hα h with h' | h'
    · exact ⟨1, Or.inl rfl, by rw [h', one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h', neg_one_mul]⟩
  choose ε hεpm hεa using hε
  have hεε : ∀ i, starRingEnd ℂ (ε i) * ε i = 1 := fun i => by
    rcases hεpm i with h | h <;> simp [h]
  set f' := fun i => ε i • f i
  have hf' : Orthonormal ℂ f' := orthonormal_smul_family hf hεε
  have hD : dLines f' 2 = dLines f 2 :=
    dLines_smul_eq (by norm_num) fun i => by rcases hεpm i with h | h <;> simp [h]
  -- The rescaled root `x' = (2a)⁻¹ x` has all coordinates `½`.
  set x' := (2 * a)⁻¹ • x
  have hcoord : ∀ i, inner ℂ (f' i) x' = 1 / 2 := fun i => by
    simp only [f', x', inner_smul_left, inner_smul_right, hεa]
    rcases hεpm i with h | h <;> simp [h] <;> field_simp
  have h2a : ‖(2 * a)⁻¹‖ = 1 := by
    rw [norm_inv, norm_mul]
    have : ‖a‖ = 1 / 2 := by
      have := norm_nonneg a; nlinarith
    rw [this]; norm_num
  have hx' : ‖x'‖ ^ 2 = 2 := by
    rw [norm_smul, mul_pow, h2a, one_pow, one_mul, norm_sq_of_inner_self_eq_two hx]
  obtain ⟨horth, hnorm⟩ := norm_sq_eq_sum_add hf' x'
  set w := x' - ∑ j, inner ℂ (f' j) x' • f' j
  have hsum : ∑ i, ‖inner ℂ (f' i) x'‖ ^ 2 = Fintype.card ι / 4 := by
    simp only [hcoord, norm_div, norm_one]; simp; ring
  rw [hx', hsum] at hnorm
  have hw2 : ‖w‖ ^ 2 = (8 - Fintype.card ι) / 4 := by linarith
  refine ⟨?_, ε, hεpm, w, horth, ?_, ?_⟩
  · have := sq_nonneg ‖w‖
    have : (Fintype.card ι : ℝ) ≤ 8 := by linarith
    exact_mod_cast this
  · rw [show inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, hw2]
  · have hxeq : x' = dPlusVector f' w := by
      simp only [dPlusVector, w, hcoord]; abel
    have hspan : (ℂ ∙ x) = ℂ ∙ dPlusVector f' w := by
      rw [← hxeq]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero
        (mul_ne_zero two_ne_zero ha0))) x).symm
    have hcard : Fintype.card ι ≤ 8 := by
      have := sq_nonneg ‖w‖
      have : (Fintype.card ι : ℝ) ≤ 8 := by linarith
      exact_mod_cast this
    refine eq_latticeLines_dPlusLattice hf' horth ?_ hcard hLs ?_
    · rw [show inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, hw2]
    · rw [hD, ← hspan]; exact hL

end TypeI

end ComplexReflectionGroup
