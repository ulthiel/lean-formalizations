/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.TernaryGenerators

/-!
# Generating reflections of the symmetric group `W(A_n)`

The symmetric group `S_{n+1}` acts on `ℂⁿ` as the reflection group of the line system
`A_n = D^{(1)}(b)` of a simplex `b₀, …, b_n`. In the standard basis `e₀, …, e_{n-1}` of `ℂⁿ` take
`b_i = e_i - c 𝟙` for `i < n` and `b_n = 𝟙 / √(n+1)`, where `𝟙 = (1, …, 1)` and
`c = 1/(n + 1 - √(n+1))`. This is the image of the standard basis of `ℂ^{n+1}` under the
orthogonal projection onto `𝟙^⊥` followed by the Householder reflection that maps `𝟙` to a
multiple of the last basis vector (as in the PR for OSCAR). The simple roots `b_i - b_{i+1}` are
`e_i - e_{i+1}` for `i < n - 1` and a multiple of `(1, …, 1, 2 - √(n+1))`.

The roots give the matrix models of `MatrixModels`.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Submodule UnitaryGroup Equiv

namespace ComplexReflectionGroup

section Simplex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → V}

/-- A star-closed set containing the line of `b i - b j` is invariant under the transposition of
`i` and `j` acting on the lines `b a - b c`. -/
theorem IsSimplex.span_swap_mem (hb : IsSimplex b) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) {i j : ι} (hij : i ≠ j) (hN₀ : ℂ ∙ (b i - b j) ∈ N) {a c : ι}
    (hac : ℂ ∙ (b a - b c) ∈ N) : ℂ ∙ (b (swap i j a) - b (swap i j c)) ∈ N := by
  have := hN _ hN₀ _ hac
  rwa [span_map_eq, map_sub, hb.lineReflection_apply hij, hb.lineReflection_apply hij] at this

/-- [LT, §7.5] `A_n` is the star-closure of the lines of its simple roots `b k - b (k+1)`. -/
theorem IsSimplex.dLines_subset_of_simple {n : ℕ} {b : Fin (n + 2) → V} (hb : IsSimplex b)
    {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hA : ∀ k : Fin (n + 1), ℂ ∙ (b k.castSucc - b k.succ) ∈ N) : dLines b 1 ⊆ N := by
  let M : Submonoid (Perm (Fin (n + 2))) :=
    { carrier := {σ | ∀ a c : Fin (n + 2), ℂ ∙ (b a - b c) ∈ N → ℂ ∙ (b (σ a) - b (σ c)) ∈ N}
      mul_mem' := fun hσ hτ a c h => hσ _ _ (hτ a c h)
      one_mem' := fun a c h => h }
  have hM : M = ⊤ := by
    rw [eq_top_iff, ← Perm.mclosure_swap_castSucc_succ, Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩ a c h
    exact hb.span_swap_mem hN (Fin.castSucc_lt_succ (i := k)).ne (hA k) h
  rintro _ ⟨h, j, hhj, ζ, hζ, rfl⟩
  rw [pow_one] at hζ
  subst hζ
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_apply_apply (Fin.castSucc_lt_succ (i := (0 : Fin (n + 1)))).ne hhj
  have := (hM ▸ Submonoid.mem_top σ : σ ∈ M) _ _ (hA 0)
  rwa [hσ0, hσ1, ← one_smul ℂ (b j)] at this

end Simplex

section Models

variable (m : ℕ)

/-- `√(m + 3)`. -/
noncomputable def rtA : ℂ := ((√((m : ℝ) + 3) : ℝ) : ℂ)

theorem rtA_sq : rtA m ^ 2 = m + 3 := by
  rw [rtA, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring

theorem rtA_ne_zero : rtA m ≠ 0 := by
  rw [rtA, Complex.ofReal_ne_zero]; positivity

theorem rtA_sub_one_ne_zero : rtA m - 1 ≠ 0 := by
  intro h
  have := rtA_sq m
  rw [sub_eq_zero.mp h] at this
  have h' : ((m : ℂ) + 2) = 0 := by linear_combination -this
  exact_mod_cast (by positivity : (0 : ℝ) < m + 2).ne' (by exact_mod_cast h')

/-- `𝟙 = (1, …, 1)`. -/
noncomputable abbrev onesA : EuclideanSpace ℂ (Fin (m + 2)) := WithLp.toLp 2 fun _ => 1

/-- The simplex `b_i = e_i - c 𝟙` (`i < m + 2`), `b_{m+2} = 𝟙 / √(m+3)`, with
`c = 1/(m + 3 - √(m+3))`. -/
noncomputable def aSimplex : Fin (m + 3) → EuclideanSpace ℂ (Fin (m + 2)) :=
  Fin.lastCases ((rtA m)⁻¹ • onesA m)
    fun i => stdVec (m + 2) i - (1 / (rtA m ^ 2 - rtA m)) • onesA m

/-- The roots `e_i - e_{i+1}` and `(1, …, 1, 2 - √(m+3))` of `A_{m+2}`. -/
noncomputable def aRoots : Set (EuclideanSpace ℂ (Fin (m + 2))) :=
  Set.range (fun i : Fin (m + 1) => stdVec (m + 2) i.castSucc - stdVec (m + 2) i.succ) ∪
    {WithLp.toLp 2 fun k => if k = Fin.last (m + 1) then 2 - rtA m else 1}

theorem conj_rtA : starRingEnd ℂ (rtA m) = rtA m := Complex.conj_ofReal _

theorem inner_onesA_onesA : inner ℂ (onesA m) (onesA m) = rtA m ^ 2 - 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_one, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, rtA_sq]
  push_cast; ring

theorem inner_stdVec_onesA (i : Fin (m + 2)) : inner ℂ (stdVec (m + 2) i) (onesA m) = 1 := by
  simp [EuclideanSpace.inner_single_left]

theorem inner_onesA_stdVec (i : Fin (m + 2)) : inner ℂ (onesA m) (stdVec (m + 2) i) = 1 := by
  simp [EuclideanSpace.inner_single_right]

theorem isSimplex_aSimplex : IsSimplex (aSimplex m) := by
  have h2 := rtA_sq m
  have h0 := rtA_ne_zero m
  have h1 := rtA_sub_one_ne_zero m
  have hd : rtA m ^ 2 - rtA m ≠ 0 := by
    rw [show rtA m ^ 2 - rtA m = rtA m * (rtA m - 1) by ring]; exact mul_ne_zero h0 h1
  intro i j
  rw [Fintype.card_fin, show ((m + 3 : ℕ) : ℂ) = rtA m ^ 2 by rw [h2]; push_cast; ring]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [aSimplex, Fin.lastCases_last, inner_smul_left, inner_smul_right,
        inner_onesA_onesA, map_inv₀, conj_rtA, ite_true]
      field_simp
    | cast j =>
      simp only [aSimplex, Fin.lastCases_last, Fin.lastCases_castSucc, inner_smul_left,
        inner_smul_right, inner_sub_right, inner_onesA_onesA, inner_onesA_stdVec, map_inv₀,
        conj_rtA, (Fin.castSucc_lt_last j).ne', ite_false]
      field_simp
      ring
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [aSimplex, Fin.lastCases_last, Fin.lastCases_castSucc, inner_smul_left,
        inner_smul_right, inner_sub_left, inner_onesA_onesA, inner_stdVec_onesA,
        conj_rtA, (Fin.castSucc_lt_last i).ne, ite_false, map_div₀, map_one, map_sub, map_pow]
      field_simp
      ring
    | cast j =>
      simp only [aSimplex, Fin.lastCases_castSucc, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_sub_right, inner_onesA_onesA, inner_stdVec_onesA,
        inner_onesA_stdVec, inner_stdVec_stdVec, map_div₀, map_one, map_sub, map_pow, conj_rtA,
        Fin.castSucc_inj]
      field_simp
      split_ifs <;> ring

theorem aSimplex_castSucc (j : Fin (m + 2)) :
    aSimplex m j.castSucc = stdVec (m + 2) j - (1 / (rtA m ^ 2 - rtA m)) • onesA m := by
  rw [aSimplex, Fin.lastCases_castSucc]

theorem aSimplex_last : aSimplex m (Fin.last (m + 2)) = (rtA m)⁻¹ • onesA m := by
  rw [aSimplex, Fin.lastCases_last]

/-- The last simple root `b_{m+1} - b_{m+2}` is a multiple of `(1, …, 1, 2 - √(m+3))`. -/
theorem aRoot_last : (WithLp.toLp 2 fun k => if k = Fin.last (m + 1) then 2 - rtA m else 1 :
    EuclideanSpace ℂ (Fin (m + 2))) =
      (1 - rtA m) • (aSimplex m (Fin.last (m + 1)).castSucc - aSimplex m (Fin.last (m + 2))) := by
  have h0 := rtA_ne_zero m
  have h1 := rtA_sub_one_ne_zero m
  have hd : rtA m ^ 2 - rtA m ≠ 0 := by
    rw [show rtA m ^ 2 - rtA m = rtA m * (rtA m - 1) by ring]; exact mul_ne_zero h0 h1
  rw [aSimplex_castSucc, aSimplex_last]
  ext k
  by_cases hk : k = Fin.last (m + 1)
  · subst hk; simp; field_simp; ring
  · simp [hk]; field_simp; ring

theorem isPrimGroup_a :
    IsPrimGroup (Subgroup.closure {g | eucMatrix g ∈ (fun a => reflMat a (-1)) '' aRoots m}) .A := by
  set b := aSimplex m
  have hb := isSimplex_aSimplex m
  have h0 := rtA_ne_zero m
  have h1 : 1 - rtA m ≠ 0 := fun h => rtA_sub_one_ne_zero m (by linear_combination -h)
  have hcs : ∀ i : Fin (m + 1), stdVec (m + 2) i.castSucc - stdVec (m + 2) i.succ =
      b i.castSucc.castSucc - b i.castSucc.succ := fun i => by
    rw [Fin.succ_castSucc]; simp only [b, aSimplex_castSucc]; abel
  set S := (fun a => ℂ ∙ a) '' aRoots m
  have hlast : ℂ ∙ (WithLp.toLp 2 fun k => if k = Fin.last (m + 1) then 2 - rtA m else 1 :
      EuclideanSpace ℂ (Fin (m + 2))) = ℂ ∙ (b (Fin.last (m + 1)).castSucc - b (Fin.last (m + 2))) := by
    rw [aRoot_last]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h1) _
  have hSL : S ⊆ dLines b 1 := by
    rintro _ ⟨a, ⟨i, rfl⟩ | rfl, rfl⟩
    · exact ⟨i.castSucc.castSucc, i.castSucc.succ, (Fin.castSucc_lt_succ (i := i.castSucc)).ne, 1,
        one_pow 1, by show ℂ ∙ _ = ℂ ∙ _; rw [one_smul, ← hcs]⟩
    · exact ⟨(Fin.last (m + 1)).castSucc, Fin.last (m + 2), (Fin.castSucc_lt_last _).ne, 1,
        one_pow 1, by show ℂ ∙ _ = ℂ ∙ _; rw [one_smul, ← hlast]⟩
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
    have hone : onesA m ∈ Submodule.span ℂ (Set.range b) := by
      have := Submodule.smul_mem _ (rtA m) (Submodule.subset_span ⟨Fin.last (m + 2), rfl⟩ :
        b (Fin.last (m + 2)) ∈ Submodule.span ℂ (Set.range b))
      rwa [show b (Fin.last (m + 2)) = _ from aSimplex_last m, smul_smul, mul_inv_cancel₀ h0,
        one_smul] at this
    refine span_stdVec_le fun i => ?_
    have := Submodule.add_mem _ (Submodule.subset_span ⟨i.castSucc, rfl⟩ :
      b i.castSucc ∈ Submodule.span ℂ (Set.range b))
      (Submodule.smul_mem _ (1 / (rtA m ^ 2 - rtA m)) hone)
    rwa [show b i.castSucc = _ from aSimplex_castSucc m i, sub_add_cancel] at this
  refine ⟨m + 2, by omega, b, hb, hspan, ?_⟩
  rw [closure_reflMat]
  refine (lineReflectionGroup_eq_of_subset hb.isStarClosed_dLines hSL ?_).symm
  refine hb.dLines_subset_of_simple isStarClosed_starClosure fun k => ?_
  induction k using Fin.lastCases with
  | last => exact hlast ▸ subset_starClosure ⟨_, Or.inr rfl, rfl⟩
  | cast i => exact hcs i ▸ subset_starClosure ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩

end Models

end ComplexReflectionGroup
