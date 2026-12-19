/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd
public import Ulthiel.ComplexReflectionGroup.Classification.AGenerators
public import Ulthiel.ComplexReflectionGroup.Classification.RankTwoGenerators
public import Ulthiel.ComplexReflectionGroup.Classification.MonomialGenerators

/-!
# Matrix models of the classes of Shephard and Todd

For every class `c` of the list of Shephard and Todd and every dimension `n` fitting `c`, the
set `stMats c n` of unitary `n × n` matrices generates a group of class `c` on `ℂⁿ`
(`isOfClass_stMats`). The matrices are collected from the generator theorems of the single
classes.

The matrices are the `:unitary` models of the Julia package ReflectionGroups.jl, and they give the
complex groups in the list of finite quaternionic reflection groups
(`SymplecticReflectionGroup.complexModel`). The sources of the generators are given in the files
of the single classes.
-/

@[expose] public section

open Module UnitaryGroup

namespace ComplexReflectionGroup

/-- A set of `d × d` matrices as a set of `n × n` matrices, empty unless `d = n`. -/
noncomputable def matsTo {d : ℕ} (n : ℕ) (M : Set (Matrix (Fin d) (Fin d) ℂ)) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  if h : d = n then Matrix.reindex (finCongr h) (finCongr h) '' M else ∅

theorem matsTo_self {n : ℕ} (M : Set (Matrix (Fin n) (Fin n) ℂ)) : matsTo n M = M := by
  simp [matsTo]

theorem matsTo_sub_two (F : (d : ℕ) → Set (Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)) (j : ℕ) :
    matsTo (j + 2) (F (j + 2 - 2)) = F j :=
  matsTo_self (F j)

/-- The reflection matrices of the roots `aRoots m` of `A_{m+1}`. -/
noncomputable def aMats (m : ℕ) : Set (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :=
  (fun a => reflMat a (-1)) '' aRoots m

/-- Generating matrices of the primitive groups of rank at least `3`, in dimension `n`. -/
noncomputable def primMats (n : ℕ) : PrimType → Set (Matrix (Fin n) (Fin n) ℂ)
  | .A => matsTo n (aMats (n - 2))
  | .E6 => matsTo n ((fun a => reflMat a (-1)) '' e6Roots)
  | .E7 => matsTo n ((fun a => reflMat a (-1)) '' e7Roots)
  | .E8 => matsTo n ((fun a => reflMat a (-1)) '' e8Roots)
  | .K5 => matsTo n ((fun a => reflMat a (-1)) '' k5Roots)
  | .K6 => matsTo n ((fun a => reflMat a (-1)) '' k6Roots)
  | .J34 => matsTo n ((fun a => reflMat a (-1)) '' j34Roots)
  | .F4 => matsTo n ((fun a => reflMat a (-1)) '' f4Roots)
  | .N4 => matsTo n ((fun a => reflMat a (-1)) '' n4Roots)
  | .O4 => matsTo n ((fun a => reflMat a (-1)) '' o4Roots)
  | .H3 => matsTo n ((fun a => reflMat a (-1)) '' h3Roots)
  | .J35 => matsTo n ((fun a => reflMat a (-1)) '' j35Roots)
  | .H4 => matsTo n ((fun a => reflMat a (-1)) '' h4Roots)
  | .L3 => matsTo n ((fun a => reflMat a omega) '' l3Roots)
  | .M3 => matsTo n ((fun a => reflMat a omega) '' m3Roots ∪
      {reflMat (WithLp.toLp 2 ![1, -1, 0]) (-1)})
  | .L4 => matsTo n ((fun a => reflMat a omega) '' l4Roots)

/-- **Generating matrices of the classes of Shephard and Todd** in dimension `n`: monomial
matrices for `G(m, 1, 1)` and `G(m, p, n)`, `rk2Mats` for `G₄, …, G₂₂`, and reflection matrices
of root systems for the primitive groups of rank at least `3`. -/
noncomputable def stMats : STClass → (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℂ)
  | .cyclic m, n => matsTo n {monoMat (dT (0 : Fin 1) (zetaC m)) 1}
  | .monomial m p _, n => matsTo n (monoGens m p (n - 2))
  | .rankTwo k, n => matsTo n (rk2Mats k)
  | .prim t, n => primMats n t

theorem finrank_euc (n : ℕ) : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp

/-- **The matrix models**: for every class `c` of the list and every fitting dimension `n`, the
matrices `stMats c n` generate a group of class `c` on `ℂⁿ`. -/
theorem isOfClass_stMats {c : STClass} (hc : c.Valid) {n : ℕ} (hf : c.Fits n) :
    IsOfClass (Subgroup.closure {g | eucMatrix g ∈ stMats c n}) c := by
  cases c with
  | cyclic m =>
    change n = 1 at hf
    subst hf
    refine ⟨stdBasis 1, ?_⟩
    rw [monomialGroup_one_eq_closure hc]
    simp only [stMats, matsTo_self, Set.mem_singleton_iff]
  | monomial m p n' =>
    change n = n' at hf
    subst hf
    obtain ⟨hm, hpm, hn, -, -⟩ := hc
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    refine ⟨stdBasis (j + 2), ?_⟩
    rw [monomialGroup_eq_closure (by omega) hpm]
    simp only [stMats]
    rw [matsTo_sub_two (monoGens m p) j]
  | rankTwo k =>
    change n = 2 at hf
    subst hf
    refine ⟨finrank_euc 2, stdVec 2 0, stdVec 2 1, norm_stdVec2 0, norm_stdVec2 1, inner_stdVec2,
      ?_⟩
    rw [stGroup_eq_closure_rk2Mats hc.1 hc.2]
    simp only [stMats, matsTo_self]
  | prim t =>
    obtain ⟨hd, hA⟩ := hf
    refine ⟨?_, fun h => by rw [finrank_euc]; exact hA h⟩
    cases t
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by have := hA rfl; omega⟩
      simp only [stMats, primMats]
      rw [matsTo_sub_two aMats j]
      exact isPrimGroup_a j
    all_goals
      first
      | (obtain rfl := hd _ rfl; simp only [stMats, primMats, matsTo_self])
    · exact isPrimGroup_e6
    · exact isPrimGroup_e7
    · exact isPrimGroup_e8
    · exact isPrimGroup_k5
    · exact isPrimGroup_k6
    · exact isPrimGroup_j34
    · exact isPrimGroup_f4
    · exact isPrimGroup_n4
    · exact isPrimGroup_o4
    · exact isPrimGroup_h3
    · exact isPrimGroup_j35
    · exact isPrimGroup_h4
    · exact isPrimGroup_l3
    · exact isPrimGroup_m3
    · exact isPrimGroup_l4

end ComplexReflectionGroup
