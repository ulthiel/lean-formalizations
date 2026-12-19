/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyFour

/-!
# The thirteen primitive groups of Cohen's classification are pairwise non-conjugate

`IsCohenPrimitive J G` says that `G` is one of the thirteen groups of [Coh80, Table II] in some
frame. `IsCohenPrimitiveOf J G t` records which one, by a type `t : CohenPrimType`. Conjugation
by a unitary map commuting with `J` preserves the type (`CohenPrimType.eq_of_conj`): the dimension
separates the ranks, and within a rank the separations of `CohenConjugacy` and
`CohenConjugacyFour` apply.

This is the part of the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`) for the groups primitive over `ℂ`. The
arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A spanning frame of `k` vectors forces `dim_ℂ V = 2k`. -/
theorem IsSpanningFrame.finrank_eq {k : ℕ} {f : Fin k → V} (hf : IsSpanningFrame J f) :
    finrank ℂ V = 2 * k := by
  have hframe : J.IsFrame f := ⟨orthonormal_frameVec hf.1, top_le_span_of_fproj hf.2⟩
  rw [finrank_eq_card_basis hframe.basis.toBasis, Fintype.card_sum, Fintype.card_fin]; omega

/-- The types of the thirteen groups of [Coh80, Table II]: `four i` for `O₁, O₂, O₃, P₁, P₂, P₃`
(`dim_ℂ V = 4`), `six i` for `Q, R`, `eight i` for `S₁, S₂, S₃, T`, and `ten` for `U`. -/
inductive CohenPrimType
  | four (i : Fin 6)
  | six (i : Fin 2)
  | eight (i : Fin 4)
  | ten
  deriving DecidableEq

/-- The root sets of `Q, R`. -/
noncomputable def sixSets : Fin 2 → Set (Fin 3 → ℍ) := ![qSet, rSet]

/-- The root sets of `S₁, S₂, S₃, T`. -/
noncomputable def eightSets : Fin 4 → Set (Fin 4 → ℍ) := ![sSet, s2Set, s3Set, tSet]

/-- `G` is the group of type `t` of [Coh80, Table II] in some frame. -/
def IsCohenPrimitiveOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    CohenPrimType → Prop
  | .four i => ∃ (hV : finrank ℂ V = 4) (a f : V) (h : OrderThree.IsQFrame J a f),
      G = OrderThree.cohenFour h hV i
  | .six i => ∃ f : Fin 3 → V, IsSpanningFrame J f ∧ G = reflClosure J (fcomb J f '' sixSets i)
  | .eight i => ∃ f : Fin 4 → V, IsSpanningFrame J f ∧
      G = reflClosure J (fcomb J f '' eightSets i)
  | .ten => ∃ f : Fin 5 → V, IsSpanningFrame J f ∧ G = reflClosure J (fcomb J f '' uSet)

/-- The dimension `dim_ℂ V` of the group of type `t`. -/
def CohenPrimType.dim : CohenPrimType → ℕ
  | .four _ => 4
  | .six _ => 6
  | .eight _ => 8
  | .ten => 10

theorem IsCohenPrimitiveOf.finrank_eq {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : CohenPrimType}
    (hG : IsCohenPrimitiveOf J G t) : finrank ℂ V = t.dim := by
  cases t with
  | four i => obtain ⟨hV, -⟩ := hG; exact hV
  | six i => obtain ⟨f, hf, -⟩ := hG; exact hf.finrank_eq
  | eight i => obtain ⟨f, hf, -⟩ := hG; exact hf.finrank_eq
  | ten => obtain ⟨f, hf, -⟩ := hG; exact hf.finrank_eq

/-- `IsCohenPrimitive` lists the groups of all thirteen types. -/
theorem isCohenPrimitive_iff {G : Subgroup (V ≃ₗᵢ[ℂ] V)} :
    IsCohenPrimitive J G ↔ ∃ t, IsCohenPrimitiveOf J G t := by
  constructor
  · rintro (⟨hV, a, f, h, e | e | e | e | e | e⟩ | ⟨-, ⟨f, hf, e | e⟩ | ⟨f, hf, e | e | e | e⟩ |
      ⟨f, hf, e⟩⟩)
    · exact ⟨.four 0, hV, a, f, h, e⟩
    · exact ⟨.four 1, hV, a, f, h, e⟩
    · exact ⟨.four 2, hV, a, f, h, e⟩
    · exact ⟨.four 3, hV, a, f, h, e⟩
    · exact ⟨.four 4, hV, a, f, h, e⟩
    · exact ⟨.four 5, hV, a, f, h, e⟩
    · exact ⟨.six 0, f, hf, e⟩
    · exact ⟨.six 1, f, hf, e⟩
    · exact ⟨.eight 0, f, hf, e⟩
    · exact ⟨.eight 1, f, hf, e⟩
    · exact ⟨.eight 2, f, hf, e⟩
    · exact ⟨.eight 3, f, hf, e⟩
    · exact ⟨.ten, f, hf, e⟩
  · rintro ⟨t, hG⟩
    have hd := hG.finrank_eq
    cases t with
    | four i =>
      obtain ⟨hV, a, f, h, rfl⟩ := hG
      left
      refine ⟨hV, a, f, h, ?_⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | six i =>
      obtain ⟨f, hf, rfl⟩ := hG
      refine Or.inr ⟨by simp [CohenPrimType.dim] at hd; omega, Or.inl ⟨f, hf, ?_⟩⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    | eight i =>
      obtain ⟨f, hf, rfl⟩ := hG
      refine Or.inr ⟨by simp [CohenPrimType.dim] at hd; omega, Or.inr (Or.inl ⟨f, hf, ?_⟩)⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    | ten =>
      obtain ⟨f, hf, rfl⟩ := hG
      exact Or.inr ⟨by simp [CohenPrimType.dim] at hd; omega, Or.inr (Or.inr ⟨f, hf, rfl⟩)⟩

/-- **The thirteen primitive groups are pairwise non-conjugate** ([Coh80, Table II]). If `G` has
type `t`, `G'` has type `t'`, and `wGw⁻¹ = G'` for a unitary `w` commuting with `J`, then
`t = t'`. -/
theorem CohenPrimType.eq_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {t t' : CohenPrimType}
    (hG : IsCohenPrimitiveOf J G t) (hG' : IsCohenPrimitiveOf J G' t') {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ y, J (w y) = w (J y)) (e : G.map (MulAut.conj w).toMonoidHom = G') : t = t' := by
  have hd := hG.finrank_eq.symm.trans hG'.finrank_eq
  cases t <;> cases t' <;> simp only [CohenPrimType.dim] at hd <;> try omega
  case four.four i j =>
    obtain ⟨hV, a, f, h, hGe⟩ := hG
    obtain ⟨hV', a', f', h', hGe'⟩ := hG'
    rw [hGe, hGe'] at e
    rw [h.cohenFour_not_conj h' hV e]
  case six.six i j =>
    obtain ⟨f, hf, hGe⟩ := hG
    obtain ⟨f', hf', hGe'⟩ := hG'
    rw [hGe, hGe'] at e
    have hV : 4 < finrank ℂ V := by rw [hf.finrank_eq]; norm_num
    have hn := qSet_not_conj_rSet hf hf' hV hwJ
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd e hn.1
    · exact absurd e hn.2
    · rfl
  case eight.eight i j =>
    obtain ⟨f, hf, hGe⟩ := hG
    obtain ⟨f', hf', hGe'⟩ := hG'
    rw [hGe, hGe'] at e
    have hV : 4 < finrank ℂ V := by rw [hf.finrank_eq]; norm_num
    have ht1 := tSet_not_conj hf hf' hV hwJ (Or.inl rfl)
    have ht2 := tSet_not_conj hf hf' hV hwJ (Or.inr (Or.inl rfl))
    have ht3 := tSet_not_conj hf hf' hV hwJ (Or.inr (Or.inr rfl))
    have hs2 := sSet_not_conj hf hf' (w := w) (Or.inl rfl)
    have hs3 := sSet_not_conj hf hf' (w := w) (Or.inr rfl)
    have h23 := s2Set_not_conj_s3Set hf hf' (w := w)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd e hs2.1
    · exact absurd e hs3.1
    · exact absurd e ht1.2
    · exact absurd e hs2.2
    · rfl
    · exact absurd e h23.1
    · exact absurd e ht2.2
    · exact absurd e hs3.2
    · exact absurd e h23.2
    · rfl
    · exact absurd e ht3.2
    · exact absurd e ht1.1
    · exact absurd e ht2.1
    · exact absurd e ht3.1
    · rfl
  case ten.ten => rfl

end SymplecticReflectionGroup
