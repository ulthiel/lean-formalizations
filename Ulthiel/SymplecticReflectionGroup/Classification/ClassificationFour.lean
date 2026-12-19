/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.WittingExistence

/-!
# Primitive symplectic reflection groups in dimension four

Let `G` be a symplectic reflection group on `V`, `dim_ℂ V = 4`, acting primitively on `V` as a
complex space. Then in a suitable quaternionic frame `G` is one of the six model groups
`O₁`, `O₂` (`OrderThree.wGroup`), `O₃` (`OrderThree.o3Model`), `P₁`, `P₂`, `P₃`
(`OrderThree.pModel` for `D₅`, `A₅`, `S₅`), and all six are primitive symplectic reflection
groups (`OrderThree.classification_four`).

This is the case of rank two of [Coh80, Theorem 4.2], and it settles the groups of rank two that
are primitive over `ℂ` in the classification (`SymplecticReflectionGroup.classification_complete`).
Cohen reads these groups off a list of the finite primitive linear groups in four variables
[Coh80, Proposition 4.1]. The proof here uses instead the axis map `ℍ² → ℝ⁵` (`AxisMap`) and the
classification of line systems of Lehrer and Taylor [LT], with a separate argument for the groups
without reflections of order two (`O₁`, `O₂`); the arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module Equiv UnitaryGroup QuaternionicStructure Submodule
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

namespace OrderThree

open Witting

/-- The vectors `vₖ = eₖ/√2 + β (1, …, 1)`, `β = (2√3 - √2)/10`, with inner products
`(vₖ, vₗ) = (1 + δₖₗ)/2`. -/
noncomputable def a5Vec : Fin 5 → Fin 5 → ℝ := fun k m =>
  (if k = m then Real.sqrt 2 / 2 else 0) + (2 * Real.sqrt 3 - Real.sqrt 2) / 10

theorem dot_a5Vec (k l : Fin 5) : dot (a5Vec k) (a5Vec l) = if k = l then 1 else 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot, a5Vec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hkl : k = l
  · subst hkl; simp only [ite_true]; push_cast; ring_nf; simp only [h2, h3]; ring
  · simp only [hkl, ite_false]; push_cast; ring_nf; simp only [h2, h3]; ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

/-- Quaternionic frames exist in dimension four. -/
theorem exists_isQFrame (hV : finrank ℂ V = 4) : ∃ a f : V, IsQFrame J a f := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨a, ha⟩ := exists_norm_eq V zero_le_one
  set E := span ℂ (Set.range ![a, J a])
  have hE : finrank ℂ E ≤ 2 := by
    have := finrank_range_le_card (R := ℂ) (b := ![a, J a])
    rwa [Fintype.card_fin] at this
  have hEo : Eᗮ ≠ ⊥ := fun h0 => by
    have := E.finrank_add_finrank_orthogonal
    rw [h0, finrank_bot] at this
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEo
  set f := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hf : f ∈ Eᗮ := Eᗮ.smul_mem _ hw
  refine ⟨a, f, ha, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · exact Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range.mpr ⟨0, rfl⟩)) hf
  · exact Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range.mpr ⟨1, rfl⟩)) hf

omit [FiniteDimensional ℂ V] in
/-- A group with the description `IsPModel` is the model group `pModel`. -/
theorem IsQFrame.eq_pModel {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    {T : Subgroup (Perm (Fin 5))} (hM : IsPModel J a f G T) : G = pModel h hV T := by
  ext g
  constructor
  · intro hg
    obtain ⟨σ, hσ, ε, hε, hd, e⟩ := (hM g (hGJ g hg)).mp hg
    exact ⟨hGJ g hg, σ, hσ, ε, hε, hd, e⟩
  · rintro ⟨hgJ, σ, hσ, ε, hε, hd, e⟩
    exact (hM g hgJ).mpr ⟨σ, hσ, ε, hε, hd, e⟩

/-- A group with axes `A₅` is the model group `o3Model`. -/
theorem IsQFrame.eq_o3Model {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hA : axisSet J a f G = a5Set v) : G = o3Model h hV hv := by
  ext g
  constructor
  · intro hg
    exact (mem_o3Model h hV hv (hGJ g hg)).mpr ((h.mem_iff_pmat hV hv hGJ hA (hGJ g hg)).mp hg)
  · intro hg
    exact (h.mem_iff_pmat hV hv hGJ hA hg.1).mpr hg.2

/-- **Primitive symplectic reflection groups in dimension four** ([Coh80, Theorem 4.2], rank two,
with a different proof). Let `G` be a symplectic reflection group on `V`, `dim_ℂ V = 4`, acting
primitively on `V` as a complex space. Then in a suitable quaternionic frame `(a, f)`, `G` is one
of `O₁`, `O₂`, `O₃`, `P₃`, `P₂`, `P₁`. -/
theorem classification_four {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsSymplecticReflectionGroup J G)
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : finrank ℂ V = 4) :
    ∃ a f : V, ∃ h : IsQFrame J a f,
      G = wGroup J a f o1Set ∨ G = wGroup J a f o2Set ∨ G = o3Model h hV dot_a5Vec ∨
        G = pModel h hV ⊤ ∨ G = pModel h hV (alternatingGroup (Fin 5)) ∨
        G = pModel h hV dihedral5 := by
  have := hG.1
  have hGJ := hG.2.1
  obtain ⟨a₀, f₀, h₀⟩ := exists_isQFrame (J := J) hV
  obtain ⟨a, f, h, hc⟩ := h₀.axes_and_orders hV hprim hGJ dot_a5Vec
  rcases hc with ⟨-, hall⟩ | ⟨hY, -⟩ | ⟨hA, -⟩
  · -- only reflections of order three
    obtain ⟨p, hpG, hp⟩ : ∃ p ∈ G, IsSymplecticReflection (linMap p) := by
      by_contra hno
      push Not at hno
      have hbot : G = ⊥ := by
        rw [← hG.2.2, Subgroup.closure_eq_bot_iff]
        rintro g ⟨hgG, hg⟩
        exact absurd hg (hno g hgG)
      apply hprim
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
      obtain ⟨x, hx⟩ := _root_.exists_ne (0 : V)
      refine isImprimitive_of_map_eq (span ℂ {x}) (by simpa using hx) (fun htop => ?_) ?_
      · have := finrank_span_singleton (K := ℂ) hx
        rw [htop, finrank_top] at this
        omega
      · intro g hg
        rw [SetLike.mem_coe, hbot, Subgroup.mem_bot] at hg
        rw [hg]
        exact Submodule.map_id _
    obtain ⟨b, ζ, hq, hζ⟩ := hall p hpG hp
    obtain ⟨a', f', h', e⟩ := eq_wGroup hG hprim hV hpG hq hζ hall
    exact ⟨a', f', h', by tauto⟩
  · obtain ⟨a', f', h', e⟩ := h.pGroups hV hprim hGJ hG.2.2 hY
    refine ⟨a', f', h', ?_⟩
    rcases e with ⟨-, hM⟩ | ⟨-, hM⟩ | ⟨-, hM⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h'.eq_pModel hV hGJ hM))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h'.eq_pModel hV hGJ hM)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h'.eq_pModel hV hGJ hM)))))
  · exact ⟨a, f, h, Or.inr (Or.inr (Or.inl (h.eq_o3Model hV dot_a5Vec hGJ hA)))⟩

/-- **The six groups exist.** In every quaternionic frame, `O₁`, `O₂`, `O₃`, `P₁`, `P₂`, `P₃` are
primitive symplectic reflection groups. -/
theorem models_four {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGM : G = wGroup J a f o1Set ∨ G = wGroup J a f o2Set ∨ G = o3Model h hV dot_a5Vec ∨
      G = pModel h hV ⊤ ∨ G = pModel h hV (alternatingGroup (Fin 5)) ∨
      G = pModel h hV dihedral5) :
    IsSymplecticReflectionGroup J G ∧
      Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  rcases hGM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.wGroup_spec hV (Or.inl rfl)
  · exact h.wGroup_spec hV (Or.inr rfl)
  · exact o3Model_spec h hV dot_a5Vec
  · obtain ⟨G', hG', hp, hM⟩ := exists_pModel h hV (T := ⊤) (Or.inl rfl)
    rw [← h.eq_pModel hV (fun g hg => hG'.2.1 g hg) hM]
    exact ⟨hG', hp⟩
  · obtain ⟨G', hG', hp, hM⟩ := exists_pModel h hV (T := alternatingGroup (Fin 5))
      (Or.inr (Or.inl rfl))
    rw [← h.eq_pModel hV (fun g hg => hG'.2.1 g hg) hM]
    exact ⟨hG', hp⟩
  · obtain ⟨G', hG', hp, hM⟩ := exists_pModel h hV (T := dihedral5) (Or.inr (Or.inr rfl))
    rw [← h.eq_pModel hV (fun g hg => hG'.2.1 g hg) hM]
    exact ⟨hG', hp⟩

end OrderThree

end SymplecticReflectionGroup
