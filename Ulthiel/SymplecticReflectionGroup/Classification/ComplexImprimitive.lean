/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Imprimitive
public import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Primitive symplectic reflection groups with imprimitive complexification

Let `G` be a symplectically irreducible symplectic reflection group for a quaternionic structure
`J` on `V`, which is proper, so that `G` acts irreducibly on `V` as a complex space
[Coh80, Proposition 1.2 (i)], and primitive over the quaternions: no system of imprimitivity of
`G` consists of `J`-stable subspaces. Suppose that `G` acts imprimitively on `V` as a complex
space. This file collects the properties of a system of imprimitivity `𝒲` of `G` over `ℂ` used in
[Coh80, §3]:

* `G` permutes `𝒲` transitively, and the members of `𝒲` are pairwise orthogonal;
* every member `W` of `𝒲` is isotropic for the symplectic form, `⟪J x, y⟫ = 0` for `x, y ∈ W`
  [Coh80, Proposition 1.2 (iii)];
* every member of `𝒲` has dimension at most `2` [Coh80, Lemma 3.4 (i)];
* no sum of a nonempty proper subset of `𝒲` is `J`-stable.

The last statement is the assertion that Cohen uses repeatedly in the proof of
[Coh80, Theorem 3.6]: a minimal nonempty subset of `𝒲` with `J`-stable sum is a block of the
permutation action of `G` on `𝒲`. Here the translates of such a minimal subset give a system of
`J`-stable subspaces, so no hypothesis on the permutation action is needed.

From these properties the file derives the first part of [Coh80, Theorem 3.6]: a system of
imprimitivity with the least number of members is `{W, J W}` (`exists_eq_pair`), and `V` has rank
two (`finrank_le_four`). This serves the case of primitive groups with imprimitive
complexification in the classification
(`SymplecticReflectionGroup.classification_complexImprimitive`). For systems of lines, Cohen's case
analysis has a gap; our own block argument replaces it (`not_isSwapped`).

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace Pointwise

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- In a modular, compactly generated lattice, the suprema of two disjoint subsets of an
independent set are disjoint. -/
theorem disjoint_sSup_sSup {α : Type*} [CompleteLattice α] [IsModularLattice α]
    [IsCompactlyGenerated α] {s A B : Set α} (hs : sSupIndep s) (hA : A ⊆ s) (hB : B ⊆ s)
    (hAB : Disjoint A B) : Disjoint (sSup A) (sSup B) := by
  have key : ∀ C ⊆ s, sSup C = ⨆ i ∈ {i : s | (i : α) ∈ C}, (i : α) := fun C hC =>
    le_antisymm (sSup_le fun a ha => le_iSup₂_of_le (⟨a, hC ha⟩ : s) ha le_rfl)
      (iSup₂_le fun i hi => le_sSup hi)
  rw [key A hA, key B hB]
  exact ((sSupIndep_iff s).mp hs).disjoint_biSup_biSup
    (Set.disjoint_left.mpr fun i hiA hiB => Set.disjoint_left.mp hAB hiA hiB)

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}

/-- An irreducible group acts transitively on a system of imprimitivity. -/
theorem exists_map_eq_of_isIrreducible (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) : ∃ g ∈ G, W.map (linMap g) = W' := by
  by_contra! hne
  set O := {U | ∃ g ∈ G, W.map (linMap g) = U}
  have hO : O ⊆ 𝒲 \ {W'} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hW, hne g hg⟩
  have hWO : W ≤ sSup O := le_sSup ⟨1, G.one_mem, ComplexReflectionGroup.map_linMap_one W⟩
  have hinv : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), (sSup O).map f ≤ sSup O := by
    rintro _ ⟨h, hh, rfl⟩
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [← Submodule.map_le_iff_le_comap, ← map_linMap_mul]
    exact le_sSup ⟨h * g, G.mul_mem hh hg, rfl⟩
  rcases hirr (sSup O) hinv with h | h
  · exact h𝒲.bot_notMem (le_bot_iff.mp (h ▸ hWO) ▸ hW)
  · have hdis : Disjoint W' ⊤ := h ▸ (h𝒲.sSupIndep hW').mono_right (sSup_le_sSup hO)
    exact h𝒲.bot_notMem (disjoint_top.mp hdis ▸ hW')

/-- The permutation of a finite system of imprimitivity induced by an element of `G`. -/
noncomputable def systemPerm (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) : 𝒲 ≃ 𝒲 where
  toFun U := ⟨(U : Submodule ℂ V).map (linMap g), ComplexReflectionGroup.map_mem_of_mem h𝒲 hg U.2⟩
  invFun U := ⟨(U : Submodule ℂ V).map (linMap g⁻¹),
    ComplexReflectionGroup.map_mem_of_mem h𝒲 (G.inv_mem hg) U.2⟩
  left_inv U := Subtype.ext (by
    change (((U : Submodule ℂ V).map (linMap g)).map (linMap g⁻¹)) = U
    rw [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one])
  right_inv U := Subtype.ext (by
    change (((U : Submodule ℂ V).map (linMap g⁻¹)).map (linMap g)) = U
    rw [← map_linMap_mul, mul_inv_cancel, ComplexReflectionGroup.map_linMap_one])

@[simp] theorem systemPerm_apply (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) (U : 𝒲) :
    (systemPerm h𝒲 hg U : Submodule ℂ V) = (U : Submodule ℂ V).map (linMap g) := rfl

/-- The translate `g 𝒮` of a set `𝒮` of subspaces. -/
def translates (𝒮 : Set (Submodule ℂ V)) (g : V ≃ₗᵢ[ℂ] V) : Set (Submodule ℂ V) :=
  (fun U => U.map (linMap g)) '' 𝒮

theorem map_linMap_injective (g : V ≃ₗᵢ[ℂ] V) :
    Function.Injective fun U : Submodule ℂ V => U.map (linMap g) := by
  intro U U' h
  have h' := congrArg (fun X : Submodule ℂ V => X.map (linMap g⁻¹)) h
  simpa only [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one] using h'

theorem translates_subset (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {𝒮 : Set (Submodule ℂ V)} (h𝒮 : 𝒮 ⊆ 𝒲) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) :
    translates 𝒮 g ⊆ 𝒲 := by
  rintro _ ⟨U, hU, rfl⟩
  exact ComplexReflectionGroup.map_mem_of_mem h𝒲 hg (h𝒮 hU)

theorem sSup_translates (𝒮 : Set (Submodule ℂ V)) (g : V ≃ₗᵢ[ℂ] V) :
    sSup (translates 𝒮 g) = (sSup 𝒮).map (linMap g) := by
  rw [translates, sSup_image, (Submodule.gc_map_comap _).l_sSup]

@[simp] theorem translates_one (𝒮 : Set (Submodule ℂ V)) : translates 𝒮 1 = 𝒮 := by
  simp [translates]

theorem translates_mul (𝒮 : Set (Submodule ℂ V)) (g h : V ≃ₗᵢ[ℂ] V) :
    translates 𝒮 (g * h) = (fun U => U.map (linMap g)) '' translates 𝒮 h := by
  simp only [translates, Set.image_image, map_linMap_mul]

theorem ncard_translates (𝒮 : Set (Submodule ℂ V)) (g : V ≃ₗᵢ[ℂ] V) :
    (translates 𝒮 g).ncard = 𝒮.ncard :=
  Set.ncard_image_of_injective _ (map_linMap_injective g)

/-- **Block systems.** Let `𝒮` be a nonempty proper subset of a system of imprimitivity `𝒲` of an
irreducible group `G` such that any two translates `g 𝒮`, `h 𝒮` with `g, h ∈ G` coincide or are
disjoint. Then the sums of the translates of `𝒮` form a system of imprimitivity. -/
theorem isSystemOfImprimitivity_translates
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {𝒮 : Set (Submodule ℂ V)} (h𝒮 : 𝒮 ⊆ 𝒲) (hne : 𝒮.Nonempty) (hproper : 𝒮 ≠ 𝒲)
    (hdich : ∀ g ∈ G, ∀ h ∈ G, translates 𝒮 g = translates 𝒮 h ∨
      Disjoint (translates 𝒮 g) (translates 𝒮 h)) :
    IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
      {X | ∃ g ∈ G, sSup (translates 𝒮 g) = X} := by
  obtain ⟨W₀, hW₀⟩ := hne
  have hcover : ∀ W ∈ 𝒲, ∃ g ∈ G, W ∈ translates 𝒮 g := fun W hW => by
    obtain ⟨g, hg, hgW⟩ := exists_map_eq_of_isIrreducible hirr h𝒲 (h𝒮 hW₀) hW
    exact ⟨g, hg, W₀, hW₀, hgW⟩
  have hbot : ∀ g ∈ G, sSup (translates 𝒮 g) ≠ ⊥ := fun g hg h => by
    have hle : W₀.map (linMap g) ≤ sSup (translates 𝒮 g) := le_sSup ⟨W₀, hW₀, rfl⟩
    exact h𝒲.bot_notMem (le_bot_iff.mp (h ▸ hle) ▸ translates_subset h𝒲 h𝒮 hg ⟨W₀, hW₀, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hW𝒮⟩ := Set.exists_of_ssubset (lt_of_le_of_ne h𝒮 hproper)
    obtain ⟨g, hg, hWg⟩ := hcover W hW
    have hne' : translates 𝒮 g ≠ translates 𝒮 1 := fun h => by
      rw [h, translates_one] at hWg
      exact hW𝒮 hWg
    have hdis := (hdich g hg 1 G.one_mem).resolve_left hne'
    refine ⟨sSup (translates 𝒮 1), ⟨1, G.one_mem, rfl⟩, sSup (translates 𝒮 g), ⟨g, hg, rfl⟩,
      fun h => ?_⟩
    have := disjoint_sSup_sSup h𝒲.sSupIndep (translates_subset h𝒲 h𝒮 hg)
      (translates_subset h𝒲 h𝒮 G.one_mem) hdis
    rw [← h, disjoint_self] at this
    exact hbot 1 G.one_mem this
  · rintro ⟨g, hg, h⟩
    exact hbot g hg h
  · rintro _ ⟨g, hg, rfl⟩
    have hle : sSup ({X | ∃ g ∈ G, sSup (translates 𝒮 g) = X} \ {sSup (translates 𝒮 g)}) ≤
        sSup (𝒲 \ translates 𝒮 g) := by
      refine sSup_le ?_
      rintro _ ⟨⟨h, hh, rfl⟩, hY⟩
      rcases hdich g hg h hh with e | e
      · exact absurd (by rw [e]; rfl) hY
      · exact sSup_le_sSup fun U hU =>
          ⟨translates_subset h𝒲 h𝒮 hh hU, fun hU' => Set.disjoint_left.mp e hU' hU⟩
    exact (disjoint_sSup_sSup h𝒲.sSupIndep (translates_subset h𝒲 h𝒮 hg) Set.sdiff_subset
      Set.disjoint_sdiff_right).mono_right hle
  · refine eq_top_iff.mpr (h𝒲.sSup_eq_top ▸ sSup_le fun W hW => ?_)
    obtain ⟨g, hg, hWg⟩ := hcover W hW
    exact (le_sSup hWg).trans (le_sSup ⟨g, hg, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact ⟨f * g, G.mul_mem hf hg, by rw [sSup_translates, sSup_translates, map_linMap_mul]⟩

/-- A block system with blocks of at least two members has fewer members than `𝒲`. -/
theorem ncard_translates_lt [FiniteDimensional ℂ V]
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {𝒮 : Set (Submodule ℂ V)} (h𝒮 : 𝒮 ⊆ 𝒲) (h2 : 𝒮.Nontrivial)
    (hdich : ∀ g ∈ G, ∀ h ∈ G, translates 𝒮 g = translates 𝒮 h ∨
      Disjoint (translates 𝒮 g) (translates 𝒮 h)) :
    {X | ∃ g ∈ G, sSup (translates 𝒮 g) = X}.ncard < 𝒲.ncard := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  obtain ⟨W₀, hW₀, W₁, hW₁, hne⟩ := h2
  let f : Submodule ℂ V → Submodule ℂ V := fun W =>
    if h : ∃ g ∈ G, W ∈ translates 𝒮 g then sSup (translates 𝒮 h.choose) else ⊥
  have hf : ∀ g ∈ G, ∀ W ∈ translates 𝒮 g, f W = sSup (translates 𝒮 g) := by
    intro g hg W hW
    have h : ∃ g ∈ G, W ∈ translates 𝒮 g := ⟨g, hg, hW⟩
    simp only [f, h, ↓reduceDIte]
    rcases hdich _ h.choose_spec.1 g hg with e | e
    · rw [e]
    · exact absurd hW (Set.disjoint_left.mp e h.choose_spec.2)
  have hsub : {X | ∃ g ∈ G, sSup (translates 𝒮 g) = X} ⊆ f '' 𝒲 := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨W₀.map (linMap g), translates_subset h𝒲 h𝒮 hg ⟨W₀, hW₀, rfl⟩,
      hf g hg _ ⟨W₀, hW₀, rfl⟩⟩
  have h1 : ∀ W ∈ 𝒮, W ∈ translates 𝒮 1 := fun W hW => by rwa [translates_one]
  have hni : ¬ Set.InjOn f 𝒲 := fun hinj => hne (hinj (h𝒮 hW₀) (h𝒮 hW₁)
    (by rw [hf 1 G.one_mem W₀ (h1 W₀ hW₀), hf 1 G.one_mem W₁ (h1 W₁ hW₁)]))
  calc _ ≤ (f '' 𝒲).ncard := Set.ncard_le_ncard hsub (hfin.image f)
    _ < 𝒲.ncard := lt_of_le_of_ne (Set.ncard_image_le hfin)
        (fun h => hni (Set.injOn_of_ncard_image_eq h hfin))

/-- The permutation representation of `G` on a system of imprimitivity. -/
noncomputable def toPerm (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) :
    G →* Equiv.Perm 𝒲 where
  toFun g := systemPerm h𝒲 g.2
  map_one' := Equiv.ext fun _ => Subtype.ext (ComplexReflectionGroup.map_linMap_one _)
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext (map_linMap_mul _ _ _)

@[simp] theorem toPerm_apply (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (g : G) (U : 𝒲) :
    ((toPerm h𝒲 g U : 𝒲) : Submodule ℂ V) = (U : Submodule ℂ V).map (linMap g) := rfl

/-- **Primitivity of the permutation action.** If `𝒲` has the least number of members among the
systems of imprimitivity of an irreducible group `G`, then `G` permutes `𝒲` primitively: a
nontrivial block would give a system with fewer members. -/
theorem isPreprimitive_toPerm_range [FiniteDimensional ℂ V] (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard) :
    MulAction.IsPreprimitive (toPerm h𝒲).range 𝒲 := by
  classical
  have hpre : MulAction.IsPretransitive (toPerm h𝒲).range 𝒲 := ⟨fun U U' => by
    obtain ⟨g, hg, hgU⟩ := exists_map_eq_of_isIrreducible hirr h𝒲 U.2 U'.2
    exact ⟨⟨toPerm h𝒲 ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩, Subtype.ext hgU⟩⟩
  refine { hpre with isTrivialBlock_of_isBlock := fun {B} hB => ?_ }
  by_contra hnt
  simp only [MulAction.IsTrivialBlock, not_or, Set.not_subsingleton_iff] at hnt
  obtain ⟨hns, hnu⟩ := hnt
  set 𝒮 : Set (Submodule ℂ V) := Subtype.val '' B
  let σ : ∀ g ∈ G, (toPerm h𝒲).range := fun g hg => ⟨toPerm h𝒲 ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩
  have htr : ∀ g (hg : g ∈ G), translates 𝒮 g = Subtype.val '' (σ g hg • B) := by
    intro g hg
    ext X
    constructor
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨σ g hg • U, Set.smul_mem_smul_set hU, rfl⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨U.val, ⟨U, hU, rfl⟩, rfl⟩
  have hdich : ∀ g ∈ G, ∀ h ∈ G, translates 𝒮 g = translates 𝒮 h ∨
      Disjoint (translates 𝒮 g) (translates 𝒮 h) := by
    intro g hg h hh
    rw [htr g hg, htr h hh]
    by_cases e : σ g hg • B = σ h hh • B
    · left; rw [e]
    · right; exact (Set.disjoint_image_iff Subtype.val_injective).mpr (hB e)
  have h𝒮 : 𝒮 ⊆ 𝒲 := by rintro _ ⟨U, -, rfl⟩; exact U.2
  have hproper : 𝒮 ≠ 𝒲 := by
    intro h
    refine hnu (Set.eq_univ_of_forall fun U => ?_)
    have hU : U.val ∈ 𝒮 := by rw [h]; exact U.2
    obtain ⟨U', hU', e⟩ := hU
    rwa [← Subtype.ext e]
  have h2 : 𝒮.Nontrivial := hns.image Subtype.val_injective
  exact absurd (hmin _ (isSystemOfImprimitivity_translates hirr h𝒲 h𝒮 h2.nonempty hproper hdich))
    (not_le.mpr (ncard_translates_lt h𝒲 h𝒮 h2 hdich))

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A vector of a member `U₀` of a system of imprimitivity which lies in the sum of other members
vanishes. -/
theorem eq_zero_of_mem_sum (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    [Fintype 𝒲] (U₀ : 𝒲) (s : Finset 𝒲) (hs : U₀ ∉ s) {x : V} (hx : x ∈ (U₀ : Submodule ℂ V))
    (y : 𝒲 → V) (hy : ∀ U : 𝒲, y U ∈ (U : Submodule ℂ V)) (hxy : x = ∑ U ∈ s, y U) : x = 0 := by
  have hmem : x ∈ sSup (𝒲 \ {(U₀ : Submodule ℂ V)}) := by
    rw [hxy]
    refine Submodule.sum_mem _ fun (U : 𝒲) (hU : U ∈ s) => ?_
    have hne' : (U : Submodule ℂ V) ∉ ({(U₀ : Submodule ℂ V)} : Set (Submodule ℂ V)) := by
      intro h
      have : U = U₀ := Subtype.ext h
      exact hs (this ▸ hU)
    exact le_sSup (show (U : Submodule ℂ V) ∈ 𝒲 \ {(U₀ : Submodule ℂ V)} from ⟨U.2, hne'⟩)
      (hy U)
  exact (Submodule.disjoint_def.mp (h𝒲.sSupIndep U₀.2)) x hx hmem

/-- **The members of a system of imprimitivity of an irreducible unitary group are pairwise
orthogonal** [Coh80, Proposition 1.2 (ii)]. -/
theorem isOrtho_of_isIrreducible (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) (hne : W ≠ W') : W ⟂ W' := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  let S : End ℂ V := ∑ U : 𝒲, ((U : Submodule ℂ V).starProjection : End ℂ V)
  have hS : ∀ x, S x = ∑ U : 𝒲, (U : Submodule ℂ V).starProjection x := fun x => by
    simp [S]
  have hcomm : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute S f := by
    rintro _ ⟨g, hg, rfl⟩
    ext x
    change S (g x) = g (S x)
    rw [hS, hS, map_sum, ← Equiv.sum_comp (systemPerm h𝒲 hg)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [systemPerm_apply, starProjection_map_linMap]
    simp [LinearIsometryEquiv.coe_inv]
  have : Nontrivial V := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    exact ⟨⟨y, 0, hy0⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr hcomm
  have hsplit : ∀ U₀ : 𝒲, ∀ x ∈ (U₀ : Submodule ℂ V),
      (c - 1) • x = ∑ U ∈ Finset.univ.erase U₀, (U : Submodule ℂ V).starProjection x := by
    intro U₀ x hx
    have := hc x
    rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ U₀),
      Submodule.starProjection_eq_self_iff.mpr hx] at this
    rw [sub_smul, one_smul, ← this]
    abel
  set U₀ : 𝒲 := ⟨W, hW⟩
  set U₁ : 𝒲 := ⟨W', hW'⟩
  have hU₀₁ : U₁ ≠ U₀ := fun h => hne (congrArg Subtype.val h).symm
  have hc1 : c - 1 = 0 := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    have := eq_zero_of_mem_sum h𝒲 U₀ (Finset.univ.erase U₀) (Finset.notMem_erase _ _)
      (Submodule.smul_mem _ (c - 1) hy) (fun U => (U : Submodule ℂ V).starProjection y)
      (fun U => Submodule.starProjection_apply_mem _ y) (hsplit U₀ y hy)
    exact (smul_eq_zero.mp this).resolve_right hy0
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx x' hx'
  have hP : (W' : Submodule ℂ V).starProjection x = 0 := by
    have h0 := hsplit U₀ x hx
    rw [hc1, zero_smul] at h0
    have hU₁mem : U₁ ∈ Finset.univ.erase U₀ := Finset.mem_erase.mpr ⟨hU₀₁, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hU₁mem] at h0
    refine eq_zero_of_mem_sum h𝒲 U₁ ((Finset.univ.erase U₀).erase U₁) (Finset.notMem_erase _ _)
      (Submodule.starProjection_apply_mem _ x)
      (fun U => -(U : Submodule ℂ V).starProjection x)
      (fun U => Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ x)) ?_
    rw [Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0.symm
  have := Submodule.starProjection_inner_eq_zero (K := W') x x' hx'
  rw [hP, sub_zero] at this
  exact this

/-- **The members of a system of imprimitivity have dimension at most `2`**
[Coh80, Lemma 3.4 (i)]. A symplectic reflection `r` moving `W` fixes a subspace of codimension
`2` pointwise, which meets `W` trivially. -/
theorem finrank_le_two (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {W : Submodule ℂ V} (hW : W ∈ 𝒲) : finrank ℂ W ≤ 2 := by
  obtain ⟨W', hW', hne⟩ := h𝒲.nontrivial.exists_ne W
  obtain ⟨g, hg, hgW⟩ := exists_map_eq_of_isIrreducible hirr h𝒲 hW hW'
  obtain ⟨r, hrG, hr, hrW⟩ : ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧
      W.map (linMap r) ≠ W := by
    by_contra! hall
    exact hne (hgW ▸ map_eq_of_forall_isSymplecticReflection hG W hall g hg)
  have hdis : Disjoint W (W.map (linMap r)) :=
    h𝒲.sSupIndep.pairwiseDisjoint hW (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW) hrW.symm
  set K := LinearMap.ker (1 - linMap r)
  have hK : finrank ℂ K + 2 = finrank ℂ V := by
    have := LinearMap.finrank_range_add_finrank_ker (1 - linMap r)
    have h1 : finrank ℂ (LinearMap.range (1 - linMap r)) = 2 := hr.2
    change finrank ℂ (LinearMap.ker (1 - linMap r)) + 2 = finrank ℂ V
    omega
  have hWK : W ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxW, hxK⟩
    have hrx : r x = x := by
      have := LinearMap.mem_ker.mp hxK
      rw [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, sub_eq_zero] at this
      exact this.symm
    have : x ∈ W.map (linMap r) := ⟨x, hxW, by rw [linMap_apply, hrx]⟩
    exact (Submodule.disjoint_def.mp hdis) x hxW this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
  rw [hWK, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (W ⊔ K)
  omega

omit [FiniteDimensional ℂ V] in
/-- The image of a `J`-stable subspace under a transformation commuting with `J` is `J`-stable. -/
theorem isStable_map {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) {X : Submodule ℂ V}
    (hX : J.IsStable X) : J.IsStable (X.map (linMap g)) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨J y, hX y hy, by rw [linMap_apply, linMap_apply, hg]⟩

/-- **The members of a system of imprimitivity are isotropic** [Coh80, Proposition 1.2 (iii)].
Let `G` act irreducibly on `V`, and let `𝒲` be a system of imprimitivity of `G` not all of whose
members are `J`-stable. Then `⟪J x, y⟫ = 0` for `x, y` in the same member of `𝒲`.

[Coh80] applies Schur's lemma to the bilinear form `∑_W ω(P_W x, P_W y)`. Equivalently, the
linear map `A = ∑_W P_W J P_W J` commutes with `G`, so `A = c`. For `x ∈ W` this gives
`P_W (J x) = -c J x`. If `c ≠ 0`, every member of `𝒲` is `J`-stable; hence `c = 0`. -/
theorem inner_map_eq_zero_of_mem (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W) {W : Submodule ℂ V} (hW : W ∈ 𝒲) {x y : V} (hx : x ∈ W)
    (hy : y ∈ W) : ⟪J x, y⟫_ℂ = 0 := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  let A : End ℂ V :=
    { toFun := fun v => ∑ U : 𝒲, (U : Submodule ℂ V).starProjection
        (J ((U : Submodule ℂ V).starProjection (J v)))
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum] }
  have hA : ∀ v, A v = ∑ U : 𝒲, (U : Submodule ℂ V).starProjection
      (J ((U : Submodule ℂ V).starProjection (J v))) := fun v => rfl
  have hcomm : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute A f := by
    rintro _ ⟨g, hg, rfl⟩
    ext v
    change A (g v) = g (A v)
    rw [hA, hA, map_sum, ← Equiv.sum_comp (systemPerm h𝒲 hg)]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [systemPerm_apply, starProjection_map_linMap, hGJ g hg,
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
  have : Nontrivial V := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    exact ⟨⟨z, 0, hz0⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr hcomm
  -- For `x ∈ U₀ ∈ 𝒲`: `P_{U₀} (J x) = -c • J x`.
  have key : ∀ U₀ ∈ 𝒲, ∀ x ∈ U₀, U₀.starProjection (J x) = -(c • J x) := by
    intro U₀ hU₀ x hx
    have h := hc (-J x)
    rw [hA, J.map_neg, J.map_map, neg_neg,
      Finset.sum_eq_single (⟨U₀, hU₀⟩ : 𝒲)] at h
    · rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
      rw [h, smul_neg]
    · intro U _ hU
      have hort := isOrtho_of_isIrreducible hirr h𝒲 hU₀ U.2
        (fun h => hU (Subtype.ext h.symm))
      rw [(starProjection_apply_eq_zero_iff _).mpr (hort hx), J.map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hc0 : c = 0
  · have hP := key W hW x hx
    rw [hc0, zero_smul, neg_zero, starProjection_apply_eq_zero_iff] at hP
    exact Submodule.inner_left_of_mem_orthogonal hy hP
  · refine absurd (fun U hU z hz => ?_) hJ
    have hP := key U hU z hz
    have : J z = -(c⁻¹ • U.starProjection (J z)) := by
      rw [hP, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]
    exact U.neg_mem (U.smul_mem _ (U.starProjection_apply_mem _))

/-- In a modular, compactly generated lattice, the supremum of the intersection of two subsets of
an independent set is the infimum of their suprema. -/
theorem sSup_inter_eq_inf {α : Type*} [CompleteLattice α] [IsModularLattice α]
    [IsCompactlyGenerated α] {s A B : Set α} (hs : sSupIndep s) (hA : A ⊆ s) (hB : B ⊆ s) :
    sSup (A ∩ B) = sSup A ⊓ sSup B := by
  refine le_antisymm (le_inf (sSup_le_sSup Set.inter_subset_left)
    (sSup_le_sSup Set.inter_subset_right)) ?_
  have hsplit : sSup A = sSup (A ∩ B) ⊔ sSup (A \ B) := by
    rw [← sSup_union, Set.inter_union_sdiff]
  rw [hsplit, sup_inf_assoc_of_le _ (sSup_le_sSup Set.inter_subset_right),
    (disjoint_sSup_sSup hs (Set.sdiff_subset.trans hA) hB Set.disjoint_sdiff_left).eq_bot,
    sup_bot_eq]

/-- **No proper partial sum of a system of imprimitivity is `J`-stable** [Coh80, proof of
Theorem 3.6]. Let `G` act irreducibly on `V` and commute with `J`, and suppose that no system of
imprimitivity of `G` consists of `J`-stable subspaces. Then for a system of imprimitivity `𝒲` and
a nonempty proper subset `𝒮` of `𝒲`, the sum of the members of `𝒮` is not `J`-stable.

For `𝒮` minimal, two translates `g 𝒮` and `h 𝒮` coincide or are disjoint, since the sum of
`g 𝒮 ∩ h 𝒮` is the intersection of two `J`-stable sums. The sums of the translates then form a
system of imprimitivity of `J`-stable subspaces. -/
theorem not_isStable_sSup (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    {𝒮 : Set (Submodule ℂ V)} (h𝒮 : 𝒮 ⊆ 𝒲) (hne : 𝒮.Nonempty) (hproper : 𝒮 ≠ 𝒲) :
    ¬ J.IsStable (sSup 𝒮) := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  suffices H : ∀ k, ∀ 𝒮 ⊆ 𝒲, 𝒮.Nonempty → 𝒮 ≠ 𝒲 → 𝒮.ncard = k → ¬ J.IsStable (sSup 𝒮) from
    H _ 𝒮 h𝒮 hne hproper rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro 𝒮 h𝒮 hne hproper hk hJ
  have htrJ : ∀ g ∈ G, J.IsStable (sSup (translates 𝒮 g)) := fun g hg =>
    sSup_translates 𝒮 g ▸ isStable_map (hGJ g hg) hJ
  have hdich : ∀ g ∈ G, translates 𝒮 g = 𝒮 ∨ Disjoint (translates 𝒮 g) 𝒮 := by
    intro g hg
    by_cases hC : (translates 𝒮 g ∩ 𝒮).Nonempty
    · left
      by_contra hneq
      have hsub : translates 𝒮 g ∩ 𝒮 ⊂ 𝒮 := by
        refine ⟨Set.inter_subset_right, fun h => hneq ?_⟩
        exact (Set.eq_of_subset_of_ncard_le (fun x hx => (h hx).1) (ncard_translates 𝒮 g).le
          (hfin.subset (translates_subset h𝒲 h𝒮 hg))).symm
      have hlt : (translates 𝒮 g ∩ 𝒮).ncard < k := hk ▸ Set.ncard_lt_ncard hsub (hfin.subset h𝒮)
      refine ih _ hlt _ (Set.inter_subset_right.trans h𝒮) hC ?_ rfl ?_
      · intro h
        exact hproper (le_antisymm h𝒮 (h ▸ Set.inter_subset_right))
      · rw [sSup_inter_eq_inf h𝒲.sSupIndep (translates_subset h𝒲 h𝒮 hg) h𝒮]
        exact fun x hx => ⟨htrJ g hg x hx.1, hJ x hx.2⟩
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hC)
  have hdich2 : ∀ g ∈ G, ∀ h ∈ G, translates 𝒮 g = translates 𝒮 h ∨
      Disjoint (translates 𝒮 g) (translates 𝒮 h) := by
    intro g hg h hh
    have e : translates 𝒮 h = (fun U => U.map (linMap g)) '' translates 𝒮 (g⁻¹ * h) := by
      rw [← translates_mul, mul_inv_cancel_left]
    rcases hdich _ (G.mul_mem (G.inv_mem hg) hh) with h1 | h1
    · left; rw [e, h1]; rfl
    · right; rw [e, show translates 𝒮 g = (fun U => U.map (linMap g)) '' 𝒮 from rfl]
      exact (Set.disjoint_image_iff (map_linMap_injective g)).mpr h1.symm
  exact hprim _ (isSystemOfImprimitivity_translates hirr h𝒲 h𝒮 hne hproper hdich2)
    (by rintro _ ⟨g, hg, rfl⟩; exact htrJ g hg)

/-- **Systems permuted by `J`.** Under the hypotheses of `not_isStable_sSup`, if `J` maps a member
`W` of `𝒲` onto a member of `𝒲`, then `𝒲 = {W, J W}`. Indeed `W ⊕ J W` is `J`-stable, and `W`
itself is not. -/
theorem eq_pair_of_mapSubmodule_mem (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    {W : Submodule ℂ V} (hW : W ∈ 𝒲) (hJW : J.mapSubmodule W ∈ 𝒲) :
    𝒲 = {W, J.mapSubmodule W} := by
  have hsub : ({W, J.mapSubmodule W} : Set (Submodule ℂ V)) ⊆ 𝒲 := by
    rintro _ (rfl | rfl) <;> assumption
  by_contra hne
  refine not_isStable_sSup hirr hGJ h𝒲 hprim hsub ⟨W, Or.inl rfl⟩ (Ne.symm hne) ?_
  rw [sSup_pair]
  exact J.isStable_sup W

/-! ### Systems of planes -/

/-- For a system of imprimitivity of an irreducible unitary group, every vector is the sum of its
orthogonal projections onto the members. -/
theorem sum_starProjection (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) [Fintype 𝒲] (y : V) :
    ∑ U : 𝒲, (U : Submodule ℂ V).starProjection y = y := by
  have hort : OrthogonalFamily ℂ (fun U : 𝒲 => (U : Submodule ℂ V))
      fun U => (U : Submodule ℂ V).subtypeₗᵢ :=
    orthogonalFamily_iff_pairwise.mpr fun U U' hne =>
      isOrtho_of_isIrreducible hirr h𝒲 U.2 U'.2 fun h => hne (Subtype.ext h)
  refine hort.sum_projection_of_mem_iSup y ?_
  have : (⨆ U : 𝒲, (U : Submodule ℂ V)) = ⊤ := by
    rw [← sSup_eq_iSup', h𝒲.sSup_eq_top]
  rw [this]
  exact Submodule.mem_top

/-- The projection onto a member of a vector of another member vanishes. -/
theorem starProjection_eq_zero_of_mem (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {U U' : Submodule ℂ V}
    (hU : U ∈ 𝒲) (hU' : U' ∈ 𝒲) (hne : U' ≠ U) {y : V} (hy : y ∈ U') :
    U.starProjection y = 0 :=
  (starProjection_apply_eq_zero_iff _).mpr (isOrtho_of_isIrreducible hirr h𝒲 hU' hU hne hy)

omit [FiniteDimensional ℂ V] in
/-- A unitary transformation fixing a subspace pointwise maps it onto itself. -/
theorem map_eq_of_forall_apply_eq {g : V ≃ₗᵢ[ℂ] V} {U : Submodule ℂ V} (h : ∀ y ∈ U, g y = y) :
    U.map (linMap g) = U := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [linMap_apply, h z hz]
    exact hz
  · intro hy
    exact ⟨y, hy, by rw [linMap_apply, h y hy]⟩

/-- **Reflections moving a plane** [Coh80, Lemma 3.4 (iii)]. Let `r` be a symplectic reflection
of `G` which maps a member `W₁` of dimension `2` of `𝒲` onto another member `W₂`. Then `r` maps
`W₂` onto `W₁` and fixes every other member of `𝒲` pointwise. Indeed `1 - r` is injective on `W₁`,
so its range, of dimension `2`, is `(1 - r) W₁ ⊆ W₁ ⊕ W₂`. -/
theorem apply_eq_of_map_ne (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {W₁ : Submodule ℂ V} (hW₁ : W₁ ∈ 𝒲) (hdim : finrank ℂ W₁ = 2)
    (hrW : W₁.map (linMap r) ≠ W₁) {W : Submodule ℂ V} (hW : W ∈ 𝒲) (hW1 : W ≠ W₁)
    (hW2 : W ≠ W₁.map (linMap r)) {y : V} (hy : y ∈ W) : r y = y := by
  set f : End ℂ V := 1 - linMap r
  have hW₂ : W₁.map (linMap r) ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW₁
  -- `f` is injective on `W₁`.
  have hinj : Function.Injective (f.domRestrict W₁) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hfx
    have hfx : x - r x = 0 := by
      simpa [f, LinearMap.domRestrict_apply] using hfx
    have hrx : r x = x := (sub_eq_zero.mp hfx).symm
    have hmem : x ∈ W₁.map (linMap r) := ⟨x, hx, by rw [linMap_apply, hrx]⟩
    have := (Submodule.disjoint_def.mp (h𝒲.sSupIndep.pairwiseDisjoint hW₁ hW₂ hrW.symm)) x hx hmem
    simp [this]
  have hrange : LinearMap.range f = W₁.map f := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨x, -, rfl⟩
      exact LinearMap.mem_range_self f x
    · rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hdim]
      exact hr.2.symm
  obtain ⟨x, hx, hxy⟩ : f y ∈ W₁.map f := hrange ▸ LinearMap.mem_range_self f y
  have hxy' : x - r x = y - r y := by simpa [f] using hxy
  have hrx : r x ∈ W₁.map (linMap r) := ⟨x, hx, rfl⟩
  have hP := congrArg W.starProjection hxy'
  rw [map_sub, map_sub, starProjection_eq_zero_of_mem hirr h𝒲 hW hW₁ hW1.symm hx,
    starProjection_eq_zero_of_mem hirr h𝒲 hW hW₂ hW2.symm hrx,
    Submodule.starProjection_eq_self_iff.mpr hy, sub_zero, eq_sub_iff_add_eq, zero_add] at hP
  by_cases hrWW : W.map (linMap r) = W
  · have hry : r y ∈ W := hrWW ▸ (⟨y, hy, rfl⟩ : r y ∈ W.map (linMap r))
    rw [Submodule.starProjection_eq_self_iff.mpr hry] at hP
    exact hP
  · have hry : r y ∈ W.map (linMap r) := ⟨y, hy, rfl⟩
    rw [starProjection_eq_zero_of_mem hirr h𝒲 hW
      (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW) hrWW hry] at hP
    rw [← hP, map_zero]

/-- Under the hypotheses of `apply_eq_of_map_ne`, `r` interchanges `W₁` and `r W₁`. -/
theorem map_map_eq_of_map_ne (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {W₁ : Submodule ℂ V} (hW₁ : W₁ ∈ 𝒲) (hdim : finrank ℂ W₁ = 2)
    (hrW : W₁.map (linMap r) ≠ W₁) : (W₁.map (linMap r)).map (linMap r) = W₁ := by
  -- The member `U = r⁻¹ W₁` is fixed pointwise unless `U ∈ {W₁, r W₁}`.
  set U := W₁.map (linMap r⁻¹)
  have hU : U ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 (G.inv_mem hrG) hW₁
  have hrU : U.map (linMap r) = W₁ := by
    rw [← map_linMap_mul, mul_inv_cancel, ComplexReflectionGroup.map_linMap_one]
  by_cases h1 : U = W₁
  · exact absurd (h1 ▸ hrU) hrW
  by_cases h2 : U = W₁.map (linMap r)
  · rw [← h2, hrU]
  · have := map_eq_of_forall_apply_eq fun y hy =>
      apply_eq_of_map_ne hirr h𝒲 hrG hr hW₁ hdim hrW hU h1 h2 hy
    exact absurd (this.symm.trans hrU) h1

/-- Under the hypotheses of `inner_map_eq_zero_of_mem`, `J` maps every member into its orthogonal
complement. -/
theorem starProjection_map_eq_zero (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W) {W : Submodule ℂ V} (hW : W ∈ 𝒲) {y : V} (hy : y ∈ W) :
    W.starProjection (J y) = 0 := by
  refine (starProjection_apply_eq_zero_iff _).mpr ?_
  intro u hu
  rw [← inner_conj_symm, inner_map_eq_zero_of_mem hirr hGJ h𝒲 hJ hW hy hu, map_zero]

/-- **The key identity for planes.** Let `r` be a symplectic reflection of `G` mapping a member
`W₁` of dimension `2` onto another member `U`. Then `P_{W₁} J P_U J x = -x` for `x ∈ W₁`.
Indeed `r` changes `J x` only in its component `v = P_U J x`, so `J (r x - x) = r v - v`. Applying
`J` and projecting onto `W₁` gives `x = -P_{W₁} J v`, because `P_{W₁} r J v = r P_U J v = 0`. -/
theorem starProjection_map_starProjection_map
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {W₁ : Submodule ℂ V} (hW₁ : W₁ ∈ 𝒲) (hdim : finrank ℂ W₁ = 2)
    (hrW : W₁.map (linMap r) ≠ W₁) {x : V} (hx : x ∈ W₁) :
    W₁.starProjection (J ((W₁.map (linMap r)).starProjection (J x))) = -x := by
  classical
  set U := W₁.map (linMap r) with hUdef
  have hU : U ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW₁
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  set v := U.starProjection (J x)
  have h1 : r (J x) - J x = r v - v := by
    conv_lhs => rw [← sum_starProjection hirr h𝒲 (J x)]
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨U, hU⟩]
    · rintro ⟨U', hU'⟩ - hne
      by_cases e : U' = W₁
      · subst e
        simp [starProjection_map_eq_zero hirr hGJ h𝒲 hJ hU' hx]
      · rw [apply_eq_of_map_ne hirr h𝒲 hrG hr hW₁ hdim hrW hU' e
          (fun h => hne (Subtype.ext h)) (starProjection_apply_mem _ _), sub_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : -(r x - x) = r (J v) - J v := by
    calc -(r x - x) = J (J (r x - x)) := (J.map_map _).symm
      _ = J (r (J x) - J x) := by
        rw [show J (r x - x) = J (r x) - J x from J.toLinearMap.map_sub _ _, hGJ r hrG]
      _ = J (r v - v) := by rw [h1]
      _ = r (J v) - J v := by
        rw [show J (r v - v) = J (r v) - J v from J.toLinearMap.map_sub _ _, hGJ r hrG]
  have e : U.map (linMap r) = W₁ := map_map_eq_of_map_ne hirr h𝒲 hrG hr hW₁ hdim hrW
  have h3 : W₁.starProjection (r (J v)) = 0 := by
    have : (U.map (linMap r)).starProjection (r (J v)) = 0 := by
      rw [starProjection_map_linMap, LinearIsometryEquiv.coe_inv,
        LinearIsometryEquiv.symm_apply_apply,
        starProjection_map_eq_zero hirr hGJ h𝒲 hJ hU (starProjection_apply_mem _ _), map_zero]
    have h3' : ∀ K : Submodule ℂ V, K = W₁ → K.starProjection (r (J v)) = 0 →
        W₁.starProjection (r (J v)) = 0 := by
      intro K hK h
      subst hK
      exact h
    exact h3' _ e this
  have h4 : W₁.starProjection (r x) = 0 :=
    starProjection_eq_zero_of_mem hirr h𝒲 hW₁ hU hrW ⟨x, hx, rfl⟩
  have := congrArg W₁.starProjection h2
  rw [map_neg, map_sub, map_sub, h3, h4, Submodule.starProjection_eq_self_iff.mpr hx] at this
  rw [← neg_eq_iff_eq_neg]
  simpa using this.symm

omit [FiniteDimensional ℂ V] in
/-- A symplectic reflection group permuting the members of a system of imprimitivity with at
least two members contains a symplectic reflection which moves a given member. -/
theorem exists_map_ne (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {W₁ W₂ : Submodule ℂ V} (hW₁ : W₁ ∈ 𝒲) (hW₂ : W₂ ∈ 𝒲) (hne : W₂ ≠ W₁) :
    ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ W₁.map (linMap r) ≠ W₁ := by
  by_contra h
  push Not at h
  obtain ⟨g, hg, hgW⟩ := exists_map_eq_of_isIrreducible hirr h𝒲 hW₁ hW₂
  exact hne (hgW.symm.trans (map_eq_of_forall_isSymplecticReflection hG W₁ h g hg))

/-- **Systems of planes have two members** [Coh80, Lemma 3.4 (iii)]. Let `G` be a symplectic
reflection group acting irreducibly on `V`, and let `𝒲` be a system of imprimitivity of `G`, not
all of whose members are `J`-stable, on which `G` acts primitively. If the members of `𝒲` have
dimension `2`, then `𝒲` has at most two members.

By `apply_eq_of_map_ne` and `map_map_eq_of_map_ne`, a symplectic reflection moving a member acts on
`𝒲` as a transposition. By Jordan's theorem `G` induces the full symmetric group on `𝒲`, so every
member `U ≠ W₁` is the image of `W₁` under a symplectic reflection of `G`. For `x ∈ W₁` the key
identity `starProjection_map_starProjection_map` and `J² = -1` give
`x = -∑_U P_{W₁} J P_U J x = (t - 1) x`, where `t` is the number of members. -/
theorem ncard_le_two_of_finrank_eq_two (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W) (hpre : MulAction.IsPreprimitive (toPerm h𝒲).range 𝒲)
    {W₁ : Submodule ℂ V} (hW₁ : W₁ ∈ 𝒲) (hdim : finrank ℂ W₁ = 2) : 𝒲.ncard ≤ 2 := by
  classical
  by_contra h3
  push Not at h3
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  have hcard : Fintype.card 𝒲 = 𝒲.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- A symplectic reflection `r` moving `W₁`.
  obtain ⟨W₂', hW₂', hne'⟩ : ∃ W ∈ 𝒲, W ≠ W₁ := by
    by_contra hall
    push Not at hall
    have : 𝒲 ⊆ {W₁} := fun W hW => hall W hW
    have := Set.ncard_le_ncard this (Set.finite_singleton _)
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨r, hrG, hr, hrW⟩ := exists_map_ne hG hirr h𝒲 hW₁ hW₂' hne'
  set W₂ := W₁.map (linMap r)
  have hW₂ : W₂ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW₁
  -- `r` acts on `𝒲` as a transposition, so `G` induces the full symmetric group.
  have hswap : toPerm h𝒲 ⟨r, hrG⟩ = Equiv.swap ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ := by
    ext ⟨U, hU⟩ : 2
    by_cases e1 : U = W₁
    · subst e1
      simp [W₂]
    by_cases e2 : U = W₂
    · subst e2
      rw [Equiv.swap_apply_right, toPerm_apply]
      exact map_map_eq_of_map_ne hirr h𝒲 hrG hr hW₁ hdim hrW
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => e1 (congrArg Subtype.val h))
        (fun h => e2 (congrArg Subtype.val h)), toPerm_apply]
      exact map_eq_of_forall_apply_eq fun y hy =>
        apply_eq_of_map_ne hirr h𝒲 hrG hr hW₁ hdim hrW hU e1 e2 hy
  have htop : (toPerm h𝒲).range = ⊤ :=
    Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hpre
      (Equiv.swap ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩)
      ⟨_, _, fun h => hrW (congrArg Subtype.val h).symm, rfl⟩ ⟨⟨r, hrG⟩, hswap⟩
  -- Every member `U ≠ W₁` is the image of `W₁` under a symplectic reflection.
  have hrefl : ∀ U ∈ 𝒲, U ≠ W₁ → ∃ r' ∈ G, IsSymplecticReflection (linMap r') ∧
      W₁.map (linMap r') = U := by
    intro U hU hUW
    obtain ⟨g, hg⟩ : Equiv.swap (⟨W₂, hW₂⟩ : 𝒲) ⟨U, hU⟩ ∈ (toPerm h𝒲).range :=
      htop ▸ Subgroup.mem_top _
    have hg1 : W₁.map (linMap g) = W₁ := by
      have := congrArg Subtype.val (DFunLike.congr_fun hg ⟨W₁, hW₁⟩)
      rwa [Equiv.swap_apply_of_ne_of_ne (fun h => hrW (congrArg Subtype.val h).symm)
        (fun h => hUW (congrArg Subtype.val h).symm), toPerm_apply] at this
    have hg2 : W₂.map (linMap g) = U := by
      have := congrArg Subtype.val (DFunLike.congr_fun hg ⟨W₂, hW₂⟩)
      rwa [Equiv.swap_apply_left, toPerm_apply] at this
    have hg1' : W₁.map (linMap (g : V ≃ₗᵢ[ℂ] V)⁻¹) = W₁ := by
      conv_lhs => rw [← hg1]
      rw [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one]
    refine ⟨g * r * (g : V ≃ₗᵢ[ℂ] V)⁻¹, G.mul_mem (G.mul_mem g.2 hrG) (G.inv_mem g.2),
      isSymplecticReflection_conj _ hr, ?_⟩
    rw [map_linMap_mul, hg1', map_linMap_mul, hg2]
  -- The contradiction.
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ W₁, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hdim)
  have hterm : ∀ U : 𝒲, U ≠ ⟨W₁, hW₁⟩ →
      W₁.starProjection (J ((U : Submodule ℂ V).starProjection (J x))) = -x := by
    rintro ⟨U, hU⟩ hUW
    obtain ⟨r', hr'G, hr', e⟩ := hrefl U hU fun h => hUW (Subtype.ext h)
    have := starProjection_map_starProjection_map hirr hGJ h𝒲 hJ hr'G hr' hW₁ hdim
      (e ▸ fun h => hUW (Subtype.ext h)) hx
    simpa only [e] using this
  have hsum : x = -∑ U : 𝒲, W₁.starProjection (J ((U : Submodule ℂ V).starProjection (J x))) := by
    have := congrArg W₁.starProjection (J.map_map x)
    rw [← sum_starProjection hirr h𝒲 (J x), map_sum J.toLinearMap, map_sum, map_neg,
      Submodule.starProjection_eq_self_iff.mpr hx] at this
    rw [this, neg_neg]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨W₁, hW₁⟩),
    starProjection_map_eq_zero hirr hGJ h𝒲 hJ hW₁ hx, J.map_zero, map_zero, zero_add,
    Finset.sum_congr rfl fun U hU => hterm U (Finset.ne_of_mem_erase hU), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, smul_neg, neg_neg]
    at hsum
  have h0 : ((𝒲.ncard - 1 : ℕ) - 1 : ℂ) • x = 0 := by
    rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul ℂ, ← hsum, sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · rw [sub_eq_zero, show (1 : ℂ) = ((1 : ℕ) : ℂ) from Nat.cast_one.symm, Nat.cast_inj] at h
    omega
  · exact hx0 h

/-! ### Systems of lines -/

omit [FiniteDimensional ℂ V] in
/-- A unitary transformation `g` fixes the orthogonal complement of the range of `1 - g`
pointwise. -/
theorem apply_eq_of_mem_orthogonal {g : V ≃ₗᵢ[ℂ] V} {x : V}
    (hx : x ∈ (LinearMap.range (1 - linMap g))ᗮ) : g x = x := by
  have h1 : ⟪x - g x, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ ⟨x, by simp [linMap_apply]⟩
  have h2 : ⟪g x, x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_sub_left, sub_eq_zero] at h1
    exact h1.symm
  have h3 : ⟪x, g x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← inner_conj_symm, h2, inner_conj_symm]
  have h4 : ⟪x - g x, x - g x⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, LinearIsometryEquiv.inner_map_map, h2,
      h3]
    ring
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp h4)).symm

omit [FiniteDimensional ℂ V] in
/-- A `J`-stable subspace has even dimension. -/
theorem even_finrank_of_isStable {U : Submodule ℂ V} (hU : J.IsStable U) :
    Even (finrank ℂ U) := by
  have := (J.restrict U hU).finrank_eq
  exact ⟨_, this.trans (two_mul _)⟩

/-- Vectors of distinct members of a system of imprimitivity of an irreducible group are
orthogonal. -/
theorem inner_eq_zero_of_mem (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) (hne : W ≠ W') {x y : V} (hx : x ∈ W) (hy : y ∈ W') :
    ⟪x, y⟫_ℂ = 0 :=
  Submodule.isOrtho_iff_inner_eq.mp (isOrtho_of_isIrreducible hirr h𝒲 hW hW' hne) x hx y hy

/-- **Reflections interchanging two lines** (the key step of [Coh80, Lemma 3.5 (ii)]). Let `r`
be a symplectic reflection of `G` interchanging two lines `W_a ≠ W_b` of `𝒲`, where `𝒲` has a
third member. Then `⟪J x, y⟫ = 0` for `x ∈ W_a` and `y ∈ W_b`.

Indeed `(1 - r)(W_a + W_b)` is a line `ℂ u` with `u = x - r x`: otherwise it would be the range of
`1 - r`, which is `J`-stable, contradicting `not_isStable_sSup`. The projection onto `W_a + W_b`
commutes with `r`, so it maps `J u ∈ range (1 - r)` into `ℂ u`; since `⟪J u, u⟫ = 0`, it maps
`J u` to `0`. -/
theorem inner_map_eq_zero_of_swap (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲)
    (hdima : finrank ℂ Wa = 1) (hdimb : finrank ℂ Wb = 1) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrba : Wb.map (linMap r) = Wa) {x y : V} (hx : x ∈ Wa) (hy : y ∈ Wb) :
    ⟪J x, y⟫_ℂ = 0 := by
  have hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W := hprim 𝒲 h𝒲
  set X := Wa ⊔ Wb
  set L := LinearMap.range (1 - linMap r)
  have hXr : X.map (linMap r) ≤ X := by
    rw [Submodule.map_sup, hrab, hrba, sup_comm]
  set u := x - r x
  have hu : u = (1 - linMap r) x := by simp [u, linMap_apply]
  have hrx : r x ∈ Wb := hrab ▸ ⟨x, hx, rfl⟩
  have huX : u ∈ X := X.sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hrx)
  -- `D = (1 - r) X` is a proper subspace of `L`.
  set D := X.map (1 - linMap r)
  have hDL : D ≤ L := LinearMap.map_le_range
  have hDX : D ≤ X := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply]
    exact X.sub_mem hw (hXr ⟨w, hw, rfl⟩)
  have hDne : D ≠ L := by
    intro hDL'
    have hLX : L = X := by
      refine Submodule.eq_of_le_of_finrank_le (hDL' ▸ hDX) ?_
      rw [show finrank ℂ L = 2 from hr.2]
      calc finrank ℂ X ≤ finrank ℂ Wa + finrank ℂ Wb :=
            Submodule.finrank_add_le_finrank_add_finrank _ _
        _ = 2 := by rw [hdima, hdimb]
    have hst : J.IsStable (sSup {Wa, Wb}) := by
      rw [sSup_pair]
      show J.IsStable X
      rw [← hLX]
      exact isStable_range (hGJ r hrG)
    refine not_isStable_sSup hirr hGJ h𝒲 hprim ?_ ⟨Wa, Or.inl rfl⟩ ?_ hst
    · rintro _ (rfl | rfl) <;> assumption
    · intro h
      have : Wc ∈ ({Wa, Wb} : Set (Submodule ℂ V)) := h ▸ hWc
      rcases this with h | h
      · exact hca h
      · exact hcb h
  have hDlt : finrank ℂ D < 2 := by
    rw [← show finrank ℂ L = 2 from hr.2]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hDL hDne)
  -- `P_X (J u) ∈ D`.
  obtain ⟨w, hw⟩ : J u ∈ L := isStable_range (hGJ r hrG) u ⟨x, hu.symm⟩
  have hPD : X.starProjection (J u) ∈ D := by
    refine ⟨X.starProjection w, X.starProjection_apply_mem w, ?_⟩
    rw [← hw]
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, map_sub,
      starProjection_comm hXr]
  have hP0 : X.starProjection (J u) = 0 := by
    by_cases hu0 : u = 0
    · rw [hu0, J.map_zero, map_zero]
    have huD : u ∈ D := ⟨x, Submodule.mem_sup_left hx, hu.symm⟩
    have hD1 : finrank ℂ D = 1 := by
      have : 0 < finrank ℂ D :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, huD⟩, fun h => hu0 (congrArg Subtype.val h)⟩
      omega
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c • u = X.starProjection (J u) := by
      have : D = ℂ ∙ u := by
        refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr huD
        · rw [hD1, finrank_span_singleton hu0]
      rw [this] at hPD
      exact Submodule.mem_span_singleton.mp hPD
    have h0 : ⟪X.starProjection (J u), u⟫_ℂ = 0 := by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr huX]
      exact J.symplecticForm_isAlt u
    rw [← hc, inner_smul_left, inner_self_eq_norm_sq_to_K] at h0
    have hn : (‖u‖ : ℂ) ^ 2 ≠ 0 := by
      have : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      exact_mod_cast pow_ne_zero 2 this
    have hc0 : c = 0 := by
      have := (mul_eq_zero.mp h0).resolve_right hn
      simpa using this
    rw [← hc, hc0, zero_smul]
  -- Hence `J u ⊥ W_b`, and `⟪J (r x), y⟫ = 0` because `W_b` is isotropic.
  have h1 : ⟪J u, y⟫_ℂ = 0 := by
    have hyX : y ∈ X := Submodule.mem_sup_right hy
    rw [← Submodule.starProjection_eq_self_iff.mpr hyX, ← Submodule.inner_starProjection_left_eq_right,
      hP0, inner_zero_left]
  have h2 : ⟪J (r x), y⟫_ℂ = 0 := inner_map_eq_zero_of_mem hirr hGJ h𝒲 hJ hWb hrx hy
  have : J u = J x - J (r x) := J.toLinearMap.map_sub _ _
  rw [this, inner_sub_left, h2, sub_zero] at h1
  exact h1

omit [FiniteDimensional ℂ V] in
theorem map_linMap_inv_of_map_eq {g : V ≃ₗᵢ[ℂ] V} {U U' : Submodule ℂ V}
    (h : U.map (linMap g) = U') : U'.map (linMap g⁻¹) = U := by
  rw [← h, ← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one]

omit [FiniteDimensional ℂ V] in
/-- The image of `U` under `g h g⁻¹`. -/
theorem map_linMap_conj {g h : V ≃ₗᵢ[ℂ] V} {U U₁ U₂ U₃ : Submodule ℂ V}
    (h1 : U₁.map (linMap g) = U) (h2 : U₁.map (linMap h) = U₂) (h3 : U₂.map (linMap g) = U₃) :
    U.map (linMap (g * h * g⁻¹)) = U₃ := by
  rw [map_linMap_mul, map_linMap_mul, map_linMap_inv_of_map_eq h1, h2, h3]

/-- **The range of a reflection interchanging two members and moving a third.** Let `r ∈ G` be
a symplectic reflection with `r W_a = W_b ≠ W_a`, and let `W_e ∉ {W_a, W_b}` be a member with
`r W_e ≠ W_e`. Then the range of `1 - r` is spanned by `x - r x` and `z - r z` for nonzero
`x ∈ W_a`, `z ∈ W_e`. -/
theorem range_eq_span_of_map_ne (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb We : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWe : We ∈ 𝒲) (hab : Wa ≠ Wb)
    (hrab : Wa.map (linMap r) = Wb) (hea : We ≠ Wa) (heb : We ≠ Wb)
    (hre : We.map (linMap r) ≠ We) {x z : V} (hx : x ∈ Wa) (hx0 : x ≠ 0) (hz : z ∈ We)
    (hz0 : z ≠ 0) :
    LinearMap.range (1 - linMap r) = span ℂ {x - r x, z - r z} := by
  have hrx : r x ∈ Wb := hrab ▸ ⟨x, hx, rfl⟩
  have hrz : r z ∈ We.map (linMap r) := ⟨z, hz, rfl⟩
  have hre' := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hWe
  have hind : LinearIndependent ℂ ![x - r x, z - r z] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have he := congrArg We.starProjection hst
    rw [map_add, map_smul, map_smul, map_sub, map_sub,
      starProjection_eq_zero_of_mem hirr h𝒲 hWe hWa hea.symm hx,
      starProjection_eq_zero_of_mem hirr h𝒲 hWe hWb heb.symm hrx,
      starProjection_eq_zero_of_mem hirr h𝒲 hWe hre' hre hrz,
      Submodule.starProjection_eq_self_iff.mpr hz, map_zero] at he
    simp only [sub_zero, smul_zero, zero_add, sub_self] at he
    have ht : t = 0 := (smul_eq_zero.mp he).resolve_right hz0
    subst ht
    rw [zero_smul, add_zero] at hst
    have ha := congrArg Wa.starProjection hst
    rw [map_smul, map_sub, starProjection_eq_zero_of_mem hirr h𝒲 hWa hWb hab.symm hrx,
      Submodule.starProjection_eq_self_iff.mpr hx, sub_zero, map_zero] at ha
    exact ⟨(smul_eq_zero.mp ha).resolve_right hx0, rfl⟩
  have hfin : finrank ℂ (span ℂ {x - r x, z - r z}) = 2 := by
    have hrange : Set.range ![x - r x, z - r z] = {x - r x, z - r z} := by
      ext v
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff]
    have := finrank_span_eq_card hind
    rwa [hrange, Fintype.card_fin] at this
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (hfin.trans hr.2.symm)).symm
  rw [Submodule.span_le]
  rintro _ (rfl | rfl)
  · exact ⟨x, by simp [linMap_apply]⟩
  · exact ⟨z, by simp [linMap_apply]⟩

/-- Under the hypotheses of `range_eq_span_of_map_ne`, `r` fixes every member other than `W_a`,
`W_b`, `W_e` and `r W_e` pointwise. -/
theorem apply_eq_of_map_ne' (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb We : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWe : We ∈ 𝒲) (hab : Wa ≠ Wb)
    (hrab : Wa.map (linMap r) = Wb) (hea : We ≠ Wa) (heb : We ≠ Wb)
    (hre : We.map (linMap r) ≠ We) {W : Submodule ℂ V} (hW : W ∈ 𝒲) (hWa' : W ≠ Wa)
    (hWb' : W ≠ Wb) (hWe' : W ≠ We) (hWe'' : W ≠ We.map (linMap r)) {y : V} (hy : y ∈ W) :
    r y = y := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => h𝒲.bot_notMem (h ▸ hWa))
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => h𝒲.bot_notMem (h ▸ hWe))
  refine apply_eq_of_mem_orthogonal ((Submodule.mem_orthogonal _ _).mpr fun u hu => ?_)
  rw [range_eq_span_of_map_ne hirr h𝒲 hrG hr hWa hWb hWe hab hrab hea heb hre hx hx0 hz hz0]
    at hu
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hu
  have hrx : r x ∈ Wb := hrab ▸ ⟨x, hx, rfl⟩
  have hrz : r z ∈ We.map (linMap r) := ⟨z, hz, rfl⟩
  have hre' := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hWe
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_sub_left,
    inner_eq_zero_of_mem hirr h𝒲 hWa hW hWa'.symm hx hy,
    inner_eq_zero_of_mem hirr h𝒲 hWb hW hWb'.symm hrx hy,
    inner_eq_zero_of_mem hirr h𝒲 hWe hW hWe'.symm hz hy,
    inner_eq_zero_of_mem hirr h𝒲 hre' hW hWe''.symm hrz hy]
  simp

/-- **Reflections interchanging two members** [Coh80, Lemma 3.4 (iii)]. If a symplectic
reflection `r ∈ G` interchanges two members `W_a ≠ W_b` and moves a third member `W_e`, then it
interchanges `W_e` and `r W_e`. -/
theorem map_map_eq_of_swap (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb We : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWe : We ∈ 𝒲) (hab : Wa ≠ Wb)
    (hrab : Wa.map (linMap r) = Wb) (hrba : Wb.map (linMap r) = Wa) (hea : We ≠ Wa)
    (heb : We ≠ Wb) (hre : We.map (linMap r) ≠ We) :
    (We.map (linMap r)).map (linMap r) = We := by
  have inj := map_linMap_injective r
  set E' := We.map (linMap r)
  have hE' : E' ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hWe
  have hE'' : E'.map (linMap r) ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hE'
  by_contra hne
  have h1 : E'.map (linMap r) ≠ Wa := by
    intro h
    have e1 : E' = Wb := inj (h.trans hrba.symm)
    exact hea (inj (e1.trans hrab.symm))
  have h2 : E'.map (linMap r) ≠ Wb := by
    intro h
    have e1 : E' = Wa := inj (h.trans hrab.symm)
    exact heb (inj (e1.trans hrba.symm))
  have h3 : E'.map (linMap r) ≠ E' := fun h => hre (inj h)
  have := map_eq_of_forall_apply_eq fun y hy =>
    apply_eq_of_map_ne' hirr h𝒲 hrG hr hWa hWb hWe hab hrab hea heb hre hE'' h1 h2 hne h3 hy
  exact h3 (inj this)

/-- **Two reflections with the same support.** Let `𝒲` consist of lines, and let `r, p ∈ G` be
symplectic reflections with `r = (U V₁)(V₂ E)` and `p = (V₁ V₂)(U E)` on `𝒲`. This is impossible.

Indeed the ranges of `1 - r` and `1 - p` are distinct `J`-stable planes in `S = U + V₁ + V₂ + E`,
so their sum is `S`, and `S` is `J`-stable. By `inner_map_eq_zero_of_swap`, `J U` is orthogonal
to `V₁` (because of `r`) and to `E` (because of `p`), and to `U`; hence `J U = V₂`, and
`eq_pair_of_mapSubmodule_mem` leaves no room for `V₁`. -/
theorem false_of_swap_swap (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1)
    {r p : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r)) (hpG : p ∈ G)
    (hp : IsSymplecticReflection (linMap p)) {U V₁ V₂ E : Submodule ℂ V} (hU : U ∈ 𝒲)
    (hV₁ : V₁ ∈ 𝒲) (hV₂ : V₂ ∈ 𝒲) (hE : E ∈ 𝒲) (h01 : U ≠ V₁) (h02 : U ≠ V₂) (h12 : V₁ ≠ V₂)
    (hE0 : E ≠ U) (hE1 : E ≠ V₁) (hE2 : E ≠ V₂)
    (hr1 : U.map (linMap r) = V₁) (hr2 : V₁.map (linMap r) = U) (hr3 : V₂.map (linMap r) = E)
    (hp1 : V₁.map (linMap p) = V₂)
    (hp3 : U.map (linMap p) = E) (hp4 : E.map (linMap p) = U) : False := by
  have hne : ∀ W ∈ 𝒲, W ≠ ⊥ := fun W hW h => h𝒲.bot_notMem (h ▸ hW)
  obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne U hU)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne V₁ hV₁)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne V₂ hV₂)
  have hLr := range_eq_span_of_map_ne hirr h𝒲 hrG hr hU hV₁ hV₂ h01 hr1 h02.symm h12.symm
    (hr3.trans_ne hE2) hx₀ hx₀0 hz hz0
  have hLp := range_eq_span_of_map_ne hirr h𝒲 hpG hp hV₁ hV₂ hU h12 hp1 h01 h02
    (hp3.trans_ne hE0) hy hy0 hx₀ hx₀0
  set S := U ⊔ V₁ ⊔ V₂ ⊔ E
  have hUS : U ≤ S := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hV₁S : V₁ ≤ S := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hV₂S : V₂ ≤ S := le_sup_right.trans le_sup_left
  have hES : E ≤ S := le_sup_right
  have hrx : r x₀ ∈ V₁ := hr1 ▸ ⟨x₀, hx₀, rfl⟩
  have hrz : r z ∈ E := hr3 ▸ ⟨z, hz, rfl⟩
  have hpy : p y ∈ V₂ := hp1 ▸ ⟨y, hy, rfl⟩
  have hpx : p x₀ ∈ E := hp3 ▸ ⟨x₀, hx₀, rfl⟩
  have hLrS : LinearMap.range (1 - linMap r) ≤ S := by
    rw [hLr, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact S.sub_mem (hUS hx₀) (hV₁S hrx)
    · exact S.sub_mem (hV₂S hz) (hES hrz)
  have hLpS : LinearMap.range (1 - linMap p) ≤ S := by
    rw [hLp, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact S.sub_mem (hV₁S hy) (hV₂S hpy)
    · exact S.sub_mem (hUS hx₀) (hES hpx)
  -- `x₀ - p x₀` does not lie in the range of `1 - r`.
  have hnot : x₀ - p x₀ ∉ LinearMap.range (1 - linMap r) := by
    rw [hLr]
    intro h
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp h
    have h1 := congrArg V₁.starProjection hst
    rw [map_add, map_smul, map_smul, map_sub, map_sub, map_sub,
      starProjection_eq_zero_of_mem hirr h𝒲 hV₁ hU h01 hx₀,
      Submodule.starProjection_eq_self_iff.mpr hrx,
      starProjection_eq_zero_of_mem hirr h𝒲 hV₁ hV₂ h12.symm hz,
      starProjection_eq_zero_of_mem hirr h𝒲 hV₁ hE hE1 hrz,
      starProjection_eq_zero_of_mem hirr h𝒲 hV₁ hE hE1 hpx] at h1
    simp only [zero_sub, smul_neg, sub_self, smul_zero, add_zero, neg_eq_zero] at h1
    have hs : s = 0 := (smul_eq_zero.mp h1).resolve_right
      (fun h => hx₀0 (by simpa using congrArg r.symm h))
    subst hs
    have h2 := congrArg U.starProjection hst
    rw [zero_smul, zero_add, map_smul, map_sub, map_sub,
      starProjection_eq_zero_of_mem hirr h𝒲 hU hV₂ h02.symm hz,
      starProjection_eq_zero_of_mem hirr h𝒲 hU hE hE0 hrz,
      starProjection_eq_zero_of_mem hirr h𝒲 hU hE hE0 hpx,
      Submodule.starProjection_eq_self_iff.mpr hx₀] at h2
    simp only [sub_self, smul_zero, sub_zero] at h2
    exact hx₀0 h2.symm
  -- Hence the two ranges span `S`, and `S` is `J`-stable.
  set L := LinearMap.range (1 - linMap r) ⊔ LinearMap.range (1 - linMap p)
  have hLst : J.IsStable L := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [J.map_add]
    exact L.add_mem (Submodule.mem_sup_left (isStable_range (hGJ r hrG) a ha))
      (Submodule.mem_sup_right (isStable_range (hGJ p hpG) b hb))
  have hLeq : L = S := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hLrS hLpS) ?_
    have h3 : 2 < finrank ℂ L := by
      rw [← show finrank ℂ (LinearMap.range (1 - linMap r)) = 2 from hr.2]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h => hnot ?_)
      rw [h]
      exact Submodule.mem_sup_right ⟨x₀, by simp [linMap_apply]⟩
    obtain ⟨k, hk⟩ := even_finrank_of_isStable hLst
    have hS4 : finrank ℂ S ≤ 4 := by
      have e1 := Submodule.finrank_add_le_finrank_add_finrank (U ⊔ V₁ ⊔ V₂) E
      have e2 := Submodule.finrank_add_le_finrank_add_finrank (U ⊔ V₁) V₂
      have e3 := Submodule.finrank_add_le_finrank_add_finrank U V₁
      rw [hdim U hU, hdim V₁ hV₁] at e3
      rw [hdim V₂ hV₂] at e2
      rw [hdim E hE] at e1
      show finrank ℂ ↥(U ⊔ V₁ ⊔ V₂ ⊔ E) ≤ 4
      omega
    omega
  have hSst : J.IsStable S := hLeq ▸ hLst
  -- `J U = V₂`.
  have hJU : ∀ x ∈ U, J x ∈ V₂ := by
    intro x hx
    set v := J x
    set v' := v - V₂.starProjection v
    have hPv : V₂.starProjection v ∈ V₂ := V₂.starProjection_apply_mem v
    have horth : ∀ W ∈ 𝒲, W ≠ V₂ → (∀ w ∈ W, ⟪J x, w⟫_ℂ = 0) → v' ∈ Wᗮ := by
      intro W hW hW2 h w hw
      rw [inner_sub_right, ← inner_conj_symm, h w hw, map_zero, zero_sub,
        inner_eq_zero_of_mem hirr h𝒲 hW hV₂ hW2 hw hPv, neg_zero]
    have h0 : v' ∈ Uᗮ := horth U hU h02 fun w hw =>
      inner_map_eq_zero_of_mem hirr hGJ h𝒲 (hprim 𝒲 h𝒲) hU hx hw
    have h1 : v' ∈ V₁ᗮ := horth V₁ hV₁ h12 fun w hw =>
      inner_map_eq_zero_of_swap hirr hGJ h𝒲 hprim hrG hr hU hV₁ hV₂ (hdim U hU) (hdim V₁ hV₁)
        h01 h02.symm h12.symm hr1 hr2 hx hw
    have h3 : v' ∈ Eᗮ := horth E hE hE2 fun w hw =>
      inner_map_eq_zero_of_swap hirr hGJ h𝒲 hprim hpG hp hU hE hV₁ (hdim U hU) (hdim E hE)
        hE0.symm h01.symm hE1.symm hp3 hp4 hx hw
    have h2 : v' ∈ V₂ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hv'S : v' ∈ S := S.sub_mem (hSst x (hUS hx)) (hV₂S hPv)
    have hv'So : v' ∈ Sᗮ := by
      simp only [S, ← Submodule.inf_orthogonal]
      exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have : v' = 0 := by
      have := Submodule.inf_orthogonal_eq_bot S
      rw [eq_bot_iff] at this
      simpa using this ⟨hv'S, hv'So⟩
    exact sub_eq_zero.mp this ▸ hPv
  have hJUeq : J.mapSubmodule U = V₂ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hJU x hx
    · rw [J.finrank_mapSubmodule, hdim U hU, hdim V₂ hV₂]
  have := eq_pair_of_mapSubmodule_mem hirr hGJ h𝒲 hprim hU (hJUeq ▸ hV₂)
  rw [hJUeq] at this
  have hV₁' : V₁ ∈ ({U, V₂} : Set (Submodule ℂ V)) := this ▸ hV₁
  rcases hV₁' with h | h
  · exact h01 h.symm
  · exact h12 h

/-- Two members are *interchanged by a reflection of `G`*. -/
def IsSwapped (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (U U' : Submodule ℂ V) : Prop :=
  ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ U.map (linMap r) = U' ∧ U'.map (linMap r) = U

omit [FiniteDimensional ℂ V] in
theorem IsSwapped.symm {U U' : Submodule ℂ V} (h : IsSwapped G U U') : IsSwapped G U' U := by
  obtain ⟨r, hrG, hr, h1, h2⟩ := h
  exact ⟨r, hrG, hr, h2, h1⟩

omit [FiniteDimensional ℂ V] in
/-- Conjugating a reflection interchanging `U` and `U'` by `g ∈ G` gives a reflection
interchanging `g U` and `g U'`. -/
theorem IsSwapped.map {U U' : Submodule ℂ V} (h : IsSwapped G U U') {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ G) : IsSwapped G (U.map (linMap g)) (U'.map (linMap g)) := by
  obtain ⟨r, hrG, hr, h1, h2⟩ := h
  exact ⟨g * r * g⁻¹, G.mul_mem (G.mul_mem hg hrG) (G.inv_mem hg),
    isSymplecticReflection_conj g hr, map_linMap_conj rfl h1 rfl,
    map_linMap_conj rfl h2 rfl⟩

/-- **Interchanged lines form an equivalence relation.** Let `𝒲` consist of lines. If `U, V₁`
and `V₁, V₂` are interchanged by reflections `r` and `p` of `G` (`U, V₁, V₂` distinct), then so
are `U` and `V₂`.

If `r` fixes `V₂` or `p` fixes `U`, conjugate. Otherwise `r = (U V₁)(V₂ E)` and
`p = (V₁ V₂)(U A)`. The case `A = E` is excluded by `false_of_swap_swap`. If `A ≠ E`, the
reflection `q = r p r⁻¹` interchanges `U` and `E` and fixes `V₂`, so `q r q⁻¹` interchanges `U`
and `V₂`. -/
theorem IsSwapped.trans (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1) {U V₁ V₂ : Submodule ℂ V} (hU : U ∈ 𝒲) (hV₁ : V₁ ∈ 𝒲)
    (hV₂ : V₂ ∈ 𝒲) (h01 : U ≠ V₁) (h02 : U ≠ V₂) (h12 : V₁ ≠ V₂) (h : IsSwapped G U V₁)
    (h' : IsSwapped G V₁ V₂) : IsSwapped G U V₂ := by
  obtain ⟨r, hrG, hr, hr1, hr2⟩ := h
  obtain ⟨p, hpG, hp, hp1, hp2⟩ := h'
  have inj := @map_linMap_injective V _ _
  by_cases hrV : V₂.map (linMap r) = V₂
  · exact ⟨r * p * r⁻¹, G.mul_mem (G.mul_mem hrG hpG) (G.inv_mem hrG),
      isSymplecticReflection_conj r hp, map_linMap_conj hr2 hp1 hrV,
      map_linMap_conj hrV hp2 hr2⟩
  by_cases hpU : U.map (linMap p) = U
  · exact ⟨p * r * p⁻¹, G.mul_mem (G.mul_mem hpG hrG) (G.inv_mem hpG),
      isSymplecticReflection_conj p hr, map_linMap_conj hpU hr1 hp1,
      map_linMap_conj hp1 hr2 hpU⟩
  set E := V₂.map (linMap r)
  set A := U.map (linMap p)
  have hE : E ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hV₂
  have hA : A ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hpG hU
  have hrE : E.map (linMap r) = V₂ :=
    map_map_eq_of_swap hirr h𝒲 hrG hr hU hV₁ hV₂ h01 hr1 hr2 h02.symm h12.symm hrV
  have hpA : A.map (linMap p) = U :=
    map_map_eq_of_swap hirr h𝒲 hpG hp hV₁ hV₂ hU h12 hp1 hp2 h01 h02 hpU
  have hE0 : E ≠ U := fun e => h12 (inj r (e.trans hr2.symm)).symm
  have hE1 : E ≠ V₁ := fun e => h02 (inj r (e.trans hr1.symm)).symm
  by_cases hAE : A = E
  · exact (false_of_swap_swap hirr hGJ h𝒲 hprim hdim hrG hr hpG hp hU hV₁ hV₂ hE h01 h02 h12
      hE0 hE1 hrV hr1 hr2 rfl hp1 (hAE ▸ rfl) (hAE ▸ hpA)).elim
  -- `p` fixes `E` pointwise, so `q = r p r⁻¹` maps `E` to `U` and fixes `V₂`.
  have hpE : E.map (linMap p) = E := map_eq_of_forall_apply_eq fun y hy =>
    apply_eq_of_map_ne' hirr h𝒲 hpG hp hV₁ hV₂ hU h12 hp1 h01 h02 hpU hE hE1 hrV hE0
      (Ne.symm hAE) hy
  set q := r * p * r⁻¹
  have hqG : q ∈ G := G.mul_mem (G.mul_mem hrG hpG) (G.inv_mem hrG)
  have hqE : E.map (linMap q) = U := map_linMap_conj rfl hp2 hr2
  have hqV : V₂.map (linMap q) = V₂ := map_linMap_conj hrE hpE hrE
  exact ⟨q * r * q⁻¹, G.mul_mem (G.mul_mem hqG hrG) (G.inv_mem hqG),
    isSymplecticReflection_conj q hr, map_linMap_conj hqE hrE hqV,
    map_linMap_conj hqV rfl hqE⟩

omit [FiniteDimensional ℂ V] in
/-- A set with at least three elements has an element other than two given ones. -/
theorem exists_mem_ne_ne {s : Set (Submodule ℂ V)} (h3 : 3 ≤ s.ncard) (U W : Submodule ℂ V) :
    ∃ X ∈ s, X ≠ U ∧ X ≠ W := by
  by_contra h
  push Not at h
  have : s ⊆ {U, W} := fun X hX => by
    by_cases hU : X = U
    · exact Or.inl hU
    · exact Or.inr (h X hX hU)
  have := (Set.ncard_le_ncard this (Set.toFinite _)).trans
    ((Set.ncard_insert_le U {W}).trans (by rw [Set.ncard_singleton]))
  omega

/-- If `𝒲` has the least number of members among the systems of imprimitivity of `G`, no
nontrivial proper subset of `𝒲` has translates that are equal or disjoint. -/
theorem false_of_dichotomy
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard)
    {𝒮 : Set (Submodule ℂ V)} (h𝒮 : 𝒮 ⊆ 𝒲) (h2 : 𝒮.Nontrivial) (hproper : 𝒮 ≠ 𝒲)
    (hdich : ∀ g ∈ G, ∀ h ∈ G, translates 𝒮 g = translates 𝒮 h ∨
      Disjoint (translates 𝒮 g) (translates 𝒮 h)) : False :=
  absurd (hmin _ (isSystemOfImprimitivity_translates hirr h𝒲 h𝒮 h2.nonempty hproper hdich))
    (not_le.mpr (ncard_translates_lt h𝒲 h𝒮 h2 hdich))

/-- **No reflection interchanges two lines** (replacing the case analysis of [Coh80, proof of
Theorem 3.6] for reflections of type `(12)` and `(12)(34)`). Let `𝒲` be a system of lines with at
least three members and the least number of members. Then no symplectic reflection of `G`
interchanges two members of `𝒲`.

By `IsSwapped.trans`, the members interchanged with a member `U` form, together with `U`, a class
of an equivalence relation invariant under `G`. By minimality this class is `{U}` or `𝒲`. In the
second case `inner_map_eq_zero_of_swap` makes `J U` orthogonal to every member, which is
absurd. -/
theorem not_isSwapped (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1) (h3 : 3 ≤ 𝒲.ncard) {U U' : Submodule ℂ V}
    (hU : U ∈ 𝒲) (hU' : U' ∈ 𝒲) (hne : U ≠ U') : ¬ IsSwapped G U U' := by
  classical
  intro hsw
  -- The class of a member.
  let B : Submodule ℂ V → Set (Submodule ℂ V) := fun X => {W | W ∈ 𝒲 ∧ (W = X ∨ IsSwapped G X W)}
  have hsub : ∀ X, B X ⊆ 𝒲 := fun X W hW => hW.1
  have hclass : ∀ X ∈ 𝒲, ∀ W ∈ B X, B W = B X := by
    have key : ∀ X ∈ 𝒲, ∀ W ∈ B X, B W ⊆ B X := by
      rintro X hX W ⟨hW, hWX⟩ Y ⟨hY, hYW⟩
      refine ⟨hY, ?_⟩
      rcases hWX with rfl | hXW
      · exact hYW
      rcases hYW with rfl | hWY
      · exact Or.inr hXW
      by_cases hYX : Y = X
      · exact Or.inl hYX
      by_cases hXW' : X = W
      · subst hXW'; exact Or.inr hWY
      by_cases hWY' : W = Y
      · subst hWY'; exact Or.inr hXW
      exact Or.inr (hXW.trans hirr hGJ h𝒲 hprim hdim hX hW hY hXW' (Ne.symm hYX) hWY' hWY)
    intro X hX W hWB
    refine (key X hX W hWB).antisymm (key W hWB.1 X ⟨hX, ?_⟩)
    rcases hWB.2 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h.symm
  have htr : ∀ g ∈ G, ∀ X ∈ 𝒲, translates (B X) g = B (X.map (linMap g)) := by
    intro g hg X hX
    ext W
    constructor
    · rintro ⟨W₀, ⟨hW₀, hW₀X⟩, rfl⟩
      refine ⟨ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hW₀, ?_⟩
      rcases hW₀X with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (h.map hg)
    · rintro ⟨hW, hWX⟩
      refine ⟨W.map (linMap g⁻¹), ⟨ComplexReflectionGroup.map_mem_of_mem h𝒲 (G.inv_mem hg) hW,
        ?_⟩, ?_⟩
      · rcases hWX with rfl | h
        · exact Or.inl (map_linMap_inv_of_map_eq rfl)
        · have := h.map (G.inv_mem hg)
          rw [map_linMap_inv_of_map_eq rfl] at this
          exact Or.inr this
      · show (W.map (linMap g⁻¹)).map (linMap g) = W
        rw [← map_linMap_mul, mul_inv_cancel, ComplexReflectionGroup.map_linMap_one]
  -- By minimality, the class of `U` is all of `𝒲`.
  have hall : B U = 𝒲 := by
    by_contra hproper
    refine false_of_dichotomy hirr h𝒲 hmin (hsub U) ⟨U, ⟨hU, Or.inl rfl⟩, U', ⟨hU', Or.inr hsw⟩,
      hne⟩ hproper fun g hg h hh => ?_
    rw [htr g hg U hU, htr h hh U hU]
    by_cases hd : Disjoint (B (U.map (linMap g))) (B (U.map (linMap h)))
    · exact Or.inr hd
    · left
      obtain ⟨W, hW1, hW2⟩ := Set.not_disjoint_iff.mp hd
      rw [← hclass _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hU) W hW1,
        hclass _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hh hU) W hW2]
  -- Hence `J U` is orthogonal to every member.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => h𝒲.bot_notMem (h ▸ hU))
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  have hJx : J x = 0 := by
    rw [← sum_starProjection hirr h𝒲 (J x)]
    refine Finset.sum_eq_zero fun W _ => (starProjection_apply_eq_zero_iff _).mpr fun w hw => ?_
    rw [← inner_conj_symm]
    by_cases hWU : (W : Submodule ℂ V) = U
    · have hw' : w ∈ U := hWU ▸ hw
      rw [inner_map_eq_zero_of_mem hirr hGJ h𝒲 (hprim 𝒲 h𝒲) hU hx hw', map_zero]
    have hWB : (W : Submodule ℂ V) ∈ B U := by rw [hall]; exact W.2
    obtain ⟨r, hrG, hr, h1, h2⟩ := hWB.2.resolve_left hWU
    obtain ⟨Wc, hWc, hc1, hc2⟩ := exists_mem_ne_ne h3 U W
    rw [inner_map_eq_zero_of_swap hirr hGJ h𝒲 hprim hrG hr hU W.2 hWc (hdim U hU) (hdim W W.2)
      (Ne.symm hWU) hc1 hc2 h1 h2 hx hw, map_zero]
  exact hx0 (by simpa using congrArg J hJx)

/-- The number of members of a system of imprimitivity is at most the dimension. -/
theorem ncard_le_finrank (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) :
    𝒲.ncard ≤ finrank ℂ V := by
  classical
  have hind := (sSupIndep_iff 𝒲).mp h𝒲.sSupIndep
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  have := hind.subtype_ne_bot_le_finrank
  have hcard : Fintype.card {W : 𝒲 // (W : Submodule ℂ V) ≠ ⊥} = Fintype.card 𝒲 :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun W => fun h => h𝒲.bot_notMem (h ▸ W.2))
  rw [hcard, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
  exact this

omit [FiniteDimensional ℂ V] in
/-- The supremum of a finite set of subspaces of dimension at most `1` has dimension at most the
number of subspaces. -/
theorem finrank_sSup_le {𝒮 : Set (Submodule ℂ V)} (hfin : 𝒮.Finite)
    (h1 : ∀ W ∈ 𝒮, finrank ℂ W ≤ 1) [∀ W : Submodule ℂ V, FiniteDimensional ℂ W] :
    finrank ℂ (sSup 𝒮 : Submodule ℂ V) ≤ 𝒮.ncard := by
  induction 𝒮, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [sSup_insert, Set.ncard_insert_of_notMem ha hs]
    have e1 := Submodule.finrank_add_le_finrank_add_finrank a (sSup s)
    have e2 := h1 a (Set.mem_insert a s)
    have e3 := ih fun W hW => h1 W (Set.mem_insert_of_mem a hW)
    omega

/-- **Overlapping reflections** (the argument of [Coh80, proof of Theorem 3.6] for reflections of
type `(123)`). Let `𝒲` consist of lines, and let `r, q ∈ G` be symplectic reflections whose ranges
lie in the sums of sets `S_r, S_q ⊆ 𝒲` of members, with `S_r ∪ S_q` of at most four members. If
`q` moves a vector of a member outside `S_r`, then `S_r ∪ S_q = 𝒲`: the two ranges span a
`J`-stable subspace of dimension `4` of the sum of `S_r ∪ S_q`. -/
theorem union_eq_of_overlap (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1)
    {r q : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r)) (hqG : q ∈ G)
    {Sr Sq : Set (Submodule ℂ V)} (hSr : Sr ⊆ 𝒲)
    (hSq : Sq ⊆ 𝒲) (hLr : LinearMap.range (1 - linMap r) ≤ sSup Sr)
    (hLq : LinearMap.range (1 - linMap q) ≤ sSup Sq) (h4 : (Sr ∪ Sq).ncard ≤ 4)
    {Wd : Submodule ℂ V} (hWd : Wd ∈ 𝒲) (hdr : Wd ∉ Sr) {y : V} (hy : y ∈ Wd) (hqy : q y ≠ y) :
    Sr ∪ Sq = 𝒲 := by
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  set T := Sr ∪ Sq
  have hT : T ⊆ 𝒲 := Set.union_subset hSr hSq
  set L := LinearMap.range (1 - linMap r) ⊔ LinearMap.range (1 - linMap q)
  have hLT : L ≤ sSup T :=
    sup_le (hLr.trans (sSup_le_sSup Set.subset_union_left))
      (hLq.trans (sSup_le_sSup Set.subset_union_right))
  have hLst : J.IsStable L := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [J.map_add]
    exact L.add_mem (Submodule.mem_sup_left (isStable_range (hGJ r hrG) a ha))
      (Submodule.mem_sup_right (isStable_range (hGJ q hqG) b hb))
  -- The range of `1 - r` is orthogonal to `W_d`, the range of `1 - q` is not.
  have hrd : LinearMap.range (1 - linMap r) ⟂ Wd := by
    refine Submodule.IsOrtho.mono_left hLr (Submodule.isOrtho_sSup_left.mpr fun W hW => ?_)
    exact isOrtho_of_isIrreducible hirr h𝒲 (hSr hW) hWd fun h => hdr (h ▸ hW)
  have hlt : LinearMap.range (1 - linMap r) < L := by
    refine lt_of_le_of_ne le_sup_left fun h => hqy (apply_eq_of_mem_orthogonal ?_)
    have : LinearMap.range (1 - linMap q) ⟂ Wd :=
      Submodule.IsOrtho.mono_left (h ▸ le_sup_right) hrd
    exact this.symm.le hy
  have h3 : 2 < finrank ℂ L := by
    rw [← show finrank ℂ (LinearMap.range (1 - linMap r)) = 2 from hr.2]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨k, hk⟩ := even_finrank_of_isStable hLst
  have hTle : finrank ℂ (sSup T : Submodule ℂ V) ≤ 4 :=
    (finrank_sSup_le (hfin.subset hT) fun W hW => (hdim W (hT hW)).le).trans h4
  have hLeq : L = sSup T := Submodule.eq_of_le_of_finrank_le hLT (by omega)
  by_contra hne
  refine not_isStable_sSup hirr hGJ h𝒲 hprim hT ⟨Wd, ?_⟩ hne (hLeq ▸ hLst)
  by_contra hWdT
  have : Wd ∉ Sq := fun h => hWdT (Or.inr h)
  have hqd : LinearMap.range (1 - linMap q) ⟂ Wd :=
    Submodule.IsOrtho.mono_left hLq (Submodule.isOrtho_sSup_left.mpr fun W hW =>
      isOrtho_of_isIrreducible hirr h𝒲 (hSq hW) hWd fun h => this (h ▸ hW))
  exact hqy (apply_eq_of_mem_orthogonal (hqd.symm.le hy))

/-- **Reflections permuting three members cyclically** [Coh80, Lemma 3.4 (iii)]. Let `r ∈ G` be a
symplectic reflection with `r W_a = W_b ≠ W_a` and `r W_b = W_c ≠ W_a`. Then the range of `1 - r`
is spanned by `x - r x` and `r x - r (r x)` for nonzero `x ∈ W_a`. -/
theorem range_eq_span_of_cycle (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) {x : V} (hx : x ∈ Wa) (hx0 : x ≠ 0) :
    LinearMap.range (1 - linMap r) = span ℂ {x - r x, r x - r (r x)} := by
  have hrx : r x ∈ Wb := hrab ▸ ⟨x, hx, rfl⟩
  have hrrx : r (r x) ∈ Wc := hrbc ▸ ⟨r x, hrx, rfl⟩
  have hind : LinearIndependent ℂ ![x - r x, r x - r (r x)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ha := congrArg Wa.starProjection hst
    rw [map_add, map_smul, map_smul, map_sub, map_sub,
      starProjection_eq_zero_of_mem hirr h𝒲 hWa hWb hab.symm hrx,
      starProjection_eq_zero_of_mem hirr h𝒲 hWa hWc hca hrrx,
      Submodule.starProjection_eq_self_iff.mpr hx, map_zero] at ha
    simp only [sub_zero, sub_self, smul_zero, add_zero] at ha
    have hs : s = 0 := (smul_eq_zero.mp ha).resolve_right hx0
    subst hs
    rw [zero_smul, zero_add] at hst
    have hb := congrArg Wb.starProjection hst
    rw [map_smul, map_sub, starProjection_eq_zero_of_mem hirr h𝒲 hWb hWc hcb hrrx,
      Submodule.starProjection_eq_self_iff.mpr hrx, sub_zero, map_zero] at hb
    exact ⟨rfl, (smul_eq_zero.mp hb).resolve_right fun h => hx0 (by simpa using congrArg r.symm h)⟩
  have hfin : finrank ℂ (span ℂ {x - r x, r x - r (r x)}) = 2 := by
    have hrange : Set.range ![x - r x, r x - r (r x)] = {x - r x, r x - r (r x)} := by
      ext v
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff]
    have := finrank_span_eq_card hind
    rwa [hrange, Fintype.card_fin] at this
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (hfin.trans hr.2.symm)).symm
  rw [Submodule.span_le]
  rintro _ (rfl | rfl)
  · exact ⟨x, by simp [linMap_apply]⟩
  · exact ⟨r x, by simp [linMap_apply]⟩

/-- Under the hypotheses of `range_eq_span_of_cycle`, the range of `1 - r` lies in
`W_a + W_b + W_c`. -/
theorem range_le_of_cycle (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) :
    LinearMap.range (1 - linMap r) ≤ sSup {Wa, Wb, Wc} := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => h𝒲.bot_notMem (h ▸ hWa))
  have hrx : r x ∈ Wb := hrab ▸ ⟨x, hx, rfl⟩
  have hrrx : r (r x) ∈ Wc := hrbc ▸ ⟨r x, hrx, rfl⟩
  rw [range_eq_span_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc hx hx0,
    Submodule.span_le]
  have ha : Wa ≤ sSup {Wa, Wb, Wc} := le_sSup (Set.mem_insert _ _)
  have hb : Wb ≤ sSup {Wa, Wb, Wc} := le_sSup (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hc : Wc ≤ sSup {Wa, Wb, Wc} :=
    le_sSup (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rintro _ (rfl | rfl)
  · exact Submodule.sub_mem _ (ha hx) (hb hrx)
  · exact Submodule.sub_mem _ (hb hrx) (hc hrrx)

/-- Under the hypotheses of `range_eq_span_of_cycle`, `r` fixes every member other than `W_a`,
`W_b`, `W_c` pointwise. -/
theorem apply_eq_of_cycle (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) {W : Submodule ℂ V} (hW : W ∈ 𝒲) (h1 : W ≠ Wa)
    (h2 : W ≠ Wb) (h3 : W ≠ Wc) {y : V} (hy : y ∈ W) : r y = y := by
  refine apply_eq_of_mem_orthogonal ?_
  have hort : W ⟂ sSup {Wa, Wb, Wc} := by
    refine Submodule.isOrtho_sSup_right.mpr fun X hX => ?_
    refine isOrtho_of_isIrreducible hirr h𝒲 hW ?_ ?_
    · rcases hX with rfl | rfl | rfl <;> assumption
    · rcases hX with rfl | rfl | rfl <;> assumption
  exact (hort.mono_right (range_le_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc))
    |>.le hy

/-- Under the hypotheses of `range_eq_span_of_cycle`, `r W_c = W_a`. -/
theorem map_eq_of_cycle (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) : Wc.map (linMap r) = Wa := by
  have inj := map_linMap_injective r
  have hWc' := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hWc
  by_contra h1
  have h2 : Wc.map (linMap r) ≠ Wb := fun h => hca (inj (h.trans hrab.symm))
  have h3 : Wc.map (linMap r) ≠ Wc := fun h => hcb (inj (h.trans hrbc.symm))
  have := map_eq_of_forall_apply_eq fun y hy =>
    apply_eq_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc hWc' h1 h2 h3 hy
  exact h3 (inj this)

/-- **Reflections fixing every line** [Coh80, proof of Theorem 3.6]. If `𝒲` consists of at least
three lines, no symplectic reflection of `G` maps every member onto itself: the range of `1 - r`
would be the sum of the members on which `r` is not the identity, a `J`-stable sum of a nonempty
proper subset of `𝒲`. -/
theorem false_of_forall_map_eq (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1) (h3 : 3 ≤ 𝒲.ncard)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    (hfix : ∀ W ∈ 𝒲, W.map (linMap r) = W) : False := by
  classical
  set 𝒮 := {W | W ∈ 𝒲 ∧ ∃ y ∈ W, r y ≠ y}
  have h𝒮 : 𝒮 ⊆ 𝒲 := fun W hW => hW.1
  set L := LinearMap.range (1 - linMap r)
  have hle : sSup 𝒮 ≤ L := by
    refine sSup_le fun W ⟨hW, y, hy, hry⟩ => ?_
    have hry' : r y ∈ W := hfix W hW ▸ ⟨y, hy, rfl⟩
    have hu : y - r y ≠ 0 := sub_ne_zero.mpr (Ne.symm hry)
    have hW' : W = ℂ ∙ (y - r y) := by
      refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (W.sub_mem hy hry')) ?_).symm
      rw [finrank_span_singleton hu, hdim W hW]
    rw [hW', Submodule.span_singleton_le_iff_mem]
    exact ⟨y, by simp [linMap_apply]⟩
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  have hge : L ≤ sSup 𝒮 := by
    rintro _ ⟨v, rfl⟩
    rw [← sum_starProjection hirr h𝒲 v, map_sum]
    refine Submodule.sum_mem _ fun W _ => ?_
    by_cases hW : (W : Submodule ℂ V) ∈ 𝒮
    · refine le_sSup hW ?_
      have hP := (W : Submodule ℂ V).starProjection_apply_mem v
      have hrP : r ((W : Submodule ℂ V).starProjection v) ∈ (W : Submodule ℂ V) := by
        have : r ((W : Submodule ℂ V).starProjection v) ∈ (W : Submodule ℂ V).map (linMap r) :=
          ⟨_, hP, rfl⟩
        rwa [hfix W W.2] at this
      simpa [linMap_apply] using (W : Submodule ℂ V).sub_mem hP hrP
    · have : ∀ y ∈ (W : Submodule ℂ V), r y = y := by
        intro y hy
        by_contra h
        exact hW ⟨W.2, y, hy, h⟩
      simp [linMap_apply, this _ ((W : Submodule ℂ V).starProjection_apply_mem v)]
  have hLeq : L = sSup 𝒮 := le_antisymm hge hle
  have hst : J.IsStable (sSup 𝒮) := hLeq ▸ isStable_range (hGJ r hrG)
  by_cases hemp : 𝒮.Nonempty
  · by_cases hall : 𝒮 = 𝒲
    · have hL : L = ⊤ := by rw [hLeq, hall, h𝒲.sSup_eq_top]
      have h2 : finrank ℂ V = 2 := by
        rw [← finrank_top ℂ V, ← hL]
        exact hr.2
      have := ncard_le_finrank h𝒲
      omega
    · exact not_isStable_sSup hirr hGJ h𝒲 hprim h𝒮 hemp hall hst
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : L = ⊥ := by rw [hLeq, hemp, sSup_empty]
    have h2 := hr.2
    change finrank ℂ L = 2 at h2
    rw [this, finrank_bot] at h2
    exact absurd h2 (by norm_num)

omit [FiniteDimensional ℂ V] in
theorem exists_apply_ne_of_map_ne {g : V ≃ₗᵢ[ℂ] V} {X : Submodule ℂ V}
    (h : X.map (linMap g) ≠ X) : ∃ y ∈ X, g y ≠ y := by
  by_contra h'
  push Not at h'
  exact h (map_eq_of_forall_apply_eq h')

/-- The facts about a reflection permuting three members cyclically used below: its range lies in
the sum of the three members, it permutes and moves them, and it fixes all other members. -/
theorem cycle_facts (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) :
    LinearMap.range (1 - linMap r) ≤ sSup {Wa, Wb, Wc} ∧
      (∀ X ∈ ({Wa, Wb, Wc} : Set (Submodule ℂ V)),
        X.map (linMap r) ∈ ({Wa, Wb, Wc} : Set (Submodule ℂ V)) ∧ X.map (linMap r) ≠ X) ∧
      ∀ X ∈ 𝒲, X ∉ ({Wa, Wb, Wc} : Set (Submodule ℂ V)) → X.map (linMap r) = X := by
  have hrca := map_eq_of_cycle hirr h𝒲 hrG hr hWa hWb hWc hab hca hcb hrab hrbc
  refine ⟨range_le_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc, ?_, ?_⟩
  · rintro X (rfl | rfl | rfl)
    · exact ⟨hrab ▸ Or.inr (Or.inl rfl), hrab ▸ Ne.symm hab⟩
    · exact ⟨hrbc ▸ Or.inr (Or.inr rfl), hrbc ▸ hcb⟩
    · exact ⟨hrca ▸ Or.inl rfl, hrca ▸ Ne.symm hca⟩
  · intro X hX hXS
    refine map_eq_of_forall_apply_eq fun y hy =>
      apply_eq_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc hX ?_ ?_ ?_ hy
    · exact fun h => hXS (Or.inl h)
    · exact fun h => hXS (Or.inr (Or.inl h))
    · exact fun h => hXS (Or.inr (Or.inr h))

/-- **No reflection permutes three lines cyclically if there are more than four lines**
[Coh80, proof of Theorem 3.6]. Let `𝒲` be a system of lines with the least number of members, and
let `r ∈ G` be a symplectic reflection permuting three members `W_a, W_b, W_c` cyclically. Then
`𝒲` has at most four members.

By minimality, some translate `S'` of `S = {W_a, W_b, W_c}` meets `S` without being equal to it;
`S'` belongs to the conjugate `q` of `r`. If `S` and `S'` share two members, apply
`union_eq_of_overlap` to `r` and `q`. If they share one member `E`, apply it to `q` and `r q r⁻¹`,
whose supports share the two members of `S' \ S`. -/
theorem ncard_le_four_of_cycle (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) : 𝒲.ncard ≤ 4 := by
  classical
  by_contra h5
  push Not at h5
  set S : Set (Submodule ℂ V) := {Wa, Wb, Wc}
  have hS : S ⊆ 𝒲 := by rintro _ (rfl | rfl | rfl) <;> assumption
  have hS3 : S.ncard = 3 := Set.ncard_eq_three.mpr ⟨Wa, Wb, Wc, hab, hca.symm, hcb.symm, rfl⟩
  obtain ⟨hLr, hrS, hrfix⟩ := cycle_facts hirr h𝒲 hrG hr hWa hWb hWc hab hca hcb hrab hrbc
  -- A conjugate `q = k r k⁻¹` whose support `S'` meets `S` without being equal to it.
  obtain ⟨k, hkG, hkne, hkmeet⟩ : ∃ k ∈ G, translates S k ≠ S ∧
      ¬ Disjoint (translates S k) S := by
    by_contra hk
    push Not at hk
    refine false_of_dichotomy hirr h𝒲 hmin hS ⟨Wa, Or.inl rfl, Wb, Or.inr (Or.inl rfl), hab⟩
      (fun h => by rw [← h, hS3] at h5; omega) fun g hg h hh => ?_
    have e1 : translates S g = (fun U => U.map (linMap h)) '' translates S (h⁻¹ * g) := by
      rw [← translates_mul, mul_inv_cancel_left]
    have e2 : translates S h = (fun U => U.map (linMap h)) '' S := rfl
    rw [e1, e2]
    by_cases he : translates S (h⁻¹ * g) = S
    · left; rw [he]
    · right
      exact (Set.disjoint_image_iff (map_linMap_injective h)).mpr
        (hk _ (G.mul_mem (G.inv_mem hh) hg) he)
  have injk := map_linMap_injective k
  set A := Wa.map (linMap k)
  set B := Wb.map (linMap k)
  set C := Wc.map (linMap k)
  have hA : A ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hkG hWa
  have hB : B ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hkG hWb
  have hC : C ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hkG hWc
  set S' : Set (Submodule ℂ V) := {A, B, C}
  have hS'eq : translates S k = S' := by
    simp only [S, S', translates, Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [hS'eq] at hkne hkmeet
  set q := k * r * k⁻¹
  have hqG : q ∈ G := G.mul_mem (G.mul_mem hkG hrG) (G.inv_mem hkG)
  have hq : IsSymplecticReflection (linMap q) := isSymplecticReflection_conj k hr
  have hAB : A ≠ B := fun h => hab (injk h)
  have hCA : C ≠ A := fun h => hca (injk h)
  have hCB : C ≠ B := fun h => hcb (injk h)
  have hqAB : A.map (linMap q) = B := map_linMap_conj rfl hrab rfl
  have hqBC : B.map (linMap q) = C := map_linMap_conj rfl hrbc rfl
  obtain ⟨hLq, hqS, hqfix⟩ := cycle_facts hirr h𝒲 hqG hq hA hB hC hAB hCA hCB hqAB hqBC
  have hS'sub : S' ⊆ 𝒲 := by rintro _ (rfl | rfl | rfl) <;> assumption
  have hS'3 : S'.ncard = 3 := Set.ncard_eq_three.mpr ⟨A, B, C, hAB, hCA.symm, hCB.symm, rfl⟩
  have hfS : S.Finite := Set.toFinite S
  have hfS' : S'.Finite := Set.toFinite S'
  -- A member of `S'` outside `S`.
  obtain ⟨D, hDS', hDS⟩ : ∃ D ∈ S', D ∉ S := by
    by_contra h
    push Not at h
    exact hkne (Set.eq_of_subset_of_ncard_le h (by rw [hS3, hS'3]) hfS)
  have hun := Set.ncard_union_add_ncard_inter S S' hfS hfS'
  have hmeet : 1 ≤ (S ∩ S').ncard := by
    obtain ⟨E, hE⟩ := Set.not_disjoint_iff_nonempty_inter.mp (by rwa [disjoint_comm] at hkmeet)
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (hfS.inter_of_left _)).mpr ⟨E, hE⟩).ne'
  by_cases h2 : 2 ≤ (S ∩ S').ncard
  · -- `S` and `S'` share two members.
    obtain ⟨y, hy, hqy⟩ := exists_apply_ne_of_map_ne (hqS D hDS').2
    have := union_eq_of_overlap hirr hGJ h𝒲 hprim hdim hrG hr hqG hS hS'sub hLr hLq
      (by omega) (hS'sub hDS') hDS hy hqy
    have := Set.ncard_le_ncard this.symm.subset (hfS.union hfS')
    omega
  · -- `S` and `S'` share one member `E`; use `q` and `q' = r q r⁻¹`.
    have h1 : (S ∩ S').ncard = 1 := by omega
    obtain ⟨E, hE⟩ := Set.ncard_eq_one.mp h1
    have hES : E ∈ S := (hE ▸ Set.mem_singleton E : E ∈ S ∩ S').1
    have hES' : E ∈ S' := (hE ▸ Set.mem_singleton E : E ∈ S ∩ S').2
    have injr := map_linMap_injective r
    set q' := r * q * r⁻¹
    have hq'G : q' ∈ G := G.mul_mem (G.mul_mem hrG hqG) (G.inv_mem hrG)
    have hq' : IsSymplecticReflection (linMap q') := isSymplecticReflection_conj r hq
    set S'' : Set (Submodule ℂ V) := {A.map (linMap r), B.map (linMap r), C.map (linMap r)}
    obtain ⟨hLq', hq'S, -⟩ := cycle_facts hirr h𝒲 hq'G hq'
      (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hA)
      (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hB)
      (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hC) (fun h => hAB (injr h))
      (fun h => hCA (injr h)) (fun h => hCB (injr h)) (map_linMap_conj rfl hqAB rfl)
      (map_linMap_conj rfl hqBC rfl)
    have hS''sub : S'' ⊆ 𝒲 := by
      rintro _ (rfl | rfl | rfl) <;> exact ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG ‹_›
    have hfS'' : S''.Finite := Set.toFinite S''
    have hS''3 : S''.ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))
    -- The members of `S' \ S` are fixed by `r`, so they lie in `S''`.
    have hdiff : S' \ S ⊆ S' ∩ S'' := by
      rintro X ⟨hX', hXS⟩
      refine ⟨hX', ?_⟩
      have hXr : X.map (linMap r) = X := hrfix X (hS'sub hX') hXS
      rcases hX' with rfl | rfl | rfl
      · exact hXr ▸ Or.inl rfl
      · exact hXr ▸ Or.inr (Or.inl rfl)
      · exact hXr ▸ Or.inr (Or.inr rfl)
    have hdiff2 : (S' \ S).ncard = 2 := by
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard S' S hfS'
      rw [Set.inter_comm] at this
      omega
    have hinter : 2 ≤ (S' ∩ S'').ncard := by
      rw [← hdiff2]
      exact Set.ncard_le_ncard hdiff (hfS'.inter_of_left _)
    have hun' := Set.ncard_union_add_ncard_inter S' S'' hfS' hfS''
    -- `r E` lies in `S''` but not in `S'`.
    obtain ⟨hrES, hrEne⟩ := hrS E hES
    have hrES'' : E.map (linMap r) ∈ S'' := by
      rcases hES' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hrES' : E.map (linMap r) ∉ S' := by
      intro h
      have : E.map (linMap r) ∈ S ∩ S' := ⟨hrES, h⟩
      rw [hE] at this
      exact hrEne this
    obtain ⟨y, hy, hq'y⟩ := exists_apply_ne_of_map_ne (hq'S _ hrES'').2
    have := union_eq_of_overlap hirr hGJ h𝒲 hprim hdim hqG hq hq'G hS'sub hS''sub hLq hLq'
      (by omega) (hS''sub hrES'') hrES' hy hq'y
    have := Set.ncard_le_ncard this.symm.subset
      (hfS'.union hfS'')
    omega

/-- **Real groups are not quaternionic** (compare [Coh80, Proposition 1.2 and the proof of
Lemma 3.5 (iii)]). Let `G` be generated by symplectic reflections and act irreducibly on `V`.
Then there is no orthonormal basis of `V` in which all symplectic reflections of `G` have real
matrices.

Otherwise coordinatewise complex conjugation `C` commutes with `G`, so the linear map `J C`
commutes with `G` and is a scalar `λ` by Schur's lemma. Then `J = λ C` and `J² = |λ|² ≠ -1`. -/
theorem false_of_real (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) [Nontrivial V] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ V)
    (hreal : ∀ p ∈ G, IsSymplecticReflection (linMap p) → ∀ i j,
      starRingEnd ℂ ⟪b j, p (b i)⟫_ℂ = ⟪b j, p (b i)⟫_ℂ) : False := by
  classical
  have hGJ := hG.2.1
  let C : V → V := fun v => ∑ i, starRingEnd ℂ ⟪b i, v⟫_ℂ • b i
  have hbC : ∀ j v, ⟪b j, C v⟫_ℂ = starRingEnd ℂ ⟪b j, v⟫_ℂ := fun j v =>
    b.orthonormal.inner_right_fintype _ j
  have hext : ∀ x y : V, (∀ j, ⟪b j, x⟫_ℂ = ⟪b j, y⟫_ℂ) → x = y := fun x y h => by
    rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [h]
  have hCC : ∀ v, C (C v) = v := fun v => hext _ _ fun j => by rw [hbC, hbC, Complex.conj_conj]
  have hCadd : ∀ v w, C (v + w) = C v + C w := fun v w => hext _ _ fun j => by
    rw [inner_add_right, hbC, hbC, hbC, inner_add_right, map_add]
  have hCsmul : ∀ (c : ℂ) v, C (c • v) = starRingEnd ℂ c • C v := fun c v => hext _ _ fun j => by
    rw [inner_smul_right, hbC, hbC, inner_smul_right, map_mul]
  -- `C` commutes with every element of `G`.
  have hrefl : ∀ p ∈ G, IsSymplecticReflection (linMap p) → ∀ v, C (p v) = p (C v) := by
    intro p hpG hp v
    refine hext _ _ fun k => ?_
    have hpv : ∀ u, ⟪b k, p u⟫_ℂ = ∑ i, ⟪b i, u⟫_ℂ * ⟪b k, p (b i)⟫_ℂ := fun u => by
      conv_lhs => rw [← b.sum_repr' u]
      rw [map_sum, inner_sum]
      simp only [map_smul, inner_smul_right]
    rw [hbC, hpv, hpv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hreal p hpG hp i k, hbC]
  have hcomm : ∀ g ∈ G, ∀ v, C (g v) = g (C v) := by
    intro g hg
    rw [← hG.2.2] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hrefl x hx.1 hx.2
    | one => intro v; rfl
    | mul x y _ _ hx hy => intro v; rw [LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, hx, hy]
    | inv x _ hx =>
      intro v
      have := hx (x⁻¹ v)
      rw [show x (x⁻¹ v) = v from by simp [LinearIsometryEquiv.coe_inv]] at this
      rw [this, show x⁻¹ (x (C (x⁻¹ v))) = C (x⁻¹ v) from by simp [LinearIsometryEquiv.coe_inv]]
  -- `T = J C` is a scalar.
  let T : End ℂ V :=
    { toFun := fun v => J (C v)
      map_add' := fun v w => by rw [hCadd, J.map_add]
      map_smul' := fun c v => by rw [hCsmul, J.map_smul, Complex.conj_conj]; rfl }
  have hTcomm : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute T f := by
    rintro _ ⟨g, hg, rfl⟩
    ext v
    change J (C (g v)) = g (J (C v))
    rw [hcomm g hg, hGJ g hg]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr hTcomm
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hJv : J v = c • C v := by
    have := hc (C v)
    change J (C (C v)) = c • C v at this
    rwa [hCC] at this
  have h := J.map_map v
  rw [hJv, J.map_smul] at h
  have hJCv : J (C v) = c • v := hc v
  rw [hJCv, smul_smul] at h
  have h2 : (starRingEnd ℂ c * c + 1) • v = 0 := by rw [add_smul, one_smul, h, neg_add_cancel]
  have h3 := (smul_eq_zero.mp h2).resolve_right hv0
  rw [mul_comm, Complex.mul_conj] at h3
  have h4 := congrArg Complex.re h3
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at h4
  nlinarith [Complex.normSq_nonneg c]

/-- A vector orthogonal to every member of a system of imprimitivity of an irreducible group is
zero. -/
theorem eq_zero_of_forall_inner (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {v : V}
    (h : ∀ W ∈ 𝒲, ∀ y ∈ W, ⟪v, y⟫_ℂ = 0) : v = 0 := by
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  rw [← sum_starProjection hirr h𝒲 v]
  refine Finset.sum_eq_zero fun W _ => (starProjection_apply_eq_zero_iff _).mpr fun y hy => ?_
  rw [← inner_conj_symm, h W W.2 y hy, map_zero]

theorem eq_span_of_mem {W : Submodule ℂ V} (hW : finrank ℂ W = 1) {e : V} (he : e ∈ W)
    (he0 : e ≠ 0) : W = ℂ ∙ e :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
    (by rw [finrank_span_singleton he0, hW])).symm

omit [FiniteDimensional ℂ V] in
theorem inner_map_antisymm (x y : V) : ⟪J x, y⟫_ℂ = -⟪J y, x⟫_ℂ := by
  have h := J.symplecticForm_isAlt (x + y)
  simp only [QuaternionicStructure.symplecticForm_apply, J.map_add, inner_add_left,
    inner_add_right] at h
  have hx := J.symplecticForm_isAlt x
  have hy := J.symplecticForm_isAlt y
  simp only [QuaternionicStructure.symplecticForm_apply] at hx hy
  rw [hx, hy, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **Four lines and a reflection of order three** [Coh80, Lemma 3.5 (iii)]. Let `𝒲` be a system
of four lines with the least number of members, and let `r ∈ G` permute three members cyclically.
This is impossible.

Choose unit vectors `x_a ∈ W_a`, `x_b = r x_a`, `x_c = r x_b` and `x_d ∈ W_d`. Invariance of the
symplectic form under `r` gives `r x_c = x_a` and shows that, after rescaling `x_d`, all values
`⟪J x_h, x_k⟫` (`h ≠ k`) are nonzero real multiples of one number `w`. No reflection of `G`
interchanges two lines (`not_isSwapped`) or fixes all lines (`false_of_forall_map_eq`), so every
reflection permutes three lines cyclically and fixes the fourth pointwise; invariance of the
symplectic form then forces its matrix to be real. This contradicts `false_of_real`. -/
theorem false_of_cycle_of_ncard_eq_four (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard)
    (hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1) (h4 : 𝒲.ncard = 4)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r))
    {Wa Wb Wc : Submodule ℂ V} (hWa : Wa ∈ 𝒲) (hWb : Wb ∈ 𝒲) (hWc : Wc ∈ 𝒲) (hab : Wa ≠ Wb)
    (hca : Wc ≠ Wa) (hcb : Wc ≠ Wb) (hrab : Wa.map (linMap r) = Wb)
    (hrbc : Wb.map (linMap r) = Wc) : False := by
  classical
  have hGJ := hG.2.1
  have hJ := hprim 𝒲 h𝒲
  have hω : ∀ g ∈ G, ∀ x y, ⟪J (g x), g y⟫_ℂ = ⟪J x, y⟫_ℂ := fun g hg x y => by
    rw [hGJ g hg, LinearIsometryEquiv.inner_map_map]
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have hne : ∀ W ∈ 𝒲, W ≠ ⊥ := fun W hW h => h𝒲.bot_notMem (h ▸ hW)
  -- The fourth member.
  have h3le : ({Wa, Wb, Wc} : Set (Submodule ℂ V)).ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
    (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))
  obtain ⟨Wd, hWd, hWdn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := 𝒲)
    (lt_of_le_of_lt h3le (by omega))
  have hda : Wd ≠ Wa := fun h => hWdn (Or.inl h)
  have hdb : Wd ≠ Wb := fun h => hWdn (Or.inr (Or.inl h))
  have hdc : Wd ≠ Wc := fun h => hWdn (Or.inr (Or.inr h))
  have hall : ∀ W ∈ 𝒲, W = Wa ∨ W = Wb ∨ W = Wc ∨ W = Wd := by
    intro W hW
    by_contra h
    push Not at h
    have hsub : ({W, Wa, Wb, Wc, Wd} : Set (Submodule ℂ V)) ⊆ 𝒲 := by
      rintro _ (rfl | rfl | rfl | rfl | rfl) <;> assumption
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_insert_of_notMem (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2]),
      Set.ncard_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
      Set.ncard_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
      Set.ncard_pair (Ne.symm hdc)] at this
    omega
  have hrfix : ∀ y ∈ Wd, r y = y := fun y hy =>
    apply_eq_of_cycle hirr h𝒲 hr hWa hWb hWc hab hca hcb hrab hrbc hWd hda hdb hdc hy
  have hrca := map_eq_of_cycle hirr h𝒲 hrG hr hWa hWb hWc hab hca hcb hrab hrbc
  -- Unit vectors.
  have hunit : ∀ W ∈ 𝒲, ∃ x ∈ W, ‖x‖ = 1 := by
    intro W hW
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne W hW)
    refine ⟨((‖x‖ : ℂ)⁻¹) • x, W.smul_mem _ hx, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  obtain ⟨xa, hxa, hxa1⟩ := hunit Wa hWa
  obtain ⟨xd, hxd, hxd1⟩ := hunit Wd hWd
  set xb := r xa
  set xc := r xb
  have hxb : xb ∈ Wb := hrab ▸ ⟨xa, hxa, rfl⟩
  have hxc : xc ∈ Wc := hrbc ▸ ⟨xb, hxb, rfl⟩
  have hn0 : ∀ x : V, ‖x‖ = 1 → x ≠ 0 := fun x h h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
  have hxa0 := hn0 xa hxa1
  have hxd0 := hn0 xd hxd1
  have hxb1 : ‖xb‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hxa1]
  have hxc1 : ‖xc‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hxb1]
  have hspa := eq_span_of_mem (hdim Wa hWa) hxa hxa0
  have hspd := eq_span_of_mem (hdim Wd hWd) hxd hxd0
  -- `r x_c = θ x_a`.
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ • xa = r xc := by
    have : r xc ∈ Wa := hrca ▸ ⟨xc, hxc, rfl⟩
    rw [hspa] at this
    exact Submodule.mem_span_singleton.mp this
  set w := ⟪J xa, xb⟫_ℂ
  set s := ⟪J xd, xa⟫_ℂ
  have hwbc : ⟪J xb, xc⟫_ℂ = w := hω r hrG xa xb
  have hsb : ⟪J xd, xb⟫_ℂ = s :=
    calc ⟪J xd, xb⟫_ℂ = ⟪J (r xd), r xa⟫_ℂ := by rw [hrfix xd hxd]
      _ = s := hω r hrG xd xa
  have hsc : ⟪J xd, xc⟫_ℂ = s :=
    calc ⟪J xd, xc⟫_ℂ = ⟪J (r xd), r xb⟫_ℂ := by rw [hrfix xd hxd]
      _ = ⟪J xd, xb⟫_ℂ := hω r hrG xd xb
      _ = s := hsb
  have hsc' : ⟪J xd, xc⟫_ℂ = θ * s :=
    calc ⟪J xd, xc⟫_ℂ = ⟪J (r xd), r xc⟫_ℂ := (hω r hrG xd xc).symm
      _ = ⟪J xd, θ • xa⟫_ℂ := by rw [hrfix xd hxd, hθ]
      _ = θ * s := inner_smul_right _ _ _
  -- `s ≠ 0`.
  have hline : ∀ W ∈ 𝒲, ∀ e ∈ W, e ≠ 0 → ∀ v : V, ⟪v, e⟫_ℂ = 0 → ∀ y ∈ W, ⟪v, y⟫_ℂ = 0 := by
    intro W hW e he he0 v hv y hy
    rw [eq_span_of_mem (hdim W hW) he he0] at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_right, hv, mul_zero]
  have hxb0 := hn0 xb hxb1
  have hxc0 := hn0 xc hxc1
  have hJne : ∀ x : V, x ≠ 0 → J x ≠ 0 := fun x hx h => hx (by simpa using congrArg J h)
  have hs0 : s ≠ 0 := by
    intro hs
    refine hJne xd hxd0 (eq_zero_of_forall_inner hirr h𝒲 fun W hW => ?_)
    rcases hall W hW with rfl | rfl | rfl | rfl
    · exact hline _ hW xa hxa hxa0 _ hs
    · exact hline _ hW xb hxb hxb0 _ (hsb.trans hs)
    · exact hline _ hW xc hxc hxc0 _ (hsc.trans hs)
    · exact hline _ hW xd hxd hxd0 _ (J.symplecticForm_isAlt xd)
  have hθ1 : θ = 1 := by
    have := hsc.symm.trans hsc'
    have h' : (θ - 1) * s = 0 := by rw [sub_mul, ← this, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hs0)
  have hrxc : r xc = xa := by rw [← hθ, hθ1, one_smul]
  have hwca : ⟪J xc, xa⟫_ℂ = w := by rw [← hrxc, hω r hrG, hwbc]
  -- `w ≠ 0`: otherwise `J W_a = W_d`.
  have hw0 : w ≠ 0 := by
    intro hw
    have hJxa : J xa ∈ Wd := by
      have h0 : ∀ W ∈ 𝒲, W ≠ Wd → W.starProjection (J xa) = 0 := by
        intro W hW hWd'
        refine (starProjection_apply_eq_zero_iff _).mpr fun y hy => ?_
        rw [← inner_conj_symm]
        suffices ⟪J xa, y⟫_ℂ = 0 by rw [this, map_zero]
        rcases hall W hW with rfl | rfl | rfl | rfl
        · exact hline _ hW xa hxa hxa0 _ (J.symplecticForm_isAlt xa) y hy
        · exact hline _ hW xb hxb hxb0 _ hw y hy
        · exact hline _ hW xc hxc hxc0 _ (by rw [inner_map_antisymm, hwca, hw, neg_zero]) y hy
        · exact absurd rfl hWd'
      have : Fintype 𝒲 := hfin.fintype
      rw [← sum_starProjection hirr h𝒲 (J xa), Finset.sum_eq_single ⟨Wd, hWd⟩]
      · exact Wd.starProjection_apply_mem _
      · intro W _ hW
        exact h0 W W.2 fun h => hW (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJWa : J.mapSubmodule Wa = Wd := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [J.finrank_mapSubmodule, hdim Wa hWa,
        hdim Wd hWd])
      rintro _ ⟨y, hy, rfl⟩
      rw [hspa] at hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [J.map_smul]
      exact Wd.smul_mem _ hJxa
    have := eq_pair_of_mapSubmodule_mem hirr hGJ h𝒲 hprim hWa (hJWa ▸ hWd)
    rw [hJWa] at this
    have : Wb ∈ ({Wa, Wd} : Set (Submodule ℂ V)) := this ▸ hWb
    rcases this with h | h
    · exact hab h.symm
    · exact hdb h.symm
  -- Rescale `x_d` so that `⟪J e_d, x_a⟫ = w ρ` with `ρ` real.
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  set μ : ℂ := w * starRingEnd ℂ s / ((‖w‖ * ‖s‖ : ℝ) : ℂ)
  have hμ1 : ‖μ‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hs0))]
    exact div_self (mul_ne_zero hwn hsn)
  set ed := μ • xd
  have hed : ed ∈ Wd := Wd.smul_mem _ hxd
  have hed1 : ‖ed‖ = 1 := by rw [norm_smul, hμ1, hxd1, one_mul]
  set ρ : ℝ := ‖s‖ / ‖w‖
  have hρ0 : ρ ≠ 0 := div_ne_zero hsn hwn
  have hμs : μ * s = w * ρ := by
    have h1 : μ * s = w * (starRingEnd ℂ s * s) / ((‖w‖ * ‖s‖ : ℝ) : ℂ) := by
      simp only [μ]; ring
    rw [h1, Complex.conj_mul']
    simp only [ρ]
    push_cast
    have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn
    have : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast hsn
    field_simp
  have hedx : ∀ x, ⟪J ed, x⟫_ℂ = μ * ⟪J xd, x⟫_ℂ := fun x => by
    rw [J.map_smul, inner_smul_left, Complex.conj_conj]
  have hda' : ⟪J ed, xa⟫_ℂ = w * ρ := by rw [hedx, hμs]
  have hdb' : ⟪J ed, xb⟫_ℂ = w * ρ := by rw [hedx, hsb, hμs]
  have hdc' : ⟪J ed, xc⟫_ℂ = w * ρ := by rw [hedx, hsc, hμs]
  -- The orthonormal basis `e`.
  let e : Submodule ℂ V → V := fun W =>
    if W = Wa then xa else if W = Wb then xb else if W = Wc then xc else ed
  have hea : e Wa = xa := by simp [e]
  have heb : e Wb = xb := by simp [e, hab.symm]
  have hec : e Wc = xc := by simp [e, hca, hcb]
  have hed' : e Wd = ed := by simp [e, hda, hdb, hdc]
  have hemem : ∀ W ∈ 𝒲, e W ∈ W ∧ ‖e W‖ = 1 := by
    intro W hW
    rcases hall W hW with rfl | rfl | rfl | rfl
    · rw [hea]; exact ⟨hxa, hxa1⟩
    · rw [heb]; exact ⟨hxb, hxb1⟩
    · rw [hec]; exact ⟨hxc, hxc1⟩
    · rw [hed']; exact ⟨hed, hed1⟩
  have hesp : ∀ W ∈ 𝒲, W = ℂ ∙ e W := fun W hW =>
    eq_span_of_mem (hdim W hW) (hemem W hW).1 (hn0 _ (hemem W hW).2)
  have heo : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, ⟪e W', e W⟫_ℂ = if W' = W then 1 else 0 := by
    intro W hW W' hW'
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K, (hemem W' hW').2]
      simp
    · exact inner_eq_zero_of_mem hirr h𝒲 hW' hW h (hemem W' hW').1 (hemem W hW).1
  -- All values `⟪J e_h, e_k⟫` are real multiples of `w`, nonzero off the diagonal.
  have halt : ∀ x : V, ⟪J x, x⟫_ℂ = 0 := fun x => J.symplecticForm_isAlt x
  have hneg : ∀ x y : V, ∀ t : ℝ, ⟪J x, y⟫_ℂ = w * t → ⟪J y, x⟫_ℂ = w * ((-t : ℝ) : ℂ) :=
    fun x y t h => by rw [inner_map_antisymm, h]; push_cast; ring
  have hab' : ⟪J xa, xb⟫_ℂ = w * ((1 : ℝ) : ℂ) := by simp [w]
  have hbc' : ⟪J xb, xc⟫_ℂ = w * ((1 : ℝ) : ℂ) := by rw [hwbc]; simp
  have hca' : ⟪J xc, xa⟫_ℂ = w * ((1 : ℝ) : ℂ) := by rw [hwca]; simp
  have hdiag : ∀ x : V, ⟪J x, x⟫_ℂ = w * ((0 : ℝ) : ℂ) := fun x => by rw [halt]; simp
  have ht : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, ∃ t : ℝ, ⟪J (e W), e W'⟫_ℂ = w * t ∧ (W ≠ W' → t ≠ 0) := by
    intro W hW W' hW'
    rcases hall W hW with rfl | rfl | rfl | rfl <;> rcases hall W' hW' with rfl | rfl | rfl | rfl <;>
      simp only [hea, heb, hec, hed']
    · exact ⟨0, hdiag _, fun h => absurd rfl h⟩
    · exact ⟨1, hab', fun _ => one_ne_zero⟩
    · exact ⟨-1, hneg _ _ _ hca', fun _ => by norm_num⟩
    · exact ⟨-ρ, hneg _ _ _ hda', fun _ => neg_ne_zero.mpr hρ0⟩
    · exact ⟨-1, hneg _ _ _ hab', fun _ => by norm_num⟩
    · exact ⟨0, hdiag _, fun h => absurd rfl h⟩
    · exact ⟨1, hbc', fun _ => one_ne_zero⟩
    · exact ⟨-ρ, hneg _ _ _ hdb', fun _ => neg_ne_zero.mpr hρ0⟩
    · exact ⟨1, hca', fun _ => one_ne_zero⟩
    · exact ⟨-1, hneg _ _ _ hbc', fun _ => by norm_num⟩
    · exact ⟨0, hdiag _, fun h => absurd rfl h⟩
    · exact ⟨-ρ, hneg _ _ _ hdc', fun _ => neg_ne_zero.mpr hρ0⟩
    · exact ⟨ρ, hda', fun _ => hρ0⟩
    · exact ⟨ρ, hdb', fun _ => hρ0⟩
    · exact ⟨ρ, hdc', fun _ => hρ0⟩
    · exact ⟨0, hdiag _, fun h => absurd rfl h⟩
  -- Every reflection of `G` has a real matrix.
  have hreal : ∀ p ∈ G, IsSymplecticReflection (linMap p) → ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲,
      starRingEnd ℂ ⟪e W', p (e W)⟫_ℂ = ⟪e W', p (e W)⟫_ℂ := by
    intro p hpG hp W hW W' hW'
    obtain ⟨W₁, hW₁, hW₁m⟩ : ∃ W₁ ∈ 𝒲, W₁.map (linMap p) ≠ W₁ := by
      by_contra h
      push Not at h
      exact false_of_forall_map_eq hirr hGJ h𝒲 hprim hdim (by omega) hpG hp h
    set W₂ := W₁.map (linMap p)
    have hW₂ : W₂ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hpG hW₁
    have hW₂m : W₂.map (linMap p) ≠ W₁ := fun h =>
      not_isSwapped hirr hGJ h𝒲 hprim hmin hdim (by omega) hW₁ hW₂ (Ne.symm hW₁m)
        ⟨p, hpG, hp, rfl, h⟩
    set W₃ := W₂.map (linMap p)
    have hW₃ : W₃ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hpG hW₂
    have hW₃₂ : W₃ ≠ W₂ := fun h => hW₁m (map_linMap_injective p h)
    have h3le' : ({W₁, W₂, W₃} : Set (Submodule ℂ V)).ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))
    obtain ⟨M, hM, hMn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := 𝒲)
      (lt_of_le_of_lt h3le' (by omega))
    have hpM : ∀ y ∈ M, p y = y := fun y hy =>
      apply_eq_of_cycle hirr h𝒲 hp hW₁ hW₂ hW₃ (Ne.symm hW₁m) hW₂m hW₃₂ rfl rfl hM
        (fun h => hMn (Or.inl h)) (fun h => hMn (Or.inr (Or.inl h)))
        (fun h => hMn (Or.inr (Or.inr h))) hy
    have hMm : M.map (linMap p) = M := map_eq_of_forall_apply_eq hpM
    set X := W.map (linMap p)
    have hX : X ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hpG hW
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c • e X = p (e W) := by
      have : p (e W) ∈ X := ⟨e W, (hemem W hW).1, rfl⟩
      rw [hesp X hX] at this
      exact Submodule.mem_span_singleton.mp this
    have hcreal : starRingEnd ℂ c = c := by
      by_cases hWM : W = M
      · subst hWM
        have hXW : X = W := hMm
        rw [hXW, hpM _ (hemem W hW).1] at hc
        have : (c - 1) • e W = 0 := by rw [sub_smul, one_smul, hc, sub_self]
        have hc1 := (smul_eq_zero.mp this).resolve_right (hn0 _ (hemem W hW).2)
        rw [sub_eq_zero.mp hc1, map_one]
      · have hXM : X ≠ M := fun h => hWM (map_linMap_injective p (h.trans hMm.symm))
        obtain ⟨t₁, ht₁, -⟩ := ht W hW M hM
        obtain ⟨t₂, ht₂, ht₂0⟩ := ht X hX M hM
        have key : c * (w * t₂) = w * t₁ := by
          rw [← ht₁, ← ht₂, ← hω p hpG (e W) (e M), ← hc, hpM _ (hemem M hM).1, J.map_smul,
            inner_smul_left, Complex.conj_conj]
        have ht₂0' : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂0 hXM
        have hc' : c = (t₁ : ℂ) / t₂ := by
          field_simp
          have := key
          rw [mul_comm w, ← mul_assoc] at this
          exact mul_right_cancel₀ hw0 (by rw [this]; ring)
        rw [hc', map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [← hc, inner_smul_right, heo X hX W' hW', map_mul, hcreal]
    split_ifs <;> simp
  -- The contradiction.
  have : Fintype 𝒲 := hfin.fintype
  let e' : 𝒲 → V := fun W => e W
  have hon : Orthonormal ℂ e' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [heo j j.2 i i.2]
    simp only [Subtype.ext_iff]
  have hsp : ⊤ ≤ span ℂ (Set.range e') := by
    rw [← h𝒲.sSup_eq_top]
    refine sSup_le fun W hW => ?_
    rw [hesp W hW]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨W, hW⟩, rfl⟩)
  have : Nontrivial V := ⟨⟨xa, 0, hxa0⟩⟩
  refine false_of_real hG hirr (OrthonormalBasis.mk hon hsp) fun p hpG hp i j => ?_
  rw [OrthonormalBasis.coe_mk]
  exact hreal p hpG hp i i.2 j j.2

/-! ### The theorem -/

/-- In a system of imprimitivity `{W, W'}` with two members of an irreducible group whose members
are not all `J`-stable, `J` maps `W` into `W'`: the members are isotropic for the symplectic form
(`inner_map_eq_zero_of_mem`) and orthogonal to each other. -/
theorem map_mem_of_eq_pair (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hJ : ¬ ∀ W ∈ 𝒲, J.IsStable W) {W W' : Submodule ℂ V} (h2 : 𝒲 = {W, W'}) (hne : W ≠ W')
    {y : V} (hy : y ∈ W) : J y ∈ W' := by
  have hW : W ∈ 𝒲 := h2 ▸ Or.inl rfl
  have hW' : W' ∈ 𝒲 := h2 ▸ Or.inr rfl
  have htop : W ⊔ W' = ⊤ := by rw [← sSup_pair, ← h2]; exact h𝒲.sSup_eq_top
  have hmem : J y ∈ W ⊔ W' := by rw [htop]; exact mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have h1 : ⟪J y, a⟫_ℂ = 0 := inner_map_eq_zero_of_mem hirr hGJ h𝒲 hJ hW hy ha
  have h2' : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_of_mem hirr h𝒲 hW' hW (Ne.symm hne) hb ha
  rw [← hab, inner_add_left, h2', add_zero] at h1
  rw [← hab, inner_self_eq_zero.mp h1, zero_add]
  exact hb

/-- **Primitive groups with imprimitive complexification** (the first part of
[Coh80, Theorem 3.6]). Let `G` be a symplectic reflection group for `J` which acts irreducibly on
`V` as a complex space and is primitive over the quaternions: no system of imprimitivity consists
of `J`-stable subspaces. Then every system of imprimitivity `𝒲` of `G` over `ℂ` with the least
number of members has the form `{W, J W}`.

If `𝒲` has two members, `J` interchanges them (`map_mem_of_eq_pair`). Suppose that `𝒲` has at
least three members. Planes are excluded by `ncard_le_two_of_finrank_eq_two`. For lines, a
reflection moving a line either interchanges two lines, which `not_isSwapped` excludes, or permutes
three lines cyclically; then `𝒲` has three or four members (`ncard_le_four_of_cycle`). Three lines
span a space of odd dimension, which is not `J`-stable, and four lines are excluded by
`false_of_cycle_of_ncard_eq_four`.

Cohen's proof treats reflections interchanging two pairs of lines by a different argument, which
has a gap; see the manual. -/
theorem exists_eq_pair (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hmin : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      𝒲.ncard ≤ 𝒲'.ncard) :
    ∃ W ∈ 𝒲, 𝒲 = {W, J.mapSubmodule W} := by
  have hJ := hprim 𝒲 h𝒲
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  obtain ⟨W₀, hW₀⟩ : 𝒲.Nonempty := by
    by_contra h
    exact hJ fun W hW => absurd ⟨W, hW⟩ h
  have h2 : 2 ≤ 𝒲.ncard := by
    by_contra h
    have h1 : 𝒲 = {W₀} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hW₀, fun W hW => (Set.ncard_le_one hfin).mp (by omega) W hW W₀ hW₀⟩
    refine hJ fun W hW => ?_
    have : W = ⊤ := by
      rw [← h𝒲.sSup_eq_top, h1, sSup_singleton]
      rw [h1] at hW
      exact hW
    rw [this]
    exact fun x _ => mem_top
  rcases h2.eq_or_lt with h2 | h3
  · obtain ⟨X, Y, hXY, hXY'⟩ := Set.ncard_eq_two.mp h2.symm
    refine ⟨X, by rw [hXY']; exact Or.inl rfl, ?_⟩
    have hJX : J.mapSubmodule X = Y := by
      ext v
      rw [J.mem_mapSubmodule]
      constructor
      · intro h
        have := map_mem_of_eq_pair hirr hGJ h𝒲 hJ hXY' hXY h
        rwa [J.map_map, neg_mem_iff] at this
      · exact map_mem_of_eq_pair hirr hGJ h𝒲 hJ (hXY'.trans (Set.pair_comm X Y)) (Ne.symm hXY)
    rw [hJX]
    exact hXY'
  exfalso
  have hd : ∀ W ∈ 𝒲, finrank ℂ W = finrank ℂ W₀ := by
    intro W hW
    obtain ⟨g, -, rfl⟩ := exists_map_eq_of_isIrreducible hirr h𝒲 hW₀ hW
    exact LinearEquiv.finrank_map_eq g.toLinearEquiv W₀
  have hpos : 0 < finrank ℂ W₀ := Nat.pos_of_ne_zero fun h =>
    h𝒲.bot_notMem (Submodule.finrank_eq_zero.mp h ▸ hW₀)
  have hle := finrank_le_two hG hirr h𝒲 hW₀
  obtain h1 | h2 : finrank ℂ W₀ = 1 ∨ finrank ℂ W₀ = 2 := by omega
  · have hdim : ∀ W ∈ 𝒲, finrank ℂ W = 1 := fun W hW => (hd W hW).trans h1
    obtain ⟨W', hW', hne', -⟩ := exists_mem_ne_ne h3 W₀ W₀
    obtain ⟨r, hrG, hr, hrW⟩ := exists_map_ne hG hirr h𝒲 hW₀ hW' hne'
    set W₁ := W₀.map (linMap r)
    have hW₁ : W₁ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW₀
    set W₂ := W₁.map (linMap r)
    have hW₂ : W₂ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW₁
    by_cases h20 : W₂ = W₀
    · exact not_isSwapped hirr hGJ h𝒲 hprim hmin hdim h3 hW₀ hW₁ (Ne.symm hrW)
        ⟨r, hrG, hr, rfl, h20⟩
    have h21 : W₂ ≠ W₁ := fun h => hrW (map_linMap_injective r h)
    have h4 := ncard_le_four_of_cycle hirr hGJ h𝒲 hprim hmin hdim hrG hr hW₀ hW₁ hW₂
      (Ne.symm hrW) h20 h21 rfl rfl
    obtain h3' | h4' : 𝒲.ncard = 3 ∨ 𝒲.ncard = 4 := by omega
    · have hV : finrank ℂ V = 3 := by
        refine le_antisymm ?_ (h3' ▸ ncard_le_finrank h𝒲)
        have := finrank_sSup_le hfin fun W hW => (hdim W hW).le
        rwa [h𝒲.sSup_eq_top, finrank_top, h3'] at this
      have := even_finrank_of_isStable (J := J) (U := ⊤) fun x _ => mem_top
      rw [finrank_top, hV] at this
      exact absurd this (by decide)
    · exact false_of_cycle_of_ncard_eq_four hG hirr h𝒲 hprim hmin hdim h4' hrG hr hW₀ hW₁ hW₂
        (Ne.symm hrW) h20 h21 rfl rfl
  · have := ncard_le_two_of_finrank_eq_two hG hirr hGJ h𝒲 hJ
      (isPreprimitive_toPerm_range hirr h𝒲 hmin) hW₀ h2
    omega

/-- **Rank at most two** ([Coh80, Theorem 3.6]: `n = 2`). Under the hypotheses of
`exists_eq_pair`, if `G` acts imprimitively on `V` as a complex space, then `dim_ℂ V ≤ 4`, that
is, `V` has quaternionic dimension at most `2`. -/
theorem finrank_le_four (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) :
    finrank ℂ V ≤ 4 := by
  classical
  obtain ⟨𝒲₀, h𝒲₀, hmin⟩ : ∃ 𝒲₀, IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲₀ ∧
      ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
        𝒲₀.ncard ≤ 𝒲'.ncard := by
    have hex : ∃ k, ∃ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' ∧
        𝒲'.ncard = k := ⟨_, 𝒲, h𝒲, rfl⟩
    obtain ⟨𝒲₀, h𝒲₀, hk⟩ := Nat.find_spec hex
    exact ⟨𝒲₀, h𝒲₀, fun 𝒲' h𝒲' => hk ▸ Nat.find_min' hex ⟨𝒲', h𝒲', rfl⟩⟩
  obtain ⟨W, hW, heq⟩ := exists_eq_pair hG hirr hGJ hprim h𝒲₀ hmin
  have htop : W ⊔ J.mapSubmodule W = ⊤ := by rw [← sSup_pair, ← heq]; exact h𝒲₀.sSup_eq_top
  have := Submodule.finrank_add_le_finrank_add_finrank W (J.mapSubmodule W)
  rw [htop, finrank_top, J.finrank_mapSubmodule] at this
  have := finrank_le_two hG hirr h𝒲₀ hW
  omega

end SymplecticReflectionGroup
