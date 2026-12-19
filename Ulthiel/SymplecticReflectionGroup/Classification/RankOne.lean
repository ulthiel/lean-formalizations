/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Monomial
public import Ulthiel.LinearAlgebra.UnitaryGroup.PrimitiveRankTwo

/-!
# Symplectic reflection groups of rank one

Let `V` be a quaternionic line, that is, a complex inner product space of dimension `2` with a
quaternionic structure `J`. Every unitary transformation `g ≠ 1` commuting with `J` is a symplectic
reflection, since its fixed space is `J`-stable and therefore `0`. So every finite group `G` of
unitary transformations commuting with `J` is a symplectic reflection group, and it is
symplectically irreducible
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_of_finrank_eq_two`). These are the finite
subgroups of the unit quaternions, which act on `V` by right multiplication [Coh80, Example 1.1].

They are classified up to conjugacy (`SymplecticReflectionGroup.rankOne_classification`):

* If `G` acts reducibly, an invariant line `ℂ u` gives `g u = c u`, and `G` is cyclic: the `c` form
  the group of `m`-th roots of unity, `m = |G|`.
* If `G` acts irreducibly and imprimitively, the two lines of a system of imprimitivity are `ℂ u`
  and `ℂ (J u)`: they are orthogonal because the stabilizer of `ℂ u` contains a non-scalar
  element, and `J u ⊥ u`. After rescaling `u`, some element maps `u ↦ J u`, and `G` consists of the
  maps `u ↦ c u` and `u ↦ c J u` with `c ^ (2m) = 1`, `m ≥ 2`.
* If `G` acts primitively, then `G S` is the model group of type `t ∈ {3, 4, 5}` for some
  orthonormal basis, where `S` is the group of scalars [LT, Theorem 5.14]. A scalar `c` commutes
  with `J` only for `c = ±1`, and `-1 ∈ G` since `|G|` is even; so `G` consists of the elements of
  the model group commuting with `J`, and `|G| = 24, 48, 120`.

Two primitive groups of the same order are conjugate by a unitary transformation commuting with
`J` (`SymplecticReflectionGroup.exists_conj_of_isPrimitive`): a unitary transformation `w` mapping
one orthonormal basis to the other conjugates the model groups, and since a quaternionic structure
on a line is unique up to a scalar (`exists_eq_smul_of_quaternionicStructure`), a scalar multiple
of `w` commutes with `J`.

For a unit vector `u`, a unit quaternion `q` gives the transformation `rmul q` commuting with `J`
with `p u ↦ (p q) u`. A finite subgroup `K` of `ℍˣ` thus corresponds to the group
`quatGroup J u K` of the same order. This gives the classification of the finite subgroups of
`ℍˣ` up to conjugacy (`SymplecticReflectionGroup.finite_subgroup_quaternion`,
`SymplecticReflectionGroup.conj_of_card_eq`): Cohen's `C_m` and `D_m = ⟨C_{2m}, k⟩`, and at most
one conjugacy class for each order in `{24, 48, 120}`. The cyclic case gives `C_m`; the dicyclic
case gives `⟨C_{2m}, j⟩`, which conjugation by `(1 + i)/√2` maps to `D_m`. Cohen's groups `T`,
`O`, `I` represent the three remaining classes (`Ulthiel.SymplecticReflectionGroup.Classification.QuaternionGroups`).

Used for the groups of rank one in the classification (`SymplecticReflectionGroup.classification`)
and for the finite subgroups of `ℍˣ`, which parametrize the groups of higher rank. Cohen states the
list of these subgroups [Coh80, Example 1.1] and refers to Du Val's book for the proof. Here it is
derived from the groups of rank one; apart from [LT, Theorem 5.14], the arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

section Basics

variable (hV : finrank ℂ V = 2)
include hV

/-- A `J`-stable subspace of a quaternionic line is `0` or everything. -/
theorem isStable_eq_bot_or_top {E : Submodule ℂ V} (hE : J.IsStable E) : E = ⊥ ∨ E = ⊤ := by
  by_cases h : E = ⊥
  · exact Or.inl h
  · right
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le E)
      (hV ▸ J.two_le_finrank hE h))

/-- A unit vector of a quaternionic line is a quaternionic frame. -/
theorem isFrame_single {u : V} (hu : ‖u‖ = 1) : J.IsFrame (fun _ : Unit => u) := by
  have hon : Orthonormal ℂ (J.frameVec (fun _ : Unit => u)) := by
    rw [orthonormal_iff_ite]
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩)
    · simp [QuaternionicStructure.frameVec, inner_self_eq_norm_sq_to_K, hu]
    · simp [QuaternionicStructure.frameVec, J.inner_self_map]
    · simp only [QuaternionicStructure.frameVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq,
        ↓reduceIte]
      rw [← inner_conj_symm, J.inner_self_map, map_zero]
    · simp [QuaternionicStructure.frameVec, inner_self_eq_norm_sq_to_K, hu, J.norm_map]
  refine ⟨hon, ?_⟩
  have h2 : finrank ℂ (span ℂ (Set.range (J.frameVec (fun _ : Unit => u)))) = 2 := by
    rw [finrank_span_eq_card hon.linearIndependent]
    simp
  rw [Submodule.eq_top_of_finrank_eq (h2.trans hV.symm)]

/-- A unitary transformation commuting with `J` whose square is `1` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (hg2 : g * g = 1) :
    g = 1 ∨ ∀ v, g v = -v := by
  have hstab : J.IsStable (LinearMap.ker (1 - linMap g)) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, sub_eq_zero] at hx ⊢
    rw [← hgJ, ← hx]
  rcases isStable_eq_bot_or_top hV hstab with h | h
  · right
    intro v
    have hw : v + g v ∈ LinearMap.ker (1 - linMap g) := by
      rw [LinearMap.mem_ker]
      have : g (g v) = v := by
        have := congrArg (fun h : V ≃ₗᵢ[ℂ] V => h v) hg2; simpa using this
      simp [this, add_comm]
    rw [h, Submodule.mem_bot] at hw
    exact eq_neg_of_add_eq_zero_right hw
  · left
    ext v
    have : v ∈ LinearMap.ker (1 - linMap g) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, sub_eq_zero] at this
    exact this.symm

/-- Every unitary transformation `g ≠ 1` of finite order commuting with `J` is a symplectic
reflection. -/
theorem isSymplecticReflection_of_ne_one {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hfin : IsOfFinOrder g) (hg1 : g ≠ 1) : IsSymplecticReflection (linMap g) := by
  refine ⟨(ComplexReflectionGroup.isOfFinOrder_linMap_iff _).mpr hfin, ?_⟩
  rcases isStable_eq_bot_or_top hV (isStable_range hgJ) with h | h
  · exfalso
    apply hg1
    ext v
    have : v - g v ∈ LinearMap.range (1 - linMap g) := ⟨v, by simp⟩
    rw [h, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  · rw [h, finrank_top, hV]

/-- **Rank one.** A finite group of unitary transformations of a quaternionic line commuting with
`J` is a symplectically irreducible symplectic reflection group. -/
theorem isSymplecticReflectionGroup_of_finrank_eq_two {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    IsSymplecticReflectionGroup J G ∧
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  refine ⟨⟨‹_›, hGJ, le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_⟩,
    fun E hE _ => isStable_eq_bot_or_top hV hE⟩
  intro g hg
  by_cases hg1 : g = 1
  · rw [hg1]; exact Subgroup.one_mem _
  · refine Subgroup.subset_closure ⟨hg, isSymplecticReflection_of_ne_one hV (hGJ g hg) ?_ hg1⟩
    exact G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : G))

omit [FiniteDimensional ℂ V] in
/-- A scalar unitary transformation commuting with `J` is `1` or `-1`. -/
theorem scalar_eq_one_or_neg {h : V ≃ₗᵢ[ℂ] V} (hhJ : ∀ x, J (h x) = h (J x)) (hS : h ∈ scalars) :
  h = 1 ∨ ∀ v, h v = -v := by
  obtain ⟨c, hc⟩ := hS
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hJv : J v ≠ 0 := fun h0 => hv (by simpa using congrArg J h0)
  have hcc : starRingEnd ℂ c = c := by
    have := hhJ v
    rw [hc, hc, J.map_smul] at this
    exact smul_left_injective ℂ hJv this
  have hc1 : ‖c‖ = 1 := by
    have := congrArg norm (hc v)
    rw [LinearIsometryEquiv.norm_map, norm_smul] at this
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    field_simp at this
    linarith
  have hre : c = (c.re : ℂ) := by
    apply Complex.ext <;> simp
    have := congrArg Complex.im hcc
    simp at this; linarith
  have hre1 : c.re = 1 ∨ c.re = -1 := by
    have : ‖(c.re : ℂ)‖ = 1 := hre ▸ hc1
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact abs_eq (zero_le_one) |>.mp this
  rcases hre1 with h1 | h1
  · left; ext w; rw [hc, hre, h1]; simp
  · right; intro w; rw [hc, hre, h1]; simp

end Basics

section Cases

variable (hV : finrank ℂ V = 2)
include hV

omit hV [FiniteDimensional ℂ V] in
theorem inner_eq_of_apply {u : V} (hu : ‖u‖ = 1) {g : V ≃ₗᵢ[ℂ] V} {c : ℂ} (hc : g u = c • u) :
    inner ℂ u (g u) = c := by
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp

omit hV [FiniteDimensional ℂ V] in
theorem inner_ne_zero_of_apply {u : V} (hu : ‖u‖ = 1) {g : V ≃ₗᵢ[ℂ] V} {c : ℂ}
    (hc : g u = c • u) : inner ℂ u (g u) ≠ 0 := by
  rw [inner_eq_of_apply hu hc]
  rintro rfl
  rw [zero_smul] at hc
  have := congrArg norm hc
  rw [LinearIsometryEquiv.norm_map, hu, norm_zero] at this
  exact one_ne_zero this

/-- The eigenvalue map `g ↦ ⟪u, g u⟫` on a group fixing the line `ℂ u`. -/
noncomputable def eigenHom (G : Subgroup (V ≃ₗᵢ[ℂ] V)) {u : V} (hu : ‖u‖ = 1)
    (hGu : ∀ g ∈ G, ∃ c : ℂ, g u = c • u) : G →* ℂˣ where
  toFun g := Units.mk0 (inner ℂ u ((g : V ≃ₗᵢ[ℂ] V) u))
    (inner_ne_zero_of_apply hu (hGu g g.2).choose_spec)
  map_one' := by
    refine Units.ext ?_
    simp [inner_self_eq_norm_sq_to_K, hu]
  map_mul' g h := by
    refine Units.ext ?_
    obtain ⟨c, hc⟩ := hGu g g.2
    obtain ⟨d, hd⟩ := hGu h h.2
    have hgh : ((g * h : G) : V ≃ₗᵢ[ℂ] V) u = (c * d) • u := by
      change (g : V ≃ₗᵢ[ℂ] V) ((h : V ≃ₗᵢ[ℂ] V) u) = _
      rw [hd, map_smul, hc, smul_smul, mul_comm]
    simp only [Units.val_mk0, Units.val_mul]
    rw [inner_eq_of_apply hu hgh, inner_eq_of_apply hu hc, inner_eq_of_apply hu hd]

omit hV [FiniteDimensional ℂ V] in
theorem eigenHom_apply (G : Subgroup (V ≃ₗᵢ[ℂ] V)) {u : V} (hu : ‖u‖ = 1)
    (hGu : ∀ g ∈ G, ∃ c : ℂ, g u = c • u) (g : G) :
    (g : V ≃ₗᵢ[ℂ] V) u = ((eigenHom G hu hGu g : ℂˣ) : ℂ) • u := by
  obtain ⟨c, hc⟩ := hGu g g.2
  change _ = inner ℂ u ((g : V ≃ₗᵢ[ℂ] V) u) • u
  rw [inner_eq_of_apply hu hc, hc]

/-- **Reducible groups are cyclic** [Coh80, Example 1.1]. A finite group of unitary
transformations of a quaternionic line commuting with `J` which acts reducibly consists of the
transformations `u ↦ c u` with `c ^ m = 1`, `m = |G|`, for a unit vector `u`. -/
theorem eq_cyclic_of_not_isIrreducible {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hred : ¬ Module.End.IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔
      (∀ x, J (g x) = g (J x)) ∧ ∃ c : ℂ, c ^ Nat.card G = 1 ∧ g u = c • u := by
  unfold Module.End.IsIrreducible at hred
  push Not at hred
  obtain ⟨E, hE, hEbot, hEtop⟩ := hred
  have hE1 : finrank ℂ E = 1 := by
    have h1 : finrank ℂ E ≠ 0 := fun h => hEbot (Submodule.finrank_eq_zero.mp h)
    have h2 : finrank ℂ E ≠ 2 := fun h => hEtop (Submodule.eq_top_of_finrank_eq (h.trans hV.symm))
    have h3 := Submodule.finrank_le E
    omega
  obtain ⟨u, hu, hEu⟩ := ComplexReflectionGroup.exists_norm_eq_one_eq_span hE1
  have hGu : ∀ g ∈ G, ∃ c : ℂ, g u = c • u := by
    intro g hg
    have : g u ∈ E := hE _ ⟨g, hg, rfl⟩ ⟨u, by rw [hEu]; exact Submodule.mem_span_singleton_self u,
      rfl⟩
    rw [hEu] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c, hc.symm⟩
  have hfr := isFrame_single hV (J := J) hu
  set χ := eigenHom G hu hGu
  have hχinj : Function.Injective χ := by
    intro g h hgh
    refine Subtype.ext (LinearIsometryEquiv.ext fun v => hfr.ext_of_comm (hGJ g g.2) (hGJ h h.2)
      (fun _ => ?_) v)
    rw [eigenHom_apply G hu hGu, eigenHom_apply G hu hGu, hgh]
  have hcard : Nat.card χ.range = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective hχinj).toEquiv).symm
  have : Finite χ.range := Finite.of_surjective _ (χ.rangeRestrict_surjective)
  refine ⟨u, hu, fun g => ⟨fun hg => ⟨hGJ g hg, χ ⟨g, hg⟩, ?_, eigenHom_apply G hu hGu ⟨g, hg⟩⟩,
    ?_⟩⟩
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  · rintro ⟨hgJ, c, hc, hgu⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow Nat.card_pos.ne'] at hc
      exact zero_ne_one hc
    have hmem : Units.mk0 c hc0 ∈ χ.range := by
      rw [ComplexReflectionGroup.mem_iff_pow_card_eq_one, hcard]
      ext; simp [hc]
    obtain ⟨h, hh⟩ := hmem
    have : (h : V ≃ₗᵢ[ℂ] V) = g := LinearIsometryEquiv.ext fun v =>
      hfr.ext_of_comm (hGJ h h.2) hgJ (fun _ => by
        rw [eigenHom_apply G hu hGu]; change ((χ h : ℂˣ) : ℂ) • u = g u; rw [hh, hgu]; rfl) v
    rw [← this]
    exact h.2

omit hV [FiniteDimensional ℂ V] in
theorem norm_eq_one_of_apply {u : V} (hu : ‖u‖ = 1) {g : V ≃ₗᵢ[ℂ] V} {c : ℂ} (hc : g u = c • u) :
    ‖c‖ = 1 := by
  have := congrArg norm hc
  rwa [LinearIsometryEquiv.norm_map, hu, norm_smul, hu, mul_one, eq_comm] at this

/-- **Imprimitive groups are dicyclic** [Coh80, Example 1.1]. A finite irreducible imprimitive
group of unitary transformations of a quaternionic line commuting with `J` consists, for a unit
vector `u` and some `m ≥ 2`, of the transformations with `u ↦ c u` or `u ↦ c J u`, `c ^ (2m) = 1`.
-/
theorem eq_dicyclic_of_isImprimitive {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : Module.End.IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (himp : Module.End.IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ u : V, ‖u‖ = 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔
      (∀ x, J (g x) = g (J x)) ∧ ∃ c : ℂ, c ^ (2 * m) = 1 ∧ (g u = c • u ∨ g u = c • J u) := by
  classical
  obtain ⟨𝒲, h𝒲⟩ := Module.End.isImprimitive_iff.mp himp
  obtain ⟨W, hW, W', hW', hWW'⟩ := h𝒲.nontrivial
  have hWbot : ∀ X ∈ 𝒲, X ≠ ⊥ := fun X hX h => h𝒲.bot_notMem (h ▸ hX)
  have hdisj : ∀ X ∈ 𝒲, ∀ Y ∈ 𝒲, X ≠ Y → X ⊓ Y = ⊥ := fun X hX Y hY h =>
    disjoint_iff.mp (h𝒲.sSupIndep.pairwiseDisjoint hX hY h)
  have hdim : ∀ X ∈ 𝒲, finrank ℂ X = 1 := by
    intro X hX
    obtain ⟨Y, hY, hXY⟩ : ∃ Y ∈ 𝒲, Y ≠ X := h𝒲.nontrivial.exists_ne X
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rw [hdisj X hX Y hY (Ne.symm hXY), finrank_bot] at h1
    have h2 := Submodule.finrank_le (X ⊔ Y)
    have h3 : 0 < finrank ℂ X :=
      Nat.pos_of_ne_zero fun h0 => hWbot X hX (Submodule.finrank_eq_zero.mp h0)
    have h4 : 0 < finrank ℂ Y :=
      Nat.pos_of_ne_zero fun h0 => hWbot Y hY (Submodule.finrank_eq_zero.mp h0)
    omega
  have hfinG : ∀ h ∈ G, IsOfFinOrder h := fun h hh =>
    G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨h, hh⟩ : G))
  have hscal : ∀ h : V ≃ₗᵢ[ℂ] V, (∀ x, J (h x) = h (J x)) → h ∈ scalars →
      h = 1 ∨ ∀ v, h v = -v := fun h hhJ hS => scalar_eq_one_or_neg hV hhJ hS
  -- Some element of `G` moves `W`.
  obtain ⟨g, hg, hgW⟩ : ∃ g ∈ G, W.map (linMap g) ≠ W := by
    by_contra! hall
    rcases hirr W (by rintro _ ⟨h, hh, rfl⟩; exact le_of_eq (hall h hh)) with h | h
    · exact hWbot W hW h
    · have := hdim W hW; rw [h, finrank_top, hV] at this; norm_num at this
  set W₂ := W.map (linMap g)
  have hW₂ : W₂ ∈ 𝒲 := ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hW
  have hWW₂ : W ≠ W₂ := fun h => hgW h.symm
  have hall : ∀ X ∈ 𝒲, X = W ∨ X = W₂ := by
    intro X hX
    by_contra! h
    have hd : Disjoint X (W ⊔ W₂) := (h𝒲.sSupIndep hX).mono_right
      (sup_le (le_sSup (show W ∈ 𝒲 \ {X} from ⟨hW, fun e => h.1 e.symm⟩))
        (le_sSup (show W₂ ∈ 𝒲 \ {X} from ⟨hW₂, fun e => h.2 e.symm⟩)))
    have hsup : W ⊔ W₂ = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have := Submodule.finrank_sup_add_finrank_inf_eq W W₂
      rw [hdisj W hW W₂ hW₂ hWW₂, finrank_bot, hdim W hW, hdim W₂ hW₂] at this
      omega
    rw [hsup, disjoint_top] at hd
    exact hWbot X hX hd
  have hinjmap : ∀ h : V ≃ₗᵢ[ℂ] V, Function.Injective (Submodule.map (linMap h)) := fun h =>
    Submodule.map_injective_of_injective h.injective
  have hmapW₂ : ∀ h ∈ G, W.map (linMap h) = W → W₂.map (linMap h) = W₂ := by
    intro h hh hhW
    rcases hall _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hh hW₂) with e | e
    · exact absurd (hinjmap h (e.trans hhW.symm)) (Ne.symm hWW₂)
    · exact e
  -- The stabilizer of `W` contains a nonscalar element.
  obtain ⟨h₀, hh₀, hh₀W, hh₀s⟩ : ∃ h ∈ G, W.map (linMap h) = W ∧ h ∉ scalars := by
    by_contra! hns
    obtain ⟨v, w, hv, hw, hvw, α, β, hgv, hgw⟩ := exists_eigenbasis hV g
    have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
    have hinv : ∀ h ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), (ℂ ∙ v).map h ≤ ℂ ∙ v := by
      rintro _ ⟨h, hh, rfl⟩
      rcases hall _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hh hW) with e | e
      · rcases hscal h (hGJ h hh) (hns h hh e) with rfl | hneg
        · simp
        · rintro _ ⟨x, hx, rfl⟩
          rw [linMap_apply, hneg]
          exact Submodule.neg_mem _ hx
      · have hk : W.map (linMap (g⁻¹ * h)) = W := by
          rw [map_linMap_mul, e, ← map_linMap_mul, inv_mul_cancel,
            ComplexReflectionGroup.map_linMap_one]
        have hkG : g⁻¹ * h ∈ G := G.mul_mem (G.inv_mem hg) hh
        have hhk : h = g * (g⁻¹ * h) := by group
        rcases hscal _ (hGJ _ hkG) (hns _ hkG hk) with h1 | hneg
        · rw [hhk, h1, mul_one]
          exact le_of_eq (map_span_eigen hv0 hgv)
        · rintro _ ⟨x, hx, rfl⟩
          rw [linMap_apply, hhk, LinearIsometryEquiv.coe_mul, Function.comp_apply, hneg, map_neg]
          refine Submodule.neg_mem _ ?_
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [map_smul, hgv, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    rcases hirr _ hinv with h | h
    · exact hv0 (by simpa using (Submodule.span_singleton_eq_bot.mp h))
    · have := finrank_span_singleton (K := ℂ) hv0
      rw [h, finrank_top, hV] at this
      norm_num at this
  have horth : W₂ = Wᗮ := eq_orthogonal_of_fixed hV hh₀s (hdim W hW) (hdim W₂ hW₂) hh₀W
    (hmapW₂ h₀ hh₀ hh₀W) (Ne.symm hWW₂ |> fun h => fun e => h e.symm)
  -- A unit vector `u` with `W = ℂ u`, `W₂ = ℂ (J u)` and `g u = J u`.
  obtain ⟨u₀, hu₀, hWu₀⟩ := ComplexReflectionGroup.exists_norm_eq_one_eq_span (hdim W hW)
  have hu₀0 : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu₀; exact zero_ne_one hu₀
  have hJu₀0 : J u₀ ≠ 0 := fun h => hu₀0 (by simpa using congrArg J h)
  have hW₂u₀ : W₂ = ℂ ∙ J u₀ := by
    have hJ : J u₀ ∈ W₂ := by
      rw [horth, hWu₀, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact J.inner_self_map u₀
    refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hJ)
      ?_).symm
    rw [finrank_span_singleton hJu₀0, hdim W₂ hW₂]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, g u₀ = μ • J u₀ := by
    have : g u₀ ∈ W₂ := ⟨u₀, by rw [hWu₀]; exact Submodule.mem_span_singleton_self u₀, rfl⟩
    rw [hW₂u₀] at this
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨μ, hμ.symm⟩
  have hμ1 : ‖μ‖ = 1 := by
    have := congrArg norm hμ
    rwa [LinearIsometryEquiv.norm_map, hu₀, norm_smul, J.norm_map, hu₀, mul_one, eq_comm] at this
  have hμ0 : μ ≠ 0 := fun h => by rw [h, norm_zero] at hμ1; exact zero_ne_one hμ1
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ⁻¹ two_pos
  have hν1 : ‖ν‖ = 1 := by
    have := congrArg norm hν
    rw [norm_pow, norm_inv, hμ1, inv_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have hνconj : starRingEnd ℂ ν = ν⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hν1]; simp
  set u := ν • u₀ with hudef
  have hu : ‖u‖ = 1 := by rw [hudef, norm_smul, hν1, hu₀, mul_one]
  have hν0 : ν ≠ 0 := fun h => by rw [h, norm_zero] at hν1; exact zero_ne_one hν1
  have hWu : W = ℂ ∙ u := by rw [hWu₀, hudef, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hν0)]
  have hW₂u : W₂ = ℂ ∙ J u := by
    rw [hW₂u₀, hudef, J.map_smul, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (by rw [hνconj]; exact inv_ne_zero hν0))]
  have hgu : g u = J u := by
    rw [hudef, map_smul, hμ, smul_smul, J.map_smul, hνconj]
    congr 1
    field_simp
    rw [hν, inv_mul_cancel₀ hμ0]
  have hgJu : g (J u) = -u := by rw [← hGJ g hg, hgu, J.map_map]
  have hginv : g⁻¹ u = -J u := by
    apply g.injective
    rw [show g (g⁻¹ u) = u by simp [LinearIsometryEquiv.coe_inv], map_neg, hgJu, neg_neg]
  have hfr := isFrame_single hV (J := J) hu
  -- Images of `u`.
  have hform : ∀ h ∈ G, (∃ c : ℂ, h u = c • u) ∨ ∃ c : ℂ, h u = c • J u := by
    intro h hh
    have hmem : h u ∈ W.map (linMap h) :=
      ⟨u, by rw [hWu]; exact Submodule.mem_span_singleton_self u, rfl⟩
    rcases hall _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hh hW) with e | e
    · rw [e, hWu] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact Or.inl ⟨c, hc.symm⟩
    · rw [e, hW₂u] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact Or.inr ⟨c, hc.symm⟩
  -- The diagonal subgroup `G₀`.
  let G₀ : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {h | h ∈ G ∧ ∃ c : ℂ, h u = c • u}
      one_mem' := ⟨G.one_mem, 1, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, c, hc⟩ ⟨hb, d, hd⟩
        exact ⟨G.mul_mem ha hb, d * c, by
          change a (b u) = _; rw [hd, map_smul, hc, smul_smul]⟩
      inv_mem' := by
        rintro a ⟨ha, c, hc⟩
        have hc0 : c ≠ 0 := fun h0 => by
          have := norm_eq_one_of_apply hu hc; rw [h0, norm_zero] at this; exact zero_ne_one this
        refine ⟨G.inv_mem ha, c⁻¹, ?_⟩
        apply a.injective
        rw [show a (a⁻¹ u) = u by simp [LinearIsometryEquiv.coe_inv], map_smul, hc, smul_smul,
          inv_mul_cancel₀ hc0, one_smul] }
  have hG₀u : ∀ h ∈ G₀, ∃ c : ℂ, h u = c • u := fun h hh => hh.2
  have : Finite G₀ := Finite.of_injective (fun h : G₀ => (⟨h.1, h.2.1⟩ : G))
    fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e)
  set χ := eigenHom G₀ hu hG₀u
  have hχinj : Function.Injective χ := by
    intro a b hab
    refine Subtype.ext (LinearIsometryEquiv.ext fun v => hfr.ext_of_comm (hGJ a a.2.1)
      (hGJ b b.2.1) (fun _ => ?_) v)
    rw [eigenHom_apply G₀ hu hG₀u, eigenHom_apply G₀ hu hG₀u, hab]
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  have hcard : Nat.card χ.range = Nat.card G₀ :=
    (Nat.card_congr (MonoidHom.ofInjective hχinj).toEquiv).symm
  have hχval : ∀ (h : G₀) (c : ℂ), (h : V ≃ₗᵢ[ℂ] V) u = c • u → ((χ h : ℂˣ) : ℂ) = c := by
    intro h c hc
    have := eigenHom_apply G₀ hu hG₀u h
    rw [hc] at this
    exact (smul_left_injective ℂ (fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu)
      this).symm
  -- `-1 ∈ χ(G₀)`.
  have hgg : g * g ∈ G₀ := ⟨G.mul_mem hg hg, -1, by
    change g (g u) = _; rw [hgu, hgJu, neg_one_smul]⟩
  have hneg : (-1 : ℂˣ) ∈ χ.range := ⟨⟨g * g, hgg⟩, Units.ext (by
    rw [hχval _ (-1) (by change g (g u) = _; rw [hgu, hgJu, neg_one_smul])]; rfl)⟩
  -- `h₀ ∈ G₀` gives a third element.
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℂ, h₀ u = c • u := by
    have : h₀ u ∈ W.map (linMap h₀) := ⟨u, by rw [hWu]; exact Submodule.mem_span_singleton_self u,
      rfl⟩
    rw [hh₀W, hWu] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c, hc.symm⟩
  have hc₀1 : c₀ ≠ 1 := by
    rintro rfl
    apply hh₀s
    refine ⟨1, fun v => ?_⟩
    rw [one_smul]
    exact hfr.ext_of_comm (g := h₀) (h := LinearIsometryEquiv.refl ℂ V) (hGJ h₀ hh₀) (fun _ => rfl)
      (fun _ => by simpa using hc₀) v
  have hc₀m1 : c₀ ≠ -1 := by
    rintro rfl
    apply hh₀s
    refine ⟨-1, fun v => ?_⟩
    rw [neg_one_smul]
    exact hfr.ext_of_comm (g := h₀) (h := LinearIsometryEquiv.neg ℂ) (hGJ h₀ hh₀)
      (fun x => by simp) (fun _ => by simpa using hc₀) v
  set k := Nat.card G₀
  have hk3 : 3 ≤ k := by
    have hc₀mem : (χ ⟨h₀, hh₀, c₀, hc₀⟩) ∈ χ.range := ⟨_, rfl⟩
    have hχc₀ : ((χ ⟨h₀, hh₀, c₀, hc₀⟩ : ℂˣ) : ℂ) = c₀ := hχval _ c₀ hc₀
    have hsub : ({1, -1, χ ⟨h₀, hh₀, c₀, hc₀⟩} : Set ℂˣ) ⊆ (χ.range : Set ℂˣ) := by
      rintro x (rfl | rfl | rfl)
      · exact χ.range.one_mem
      · exact hneg
      · exact hc₀mem
    have h3 : ({1, -1, χ ⟨h₀, hh₀, c₀, hc₀⟩} : Set ℂˣ).ncard = 3 := by
      rw [Set.ncard_eq_three]
      refine ⟨1, -1, _, ?_, ?_, ?_, rfl⟩
      · intro h; have := congrArg Units.val h; norm_num at this
      · intro h; have := congrArg Units.val h; rw [hχc₀] at this
        exact hc₀1 (by simpa using this.symm)
      · intro h; have := congrArg Units.val h; rw [hχc₀] at this
        exact hc₀m1 (by simpa using this.symm)
    rw [← hcard, ← h3]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [← Nat.card_coe_set_eq (χ.range : Set ℂˣ)] at this
  have hk2 : 2 ∣ k := by
    rw [← hcard]
    have : orderOf (-1 : ℂˣ) = 2 := orderOf_eq_prime (by simp) (by
      intro h; have := congrArg Units.val h; norm_num at this)
    rw [← this]
    exact Subgroup.orderOf_dvd_natCard _ hneg
  obtain ⟨m, hm⟩ := hk2
  refine ⟨u, hu, m, by omega, fun g' => ⟨fun hg' => ⟨hGJ g' hg', ?_⟩, ?_⟩⟩
  · rcases hform g' hg' with ⟨c, hc⟩ | ⟨d, hd⟩
    · refine ⟨c, ?_, Or.inl hc⟩
      have := hχval ⟨g', hg', c, hc⟩ c hc
      rw [← this, ← Units.val_pow_eq_pow_val, ← map_pow, ← hm, pow_card_eq_one', map_one,
        Units.val_one]
    · refine ⟨d, ?_, Or.inr hd⟩
      have hmem : g' * g⁻¹ ∈ G₀ := ⟨G.mul_mem hg' (G.inv_mem hg), starRingEnd ℂ d, by
        change g' (g⁻¹ u) = _
        rw [hginv, map_neg, ← hGJ g' hg', hd, J.map_smul, J.map_map, smul_neg, neg_neg]⟩
      have h1 := hχval ⟨g' * g⁻¹, hmem⟩ (starRingEnd ℂ d) (by
          change g' (g⁻¹ u) = _
          rw [hginv, map_neg, ← hGJ g' hg', hd, J.map_smul, J.map_map, smul_neg, neg_neg])
      have h2 : (starRingEnd ℂ d) ^ (2 * m) = 1 := by
        rw [← h1, ← Units.val_pow_eq_pow_val, ← map_pow, ← hm, pow_card_eq_one', map_one,
          Units.val_one]
      have := congrArg (starRingEnd ℂ) h2
      rwa [map_pow, Complex.conj_conj, map_one] at this
  · rintro ⟨hg'J, c, hc, hform'⟩
    have hc1 : ‖c‖ = 1 := ComplexReflectionGroup.norm_eq_one_of_pow (by omega) hc
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc1; exact zero_ne_one hc1
    have hmemH : ∀ c' : ℂ, c' ^ (2 * m) = 1 → ∃ h : G₀, ((χ h : ℂˣ) : ℂ) = c' := by
      intro c' hc'
      have hc'0 : c' ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at hc'; exact zero_ne_one hc'
      have : Units.mk0 c' hc'0 ∈ χ.range := by
        rw [ComplexReflectionGroup.mem_iff_pow_card_eq_one, hcard, hm]
        ext; simp [hc']
      obtain ⟨h, hh⟩ := this
      exact ⟨h, by rw [hh]; rfl⟩
    rcases hform' with hgu' | hgu'
    · obtain ⟨h, hh⟩ := hmemH c hc
      have : (h : V ≃ₗᵢ[ℂ] V) = g' := LinearIsometryEquiv.ext fun v =>
        hfr.ext_of_comm (hGJ h h.2.1) hg'J (fun _ => by
          rw [eigenHom_apply G₀ hu hG₀u, hh, hgu']) v
      rw [← this]; exact h.2.1
    · have hcinv : c⁻¹ ^ (2 * m) = 1 := by rw [inv_pow, hc, inv_one]
      obtain ⟨h, hh⟩ := hmemH c⁻¹ hcinv
      have hcc : starRingEnd ℂ c = c⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hc1]; simp
      have hconj : starRingEnd ℂ c⁻¹ = c := by rw [map_inv₀, hcc, inv_inv]
      have : (h : V ≃ₗᵢ[ℂ] V) * g = g' := LinearIsometryEquiv.ext fun v =>
        hfr.ext_of_comm (fun x => by
            change J ((h : V ≃ₗᵢ[ℂ] V) (g x)) = (h : V ≃ₗᵢ[ℂ] V) (g (J x))
            rw [hGJ h h.2.1, hGJ g hg]) hg'J (fun _ => by
          change (h : V ≃ₗᵢ[ℂ] V) (g u) = _
          rw [hgu, ← hGJ h h.2.1, eigenHom_apply G₀ hu hG₀u, hh, J.map_smul, hconj, hgu']) v
      rw [← this]; exact G.mul_mem h.2.1 hg

/-- **Primitive groups** [Coh80, Example 1.1]. A finite primitive group of unitary
transformations of a quaternionic line commuting with `J` consists of the elements of the model
group of type `t ∈ {3, 4, 5}` (tetrahedral, octahedral, icosahedral) with respect to some
orthonormal basis which commute with `J`. -/
theorem eq_model_of_isPrimitive {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℂ e₁ e₂ = 0 ∧ ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      Nat.card G = (if t = 3 then 24 else if t = 4 then 48 else 120) ∧
      ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔ g ∈ modelGroup e₁ e₂ t ∧ ∀ x, J (g x) = g (J x) := by
  obtain ⟨e₁, e₂, he₁, he₂, h₁₂, t, ht, hcard, hGS⟩ := primitive_rankTwo_card hV hprim
  -- `-1 ∈ G`, since `|G|` is even.
  have h2 : 2 ∣ Nat.card G := by
    rw [hcard]
    exact Dvd.dvd.mul_right (by split_ifs <;> norm_num) _
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h2
  have hn2 : (n : V ≃ₗᵢ[ℂ] V) * n = 1 := by
    have := pow_orderOf_eq_one n
    rw [hn, pow_two] at this
    exact congrArg Subtype.val this
  have hneg : ∀ v, (n : V ≃ₗᵢ[ℂ] V) v = -v := by
    rcases eq_one_or_eq_neg_one hV (hGJ n n.2) hn2 with h | h
    · exfalso
      have : n = 1 := Subtype.ext h
      rw [this, orderOf_one] at hn
      norm_num at hn
    · exact h
  have hnormal : (scalars : Subgroup (V ≃ₗᵢ[ℂ] V)).Normal := by
    refine ⟨fun z ⟨c, hc⟩ h => ⟨c, fun v => ?_⟩⟩
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv]
    rw [hc, map_smul, LinearIsometryEquiv.apply_symm_apply]
  -- The scalars in `G` are `±1`.
  have hsc : scalars.subgroupOf G = Subgroup.zpowers n := by
    ext h
    rw [Subgroup.mem_subgroupOf]
    constructor
    · intro hs
      rcases scalar_eq_one_or_neg hV (hGJ h h.2) hs with h1 | h1
      · rw [show h = 1 from Subtype.ext h1]; exact Subgroup.one_mem _
      · rw [show h = n from Subtype.ext (LinearIsometryEquiv.ext fun v => by rw [h1, hneg])]
        exact Subgroup.mem_zpowers n
    · intro hz
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      rw [Subgroup.coe_zpow]
      exact Subgroup.zpow_mem scalars (⟨-1, fun v => by rw [hneg]; simp⟩ : (n : V ≃ₗᵢ[ℂ] V) ∈ scalars) k
  have hcard' : Nat.card G = (if t = 3 then 24 else if t = 4 then 48 else 120) := by
    rw [hcard, hsc, Nat.card_zpowers, hn]
    split_ifs <;> norm_num
  refine ⟨e₁, e₂, he₁, he₂, h₁₂, t, ht, hcard', fun g => ⟨fun hg =>
    ⟨hGS ▸ le_sup_left (b := scalars) hg, hGJ g hg⟩, ?_⟩⟩
  rintro ⟨hgM, hgJ⟩
  rw [← hGS] at hgM
  have hmem : g ∈ ((G ⊔ scalars : Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (V ≃ₗᵢ[ℂ] V)) := hgM
  rw [Subgroup.mul_normal] at hmem
  obtain ⟨h, hh, z, hz, rfl⟩ := hmem
  have hzJ : ∀ x, J (z x) = z (J x) := fun x => by
    apply h.injective
    have := hgJ x
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
    rw [← hGJ h hh, this]
  rcases scalar_eq_one_or_neg hV hzJ hz with rfl | hz'
  · simpa using hh
  · have : z = n := LinearIsometryEquiv.ext fun v => by rw [hz', hneg]
    rw [this]
    exact G.mul_mem hh n.2

/-- **Finite subgroups of the unit quaternions** [Coh80, Example 1.1]. A finite group `G` of
unitary transformations of a quaternionic line commuting with `J` is, for a unit vector `u`:
* cyclic: the transformations with `u ↦ c u`, `c ^ m = 1`, `m = |G|`; or
* dicyclic: the transformations with `u ↦ c u` or `u ↦ c J u`, `c ^ (2m) = 1`, `m ≥ 2`; or
* tetrahedral, octahedral or icosahedral: the elements of the model group of type
  `t ∈ {3, 4, 5}` commuting with `J`, with respect to some orthonormal basis. -/
theorem rankOne_classification {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    (∃ u : V, ‖u‖ = 1 ∧ ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔
      (∀ x, J (g x) = g (J x)) ∧ ∃ c : ℂ, c ^ Nat.card G = 1 ∧ g u = c • u) ∨
    (∃ u : V, ‖u‖ = 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔
      (∀ x, J (g x) = g (J x)) ∧ ∃ c : ℂ, c ^ (2 * m) = 1 ∧ (g u = c • u ∨ g u = c • J u)) ∨
    (∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℂ e₁ e₂ = 0 ∧ ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      Nat.card G = (if t = 3 then 24 else if t = 4 then 48 else 120) ∧
      ∀ g : V ≃ₗᵢ[ℂ] V, g ∈ G ↔ g ∈ modelGroup e₁ e₂ t ∧ ∀ x, J (g x) = g (J x)) := by
  by_cases hirr : Module.End.IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
  · by_cases himp : Module.End.IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
    · exact Or.inr (Or.inl (eq_dicyclic_of_isImprimitive hV hGJ hirr himp))
    · exact Or.inr (Or.inr (eq_model_of_isPrimitive hV hGJ himp))
  · exact Or.inl (eq_cyclic_of_not_isIrreducible hV hGJ hirr)

end Cases

/-! ### Conjugacy -/

section Conjugacy

variable (hV : finrank ℂ V = 2)
include hV

/-- **Quaternionic structures on a quaternionic line are unique up to a scalar.** -/
theorem exists_eq_smul_of_quaternionicStructure (J' : QuaternionicStructure V) :
    ∃ β : ℂ, ∀ v, J' v = β • J v := by
  -- `B = -J J'` is unitary and `J' = J B`.
  let B : V →ₗ[ℂ] V := -(J.toLinearMap.comp J'.toLinearMap)
  have hB : ∀ v, B v = -J (J' v) := fun v => rfl
  have hJB : ∀ v, J (B v) = J' v := fun v => by rw [hB, J.map_neg, J.map_map, neg_neg]
  have hBnorm : ∀ v, ‖B v‖ = ‖v‖ := fun v => by
    rw [hB, norm_neg, J.norm_map, J'.norm_map]
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue B
  obtain ⟨v₀, hv₀⟩ := hβ.exists_hasEigenvector
  have hv₀0 : v₀ ≠ 0 := hv₀.2
  have hBv₀ : B v₀ = β • v₀ := Module.End.mem_eigenspace_iff.mp hv₀.1
  set v : V := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hv₀0]
  have hBv : B v = β • v := by simp only [v, map_smul, hBv₀, smul_comm β]
  have hβ1 : ‖β‖ = 1 := by
    have := hBnorm v
    rwa [hBv, norm_smul, hv, mul_one] at this
  have hβ0 : β ≠ 0 := fun h => by rw [h, norm_zero] at hβ1; exact zero_ne_one hβ1
  have hβconj : starRingEnd ℂ β = β⁻¹ := (Complex.inv_eq_conj hβ1).symm
  -- `B (J v) = β J v`, from `J'² = -1`.
  have hBJv : B (J v) = β • J v := by
    have e1 : J' v = β⁻¹ • J v := by rw [← hJB, hBv, J.map_smul, hβconj]
    have h1 : β • J (B (J v)) = -v := by
      rw [← J'.map_map v, e1, J'.map_smul, map_inv₀, hβconj, inv_inv, ← hJB]
    have h3 := congrArg J h1
    rw [J.map_smul, J.map_map, J.map_neg, hβconj, smul_neg, neg_inj] at h3
    calc B (J v) = β • (β⁻¹ • B (J v)) := by rw [smul_smul, mul_inv_cancel₀ hβ0, one_smul]
      _ = β • J v := by rw [h3]
  -- Hence `B = β` on the frame `v, J v`.
  have hfr := isFrame_single hV (J := J) hv
  have hBβ : ∀ x, B x = β • x := by
    intro x
    rw [← hfr.sum_coeff_qsmul x]
    simp only [Finset.univ_unique, Finset.sum_singleton, J.qsmul_def, map_add, map_smul, hBv,
      hBJv, smul_add, smul_comm β]
  refine ⟨starRingEnd ℂ β, fun x => ?_⟩
  rw [← hJB, hBβ, J.map_smul]

/-- Every unitary transformation of a quaternionic line is a scalar multiple of one commuting
with `J`. -/
theorem exists_scalar_comm (u : V ≃ₗᵢ[ℂ] V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, J (c • u x) = c • u (J x) := by
  let J' : QuaternionicStructure V :=
    { toLinearMap := u.toLinearEquiv.toLinearMap.comp (J.toLinearMap.comp
        u.symm.toLinearEquiv.toLinearMap)
      inner_map_map' := fun x y => by simp
      map_map' := fun x => by simp }
  obtain ⟨β, hβ⟩ := exists_eq_smul_of_quaternionicStructure hV (J := J) J'
  have hβu : ∀ x, u (J x) = β • J (u x) := fun x => by
    have := hβ (u x)
    simpa [J'] using this
  have hβ1 : ‖β‖ = 1 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have := congrArg norm (hβu x)
    rw [LinearIsometryEquiv.norm_map, J.norm_map, norm_smul, J.norm_map,
      LinearIsometryEquiv.norm_map] at this
    have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp at this
    linarith
  have hβ0 : β ≠ 0 := fun h => by rw [h, norm_zero] at hβ1; exact zero_ne_one hβ1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq β⁻¹ two_pos
  have hc1 : ‖c‖ = 1 := by
    have := congrArg norm hc
    rw [norm_pow, norm_inv, hβ1, inv_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine ⟨c, hc1, fun x => ?_⟩
  rw [J.map_smul, hβu, smul_smul]
  congr 1
  rw [← Complex.inv_eq_conj hc1]
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  field_simp
  rw [hc, inv_mul_cancel₀ hβ0]

omit [FiniteDimensional ℂ V] hV in
/-- A unitary transformation commuting with `J` conjugates transformations commuting with `J` to
transformations commuting with `J`. -/
theorem comm_conj_iff {w : V ≃ₗᵢ[ℂ] V} (hw : ∀ x, J (w x) = w (J x)) (g : V ≃ₗᵢ[ℂ] V) :
    (∀ x, J ((w * g * w⁻¹) x) = (w * g * w⁻¹) (J x)) ↔ ∀ x, J (g x) = g (J x) := by
  have hww : ∀ y, w⁻¹ (w y) = y := w.symm_apply_apply
  have hw' : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  constructor
  · intro h x
    have := h (w x)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
    rw [hww, hw, hw x, hww] at this
    exact w.injective this
  · intro h x
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hw, h, hw']

/-- **Conjugacy of the model groups.** For two orthonormal bases `e₁, e₂` and `f₁, f₂` there is
a unitary transformation `w` commuting with `J` which conjugates the model group of type `t` in
the basis `e₁, e₂` to the model group of type `t` in the basis `f₁, f₂`. -/
theorem exists_conj_modelGroup {e₁ e₂ f₁ f₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : inner ℂ e₁ e₂ = 0) (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) (hf : inner ℂ f₁ f₂ = 0) (t : ℕ) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧
      ∀ g, g ∈ modelGroup e₁ e₂ t ↔ w * g * w⁻¹ ∈ modelGroup f₁ f₂ t := by
  set b := pairBasis hV he₁ he₂ he
  set b' := pairBasis hV hf₁ hf₂ hf
  set u : V ≃ₗᵢ[ℂ] V := b.repr.trans b'.repr.symm
  have hu : ∀ i, u (b i) = b' i := fun i => by
    simp only [u, LinearIsometryEquiv.trans_apply, b.repr_self, b'.repr_symm_single]
  have hu₁ : u e₁ = f₁ := by
    have := hu 0; rwa [pairBasis_apply, pairBasis_apply] at this
  have hu₂ : u e₂ = f₂ := by
    have := hu 1; rwa [pairBasis_apply, pairBasis_apply] at this
  obtain ⟨c, hc, hcu⟩ := exists_scalar_comm hV (J := J) u
  set w : V ≃ₗᵢ[ℂ] V := scalarIso c hc * u
  have hwu : ∀ g, w * g * w⁻¹ = u * g * u⁻¹ := fun g => by
    have hs := commute_of_mem_scalars (scalarIso_mem (V := V) c hc) (u * g * u⁻¹)
    simp only [w, mul_inv_rev]
    calc scalarIso c hc * u * g * (u⁻¹ * (scalarIso c hc)⁻¹)
        = scalarIso c hc * (u * g * u⁻¹) * (scalarIso c hc)⁻¹ := by group
      _ = u * g * u⁻¹ := by rw [hs.eq, mul_inv_cancel_right]
  refine ⟨w, fun x => hcu x, fun g => ?_⟩
  rw [hwu, ← hu₁, ← hu₂, ← map_conj_modelGroup, Subgroup.mem_map]
  constructor
  · intro hg; exact ⟨g, hg, rfl⟩
  · rintro ⟨g', hg', h⟩
    have : g' = g := by
      simpa [MulAut.conj_apply] using h
    rwa [← this]

/-- **Primitive groups of the same order are conjugate.** Two finite primitive groups of unitary
transformations of a quaternionic line commuting with `J` and of the same order are conjugate by
a unitary transformation commuting with `J`. -/
theorem exists_conj_of_isPrimitive {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] [Finite G']
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (hG'J : ∀ g ∈ G', ∀ x, J (g x) = g (J x))
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hG' : Module.End.IsPrimitive (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V))))
    (hcard : Nat.card G = Nat.card G') :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g, g ∈ G ↔ w * g * w⁻¹ ∈ G' := by
  obtain ⟨e₁, e₂, he₁, he₂, he, t, ht, hc, hG⟩ := eq_model_of_isPrimitive hV hGJ hG
  obtain ⟨f₁, f₂, hf₁, hf₂, hf, t', ht', hc', hG'⟩ := eq_model_of_isPrimitive hV hG'J hG'
  have htt : t = t' := by
    rw [hc, hc'] at hcard
    rcases ht with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
      first | rfl | norm_num at hcard
  subst htt
  obtain ⟨w, hw, hM⟩ := exists_conj_modelGroup hV (J := J) he₁ he₂ he hf₁ hf₂ hf t
  refine ⟨w, hw, fun g => ?_⟩
  rw [hG, hG', hM, comm_conj_iff (J := J) hw]

end Conjugacy

/-! ### Finite subgroups of the unit quaternions -/

section Quaternions

/-- The quaternion `j`. -/
def qj : ℍ := ⟨0, 0, 1, 0⟩

theorem qj_mul_coe (z : ℂ) : qj * (z : ℍ) = (starRingEnd ℂ z : ℍ) * qj := by
  ext <;> simp [qj]

theorem qj_mul_qj : qj * qj = -1 := by ext <;> simp [qj]

theorem coe_inv (c : ℂ) : ((c⁻¹ : ℂ) : ℍ) = (c : ℍ)⁻¹ := map_inv₀ Quaternion.ofComplex c

theorem ne_zero_of_val {q : ℍˣ} {x : ℍ} (h : (q : ℍ) = x) : x ≠ 0 := h ▸ q.ne_zero

/-- Cohen's cyclic group `C_m ≤ ℍˣ` [Coh80, Example 1.1]: the complex `m`-th roots of unity. -/
def cyclicQ (m : ℕ) : Subgroup ℍˣ where
  carrier := {q | ∃ c : ℂ, c ^ m = 1 ∧ (q : ℍ) = c}
  mul_mem' := by
    rintro p q ⟨c, hc, hp⟩ ⟨d, hd, hq⟩
    exact ⟨c * d, by rw [mul_pow, hc, hd, one_mul], by
      rw [Units.val_mul, hp, hq, coeComplex_mul]⟩
  one_mem' := ⟨1, one_pow _, by simp⟩
  inv_mem' := by
    rintro q ⟨c, hc, hq⟩
    exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], by rw [Units.val_inv_eq_inv_val, hq, coe_inv]⟩

/-- The dicyclic group `⟨C_{2m}, x⟩ ≤ ℍˣ` for a quaternion `x` with `x z = z̄ x` for `z ∈ ℂ` and
`x² = -1`: the quaternions `c` and `c x` with `c ^ (2m) = 1`. -/
def dicyclicWith (x : ℍ) (hx : ∀ z : ℂ, x * z = (starRingEnd ℂ z : ℍ) * x) (hx2 : x * x = -1)
    (m : ℕ) : Subgroup ℍˣ where
  carrier := {q | ∃ c : ℂ, c ^ (2 * m) = 1 ∧ ((q : ℍ) = c ∨ (q : ℍ) = c * x)}
  mul_mem' := by
    rintro p q ⟨c, hc, hp⟩ ⟨d, hd, hq⟩
    have hd' : (starRingEnd ℂ d) ^ (2 * m) = 1 := by rw [← map_pow, hd, map_one]
    simp only [Set.mem_ofPred_eq, Units.val_mul]
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq]
    · exact ⟨c * d, by rw [mul_pow, hc, hd, one_mul], Or.inl (coeComplex_mul c d).symm⟩
    · exact ⟨c * d, by rw [mul_pow, hc, hd, one_mul], Or.inr (by rw [coeComplex_mul, mul_assoc])⟩
    · refine ⟨c * starRingEnd ℂ d, by rw [mul_pow, hc, hd', one_mul], Or.inr ?_⟩
      rw [mul_assoc, hx, ← mul_assoc, ← coeComplex_mul]
    · refine ⟨-(c * starRingEnd ℂ d), by rw [neg_pow, mul_pow, hc, hd', pow_mul]; simp,
        Or.inl ?_⟩
      rw [show (c : ℍ) * x * ((d : ℍ) * x) = c * (x * d) * x by noncomm_ring, hx,
        mul_assoc, mul_assoc, hx2, ← mul_assoc, ← coeComplex_mul]
      ext <;> simp
  one_mem' := ⟨1, one_pow _, Or.inl (by simp)⟩
  inv_mem' := by
    rintro q ⟨c, hc, hq⟩
    rcases hq with hq | hq
    · exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], Or.inl (by
        rw [Units.val_inv_eq_inv_val, hq, coe_inv])⟩
    · have hc0 : c ≠ 0 := fun h => ne_zero_of_val hq (by rw [h]; simp)
      have hcc : starRingEnd ℂ c ≠ 0 := (map_ne_zero _).mpr hc0
      refine ⟨-(starRingEnd ℂ c)⁻¹, by rw [neg_pow, inv_pow, ← map_pow, hc, pow_mul]; simp,
        Or.inr ?_⟩
      rw [Units.val_inv_eq_inv_val, hq]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [show ((-(starRingEnd ℂ c)⁻¹ : ℂ) : ℍ) * x * ((c : ℍ) * x) =
          ((-(starRingEnd ℂ c)⁻¹ : ℂ) : ℍ) * (x * c) * x by noncomm_ring, hx,
        mul_assoc, mul_assoc, hx2, ← mul_assoc, ← coeComplex_mul,
        neg_mul, inv_mul_cancel₀ hcc]
      ext <;> simp


/-- The quaternion `k`. -/
def qk : ℍ := ⟨0, 0, 0, 1⟩

theorem qk_mul_coe (z : ℂ) : qk * (z : ℍ) = (starRingEnd ℂ z : ℍ) * qk := by
  ext <;> simp [qk]

theorem qk_mul_qk : qk * qk = -1 := by ext <;> simp [qk]

/-- The group `⟨C_{2m}, j⟩`, conjugate to Cohen's `D_m`. -/
def dicyclicJ (m : ℕ) : Subgroup ℍˣ := dicyclicWith qj qj_mul_coe qj_mul_qj m

/-- Cohen's dicyclic group `D_m = ⟨C_{2m}, k⟩ ≤ ℍˣ` [Coh80, Example 1.1]: the quaternions `c` and
`c k` with `c ^ (2m) = 1`. -/
def dicyclicQ (m : ℕ) : Subgroup ℍˣ := dicyclicWith qk qk_mul_coe qk_mul_qk m

/-- The complex number `(1 + i)/√2`. -/
noncomputable def e8 : ℂ := ((√2)⁻¹ : ℝ) * (1 + Complex.I)

theorem norm_e8 : ‖e8‖ = 1 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [e8, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
  have : ‖(1 + Complex.I : ℂ)‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  rw [this, inv_mul_cancel₀ h2.ne']

theorem e8_sq : e8 * e8 = Complex.I := by
  have h : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [e8, show ((√2)⁻¹ : ℝ) * (1 + Complex.I) * (((√2)⁻¹ : ℝ) * (1 + Complex.I)) =
    (((√2)⁻¹ * (√2)⁻¹ : ℝ) : ℂ) * ((1 + Complex.I) * (1 + Complex.I)) by push_cast; ring, h]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem e8_ne_zero : e8 ≠ 0 := fun h => by
  have := norm_e8; rw [h, norm_zero] at this; exact zero_ne_one this

theorem coe_I_mul_qj : ((Complex.I : ℂ) : ℍ) * qj = qk := by ext <;> simp [qj, qk]

theorem coe_mul_comm (z w : ℂ) : (z : ℍ) * w = w * z := by
  rw [← coeComplex_mul, ← coeComplex_mul, mul_comm]

theorem coe_e8_ne_zero : (e8 : ℍ) ≠ 0 := by
  intro h; apply e8_ne_zero
  have h1 := congrArg (fun q : ℍ => q.re) h; have h2 := congrArg (fun q : ℍ => q.imI) h
  simp at h1 h2; exact Complex.ext h1 h2

/-- The unit quaternion `(1 + i)/√2`. -/
noncomputable def e8u : ℍˣ := Units.mk0 (e8 : ℍ) coe_e8_ne_zero

theorem conj_e8_inv : starRingEnd ℂ e8⁻¹ = e8 := by
  rw [map_inv₀, ← Complex.inv_eq_conj norm_e8, inv_inv]

theorem e8_conj_coe (c : ℂ) : (e8 : ℍ) * c * (e8 : ℍ)⁻¹ = c := by
  rw [coe_mul_comm, mul_assoc, mul_inv_cancel₀ coe_e8_ne_zero, mul_one]

theorem e8_conj_qj (c : ℂ) : (e8 : ℍ) * ((c : ℍ) * qj) * (e8 : ℍ)⁻¹ = c * qk := by
  rw [← coe_inv, show (e8 : ℍ) * ((c : ℍ) * qj) * ((e8⁻¹ : ℂ) : ℍ) =
      (e8 : ℍ) * c * (qj * ((e8⁻¹ : ℂ) : ℍ)) by noncomm_ring, qj_mul_coe, conj_e8_inv,
    ← mul_assoc, ← coeComplex_mul, ← coeComplex_mul,
    show e8 * c * e8 = c * (e8 * e8) by ring, e8_sq, coeComplex_mul, mul_assoc, coe_I_mul_qj]

theorem e8_inv_conj_qk (c : ℂ) : (e8 : ℍ)⁻¹ * ((c : ℍ) * qk) * (e8 : ℍ) = c * qj := by
  rw [← coe_inv, show ((e8⁻¹ : ℂ) : ℍ) * ((c : ℍ) * qk) * (e8 : ℍ) =
      ((e8⁻¹ : ℂ) : ℍ) * c * (qk * (e8 : ℍ)) by noncomm_ring, qk_mul_coe,
    ← Complex.inv_eq_conj norm_e8, ← mul_assoc, ← coeComplex_mul, ← coeComplex_mul,
    show e8⁻¹ * c * e8⁻¹ = c * (e8 * e8)⁻¹ by rw [mul_inv]; ring, e8_sq, Complex.inv_I,
    coeComplex_mul, mul_assoc]
  congr 1
  ext <;> simp [qj, qk]

/-- Conjugation by `(1 + i)/√2` maps `j` to `k`, hence `⟨C_{2m}, j⟩` to Cohen's `D_m`. -/
theorem mem_dicyclicJ_iff (m : ℕ) (x : ℍˣ) :
    x ∈ dicyclicJ m ↔ e8u * x * e8u⁻¹ ∈ dicyclicQ m := by
  have hval : ((e8u * x * e8u⁻¹ : ℍˣ) : ℍ) = (e8 : ℍ) * x * (e8 : ℍ)⁻¹ := by
    simp [e8u, Units.val_inv_eq_inv_val]
  change (∃ c : ℂ, c ^ (2 * m) = 1 ∧ ((x : ℍ) = c ∨ (x : ℍ) = c * qj)) ↔
    ∃ c : ℂ, c ^ (2 * m) = 1 ∧ (((e8u * x * e8u⁻¹ : ℍˣ) : ℍ) = c ∨
      ((e8u * x * e8u⁻¹ : ℍˣ) : ℍ) = c * qk)
  rw [hval]
  have hx : (x : ℍ) = (e8 : ℍ)⁻¹ * ((e8 : ℍ) * x * (e8 : ℍ)⁻¹) * e8 := by
    calc (x : ℍ) = ((e8 : ℍ)⁻¹ * e8) * x * ((e8 : ℍ)⁻¹ * e8) := by
          rw [inv_mul_cancel₀ coe_e8_ne_zero, one_mul, mul_one]
      _ = _ := by noncomm_ring
  constructor
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨c, hc, Or.inl (by rw [h, e8_conj_coe])⟩
    · exact ⟨c, hc, Or.inr (by rw [h, e8_conj_qj])⟩
  · rintro ⟨c, hc, h | h⟩
    · refine ⟨c, hc, Or.inl ?_⟩
      rw [hx, h, mul_assoc, coe_mul_comm, ← mul_assoc, inv_mul_cancel₀ coe_e8_ne_zero, one_mul]
    · exact ⟨c, hc, Or.inr (by rw [hx, h, e8_inv_conj_qk])⟩

/-- The group of transformations commuting with `J` which act on `u` by right multiplication with
an element of `K ≤ ℍˣ`: `g u = q u`, `q ∈ K`. -/
def quatGroup (J : QuaternionicStructure V) (u : V) (K : Subgroup ℍˣ) :
    Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | (∀ x, J (g x) = g (J x)) ∧ ∃ q ∈ K, g u = J.qsmul (q : ℍ) u}
  mul_mem' := by
    rintro g h ⟨hgJ, p, hp, hg⟩ ⟨hhJ, q, hq, hh⟩
    refine ⟨fun x => ?_, q * p, K.mul_mem hq hp, ?_⟩
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hgJ, hhJ]
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, J.map_qsmul g hgJ, hg,
        Units.val_mul, J.mul_qsmul]
  one_mem' := ⟨fun x => rfl, 1, K.one_mem, by simp⟩
  inv_mem' := by
    rintro g ⟨hgJ, q, hq, hg⟩
    refine ⟨fun x => ?_, q⁻¹, K.inv_mem hq, ?_⟩
    · change J (g.symm x) = g.symm (J x)
      apply g.injective
      rw [← hgJ, g.apply_symm_apply, g.apply_symm_apply]
    · change g.symm u = _
      apply g.injective
      rw [g.apply_symm_apply, J.map_qsmul g hgJ, hg, ← J.mul_qsmul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, J.one_qsmul]

omit [FiniteDimensional ℂ V] in
/-- The elements of a finite subgroup of `ℍˣ` have norm `1`. -/
theorem norm_eq_one_of_finite {K : Subgroup ℍˣ} [Finite K] {q : ℍˣ} (hq : q ∈ K) :
    ‖(q : ℍ)‖ = 1 := by
  have hfin := isOfFinOrder_of_finite (⟨q, hq⟩ : K)
  have hpos := hfin.orderOf_pos
  have h1 := pow_orderOf_eq_one (⟨q, hq⟩ : K)
  have h2' : q ^ orderOf (⟨q, hq⟩ : K) = 1 := by simp
  have h2 : (q : ℍ) ^ orderOf (⟨q, hq⟩ : K) = 1 := by
    rw [← Units.val_pow_eq_pow_val, h2', Units.val_one]
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h3

omit [FiniteDimensional ℂ V] in
theorem norm_coeC (c : ℂ) : ‖(c : ℍ)‖ = ‖c‖ := by
  have h : ‖(c : ℍ)‖ * ‖(c : ℍ)‖ = ‖c‖ * ‖c‖ := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h

omit [FiniteDimensional ℂ V] in
theorem norm_qj : ‖qj‖ = 1 := by
  have h : ‖qj‖ * ‖qj‖ = 1 * 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [qj]
  exact (mul_self_inj (norm_nonneg _) zero_le_one).mp h

variable (hV : finrank ℂ V = 2) {u : V} (hu : ‖u‖ = 1)
include hV hu

omit hV [FiniteDimensional ℂ V] in
theorem norm_qsmul_unit {q : ℍ} (hq : ‖q‖ = 1) : ‖J.qsmul q u‖ = 1 := by
  rw [J.norm_qsmul, hq, hu, one_mul]

variable (J) in
/-- Right multiplication by a unit quaternion `q`: the unitary transformation commuting with `J`
with `p u ↦ (p q) u`. -/
noncomputable def rmul (q : ℍ) (hq : ‖q‖ = 1) : V ≃ₗᵢ[ℂ] V :=
  (isFrame_single hV (J := J) hu).map (isFrame_single hV (norm_qsmul_unit (J := J) hu hq))

theorem rmul_comm (q : ℍ) (hq : ‖q‖ = 1) (x : V) :
    J (rmul J hV hu q hq x) = rmul J hV hu q hq (J x) :=
  QuaternionicStructure.IsFrame.map_comm _ _ x

theorem rmul_apply (q : ℍ) (hq : ‖q‖ = 1) (p : ℍ) :
    rmul J hV hu q hq (J.qsmul p u) = J.qsmul (p * q) u := by
  rw [J.map_qsmul _ (rmul_comm hV hu q hq), J.mul_qsmul]
  congr 1
  exact QuaternionicStructure.IsFrame.map_apply _ _ ()

theorem rmul_apply_self (q : ℍ) (hq : ‖q‖ = 1) : rmul J hV hu q hq u = J.qsmul q u := by
  simpa using rmul_apply hV hu q hq 1

/-- A transformation commuting with `J` is determined by its value on `u`. -/
theorem eq_of_apply_eq {g h : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hh : ∀ x, J (h x) = h (J x)) (hgh : g u = h u) : g = h :=
  LinearIsometryEquiv.ext ((isFrame_single hV (J := J) hu).ext_of_comm hg hh (fun _ => hgh))

omit hV hu in
theorem qsmul_injective (hV : finrank ℂ V = 2) {u : V} (hu : ‖u‖ = 1) {p q : ℍ}
    (h : J.qsmul p u = J.qsmul q u) : p = q :=
  (isFrame_single hV (J := J) hu).qsmul_left_injective () h

/-- Every vector is a quaternionic multiple of `u`. -/
theorem exists_eq_qsmul (v : V) : ∃ r : ℍ, ‖r‖ = ‖v‖ ∧ v = J.qsmul r u := by
  have h := (isFrame_single hV (J := J) hu).sum_coeff_qsmul v
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  refine ⟨_, ?_, h.symm⟩
  conv_rhs => rw [← h]
  rw [J.norm_qsmul, hu, mul_one]

theorem mem_iff_rmul_mem {K : Subgroup ℍˣ} [Finite K] {q : ℍˣ} (hq : ‖(q : ℍ)‖ = 1) :
    q ∈ K ↔ rmul J hV hu q hq ∈ quatGroup J u K := by
  constructor
  · intro hqK
    exact ⟨rmul_comm hV hu _ hq, q, hqK, rmul_apply_self hV hu _ hq⟩
  · rintro ⟨-, q', hq', h⟩
    rw [rmul_apply_self] at h
    rwa [Units.ext (qsmul_injective hV hu h)]

/-- `q ↦ rmul q` is a bijection from `K` onto `quatGroup J u K`. -/
theorem bijective_rmul (K : Subgroup ℍˣ) [Finite K] :
    Function.Bijective (fun q : K => (⟨rmul J hV hu (q : ℍˣ) (norm_eq_one_of_finite q.2),
      (mem_iff_rmul_mem hV hu (norm_eq_one_of_finite q.2)).mp q.2⟩ : quatGroup J u K)) := by
  refine ⟨fun p q h => ?_, fun g => ?_⟩
  · have := congrArg (fun g : quatGroup J u K => (g : V ≃ₗᵢ[ℂ] V) u) h
    simp only [rmul_apply_self] at this
    exact Subtype.ext (Units.ext (qsmul_injective hV hu this))
  · obtain ⟨hgJ, q, hq, hg⟩ := g.2
    refine ⟨⟨q, hq⟩, Subtype.ext (eq_of_apply_eq hV hu (rmul_comm (J := J) hV hu _ (norm_eq_one_of_finite hq)) hgJ ?_)⟩
    simp only [rmul_apply_self, hg]

theorem finite_quatGroup (K : Subgroup ℍˣ) [Finite K] : Finite (quatGroup J u K) :=
  Finite.of_surjective _ (bijective_rmul hV hu K).2

theorem card_quatGroup (K : Subgroup ℍˣ) [Finite K] : Nat.card (quatGroup J u K) = Nat.card K :=
  (Nat.card_eq_of_bijective _ (bijective_rmul hV hu K)).symm

omit hV hu [FiniteDimensional ℂ V] in
theorem quatGroup_comm (K : Subgroup ℍˣ) : ∀ g ∈ quatGroup J u K, ∀ x, J (g x) = g (J x) :=
  fun _ hg => hg.1

/-- The unit quaternion `r` with `v = r u`, as a unit. -/
theorem exists_unit_eq_qsmul {v : V} (hv : ‖v‖ = 1) :
    ∃ r : ℍˣ, ‖(r : ℍ)‖ = 1 ∧ v = J.qsmul (r : ℍ) u := by
  obtain ⟨r, hr, hv'⟩ := exists_eq_qsmul hV hu v
  have hr0 : r ≠ 0 := fun h => by rw [h, norm_zero, hv] at hr; exact zero_ne_one hr
  exact ⟨Units.mk0 r hr0, by rw [Units.val_mk0, hr, hv], hv'⟩

/-- The translation of a condition on `g u'`, `u' = r u`, into a condition on `q` for
`g = rmul q`. -/
theorem rmul_apply_eq_iff (q : ℍ) (hq : ‖q‖ = 1) (r : ℍˣ) (x : ℍ) :
    rmul J hV hu q hq (J.qsmul (r : ℍ) u) = J.qsmul x (J.qsmul (r : ℍ) u) ↔
      (r : ℍ) * q * (r : ℍ)⁻¹ = x := by
  rw [rmul_apply, ← J.mul_qsmul]
  constructor
  · intro h
    rw [qsmul_injective hV hu h, mul_inv_cancel_right₀ r.ne_zero]
  · intro h
    rw [← h, inv_mul_cancel_right₀ r.ne_zero]

omit hu hV [FiniteDimensional ℂ V] in
theorem J_eq_qsmul (v : V) : J v = J.qsmul qj v := by
  have h0 : QuaternionicStructure.fst qj = 0 := by
    apply Complex.ext <;> simp [qj, QuaternionicStructure.fst]
  have h1 : QuaternionicStructure.snd qj = 1 := by
    apply Complex.ext <;> simp [qj, QuaternionicStructure.snd]
  rw [QuaternionicStructure.qsmul_def, h0, h1, zero_smul, one_smul, zero_add]

omit hV hu [FiniteDimensional ℂ V] in
theorem norm_eq_of_conj {r : ℍˣ} (hr : ‖(r : ℍ)‖ = 1) {q : ℍˣ} {x : ℍ}
    (h : (r : ℍ) * q * (r : ℍ)⁻¹ = x) : ‖(q : ℍ)‖ = ‖x‖ := by
  have := congrArg norm h
  rwa [norm_mul, norm_mul, norm_inv, hr, inv_one, one_mul, mul_one] at this

omit hV hu in
theorem val_conj (r q : ℍˣ) : ((r * q * r⁻¹ : ℍˣ) : ℍ) = (r : ℍ) * q * (r : ℍ)⁻¹ := by
  simp [Units.val_inv_eq_inv_val]

/-- If `quatGroup J u K` is not primitive, then `K` is conjugate to Cohen's `C_m`, `m = |K|`, or
to `⟨C_{2m}, j⟩` for some `m ≥ 2`. -/
theorem conj_cyclicQ_or_dicyclicJ (K : Subgroup ℍˣ) [Finite K]
    (hK : ¬ Module.End.IsPrimitive (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V)))) :
    (∃ r : ℍˣ, ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ cyclicQ (Nat.card K)) ∨
    (∃ r : ℍˣ, ∃ m, 2 ≤ m ∧ ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ dicyclicJ m) := by
  have := finite_quatGroup hV hu (J := J) K
  have hGJ := quatGroup_comm (J := J) (u := u) K
  have hK' : Module.End.IsImprimitive (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V))) :=
    not_not.mp hK
  by_cases hirr : Module.End.IsIrreducible (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V)))
  · right
    obtain ⟨u', hu', m, hm, hG⟩ := eq_dicyclic_of_isImprimitive hV hGJ hirr hK'
    obtain ⟨r, hr, rfl⟩ := exists_unit_eq_qsmul (J := J) hV hu hu'
    refine ⟨r, m, hm, fun q => ?_⟩
    have hJ : ∀ c : ℂ, c • J (J.qsmul (r : ℍ) u) = J.qsmul ((c : ℍ) * qj) (J.qsmul (r : ℍ) u) :=
      fun c => by rw [J_eq_qsmul, ← J.coe_qsmul, ← J.mul_qsmul]
    change q ∈ K ↔ ∃ c : ℂ, c ^ (2 * m) = 1 ∧ (((r * q * r⁻¹ : ℍˣ) : ℍ) = c ∨
      ((r * q * r⁻¹ : ℍˣ) : ℍ) = c * qj)
    rw [val_conj]
    constructor
    · intro hq
      have hq1 := norm_eq_one_of_finite hq
      obtain ⟨-, c, hc, h⟩ := (hG _).mp ((mem_iff_rmul_mem hV hu hq1).mp hq)
      refine ⟨c, hc, ?_⟩
      rcases h with h | h
      · rw [← J.coe_qsmul] at h
        exact Or.inl ((rmul_apply_eq_iff hV hu _ hq1 r c).mp h)
      · rw [hJ] at h
        exact Or.inr ((rmul_apply_eq_iff hV hu _ hq1 r _).mp h)
    · rintro ⟨c, hc, h⟩
      have hc1 : ‖(c : ℍ)‖ = 1 := by
        rw [norm_coeC]; exact ComplexReflectionGroup.norm_eq_one_of_pow (by omega) hc
      have hq1 : ‖(q : ℍ)‖ = 1 := by
        rcases h with h | h
        · rw [norm_eq_of_conj hr h, hc1]
        · rw [norm_eq_of_conj hr h, norm_mul, hc1, norm_qj, one_mul]
      refine (mem_iff_rmul_mem hV hu hq1).mpr ((hG _).mpr ⟨rmul_comm hV hu _ hq1, c, hc, ?_⟩)
      rcases h with h | h
      · left; rw [← J.coe_qsmul]; exact (rmul_apply_eq_iff hV hu _ hq1 r c).mpr h
      · right; rw [hJ]; exact (rmul_apply_eq_iff hV hu _ hq1 r _).mpr h
  · left
    obtain ⟨u', hu', hG⟩ := eq_cyclic_of_not_isIrreducible hV hGJ hirr
    obtain ⟨r, hr, rfl⟩ := exists_unit_eq_qsmul (J := J) hV hu hu'
    rw [card_quatGroup hV hu] at hG
    have hpos : 0 < Nat.card K := Nat.card_pos
    refine ⟨r, fun q => ?_⟩
    change q ∈ K ↔ ∃ c : ℂ, c ^ Nat.card K = 1 ∧ ((r * q * r⁻¹ : ℍˣ) : ℍ) = c
    rw [val_conj]
    constructor
    · intro hq
      have hq1 := norm_eq_one_of_finite hq
      obtain ⟨-, c, hc, h⟩ := (hG _).mp ((mem_iff_rmul_mem hV hu hq1).mp hq)
      rw [← J.coe_qsmul] at h
      exact ⟨c, hc, (rmul_apply_eq_iff hV hu _ hq1 r c).mp h⟩
    · rintro ⟨c, hc, h⟩
      have hc1 : ‖(c : ℍ)‖ = 1 := by
        rw [norm_coeC]; exact ComplexReflectionGroup.norm_eq_one_of_pow hpos hc
      have hq1 : ‖(q : ℍ)‖ = 1 := by rw [norm_eq_of_conj hr h, hc1]
      refine (mem_iff_rmul_mem hV hu hq1).mpr ((hG _).mpr ⟨rmul_comm hV hu _ hq1, c, hc, ?_⟩)
      rw [← J.coe_qsmul]; exact (rmul_apply_eq_iff hV hu _ hq1 r c).mpr h

/-- **Finite subgroups of `ℍˣ` which are not primitive.** If `quatGroup J u K` is not primitive,
then `K` is conjugate to Cohen's `C_m`, `m = |K|`, or to Cohen's `D_m` for some `m ≥ 2`. -/
theorem conj_cyclicQ_or_dicyclicQ (K : Subgroup ℍˣ) [Finite K]
    (hK : ¬ Module.End.IsPrimitive (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V)))) :
    (∃ r : ℍˣ, ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ cyclicQ (Nat.card K)) ∨
    (∃ r : ℍˣ, ∃ m, 2 ≤ m ∧ ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ dicyclicQ m) := by
  rcases conj_cyclicQ_or_dicyclicJ hV hu K hK with h | ⟨r, m, hm, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨e8u * r, m, hm, fun q => ?_⟩
    rw [h, mem_dicyclicJ_iff, mul_inv_rev]
    simp only [mul_assoc]

/-- **Order of a primitive finite subgroup of `ℍˣ`.** If `quatGroup J u K` is primitive, then
`|K| ∈ {24, 48, 120}`. -/
theorem card_of_isPrimitive (K : Subgroup ℍˣ) [Finite K]
    (hK : Module.End.IsPrimitive (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V)))) :
    Nat.card K = 24 ∨ Nat.card K = 48 ∨ Nat.card K = 120 := by
  have := finite_quatGroup hV hu (J := J) K
  obtain ⟨-, -, -, -, -, t, ht, hcard, -⟩ :=
    eq_model_of_isPrimitive hV (quatGroup_comm (J := J) (u := u) K) hK
  rw [card_quatGroup hV hu] at hcard
  rw [hcard]
  rcases ht with rfl | rfl | rfl <;> simp

/-- Conjugating `rmul q` by a transformation `w` commuting with `J`, `w u = s u`, gives
`rmul (s⁻¹ q s)`. -/
theorem conj_rmul {w : V ≃ₗᵢ[ℂ] V} (hw : ∀ x, J (w x) = w (J x)) {s : ℍˣ}
    (hws : w u = J.qsmul (s : ℍ) u) {q : ℍ} (hq : ‖q‖ = 1)
    (hq' : ‖(s : ℍ)⁻¹ * q * s‖ = 1) :
    w * rmul J hV hu q hq * w⁻¹ = rmul J hV hu ((s : ℍ)⁻¹ * q * s) hq' := by
  have hwinv : w⁻¹ u = J.qsmul (s : ℍ)⁻¹ u := by
    change w.symm u = _
    apply w.injective
    rw [w.apply_symm_apply, J.map_qsmul w hw, hws, ← J.mul_qsmul, inv_mul_cancel₀ s.ne_zero,
      J.one_qsmul]
  refine eq_of_apply_eq hV hu ((comm_conj_iff hw _).mpr (rmul_comm hV hu q hq))
    (rmul_comm hV hu _ hq') ?_
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [hwinv, rmul_apply, J.map_qsmul w hw, hws, ← J.mul_qsmul, rmul_apply_self]

/-- **Primitive finite subgroups of `ℍˣ` of the same order are conjugate.** -/
theorem conj_of_isPrimitive (K K' : Subgroup ℍˣ) [Finite K] [Finite K']
    (hK : Module.End.IsPrimitive (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V))))
    (hK' : Module.End.IsPrimitive (linMaps (quatGroup J u K' : Set (V ≃ₗᵢ[ℂ] V))))
    (hcard : Nat.card K = Nat.card K') :
    ∃ r : ℍˣ, ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ K' := by
  have := finite_quatGroup hV hu (J := J) K
  have := finite_quatGroup hV hu (J := J) K'
  obtain ⟨w, hw, hG⟩ := exists_conj_of_isPrimitive hV (quatGroup_comm (J := J) (u := u) K)
    (quatGroup_comm (J := J) (u := u) K') hK hK'
    (by rw [card_quatGroup hV hu, card_quatGroup hV hu, hcard])
  obtain ⟨s, hs, hws⟩ := exists_unit_eq_qsmul (J := J) hV hu
    (show ‖w u‖ = 1 by rw [LinearIsometryEquiv.norm_map, hu])
  have hconj : ∀ q : ℍˣ, (((s⁻¹ * q * s : ℍˣ)) : ℍ) = (s : ℍ)⁻¹ * q * s := fun q => by
    simp [Units.val_inv_eq_inv_val]
  have hn : ∀ q : ℍˣ, ‖((s⁻¹ * q * s : ℍˣ) : ℍ)‖ = ‖(q : ℍ)‖ := fun q => by
    rw [hconj, norm_mul, norm_mul, norm_inv, hs, inv_one, one_mul, mul_one]
  refine ⟨s⁻¹, fun q => ?_⟩
  rw [inv_inv]
  constructor
  · intro hq
    have hq1 := norm_eq_one_of_finite hq
    have hq1' : ‖((s⁻¹ * q * s : ℍˣ) : ℍ)‖ = 1 := by rw [hn, hq1]
    have h := (hG _).mp ((mem_iff_rmul_mem hV hu hq1).mp hq)
    rw [conj_rmul hV hu hw hws hq1 (by rwa [hconj] at hq1')] at h
    refine (mem_iff_rmul_mem (J := J) hV hu hq1').mpr ?_
    convert h using 2; simp [hconj]
  · intro hq
    have hq1' := norm_eq_one_of_finite hq
    have hq1 : ‖(q : ℍ)‖ = 1 := by rw [← hn, hq1']
    refine (mem_iff_rmul_mem hV hu hq1).mpr ((hG _).mpr ?_)
    rw [conj_rmul hV hu hw hws hq1 (by rwa [hconj] at hq1')]
    have := (mem_iff_rmul_mem (J := J) hV hu hq1').mp hq
    convert this using 2; simp [hconj]

omit hV hu [FiniteDimensional ℂ V] in
theorem map_conj_eq_of_iff {K L : Subgroup ℍˣ} {r : ℍˣ} (h : ∀ q, q ∈ K ↔ r * q * r⁻¹ ∈ L) :
    K.map (MulAut.conj r).toMonoidHom = L := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (h q).mp hq
  · intro hx
    exact ⟨r⁻¹ * x * r, (h _).mpr (by simpa [mul_assoc] using hx), by simp [mul_assoc]⟩

end Quaternions

/-! ### Finite subgroups of `ℍˣ` -/

section Standard

open QuaternionicStructure

private theorem finrank_std : finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp

private theorem norm_single : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp

/-- **Finite subgroups of the quaternions** [Coh80, Example 1.1]. A finite subgroup `K` of `ℍˣ` is
conjugate to Cohen's cyclic group `C_m` with `m = |K|`, or to Cohen's dicyclic group `D_m` for some
`m ≥ 2`, or it has order `24`, `48` or `120`. -/
theorem finite_subgroup_quaternion (K : Subgroup ℍˣ) [Finite K] :
    (∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = cyclicQ (Nat.card K)) ∨
    (∃ r : ℍˣ, ∃ m, 2 ≤ m ∧ K.map (MulAut.conj r).toMonoidHom = dicyclicQ m) ∨
    (Nat.card K = 24 ∨ Nat.card K = 48 ∨ Nat.card K = 120) := by
  by_cases hK : Module.End.IsPrimitive
      (linMaps (quatGroup std (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) K :
          Set (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))))
  · exact Or.inr (Or.inr (card_of_isPrimitive finrank_std norm_single K hK))
  · rcases conj_cyclicQ_or_dicyclicQ finrank_std norm_single K hK with ⟨r, h⟩ | ⟨r, m, hm, h⟩
    · exact Or.inl ⟨r, map_conj_eq_of_iff h⟩
    · exact Or.inr (Or.inl ⟨r, m, hm, map_conj_eq_of_iff h⟩)

/-- **The remaining finite subgroups of the quaternions are determined by their order**
[Coh80, Example 1.1]. Two finite subgroups of `ℍˣ` of the same order, neither of which is
conjugate to some `C_m` or `D_m`, are conjugate. -/
theorem conj_of_card_eq (K K' : Subgroup ℍˣ) [Finite K] [Finite K']
    (hK : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m)
    (hK' : ∀ (r : ℍˣ) (m : ℕ), K'.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      K'.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m)
    (hcard : Nat.card K = Nat.card K') :
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = K' := by
  have hprim : ∀ (L : Subgroup ℍˣ) [Finite L], (∀ (r : ℍˣ) (m : ℕ),
      L.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      L.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m) →
      Module.End.IsPrimitive
        (linMaps (quatGroup std (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) L :
          Set (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))) := by
    intro L _ hL
    by_contra h
    rcases conj_cyclicQ_or_dicyclicQ finrank_std norm_single L h with ⟨r, h⟩ | ⟨r, m, -, h⟩
    · exact (hL r _).1 (map_conj_eq_of_iff h)
    · exact (hL r m).2 (map_conj_eq_of_iff h)
  obtain ⟨r, h⟩ := conj_of_isPrimitive finrank_std norm_single K K' (hprim K hK) (hprim K' hK')
    hcard
  exact ⟨r, map_conj_eq_of_iff h⟩

end Standard


end SymplecticReflectionGroup
