/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Complex
public import Ulthiel.SymplecticReflectionGroup.Classification.Frame
public import Ulthiel.ComplexReflectionGroup.Classification.Semilinear

/-!
# The class of a complex quaternionic reflection group

Let `G` be a symplectically irreducible complex symplectic reflection group on `V`, with
quaternionic structure `J`. For a `G`-invariant subspace `W` with `J W = Wᗮ`, the restriction of
`G` to `W` is an irreducible unitary reflection group (`restrictGroup_of_lagrangian`), so it
belongs to a class `c` of the list of Shephard and Todd. We show that `c` does not depend on `W`.

Two such subspaces `U`, `W` are related as follows. The orthogonal projection onto `W` maps `U`
to `W`, and `x ↦ x - P_W x` maps `U` to `Wᗮ = J W`; both commute with `G`. One of them is
nonzero, so by Schur's lemma a multiple of it is a linear isometry intertwining the restrictions
of `G`. Hence the restriction to `U` is conjugate to the restriction to `W` or to `J W`; the latter
is the image of the restriction to `W` under the antilinear isometry `J`, which preserves the
class (`ComplexReflectionGroup.isOfClass_map_semiConj`).

The class separates the complex groups in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). Cohen describes the complex groups in
[Coh80, §1]; the arguments here are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexReflectionGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

section Restrict

theorem mem_stab_of_le {W : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V} (h : W.map (linMap g) ≤ W) :
    g ∈ stab W :=
  Submodule.eq_of_le_of_finrank_eq h (LinearEquiv.finrank_map_eq g.toLinearEquiv W)

theorem mem_restrictGroup_iff {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}
    (hW : ∀ g ∈ G, W.map (linMap g) ≤ W) {h : W ≃ₗᵢ[ℂ] W} :
    h ∈ restrictGroup G W ↔ ∃ g ∈ G, ∀ x : W, (h x : V) = g x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.1, hg, fun x => coe_restrictHom W g x⟩
  · rintro ⟨g, hg, hh⟩
    refine ⟨⟨g, mem_stab_of_le (hW g hg)⟩, hg, ?_⟩
    ext x
    rw [coe_restrictHom, hh]

variable {τ τ' : ℂ →+* ℂ} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]

/-- **Restriction groups related by an isometry.** Let `σ : U → W` be a linear or antilinear
isometry such that every `g ∈ G` corresponds to some `g' ∈ G'` with `g' σ = σ g` on `U`, and
conversely. Then `σ` conjugates the restriction of `G` to `U` to the restriction of `G'` to
`W`. -/
theorem map_semiConj_restrictGroup {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {U W : Submodule ℂ V}
    (hU : ∀ g ∈ G, U.map (linMap g) ≤ U) (hW : ∀ g ∈ G', W.map (linMap g) ≤ W)
    (σ : U ≃ₛₗᵢ[τ] W)
    (h1 : ∀ g ∈ G, ∃ g' ∈ G', ∀ x y : U, (y : V) = g x → g' (σ x : V) = σ y)
    (h2 : ∀ g' ∈ G', ∃ g ∈ G, ∀ x y : U, (y : V) = g x → g' (σ x : V) = σ y) :
    (restrictGroup G U).map (semiConj σ).toMonoidHom = restrictGroup G' W := by
  ext k
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g, hg, hgh⟩ := (mem_restrictGroup_iff hU).mp hh
    obtain ⟨g', hg', hgg⟩ := h1 g hg
    refine (mem_restrictGroup_iff hW).mpr ⟨g', hg', fun z => ?_⟩
    have := hgg (σ.symm z) (h (σ.symm z)) (hgh _)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]; rfl
  · intro hk
    obtain ⟨g', hg', hgk⟩ := (mem_restrictGroup_iff hW).mp hk
    obtain ⟨g, hg, hgg⟩ := h2 g' hg'
    let h := restrictHom U ⟨g, mem_stab_of_le (hU g hg)⟩
    refine ⟨h, (mem_restrictGroup_iff hU).mpr ⟨g, hg, fun x => coe_restrictHom U _ x⟩, ?_⟩
    ext z
    have := hgg (σ.symm z) (h (σ.symm z)) (coe_restrictHom U _ _)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    change (σ (h (σ.symm z)) : V) = k z
    rw [← this, hgk]

end Restrict

section Lagrangian

variable (J) in
/-- `W` is a `G`-invariant Lagrangian subspace: `G`-invariant with `J W = Wᗮ`. -/
def IsInvLagrangian (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (W : Submodule ℂ V) : Prop :=
  (∀ g ∈ G, W.map (linMap g) ≤ W) ∧ J.mapSubmodule W = Wᗮ

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
theorem IsInvLagrangian.inf (hW : IsInvLagrangian J G W) : W ⊓ J.mapSubmodule W = ⊥ :=
  hW.2 ▸ Submodule.inf_orthogonal_eq_bot W

theorem IsInvLagrangian.sup (hW : IsInvLagrangian J G W) : W ⊔ J.mapSubmodule W = ⊤ :=
  hW.2 ▸ Submodule.sup_orthogonal_of_hasOrthogonalProjection

theorem IsInvLagrangian.finrank_eq (hW : IsInvLagrangian J G W) :
    finrank ℂ V = 2 * finrank ℂ W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
  rw [hW.sup, hW.inf, finrank_bot, finrank_top, J.finrank_mapSubmodule] at this
  omega

theorem IsInvLagrangian.mapSubmodule (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hW : IsInvLagrangian J G W) : IsInvLagrangian J G (J.mapSubmodule W) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have hS : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), ∀ x, J (f x) = f (J x) := by
      rintro _ ⟨g, hg, rfl⟩ x; exact hGJ g hg x
    have hW' : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), W.map f ≤ W := by
      rintro _ ⟨g, hg, rfl⟩; exact hW.1 g hg
    exact map_mapSubmodule_le hS hW' _ ⟨g, hg, rfl⟩
  · rw [J.mapSubmodule_mapSubmodule, hW.2, Submodule.orthogonal_orthogonal]

/-- An invariant Lagrangian subspace of a symplectically irreducible group is irreducible. -/
theorem IsInvLagrangian.irreducible (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hW : IsInvLagrangian J G W) {E : Submodule ℂ V} (hE : E ≤ W)
    (hEinv : ∀ g ∈ G, E.map (linMap g) ≤ E) : E = ⊥ ∨ E = W := by
  have hS : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), ∀ x, J (f x) = f (J x) := by
    rintro _ ⟨g, hg, rfl⟩ x; exact hGJ g hg x
  have hEinv' : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), E.map f ≤ E := by
    rintro _ ⟨g, hg, rfl⟩; exact hEinv g hg
  have hsupE : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)),
      (E ⊔ J.mapSubmodule E).map f ≤ E ⊔ J.mapSubmodule E := fun f hf => by
    rw [Submodule.map_sup]
    exact sup_le_sup (hEinv' f hf) (map_mapSubmodule_le hS hEinv' f hf)
  rcases hirr _ (J.isStable_sup E) hsupE with h | h
  · left; exact eq_bot_iff.mpr (h ▸ le_sup_left)
  · right
    refine Submodule.eq_of_le_of_finrank_le hE ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq E (J.mapSubmodule E)
    rw [h, finrank_top, J.finrank_mapSubmodule, hW.finrank_eq] at h1
    omega

variable (J) in
/-- The restriction of `J` to `W`, an antilinear isometry onto `J W`. -/
noncomputable def jRestrict (W : Submodule ℂ V) : W ≃ₗᵢ⋆[ℂ] J.mapSubmodule W where
  toFun x := ⟨J x, J.map_mem_mapSubmodule x.2⟩
  invFun y := ⟨-J y, W.neg_mem ((J.mem_mapSubmodule).mp y.2)⟩
  map_add' x y := Subtype.ext (J.map_add x y)
  map_smul' c x := Subtype.ext (J.map_smul c x)
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  norm_map' x := J.norm_map x

omit [FiniteDimensional ℂ V] in
@[simp] theorem coe_jRestrict (x : W) : (jRestrict J W x : V) = J x := rfl

/-- The restriction of `G` to `J W` is the image of the restriction to `W` under `J`. -/
theorem map_jRestrict_restrictGroup (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hW : IsInvLagrangian J G W) :
    (restrictGroup G W).map (semiConj (jRestrict J W)).toMonoidHom =
      restrictGroup G (J.mapSubmodule W) := by
  have key : ∀ g ∈ G, ∀ x y : W, (y : V) = g x →
      g (jRestrict J W x : V) = jRestrict J W y := fun g hg x y hy => by
    rw [coe_jRestrict, coe_jRestrict, hy, hGJ g hg]
  exact map_semiConj_restrictGroup hW.1 (hW.mapSubmodule hGJ).1 _
    (fun g hg => ⟨g, hg, key g hg⟩) (fun g hg => ⟨g, hg, key g hg⟩)

/-- **Schur's lemma for two invariant subspaces.** Let `U` be an invariant Lagrangian subspace of a
symplectically irreducible group `G`, and `W₂` a `G`-invariant subspace of the same dimension
such that the orthogonal projection onto `W₂` does not vanish on `U`. Then a multiple of this
projection is a linear isometry `U → W₂` commuting with `G`. -/
theorem exists_isometry_of_proj (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {U W₂ : Submodule ℂ V} (hU : IsInvLagrangian J G U) (hW₂ : ∀ g ∈ G, W₂.map (linMap g) ≤ W₂)
    (hdim : finrank ℂ U = finrank ℂ W₂) {x₀ : V} (hx₀ : x₀ ∈ U)
    (hne : W₂.starProjection x₀ ≠ 0) :
    ∃ σ : U ≃ₗᵢ[ℂ] W₂, ∀ g ∈ G, ∀ x y : U, (y : V) = g x → g (σ x : V) = σ y := by
  set P := W₂.starProjection with hPdef
  set Q := U.starProjection with hQdef
  have hmaps : ∀ g ∈ G, ∀ x ∈ U, linMap g x ∈ U := fun g hg x hx => hU.1 g hg ⟨x, hx, rfl⟩
  have hQself : ∀ x ∈ U, Q x = x := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx
  have hPP : ∀ y, P (P y) = P y := fun y =>
    Submodule.starProjection_eq_self_iff.mpr (W₂.starProjection_apply_mem y)
  have hx₀0 : x₀ ≠ 0 := fun h => hne (by rw [h, map_zero])
  have : Nontrivial U := ⟨⟨⟨x₀, hx₀⟩, 0, fun h => hx₀0 (congrArg Subtype.val h)⟩⟩
  -- Schur: `Q P = μ` on `U`.
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, ∀ x ∈ U, Q (P x) = μ • x := by
    let T : V →ₗ[ℂ] V := Q.toLinearMap.comp P.toLinearMap
    have hTmem : ∀ x ∈ U, T x ∈ U := fun x _ => U.starProjection_apply_mem _
    let Sr : Set (End ℂ U) := {f | ∃ g, ∃ hg : g ∈ G, f = (linMap g).restrict (hmaps g hg)}
    have hSr : IsIrreducible Sr := by
      intro E hE
      have hEinv : ∀ g ∈ G, (E.map U.subtype).map (linMap g) ≤ E.map U.subtype := by
        rintro g hg _ ⟨_, ⟨⟨y, hy⟩, hyE, rfl⟩, rfl⟩
        have := hE _ ⟨g, hg, rfl⟩ ⟨⟨y, hy⟩, hyE, rfl⟩
        exact ⟨_, this, rfl⟩
      rcases hU.irreducible hGJ hirr (Submodule.map_subtype_le U E) hEinv with h | h
      · left
        exact Submodule.map_injective_of_injective U.injective_subtype
          (h.trans (Submodule.map_bot _).symm)
      · right
        rw [eq_top_iff]
        rintro ⟨y, hy⟩ -
        rw [← h] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        rwa [show z = ⟨y, _⟩ from Subtype.ext hzy] at hz
    obtain ⟨μ, hμ⟩ := exists_eq_smul_of_isIrreducible hSr (f := T.restrict hTmem) (by
      rintro _ ⟨g, hg, rfl⟩
      refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
      change Q (P (g x)) = g (Q (P x))
      rw [starProjection_comm (hW₂ g hg), starProjection_comm (hU.1 g hg)])
    exact ⟨μ, fun x hx => congrArg Subtype.val (hμ ⟨x, hx⟩)⟩
  -- `⟪P x, P y⟫ = μ ⟪x, y⟫` on `U`.
  have hinner : ∀ x ∈ U, ∀ y ∈ U, ⟪P x, P y⟫_ℂ = μ * ⟪x, y⟫_ℂ := by
    intro x hx y hy
    rw [Submodule.inner_starProjection_left_eq_right, hPP, ← hQself x hx,
      Submodule.inner_starProjection_left_eq_right, hμ y hy, inner_smul_right, hQself x hx]
  -- `μ = r > 0`.
  set r : ℝ := ‖P x₀‖ ^ 2 / ‖x₀‖ ^ 2 with hr
  have hr0 : 0 < r := by
    have h1 : 0 < ‖P x₀‖ := norm_pos_iff.mpr hne
    have h2 : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀0
    positivity
  have hμr : μ = r := by
    have h := hinner x₀ hx₀ x₀ hx₀
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h2 : ((‖x₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have := norm_pos_iff.mpr hx₀0
      exact_mod_cast (pow_pos this 2).ne'
    have h' : μ * ((‖x₀‖ ^ 2 : ℝ) : ℂ) = ((‖P x₀‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h.symm
    rw [hr, Complex.ofReal_div]
    exact eq_div_of_mul_eq h2 h'
  have hnormP : ∀ x ∈ U, ‖P x‖ = √r * ‖x‖ := by
    intro x hx
    have h := hinner x hx x hx
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hμr] at h
    have h'' : ((‖P x‖ ^ 2 : ℝ) : ℂ) = ((r * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h
    have h' : ‖P x‖ ^ 2 = r * ‖x‖ ^ 2 := by exact_mod_cast h''
    rw [← Real.sqrt_sq (norm_nonneg (P x)), h', Real.sqrt_mul hr0.le, Real.sqrt_sq (norm_nonneg _)]
  -- The isometry `x ↦ r^{-1/2} P x`.
  set s : ℂ := (((√r)⁻¹ : ℝ) : ℂ) with hs
  let L : U →ₗ[ℂ] W₂ := s • (W₂.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype)
  have hL : ∀ x : U, (L x : V) = s • P x := fun x => by
    rw [hPdef, Submodule.starProjection_apply]; rfl
  have hLn : ∀ x : U, ‖L x‖ = ‖x‖ := fun x => by
    rw [← Submodule.norm_coe, hL, norm_smul, hnormP x x.2, hs, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hr0), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hr0).ne', one_mul, Submodule.norm_coe]
  let σ₀ : U →ₗᵢ[ℂ] W₂ := ⟨L, hLn⟩
  refine ⟨σ₀.toLinearIsometryEquiv hdim, fun g hg x y hy => ?_⟩
  change g (L x : V) = L y
  rw [hL, hL, hy, map_smul, starProjection_comm (hW₂ g hg)]

end Lagrangian

section Class

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem pos_finrank_of_isOfClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : Subgroup (E ≃ₗᵢ[ℂ] E)} {c : STClass} (hc : c.Valid)
    (hH : IsOfClass H c) : 0 < finrank ℂ E := by
  cases c with
  | cyclic m => obtain ⟨b, -⟩ := hH; rw [finrank_of_basis b]; omega
  | monomial m p n => obtain ⟨b, -⟩ := hH; rw [finrank_of_basis b]; have := hc.2.2.1; omega
  | rankTwo k => rw [hH.1]; omega
  | prim t => have := three_le_finrank_of_isPrimGroup hH.1 hH.2; omega

/-- **The class does not depend on the invariant Lagrangian subspace.** -/
theorem stClass_eq_of_isInvLagrangian (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {U W : Submodule ℂ V} (hU : IsInvLagrangian J G U) (hW : IsInvLagrangian J G W)
    {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid) (hUc : IsOfClass (restrictGroup G U) c)
    (hWc : IsOfClass (restrictGroup G W) c') : c = c' := by
  have hdim : finrank ℂ U = finrank ℂ W := by
    have := hU.finrank_eq; have := hW.finrank_eq; omega
  have hpos := pos_finrank_of_isOfClass hc hUc
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨x₀, hx₀⟩, hx₀0⟩ := exists_ne (0 : U)
  have hx₀0' : x₀ ≠ 0 := fun h => hx₀0 (Subtype.ext h)
  have hpair : ∀ W₂ : Submodule ℂ V, (∀ g ∈ G, W₂.map (linMap g) ≤ W₂) →
      finrank ℂ U = finrank ℂ W₂ → W₂.starProjection x₀ ≠ 0 →
      ∀ {c₂ : STClass}, c₂.Valid → IsOfClass (restrictGroup G W₂) c₂ → c = c₂ := by
    intro W₂ hW₂ hd hne c₂ hc₂v hc₂
    obtain ⟨σ, hσ⟩ := exists_isometry_of_proj hGJ hirr hU hW₂ hd hx₀ hne
    have hmap := map_semiConj_restrictGroup hU.1 hW₂ σ (fun g hg => ⟨g, hg, hσ g hg⟩)
      (fun g hg => ⟨g, hg, hσ g hg⟩)
    rw [← hmap] at hc₂
    exact stClass_eq_of_semiConj σ (Or.inl rfl) hc hc₂v hUc hc₂
  by_cases h : W.starProjection x₀ = 0
  · -- `U` meets `J W = Wᗮ`.
    have hJW := hW.mapSubmodule hGJ
    have hne : (J.mapSubmodule W).starProjection x₀ ≠ 0 := by
      rw [hW.2, Submodule.starProjection_orthogonal', sub_apply, h,
        sub_zero]
      exact hx₀0'
    have hJc : IsOfClass (restrictGroup G (J.mapSubmodule W)) c' := by
      rw [← map_jRestrict_restrictGroup hGJ hW]
      exact isOfClass_map_semiConj (jRestrict J W) (Or.inr rfl) hc' hWc
    exact hpair _ hJW.1 (by rw [J.finrank_mapSubmodule]; exact hdim) hne hc' hJc
  · exact hpair W hW.1 hdim h hc' hWc

variable (J) in
/-- `G` is a *complex group of class `c`*: the restriction of `G` to some `G`-invariant subspace
`W` with `J W = Wᗮ` is of class `c` in the list of Shephard and Todd. -/
def IsComplexOfClass (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (c : STClass) : Prop :=
  ∃ W : Submodule ℂ V, IsInvLagrangian J G W ∧ IsOfClass (restrictGroup G W) c

/-- **A complex group has a class** [Coh80, §1]. -/
theorem exists_isComplexOfClass (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hcx : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 0 < finrank ℂ V) :
    ∃ c : STClass, c.Valid ∧ IsComplexOfClass J G c := by
  obtain ⟨W, hWinv, hL⟩ := exists_lagrangian hG.2.1 hirr hcx
  have hW : IsInvLagrangian J G W := ⟨hWinv, hL⟩
  obtain ⟨-, hrefl, hirrW⟩ := restrictGroup_of_lagrangian hG hirr hWinv hL
  have hpos : 0 < finrank ℂ W := by have := hW.finrank_eq; omega
  obtain ⟨c, ⟨hc, hWc⟩, -⟩ := existsUnique_stClass hrefl hirrW hpos
  exact ⟨c, hc, W, hW, hWc⟩

/-- **The class of a complex group is unique.** -/
theorem IsComplexOfClass.unique (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid) (h : IsComplexOfClass J G c)
    (h' : IsComplexOfClass J G c') : c = c' := by
  obtain ⟨U, hU, hUc⟩ := h
  obtain ⟨W, hW, hWc⟩ := h'
  exact stClass_eq_of_isInvLagrangian hGJ hirr hU hW hc hc' hUc hWc

/-- **The class is invariant under conjugation** by unitary maps commuting with `J`. -/
theorem IsComplexOfClass.map_conj {c : STClass} (hc : c.Valid) (h : IsComplexOfClass J G c)
    {w : V ≃ₗᵢ[ℂ] V} (hw : ∀ x, J (w x) = w (J x)) :
    IsComplexOfClass J (G.map (MulAut.conj w).toMonoidHom) c := by
  obtain ⟨W, hW, hWc⟩ := h
  have hwi : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    apply w.injective
    rw [← hw]
    simp [LinearIsometryEquiv.coe_inv]
  have hmem : ∀ x, x ∈ W.map (linMap w) ↔ w⁻¹ x ∈ W := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [LinearIsometryEquiv.coe_inv] using hy
    · intro hx; exact ⟨w⁻¹ x, hx, by simp [LinearIsometryEquiv.coe_inv]⟩
  have hW' : IsInvLagrangian J (G.map (MulAut.conj w).toMonoidHom) (W.map (linMap w)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hmem]
      simpa [MulAut.conj_apply, LinearIsometryEquiv.coe_inv] using hW.1 g hg ⟨y, hy, rfl⟩
    · ext x
      rw [J.mem_mapSubmodule, hmem, ← hwi, ← J.mem_mapSubmodule, hW.2,
        show linMap w = (w.toLinearEquiv : V →ₗ[ℂ] V) from rfl,
        ← Submodule.map_orthogonal_equiv, Submodule.mem_map_equiv]
      rfl
  let σ : W ≃ₗᵢ[ℂ] W.map (linMap w) := LinearIsometryEquiv.submoduleMap W w
  have hσ : ∀ x : W, (σ x : V) = w x := fun x => rfl
  have key : ∀ g ∈ G, ∀ x y : W, (y : V) = g x →
      MulAut.conj w g (σ x : V) = σ y := fun g hg x y hy => by
    rw [hσ, hσ, hy, MulAut.conj_apply]
    simp [LinearIsometryEquiv.coe_inv]
  have hmap := map_semiConj_restrictGroup hW.1 hW'.1 σ
    (fun g hg => ⟨_, ⟨g, hg, rfl⟩, key g hg⟩)
    (fun _ ⟨g, hg, he⟩ => ⟨g, hg, he ▸ key g hg⟩)
  exact ⟨_, hW', hmap ▸ isOfClass_map_semiConj σ (Or.inl rfl) hc hWc⟩

omit [FiniteDimensional ℂ V] in
/-- An orthonormal basis of a subspace `W` with `J W = Wᗮ` is a quaternionic frame. -/
theorem isFrame_of_lagrangian {W : Submodule ℂ V} (hL : J.mapSubmodule W = Wᗮ)
    [W.HasOrthogonalProjection] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ W) :
    J.IsFrame (fun i => (b i : V)) := by
  classical
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hperp : ∀ i j, ⟪(b i : V), J (b j : V)⟫_ℂ = 0 := fun i j => by
    have : J (b j : V) ∈ Wᗮ := hL ▸ J.map_mem_mapSubmodule (b j).2
    exact (Submodule.mem_orthogonal' _ _).mp this _ (b i).2 |>
      fun h => by rw [← inner_conj_symm, h, map_zero]
  refine ⟨?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa [QuaternionicStructure.frameVec] using hb i j
    · simp [QuaternionicStructure.frameVec, hperp]
    · simp only [QuaternionicStructure.frameVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq,
        ite_false]
      rw [← inner_conj_symm, hperp, map_zero]
    · simp only [QuaternionicStructure.frameVec, Sum.elim_inr, J.inner_map_map, Sum.inr.injEq]
      have := hb j i
      simp only [Submodule.coe_inner] at this
      rw [this]
      exact if_congr eq_comm rfl rfl
  · have h1 : span ℂ (Set.range fun i => (b i : V)) = W := by
      rw [show (Set.range fun i => (b i : V)) = W.subtype '' Set.range b from
        (Set.range_comp _ _), ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    have h2 : span ℂ (Set.range fun i => J (b i : V)) = J.mapSubmodule W := by
      conv_rhs => rw [QuaternionicStructure.mapSubmodule, ← h1]
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hS1 : W ≤ span ℂ (Set.range (J.frameVec fun i => (b i : V))) := by
      calc W = span ℂ (Set.range fun i => (b i : V)) := h1.symm
        _ ≤ _ := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
    have hS2 : J.mapSubmodule W ≤ span ℂ (Set.range (J.frameVec fun i => (b i : V))) := by
      calc J.mapSubmodule W = span ℂ (Set.range fun i => J (b i : V)) := h2.symm
        _ ≤ _ := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W), ← hL]
    exact sup_le hS1 hS2

/-- **Complex groups of the same class are conjugate** by a unitary map commuting with `J`. -/
theorem IsComplexOfClass.exists_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (hG'J : ∀ g ∈ G', ∀ x, J (g x) = g (J x))
    {c : STClass} (hc : c.Valid) (h : IsComplexOfClass J G c) (h' : IsComplexOfClass J G' c) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  obtain ⟨W, hW, hWc⟩ := h
  obtain ⟨W', hW', hW'c⟩ := h'
  have hd : finrank ℂ W = finrank ℂ W' := by
    have := hW.finrank_eq; have := hW'.finrank_eq; omega
  obtain ⟨u, hu⟩ := exists_semiConj_of_isOfClass hd hc hWc hW'c
  let b := stdOrthonormalBasis ℂ W
  have he := isFrame_of_lagrangian hW.2 b
  have hf := isFrame_of_lagrangian hW'.2 (b.map u)
  set Φ := he.map hf with hΦdef
  have hΦ : ∀ i, Φ (b i) = (u (b i) : V) := fun i => by
    rw [hΦdef, he.map_apply hf i, OrthonormalBasis.map_apply]
  have hΦJ : ∀ x, J (Φ x) = Φ (J x) := he.map_comm hf
  have hΦW : ∀ x : W, Φ x = (u x : V) := by
    have : Φ.toLinearEquiv.toLinearMap ∘ₗ W.subtype = W'.subtype ∘ₗ u.toLinearEquiv.toLinearMap :=
      b.toBasis.ext fun i => by simpa using hΦ i
    exact fun x => LinearMap.congr_fun this x
  have hΦinv : ∀ x, Φ⁻¹ (Φ x) = x := fun x => by simp [LinearIsometryEquiv.coe_inv]
  -- An element `g` of `G` and `g'` commuting with `J` with `g' u = u g` on `W`.
  have key : ∀ g ∈ G, ∀ g' : V ≃ₗᵢ[ℂ] V, (∀ x, J (g' x) = g' (J x)) →
      (∀ x y : W, (y : V) = g x → g' (u x : V) = u y) → MulAut.conj Φ g = g' := by
    intro g hg g' hg'J hgg
    have hcJ : ∀ x, J (MulAut.conj Φ g x) = MulAut.conj Φ g (J x) := fun x => by
      simp only [MulAut.conj_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      have hiJ : J (Φ⁻¹ x) = Φ⁻¹ (J x) := by
        apply Φ.injective
        rw [← hΦJ]
        simp [LinearIsometryEquiv.coe_inv]
      rw [hΦJ, hGJ g hg, hiJ]
    ext v
    refine hf.ext_of_comm hcJ hg'J (fun i => ?_) v
    have hgi : g (b i : V) ∈ W := hW.1 g hg ⟨_, (b i).2, rfl⟩
    have h1 := hgg (b i) ⟨_, hgi⟩ rfl
    simp only [OrthonormalBasis.map_apply, MulAut.conj_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
    rw [← hΦ i, hΦinv, hΦ i, h1, ← hΦW]
  refine ⟨Φ, hΦJ, ?_⟩
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩
    let hr := restrictHom W ⟨g, mem_stab_of_le (hW.1 g hg)⟩
    have hmem : semiConj u hr ∈ restrictGroup G' W' :=
      hu ▸ ⟨hr, (mem_restrictGroup_iff hW.1).mpr ⟨g, hg, fun x => coe_restrictHom W _ x⟩, rfl⟩
    obtain ⟨g', hg', hgk⟩ := (mem_restrictGroup_iff hW'.1).mp hmem
    rw [MulEquiv.coe_toMonoidHom, key g hg g' (hG'J g' hg') fun x y hy => by
      rw [← hgk, semiConj_apply, LinearIsometryEquiv.symm_apply_apply]
      congr 2
      exact Subtype.ext ((coe_restrictHom W _ x).trans hy.symm)]
    exact hg'
  · intro hk
    let hr := restrictHom W' ⟨k, mem_stab_of_le (hW'.1 k hk)⟩
    have hmem : hr ∈ (restrictGroup G W).map (semiConj u).toMonoidHom :=
      hu ▸ (mem_restrictGroup_iff hW'.1).mpr ⟨k, hk, fun x => coe_restrictHom W' _ x⟩
    obtain ⟨h, hh, hhk⟩ := hmem
    obtain ⟨g, hg, hgh⟩ := (mem_restrictGroup_iff hW.1).mp hh
    refine ⟨g, hg, key g hg k (hG'J k hk) fun x y hy => ?_⟩
    have := congrArg (fun φ : W' ≃ₗᵢ[ℂ] W' => (φ (u x) : V)) hhk
    simp only [MulEquiv.coe_toMonoidHom, semiConj_apply, LinearIsometryEquiv.symm_apply_apply,
      hr, coe_restrictHom] at this
    rw [← this]
    congr 2
    exact Subtype.ext ((hgh x).trans hy.symm)

end Class

end SymplecticReflectionGroup
