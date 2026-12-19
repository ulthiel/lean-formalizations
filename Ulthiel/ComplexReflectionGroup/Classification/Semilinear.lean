/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd

/-!
# The classes of Shephard and Todd under semilinear isometries

Let `σ : E → F` be a bijective isometry between complex inner product spaces which is linear or
antilinear. Conjugation by `σ` maps unitary transformations of `E` to unitary transformations of
`F`. We show that it maps a group of a class `c` of the list of Shephard and Todd to a group of the
same class `c`. For linear `σ` and `E = F` this is conjugacy in `U(E)`; the new cases are
different spaces, and antilinear `σ`, that is, complex conjugation of the matrices of the group.
For `G(m, p, n)` and the groups `G₄, …, G₂₂` the models are mapped to models; for the primitive
groups of rank at least three the invariants which separate the types are preserved.

These results are used for the classification of the finite quaternionic reflection groups
(`SymplecticReflectionGroup.IsComplexOfClass`). The arguments are our own.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {τ τ' : ℂ →+* ℂ} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]

section Conj

/-- Conjugation by a semilinear isometry `σ`: `g ↦ σ g σ⁻¹`. -/
noncomputable def semiConj (σ : E ≃ₛₗᵢ[τ] F) : (E ≃ₗᵢ[ℂ] E) ≃* (F ≃ₗᵢ[ℂ] F) where
  toFun g := (σ.symm.trans g).trans σ
  invFun h := (σ.trans h).trans σ.symm
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g h := by ext x; simp

variable (σ : E ≃ₛₗᵢ[τ] F)

@[simp] theorem semiConj_apply (g : E ≃ₗᵢ[ℂ] E) (x : F) : semiConj σ g x = σ (g (σ.symm x)) :=
  rfl

theorem semiConj_symm_apply (h : F ≃ₗᵢ[ℂ] F) (x : E) :
    (semiConj σ).symm h x = σ.symm (h (σ x)) := rfl

end Conj

section Inner

variable (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
include hτ

theorem tau_ofReal (r : ℝ) : τ (r : ℂ) = r := by
  rcases hτ with rfl | rfl
  · rfl
  · exact Complex.conj_ofReal r

/-- A linear or antilinear isometry maps inner products by `τ`. -/
theorem inner_semi (σ : E ≃ₛₗᵢ[τ] F) (x y : E) :
    inner ℂ (σ x) (σ y) = τ (inner ℂ x y) := by
  rcases hτ with rfl | rfl
  · obtain rfl : τ' = RingHom.id ℂ := by
      simpa using RingHomInvPair.comp_eq (σ := RingHom.id ℂ) (σ' := τ')
    exact σ.inner_map_map x y
  · have hI : (Complex.I : ℂ) • σ y = σ ((-Complex.I) • y) := by
      rw [LinearIsometryEquiv.map_smulₛₗ]; simp
    have h1 : ‖σ x - (RCLike.I : ℂ) • σ y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
      rw [show (RCLike.I : ℂ) = Complex.I from rfl, hI, ← map_sub, σ.norm_map]
      congr 1; rw [neg_smul, sub_neg_eq_add]
    have h2 : ‖σ x + (RCLike.I : ℂ) • σ y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
      rw [show (RCLike.I : ℂ) = Complex.I from rfl, hI, ← map_add, σ.norm_map]
      congr 1; rw [neg_smul, ← sub_eq_add_neg]
    rw [inner_eq_sum_norm_sq_div_four (σ x), inner_eq_sum_norm_sq_div_four x, h1, h2,
      ← map_add, ← map_sub, σ.norm_map, σ.norm_map]
    simp only [map_div₀, map_add, map_sub, map_mul, map_pow, RCLike.conj_ofReal]
    rw [show (RCLike.I : ℂ) = Complex.I from rfl, Complex.conj_I,
      show starRingEnd ℂ (4 : ℂ) = 4 from map_ofNat _ 4]
    ring

end Inner

section Sub

variable (σ : E ≃ₛₗᵢ[τ] F)

theorem semiConj_symm : semiConj σ.symm = (semiConj σ).symm := by
  ext h x; rfl

/-- The image `σ W` of a subspace `W`. -/
def mapS (W : Submodule ℂ E) : Submodule ℂ F := W.comap σ.symm.toLinearEquiv.toLinearMap

variable {σ}

theorem mem_mapS {W : Submodule ℂ E} {y : F} : y ∈ mapS σ W ↔ σ.symm y ∈ W := Iff.rfl

@[simp] theorem apply_mem_mapS {W : Submodule ℂ E} {x : E} : σ x ∈ mapS σ W ↔ x ∈ W := by
  rw [mem_mapS, LinearIsometryEquiv.symm_apply_apply]

variable (σ)

@[simp] theorem mapS_symm (W : Submodule ℂ E) : mapS σ.symm (mapS σ W) = W := by
  ext x; rw [mem_mapS, mem_mapS, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem mapS_symm' (W : Submodule ℂ F) : mapS σ (mapS σ.symm W) = W := by
  ext x; rw [mem_mapS, mem_mapS, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

theorem mapS_injective : Function.Injective (mapS σ) := fun W W' h => by
  rw [← mapS_symm σ W, h, mapS_symm]

theorem finrank_mapS (W : Submodule ℂ E) : finrank ℂ (mapS σ W) = finrank ℂ W := by
  let e : W ≃+ mapS σ W :=
    { toFun := fun x => ⟨σ x, apply_mem_mapS.mpr x.2⟩
      invFun := fun y => ⟨σ.symm y, y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hb : Function.Bijective τ :=
    ⟨fun a b h => by simpa using congrArg τ' h, fun z => ⟨τ' z, by simp⟩⟩
  have := lift_rank_eq_of_equiv_equiv τ e hb (fun c x => Subtype.ext (by
    simp [e, LinearIsometryEquiv.map_smulₛₗ]))
  have h2 := congrArg Cardinal.toNat this
  simp only [Cardinal.toNat_lift] at h2
  exact h2.symm

theorem mapS_span_singleton (a : E) : mapS σ (ℂ ∙ a) = ℂ ∙ σ a := by
  ext y
  rw [mem_mapS, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨τ c, by rw [← LinearIsometryEquiv.map_smulₛₗ, hc, LinearIsometryEquiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨τ' c, by rw [LinearIsometryEquiv.map_smulₛₗ σ.symm]; simp⟩

theorem range_semiConj (g : E ≃ₗᵢ[ℂ] E) :
    LinearMap.range (1 - linMap (semiConj σ g)) = mapS σ (LinearMap.range (1 - linMap g)) := by
  ext y
  rw [mem_mapS, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨σ.symm x, by simp⟩
  · rintro ⟨x, hx⟩
    refine ⟨σ x, ?_⟩
    have := congrArg σ hx
    simpa using this

theorem orderOf_semiConj (g : E ≃ₗᵢ[ℂ] E) : orderOf (semiConj σ g) = orderOf g :=
  MulEquiv.orderOf_eq _ _

theorem isReflection_semiConj_iff (g : E ≃ₗᵢ[ℂ] E) :
    IsReflection (linMap (semiConj σ g)) ↔ IsReflection (linMap g) := by
  rw [IsReflection, IsReflection, isOfFinOrder_linMap_iff, isOfFinOrder_linMap_iff,
    ← orderOf_pos_iff, ← orderOf_pos_iff, orderOf_semiConj, range_semiConj, finrank_mapS]

theorem map_semiConj_symm (G : Subgroup (E ≃ₗᵢ[ℂ] E)) :
    (G.map (semiConj σ).toMonoidHom).map (semiConj σ.symm).toMonoidHom = G := by
  rw [Subgroup.map_map, semiConj_symm]
  convert Subgroup.map_id G
  ext g x; simp

theorem mem_map_semiConj {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {g : E ≃ₗᵢ[ℂ] E} :
    semiConj σ g ∈ G.map (semiConj σ).toMonoidHom ↔ g ∈ G :=
  ⟨fun ⟨_, hg', he⟩ => (semiConj σ).injective he ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩

theorem isUnitaryReflectionGroup_map {G : Subgroup (E ≃ₗᵢ[ℂ] E)}
    (hG : IsUnitaryReflectionGroup G) :
    IsUnitaryReflectionGroup (G.map (semiConj σ).toMonoidHom) := by
  have : Finite G := hG.1
  refine ⟨Finite.of_surjective _ ((semiConj σ).toMonoidHom.subgroupMap_surjective G), ?_⟩
  conv_rhs => rw [← hG.2]
  rw [MonoidHom.map_closure]
  congr 1
  ext h
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hr⟩
    exact ⟨g, ⟨hg, (isReflection_semiConj_iff σ g).mp hr⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hr⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, (isReflection_semiConj_iff σ g).mpr hr⟩

theorem isIrreducible_map {G : Subgroup (E ≃ₗᵢ[ℂ] E)}
    (hG : IsIrreducible (linMaps (G : Set (E ≃ₗᵢ[ℂ] E)))) :
    IsIrreducible (linMaps ((G.map (semiConj σ).toMonoidHom : Subgroup _) :
      Set (F ≃ₗᵢ[ℂ] F))) := by
  intro W hW
  have hW' : ∀ g ∈ linMaps (G : Set (E ≃ₗᵢ[ℂ] E)), (mapS σ.symm W).map g ≤ mapS σ.symm W := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    have := hW _ ⟨semiConj σ g, ⟨g, hg, rfl⟩, rfl⟩ ⟨σ x, hx, rfl⟩
    rw [mem_mapS, LinearIsometryEquiv.symm_symm]
    simpa using this
  rcases hG _ hW' with h | h
  · left
    rw [← mapS_symm' σ W, h]
    ext x; simp [mem_mapS]
  · right
    rw [← mapS_symm' σ W, h]
    ext x; simp [mem_mapS]

theorem le_mapS_span (S : Set E) :
    Submodule.span ℂ S ≤ mapS σ.symm (Submodule.span ℂ (σ '' S)) :=
  Submodule.span_le.mpr fun x hx => by
    rw [SetLike.mem_coe, mem_mapS, LinearIsometryEquiv.symm_symm]
    exact Submodule.subset_span ⟨x, hx, rfl⟩

theorem span_image_semi_eq_top {S : Set E} (hS : Submodule.span ℂ S = ⊤) :
    Submodule.span ℂ (σ '' S) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have := le_mapS_span σ S (hS ▸ Submodule.mem_top : σ.symm y ∈ Submodule.span ℂ S)
  rwa [mem_mapS, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply] at this

end Sub

section Monomial

variable (σ : E ≃ₛₗᵢ[τ] F) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
include hτ

theorem orthonormal_semi {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun i => σ (v i)) := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [inner_semi hτ, hv]
  split_ifs <;> simp

/-- The orthonormal basis `σ b`. -/
noncomputable def semiBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    OrthonormalBasis ι ℂ F :=
  OrthonormalBasis.mk (orthonormal_semi σ hτ b.orthonormal) (by
    rw [show Set.range (fun i => σ (b i)) = σ '' Set.range b from Set.range_comp _ _,
      span_image_semi_eq_top σ (by rw [← b.coe_toBasis, b.toBasis.span_eq])])

@[simp] theorem semiBasis_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (i : ι) :
    semiBasis σ hτ b i = σ (b i) := by
  simp [semiBasis]

theorem map_semiConj_monomialGroup {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (m p : ℕ) :
    (monomialGroup b m p).map (semiConj σ).toMonoidHom = monomialGroup (semiBasis σ hτ b) m p := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨π, θ, hθ, hp, hb⟩ := mem_monomialGroup.mp hg
    refine mem_monomialGroup.mpr ⟨π, fun i => τ (θ i), fun i => by rw [← map_pow, hθ, map_one],
      by rw [← map_prod, ← map_pow, hp, map_one], fun i => ?_⟩
    simp [hb, LinearIsometryEquiv.map_smulₛₗ]
  · intro hh
    obtain ⟨π, θ, hθ, hp, hb⟩ := mem_monomialGroup.mp hh
    refine ⟨(semiConj σ).symm h, mem_monomialGroup.mpr ⟨π, fun i => τ' (θ i),
      fun i => by rw [← map_pow, hθ, map_one], by rw [← map_prod, ← map_pow, hp, map_one],
      fun i => ?_⟩, by simp⟩
    have := hb i
    simp only [semiBasis_apply] at this
    rw [semiConj_symm_apply, this, LinearIsometryEquiv.map_smulₛₗ, σ.symm_apply_apply]

end Monomial

section RankTwo

variable (σ : E ≃ₛₗᵢ[τ] F)

theorem semiConj_mem_scalars_iff (g : E ≃ₗᵢ[ℂ] E) : semiConj σ g ∈ scalars ↔ g ∈ scalars := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨τ' c, fun x => ?_⟩
    have := hc (σ x)
    simp only [semiConj_apply, σ.symm_apply_apply] at this
    rw [← σ.symm_apply_apply (g x), this, LinearIsometryEquiv.map_smulₛₗ, σ.symm_apply_apply]
  · rintro ⟨c, hc⟩
    exact ⟨τ c, fun y => by rw [semiConj_apply, hc, LinearIsometryEquiv.map_smulₛₗ,
      σ.apply_symm_apply]⟩

theorem map_semiConj_scalars :
    (scalars : Subgroup (E ≃ₗᵢ[ℂ] E)).map (semiConj σ).toMonoidHom = scalars := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (semiConj_mem_scalars_iff σ g).mpr hg
  · intro hh
    refine ⟨(semiConj σ).symm h, (semiConj_mem_scalars_iff σ _).mp (by simpa using hh), by simp⟩

theorem image_semiConj {S : Set (E ≃ₗᵢ[ℂ] E)} {T : Set (F ≃ₗᵢ[ℂ] F)}
    (h : ∀ g, semiConj σ g ∈ T ↔ g ∈ S) : semiConj σ '' S = T := by
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (h g).mpr hg
  · intro hk
    exact ⟨(semiConj σ).symm k, (h _).mp (by simpa using hk), by simp⟩

theorem map_linMap_semiConj (h : E ≃ₗᵢ[ℂ] E) (ℓ : Submodule ℂ E) :
    (mapS σ ℓ).map (linMap (semiConj σ h)) = mapS σ (ℓ.map (linMap h)) := by
  ext y
  rw [mem_mapS, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨σ.symm x, hx, by simp⟩
  · rintro ⟨z, hz, hzy⟩
    refine ⟨σ z, apply_mem_mapS.mpr hz, ?_⟩
    simp only [linMap_apply, semiConj_apply, σ.symm_apply_apply] at hzy ⊢
    rw [hzy, σ.apply_symm_apply]

theorem inOrbit_semi (H : Subgroup (E ≃ₗᵢ[ℂ] E)) (ℓ m : Submodule ℂ E) :
    InOrbit (H.map (semiConj σ).toMonoidHom) (mapS σ ℓ) (mapS σ m) ↔ InOrbit H ℓ m := by
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, he⟩
    refine ⟨h, hh, mapS_injective σ ?_⟩
    rw [he]; exact map_linMap_semiConj σ h ℓ
  · rintro ⟨h, hh, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, (map_linMap_semiConj σ h ℓ).symm⟩

theorem map_semiConj_labelGroup (H : Subgroup (E ≃ₗᵢ[ℂ] E)) (e₁ e₂ : E)
    (D : ℕ → Prop → Prop → Prop) :
    (labelGroup H e₁ e₂ D).map (semiConj σ).toMonoidHom =
      labelGroup (H.map (semiConj σ).toMonoidHom) (σ e₁) (σ e₂) D := by
  rw [labelGroup, MonoidHom.map_closure, labelGroup]
  congr 1
  refine image_semiConj σ fun g => ?_
  simp only [Set.mem_ofPred_eq]
  rw [mem_map_semiConj, isReflection_semiConj_iff, orderOf_semiConj, range_semiConj,
    ← mapS_span_singleton, ← mapS_span_singleton, inOrbit_semi, inOrbit_semi]

variable (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
include hτ

theorem semiConj_mem_reflSet_iff {a : E} {ζ : ℂ} {r : E ≃ₗᵢ[ℂ] E} :
    semiConj σ r ∈ reflSet (σ a) (τ ζ) ↔ r ∈ reflSet a ζ := by
  constructor
  · intro h x
    have := h (σ x)
    rw [semiConj_apply, σ.symm_apply_apply, inner_semi hτ σ] at this
    apply σ.injective
    rw [this, map_add, LinearIsometryEquiv.map_smulₛₗ, map_mul, map_sub, map_one]
  · intro h y
    rw [semiConj_apply, h, map_add, LinearIsometryEquiv.map_smulₛₗ, σ.apply_symm_apply,
      map_mul, map_sub, map_one, ← inner_semi hτ σ, σ.apply_symm_apply]

theorem normRoot_semi (e₁ e₂ : E) (c : ℝ) :
    σ (normRoot e₁ e₂ c) = normRoot (σ e₁) (σ e₂) c := by
  simp only [normRoot, map_add, LinearIsometryEquiv.map_smulₛₗ, tau_ofReal hτ]

omit hτ in
/-- The inverse of a reflection with root `a` and eigenvalue `ζ`, `|ζ| = 1`, has root `a` and
eigenvalue `ζ̄`. -/
theorem inv_mem_reflSet {a : F} (ha : ‖a‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : F ≃ₗᵢ[ℂ] F}
    (hr : r ∈ reflSet a ζ) : r⁻¹ ∈ reflSet a (starRingEnd ℂ ζ) := by
  intro x
  set y := r⁻¹ x
  have hy : r y = x := by simp [y, LinearIsometryEquiv.coe_inv]
  have haa : inner ℂ a a = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hζζ : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζ]; simp
  have h1 : x = y + ((ζ - 1) * inner ℂ a y) • a := by rw [← hy, hr]
  have h2 : inner ℂ a x = ζ * inner ℂ a y := by
    rw [h1, inner_add_right, inner_smul_right, haa]; ring
  have h3 : inner ℂ a y = starRingEnd ℂ ζ * inner ℂ a x := by
    rw [h2, ← mul_assoc, hζζ, one_mul]
  change y = x + ((starRingEnd ℂ ζ - 1) * inner ℂ a x) • a
  calc y = y + (0 : ℂ) • a := by simp
    _ = y + ((ζ - 1) * inner ℂ a y + (starRingEnd ℂ ζ - 1) * inner ℂ a x) • a := by
        congr 2; rw [h3]; linear_combination (-inner ℂ a x) * hζζ
    _ = x + ((starRingEnd ℂ ζ - 1) * inner ℂ a x) • a := by
        rw [add_smul, ← add_assoc, ← h1]

omit hτ in
theorem closure_reflSet_conj {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Subgroup.closure (reflSet a (starRingEnd ℂ ζ) ∪ reflSet b (starRingEnd ℂ ζ)) =
      Subgroup.closure (reflSet a ζ ∪ reflSet b ζ) := by
  have key : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → Subgroup.closure (reflSet a (starRingEnd ℂ ξ) ∪
      reflSet b (starRingEnd ℂ ξ)) ≤ Subgroup.closure (reflSet a ξ ∪ reflSet b ξ) := by
    intro ξ hξ
    have hξ' : ‖starRingEnd ℂ ξ‖ = 1 := by rw [Complex.norm_conj, hξ]
    rw [Subgroup.closure_le]
    rintro r (hr | hr)
    · have := inv_mem_reflSet ha hξ' hr
      rw [Complex.conj_conj] at this
      simpa using Subgroup.inv_mem _ (Subgroup.subset_closure
        ((Set.mem_union _ _ _).mpr (Or.inl this)))
    · have := inv_mem_reflSet hb hξ' hr
      rw [Complex.conj_conj] at this
      simpa using Subgroup.inv_mem _ (Subgroup.subset_closure
        ((Set.mem_union _ _ _).mpr (Or.inr this)))
  refine le_antisymm (key hζ) ?_
  have := key (ξ := starRingEnd ℂ ζ) (by rw [Complex.norm_conj, hζ])
  rwa [Complex.conj_conj] at this

omit hτ in
theorem cT_mem (t : ℕ) : 0 ≤ cT t ∧ cT t ≤ 1 := by
  have h5 := Real.sqrt_nonneg 5
  have h5' : √5 ≤ 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  unfold cT
  split_ifs <;> constructor <;> norm_num <;> linarith

theorem map_semiConj_modelGroup {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) (t : ℕ) :
    (modelGroup e₁ e₂ t).map (semiConj σ).toMonoidHom = modelGroup (σ e₁) (σ e₂) t := by
  rw [modelGroup, Subgroup.map_sup, MonoidHom.map_closure, map_semiConj_scalars, modelGroup,
    ← normRoot_semi σ hτ]
  have himg : semiConj σ '' (reflSet e₁ (zetaT t) ∪ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t)) =
      reflSet (σ e₁) (τ (zetaT t)) ∪ reflSet (σ (normRoot e₁ e₂ (cT t))) (τ (zetaT t)) :=
    image_semiConj σ fun g => by
      rw [Set.mem_union, Set.mem_union, semiConj_mem_reflSet_iff σ hτ,
        semiConj_mem_reflSet_iff σ hτ]
  rw [MulEquiv.coe_toMonoidHom, himg]
  rcases hτ with rfl | rfl
  · rfl
  · rw [closure_reflSet_conj (a := σ e₁) (b := σ (normRoot e₁ e₂ (cT t))) (by rw [σ.norm_map, he₁])
      (by rw [σ.norm_map, norm_normRoot he₁ he₂ h₁₂ (cT_mem t).1 (cT_mem t).2]) (norm_zetaT t)]

theorem map_semiConj_stGroup {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) (k : ℕ) :
    (stGroup k e₁ e₂).map (semiConj σ).toMonoidHom = stGroup k (σ e₁) (σ e₂) := by
  rw [stGroup, map_semiConj_labelGroup, map_semiConj_modelGroup σ hτ he₁ he₂ h₁₂, stGroup]

end RankTwo

theorem finrank_semi (σ : E ≃ₛₗᵢ[τ] F) : finrank ℂ F = finrank ℂ E := by
  have := finrank_mapS σ ⊤
  have h : mapS σ (⊤ : Submodule ℂ E) = ⊤ := by ext; simp [mem_mapS]
  rwa [h, finrank_top, finrank_top] at this

section Prim

variable (σ : E ≃ₛₗᵢ[τ] F) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)

omit [RingHomInvPair τ' τ] in
theorem tau'_cases (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) :
    τ' = RingHom.id ℂ ∨ τ' = starRingEnd ℂ := by
  rcases hτ with rfl | rfl
  · left; simpa using RingHomInvPair.comp_eq (σ := RingHom.id ℂ) (σ' := τ')
  · right
    refine RingHom.ext fun z => ?_
    have := RingHomInvPair.comp_apply_eq (σ := starRingEnd ℂ) (σ' := τ') (x := starRingEnd ℂ z)
    rwa [Complex.conj_conj] at this

/-- The images of a set of lines. -/
def mapLinesS (L : Set (Submodule ℂ E)) : Set (Submodule ℂ F) := mapS σ '' L

theorem mapLinesS_symm (L : Set (Submodule ℂ E)) : mapLinesS σ.symm (mapLinesS σ L) = L := by
  simp [mapLinesS, Set.image_image]

include hτ

theorem norm_tau (z : ℂ) : ‖τ z‖ = ‖z‖ := by
  rcases hτ with rfl | rfl
  · rfl
  · exact Complex.norm_conj z

omit hτ in
theorem rootLines_map_semiConj (G : Subgroup (E ≃ₗᵢ[ℂ] E)) :
    rootLines (G.map (semiConj σ).toMonoidHom) = mapLinesS σ (rootLines G) := by
  ext ℓ
  constructor
  · rintro ⟨_, ⟨r, hrG, rfl⟩, hr, rfl⟩
    exact ⟨_, ⟨r, hrG, (isReflection_semiConj_iff σ r).mp hr, rfl⟩, (range_semiConj σ r).symm⟩
  · rintro ⟨_, ⟨r, hrG, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hrG, rfl⟩, (isReflection_semiConj_iff σ r).mpr hr, range_semiConj σ r⟩

omit hτ in
theorem hasReflOfOrder_map_semiConj {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {n : ℕ}
    (h : HasReflOfOrder G n) : HasReflOfOrder (G.map (semiConj σ).toMonoidHom) n := by
  obtain ⟨r, hrG, hr, hn⟩ := h
  exact ⟨_, ⟨r, hrG, rfl⟩, (isReflection_semiConj_iff σ r).mpr hr,
    by rw [show (semiConj σ).toMonoidHom r = semiConj σ r from rfl, orderOf_semiConj, hn]⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem lineReflection_mapS {ℓ : Submodule ℂ E} (hℓ : finrank ℂ ℓ = 1) :
    lineReflection (mapS σ ℓ) = semiConj σ (lineReflection ℓ) := by
  obtain ⟨a, ha, rfl⟩ := exists_norm_eq_one_eq_span hℓ
  ext y
  rw [mapS_span_singleton, lineReflection_apply_of_eq_span (by rw [σ.norm_map, ha]) rfl,
    semiConj_apply, lineReflection_apply_of_eq_span ha rfl, map_sub,
    LinearIsometryEquiv.map_smulₛₗ, σ.apply_symm_apply, map_mul, ← inner_semi hτ σ,
    σ.apply_symm_apply]
  congr 3
  simpa using (tau_ofReal hτ 2).symm

theorem isKSystem_mapLinesS {k : ℕ} {L : Set (Submodule ℂ E)} (h : IsKSystem k L) :
    IsKSystem k (mapLinesS σ L) := by
  obtain ⟨hsys, hstar, hord, ℓ₀, hℓ₀, m₀, hm₀, hk⟩ := h
  have hconj : ∀ ℓ ∈ L, ∀ m ∈ L, lineReflection (mapS σ ℓ) * lineReflection (mapS σ m) =
      semiConj σ (lineReflection ℓ * lineReflection m) := fun ℓ hℓ m hm => by
    rw [lineReflection_mapS σ hτ (hsys ℓ hℓ), lineReflection_mapS σ hτ (hsys m hm), map_mul]
  refine ⟨?_, ?_, ?_, _, ⟨ℓ₀, hℓ₀, rfl⟩, _, ⟨m₀, hm₀, rfl⟩, ?_⟩
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    rw [finrank_mapS]; exact hsys ℓ hℓ
  · rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨m, hm, rfl⟩
    refine ⟨m.map (linMap (lineReflection ℓ)), hstar ℓ hℓ m hm, ?_⟩
    rw [lineReflection_mapS σ hτ (hsys ℓ hℓ), map_linMap_semiConj]
  · rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨m, hm, rfl⟩
    rw [hconj ℓ hℓ m hm, orderOf_semiConj, ← orderOf_pos_iff, orderOf_semiConj, orderOf_pos_iff]
    exact hord ℓ hℓ m hm
  · rw [hconj ℓ₀ hℓ₀ m₀ hm₀, orderOf_semiConj, hk]

theorem im_tau (z : ℂ) : (τ z).im = 0 ↔ z.im = 0 := by
  rcases hτ with rfl | rfl
  · rfl
  · rw [Complex.conj_im, neg_eq_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem isRealSet_mapLinesS {L : Set (Submodule ℂ E)} (h : IsRealSet L) :
    IsRealSet (mapLinesS σ L) := by
  rintro _ ⟨ℓ₁, h₁, rfl⟩ _ ⟨ℓ₂, h₂, rfl⟩ _ ⟨ℓ₃, h₃, rfl⟩ x₁ hx₁ x₂ hx₂ x₃ hx₃
  rw [← σ.apply_symm_apply x₁, ← σ.apply_symm_apply x₂, ← σ.apply_symm_apply x₃,
    inner_semi hτ σ, inner_semi hτ σ, inner_semi hτ σ, ← map_mul, ← map_mul, im_tau hτ]
  exact h _ h₁ _ h₂ _ h₃ _ hx₁ _ hx₂ _ hx₃

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem has45Triple_mapLinesS {L : Set (Submodule ℂ E)} (h : Has45Triple L) :
    Has45Triple (mapLinesS σ L) := by
  obtain ⟨x, y, z, hx, hy, hz, hx0, hy0, hz0, hxy, hxz, hyz⟩ := h
  have hU : ∀ a b : E, Is45 a b → Is45 (σ a) (σ b) := fun a b h => by
    rwa [Is45, inner_semi hτ σ, norm_tau hτ, σ.norm_map, σ.norm_map]
  refine ⟨σ x, σ y, σ z, ⟨_, hx, mapS_span_singleton σ x⟩, ⟨_, hy, mapS_span_singleton σ y⟩,
    ⟨_, hz, mapS_span_singleton σ z⟩, ?_, ?_, ?_, hU _ _ hxy, hU _ _ hxz, hU _ _ hyz⟩ <;>
    simpa

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem hasOrthSet_mapLinesS {m : ℕ} {L : Set (Submodule ℂ E)} (h : HasOrthSet m L) :
    HasOrthSet m (mapLinesS σ L) := by
  obtain ⟨x, hx, hx0, horth⟩ := h
  refine ⟨fun i => σ (x i), fun i => ⟨_, hx i, mapS_span_singleton σ (x i)⟩, fun i => ?_,
    fun i j hij => by rw [inner_semi hτ σ, horth i j hij, map_zero]⟩
  simpa using hx0 i

theorem realizes_map_semiConj {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {s : Sig}
    (h : Realizes G s) : Realizes (G.map (semiConj σ).toMonoidHom) s := by
  have hτ' := tau'_cases hτ
  have back : ∀ {n}, HasReflOfOrder (G.map (semiConj σ).toMonoidHom) n → HasReflOfOrder G n :=
    fun hn => by
      have := hasReflOfOrder_map_semiConj σ.symm hn
      rwa [map_semiConj_symm] at this
  have hR := rootLines_map_semiConj σ G
  have hsymm := mapLinesS_symm σ (rootLines G)
  refine ⟨fun n hn => (finrank_semi σ).trans (h.dim n hn),
    ⟨fun hn => h.o3.mp (back hn), fun hb => hasReflOfOrder_map_semiConj σ (h.o3.mpr hb)⟩,
    ⟨fun hn => h.o2.mp (back hn), fun hb => hasReflOfOrder_map_semiConj σ (h.o2.mpr hb)⟩,
    fun k hk => hR ▸ isKSystem_mapLinesS σ hτ (h.k k hk), fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb => ?_⟩
  · rw [hR, ← h.real b hb]
    exact ⟨fun hR' => hsymm ▸ isRealSet_mapLinesS σ.symm hτ' hR', isRealSet_mapLinesS σ hτ⟩
  · rw [hR, ← h.h45 b hb]
    exact ⟨fun hR' => hsymm ▸ has45Triple_mapLinesS σ.symm hτ' hR', has45Triple_mapLinesS σ hτ⟩
  · rw [hR, ← h.orth4 b hb]
    exact ⟨fun hR' => hsymm ▸ hasOrthSet_mapLinesS σ.symm hτ' hR', hasOrthSet_mapLinesS σ hτ⟩
  · rw [hR, ← h.orth5 b hb]
    exact ⟨fun hR' => hsymm ▸ hasOrthSet_mapLinesS σ.symm hτ' hR', hasOrthSet_mapLinesS σ hτ⟩

end Prim

section Main

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Conjugation by a linear or antilinear isometry preserves the class.** If `G` is of class
`c` and `σ : E → F` is a bijective linear or antilinear isometry, then `σ G σ⁻¹` is of class
`c`. -/
theorem isOfClass_map_semiConj (σ : E ≃ₛₗᵢ[τ] F) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {c : STClass} (hc : c.Valid) (hG : IsOfClass G c) :
    IsOfClass (G.map (semiConj σ).toMonoidHom) c := by
  cases c with
  | cyclic m =>
    obtain ⟨b, rfl⟩ := hG; exact ⟨semiBasis σ hτ b, map_semiConj_monomialGroup σ hτ b m 1⟩
  | monomial m p n =>
    obtain ⟨b, rfl⟩ := hG; exact ⟨semiBasis σ hτ b, map_semiConj_monomialGroup σ hτ b m p⟩
  | rankTwo k =>
    obtain ⟨hd, e₁, e₂, he₁, he₂, h₁₂, rfl⟩ := hG
    exact ⟨(finrank_semi σ).trans hd, σ e₁, σ e₂, by rw [σ.norm_map, he₁],
      by rw [σ.norm_map, he₂], by rw [inner_semi hτ σ, h₁₂, map_zero],
      map_semiConj_stGroup σ hτ he₁ he₂ h₁₂ k⟩
  | prim t =>
    obtain ⟨hrefl, hirr⟩ := isOfClass_spec hc hG
    have h3 := three_le_finrank_of_isPrimGroup hG.1 hG.2
    have hdF := finrank_semi σ
    obtain ⟨c', ⟨hc', hG'⟩, -⟩ := existsUnique_stClass (isUnitaryReflectionGroup_map σ hrefl)
      (isIrreducible_map σ hirr) (by omega)
    cases c' with
    | cyclic m => obtain ⟨b, -⟩ := hG'; have := finrank_of_basis b; omega
    | monomial m p n =>
      obtain ⟨b, hb⟩ := hG'
      have hι : 1 < Fintype.card (Fin n) := by simp; have := hc'.2.2.1; omega
      exfalso
      apply map_conj_ne_monomialGroup_of_isPrimGroup hG.1 hG.2 1 hι
        (semiBasis σ.symm (tau'_cases hτ) b) m p
      rw [← map_semiConj_monomialGroup σ.symm (tau'_cases hτ), ← hb, map_semiConj_symm]
      ext g; simp
    | rankTwo k => have := hG'.1; omega
    | prim t' =>
      have r := realizes_map_semiConj σ hτ (realizes_of_isPrimGroup hG.1)
      rw [← hdF] at r
      obtain rfl : t = t' := by
        by_contra hne
        exact not_compat _ hne (compat_of_realizes r (realizes_of_isPrimGroup hG'.1))
      exact hG'

/-- **The class is invariant under linear and antilinear isometries.** If `G` is of class `c`
and `σ G σ⁻¹` is of class `c'`, then `c = c'`. -/
theorem stClass_eq_of_semiConj (σ : E ≃ₛₗᵢ[τ] F) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid)
    (hG : IsOfClass G c) (hG' : IsOfClass (G.map (semiConj σ).toMonoidHom) c') : c = c' :=
  stClass_eq_of_conj hc hc' (isOfClass_map_semiConj σ hτ hc hG) hG' 1 (by ext g; simp)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem semiConj_trans (u : E ≃ₗᵢ[ℂ] F) (v : F ≃ₗᵢ[ℂ] F) (g : E ≃ₗᵢ[ℂ] E) :
    semiConj (u.trans v) g = MulAut.conj v (semiConj u g) := by
  ext x; simp [MulAut.conj_apply, LinearIsometryEquiv.coe_inv]

/-- **Groups of the same class on spaces of the same dimension are conjugate** by a linear
isometry. -/
theorem exists_semiConj_of_isOfClass (hd : finrank ℂ E = finrank ℂ F)
    {G : Subgroup (E ≃ₗᵢ[ℂ] E)} {G' : Subgroup (F ≃ₗᵢ[ℂ] F)} {c : STClass} (hc : c.Valid)
    (hG : IsOfClass G c) (hG' : IsOfClass G' c) :
    ∃ u : E ≃ₗᵢ[ℂ] F, G.map (semiConj u).toMonoidHom = G' := by
  let u₀ : E ≃ₗᵢ[ℂ] F := (stdOrthonormalBasis ℂ E).equiv (stdOrthonormalBasis ℂ F) (finCongr hd)
  obtain ⟨v, hv⟩ := exists_conj_of_isOfClass (isOfClass_map_semiConj u₀ (Or.inl rfl) hc hG) hG'
  refine ⟨u₀.trans v, ?_⟩
  rw [← hv, Subgroup.map_map]
  congr 1

end Main

end ComplexReflectionGroup
