/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Decomposition

/-!
# Complex symplectic reflection groups from unitary reflection groups

Let `J` be a quaternionic structure on `V`. A subspace `W` is *Lagrangian* if `J W = Wᗮ`; then
`V = W ⊕ J W` and `ω_J` vanishes on `W`. Let `P` be the orthogonal projection onto `W`. A unitary
isomorphism `u : W → W'` between Lagrangian subspaces extends to the unitary transformation
`u_ℍ v = u (P v) - J (u (P (J v)))` of `V`, which commutes with `J`
(`SymplecticReflectionGroup.extend`). Since `V = W + J W`, this is the unique quaternion-linear
map extending `u`. For `W' = W`, the map `u ↦ u_ℍ` is an injective homomorphism from `U(W)` to the
unitary transformations commuting with `J`, and every unitary transformation commuting with `J` and
mapping `W` onto itself is `u_ℍ` for its restriction `u`.

For a group `H` of unitary transformations of `W`, its *scalar extension* is
`H_ℍ = {u_ℍ : u ∈ H}` (`SymplecticReflectionGroup.extendGroup`): the group `H` with its scalars
extended from `ℂ` to the quaternions. In symplectic terms, `V` is `W ⊕ W*` with its standard
symplectic form, and `H_ℍ` is `H` acting diagonally, the symplectic double of `H`.

This gives the converse of `SymplecticReflectionGroup.restrictGroup_of_lagrangian`: for a unitary
reflection group `H` on `W`, the group `H_ℍ` is a symplectic reflection group which leaves `W`
invariant and restricts to `H`, and `H_ℍ` is symplectically irreducible if `H` is irreducible.
Conversely, a symplectic reflection group `G` leaving `W` invariant is the scalar extension of its
restriction to `W` (`SymplecticReflectionGroup.extendGroup_restrictGroup`). So the symplectically
irreducible complex symplectic reflection groups are exactly the groups `H_ℍ` for the irreducible
unitary reflection groups `H` on Lagrangian subspaces [Coh80, §1].

Used for the complex groups in the classification (`SymplecticReflectionGroup.classification`) and
for the construction of Cohen's groups `E(H)` (`SymplecticReflectionGroup.cohenE`).

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

/-- A subspace `W` is *Lagrangian* for the quaternionic structure `J` if `J W = Wᗮ`. -/
def IsLagrangian (J : QuaternionicStructure V) (W : Submodule ℂ V) : Prop :=
  J.mapSubmodule W = Wᗮ

namespace IsLagrangian

variable {W : Submodule ℂ V} (hW : IsLagrangian J W)
include hW

omit [FiniteDimensional ℂ V] in
theorem mem_orthogonal_iff {x : V} : x ∈ Wᗮ ↔ J x ∈ W := by
  rw [← hW, J.mem_mapSubmodule]

omit [FiniteDimensional ℂ V] in
theorem map_mem_orthogonal {x : V} (hx : x ∈ W) : J x ∈ Wᗮ :=
  hW ▸ J.map_mem_mapSubmodule hx

theorem starProjection_map_of_mem {x : V} (hx : x ∈ W) : W.starProjection (J x) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff W).mpr (hW.map_mem_orthogonal hx)

/-- `P (J v) = J (v - P v)`. -/
theorem starProjection_map (v : V) :
    W.starProjection (J v) = J (v - W.starProjection v) := by
  have h1 : J (v - W.starProjection v) ∈ W :=
    hW.mem_orthogonal_iff.mp (W.sub_starProjection_mem_orthogonal v)
  have e : J v = J (W.starProjection v) + J (v - W.starProjection v) := by
    rw [← J.map_add, add_sub_cancel]
  rw [e, map_add, hW.starProjection_map_of_mem (W.starProjection_apply_mem v), zero_add,
    Submodule.starProjection_eq_self_iff.mpr h1]

end IsLagrangian

omit [FiniteDimensional ℂ V] in
theorem norm_map_J (x : V) : ‖J x‖ = ‖x‖ := by
  have := J.inner_map_map x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

section Extend

variable {W W' : Submodule ℂ V} (hW : IsLagrangian J W) (hW' : IsLagrangian J W')

/-- The linear map `v ↦ u (P v) - J (u (P (J v)))`. -/
noncomputable def extendLinear (J : QuaternionicStructure V) (u : W ≃ₗᵢ[ℂ] W') : V →ₗ[ℂ] V :=
  (W'.subtype ∘ₗ u.toLinearEquiv.toLinearMap ∘ₗ (W.orthogonalProjectionOnto : V →ₗ[ℂ] W)) -
    J.toLinearMap.comp ((W'.subtype ∘ₗ u.toLinearEquiv.toLinearMap ∘ₗ
      (W.orthogonalProjectionOnto : V →ₗ[ℂ] W)).comp J.toLinearMap)

theorem extendLinear_apply (u : W ≃ₗᵢ[ℂ] W') (v : V) :
    extendLinear J u v = (u ⟨W.starProjection v, W.starProjection_apply_mem v⟩ : V) -
      J (u ⟨W.starProjection (J v), W.starProjection_apply_mem _⟩) := by
  have e : ∀ x : V,
      W.orthogonalProjectionOnto x = ⟨W.starProjection x, W.starProjection_apply_mem x⟩ :=
    fun x => Subtype.ext (Submodule.starProjection_apply W x).symm
  simp only [extendLinear, LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    e]
  rfl

include hW hW' in
theorem norm_extendLinear (u : W ≃ₗᵢ[ℂ] W') (v : V) : ‖extendLinear J u v‖ = ‖v‖ := by
  rw [extendLinear_apply]
  set a : W' := u ⟨W.starProjection v, W.starProjection_apply_mem v⟩
  set b : W' := u ⟨W.starProjection (J v), W.starProjection_apply_mem _⟩
  have hab : ⟪(a : V), -J b⟫_ℂ = 0 := by
    rw [inner_neg_right, neg_eq_zero]
    exact Submodule.inner_right_of_mem_orthogonal a.2 (hW'.map_mem_orthogonal b.2)
  have h1 : ‖(a : V) - J b‖ * ‖(a : V) - J b‖ = ‖(a : V)‖ * ‖(a : V)‖ + ‖(b : V)‖ * ‖(b : V)‖ := by
    rw [sub_eq_add_neg, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hab, norm_neg,
      norm_map_J]
  have ha : ‖(a : V)‖ = ‖W.starProjection v‖ := by
    rw [show ‖(a : V)‖ = ‖a‖ from rfl, u.norm_map]; rfl
  have hb : ‖(b : V)‖ = ‖v - W.starProjection v‖ := by
    rw [show ‖(b : V)‖ = ‖b‖ from rfl, u.norm_map]
    change ‖W.starProjection (J v)‖ = _
    rw [hW.starProjection_map, norm_map_J]
  have h2 : ‖v‖ * ‖v‖ = ‖W.starProjection v‖ * ‖W.starProjection v‖ +
      ‖v - W.starProjection v‖ * ‖v - W.starProjection v‖ := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (W.starProjection v)
      (v - W.starProjection v) (Submodule.inner_right_of_mem_orthogonal
        (W.starProjection_apply_mem v) (W.sub_starProjection_mem_orthogonal v))
    rwa [add_sub_cancel] at this
  rw [ha, hb, ← h2] at h1
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h1

/-- The extension `u_ℍ` of a unitary isomorphism `u : W → W'` between Lagrangian subspaces to a
unitary transformation of `V`: `u_ℍ v = u (P v) - J (u (P (J v)))`, where `P` is the orthogonal
projection onto `W`. -/
noncomputable def extend (u : W ≃ₗᵢ[ℂ] W') : V ≃ₗᵢ[ℂ] V :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := extendLinear J u, norm_map' := norm_extendLinear hW hW' u } rfl

theorem extend_apply (u : W ≃ₗᵢ[ℂ] W') (v : V) : extend hW hW' u v = extendLinear J u v := rfl

/-- `u_ℍ` extends `u`. -/
theorem extend_apply_of_mem (u : W ≃ₗᵢ[ℂ] W') {w : V} (hw : w ∈ W) :
    extend hW hW' u w = u ⟨w, hw⟩ := by
  rw [extend_apply, extendLinear_apply]
  have e1 : (⟨W.starProjection w, W.starProjection_apply_mem w⟩ : W) = ⟨w, hw⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hw)
  have e2 : (⟨W.starProjection (J w), W.starProjection_apply_mem _⟩ : W) = 0 :=
    Subtype.ext (hW.starProjection_map_of_mem hw)
  rw [e1, e2, map_zero, Submodule.coe_zero, J.map_zero, sub_zero]

/-- `u_ℍ` commutes with `J`. -/
theorem extend_map_J (u : W ≃ₗᵢ[ℂ] W') (v : V) :
    J (extend hW hW' u v) = extend hW hW' u (J v) := by
  rw [extend_apply, extend_apply, extendLinear_apply, extendLinear_apply, J.toLinearMap.map_sub,
    J.map_map]
  have e : (⟨W.starProjection (J (J v)), W.starProjection_apply_mem _⟩ : W) =
      -⟨W.starProjection v, W.starProjection_apply_mem _⟩ :=
    Subtype.ext (by simp [J.map_map, map_neg])
  rw [e, map_neg, Submodule.coe_neg, J.map_neg]
  abel

/-- The projection of `u_ℍ v` onto `W`. -/
theorem starProjection_extend (u : W ≃ₗᵢ[ℂ] W) (v : V) :
    W.starProjection (extend hW hW u v) = u ⟨W.starProjection v, W.starProjection_apply_mem v⟩ := by
  rw [extend_apply, extendLinear_apply, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _),
    hW.starProjection_map_of_mem (Submodule.coe_mem _), sub_zero]

theorem extend_mul (u u' : W ≃ₗᵢ[ℂ] W) :
    extend hW hW (u * u') = extend hW hW u * extend hW hW u' := by
  ext v
  change extend hW hW (u * u') v = extend hW hW u (extend hW hW u' v)
  rw [extend_apply hW hW u, extendLinear_apply]
  have e1 : (⟨W.starProjection (extend hW hW u' v), W.starProjection_apply_mem _⟩ : W) =
      u' ⟨W.starProjection v, W.starProjection_apply_mem v⟩ :=
    Subtype.ext (starProjection_extend hW u' v)
  have e2 : (⟨W.starProjection (J (extend hW hW u' v)), W.starProjection_apply_mem _⟩ : W) =
      u' ⟨W.starProjection (J v), W.starProjection_apply_mem _⟩ :=
    Subtype.ext (show W.starProjection (J (extend hW hW u' v)) = _ by
      rw [extend_map_J, starProjection_extend])
  rw [e1, e2, extend_apply, extendLinear_apply]
  rfl

theorem extend_one : extend hW hW (1 : W ≃ₗᵢ[ℂ] W) = 1 := by
  ext v
  change extendLinear J 1 v = v
  rw [extendLinear_apply]
  change W.starProjection v - J (W.starProjection (J v)) = v
  rw [hW.starProjection_map, J.map_map, sub_neg_eq_add, add_sub_cancel]

/-- The extension `u ↦ u_ℍ` as a homomorphism from `U(W)` to `U(V)`. -/
noncomputable def extendHom : (W ≃ₗᵢ[ℂ] W) →* (V ≃ₗᵢ[ℂ] V) where
  toFun := extend hW hW
  map_one' := extend_one hW
  map_mul' := extend_mul hW

theorem extendHom_apply (u : W ≃ₗᵢ[ℂ] W) : extendHom hW u = extend hW hW u := rfl

theorem extendHom_injective : Function.Injective (extendHom hW) := by
  intro u u' h
  ext w
  have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g w) h
  simp only [extendHom_apply, extend_apply_of_mem hW hW _ w.2] at this
  exact this

/-- The *scalar extension* `H_ℍ = {u_ℍ : u ∈ H}` of a group `H` of unitary transformations of a
Lagrangian subspace `W`. -/
noncomputable def extendGroup (H : Subgroup (W ≃ₗᵢ[ℂ] W)) : Subgroup (V ≃ₗᵢ[ℂ] V) :=
  H.map (extendHom hW)

/-- `u_ℍ` maps `W` onto itself. -/
theorem extend_mem_stab (u : W ≃ₗᵢ[ℂ] W) : extend hW hW u ∈ ComplexReflectionGroup.stab W := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ W)
  rintro _ ⟨w, hw, rfl⟩
  rw [linMap_apply, extend_apply_of_mem hW hW u hw]
  exact Submodule.coe_mem _

theorem restrictHom_extend (u : W ≃ₗᵢ[ℂ] W) :
    ComplexReflectionGroup.restrictHom W ⟨extend hW hW u, extend_mem_stab hW u⟩ = u := by
  ext w
  rw [ComplexReflectionGroup.coe_restrictHom, extend_apply_of_mem hW hW u w.2]

/-- A unitary transformation commuting with `J` and mapping `W` onto itself is the extension of
its restriction to `W`. -/
theorem extend_restrictHom {g : ComplexReflectionGroup.stab W} (hg : ∀ x, J (g.1 x) = g.1 (J x)) :
    extend hW hW (ComplexReflectionGroup.restrictHom W g) = g.1 := by
  ext v
  rw [extend_apply, extendLinear_apply]
  have hP : ∀ x, W.starProjection (g.1 x) = g.1 (W.starProjection x) := fun x =>
    starProjection_comm (le_of_eq g.2) x
  change (g.1 (W.starProjection v)) - J (g.1 (W.starProjection (J v))) = g.1 v
  rw [← hP, ← hP, ← hg, hW.starProjection_map, J.map_map]
  abel

end Extend

section Groups

variable {W : Submodule ℂ V} (hW : IsLagrangian J W)

open ComplexReflectionGroup

/-- The extension of a reflection of `W` is a symplectic reflection. -/
theorem isSymplecticReflection_extend {u : W ≃ₗᵢ[ℂ] W} (hu : IsReflection (linMap u)) :
    IsSymplecticReflection (linMap (extend hW hW u)) := by
  have hinf : W ⊓ J.mapSubmodule W = ⊥ := hW ▸ Submodule.inf_orthogonal_eq_bot W
  have hsup : W ⊔ J.mapSubmodule W = ⊤ :=
    hW ▸ Submodule.sup_orthogonal_of_hasOrthogonalProjection
  refine ⟨(isOfFinOrder_linMap_iff _).mpr ((extendHom hW).isOfFinOrder
    ((isOfFinOrder_linMap_iff _).mp hu.1)), ?_⟩
  have := finrank_range_restrict hinf hsup ⟨extend hW hW u, extend_mem_stab hW u⟩
    (extend_map_J hW hW u)
  rw [restrictHom_extend, hu.2] at this
  exact this

/-- **Unitary reflection groups give complex symplectic reflection groups.** For a unitary
reflection group `H` on a Lagrangian subspace `W`, the scalar extension `H_ℍ` is a symplectic
reflection group which leaves `W` invariant and restricts to `H` on `W`. -/
theorem isSymplecticReflectionGroup_extendGroup {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    (hH : IsUnitaryReflectionGroup H) :
    IsSymplecticReflectionGroup J (extendGroup hW H) ∧
      (∀ g ∈ extendGroup hW H, W.map (linMap g) ≤ W) ∧
      restrictGroup (extendGroup hW H) W = H := by
  unfold extendGroup
  have : Finite H := hH.1
  refine ⟨⟨Finite.of_surjective _ ((extendHom hW).subgroupMap_surjective H), ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩ x
    exact extend_map_J hW hW u x
  · refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
    rw [Subgroup.map_le_iff_le_comap]
    conv_lhs => rw [← hH.2]
    rw [Subgroup.closure_le]
    rintro u ⟨huH, hu⟩
    exact Subgroup.subset_closure ⟨⟨u, huH, rfl⟩, isSymplecticReflection_extend hW hu⟩
  · rintro _ ⟨u, -, rfl⟩
    exact le_of_eq (extend_mem_stab hW u)
  · ext u
    constructor
    · rintro ⟨⟨g, hgstab⟩, ⟨v, hvH, hv⟩, rfl⟩
      change restrictHom W ⟨g, hgstab⟩ ∈ H
      have : (⟨g, hgstab⟩ : stab W) = ⟨extend hW hW v, extend_mem_stab hW v⟩ :=
        Subtype.ext hv.symm
      rw [this, restrictHom_extend]
      exact hvH
    · intro hu
      refine ⟨⟨extend hW hW u, extend_mem_stab hW u⟩, ⟨u, hu, rfl⟩, restrictHom_extend hW u⟩

/-- A symplectic reflection group leaving a Lagrangian subspace `W` invariant is the scalar
extension of its restriction to `W`. -/
theorem extendGroup_restrictGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G) (hGW : ∀ g ∈ G, W.map (linMap g) ≤ W) :
    extendGroup hW (restrictGroup G W) = G := by
  unfold extendGroup
  have hstab : ∀ g ∈ G, g ∈ stab W := fun g hg =>
    Submodule.eq_of_le_of_finrank_eq (hGW g hg) (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
  ext g
  constructor
  · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
    rw [extendHom_apply, extend_restrictHom hW (hG.2.1 g'.1 hg')]
    exact hg'
  · intro hg
    exact ⟨_, ⟨⟨g, hstab g hg⟩, hg, rfl⟩, by
      rw [extendHom_apply, extend_restrictHom hW (hG.2.1 g hg)]⟩

/-- **Irreducible unitary reflection groups give symplectically irreducible groups.** For an
irreducible unitary reflection group `H` on a Lagrangian subspace `W`, the scalar extension `H_ℍ`
is symplectically irreducible. -/
theorem isSymplecticallyIrreducible_extendGroup {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    (hH : IsUnitaryReflectionGroup H) (hirr : IsIrreducible (linMaps (H : Set (W ≃ₗᵢ[ℂ] W)))) :
    IsSymplecticallyIrreducible J (linMaps (extendGroup hW H : Set (V ≃ₗᵢ[ℂ] V))) := by
  unfold extendGroup
  have hinf : W ⊓ J.mapSubmodule W = ⊥ := hW ▸ Submodule.inf_orthogonal_eq_bot W
  have hsup : W ⊔ J.mapSubmodule W = ⊤ :=
    hW ▸ Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hdim : finrank ℂ V = 2 * finrank ℂ W := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
    rw [hsup, hinf, finrank_bot, finrank_top, J.finrank_mapSubmodule] at this
    omega
  intro E hEJ hE
  have hEinv : ∀ u ∈ H, ∀ x ∈ E, extend hW hW u x ∈ E := fun u hu x hx =>
    hE _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨x, hx, rfl⟩
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  right
  -- `E ∩ W` is `H`-invariant, hence `0` or `W`.
  set F : Submodule ℂ W := E.comap W.subtype
  have hF : ∀ f ∈ linMaps (H : Set (W ≃ₗᵢ[ℂ] W)), F.map f ≤ F := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    change ((u w : W) : V) ∈ E
    rw [← extend_apply_of_mem hW hW u w.2]
    exact hEinv u hu _ hw
  rcases hirr F hF with hF0 | hFW
  swap
  · -- `W ⊆ E`, hence `J W ⊆ E` and `E = V`.
    have hWE : W ≤ E := fun w hw => by
      have : (⟨w, hw⟩ : W) ∈ F := hFW ▸ Submodule.mem_top
      exact this
    have hJWE : J.mapSubmodule W ≤ E := fun x hx => by
      have := hEJ _ (hWE ((J.mem_mapSubmodule).mp hx))
      rwa [J.map_map, E.neg_mem_iff] at this
    rw [eq_top_iff, ← hsup]
    exact sup_le hWE hJWE
  have hEW : ∀ x ∈ E, x ∈ W → x = 0 := fun x hx hxW => by
    have : (⟨x, hxW⟩ : W) ∈ F := hx
    rw [hF0, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  -- `T = W ∩ Eᗮ` is `H`-invariant, hence `0` or `W`.
  set T : Submodule ℂ W := (Eᗮ).comap W.subtype
  have hT : ∀ f ∈ linMaps (H : Set (W ≃ₗᵢ[ℂ] W)), T.map f ≤ T := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    change ((u w : W) : V) ∈ Eᗮ
    rw [← extend_apply_of_mem hW hW u w.2, Submodule.mem_orthogonal]
    intro e he
    have he' : extend hW hW u⁻¹ e ∈ E := hEinv _ (H.inv_mem hu) e he
    have hinv : extend hW hW u (extend hW hW u⁻¹ e) = e := by
      have := extend_mul hW u u⁻¹
      rw [mul_inv_cancel, extend_one] at this
      exact (congrArg (fun g : V ≃ₗᵢ[ℂ] V => g e) this).symm
    rw [← hinv, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal he' hw
  rcases hirr T hT with hT0 | hTW
  · -- `H` contains no reflections, so `dim W ≤ 1` and `dim V ≤ 2`.
    have hnorefl : ∀ u ∈ H, ¬ IsReflection (linMap u) := by
      intro u hu hur
      have hr := isSymplecticReflection_extend hW hur
      have hmap : E.map (linMap (extend hW hW u)) ≤ E := by
        rintro _ ⟨x, hx, rfl⟩; exact hEinv u hu x hx
      have hfix : ∀ w : W, u w = w := by
        intro w
        have hmemR : (w : V) - extend hW hW u w ∈ LinearMap.range (1 - linMap (extend hW hW u)) :=
          ⟨w, rfl⟩
        rw [extend_apply_of_mem hW hW u w.2] at hmemR
        have hmemW : (w : V) - (u w : V) ∈ W := W.sub_mem w.2 (u w).2
        rcases le_or_isOrtho_of_map_le hr (extend_map_J hW hW u) hEJ hmap with hle | hle
        · have := hEW _ (hle hmemR) hmemW
          exact (Subtype.ext (sub_eq_zero.mp this)).symm
        · have hT' : (⟨(w : V) - (u w : V), hmemW⟩ : W) ∈ T := by
            change (w : V) - (u w : V) ∈ Eᗮ
            rw [Submodule.mem_orthogonal]
            intro e he
            rw [← inner_conj_symm, Submodule.isOrtho_iff_inner_eq.mp hle _ hmemR e he, map_zero]
          rw [hT0, Submodule.mem_bot] at hT'
          exact (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hT'))).symm
      have : LinearMap.range (1 - linMap u) = ⊥ := by
        rw [LinearMap.range_eq_bot]
        ext w
        simp [hfix w]
      have h1 := hur.2
      rw [this, finrank_bot] at h1
      exact zero_ne_one h1
    have hHbot : H = ⊥ := by
      rw [← hH.2, Subgroup.closure_eq_bot_iff]
      rintro u ⟨hu, hur⟩
      exact absurd hur (hnorefl u hu)
    have hW1 : finrank ℂ W ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega : 0 < finrank ℂ W)
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
      have hinvS : ∀ f ∈ linMaps (H : Set (W ≃ₗᵢ[ℂ] W)), (ℂ ∙ w₀).map f ≤ ℂ ∙ w₀ := by
        rintro _ ⟨u, hu, rfl⟩
        rw [hHbot, SetLike.mem_coe, Subgroup.mem_bot] at hu
        subst hu
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      rcases hirr _ hinvS with h | h
      · exact hw₀ ((Submodule.span_singleton_eq_bot).mp h)
      · have := finrank_span_singleton (K := ℂ) hw₀
        rw [h, finrank_top] at this
        omega
    have h2 := J.two_le_finrank hEJ hbot
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le E) (by omega))
  · -- `W ⟂ E`, so `E ⊆ J W` and `J E ⊆ E ∩ W = 0`.
    exfalso
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    have hxperp : x ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have : (⟨w, hw⟩ : W) ∈ T := hTW ▸ Submodule.mem_top
      have h0 : ⟪x, w⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hx this
      rw [← inner_conj_symm, h0, map_zero]
    have hJx := hEW _ (hEJ x hx) (hW.mem_orthogonal_iff.mp hxperp)
    rw [Submodule.mem_bot]
    simpa using congrArg J hJx

end Groups

end SymplecticReflectionGroup
