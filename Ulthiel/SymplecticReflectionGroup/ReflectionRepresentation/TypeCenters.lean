/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenList
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.PrimitiveIsomorphism

/-!
# The centers of the irreducible symplectic reflection groups

An irreducible symplectic reflection group whose type does not come from a unitary reflection group
acts irreducibly on `V`, so its center is contained in `{1, -1}`
(`SymplecticReflectionGroup.IsQRTypeOf.card_center_le_two`). A group of a complex type has an
invariant Lagrangian subspace `W` and is isomorphic to the unitary reflection group it induces on
`W` (`SymplecticReflectionGroup.IsComplexOfClass.exists_mulEquiv`).

The proofs are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup QuaternionicStructure
open scoped ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem QRType.one_le_rank {τ : QRType} (hτ : τ.Valid) : 1 ≤ τ.rank := by
  cases τ with
  | mono n κ => exact hτ.2.1
  | dic => exact one_le_two
  | pairs => exact one_le_two
  | groupE => exact one_le_two
  | complex c n =>
    obtain ⟨-, he, hf⟩ := hτ
    cases c with
    | cyclic => exact he.elim
    | monomial => exact he.elim
    | rankTwo k => obtain rfl : n = 2 := hf; exact one_le_two
    | prim t =>
      obtain ⟨h1, h2⟩ := hf
      change 1 ≤ n
      by_contra h0
      obtain rfl : n = 0 := by omega
      cases t <;> first
        | exact absurd (h2 rfl) (by norm_num)
        | exact absurd (h1 _ rfl) (by norm_num)
  | primitive t => cases t <;> exact Nat.succ_pos _

/-- The groups whose type is not one of the two families of complex groups. -/
def QRType.IsProper : QRType → Prop
  | .mono _ κ => κ.NonCyc
  | .complex _ _ => False
  | _ => True

/-- A space on which a group of some type acts is not zero. -/
theorem IsQRTypeOf.nontrivial {τ : QRType} (hτ : τ.Valid) (h : IsQRTypeOf J G τ) :
    Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by
    have := QRType.one_le_rank hτ; have := h.1; omega)

/-- The groups of the types that are not complex act irreducibly on `V`. -/
theorem IsQRTypeOf.isIrreducible {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  have := h.nontrivial hτ
  obtain ⟨hG, hirr⟩ := cohen_compact.1 G τ hτ h
  have hS : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), ∀ x, J (g x) = g (J x) := by
    rintro _ ⟨g, hg, rfl⟩ x; exact hG.2.1 g hg x
  refine isIrreducible_of_not_isComplex hS hirr fun hc => ?_
  have h1 := h.2.cohenTag_eq (QRType.valid_toCohen hτ)
  rw [cohenTag, ite_eq_left_of_eq_true _ _ (eq_true hc)] at h1
  cases τ with
  | mono n κ =>
    rw [QRType.toCohen_mono hp] at h1
    split_ifs at h1 <;> simp [CohenType.code] at h1
  | complex => exact hp
  | _ => simp [QRType.toCohen, CohenType.code] at h1

/-- In an irreducible group of transformations commuting with `J`, the center is contained in
`{1, -1}`. -/
theorem card_center_le_two [Nontrivial V] (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    Nat.card (Subgroup.center G) ≤ 2 := by
  have key : ∀ g : Subgroup.center G, ∃ b : Bool, ∀ v,
      ((g : G) : V ≃ₗᵢ[ℂ] V) v = (if b then (1 : ℂ) else -1) • v := by
    rintro ⟨g, hg⟩
    rw [center_eq_scalars hirr, Subgroup.mem_subgroupOf] at hg
    obtain ⟨c, hc⟩ := hg
    have hc' : ∀ v, g.1 v = c • v := hc
    obtain ⟨v, hv⟩ := _root_.exists_ne (0 : V)
    have h1 : conj c = c := by
      have h2 := hGJ g.1 g.2 v
      rw [hc', hc', QuaternionicStructure.map_smul] at h2
      refine smul_left_injective ℂ (fun h0 => hv ?_) h2
      rw [← norm_eq_zero, ← J.norm_map, h0, norm_zero]
    have h3 : ‖c‖ = 1 := by
      have h4 := g.1.norm_map v
      rw [hc', norm_smul] at h4
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (by rw [h4, one_mul])
    have h5 : c * c = 1 := by
      calc c * c = conj c * c := by rw [h1]
        _ = 1 := by rw [Complex.conj_mul', h3]; norm_num
    rcases mul_self_eq_one_iff.mp h5 with rfl | rfl
    · exact ⟨true, fun v => by simpa using hc' v⟩
    · exact ⟨false, fun v => by simpa using hc' v⟩
  choose b hb using key
  have hinj : Function.Injective b := fun g k e => Subtype.ext (Subtype.ext
    (LinearIsometryEquiv.ext fun v => by rw [hb, hb, e]))
  calc Nat.card (Subgroup.center G) ≤ Nat.card Bool := Nat.card_le_card_of_injective b hinj
    _ = 2 := by simp

/-- **The center of a group whose type is not complex** has at most two elements. -/
theorem IsQRTypeOf.card_center_le_two {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) : Nat.card (Subgroup.center G) ≤ 2 := by
  have := h.nontrivial hτ
  exact SymplecticReflectionGroup.card_center_le_two (cohen_compact.1 G τ hτ h).1.2.1
    (h.isIrreducible hτ hp)

/-- A group with an invariant Lagrangian subspace `W` acts faithfully on `W`. -/
theorem IsInvLagrangian.nonempty_mulEquiv {W : Submodule ℂ V} (hW : IsInvLagrangian J G W)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) : Nonempty (G ≃* restrictGroup G W) := by
  have hle : ∀ g ∈ G, g ∈ stab W := fun g hg => mem_stab_of_le (hW.1 g hg)
  let φ : G →* (W ≃ₗᵢ[ℂ] W) := (restrictHom W).comp (Subgroup.inclusion hle)
  have hφ : ∀ (g : G) (x : W), (φ g x : V) = (g : V ≃ₗᵢ[ℂ] V) x := fun g x =>
    coe_restrictHom W _ x
  have hinj : Function.Injective φ := fun g k e => by
    refine Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)
    have hx : ∀ x ∈ W, (g : V ≃ₗᵢ[ℂ] V) x = (k : V ≃ₗᵢ[ℂ] V) x := fun x hx => by
      rw [← hφ g ⟨x, hx⟩, ← hφ k ⟨x, hx⟩, e]
    have hv : v ∈ W ⊔ J.mapSubmodule W := hW.sup ▸ Submodule.mem_top
    obtain ⟨x, hxW, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    have hy' := J.mem_mapSubmodule.mp hy
    have e1 : (g : V ≃ₗᵢ[ℂ] V) y = (k : V ≃ₗᵢ[ℂ] V) y := by
      have h1 := congrArg J (hx _ hy')
      rw [hGJ g g.2, hGJ k k.2, J.map_map] at h1
      simpa using h1
    rw [_root_.map_add, _root_.map_add, hx x hxW, e1]
  have hr : φ.range = restrictGroup G W := by
    ext h
    rw [mem_restrictGroup_iff hW.1]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g, g.2, hφ g⟩
    · rintro ⟨g, hg, e⟩
      exact ⟨⟨g, hg⟩, LinearIsometryEquiv.ext fun x => Subtype.ext ((hφ _ x).trans (e x).symm)⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hr)⟩

/-- A group of a complex type is isomorphic to a unitary reflection group of the same class. -/
theorem IsComplexOfClass.exists_mulEquiv {c : STClass} (h : IsComplexOfClass J G c)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    ∃ (W : Submodule ℂ V) (H : Subgroup (W ≃ₗᵢ[ℂ] W)), finrank ℂ V = 2 * finrank ℂ W ∧
      IsOfClass H c ∧ Nonempty (G ≃* H) := by
  obtain ⟨W, hW, hc⟩ := h
  exact ⟨W, _, hW.finrank_eq, hc, hW.nonempty_mulEquiv hGJ⟩

end SymplecticReflectionGroup
