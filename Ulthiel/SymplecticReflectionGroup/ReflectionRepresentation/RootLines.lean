/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyPrimitive

/-!
# The action of a quaternionic group on root lines

A group `G` of unitary transformations commuting with a quaternionic structure `J` permutes the
quaternionic lines `ℍ v` (`SymplecticReflectionGroup.jline`). To find the order of a primitive
symplectic reflection group, we let it act on the lines spanned by its roots. This file contains the
action and the stabilizers of vectors (`SymplecticReflectionGroup.fixVec`).
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Quaternionic lines -/

/-- The quaternionic line `ℍ v`. -/
def jline (J : QuaternionicStructure V) (v : V) : Submodule ℂ V := span ℂ {v, J v}

/-- The line `ℍ v` consists of the multiples `q v`. -/
theorem mem_jline {v x : V} : x ∈ jline J v ↔ ∃ q : ℍ, x = J.qsmul q v := by
  rw [jline, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a.re, a.im, b.re, b.im⟩, ?_⟩
    rw [qsmul_def]; rfl
  · rintro ⟨q, rfl⟩
    exact ⟨fst q, snd q, (qsmul_def ..).symm⟩

theorem self_mem_jline (v : V) : v ∈ jline J v := mem_jline.mpr ⟨1, by simp⟩

theorem qsmul_mem_jline (q : ℍ) (v : V) : J.qsmul q v ∈ jline J v := mem_jline.mpr ⟨q, rfl⟩

/-- A nonzero multiple of `v` spans the same line. -/
theorem jline_qsmul {q : ℍ} (hq : q ≠ 0) (v : V) : jline J (J.qsmul q v) = jline J v := by
  ext x
  rw [mem_jline, mem_jline]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r * q, by rw [mul_qsmul]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * q⁻¹, by rw [← mul_qsmul, mul_assoc, inv_mul_cancel₀ hq, mul_one]⟩

/-- Vectors spanning the same line are multiples of each other. -/
theorem exists_eq_qsmul_of_jline_eq {v w : V} (h : jline J w = jline J v) :
    ∃ q : ℍ, w = J.qsmul q v := mem_jline.mp (h ▸ self_mem_jline w)

/-- An isometry commuting with `J` maps the line of `v` to the line of its image. -/
theorem map_jline {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (v : V) :
    (jline J v).map (linMap g) = jline J (g v) := by
  rw [jline, jline, Submodule.map_span, Set.image_pair, hg]; rfl

/-! ### The action on subspaces -/

/-- The action of the unitary group on subspaces. -/
@[reducible] def subspaceAction (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    MulAction (V ≃ₗᵢ[ℂ] V) (Submodule ℂ V) where
  smul g E := E.map (linMap g)
  one_smul E := Submodule.map_id E
  mul_smul g h E := map_linMap_mul E g h

attribute [local instance] subspaceAction

theorem smul_subspace_def (g : V ≃ₗᵢ[ℂ] V) (E : Submodule ℂ V) : g • E = E.map (linMap g) := rfl

section Orders

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- The elements of `G` which fix the vector `a`. -/
def fixVec (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a : V) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | g ∈ G ∧ g a = a}
  one_mem' := ⟨G.one_mem, rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨G.mul_mem hg.1 hh.1, by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh.2, hg.2]⟩
  inv_mem' := fun {g} hg => ⟨G.inv_mem hg.1, by
    apply g.injective
    rw [hg.2]; show (g * g⁻¹) a = a; rw [mul_inv_cancel]; rfl⟩

theorem mem_fixVec {a : V} {g : V ≃ₗᵢ[ℂ] V} : g ∈ fixVec G a ↔ g ∈ G ∧ g a = a := Iff.rfl

theorem fixVec_le (a : V) : fixVec G a ≤ G := fun _ h => h.1

/-- **The order from the orbit of a line**: `|G| = |G · ℍa| · |K_a| · |G_a|`. -/
theorem card_eq_card_orbit_mul [Finite G] (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {a : V}
    (ha : a ≠ 0) : Nat.card G = Nat.card (MulAction.orbit G (jline J a)) *
      (Nat.card (unitStab J G a) * Nat.card (fixVec G a)) := by
  rw [← Subgroup.card_mul_index (MulAction.stabilizer G (jline J a)), MulAction.index_stabilizer,
    mul_comm, Nat.card_coe_set_eq]
  congr 1
  set S := MulAction.stabilizer G (jline J a)
  have hS : ∀ g : S, ∃ q : ℍ, ((g : G) : V ≃ₗᵢ[ℂ] V) a = J.qsmul q a := fun g => by
    have h1 : (jline J a).map (linMap ((g : G) : V ≃ₗᵢ[ℂ] V)) = jline J a := g.2
    rw [map_jline (hGJ _ (g : G).2)] at h1
    exact exists_eq_qsmul_of_jline_eq h1
  choose q hq using hS
  have hinj : ∀ {p r : ℍ}, J.qsmul p a = J.qsmul r a → p = r := fun {p r} h => by
    by_contra hne
    have h1 : J.qsmul (p - r) a = 0 := by rw [sub_qsmul, h, sub_self]
    have h2 := congrArg (J.qsmul (p - r)⁻¹) h1
    rw [← mul_qsmul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_qsmul, qsmul_zero] at h2
    exact ha h2
  have hne : ∀ g, q g ≠ 0 := fun g h0 => by
    have := hq g
    rw [h0, zero_qsmul, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)] at this
    exact ha this
  let φ : S →* (unitStab J G a)ᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op ⟨Units.mk0 (q g) (hne g), g, (g : G).2, hGJ _ (g : G).2,
        hq g⟩
      map_one' := by
        rw [← MulOpposite.op_one]
        refine congrArg _ (Subtype.ext (Units.ext (hinj ?_)))
        rw [Units.val_mk0, ← hq]; simp
      map_mul' := fun g h => by
        rw [← MulOpposite.op_mul]
        refine congrArg _ (Subtype.ext (Units.ext (hinj ?_)))
        simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0]
        rw [← hq, mul_qsmul, ← hq g, Subgroup.coe_mul, Subgroup.coe_mul,
          LinearIsometryEquiv.coe_mul, Function.comp_apply, hq h,
          J.map_qsmul _ (hGJ _ (g : G).2)] }
  have hsurj : Function.Surjective φ := fun u => by
    obtain ⟨g, hg, hgJ, hga⟩ := u.unop.2
    have hgS : (⟨g, hg⟩ : G) ∈ S := by
      change (jline J a).map (linMap g) = jline J a
      rw [map_jline hgJ, hga, jline_qsmul (Units.ne_zero _)]
    refine ⟨⟨⟨g, hg⟩, hgS⟩, MulOpposite.unop_injective (Subtype.ext (Units.ext (hinj ?_)))⟩
    exact (hq ⟨⟨g, hg⟩, hgS⟩).symm.trans hga
  have hker : Nat.card φ.ker = Nat.card (fixVec G a) := by
    refine Nat.card_congr ⟨fun g => ⟨g.1.1.1, g.1.1.2, ?_⟩,
      fun g => ⟨⟨⟨g.1, g.2.1⟩, ?_⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · have h1 : q g.1 = 1 := congrArg (fun u : (unitStab J G a)ᵐᵒᵖ => ((u.unop : ℍˣ) : ℍ)) g.2
      rw [hq, h1, one_qsmul]
    · change (jline J a).map (linMap g.1) = jline J a
      rw [map_jline (hGJ _ g.2.1), g.2.2]
    · refine MulOpposite.unop_injective (Subtype.ext (Units.ext (hinj ?_)))
      refine (hq _).symm.trans (g.2.2.trans ?_)
      exact (J.one_qsmul _).symm
  rw [← Subgroup.card_mul_index φ.ker, hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Subgroup.card_top, Nat.card_congr (MulOpposite.opEquiv (α := unitStab J G a)).symm, mul_comm]

end Orders

/-! ### Elements of prime order -/

/-- An element `g` with `gᵖ = 1` fixes modulo `p` as many elements of a stable finite set of
subspaces as the set has. -/
theorem ncard_fixed_modEq {p : ℕ} [Fact p.Prime] {g : V ≃ₗᵢ[ℂ] V} (hg : g ^ p = 1)
    {L : Set (Submodule ℂ V)} (hL : L.Finite) (hgL : ∀ ℓ ∈ L, ℓ.map (linMap g) ∈ L) :
    L.ncard ≡ {ℓ ∈ L | ℓ.map (linMap g) = ℓ}.ncard [MOD p] := by
  classical
  have := hL.fintype
  let f : Function.End L := fun ℓ => ⟨ℓ.1.map (linMap g), hgL _ ℓ.2⟩
  have hf : ∀ k : ℕ, ∀ ℓ : L, ((f ^ k) ℓ : Submodule ℂ V) = ℓ.1.map (linMap (g ^ k)) := by
    intro k
    induction k with
    | zero => intro ℓ; exact (Submodule.map_id _).symm
    | succ k ih =>
      intro ℓ
      rw [pow_succ', pow_succ', map_linMap_mul, ← ih]; rfl
  have hfp : f ^ p ^ 1 = 1 := by
    funext ℓ
    refine Subtype.ext ?_
    rw [hf, pow_one, hg]; exact Submodule.map_id _
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) hfp
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
  convert h1 using 1
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun ℓ => ⟨⟨ℓ.1, ℓ.2.1⟩, Subtype.ext ℓ.2.2⟩,
    fun ℓ => ⟨ℓ.1.1, ℓ.1.2, congrArg Subtype.val ℓ.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- An element `g` with `gᵖ = 1` which preserves a finite set of subspaces fixes one of them if
`p` does not divide the number of its elements. -/
theorem exists_fixed_of_not_dvd {p : ℕ} (hp : p.Prime) {g : V ≃ₗᵢ[ℂ] V} (hg : g ^ p = 1)
    {L : Set (Submodule ℂ V)} (hgL : ∀ ℓ ∈ L, ℓ.map (linMap g) ∈ L) (hpL : ¬ p ∣ L.ncard) :
    ∃ ℓ ∈ L, ℓ.map (linMap g) = ℓ := by
  have : Fact p.Prime := ⟨hp⟩
  have hL : L.Finite := Set.finite_of_ncard_ne_zero fun h => hpL (h ▸ dvd_zero p)
  by_contra hne
  push Not at hne
  have h := ncard_fixed_modEq hg hL hgL
  have h0 : {ℓ ∈ L | ℓ.map (linMap g) = ℓ} = ∅ := by
    ext ℓ; simpa using hne ℓ
  rw [h0, Set.ncard_empty] at h
  exact hpL ((Nat.modEq_zero_iff_dvd).mp h)

/-- If `gᵖ = 1`, the line `ℍa` is fixed by `g`, and `p` does not divide `|K_a|`, then `g a = a`. -/
theorem apply_eq_self_of_map_jline_eq {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : ℕ} (hp : p.Prime) {g : V ≃ₗᵢ[ℂ] V} (hgG : g ∈ G)
    (hg : g ^ p = 1) {a : V} (hK : ¬ p ∣ Nat.card (unitStab J G a))
    (h : (jline J a).map (linMap g) = jline J a) : g a = a := by
  by_cases ha : a = 0
  · rw [ha, _root_.map_zero]
  rw [map_jline (hGJ g hgG)] at h
  obtain ⟨q, hq⟩ := exists_eq_qsmul_of_jline_eq h
  have hq0 : q ≠ 0 := fun h0 => by
    rw [h0, zero_qsmul, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)] at hq
    exact ha hq
  let u : unitStab J G a := ⟨Units.mk0 q hq0, g, hgG, hGJ g hgG, hq⟩
  have hpow : ∀ k : ℕ, (g ^ k) a = J.qsmul (q ^ k) a := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
        J.map_qsmul g (hGJ g hgG), hq, ← mul_qsmul, pow_succ]
  have h1 := hpow p
  rw [hg] at h1
  have h2 : q ^ p = 1 := by
    by_contra hne
    have h3 : J.qsmul (q ^ p - 1) a = 0 := by
      rw [sub_qsmul, ← h1, one_qsmul]; exact sub_self _
    have h4 := congrArg (J.qsmul (q ^ p - 1)⁻¹) h3
    rw [← mul_qsmul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_qsmul, qsmul_zero] at h4
    exact ha h4
  have hu : u ^ p = 1 := Subtype.ext (Units.ext (by simpa [u] using h2))
  have hu1 : u = 1 := by
    rw [← orderOf_eq_one_iff]
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu) with h5 | h5
    · exact h5
    · exact absurd (h5 ▸ orderOf_dvd_natCard u) hK
  have hq1 : q = 1 := congrArg (fun u : unitStab J G a => ((u : ℍˣ) : ℍ)) hu1
  rw [hq, hq1, one_qsmul]

end SymplecticReflectionGroup
