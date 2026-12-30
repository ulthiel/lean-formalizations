/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.InvariantTheory.UnitarySteinberg
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Center
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.Degrees
public import Ulthiel.LinearAlgebra.UnitaryGroup.RankTwo

/-!
# Degrees of unitary reflection groups

Let `G` be a unitary reflection group in a space `V` of dimension `n ≥ 1`. There are positive
integers `d₁, …, dₙ`, the degrees of `G`, with `∏ dᵢ = |G|`, `∑ (dᵢ - 1) = N`, the number of
reflections in `G`, and such that the number of scalars in `G` is `gcd(d₁, …, dₙ)`
(`ComplexReflectionGroup.exists_degrees`, [LT, Theorem 3.20, Proposition 3.25 and Corollary 3.24]).

We obtain this from the matrix versions `InvariantTheory.exists_basicInvariants_degrees` and
`InvariantTheory.ncard_scalars_eq_gcd` by passing to the matrices `ComplexReflectionGroup.toGL`.

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Cambridge University Press,
  2009.
-/

@[expose] public section

open Module End Matrix UnitaryGroup InvariantTheory

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem toMat_eq_smul_one_iff (g : V ≃ₗᵢ[ℂ] V) (c : ℂ) :
    toMat g = c • (1 : Matrix _ _ ℂ) ↔ ∀ v, g v = c • v := by
  constructor
  · intro h v
    have := toMat_mulVec g (coord V v)
    rw [h, smul_mulVec, one_mulVec, LinearEquiv.symm_apply_apply] at this
    apply (coord V).injective
    rw [← this, map_smul]
  · intro h
    refine toMat_ext fun x => ?_
    rw [toMat_mulVec, smul_mulVec, one_mulVec, h, map_smul, LinearEquiv.apply_symm_apply]

/-- **The degrees of a unitary reflection group.** -/
theorem exists_degrees {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsUnitaryReflectionGroup G)
    (hV : 0 < finrank ℂ V) :
    ∃ d : Fin (finrank ℂ V) → ℕ, (∀ i, 0 < d i) ∧ ∏ i, d i = Nat.card G ∧
      ∑ i, (d i - 1) = {g | g ∈ G ∧ IsReflection (linMap g)}.ncard ∧
      Nat.card (scalars.subgroupOf G) = Finset.univ.gcd d := by
  classical
  have : Finite G := hG.1
  set G' := G.map toGL
  have hGG' : Nat.card G' = Nat.card G :=
    (Nat.card_congr (G.equivMapOfInjective _ toGL_injective).toEquiv).symm
  have : Finite G' := Nat.finite_of_card_ne_zero (by rw [hGG']; exact Nat.card_pos.ne')
  let _ : Fintype G' := Fintype.ofFinite _
  obtain ⟨I, d, hI, hd, hIG, hind, hadj, hprod, hsum⟩ :=
    exists_basicInvariants_degrees (isGeneratedByReflections_map_toGL hG)
  refine ⟨d, hd, by rw [hprod, Fintype.card_eq_nat_card, hGG'], ?_, ?_⟩
  · -- The reflections of `G'` are the matrices of the reflections of `G`.
    rw [hsum]
    have himg : toGL '' {g | g ∈ G ∧ IsReflection (linMap g)} =
        Subtype.val '' (reflections G' : Set G') := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_reflections]
      constructor
      · rintro ⟨g, ⟨hg, hr⟩, rfl⟩
        exact ⟨⟨toGL g, g, hg, rfl⟩, (isReflection_iff_toGL hg).mp hr, rfl⟩
      · rintro ⟨⟨_, g, hg, rfl⟩, hr, rfl⟩
        exact ⟨g, ⟨hg, (isReflection_iff_toGL hg).mpr hr⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ toGL_injective, himg,
      Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  · -- The scalars of `G'` are the matrices of the scalars of `G`.
    rw [← ncard_scalars_eq_gcd hV hI hd hIG hind hadj]
    let i₀ : Fin (finrank ℂ V) := ⟨0, hV⟩
    have hset : {c : ℂ | ∃ g ∈ G', (g : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ) = c • 1} =
        (fun g => toMat g i₀ i₀) '' {g | g ∈ G ∧ g ∈ scalars} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, hgc⟩
        refine ⟨g, ⟨hg, c, (toMat_eq_smul_one_iff g c).mp hgc⟩, ?_⟩
        rw [show toMat g = c • 1 from hgc]
        simp
      · rintro ⟨g, ⟨hg, c', hc'⟩, rfl⟩
        have h := (toMat_eq_smul_one_iff g c').mpr hc'
        refine ⟨toGL g, ⟨g, hg, rfl⟩, ?_⟩
        change toMat g = _
        rw [h]
        simp
    have hinj : Set.InjOn (fun g => toMat g i₀ i₀) {g | g ∈ G ∧ g ∈ scalars} := by
      rintro g ⟨-, c, hc⟩ h ⟨-, c', hc'⟩ hgh
      have h1 := (toMat_eq_smul_one_iff g c).mpr hc
      have h2 := (toMat_eq_smul_one_iff h c').mpr hc'
      simp [h1, h2] at hgh
      ext v
      rw [hc, hc', hgh]
    rw [hset, hinj.ncard_image, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- The degrees in rank two. -/
theorem exists_degrees_two {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsUnitaryReflectionGroup G)
    (hV : finrank ℂ V = 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = Nat.card G ∧
      (a - 1) + (b - 1) = {g | g ∈ G ∧ IsReflection (linMap g)}.ncard ∧
      Nat.card (scalars.subgroupOf G) = Nat.gcd a b := by
  obtain ⟨d, hd, h1, h2, h3⟩ := exists_degrees hG (by omega)
  revert d
  rw [hV]
  intro d hd h1 h2 h3
  refine ⟨d 0, d 1, hd 0, hd 1, ?_, ?_, ?_⟩
  · rwa [Fin.prod_univ_two] at h1
  · rwa [Fin.sum_univ_two] at h2
  · rw [h3, show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.gcd_insert,
      Finset.gcd_singleton, normalize_eq]
    rfl

end ComplexReflectionGroup
