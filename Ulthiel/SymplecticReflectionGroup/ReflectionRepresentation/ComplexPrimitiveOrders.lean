/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.PrimitiveIsomorphism

/-!
# Primitive unitary reflection groups with center of order at most two

A primitive symplectic reflection group which is not induced from a unitary one has a center of
order at most two. To show that it is not isomorphic to a primitive unitary reflection group, it
suffices to look at those whose center has at most two elements. We list them with the properties
that are needed: the order, a nontrivial homomorphism to `{±1}`, or a non-central involution
(`ComplexReflectionGroup.exceptional_cases`).

The proofs are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup

namespace ComplexReflectionGroup

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {H : Subgroup (W ≃ₗᵢ[ℂ] W)}

/-- A homomorphism from a finite group to `ℂˣ` that takes the value `-1` yields a non-trivial
homomorphism to `ℤˣ`. -/
theorem exists_hom_units_ne_one {Γ : Type*} [Group Γ] [Finite Γ] (χ : Γ →* ℂˣ) {g : Γ}
    (hg : χ g = -1) : ∃ ψ : Γ →* ℤˣ, ψ ≠ 1 := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := χ.range)
  set m := Nat.card χ.range
  have hom : orderOf z = m := orderOf_eq_card_of_forall_mem_zpowers hz
  have hm : 2 ∣ m := by
    have h1 : orderOf (⟨-1, g, hg⟩ : χ.range) = 2 := by
      rw [← Subgroup.orderOf_coe]
      refine orderOf_eq_prime (by simp) fun h => ?_
      have := congrArg Units.val h
      norm_num at this
    rw [← h1]; exact orderOf_dvd_natCard _
  obtain ⟨k, hk⟩ := hm
  have hm0 : 0 < m := Nat.card_pos
  have hsq : ∀ x : Γ, χ x ^ k = 1 ∨ χ x ^ k = -1 := fun x => by
    have h1 : (⟨χ x, x, rfl⟩ : χ.range) ^ m = 1 := pow_card_eq_one'
    have h2 : (χ x) ^ m = 1 := congrArg Subtype.val h1
    rw [hk, mul_comm, pow_mul] at h2
    exact Units.eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [h2, one_pow])
  have hne : (-1 : ℂˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h
    norm_num at this
  let ψ : Γ →* ℤˣ := MonoidHom.mk' (fun x => if χ x ^ k = 1 then 1 else -1) fun x y => by
    rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;>
      simp [map_mul, mul_pow, hx, hy, hne]
  obtain ⟨x, hx⟩ := z.2
  refine ⟨ψ, fun h => ?_⟩
  have h1 : (if χ x ^ k = 1 then (1 : ℤˣ) else -1) = 1 := DFunLike.congr_fun h x
  split_ifs at h1 with h2
  · have h3 : z ^ k = 1 := Subtype.ext (by rw [Subgroup.coe_pow, ← hx, h2]; rfl)
    have h4 := orderOf_dvd_of_pow_eq_one h3
    have h5 := Nat.le_of_dvd (by omega) h4
    omega
  · exact absurd h1 (by decide)

/-- A reflection of order two is the reflection in its root line. -/
theorem exists_eq_lineReflection {r : W ≃ₗᵢ[ℂ] W} (hr : IsReflection (linMap r))
    (ho : orderOf r = 2) : ∃ a : W, ‖a‖ = 1 ∧ r = lineReflection (ℂ ∙ a) := by
  obtain ⟨a, ha, ζ, hζ, hra, hfix⟩ := exists_root r hr
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h2 : r (r a) = a := by
    have h1 : r ^ 2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one r
    have := congrArg (fun g : W ≃ₗᵢ[ℂ] W => g a) h1
    simpa [pow_two] using this
  have hζ1 : ζ = -1 := by
    rw [hra, _root_.map_smul, hra, smul_smul] at h2
    have h3 : ζ * ζ = 1 := smul_left_injective ℂ ha0 (by simpa using h2)
    exact (mul_self_eq_one_iff.mp h3).resolve_left hζ
  refine ⟨a, ha, LinearIsometryEquiv.ext fun v => ?_⟩
  rw [lineReflection_apply, Submodule.starProjection_unit_singleton ℂ ha]
  set c := inner ℂ a v
  have h3 := hfix (v - c • a) (by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]; simp [c])
  rw [_root_.map_sub, _root_.map_smul, hra, hζ1] at h3
  rw [eq_add_of_sub_eq h3]
  module

/-- A finite unitary group containing a reflection of order two has a non-trivial homomorphism to
`ℤˣ`. -/
theorem HasReflOfOrder.exists_hom_ne_one [Finite H] (h : HasReflOfOrder H 2) :
    ∃ ψ : H →* ℤˣ, ψ ≠ 1 := by
  obtain ⟨r, hrH, hr, ho⟩ := h
  obtain ⟨a, ha, rfl⟩ := exists_eq_lineReflection hr ho
  refine exists_hom_units_ne_one (detUnit.comp H.subtype) (g := ⟨_, hrH⟩) (Units.ext ?_)
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_detUnit,
    det_lineReflection (finrank_span_singleton fun h => by simp [h] at ha)]
  rfl

/-- An irreducible unitary group of dimension at least two that contains a reflection of order two
has a non-central involution. -/
theorem HasReflOfOrder.exists_involution_notMem_center (h : HasReflOfOrder H 2)
    (hirr : IsIrreducible (linMaps (H : Set (W ≃ₗᵢ[ℂ] W)))) (hW : 2 ≤ finrank ℂ W) :
    ∃ x : H, x ^ 2 = 1 ∧ x ∉ Subgroup.center H := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨r, hrH, hr, ho⟩ := h
  have h1 : r ^ 2 = 1 := by rw [← ho]; exact pow_orderOf_eq_one r
  refine ⟨⟨r, hrH⟩, Subtype.ext h1, fun hc => ?_⟩
  rw [center_eq_scalars hirr, Subgroup.mem_subgroupOf] at hc
  obtain ⟨c, hc⟩ := hc
  have hc' : ∀ v, r v = c • v := hc
  obtain ⟨a, ha, ζ, hζ, hra, hfix⟩ := exists_root r hr
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hcζ : c = ζ := smul_left_injective ℂ ha0 ((hc' a).symm.trans hra)
  have hne : (ℂ ∙ a)ᗮ ≠ ⊥ := fun h => by
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ a)
    rw [h, finrank_bot, finrank_span_singleton ha0] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  have h2 := hfix v (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
  rw [hc', hcζ] at h2
  exact hζ (smul_left_injective ℂ hv0 (by simpa using h2))

omit [FiniteDimensional ℂ W] in
/-- The vertices of a simplex with `n + 1` vertices span a space of dimension at most `n`. -/
theorem IsSimplex.finrank_le {n : ℕ} {b : Fin (n + 1) → W} (hb : IsSimplex b)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤) : finrank ℂ W ≤ n := by
  have h1 : Submodule.span ℂ (Set.range fun i : Fin n => b i.castSucc) = ⊤ := by
    refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i => Submodule.subset_span ⟨i, rfl⟩) i
    have h2 := hb.sum_eq_zero
    rw [Fin.sum_univ_castSucc, add_eq_zero_iff_eq_neg'] at h2
    rw [SetLike.mem_coe, h2]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := ℂ) (fun i : Fin n => b i.castSucc)
  rwa [Set.finrank, h1, finrank_top, Fintype.card_fin] at h2

/-- **The exceptional classes with small center.** -/
theorem exceptional_cases {c : STClass} (hv : c.Valid) (he : ¬ c.IsCyclicOrMonomial)
    (hH : IsOfClass H c) (hc : Nat.card (Subgroup.center H) ≤ 2) :
    (c = .rankTwo 4 ∧ Nat.card H = 24) ∨
    (Nat.card H = 48 ∧ HasReflOfOrder H 2) ∨
    (∃ n, 5 ≤ n ∧ Nat.card H = n.factorial ∧ HasReflOfOrder H 2) ∨
    (Nat.card H ∈ ({120, 2903040, 696729600, 39191040} : Finset ℕ) ∧ HasReflOfOrder H 2) ∨
    Nat.card H ∈ ({336, 648, 1152, 1296, 2160, 7680, 14400, 46080, 51840, 155520} : Finset ℕ) := by
  cases c with
  | cyclic => exact (he trivial).elim
  | monomial => exact (he trivial).elim
  | rankTwo k =>
    obtain ⟨hW, e₁, e₂, h1, h2, h12, rfl⟩ := hH
    obtain ⟨hk4, hk22⟩ := hv
    rw [card_center_stGroup hW h1 h2 h12 hk4 hk22] at hc
    have hk : k = 4 ∨ k = 12 := by
      interval_cases k <;> simp [stZ] at hc ⊢
    have hcard := card_stGroup hW h1 h2 h12 hk4 hk22
    rcases hk with rfl | rfl
    · exact Or.inl ⟨rfl, hcard⟩
    · refine Or.inr (Or.inl ⟨hcard, ?_⟩)
      obtain ⟨r, hr, hr1, hr2, -⟩ :=
        (stGroup_invariants hW h1 h2 h12 hk4 hk22).1.mpr (by decide)
      exact ⟨r, hr, hr1, hr2⟩
  | prim t =>
    obtain ⟨hHt, hA⟩ := hH
    have hR := (realizes_of_isPrimGroup hHt).o2
    by_cases ht : t = .A
    · subst ht
      obtain ⟨n, h2, b, hb, hspan, rfl⟩ := hHt
      have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hle : finrank ℂ W ≤ n := hb.finrank_le hspan
      have h4 := hA rfl
      exact Or.inr (Or.inr (Or.inl ⟨n + 1, by omega, by rw [card_aGroup hb, Fintype.card_fin],
        hR.mpr rfl⟩))
    · have hcard := card_of_isPrimGroup hHt ht
      rw [hcard]
      cases t <;> simp [primCard, sig] at ht hR ⊢ <;>
        exact Or.inr hR

end ComplexReflectionGroup
