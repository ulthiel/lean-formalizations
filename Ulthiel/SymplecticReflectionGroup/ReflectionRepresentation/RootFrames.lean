/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootLines
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyFinal

/-!
# Root frames and the order of a primitive symplectic reflection group

Let `G` be a primitive symplectic reflection group of rank greater than two. Written in a suitable
frame, its roots are the vectors of one of the systems `Q`, `R`, `S₁`, `S₂`, `S₃`, `T`, `U` of
[Coh80, Table II] (`SymplecticReflectionGroup.IsRootFrame`). If its root lines form one orbit, then
the order of `G` is the product of the number of root lines, the order of the group `K` of unit
quaternions attached to a root, and the order of the stabilizer of a root
(`SymplecticReflectionGroup.IsRootFrame.card_eq`). To bound the last factor, we use that an element
of prime order `p` has a fixed point on every invariant set of lines whose number is not divisible
by `p` (`SymplecticReflectionGroup.IsRootFrame.exists_fixed`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Frames in which the roots are known -/

/-- `f` is a spanning frame, `X` is the set of the coordinate vectors of the roots of order two of
`G`, all these roots form one orbit of lines under `G`, and their groups `K` have order `κ`. -/
structure IsRootFrame {k : ℕ} (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V))
    (f : Fin k → V) (X : Set (Fin k → ℍ)) (κ : ℕ) : Prop where
  frame : IsSpanningFrame J f
  mem_iff : ∀ w, fcomb J f w ∈ roots2 J G ↔ w ∈ X
  orbit : ∀ w ∈ X, ∀ w' ∈ X, LineOrbit J G (fcomb J f w) (fcomb J f w')
  card_unitStab : ∀ w ∈ X, Nat.card (unitStab J G (fcomb J f w)) = κ
  comm : ∀ g ∈ G, ∀ x, J (g x) = g (J x)

section Lines

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} {κ : ℕ}

/-- The group permutes its roots of order two. -/
theorem apply_mem_roots2 (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    {a : V} (ha : a ∈ roots2 J G) : g a ∈ roots2 J G := by
  have h := mem_roots2_map_conj (hGJ g hg) ha
  have e : G.map (MulAut.conj g).toMonoidHom = G := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact G.mul_mem (G.mul_mem hg hy) (G.inv_mem hg)
    · intro hx
      refine ⟨g⁻¹ * x * g, G.mul_mem (G.mul_mem (G.inv_mem hg) hx) hg, ?_⟩
      show g * (g⁻¹ * x * g) * g⁻¹ = x; group
  rwa [e] at h

/-- The lines spanned by the vectors with coordinates in `X`. -/
noncomputable def coordLines (J : QuaternionicStructure V) (f : Fin k → V) (X : Set (Fin k → ℍ)) :
    Set (Submodule ℂ V) := (fun w => jline J (fcomb J f w)) '' X

theorem LineOrbit.symm (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {e v : V} (hv : v ≠ 0)
    (h : LineOrbit J G e v) : LineOrbit J G v e := by
  obtain ⟨g, hg, hgJ, μ, rfl⟩ := h
  have hμ : μ ≠ 0 := fun h0 => hv (by rw [h0, zero_qsmul])
  refine ⟨g⁻¹, G.inv_mem hg, hGJ _ (G.inv_mem hg), μ⁻¹, ?_⟩
  rw [J.map_qsmul _ (hGJ _ (G.inv_mem hg)), ← mul_qsmul, inv_mul_cancel₀ hμ, J.one_qsmul]
  show e = (g⁻¹ * g) e
  rw [inv_mul_cancel]; rfl

theorem LineOrbit.trans (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {e v w : V}
    (h : LineOrbit J G e v) (h' : LineOrbit J G v w) : LineOrbit J G e w := by
  obtain ⟨g, hg, -, μ, rfl⟩ := h
  obtain ⟨g', hg', hgJ', μ', rfl⟩ := h'
  refine ⟨g' * g, G.mul_mem hg' hg, hGJ _ (G.mul_mem hg' hg), μ' * μ, ?_⟩
  rw [J.map_qsmul _ hgJ', mul_qsmul]; rfl

namespace IsRootFrame

variable (h : IsRootFrame J G f X κ)
include h

theorem ne_zero {w : Fin k → ℍ} (hw : w ∈ X) : fcomb J f w ≠ 0 := fun h0 => by
  have := ((h.mem_iff w).mpr hw).1
  rw [h0, norm_zero] at this; exact zero_ne_one this

theorem exists_coord {x : V} (hx : x ∈ roots2 J G) : ∃ w ∈ X, x = fcomb J f w :=
  ⟨fun i => J.qinner (f i) x, by rw [← h.mem_iff, fcomb_coords h.frame.2]; exact hx,
    (fcomb_coords h.frame.2 x).symm⟩

attribute [local instance] subspaceAction

/-- The root lines are the orbit of each of them. -/
theorem orbit_eq {w : Fin k → ℍ} (hw : w ∈ X) :
    (MulAction.orbit G (jline J (fcomb J f w)) : Set (Submodule ℂ V)) = coordLines J f X := by
  ext ℓ
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨w', hw', e⟩ := h.exists_coord
      (apply_mem_roots2 h.comm g.2 ((h.mem_iff w).mpr hw))
    refine ⟨w', hw', ?_⟩
    change jline J (fcomb J f w') = (jline J (fcomb J f w)).map (linMap (g : V ≃ₗᵢ[ℂ] V))
    rw [map_jline (h.comm _ g.2), e]
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨g, hg, hgJ, μ, e⟩ := h.orbit w hw w' hw'
    have hμ : μ ≠ 0 := fun h0 => h.ne_zero hw' (by rw [e, h0, zero_qsmul])
    refine ⟨⟨g, hg⟩, ?_⟩
    change (jline J (fcomb J f w)).map (linMap g) = jline J (fcomb J f w')
    rw [map_jline hgJ, e, jline_qsmul hμ]

/-- `|G|` is the product of the number of root lines, the order of `K`, and the order of the
stabilizer of a root. -/
theorem card_eq [Finite G] {w : Fin k → ℍ} (hw : w ∈ X) :
    Nat.card G = (coordLines J f X).ncard * (κ * Nat.card (fixVec G (fcomb J f w))) := by
  rw [card_eq_card_orbit_mul h.comm (h.ne_zero hw), h.card_unitStab w hw, ← h.orbit_eq hw]
  rfl

/-- **Fixed roots.** Let `g ∈ G` with `gᵖ = 1` fix the vectors with coordinates in `A`. If `p`
does not divide the order of `K` and the number of the root lines orthogonal to `A`, then `g` fixes
a root orthogonal to `A`. -/
theorem exists_fixed {p : ℕ} (hp : p.Prime) (hκ : ¬ p ∣ κ) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hgp : g ^ p = 1) {A : Set (Fin k → ℍ)} (hA : ∀ a ∈ A, g (fcomb J f a) = fcomb J f a)
    (hcard : ¬ p ∣ (coordLines J f {w ∈ X | ∀ a ∈ A, cinner a w = 0}).ncard) :
    ∃ w ∈ X, (∀ a ∈ A, cinner a w = 0) ∧ g (fcomb J f w) = fcomb J f w := by
  have hgL : ∀ ℓ ∈ coordLines J f {w ∈ X | ∀ a ∈ A, cinner a w = 0},
      ℓ.map (linMap g) ∈ coordLines J f {w ∈ X | ∀ a ∈ A, cinner a w = 0} := by
    rintro _ ⟨w, ⟨hw, hwA⟩, rfl⟩
    obtain ⟨w', hw', e⟩ := h.exists_coord (apply_mem_roots2 h.comm hg ((h.mem_iff w).mpr hw))
    refine ⟨w', ⟨hw', fun a ha => ?_⟩, ?_⟩
    · rw [← qinner_fcomb_fcomb h.frame.1, ← e, ← hA a ha, J.qinner_map (h.comm g hg),
        qinner_fcomb_fcomb h.frame.1]
      exact hwA a ha
    · change jline J (fcomb J f w') = _
      rw [← e, map_jline (h.comm g hg)]
  obtain ⟨_, ⟨w, ⟨hw, hwA⟩, rfl⟩, hfix⟩ := exists_fixed_of_not_dvd hp hgp hgL hcard
  exact ⟨w, hw, hwA, apply_eq_self_of_map_jline_eq h.comm hp hg hgp
    (by rwa [h.card_unitStab w hw]) hfix⟩

/-- If `gᵖ = 1` and `g` fixes the vectors with coordinates in `A`, and the vectors orthogonal to
`A` are the multiples of a root, then `g` fixes this root. -/
theorem apply_eq_self_of_orthogonal {p : ℕ} (hp : p.Prime) (hκ : ¬ p ∣ κ) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ G) (hgp : g ^ p = 1) {A : Set (Fin k → ℍ)}
    (hA : ∀ a ∈ A, g (fcomb J f a) = fcomb J f a) {b : Fin k → ℍ} (hb : b ∈ X)
    (hbA : ∀ a ∈ A, cinner a b = 0)
    (hAb : ∀ w : Fin k → ℍ, (∀ a ∈ A, cinner a w = 0) → ∃ q : ℍ, w = fun i => q * b i) :
    g (fcomb J f b) = fcomb J f b := by
  refine apply_eq_self_of_map_jline_eq h.comm hp hg hgp (by rwa [h.card_unitStab b hb]) ?_
  obtain ⟨w, hw, e⟩ := h.exists_coord (apply_mem_roots2 h.comm hg ((h.mem_iff b).mpr hb))
  obtain ⟨q, rfl⟩ := hAb w fun a ha => by
    rw [← qinner_fcomb_fcomb h.frame.1, ← e, ← hA a ha, J.qinner_map (h.comm g hg),
      qinner_fcomb_fcomb h.frame.1]
    exact hbA a ha
  have e' : g (fcomb J f b) = J.qsmul q (fcomb J f b) := by rw [e, qsmul_fcomb]
  have hq : q ≠ 0 := fun h0 => h.ne_zero hw (by rw [← qsmul_fcomb, h0, zero_qsmul])
  rw [map_jline (h.comm g hg), e', jline_qsmul hq]

/-- An element which fixes enough vectors is the identity. -/
theorem eq_one_of_fixed {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {A : Set (Fin k → ℍ)}
    (hA : ∀ a ∈ A, g (fcomb J f a) = fcomb J f a)
    (hA0 : ∀ w : Fin k → ℍ, (∀ a ∈ A, cinner a w = 0) → w = 0) : g = 1 := by
  ext1 v
  have h0 := hA0 (fun i => J.qinner (f i) (g v - v)) fun a ha => by
    rw [← qinner_fcomb_fcomb h.frame.1, fcomb_coords h.frame.2, qinner_sub_right]
    nth_rewrite 1 [← hA a ha]
    rw [J.qinner_map (h.comm g hg), sub_self]
  have h1 := fcomb_coords h.frame.2 (g v - v)
  rw [h0] at h1
  have h2 : fcomb J f 0 = 0 := by simp [fcomb]
  exact (sub_eq_zero.mp (h1.symm.trans h2))

omit h in
/-- If every `g ∈ G` with `gᵖ = 1` fixing a root is trivial, `p` does not divide the order of the
stabilizer of the root. -/
theorem _root_.SymplecticReflectionGroup.not_dvd_card_fixVec [Finite G] {p : ℕ} (hp : p.Prime) {w
    : Fin k → ℍ}
    (hw : ∀ g ∈ G, g ^ p = 1 → g (fcomb J f w) = fcomb J f w → g = 1) :
    ¬ p ∣ Nat.card (fixVec G (fcomb J f w)) := by
  have : Finite (fixVec G (fcomb J f w)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (fixVec_le (fcomb J f w)))
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have h1 : (x : V ≃ₗᵢ[ℂ] V) = 1 := hw _ x.2.1 (by
    rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]) x.2.2
  rw [show x = 1 from Subtype.ext h1, orderOf_one] at hx
  exact hp.one_lt.ne hx

/-- The number of root lines from a system of representatives. -/
theorem ncard_coordLines_eq {ι : Type*} {Y : Set (Fin k → ℍ)} (φ : ι → Fin k → ℍ)
    (h1 : ∀ i, φ i ∈ Y) (h2 : ∀ w ∈ Y, ∃ i, ∃ q : ℍ, q ≠ 0 ∧ w = fun l => q * φ i l)
    (h3 : ∀ i j, ∀ q : ℍ, (φ i = fun l => q * φ j l) → i = j) :
    (coordLines J f Y).ncard = Nat.card ι := by
  have hr : coordLines J f Y = Set.range fun i => jline J (fcomb J f (φ i)) := by
    ext ℓ
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, q, hq, rfl⟩ := h2 w hw
      refine ⟨i, ?_⟩
      change _ = jline J (fcomb J f fun l => q * φ i l)
      rw [← qsmul_fcomb, jline_qsmul hq]
    · rintro ⟨i, rfl⟩; exact ⟨_, h1 i, rfl⟩
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
  intro i j hij
  obtain ⟨q, hq⟩ := exists_eq_qsmul_of_jline_eq hij
  rw [qsmul_fcomb] at hq
  exact h3 i j q (fcomb_injective h.frame.1 hq)

end IsRootFrame

end Lines

/-! ### The order of `K` divides the order of the group -/

/-- The order of the group of unit quaternions attached to `a` divides the order of `G`. -/
theorem card_unitStab_dvd {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {a : V} (ha : a ≠ 0) :
    Nat.card (unitStab J G a) ∣ Nat.card G := by
  let _ := subspaceAction V
  rw [card_eq_card_orbit_mul hGJ ha]
  exact (Dvd.intro _ rfl : Nat.card (unitStab J G a) ∣ _).mul_left _

/-- The root lines of `S₃` form one orbit. -/
theorem lineOrbit_s3Set [FiniteDimensional ℂ V] {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {w : Fin 4 → ℍ} (hw : w ∈ s3Set) :
    LineOrbit J (reflClosure J (fcomb J f '' s3Set)) (fcomb J f (cbasis 0)) (fcomb J f w) := by
  have hn := fun w (hw : w ∈ s3Set) => sum_normSq_of_mem_s3Set hw
  have hpv : ∀ x y : Fin 4, x ≠ y → pv x y (-1) ∈ s3Set := fun x y hxy =>
    pv_mem_s3Set hxy (by simp [phQ8])
  have h0 := cbasis_mem_s3Set 0
  have hI := s2Set_subset_s3Set dvI_mem_s2Set
  have hR := s2Set_subset_s3Set dvR_mem_s2Set
  obtain ⟨q, -, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, h3, rfl⟩⟩ := hw
  · exact lineOrbit_lsmul (lineOrbit_cbasisS hf hn h0 hR cbasis_mem_s3Set i) q
  · exact lineOrbit_lsmul (lineOrbit_pvS hf hn hpv h0 hI hR hu
      (pv_mem_s3Set (by decide) hu) hlm) q
  · exact lineOrbit_lsmul (lineOrbit_dv hf hn h0 (dv_mem_s3Set hβ0 hβ h3) hβ0) q

/-! ### Root frames of the groups of rank at least three -/

section Existence

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- A criterion for a root frame: the roots have the coordinates `X`, the lines form one orbit under
the group generated by the reflections, and the groups attached to the roots are conjugate to `K`.
-/
theorem isRootFrame_of_coords {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} {κ : ℕ}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hf : IsSpanningFrame J f) (hX : {w | fcomb J f w ∈ roots2 J G} = X) {e : V}
    (horb : ∀ w ∈ X, LineOrbit J (reflClosure J (fcomb J f '' X)) e (fcomb J f w))
    (K : Subgroup ℍˣ) (hK : Nat.card K = κ)
    (hconj : ∀ w ∈ X, ∃ s : ℍˣ, (unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = K) : IsRootFrame J G f X κ := by
  have hGX : G = reflClosure J (fcomb J f '' X) := by
    rw [← eq_image_of_coords hf.2 hX]; exact eq_closure_roots2 hG hprim hV
  have hne : ∀ w ∈ X, fcomb J f w ≠ 0 := fun w hw h0 => by
    rw [← hX] at hw
    have h1 : ‖fcomb J f w‖ = 1 := hw.1
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  rw [← hGX] at horb hconj
  refine ⟨hf, fun w => by rw [← hX]; rfl, fun w hw w' hw' => ?_, fun w hw => ?_, hG.2.1⟩
  · exact ((horb w hw).symm hG.2.1 (hne w hw)).trans hG.2.1 (horb w' hw')
  · obtain ⟨s, hs⟩ := hconj w hw
    rw [card_eq_of_map_conj hs, hK]

omit [FiniteDimensional ℂ V] in
theorem map_conj_one_eq : G.map (MulAut.conj (1 : V ≃ₗᵢ[ℂ] V)).toMonoidHom = G := by
  ext x; simp

/-- The frames of a group of type `Q` or `R`. -/
theorem IsCohenPrimitiveOf.exists_isRootFrame_six {i : Fin 2}
    (h : IsCohenPrimitiveOf J G (.six i)) :
    ∃ f : Fin 3 → V, IsRootFrame J G f (sixSets i) (![12, 120] i) := by
  obtain ⟨hG, hprim⟩ := isPrimitive_of_isCohenPrimitiveOf h
  have hd := h.finrank_eq
  simp only [CohenPrimType.dim] at hd
  have hV : 4 < finrank ℂ V := by omega
  have uniq : ∀ {j : Fin 2} {f : Fin 3 → V}, IsSpanningFrame J f →
      {w | fcomb J f w ∈ roots2 J G} = sixSets j → j = i := fun {j f} hf hX => by
    have := CohenPrimType.eq_of_conj (w := 1) (t := .six j) ⟨f, hf, by
      rw [← eq_image_of_coords hf.2 hX]; exact eq_closure_roots2 hG hprim hV⟩ h
      (fun _ => rfl) map_conj_one_eq
    exact CohenPrimType.six.inj this
  rcases coords_roots2_high hG hprim hV with ⟨f, hf, hX | hX⟩ | ⟨f, hf, -⟩ | ⟨f, hf, -⟩
  · obtain rfl := uniq (j := 0) hf hX
    exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_qSet hf.1 hw) (dicyclicQ 3) (card_dicyclicQ (by norm_num))
      fun w hw => unitStab_qSet_conj hf.1 hw⟩
  · obtain rfl := uniq (j := 1) hf hX
    exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_rSet hf.1 hf.2 hw) cohenI card_cohenI
      fun w hw => unitStab_rSet_conj hf.1 hf.2 hw⟩
  · have := hf.finrank_eq; omega
  · have := hf.finrank_eq; omega

/-- The frames of a group of type `S₁`, `S₃` or `T`. -/
theorem IsCohenPrimitiveOf.exists_isRootFrame_eight {i : Fin 4} (hi : i ≠ 1)
    (h : IsCohenPrimitiveOf J G (.eight i)) :
    ∃ f : Fin 4 → V, IsRootFrame J G f (eightSets i) (![24, 24, 24, 120] i) := by
  obtain ⟨hG, hprim⟩ := isPrimitive_of_isCohenPrimitiveOf h
  have hd := h.finrank_eq
  simp only [CohenPrimType.dim] at hd
  have hV : 4 < finrank ℂ V := by omega
  have uniq : ∀ {j : Fin 4} {f : Fin 4 → V}, IsSpanningFrame J f →
      {w | fcomb J f w ∈ roots2 J G} = eightSets j → j = i := fun {j f} hf hX => by
    have := CohenPrimType.eq_of_conj (w := 1) (t := .eight j) ⟨f, hf, by
      rw [← eq_image_of_coords hf.2 hX]; exact eq_closure_roots2 hG hprim hV⟩ h
      (fun _ => rfl) map_conj_one_eq
    exact CohenPrimType.eight.inj this
  rcases coords_roots2_high hG hprim hV with ⟨f, hf, -⟩ | ⟨f, hf, hX | hX | hX | hX⟩ | ⟨f, hf, -⟩
  · have := hf.finrank_eq; omega
  · obtain rfl := uniq (j := 0) hf hX
    exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_sSet hf.1 hw) cohenT card_cohenT
      fun w hw => unitStab_sSet_conj hf.1 hw⟩
  · exact absurd (uniq (j := 1) hf hX).symm hi
  · obtain rfl := uniq (j := 2) hf hX
    exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_s3Set hf.1 hw) cohenT card_cohenT
      fun w hw => unitStab_s3Set_conj hf.1 hw⟩
  · obtain rfl := uniq (j := 3) hf hX
    exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_tSet hf.1 hw) icoT card_icoT
      fun w hw => unitStab_tSet_conj hf.1 hf.2 hw⟩
  · have := hf.finrank_eq; omega

/-- The frames of a group of type `U`. -/
theorem IsCohenPrimitiveOf.exists_isRootFrame_ten (h : IsCohenPrimitiveOf J G .ten) :
    ∃ f : Fin 5 → V, IsRootFrame J G f uSet 24 := by
  obtain ⟨hG, hprim⟩ := isPrimitive_of_isCohenPrimitiveOf h
  have hd := h.finrank_eq
  simp only [CohenPrimType.dim] at hd
  have hV : 4 < finrank ℂ V := by omega
  rcases coords_roots2_high hG hprim hV with ⟨f, hf, -⟩ | ⟨f, hf, -⟩ | ⟨f, hf, hX⟩
  · have := hf.finrank_eq; omega
  · have := hf.finrank_eq; omega
  · exact ⟨f, isRootFrame_of_coords hG hprim hV hf hX
      (fun w hw => lineOrbit_uSet hf.1 hw) cohenT card_cohenT
      fun w hw => unitStab_uSet_conj hf.1 hw⟩

end Existence

end SymplecticReflectionGroup
