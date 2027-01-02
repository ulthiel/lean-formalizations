/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.WittingRoots
import Mathlib.Tactic.NormNum.Prime

/-!
# Orders of the groups `O₁` and `O₂`

The groups `O₁` and `O₂` have `10` and `20` root lines and the orders `120` and `720` of [Coh80,
Table III] (`SymplecticReflectionGroup.OrderThree.IsQFrame.card_wGroup`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

attribute [local instance] subspaceAction

namespace OrderThree

open Witting

variable [FiniteDimensional ℂ V] {a f : V}

/-- The orbit of the line of `a` consists of the root lines. -/
theorem IsQFrame.orbit_wGroup (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : S = o1Set ∨ S = o2Set) :
    MulAction.orbit (wGroup J a f S) (jline J a) =
      (fun v => jline J v) '' {v | crd J a f v ∈ S} := by
  have hroots := h.crd_image_roots_wGroup hV hS
  have h1 : o1Set ⊆ S := by rcases hS with rfl | rfl; exacts [le_rfl, Set.subset_union_left]
  have haS : crd J a f a ∈ S := by rw [h.crd_a]; exact h1 e0_mem_o1Set
  have hmem : ∀ v, crd J a f v ∈ S → v ∈ roots J (wGroup J a f S) ω := fun v hv => by
    rw [← hroots] at hv
    obtain ⟨w, hw, e⟩ := hv
    exact h.crd_injective hV e ▸ hw
  ext ℓ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨(g : V ≃ₗᵢ[ℂ] V) a, ?_, (map_jline (wGroup_comm g.2) a).symm⟩
    exact hroots.subset ⟨_, map_mem_roots (fun g hg => wGroup_comm hg) g.2 (hmem a haS), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨g, hg, hgJ, μ, rfl⟩, hv0⟩ := h.lineOrbit_wGroup hV hS hv
    have hμ : μ ≠ 0 := fun h0 => hv0 (by rw [h0, zero_qsmul])
    refine ⟨⟨g, hg⟩, ?_⟩
    change (jline J a).map (linMap g) = jline J (J.qsmul μ (g a))
    rw [map_jline hgJ, jline_qsmul hμ]

omit [FiniteDimensional ℂ V] in
/-- The map `phi` sends `line T` to `vline T`. -/
theorem phi_line_smul (T : Fin 10) : phi (line T) = (1 : ℝ) • vline T := by rw [phi_line, one_smul]

omit [FiniteDimensional ℂ V] in
theorem phi_eline_smul (T : Fin 10) : phi (eline T) = (-1 : ℝ) • vline T := by
  rw [phi_eline, neg_one_smul]

omit [FiniteDimensional ℂ V] in
/-- The vector with coordinates `(θ/3) l` spans the line of all vectors with coordinates
`u (θ/3) l` or `u (θ/3) J l`. -/
theorem IsQFrame.jline_vOf_eq (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {v : V} {u : ℂ}
    (hu : ‖u‖ = 1) {l : Fin 4 → ℂ}
    (hv : crd J a f v = (u * (θ / 3)) • l ∨ crd J a f v = (u * (θ / 3)) • cJ l) :
    jline J (vOf J a f ((θ / 3) • l)) = jline J v := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hθ : θ / 3 ≠ 0 := div_ne_zero θ_ne_zero (by norm_num)
  have hθ' : (starRingEnd ℂ) (θ / 3) ≠ 0 := (map_ne_zero _).mpr hθ
  rcases hv with e | e
  · exact (jline_eq_of_crd h hV (h.crd_vOf _) hu0 (Or.inl (by rw [e, smul_smul]))).symm
  · refine (jline_eq_of_crd h hV (h.crd_vOf _)
      (c := u * (θ / 3) * ((starRingEnd ℂ) (θ / 3))⁻¹)
      (mul_ne_zero (mul_ne_zero hu0 hθ) (inv_ne_zero hθ')) (Or.inr ?_)).symm
    rw [e, cJ_smul, smul_smul, inv_mul_cancel_right₀ hθ']

omit [FiniteDimensional ℂ V] in
theorem nsq_θ3_eline' (T : Fin 10) : Witting.nsq ((θ / 3) • eline T) = 1 := by
  have h : Witting.nsq (eline T) = 3 := by
    fin_cases T <;> simp [Witting.nsq, eline, Fin.sum_univ_four, norm_ω, norm_one_add_ω,
      norm_neg_one_sub_ω, sq_norm_θ'] <;> norm_num
  rw [OrderThree.nsq_smul, sq_norm_θ3, h]; norm_num

omit [FiniteDimensional ℂ V] in
/-- The axis of the vector with coordinates `(θ/3) T` is `wline T`. -/
theorem IsQFrame.axis_vOf_line (h : IsQFrame J a f) (T : Fin 10) :
    axis (qcrd J a f (vOf J a f ((θ / 3) • line T))) = wline T := by
  rw [axis_qcrd_of_smul (T := T) (u := 1) (by simp) (phi_line_smul T) (by rw [h.crd_vOf, one_mul]),
    one_smul]

omit [FiniteDimensional ℂ V] in
/-- The axis of the vector with coordinates `(θ/3) E_T` is `-wline T`. -/
theorem IsQFrame.axis_vOf_eline (h : IsQFrame J a f) (T : Fin 10) :
    axis (qcrd J a f (vOf J a f ((θ / 3) • eline T))) = -wline T := by
  rw [axis_qcrd_of_smul (T := T) (u := 1) (by simp) (phi_eline_smul T) (by rw [h.crd_vOf, one_mul]),
    neg_one_smul]

omit [FiniteDimensional ℂ V] in
/-- `O₁` has `10` root lines. -/
theorem IsQFrame.ncard_lines_o1Set (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    ((fun v => jline J v) '' {v | crd J a f v ∈ o1Set}).ncard = 10 := by
  have hr : (fun v => jline J v) '' {v | crd J a f v ∈ o1Set} =
      Set.range fun T => jline J (vOf J a f ((θ / 3) • line T)) := by
    ext ℓ
    constructor
    · rintro ⟨v, ⟨T, u, hu, e⟩, rfl⟩
      exact ⟨T, h.jline_vOf_eq hV hu e⟩
    · rintro ⟨T, rfl⟩
      refine ⟨vOf J a f ((θ / 3) • line T), ?_, rfl⟩
      rw [Set.mem_ofPred_eq, h.crd_vOf]; exact θ3_line_mem T
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_fin]
  intro T T' e
  have := axis_eq_of_jline_eq (a := a) (f := f) (h.norm_vOf hV (nsq_θ3_line T))
    (h.norm_vOf hV (nsq_θ3_line T')) e
  rw [h.axis_vOf_line, h.axis_vOf_line] at this
  exact wline_injective this

omit [FiniteDimensional ℂ V] in
/-- `O₂` has `20` root lines. -/
theorem IsQFrame.ncard_lines_o2Set (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    ((fun v => jline J v) '' {v | crd J a f v ∈ o2Set}).ncard = 20 := by
  let b : Fin 10 ⊕ Fin 10 → V :=
    Sum.elim (fun T => vOf J a f ((θ / 3) • line T)) fun T => vOf J a f ((θ / 3) • eline T)
  have hr : (fun v => jline J v) '' {v | crd J a f v ∈ o2Set} =
      Set.range fun i => jline J (b i) := by
    ext ℓ
    constructor
    · rintro ⟨v, ⟨T, u, hu, e⟩ | ⟨T, u, hu, e⟩, rfl⟩
      · exact ⟨.inl T, h.jline_vOf_eq hV hu e⟩
      · exact ⟨.inr T, h.jline_vOf_eq hV hu e⟩
    · rintro ⟨T | T, rfl⟩
      · refine ⟨vOf J a f ((θ / 3) • line T), ?_, rfl⟩
        rw [Set.mem_ofPred_eq, h.crd_vOf]; exact Set.subset_union_left (θ3_line_mem T)
      · refine ⟨vOf J a f ((θ / 3) • eline T), ?_, rfl⟩
        rw [Set.mem_ofPred_eq, h.crd_vOf]; exact θ3_eline_mem T
  have hc : Nat.card (Fin 10 ⊕ Fin 10) = 20 := by simp
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, hc]
  intro i j e
  have hn : ∀ i, ‖b i‖ = 1 := fun i => by
    rcases i with T | T
    exacts [h.norm_vOf hV (nsq_θ3_line T), h.norm_vOf hV (nsq_θ3_eline' T)]
  have := axis_eq_of_jline_eq (a := a) (f := f) (hn i) (hn j) e
  rcases i with T | T <;> rcases j with T' | T' <;>
    simp only [b, Sum.elim_inl, Sum.elim_inr, h.axis_vOf_line, h.axis_vOf_eline] at this
  · rw [wline_injective this]
  · exact absurd this (wline_ne_neg_wline T T')
  · exact absurd this.symm (wline_ne_neg_wline T' T)
  · rw [wline_injective (neg_injective this)]

omit [FiniteDimensional ℂ V] in
/-- The stabilizer of `a` acts on the line of `f` by the reflections with root `f`. -/
theorem IsQFrame.card_fixVec_eq (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) :
    Nat.card (fixVec G a) = Nat.card (reflStab J G f) := by
  have hdec : ∀ v, J.qsmul (J.qinner a v) a + J.qsmul (J.qinner f v) f = v := fun v => by
    have := h.fcomb_qcrd hV v
    rwa [fcomb, Fin.sum_univ_two] at this
  have haf : J.qinner a f = 0 := by simpa using h.qinner_frame 0 1
  have hfa : J.qinner f a = 0 := by simpa using h.qinner_frame 1 0
  have hff : J.qinner f f = 1 := by simpa using h.qinner_frame 1 1
  have hf0 : f ≠ 0 := fun h0 => by have := h.norm_f; rw [h0, norm_zero] at this; simp at this
  -- the action on `f`
  have hact : ∀ g ∈ fixVec G a, g f = J.qsmul (J.qinner f (g f)) f := fun g hg => by
    have h0 : J.qinner a (g f) = 0 := by
      conv_lhs => rw [← hg.2]
      rw [J.qinner_map (hGJ g hg.1), haf]
    conv_lhs => rw [← hdec (g f), h0, zero_qsmul, zero_add]
  have hne : ∀ g ∈ fixVec G a, J.qinner f (g f) ≠ 0 := fun g hg h0 => by
    have := hact g hg
    rw [h0, zero_qsmul] at this
    exact hf0 (g.injective (this.trans (_root_.map_zero g).symm))
  let φ : fixVec G a → reflStab J G f := fun g => ⟨Units.mk0 _ (hne g g.2), g, ⟨g.2.1,
      fun x hx => by
    have e : x = J.qsmul (J.qinner a x) a := by
      conv_lhs => rw [← hdec x, hx, zero_qsmul, add_zero]
    rw [e, J.map_qsmul _ (hGJ g g.2.1), g.2.2]⟩, hGJ g g.2.1, hact g g.2⟩
  refine Nat.card_congr (Equiv.ofBijective φ ⟨fun g k e => ?_, fun u => ?_⟩)
  · have e' : J.qinner f ((g : V ≃ₗᵢ[ℂ] V) f) = J.qinner f ((k : V ≃ₗᵢ[ℂ] V) f) :=
      congrArg (fun u : reflStab J G f => ((u : ℍˣ) : ℍ)) e
    refine Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)
    rw [← hdec v, _root_.map_add, _root_.map_add, J.map_qsmul _ (hGJ g g.2.1), J.map_qsmul _
        (hGJ g g.2.1),
      J.map_qsmul _ (hGJ k k.2.1), J.map_qsmul _ (hGJ k k.2.1), g.2.2, k.2.2, hact g g.2,
      hact k k.2, e']
  · obtain ⟨u, g, ⟨hgG, hfix⟩, hgJ, hgf⟩ := u
    refine ⟨⟨g, hgG, hfix a hfa⟩, Subtype.ext (Units.ext ?_)⟩
    change J.qinner f (g f) = u
    rw [hgf, qinner_qsmul_right, hff, mul_one]

/-- The order of `O₁` or `O₂` is the number of root lines times `12` times the order of the group of
the reflections with root `f`. -/
theorem IsQFrame.card_wGroup_eq (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : S = o1Set ∨ S = o2Set) :
    Nat.card (wGroup J a f S) = ((fun v => jline J v) '' {v | crd J a f v ∈ S}).ncard *
      (12 * Nat.card (reflStab J (wGroup J a f S) f)) := by
  have := (h.wGroup_spec hV hS).1.1
  have ha0 : a ≠ 0 := fun h0 => by have := h.norm_a; rw [h0, norm_zero] at this; simp at this
  obtain ⟨r, hr⟩ := h.unitStab_wGroup_a hV hS
  rw [card_eq_card_orbit_mul (fun g hg => wGroup_comm hg) ha0, card_eq_of_map_conj hr,
    card_dicyclicQ (by norm_num), h.card_fixVec_eq hV fun g hg => wGroup_comm hg,
    h.orbit_wGroup hV hS]
  rfl

/-- **The orders of `O₁` and `O₂`** are `120` and `720` ([Coh80, Table III]). -/
theorem IsQFrame.card_wGroup (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    Nat.card (wGroup J a f o1Set) = 120 ∧ Nat.card (wGroup J a f o2Set) = 720 := by
  have hle : wGroup J a f o1Set ≤ wGroup J a f o2Set :=
    Subgroup.closure_mono fun r ⟨b, hb, hbS, e⟩ => ⟨b, hb, Set.subset_union_left hbS, e⟩
  have hfin := (h.wGroup_spec hV (Or.inr rfl)).1.1
  have hfin1 := (h.wGroup_spec hV (Or.inl rfl)).1.1
  have hf : crd J a f f ∈ o2Set := by
    have e : crd J a f f = (θ / 3) • eline 0 := by
      have hθ := θ_sq
      rw [h.crd_f]
      funext i; fin_cases i <;> simp [eline]; linear_combination (1 / 3 : ℂ) * hθ
    rw [e]; exact θ3_eline_mem 0
  obtain ⟨r, hr⟩ := h.reflStab_wGroup hV (Or.inr rfl) hf
  have c2 : Nat.card (reflStab J (wGroup J a f o2Set) f) = 3 := by
    rw [card_eq_of_map_conj hr, card_cyclicQ]
  have h2 : Nat.card (wGroup J a f o2Set) = 720 := by
    rw [h.card_wGroup_eq hV (Or.inr rfl), h.ncard_lines_o2Set hV, c2]
  have h1 := h.card_wGroup_eq hV (Or.inl rfl)
  rw [h.ncard_lines_o1Set hV] at h1
  have hd : Nat.card (reflStab J (wGroup J a f o1Set) f) ∣ 3 := by
    rw [← c2]
    exact Subgroup.card_dvd_of_le fun u ⟨g, hg, hgJ, hga⟩ => ⟨g, ⟨hle hg.1, hg.2⟩, hgJ, hga⟩
  refine ⟨?_, h2⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with e | e
  · rw [h1, e]
  · -- a subgroup of index two contains all elements of order three
    exfalso
    rw [e] at h1
    have hidx : ((wGroup J a f o1Set).subgroupOf (wGroup J a f o2Set)).index = 2 := by
      have := Subgroup.card_mul_index ((wGroup J a f o1Set).subgroupOf (wGroup J a f o2Set))
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, h1, h2] at this
      omega
    have hge : wGroup J a f o2Set ≤ wGroup J a f o1Set := by
      conv_lhs => rw [← genBy3_wGroup (J := J) (a := a) (f := f) o2Set]
      refine (Subgroup.closure_le _).mpr fun g ⟨hg, hg3⟩ => ?_
      have hsq := Subgroup.sq_mem_of_index_two hidx ⟨g, hg⟩
      have hsq' : g ^ 2 ∈ wGroup J a f o1Set := hsq
      have : g = (g ^ 2) ^ 2 := by
        rw [← pow_mul]; calc g = g ^ 3 * g := by rw [hg3, one_mul]
          _ = g ^ (2 * 2) := by rw [← pow_succ]
      rw [this]; exact Subgroup.pow_mem _ hsq' 2
    have := Subgroup.card_le_of_le hge
    omega

end OrderThree

end SymplecticReflectionGroup
