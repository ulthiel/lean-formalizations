/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoH
public import Ulthiel.SymplecticReflectionGroup.Classification.ClassificationFinal

/-!
# Non-conjugacy of the groups of Cohen's classification

Conjugation by a unitary map `w` commuting with `J` carries the roots of `G` to those of
`wGw⁻¹` and the groups `K_a` to the groups `K_{wa}`. For a group of rank at least three which is
primitive over `ℂ`, the roots of reflections of order two form one orbit of lines, so `|K_a|` is
the same for all roots; it separates the groups `Q` (`K = D₃`) and `R` (`K = I`), and `T`
(`K = I`) from `S₁`, `S₂`, `S₃` (`K = T`).

This serves the non-conjugacy of the groups primitive over `ℂ`
(`SymplecticReflectionGroup.CohenPrimType.eq_of_conj`) in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The groups `K_a` are those of
[Coh80, Notation 1.7]; the argument is our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Conjugation -/

theorem qproj_map_iso {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x)) (a x : V) :
    w (qproj J a x) = qproj J (w a) (w x) := by
  rw [qproj_eq_qsmul, qproj_eq_qsmul, J.map_qsmul w hwJ, J.qinner_map hwJ]

theorem mem_roots2_map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) {a : V} (ha : a ∈ roots2 J G) :
    w a ∈ roots2 J (G.map (MulAut.conj w).toMonoidHom) := by
  obtain ⟨ha1, r, hrG, hr⟩ := ha
  refine ⟨by rw [LinearIsometryEquiv.norm_map, ha1], _, ⟨r, hrG, rfl⟩, fun v => ?_⟩
  have h1 : w (w⁻¹ v) = v := by show (w * w⁻¹) v = v; rw [mul_inv_cancel]; rfl
  show w (r (w⁻¹ v)) = v - (2 : ℂ) • qproj J (w a) v
  rw [hr, _root_.map_sub, _root_.map_smul, h1, qproj_map_iso hwJ, h1]

theorem unitStab_map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) (a : V) :
    unitStab J (G.map (MulAut.conj w).toMonoidHom) (w a) = unitStab J G a := by
  refine OrderThree.unitStab_conj hwJ (fun g hg => ?_)
    (fun g hg => Subgroup.mem_map.mpr ⟨g, hg, rfl⟩) a
  obtain ⟨k, hk, rfl⟩ := hg
  simpa [MulAut.conj_apply, mul_assoc] using hk

theorem card_eq_of_map_conj {M : Type*} [Group M] {H K : Subgroup M} {s : M}
    (h : H.map (MulAut.conj s).toMonoidHom = K) : Nat.card H = Nat.card K := by
  rw [← h, Subgroup.card_map_of_injective (MulAut.conj s).injective]

/-! ### Rank at least three -/

section High

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem fcomb_coords {k : ℕ} {f : Fin k → V} (hspan : ∀ v, fproj J f v = v) (v : V) :
    fcomb J f (fun i => J.qinner (f i) v) = v :=
  hspan v

/-- **The roots in coordinates.** For a group of rank at least three which is primitive over
`ℂ`, the coordinates of the roots of order two with respect to a spanning frame form one of the
seven systems. -/
theorem coords_roots2_high (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V) :
    (∃ f : Fin 3 → V, IsSpanningFrame J f ∧
      ({w | fcomb J f w ∈ roots2 J G} = qSet ∨ {w | fcomb J f w ∈ roots2 J G} = rSet)) ∨
    (∃ f : Fin 4 → V, IsSpanningFrame J f ∧
      ({w | fcomb J f w ∈ roots2 J G} = sSet ∨ {w | fcomb J f w ∈ roots2 J G} = s2Set ∨
        {w | fcomb J f w ∈ roots2 J G} = s3Set ∨ {w | fcomb J f w ∈ roots2 J G} = tSet)) ∨
    ∃ f : Fin 5 → V, IsSpanningFrame J f ∧ {w | fcomb J f w ∈ roots2 J G} = uSet := by
  have hunit : ∀ b ∈ roots2 J G, ‖b‖ = 1 := fun b hb => hb.1
  rcases roots2_primitive hG hprim hV with ⟨f, hf, hspan, h | h⟩ | ⟨f, hf, hspan, h | h | h⟩ |
      ⟨f, hf, hall, ⟨hspan, honly⟩ | ⟨h, hfh, hh, hallU, hspan, honly⟩⟩
  · exact Or.inl ⟨f, ⟨hf, hspan⟩, Or.inl h⟩
  · exact Or.inl ⟨f, ⟨hf, hspan⟩, Or.inr h⟩
  · exact Or.inr (Or.inl ⟨f, ⟨hf, hspan⟩, Or.inr (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨f, ⟨hf, hspan⟩, Or.inr (Or.inr (Or.inl h))⟩)
  · exact Or.inr (Or.inl ⟨f, ⟨hf, hspan⟩, Or.inr (Or.inr (Or.inr h))⟩)
  · have hspan' : ∀ v, fproj J f v = v := fun v => by
      rw [fproj, ← comb_eq_fcomb]; exact (hspan v).symm
    exact Or.inr (Or.inl ⟨f, ⟨hf, hspan'⟩, Or.inl
      (coords_eq_sSet hf hall fun b hb => ⟨hunit b hb, honly b hb⟩)⟩)
  · exact Or.inr (Or.inr ⟨frame5 f h, ⟨frame5_orthonormal hf hfh hh, frame5_span hspan⟩,
      coords_eq_uSet hf hfh hh hall hallU fun b hb => ⟨hunit b hb, honly b hb⟩⟩)

/-- **All roots have groups `K` of the same order** in a group of rank at least three which is
primitive over `ℂ`: they form one orbit of lines. -/
theorem card_unitStab_roots2_eq (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {b c : V} (hb : b ∈ roots2 J G) (hc : c ∈ roots2 J G) :
    Nat.card (unitStab J G b) = Nat.card (unitStab J G c) := by
  have hcl := eq_closure_roots2 hG hprim hV
  -- reduce to: every root has `|K|` equal to the order of a fixed group
  suffices ∃ K : Subgroup ℍˣ, ∀ x ∈ roots2 J G, Nat.card (unitStab J G x) = Nat.card K by
    obtain ⟨K, hK⟩ := this; rw [hK b hb, hK c hc]
  have key : ∀ {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} (K : Subgroup ℍˣ),
      IsSpanningFrame J f → {w | fcomb J f w ∈ roots2 J G} = X →
      (∀ w ∈ X, ∃ s : ℍˣ, (unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f w)).map
        (MulAut.conj s).toMonoidHom = K) →
      ∃ K : Subgroup ℍˣ, ∀ x ∈ roots2 J G, Nat.card (unitStab J G x) = Nat.card K := by
    rintro k f X K ⟨-, hspan⟩ hX hK
    refine ⟨K, fun x hx => ?_⟩
    have hGX : G = reflClosure J (fcomb J f '' X) := by
      rw [← eq_image_of_coords hspan hX]; exact hcl
    have hw : (fun i => J.qinner (f i) x) ∈ X := by
      rw [← hX]; show fcomb J f _ ∈ roots2 J G; rw [fcomb_coords hspan]; exact hx
    obtain ⟨s, hs⟩ := hK _ hw
    rw [fcomb_coords hspan, ← hGX] at hs
    exact card_eq_of_map_conj hs
  rcases coords_roots2_high hG hprim hV with ⟨f, hf, h | h⟩ | ⟨f, hf, h | h | h | h⟩ | ⟨f, hf, h⟩
  · exact key _ hf h fun w hw => unitStab_qSet_conj hf.1 hw
  · exact key _ hf h fun w hw => unitStab_rSet_conj hf.1 hf.2 hw
  · exact key _ hf h fun w hw => unitStab_sSet_conj hf.1 hw
  · exact key _ hf h fun w hw => unitStab_s2Set_conj hf.1 hw
  · exact key _ hf h fun w hw => unitStab_s3Set_conj hf.1 hw
  · exact key _ hf h fun w hw => unitStab_tSet_conj hf.1 hf.2 hw
  · exact key _ hf h fun w hw => unitStab_uSet_conj hf.1 hw

/-- A unit vector of `X` gives a root of the group generated by the reflections in `fX`. -/
theorem fcomb_mem_roots2 {k : ℕ} {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {X : Set (Fin k → ℍ)}
    {w : Fin k → ℍ} (hw : w ∈ X) (hn : ∑ i, normSq (w i) = 1) :
    fcomb J f w ∈ roots2 J (reflClosure J (fcomb J f '' X)) :=
  ⟨norm_fcomb_of_sum hf hn, qreflIso J (norm_fcomb_of_sum hf hn),
    Subgroup.subset_closure ⟨_, ⟨w, hw, rfl⟩, qreflIso_apply _⟩,
    fun v => by rw [qreflIso_apply, qrefl_eq_sub_qproj]⟩

/-- **Invariance of `|K|` under conjugation.** If `wGw⁻¹ = G'` for groups of rank at least three
which are primitive over `ℂ`, then the roots of `G` and `G'` have groups `K` of the same order. -/
theorem card_unitStab_eq_of_conj {G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) (hGG' : G.map (MulAut.conj w).toMonoidHom = G')
    (hG' : IsSymplecticReflectionGroup J G')
    (hprim : IsPrimitive (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a a' : V} (ha : a ∈ roots2 J G) (ha' : a' ∈ roots2 J G') :
    Nat.card (unitStab J G a) = Nat.card (unitStab J G' a') := by
  have h1 := mem_roots2_map_conj hwJ ha
  rw [hGG'] at h1
  rw [← unitStab_map_conj hwJ a, hGG']
  exact card_unitStab_roots2_eq hG' hprim hV h1 ha'

end High

/-! ### Orders of the groups `K` -/

theorem qk_ne_zero : qk ≠ 0 := fun h => by
  have := congrArg QuaternionAlgebra.imK h; simp [qk] at this

/-- The unit `k`. -/
noncomputable def kU : ℍˣ := Units.mk0 qk qk_ne_zero

theorem card_dicyclicQ_le (m : ℕ) [NeZero m] : Nat.card (dicyclicQ m) ≤ 4 * m := by
  have hk : kU ∈ dicyclicQ m := ⟨1, one_pow _, Or.inr (by simp [kU])⟩
  let F : cyclicQ (2 * m) × Bool → dicyclicQ m := fun p =>
    if p.2 then ⟨p.1 * kU, (dicyclicQ m).mul_mem (by
      obtain ⟨c, hc, h⟩ := p.1.2; exact ⟨c, hc, Or.inl h⟩) hk⟩
    else ⟨p.1, by obtain ⟨c, hc, h⟩ := p.1.2; exact ⟨c, hc, Or.inl h⟩⟩
  have hF : Function.Surjective F := by
    rintro ⟨q, c, hc, hq | hq⟩
    · exact ⟨(⟨q, c, hc, hq⟩, false), rfl⟩
    · refine ⟨(⟨q * kU⁻¹, c, hc, ?_⟩, true), ?_⟩
      · rw [Units.val_mul, hq, Units.val_inv_eq_inv_val]
        simp [kU, mul_assoc, mul_inv_cancel₀ qk_ne_zero]
      · simp [F]
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have : Finite (cyclicQ (2 * m)) := Nat.finite_of_card_ne_zero (by
    rw [card_cyclicQ]; exact NeZero.ne _)
  calc Nat.card (dicyclicQ m) ≤ Nat.card (cyclicQ (2 * m) × Bool) :=
        Nat.card_le_card_of_surjective F hF
    _ = 4 * m := by rw [Nat.card_prod, card_cyclicQ, Nat.card_eq_fintype_card]; simp; ring

/-! ### Separation by `|K|` -/

section SepK

variable [FiniteDimensional ℂ V]

/-- Two models with roots whose groups `K` have different orders are not conjugate. -/
theorem not_conj_of_card_ne {k : ℕ} {f f' : Fin k → V} (hf : IsSpanningFrame J f)
    (hf' : IsSpanningFrame J f') {X X' : Set (Fin k → ℍ)}
    (hG' : IsSymplecticReflectionGroup J (reflClosure J (fcomb J f' '' X')))
    (hprim : IsPrimitive (linMaps (reflClosure J (fcomb J f' '' X') : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 4 < finrank ℂ V) {x : Fin k → ℍ} (hx : x ∈ X) (hxn : ∑ i, normSq (x i) = 1)
    {x' : Fin k → ℍ} (hx' : x' ∈ X') (hxn' : ∑ i, normSq (x' i) = 1) {K K' : Subgroup ℍˣ}
    (hK : ∃ s : ℍˣ, (unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f x)).map
      (MulAut.conj s).toMonoidHom = K)
    (hK' : ∃ s : ℍˣ, (unitStab J (reflClosure J (fcomb J f' '' X')) (fcomb J f' x')).map
      (MulAut.conj s).toMonoidHom = K')
    (hne : Nat.card K ≠ Nat.card K') {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ y, J (w y) = w (J y)) :
    (reflClosure J (fcomb J f '' X)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' X') := by
  intro h
  obtain ⟨s, hs⟩ := hK
  obtain ⟨s', hs'⟩ := hK'
  refine hne ?_
  rw [← card_eq_of_map_conj hs, ← card_eq_of_map_conj hs']
  exact card_unitStab_eq_of_conj hwJ h hG' hprim hV (fcomb_mem_roots2 hf.1 hx hxn)
    (fcomb_mem_roots2 hf'.1 hx' hxn')

theorem card_dicyclicQ_three_ne : Nat.card (dicyclicQ 3) ≠ 120 := by
  have := card_dicyclicQ_le 3; omega

/-- **`Q` and `R` are not conjugate.** -/
theorem qSet_not_conj_rSet {f f' : Fin 3 → V} (hf : IsSpanningFrame J f)
    (hf' : IsSpanningFrame J f') (hV : 4 < finrank ℂ V) {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ y, J (w y) = w (J y)) :
    (reflClosure J (fcomb J f '' qSet)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' rSet) ∧
    (reflClosure J (fcomb J f '' rSet)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' qSet) := by
  have hq : cbasis 0 ∈ qSet := cbasis_mem_coordSet3 0
  have hr : cbasis 0 ∈ rSet := Or.inl (cbasis_mem_coordSet3 0)
  obtain ⟨-, hR⟩ := models_high.1 f' hf' rSet (by simp)
  obtain ⟨-, hQ⟩ := models_high.1 f' hf' qSet (by simp)
  refine ⟨not_conj_of_card_ne hf hf' (models_high.1 f' hf' rSet (by simp)).1 hR hV hq
    (sum_normSq_cbasis 0) hr (sum_normSq_cbasis 0) (unitStab_qSet_conj hf.1 hq)
    (unitStab_rSet_conj hf'.1 hf'.2 hr) (by rw [card_cohenI]; exact card_dicyclicQ_three_ne) hwJ,
    not_conj_of_card_ne hf hf' (models_high.1 f' hf' qSet (by simp)).1 hQ hV hr
    (sum_normSq_cbasis 0) hq (sum_normSq_cbasis 0) (unitStab_rSet_conj hf.1 hf.2 hr)
    (unitStab_qSet_conj hf'.1 hq) (by rw [card_cohenI]; exact card_dicyclicQ_three_ne.symm) hwJ⟩

/-- **`T` is not conjugate to `S₁`, `S₂`, `S₃`.** -/
theorem tSet_not_conj {f f' : Fin 4 → V} (hf : IsSpanningFrame J f)
    (hf' : IsSpanningFrame J f') (hV : 4 < finrank ℂ V) {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ y, J (w y) = w (J y)) {X : Set (Fin 4 → ℍ)}
    (hX : X = sSet ∨ X = s2Set ∨ X = s3Set) :
    (reflClosure J (fcomb J f '' tSet)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' X) ∧
    (reflClosure J (fcomb J f '' X)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' tSet) := by
  have hXm : X ∈ ({sSet, s2Set, s3Set, tSet} : Set (Set (Fin 4 → ℍ))) := by
    rcases hX with rfl | rfl | rfl <;> simp
  have h0 : cbasis 0 ∈ X := by
    rcases hX with rfl | rfl | rfl
    exacts [cbasis_mem_sSet 0, cbasis_mem_s2Set 0, cbasis_mem_s3Set 0]
  have hKX : ∀ {g : Fin 4 → V}, IsSpanningFrame J g → ∃ s : ℍˣ,
      (unitStab J (reflClosure J (fcomb J g '' X)) (fcomb J g (cbasis 0))).map
        (MulAut.conj s).toMonoidHom = cohenT := fun hg => by
    rcases hX with rfl | rfl | rfl
    exacts [unitStab_sSet_conj hg.1 h0, unitStab_s2Set_conj hg.1 h0, unitStab_s3Set_conj hg.1 h0]
  have ht : cbasis 0 ∈ tSet := cbasis_mem_tSet 0
  have hne : Nat.card icoT ≠ Nat.card cohenT := by rw [card_icoT, card_cohenT]; norm_num
  obtain ⟨hGX, hPX⟩ := models_high.2.1 f' hf' X hXm
  obtain ⟨hGT, hPT⟩ := models_high.2.1 f' hf' tSet (by simp)
  exact ⟨not_conj_of_card_ne hf hf' hGX hPX hV ht (sum_normSq_cbasis 0) h0 (sum_normSq_cbasis 0)
    (unitStab_tSet_conj hf.1 hf.2 ht) (hKX hf') hne hwJ,
    not_conj_of_card_ne hf hf' hGT hPT hV h0 (sum_normSq_cbasis 0) ht (sum_normSq_cbasis 0)
    (hKX hf) (unitStab_tSet_conj hf'.1 hf'.2 ht) hne.symm hwJ⟩

end SepK

/-! ### Changing the frame -/

section FrameChange

variable [FiniteDimensional ℂ V] {k : ℕ} {f f' : Fin k → V}

omit [FiniteDimensional ℂ V] in
theorem fcomb_lmul' (g : Fin k → V) (q : ℍ) (w : Fin k → ℍ) :
    fcomb J g (fun i => q * w i) = J.qsmul q (fcomb J g w) := by
  simp only [fcomb, qsmul_sum, mul_qsmul]

omit [FiniteDimensional ℂ V] in
theorem qsmul_qj' (v : V) : J.qsmul qj v = J v := by
  have h1 : QuaternionicStructure.fst qj = 0 := by
    apply Complex.ext <;> simp [QuaternionicStructure.fst, qj]
  have h2 : QuaternionicStructure.snd qj = 1 := by
    apply Complex.ext <;> simp [QuaternionicStructure.snd, qj]
  simp [qsmul_def, h1, h2]

omit [FiniteDimensional ℂ V] in
theorem fcomb_coords_add (x y : V) :
    (fun i => J.qinner (f i) (x + y)) = fun i => J.qinner (f i) x + J.qinner (f i) y := by
  funext i; rw [qinner_add_right]

/-- The linear isometry carrying an orthonormal spanning frame `f` to an orthonormal frame `f'`. -/
noncomputable def frameIsoL (hf : IsSpanningFrame J f)
    (hf' : ∀ i j, J.qinner (f' i) (f' j) = if i = j then 1 else 0) : V →ₗᵢ[ℂ] V where
  toFun v := fcomb J f' (fun i => J.qinner (f i) v)
  map_add' x y := by rw [fcomb_coords_add]; exact fcomb_add _ _
  map_smul' z x := by
    simp only [RingHom.id_apply]
    rw [← J.coe_qsmul, ← J.coe_qsmul, ← fcomb_lmul']
    congr 1; funext i; rw [qinner_qsmul_right]
  norm_map' v := by
    have e1 := norm_fcomb_sq hf' (fun i => J.qinner (f i) v)
    have e2 := norm_fcomb_sq hf.1 (fun i => J.qinner (f i) v)
    rw [fcomb_coords hf.2] at e2
    rw [← e2] at e1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e1

/-- The frame change as a unitary map. -/
noncomputable def frameIso (hf : IsSpanningFrame J f) (hf' : IsSpanningFrame J f') :
    V ≃ₗᵢ[ℂ] V :=
  (frameIsoL hf hf'.1).toLinearIsometryEquiv rfl

theorem frameIso_fcomb (hf : IsSpanningFrame J f) (hf' : IsSpanningFrame J f')
    (w : Fin k → ℍ) : frameIso hf hf' (fcomb J f w) = fcomb J f' w := by
  show fcomb J f' (fun i => J.qinner (f i) (fcomb J f w)) = _
  congr 1; funext i; exact qinner_fcomb hf.1 w i

theorem frameIso_comm (hf : IsSpanningFrame J f) (hf' : IsSpanningFrame J f') (x : V) :
    J (frameIso hf hf' x) = frameIso hf hf' (J x) := by
  rw [← fcomb_coords hf.2 x, frameIso_fcomb, ← qsmul_qj', ← fcomb_lmul', ← qsmul_qj',
    ← fcomb_lmul', frameIso_fcomb]

omit [FiniteDimensional ℂ V] in
/-- Conjugation by a unitary map commuting with `J` carries the group generated by the
reflections in `X` to the group generated by the reflections in the image of `X`. -/
theorem reflClosure_map_conj {u : V ≃ₗᵢ[ℂ] V} (huJ : ∀ x, J (u x) = u (J x)) (X : Set V) :
    (reflClosure J X).map (MulAut.conj u).toMonoidHom = reflClosure J (u '' X) := by
  have hu1 : ∀ v, u (u⁻¹ v) = v := fun v => by show (u * u⁻¹) v = v; rw [mul_inv_cancel]; rfl
  have hu2 : ∀ v, u⁻¹ (u v) = v := fun v => by show (u⁻¹ * u) v = v; rw [inv_mul_cancel]; rfl
  have key : ∀ (a : V) (g : V ≃ₗᵢ[ℂ] V), (∀ v, g v = qrefl J a v) →
      ∀ v, (u * g * u⁻¹) v = qrefl J (u a) v := fun a g hg v => by
    show u (g (u⁻¹ v)) = _
    rw [hg, qrefl_eq_sub_qproj, qrefl_eq_sub_qproj, _root_.map_sub, _root_.map_smul,
      qproj_map_iso huJ, hu1]
  rw [reflClosure, MonoidHom.map_closure, reflClosure]
  congr 1
  ext g
  constructor
  · rintro ⟨r, ⟨a, ha, hr⟩, rfl⟩
    exact ⟨u a, ⟨a, ha, rfl⟩, key a r hr⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hg⟩
    refine ⟨u⁻¹ * g * u, ⟨a, ha, fun v => ?_⟩, ?_⟩
    · show u⁻¹ (g (u v)) = _
      rw [hg, qrefl_eq_sub_qproj, qrefl_eq_sub_qproj, _root_.map_sub, _root_.map_smul,
        ← qproj_map_iso huJ, hu2, hu2]
    · show u * (u⁻¹ * g * u) * u⁻¹ = g; group

/-- Models with respect to two orthonormal spanning frames are conjugate. -/
theorem reflClosure_frameIso (hf : IsSpanningFrame J f) (hf' : IsSpanningFrame J f')
    (X : Set (Fin k → ℍ)) :
    (reflClosure J (fcomb J f '' X)).map (MulAut.conj (frameIso hf hf')).toMonoidHom =
      reflClosure J (fcomb J f' '' X) := by
  rw [reflClosure_map_conj (frameIso_comm hf hf'), Set.image_image]
  simp only [frameIso_fcomb]

end FrameChange

/-! ### Invariant sets of coordinate vectors -/

theorem LinearIsometryEquiv.apply_inv_apply' {u : V ≃ₗᵢ[ℂ] V} (v : V) : u (u⁻¹ v) = v := by
  show (u * u⁻¹) v = v; rw [mul_inv_cancel]; rfl

/-- If the reflections in the vectors of `X` map a set `Z` of coordinate vectors into itself, so
does the group they generate. -/
theorem reflClosure_mapsTo {k : ℕ} {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) {X Z : Set (Fin k → ℍ)}
    (hXn : ∀ w ∈ X, ∑ i, normSq (w i) = 1) (hZ : ∀ w ∈ X, ∀ y ∈ Z, crefl w y ∈ Z)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ reflClosure J (fcomb J f '' X)) :
    ∀ y ∈ Z, ∃ y' ∈ Z, g (fcomb J f y) = fcomb J f y' := by
  have gen : ∀ x ∈ {g : V ≃ₗᵢ[ℂ] V | ∃ a ∈ fcomb J f '' X, ∀ v, g v = qrefl J a v},
      ∃ w ∈ X, ∀ v, x v = qrefl J (fcomb J f w) v := by
    rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, hw, hx⟩
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨w, hw, hxw⟩ := gen x hx
    intro y hy
    exact ⟨_, hZ w hw y hy, by rw [hxw, qrefl_fcomb hf]⟩
  | inv_mem x hx =>
    obtain ⟨w, hw, hxw⟩ := gen x hx
    have hinv : ∀ v, x⁻¹ v = qrefl J (fcomb J f w) v := fun v => by
      apply x.injective
      rw [LinearIsometryEquiv.apply_inv_apply', hxw,
        qrefl_qrefl (norm_fcomb_of_sum hf (hXn w hw))]
    intro y hy
    exact ⟨_, hZ w hw y hy, by rw [hinv, qrefl_fcomb hf]⟩
  | one => exact fun y hy => ⟨y, hy, rfl⟩
  | mul x z _ _ ihx ihz =>
    intro y hy
    obtain ⟨y₁, hy₁, e₁⟩ := ihz y hy
    obtain ⟨y₂, hy₂, e₂⟩ := ihx y₁ hy₁
    exact ⟨y₂, hy₂, by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, e₁, e₂]⟩

/-! ### Systems of three families -/

/-- A set of unit quaternions closed under products, conjugation and negation. -/
structure IsUnitPred (P : ℍ → Prop) : Prop where
  one : P 1
  neg : ∀ {x}, P x → P (-x)
  mul : ∀ {x y}, P x → P y → P (x * y)
  star : ∀ {x}, P x → P (star x)
  norm : ∀ {x}, P x → normSq x = 1

/-- The unit multiples of the vectors `rv h`, `pvec h` and `ivec h` with `h` in `P`. For the binary
icosahedral group this is the system `T`. -/
def triSet (P : ℍ → Prop) : Set (Fin 4 → ℍ) :=
  {w | ∃ u h : ℍ, normSq u = 1 ∧ P h ∧
    (w = lsmul u (rv h) ∨ w = lsmul u (pvec h) ∨ w = lsmul u (ivec h))}

variable {P : ℍ → Prop}

theorem lsmul_mem_triSet {w : Fin 4 → ℍ} (hw : w ∈ triSet P) {q : ℍ} (hq : normSq q = 1) :
    lsmul q w ∈ triSet P := by
  obtain ⟨u, h, hu, hh, hw | hw | hw⟩ := hw <;> subst hw <;>
    refine ⟨q * u, h, by rw [map_mul, hq, hu, one_mul], hh, ?_⟩ <;> simp [lsmul_lsmul]

/-- **The three families are closed under reflections.** -/
theorem crefl_mem_triSet (hP : IsUnitPred P) {a b : Fin 4 → ℍ} (ha : a ∈ triSet P)
    (hb : b ∈ triSet P) : crefl a b ∈ triSet P := by
  obtain ⟨u, h, hu, hh, ha⟩ := ha
  obtain ⟨u', h', hu', hh', hb⟩ := hb
  have hn := hP.norm hh
  have key : ∀ A B : Fin 4 → ℍ, a = lsmul u A → b = lsmul u' B →
      crefl a b = lsmul u' (crefl A B) := by
    rintro A B rfl rfl; rw [crefl_lsmul_left hu, crefl_lsmul_right]
  have nm : ∀ c, P c → normSq (u' * c) = 1 := fun c hc => by
    rw [map_mul, hu', hP.norm hc, one_mul]
  have hrv : ∀ c g, P c → P g → lsmul u' (lsmul c (rv g)) ∈ triSet P := fun c g hc hg =>
    ⟨u' * c, g, nm c hc, hg, Or.inl (lsmul_lsmul _ _ _)⟩
  have hp : ∀ c g, P c → P g → lsmul u' (lsmul c (pvec g)) ∈ triSet P := fun c g hc hg =>
    ⟨u' * c, g, nm c hc, hg, Or.inr (Or.inl (lsmul_lsmul _ _ _))⟩
  have hi : ∀ c g, P c → P g → lsmul u' (lsmul c (ivec g)) ∈ triSet P := fun c g hc hg =>
    ⟨u' * c, g, nm c hc, hg, Or.inr (Or.inr (lsmul_lsmul _ _ _))⟩
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [key _ _ ha hb]
  · rw [refl_rv_rv hn]; exact hrv _ _ (hP.neg hP.one) (hP.mul (hP.mul hh (hP.star hh')) hh)
  · rw [refl_rv_pvec hn]; exact hi _ _ (hP.neg hh) (hP.mul hh hh')
  · rw [refl_rv_ivec hn]; exact hp _ _ (hP.neg (hP.star hh)) (hP.mul (hP.star hh) hh')
  · rw [refl_pvec_rv hn]; exact hi _ _ (hP.star hh) (hP.mul hh' hh)
  · rw [refl_pvec_pvec, sub_qdot_eq hn, ← lsmul_one (pvec _)]
    exact hp _ _ hP.one (hP.neg (hP.mul (hP.mul hh (hP.star hh')) hh))
  · rw [refl_pvec_ivec hn]; exact hrv _ _ hh (hP.mul hh' (hP.star hh))
  · rw [refl_ivec_rv hn]; exact hp _ _ (hP.star hh) (hP.mul (hP.star hh') hh)
  · rw [refl_ivec_pvec hn]; exact hrv _ _ hh (hP.mul hh (hP.star hh'))
  · rw [refl_ivec_ivec, sub_qdot_eq hn, ← lsmul_one (ivec _)]
    exact hi _ _ hP.one (hP.neg (hP.mul (hP.mul hh (hP.star hh')) hh))

/-- A vector of the three families with a zero coordinate is a unit multiple of a real vector. -/
theorem star_mul_im_eq_zero_of_mem_triSet (hP : IsUnitPred P) {w : Fin 4 → ℍ}
    (hw : w ∈ triSet P) (h0 : w 0 = 0) (l m : Fin 4) : (star (w l) * w m).imI = 0 := by
  obtain ⟨u, h, hu, hh, rfl | rfl | rfl⟩ := hw
  · have hu1 : star u * u = 1 := by rw [star_mul_self, hu, Quaternion.coe_one]
    simp only [lsmul, rv, star_mul, Quaternion.star_coe]
    rw [show (qcomp h l : ℍ) * star u * (u * qcomp h m) = (qcomp h l : ℍ) * (star u * u) *
      qcomp h m by noncomm_ring, hu1, mul_one, ← Quaternion.coe_mul]
    simp
  all_goals
    exfalso
    have hn := hP.norm hh
    simp [lsmul, pvec, ivec, qbasis] at h0
    rcases h0 with h0 | h0 | h0
    · rw [h0] at hu; simp at hu
    · have := congrArg QuaternionAlgebra.re h0; norm_num at this
    · rw [h0] at hn; simp at hn

/-! ### `S₂` and `S₃` -/

theorem isUnitPred_normSq : IsUnitPred (fun x : ℍ => normSq x = 1) where
  one := normSq.map_one
  neg h := by rw [normSq_neg]; exact h
  mul hx hy := by rw [map_mul, hx, hy, one_mul]
  star h := by rw [normSq_star]; exact h
  norm h := h

/-- A real unit vector is `rv h` for a unit `h`. -/
theorem mem_triSet_of_real {w : Fin 4 → ℍ}
    (hr : ∀ l, (w l).imI = 0 ∧ (w l).imJ = 0 ∧ (w l).imK = 0) (hn : ∑ l, normSq (w l) = 1) :
    w ∈ triSet (fun x : ℍ => normSq x = 1) := by
  set h : ℍ := ⟨(w 0).re, (w 1).re, (w 2).re, (w 3).re⟩
  obtain ⟨a1, a2, a3⟩ := hr 0
  obtain ⟨b1, b2, b3⟩ := hr 1
  obtain ⟨c1, c2, c3⟩ := hr 2
  obtain ⟨d1, d2, d3⟩ := hr 3
  have hw : w = rv h := by
    funext l
    fin_cases l <;> ext <;> simp [rv, h, qcomp, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
  refine ⟨1, h, normSq.map_one, ?_, Or.inl (by rw [lsmul_one]; exact hw)⟩
  show normSq h = 1
  rw [← sum_normSq_rv, ← hw, hn]

theorem sum_normSq_of_mem_s2Set {w : Fin 4 → ℍ} (hw : w ∈ s2Set) : ∑ i, normSq (w i) = 1 :=
  sum_normSq_of_mem_s3Set (s2Set_subset_s3Set hw)

theorem conj_basis_facts :
    star qI = -qI ∧ star qJ = -qJ ∧ star qK = -qK ∧
    qI * qI = -1 ∧ qI * qJ = qK ∧ qI * qK = -qJ ∧
    qJ * qI = -qK ∧ qJ * qJ = -1 ∧ qJ * qK = qI ∧
    qK * qI = qJ ∧ qK * qJ = -qI ∧ qK * qK = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [qI, qJ, qK]

theorem lsmul_pvec_conj (c t : ℍ) (l : Fin 4) :
    lsmul (c * t) (pvec (star t * star c)) l =
      ((1 / 2 : ℝ) : ℍ) * (c * (t * qbasis l * star t) * star c) := by
  simp only [lsmul, pvec]
  rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]; noncomm_ring

theorem lsmul_ivec_conj (c t : ℍ) (l : Fin 4) :
    lsmul (c * t) (ivec (star t * star c)) l =
      ((1 / 2 : ℝ) : ℍ) * (c * (t * star (qbasis l) * star t) * star c) := by
  simp only [lsmul, ivec]
  rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]; noncomm_ring

/-- The vectors `(1, ±c i c̄, ±c j c̄, ±c k c̄)/2` lie in the three families. -/
theorem dv_conj_mem_triSet {c : ℍ} (hc : normSq c = 1) {β : Fin 4 → ℍ} (hβ0 : β 0 = 1)
    (hβ : ∀ l, β l = c * qbasis l * star c ∨ β l = -(c * qbasis l * star c)) :
    dv β ∈ triSet (fun x : ℍ => normSq x = 1) := by
  have hcc : c * star c = 1 := by rw [mul_star_self_eq_one hc]
  have n1 : ∀ t : ℍ, normSq t = 1 → normSq (c * t) = 1 ∧ normSq (star t * star c) = 1 :=
    fun t ht => ⟨by rw [map_mul, hc, ht, one_mul], by
      rw [map_mul, normSq_star, normSq_star, hc, ht, one_mul]⟩
  have nI : normSq qI = 1 := by simp [normSq_def', qI]
  have nJ : normSq qJ = 1 := by simp [normSq_def', qJ]
  have nK : normSq qK = 1 := by simp [normSq_def', qK]
  have P_ : ∀ t : ℍ, normSq t = 1 → (∀ l, β l = c * (t * qbasis l * star t) * star c) →
      dv β ∈ triSet (fun x : ℍ => normSq x = 1) := fun t ht h =>
    ⟨c * t, star t * star c, (n1 t ht).1, (n1 t ht).2, Or.inr (Or.inl (funext fun l => by
      rw [lsmul_pvec_conj, ← h l]; rfl))⟩
  have I_ : ∀ t : ℍ, normSq t = 1 → (∀ l, β l = c * (t * star (qbasis l) * star t) * star c) →
      dv β ∈ triSet (fun x : ℍ => normSq x = 1) := fun t ht h =>
    ⟨c * t, star t * star c, (n1 t ht).1, (n1 t ht).2, Or.inr (Or.inr (funext fun l => by
      rw [lsmul_ivec_conj, ← h l]; rfl))⟩
  have b0 : ∀ t : ℍ, normSq t = 1 → β 0 = c * (t * qbasis 0 * star t) * star c ∧
      β 0 = c * (t * star (qbasis 0) * star t) * star c := fun t ht => by
    have : t * star t = 1 := mul_star_self_eq_one ht
    simp [qbasis, hβ0, this, hcc]
  have st : ∀ l : Fin 4, l ≠ 0 → star (qbasis l) = -qbasis l := fun l hl => by
    fin_cases l
    · exact absurd rfl hl
    all_goals ext <;> simp [qbasis, qI, qJ, qK]
  obtain ⟨sI, sJ, sK, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := conj_basis_facts
  have one1 : ∀ x : ℍ, 1 * x * star 1 = x := fun x => by simp
  rcases hβ 1 with h1 | h1 <;> rcases hβ 2 with h2 | h2 <;> rcases hβ 3 with h3 | h3
  · refine P_ 1 normSq.map_one fun l => ?_
    fin_cases l
    · exact (b0 1 normSq.map_one).1
    all_goals simp [qbasis, h1, h2, h3]
  · refine I_ qK nK fun l => ?_
    fin_cases l
    · exact (b0 qK nK).2
    all_goals simp [qbasis, h1, h2, h3, sI, sJ, sK, mul_neg, neg_mul, f3, f6, f7,
      f8, f9]
  · refine I_ qJ nJ fun l => ?_
    fin_cases l
    · exact (b0 qJ nJ).2
    all_goals simp [qbasis, h1, h2, h3, sI, sJ, sK, mul_neg, neg_mul, f2, f4, f5, f6, 
      f8]
  · refine P_ qI nI fun l => ?_
    fin_cases l
    · exact (b0 qI nI).1
    all_goals simp [qbasis, h1, h2, h3, sI, mul_neg, neg_mul, f1, f2, f3, f4, f7,
]
  · refine I_ qI nI fun l => ?_
    fin_cases l
    · exact (b0 qI nI).2
    all_goals simp [qbasis, h1, h2, h3, sI, sJ, sK, mul_neg, neg_mul, f1, f2, f3, f4, f7,
]
  · refine P_ qJ nJ fun l => ?_
    fin_cases l
    · exact (b0 qJ nJ).1
    all_goals simp [qbasis, h1, h2, h3, sJ, mul_neg, neg_mul, f2, f4, f5, f6, 
      f8]
  · refine P_ qK nK fun l => ?_
    fin_cases l
    · exact (b0 qK nK).1
    all_goals simp [qbasis, h1, h2, h3, sK, mul_neg, neg_mul, f3, f6, f7,
      f8, f9]
  · refine I_ 1 normSq.map_one fun l => ?_
    fin_cases l
    · exact (b0 1 normSq.map_one).2
    all_goals simp [qbasis, h1, h2, h3, sI, sJ, sK, mul_neg, neg_mul]

theorem im_inv_coe (r : ℝ) : ((r : ℍ))⁻¹.imI = 0 ∧ ((r : ℍ))⁻¹.imJ = 0 ∧ ((r : ℍ))⁻¹.imK = 0 := by
  rw [← Quaternion.coe_inv]; exact ⟨rfl, rfl, rfl⟩

/-- The system `S₂` lies in the three families over all unit quaternions. -/
theorem s2Set_subset_triSet : s2Set ⊆ triSet (fun x : ℍ => normSq x = 1) := by
  intro w hw
  have hn := sum_normSq_of_mem_s2Set hw
  obtain ⟨q, hq, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, rfl⟩ |
    ⟨β, c, hc, hβ0, hβ, rfl⟩⟩ := hw
  · have e : (fun j => q * cbasis i j) = lsmul q (cbasis i) := rfl
    rw [e] at hn ⊢
    rw [sum_normSq_lsmul, hq, one_mul] at hn
    refine lsmul_mem_triSet (mem_triSet_of_real (fun l => ?_) hn) hq
    by_cases h : l = i <;> simp [cbasis, h]
  · have e : (fun j => q * pv l m u j) = lsmul q (pv l m u) := rfl
    rw [e] at hn ⊢
    rw [sum_normSq_lsmul, hq, one_mul] at hn
    refine lsmul_mem_triSet (mem_triSet_of_real (fun j => ?_) hn) hq
    rcases hu with rfl | rfl <;> simp [pv, cbasis, isq] <;> split_ifs <;> simp [im_inv_coe]
  · have e : (fun j => q * dv β j) = lsmul q (dv β) := rfl
    rw [e] at hn ⊢
    rw [sum_normSq_lsmul, hq, one_mul] at hn
    refine lsmul_mem_triSet (mem_triSet_of_real (fun j => ?_) hn) hq
    rcases hβ j with h | h
    · simp [dv, h, im_inv_coe]
    · rw [Set.mem_singleton_iff] at h; simp [dv, h, im_inv_coe]
  · have e : (fun j => q * dv β j) = lsmul q (dv β) := rfl
    rw [e]
    exact lsmul_mem_triSet (dv_conj_mem_triSet (normSq_of_octa hc) hβ0 hβ) hq

/-- The reflection in `(e₀ + i e₁)/√2` carries `(e₀ + e₂)/√2` to `(-i e₁ + e₂)/√2`, a vector
whose coordinates have a non-real relative phase. -/
theorem crefl_pv_I_not_mem_triSet :
    crefl (pv (0 : Fin 4) 1 qI) (pv 0 2 1) ∉ triSet (fun x : ℍ => normSq x = 1) := by
  have hc : cinner (pv (0 : Fin 4) 1 qI) (pv 0 2 1) = isq * isq := by
    simp [cinner, pv, cbasis, Fin.sum_univ_four, star_isq]
  have e : crefl (pv (0 : Fin 4) 1 qI) (pv 0 2 1) = ![0, -(isq * qI), isq, 0] := by
    have h2 : (2 : ℍ) * (isq * isq) = 1 := by
      have := two_mul_isq_isq 1; rwa [mul_one, mul_assoc] at this
    funext i
    simp only [crefl, hc, h2, one_mul]
    fin_cases i <;> simp [pv, cbasis]
  intro hm
  have := star_mul_im_eq_zero_of_mem_triSet isUnitPred_normSq hm (by rw [e]; rfl) 1 2
  rw [e] at this
  have hi : (isq : ℍ).re = (Real.sqrt 2)⁻¹ := rfl
  have hi1 : (isq : ℍ).imI = 0 := rfl
  have hi2 : (isq : ℍ).imJ = 0 := rfl
  have hi3 : (isq : ℍ).imK = 0 := rfl
  simp [qI, hi, hi1, hi2, hi3] at this

section S2S3

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem map_conj_inv_map_conj (H : Subgroup (V ≃ₗᵢ[ℂ] V)) (w : V ≃ₗᵢ[ℂ] V) :
    (H.map (MulAut.conj w).toMonoidHom).map (MulAut.conj w⁻¹).toMonoidHom = H := by
  rw [Subgroup.map_map]
  conv_rhs => rw [← Subgroup.map_id H]
  congr 1
  ext g v
  simp [mul_assoc]

/-- In a fixed frame, `S₂` generates a proper subgroup of the group generated by `S₃`. -/
theorem reflClosure_s2Set_ne_s3Set {f : Fin 4 → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) :
    reflClosure J (fcomb J f '' s2Set) ≠ reflClosure J (fcomb J f '' s3Set) := by
  intro h
  have ha : pv (0 : Fin 4) 1 qI ∈ s3Set := pv_mem_s3Set (by simp) (by simp [phQ8])
  have hb : pv (0 : Fin 4) 2 1 ∈ s2Set :=
    ⟨1, normSq.map_one, Or.inr (Or.inl ⟨0, 2, 1, by simp, by simp [phC2], by simp⟩)⟩
  have hna := norm_fcomb_of_sum hf (sum_normSq_of_mem_s3Set ha)
  have hr : qreflIso J hna ∈ reflClosure J (fcomb J f '' s2Set) := by
    rw [h]; exact Subgroup.subset_closure ⟨_, ⟨_, ha, rfl⟩, qreflIso_apply _⟩
  obtain ⟨y, hy, e⟩ := reflClosure_mapsTo hf (fun w hw => sum_normSq_of_mem_s2Set hw)
    (fun w hw y hy => crefl_mem_triSet isUnitPred_normSq (s2Set_subset_triSet hw) hy) hr
    (pv 0 2 1) (s2Set_subset_triSet hb)
  rw [qreflIso_apply, qrefl_fcomb hf] at e
  exact crefl_pv_I_not_mem_triSet (fcomb_injective hf e ▸ hy)

/-- **`S₂` and `S₃` are not conjugate.** -/
theorem s2Set_not_conj_s3Set {f f' : Fin 4 → V} (hf : IsSpanningFrame J f)
    (hf' : IsSpanningFrame J f') {w : V ≃ₗᵢ[ℂ] V} :
    (reflClosure J (fcomb J f '' s2Set)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' s3Set) ∧
    (reflClosure J (fcomb J f '' s3Set)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' s2Set) := by
  -- `S₃` in a frame `g` cannot be conjugate to `S₂` in a frame `g'`.
  have key : ∀ {g g' : Fin 4 → V}, IsSpanningFrame J g → IsSpanningFrame J g' →
      ∀ {u : V ≃ₗᵢ[ℂ] V}, (reflClosure J (fcomb J g '' s3Set)).map (MulAut.conj u).toMonoidHom =
        reflClosure J (fcomb J g' '' s2Set) → False := by
    intro g g' hg hg' u hu
    have hfin : Finite (reflClosure J (fcomb J g '' s3Set)) :=
      (models_high.2.1 g hg s3Set (by simp)).1.1
    refine reflClosure_s2Set_ne_s3Set hg.1 (Subgroup.eq_of_le_of_card_ge
      (Subgroup.closure_mono ?_) ?_)
    · rintro r ⟨a, ⟨x, hx, rfl⟩, hr⟩; exact ⟨_, ⟨x, s2Set_subset_s3Set hx, rfl⟩, hr⟩
    · rw [card_eq_of_map_conj hu, ← card_eq_of_map_conj (reflClosure_frameIso hg hg' s2Set)]
  refine ⟨fun h => key hf' hf (u := w⁻¹) ?_, fun h => key hf hf' h⟩
  rw [← h, map_conj_inv_map_conj]

end S2S3

/-! ### `S₁` -/

/-- Permuting the coordinates and multiplying them from the right by units. -/
def pmap (σ : Equiv.Perm (Fin 4)) (d : Fin 4 → ℍ) (w : Fin 4 → ℍ) : Fin 4 → ℍ :=
  fun i => w (σ i) * d i

theorem cinner_pmap (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ} (hd : ∀ i, normSq (d i) = 1)
    (a b : Fin 4 → ℍ) : cinner (pmap σ d a) (pmap σ d b) = cinner a b := by
  have hd' : ∀ i, d i * star (d i) = 1 := fun i => by rw [mul_star_self_eq_one (hd i)]
  simp only [cinner, pmap, star_mul]
  rw [← Equiv.sum_comp σ (fun i => b i * star (a i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show b (σ i) * d i * (star (d i) * star (a (σ i))) =
    b (σ i) * (d i * star (d i)) * star (a (σ i)) by noncomm_ring, hd', mul_one]

theorem crefl_pmap (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ} (hd : ∀ i, normSq (d i) = 1)
    (a b : Fin 4 → ℍ) : crefl (pmap σ d a) (pmap σ d b) = pmap σ d (crefl a b) := by
  funext i
  simp only [crefl, cinner_pmap σ hd, pmap]; noncomm_ring

theorem isUnitPred_hurwitz : IsUnitPred (fun x : ℍ => IsHurwitz x ∧ normSq x = 1) where
  one := ⟨isHurwitz_one, normSq.map_one⟩
  neg h := ⟨h.1.neg, by rw [normSq_neg]; exact h.2⟩
  mul hx hy := ⟨hx.1.mul hy.1, by rw [map_mul, hx.2, hy.2, one_mul]⟩
  star h := ⟨h.1.star, by rw [normSq_star]; exact h.2⟩
  norm h := h.2

/-- The coordinate change carrying `S₁` to the three families over the Hurwitz units:
`w ↦ (w₀, w₁, -w₃ k, -w₂ j)`. -/
def s1Perm : Equiv.Perm (Fin 4) := Equiv.swap 2 3

/-- The units of the coordinate change. -/
def s1Units : Fin 4 → ℍ := ![1, 1, -qK, -qJ]

theorem normSq_s1Units (i : Fin 4) : normSq (s1Units i) = 1 := by
  fin_cases i <;> simp [s1Units, normSq_def', qJ, qK]

/-- The set of vectors whose coordinate change lies in the three families over the Hurwitz
units. It contains `S₁` and is closed under reflections. -/
def s1Z : Set (Fin 4 → ℍ) :=
  {w | pmap s1Perm s1Units w ∈ triSet (fun x : ℍ => IsHurwitz x ∧ normSq x = 1)}

theorem crefl_mem_s1Z {a b : Fin 4 → ℍ} (ha : a ∈ s1Z) (hb : b ∈ s1Z) : crefl a b ∈ s1Z := by
  show pmap s1Perm s1Units (crefl a b) ∈ triSet _
  rw [← crefl_pmap _ normSq_s1Units]
  exact crefl_mem_triSet isUnitPred_hurwitz ha hb

theorem sq_ne_half_of_isHurwitz {h : ℍ} (hh : IsHurwitz h) (μ : Fin 4) : qcomp h μ ^ 2 ≠ 1 / 2 := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hh
  have key : ∀ n : ℤ, ((n : ℝ) / 2) ^ 2 ≠ 1 / 2 := fun n hn => by
    have h2 : (n : ℝ) ^ 2 = 2 := by linarith [show ((n : ℝ) / 2) ^ 2 = (n : ℝ) ^ 2 / 4 by ring]
    have h3 : n ^ 2 = 2 := by exact_mod_cast h2
    have h4 : -2 < n ∧ n < 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h5, h6⟩ := h4
    interval_cases n <;> omega
  fin_cases μ <;> simp only [qcomp] <;> exact key _

/-- **No coordinate of a vector of `s1Z` has norm `1/2`.** -/
theorem normSq_ne_half_of_mem_s1Z {w : Fin 4 → ℍ} (hw : w ∈ s1Z) (μ : Fin 4) :
    normSq (w μ) ≠ 1 / 2 := by
  have e : normSq (w μ) = normSq (pmap s1Perm s1Units w (s1Perm μ)) := by
    simp only [pmap, map_mul, normSq_s1Units, mul_one, s1Perm, Equiv.swap_apply_self]
  rw [e]
  obtain ⟨u, h, hu, ⟨hh, hn⟩, hw' | hw' | hw'⟩ := hw <;> rw [hw'] <;>
    simp only [lsmul, map_mul, hu, one_mul]
  · simp only [rv, normSq_coe]
    exact sq_ne_half_of_isHurwitz hh _
  · simp only [pvec, map_mul, normSq_coe, normSq_qb, hn]; norm_num
  · simp only [ivec, map_mul, normSq_coe, normSq_star, normSq_qb, hn]; norm_num

theorem ivec_eq_smul (h : ℍ) (μ : Fin 4) : ivec h μ = (1 / 2 : ℝ) • (star (qbasis μ) * h) := by
  rw [ivec, Quaternion.coe_mul_eq_smul]

theorem pvec_eq_smul (h : ℍ) (μ : Fin 4) : pvec h μ = (1 / 2 : ℝ) • (qbasis μ * h) := by
  rw [pvec, Quaternion.coe_mul_eq_smul]

theorem dv_eq_smul (β : Fin 4 → ℍ) (j : Fin 4) : dv β j = (1 / 2 : ℝ) • β j := by
  rw [dv, Quaternion.coe_mul_eq_smul]

theorem re_inv_coe (r : ℝ) : ((r : ℍ))⁻¹.re = r⁻¹ := by rw [← Quaternion.coe_inv]; rfl

theorem rv_eq_parts (h : ℍ) (μ : Fin 4) : rv h μ = ⟨qcomp h μ, 0, 0, 0⟩ := rfl

theorem s1Base_subset_s1Z : s1Base ⊆ s1Z := by
  have hH : ∀ e a b c d : ℤ, IsHurwitz ⟨((2 * a + e : ℤ) : ℝ) / 2, ((2 * b + e : ℤ) : ℝ) / 2,
      ((2 * c + e : ℤ) : ℝ) / 2, ((2 * d + e : ℤ) : ℝ) / 2⟩ := fun e a b c d =>
    ⟨e, a, b, c, d, rfl⟩
  have sw2 : s1Perm 2 = 3 := Equiv.swap_apply_left _ _
  have sw3 : s1Perm 3 = 2 := Equiv.swap_apply_right _ _
  have sw0 : s1Perm 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have sw1 : s1Perm 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
  · fin_cases i
    · refine ⟨1, 1, normSq.map_one, ⟨isHurwitz_one, normSq.map_one⟩, Or.inl ?_⟩
      funext μ; fin_cases μ <;> ext <;>
        simp [pmap, s1Units, cbasis, lsmul, rv_eq_parts, qcomp, sw0, sw1, sw2, sw3]
    · refine ⟨1, qI, normSq.map_one, ⟨isHurwitz_of_mem_phQ8 (by simp [phQ8]), by
        simp [normSq_def', qI]⟩, Or.inl ?_⟩
      funext μ; fin_cases μ <;> ext <;>
        simp [pmap, s1Units, cbasis, lsmul, rv_eq_parts, qcomp, qI, sw0, sw1, sw2, sw3]
    · refine ⟨qJ, -qK, by simp [normSq_def', qJ], ⟨isHurwitz_of_mem_phQ8 (by simp [phQ8]), by
        simp [normSq_def', qK]⟩, Or.inl ?_⟩
      funext μ; fin_cases μ <;> ext <;>
        simp [pmap, s1Units, cbasis, lsmul, rv_eq_parts, qcomp, qJ, qK, sw0, sw1, sw2, sw3]
    · refine ⟨qK, -qJ, by simp [normSq_def', qK], ⟨isHurwitz_of_mem_phQ8 (by simp [phQ8]), by
        simp [normSq_def', qJ]⟩, Or.inl ?_⟩
      funext μ; fin_cases μ <;> ext <;>
        simp [pmap, s1Units, cbasis, lsmul, rv_eq_parts, qcomp, qJ, qK, sw0, sw1, sw2, sw3]
  · fin_cases t
    · refine ⟨1, ⟨-1/2, -1/2, 1/2, 1/2⟩, normSq.map_one, ⟨?_, by
        rw [normSq_def']; norm_num⟩, Or.inl ?_⟩
      · convert hH 1 (-1) (-1) 0 0 using 2 <;> norm_num
      · funext μ; fin_cases μ <;> ext <;>
          simp [pmap, s1Units, sType, lsmul, rv_eq_parts, qcomp, qJ, qK, sw0, sw1, sw2, sw3,
            div_eq_mul_inv]
    · refine ⟨qI, qI, by simp [normSq_def', qI], ⟨isHurwitz_of_mem_phQ8 (by simp [phQ8]), by
        simp [normSq_def', qI]⟩, Or.inr (Or.inl ?_)⟩
      funext μ; fin_cases μ <;> ext <;>
        simp [pmap, s1Units, sType, lsmul, pvec_eq_smul, qbasis, qI, qJ, qK, sw0, sw1, sw2, sw3] <;>
        norm_num
    · refine ⟨⟨1/2, 1/2, -1/2, 1/2⟩, ⟨-1/2, 1/2, -1/2, 1/2⟩, by rw [normSq_def']; norm_num,
        ⟨?_, by rw [normSq_def']; norm_num⟩, Or.inr (Or.inr ?_)⟩
      · convert hH 1 (-1) 0 (-1) 0 using 2 <;> norm_num
      · funext μ; fin_cases μ <;> ext <;>
          simp [pmap, s1Units, sType, lsmul, ivec_eq_smul, qbasis, qI, qJ, qK, sw0, sw1, sw2,
            sw3] <;>
          norm_num
    · refine ⟨⟨1/2, -1/2, -1/2, 1/2⟩, ⟨-1/2, -1/2, -1/2, 1/2⟩, by rw [normSq_def']; norm_num,
        ⟨?_, by rw [normSq_def']; norm_num⟩, Or.inr (Or.inr ?_)⟩
      · convert hH 1 (-1) (-1) (-1) 0 using 2 <;> norm_num
      · funext μ; fin_cases μ <;> ext <;>
          simp [pmap, s1Units, sType, lsmul, ivec_eq_smul, qbasis, qI, qJ, qK, sw0, sw1, sw2,
            sw3] <;>
          norm_num

theorem pairgen_conj_eq (a b : Fin 4) (x : ℍ) :
    pairgen a b * x * star (pairgen a b) =
      (1 / 2 : ℝ) • ((qbasis a + qbasis b) * x * star (qbasis a + qbasis b)) := by
  set X := (qbasis a + qbasis b) * x * star (qbasis a + qbasis b)
  rw [pairgen, star_mul, star_isq, ← Quaternion.coe_mul_eq_smul, ← isq_mul_isq]
  calc isq * (qbasis a + qbasis b) * x * (star (qbasis a + qbasis b) * isq) = isq * (X * isq) := by
        simp only [X]; noncomm_ring
    _ = isq * isq * X := by rw [← isq_comm X, mul_assoc]

theorem pairgen_mem_octa {a b : Fin 4} (hab : a ≠ b) : pairgen a b ∈ octa := by
  refine Or.inr (Or.inl ⟨a, b, hab, fun e => ?_⟩)
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := isq_sq_real
  rw [pairgen, isq, Quaternion.coe_mul_eq_smul]
  fin_cases a <;> fin_cases b <;> fin_cases e <;>
    simp_all [qcomp, qbasis, qI, qJ, qK]

/-- The coordinate change `w ↦ (w₀, w₁, w₂ j, w₃ k)` carries `S₂` to a system containing `S₁`. -/
def s2Units : Fin 4 → ℍ := ![1, 1, qJ, qK]

theorem normSq_s2Units (i : Fin 4) : normSq (s2Units i) = 1 := by
  fin_cases i <;> simp [s2Units, normSq_def', qJ, qK]

/-- The coordinate change between `S₁` and `S₂`: `w ↦ (w₀, w₁, w₂ j, w₃ k)`. -/
def s2Map : (Fin 4 → ℍ) → Fin 4 → ℍ := pmap (Equiv.refl _) s2Units

theorem s1Base_subset_s2Map : s1Base ⊆ s2Map '' s2Set := by
  have hc : ∀ (β : Fin 4 → ℍ) (c : ℍ), c ∈ octa → β 0 = 1 →
      (∀ l, β l = c * qbasis l * star c ∨ β l = -(c * qbasis l * star c)) →
      (fun j => -1 * dv β j) ∈ s2Set := fun β c hc h0 hβ =>
    ⟨-1, by simp, Or.inr (Or.inr (Or.inr ⟨β, c, hc, h0, hβ, rfl⟩))⟩
  rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
  · fin_cases i
    · refine ⟨cbasis 0, ⟨1, normSq.map_one, Or.inl ⟨0, by simp⟩⟩, ?_⟩
      funext μ; fin_cases μ <;> simp [s2Map, pmap, s2Units, cbasis]
    · refine ⟨cbasis 1, ⟨1, normSq.map_one, Or.inl ⟨1, by simp⟩⟩, ?_⟩
      funext μ; fin_cases μ <;> simp [s2Map, pmap, s2Units, cbasis]
    · refine ⟨fun j => -qJ * cbasis 2 j, ⟨-qJ, by simp [normSq_def', qJ], Or.inl ⟨2, rfl⟩⟩, ?_⟩
      funext μ; fin_cases μ <;> ext <;> simp [s2Map, pmap, s2Units, cbasis, qJ]
    · refine ⟨fun j => -qK * cbasis 3 j, ⟨-qK, by simp [normSq_def', qK], Or.inl ⟨3, rfl⟩⟩, ?_⟩
      funext μ; fin_cases μ <;> ext <;> simp [s2Map, pmap, s2Units, cbasis, qK]
  · have conj : ∀ (a b : Fin 4) (l : Fin 4) (y : ℍ), a ≠ b →
        (y = pairgen a b * qbasis l * star (pairgen a b) ∨
          y = -(pairgen a b * qbasis l * star (pairgen a b))) →
        (y = pairgen a b * qbasis l * star (pairgen a b) ∨
          y = -(pairgen a b * qbasis l * star (pairgen a b))) := fun _ _ _ _ _ h => h
    fin_cases t
    · refine ⟨fun j => -1 * dv ![1, 1, -1, -1] j,
        ⟨-1, by simp, Or.inr (Or.inr (Or.inl ⟨_, rfl, fun i => ?_, rfl⟩))⟩, ?_⟩
      · fin_cases i <;> simp [phC2]
      · funext μ; fin_cases μ <;> ext <;>
          simp [s2Map, pmap, s2Units, sType, dv, qJ, qK, div_eq_mul_inv, re_inv_coe, im_inv_coe]
    · refine ⟨fun j => -1 * dv ![1, qI, -qK, -qJ] j,
        hc _ (pairgen 2 3) (pairgen_mem_octa (by simp)) rfl fun l => ?_, ?_⟩
      · fin_cases l <;> simp only [pairgen_conj_eq]
        · left; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
      · funext μ; fin_cases μ <;> ext <;>
          simp [s2Map, pmap, s2Units, sType, dv, qI, qJ, qK, div_eq_mul_inv, re_inv_coe, im_inv_coe]
    · refine ⟨fun j => -1 * dv ![1, -qK, qJ, qI] j,
        hc _ (pairgen 1 3) (pairgen_mem_octa (by simp)) rfl fun l => ?_, ?_⟩
      · fin_cases l <;> simp only [pairgen_conj_eq]
        · left; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
        · left; ext <;> norm_num [qbasis, qI, qJ, qK]
      · funext μ; fin_cases μ <;> ext <;>
          simp [s2Map, pmap, s2Units, sType, dv, qI, qJ, qK, div_eq_mul_inv, re_inv_coe, im_inv_coe]
    · refine ⟨fun j => -1 * dv ![1, -qJ, qI, qK] j,
        hc _ (pairgen 1 2) (pairgen_mem_octa (by simp)) rfl fun l => ?_, ?_⟩
      · fin_cases l <;> simp only [pairgen_conj_eq]
        · left; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
        · left; ext <;> norm_num [qbasis, qI, qJ, qK]
        · right; ext <;> norm_num [qbasis, qI, qJ, qK]
      · funext μ; fin_cases μ <;> ext <;>
          simp [s2Map, pmap, s2Units, sType, dv, qI, qJ, qK, div_eq_mul_inv, re_inv_coe, im_inv_coe]

section S1Groups

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}

theorem sum_normSq_pmap (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ} (hd : ∀ i, normSq (d i) = 1)
    (w : Fin 4 → ℍ) : ∑ i, normSq (pmap σ d w i) = ∑ i, normSq (w i) := by
  simp only [pmap, map_mul, hd, mul_one]
  exact Equiv.sum_comp σ (fun i => normSq (w i))

/-- The unitary map with coordinates `w ↦ pmap σ d w`. -/
noncomputable def pmapL (hf : IsSpanningFrame J f) (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ}
    (hd : ∀ i, normSq (d i) = 1) : V →ₗᵢ[ℂ] V where
  toFun v := fcomb J f (pmap σ d (fun i => J.qinner (f i) v))
  map_add' x y := by
    rw [fcomb_coords_add, ← fcomb_add]; congr 1; funext i; simp only [pmap, add_mul]
  map_smul' z x := by
    simp only [RingHom.id_apply]
    rw [← J.coe_qsmul, ← J.coe_qsmul, ← fcomb_lmul']
    congr 1; funext i; simp only [pmap, qinner_qsmul_right, mul_assoc]
  norm_map' v := by
    have e1 := norm_fcomb_sq hf.1 (pmap σ d (fun i => J.qinner (f i) v))
    have e2 := norm_fcomb_sq hf.1 (fun i => J.qinner (f i) v)
    rw [fcomb_coords hf.2] at e2
    rw [sum_normSq_pmap σ hd, ← e2] at e1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e1

/-- The unitary map with coordinates `w ↦ pmap σ d w`. -/
noncomputable def pmapIso (hf : IsSpanningFrame J f) (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ}
    (hd : ∀ i, normSq (d i) = 1) : V ≃ₗᵢ[ℂ] V :=
  (pmapL hf σ hd).toLinearIsometryEquiv rfl

theorem pmapIso_fcomb (hf : IsSpanningFrame J f) (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ}
    (hd : ∀ i, normSq (d i) = 1) (w : Fin 4 → ℍ) :
    pmapIso hf σ hd (fcomb J f w) = fcomb J f (pmap σ d w) := by
  show fcomb J f (pmap σ d (fun i => J.qinner (f i) (fcomb J f w))) = _
  congr 2; funext i; exact qinner_fcomb hf.1 w i

theorem pmapIso_comm (hf : IsSpanningFrame J f) (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ}
    (hd : ∀ i, normSq (d i) = 1) (x : V) :
    J (pmapIso hf σ hd x) = pmapIso hf σ hd (J x) := by
  rw [← fcomb_coords hf.2 x, pmapIso_fcomb, ← qsmul_qj', ← fcomb_lmul', ← qsmul_qj',
    ← fcomb_lmul', pmapIso_fcomb]
  congr 1; funext i; simp only [pmap, mul_assoc]

theorem reflClosure_pmap (hf : IsSpanningFrame J f) (σ : Equiv.Perm (Fin 4)) {d : Fin 4 → ℍ}
    (hd : ∀ i, normSq (d i) = 1) (X : Set (Fin 4 → ℍ)) :
    (reflClosure J (fcomb J f '' X)).map (MulAut.conj (pmapIso hf σ hd)).toMonoidHom =
      reflClosure J (fcomb J f '' (pmap σ d '' X)) := by
  rw [reflClosure_map_conj (pmapIso_comm hf σ hd), Set.image_image, Set.image_image]
  simp only [pmapIso_fcomb]

/-- If the reflections in the vectors of `B` lie in `H`, so do the reflections in all vectors
obtained from `B`. -/
theorem refl_mem_of_reflGen (hf : IsSpanningFrame J f) {B : Set (Fin 4 → ℍ)}
    (hBn : ∀ b ∈ B, ∑ i, normSq (b i) = 1) {H : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hB : ∀ b ∈ B, ∀ g : V ≃ₗᵢ[ℂ] V, (∀ v, g v = qrefl J (fcomb J f b) v) → g ∈ H)
    {w : Fin 4 → ℍ} (hw : ReflGen B w) :
    ∀ g : V ≃ₗᵢ[ℂ] V, (∀ v, g v = qrefl J (fcomb J f w) v) → g ∈ H := by
  have norm : ∀ {x}, ReflGen B x → ∑ i, normSq (x i) = 1 := fun hx =>
    (hx.mapsTo' (Y := ∅) fun b hb => ⟨hBn b hb, fun _ h => h.elim⟩).1
  induction hw with
  | base hb => exact hB _ hb
  | lsmul q hq _ ih =>
    intro g hg
    refine ih g fun v => ?_
    rw [hg, fcomb_lmul', qrefl_qsmul q hq]
  | @refl a c ha hc iha ihc =>
    intro g hg
    have na := norm_fcomb_of_sum hf.1 (norm ha)
    have nc := norm_fcomb_of_sum hf.1 (norm hc)
    have e : g = qreflIso J na * qreflIso J nc * qreflIso J na := by
      ext1 v
      rw [← fcomb_coords hf.2 v]
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, hg,
        qrefl_fcomb hf.1, crefl_crefl_conj (norm ha)]
    rw [e]
    exact H.mul_mem (H.mul_mem (iha _ (qreflIso_apply _)) (ihc _ (qreflIso_apply _)))
      (iha _ (qreflIso_apply _))

/-- `G_{S₁}` lies in a conjugate of `G_{S₂}`. -/
theorem sSet_le_s2Map (hf : IsSpanningFrame J f) :
    reflClosure J (fcomb J f '' sSet) ≤ reflClosure J (fcomb J f '' (s2Map '' s2Set)) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g ⟨_, ⟨w, hw, rfl⟩, hg⟩
  show g ∈ reflClosure J _
  refine refl_mem_of_reflGen hf (H := reflClosure J (fcomb J f '' (s2Map '' s2Set)))
    (fun b hb => sum_normSq_sBase (s1Base_subset_sBase hb))
    (fun b hb g hg => Subgroup.subset_closure ⟨_, ⟨b, s1Base_subset_s2Map hb, rfl⟩, hg⟩)
    (reflGen_s1Base hw) g hg

omit [FiniteDimensional ℂ V] in
/-- `G_{S₁}` maps the vectors with coordinates in `s1Z` to such vectors. -/
theorem sSet_mapsTo_s1Z (hf : IsSpanningFrame J f) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ reflClosure J (fcomb J f '' sSet)) :
    ∀ y ∈ s1Z, ∃ y' ∈ s1Z, g (fcomb J f y) = fcomb J f y' :=
  reflClosure_mapsTo hf.1 (fun _ hw => ((reflGen_s1Base hw).mapsTo' (Y := ∅) fun _ hb =>
      ⟨sum_normSq_sBase (s1Base_subset_sBase hb), fun _ h => h.elim⟩).1)
    (fun _ hw y hy => ((reflGen_s1Base hw).mapsTo' fun _ hb =>
      ⟨sum_normSq_sBase (s1Base_subset_sBase hb), fun _ hy =>
        crefl_mem_s1Z (s1Base_subset_s1Z hb) hy⟩).2 y hy) hg

end S1Groups

/-- The reflection in `(1, i, -1, -1)/2` carries a type vector of `S₁` to a vector with a
coordinate of norm `1/2`. -/
theorem crefl_s2Map_sType :
    normSq (crefl (s2Map (dv (qbasisS 1))) (sType 1) 2) = 1 / 2 := by
  have e : crefl (s2Map (dv (qbasisS 1))) (sType 1) 2 = ⟨-1/2, -1/2, 0, 0⟩ := by
    simp only [crefl, cinner, Fin.sum_univ_four, s2Map, pmap, s2Units, dv_eq_smul, qbasisS,
      sType]
    have h2 : (2 : ℍ) = ((2 : ℝ) : ℍ) := rfl
    rw [h2]
    ext <;> simp [qI, qJ, qK] <;> norm_num
  rw [e, normSq_def']; norm_num

section S1Sep

variable [FiniteDimensional ℂ V]

/-- In a fixed frame, `G_{S₁}` is a proper subgroup of the conjugate `H` of `G_{S₂}`. -/
theorem sSet_ne_s2Map {f : Fin 4 → V} (hf : IsSpanningFrame J f) :
    reflClosure J (fcomb J f '' sSet) ≠ reflClosure J (fcomb J f '' (s2Map '' s2Set)) := by
  intro h
  have hv : s2Map (dv (qbasisS 1)) ∈ s2Map '' s2Set :=
    ⟨_, dv_qbasisS_mem_s2Set (Or.inl rfl), rfl⟩
  have hn : ∑ i, normSq (s2Map (dv (qbasisS 1)) i) = 1 := by
    rw [s2Map, sum_normSq_pmap _ normSq_s2Units]
    exact sum_normSq_of_mem_s2Set (dv_qbasisS_mem_s2Set (Or.inl rfl))
  have hna := norm_fcomb_of_sum hf.1 hn
  have hr : qreflIso J hna ∈ reflClosure J (fcomb J f '' sSet) := by
    rw [h]; exact Subgroup.subset_closure ⟨_, ⟨_, hv, rfl⟩, qreflIso_apply _⟩
  obtain ⟨y, hy, e⟩ := sSet_mapsTo_s1Z hf hr (sType 1) (s1Base_subset_s1Z (Or.inr ⟨1, rfl⟩))
  rw [qreflIso_apply, qrefl_fcomb hf.1] at e
  exact normSq_ne_half_of_mem_s1Z (fcomb_injective hf.1 e ▸ hy) 2 crefl_s2Map_sType

theorem finite_s2Map {f : Fin 4 → V} (hf : IsSpanningFrame J f) :
    Finite (reflClosure J (fcomb J f '' (s2Map '' s2Set))) := by
  have : Finite (reflClosure J (fcomb J f '' s2Set)) := (models_high.2.1 f hf s2Set (by simp)).1.1
  rw [s2Map, ← reflClosure_pmap hf _ normSq_s2Units]
  have hfin : (((reflClosure J (fcomb J f '' s2Set)).map
      (MulAut.conj (pmapIso hf (Equiv.refl _) normSq_s2Units)).toMonoidHom :
        Subgroup (V ≃ₗᵢ[ℂ] V)) : Set (V ≃ₗᵢ[ℂ] V)).Finite := by
    rw [Subgroup.coe_map]; exact (Set.toFinite _).image _
  exact hfin.to_subtype

/-- **`S₁` is not conjugate to `S₂` or `S₃`.** -/
theorem sSet_not_conj {f f' : Fin 4 → V} (hf : IsSpanningFrame J f)
    (hf' : IsSpanningFrame J f') {w : V ≃ₗᵢ[ℂ] V} {X : Set (Fin 4 → ℍ)}
    (hX : X = s2Set ∨ X = s3Set) :
    (reflClosure J (fcomb J f '' sSet)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' X) ∧
    (reflClosure J (fcomb J f '' X)).map (MulAut.conj w).toMonoidHom ≠
      reflClosure J (fcomb J f' '' sSet) := by
  have key : ∀ {g g' : Fin 4 → V}, IsSpanningFrame J g → IsSpanningFrame J g' →
      ∀ {u : V ≃ₗᵢ[ℂ] V}, (reflClosure J (fcomb J g '' sSet)).map (MulAut.conj u).toMonoidHom =
        reflClosure J (fcomb J g' '' X) → False := by
    intro g g' hg hg' u hu
    have cS1 := card_eq_of_map_conj hu
    have cH := card_eq_of_map_conj (reflClosure_pmap hg (Equiv.refl _) normSq_s2Units s2Set)
    have c22 := card_eq_of_map_conj (reflClosure_frameIso hg hg' s2Set)
    have hle := sSet_le_s2Map hg
    have := finite_s2Map hg
    have c1 := Subgroup.card_le_of_le hle
    change _ = Nat.card (reflClosure J (fcomb J g '' (s2Map '' s2Set))) at cH
    rcases hX with rfl | rfl
    · exact sSet_ne_s2Map hg (Subgroup.eq_of_le_of_card_ge hle (by omega))
    · have : Finite (reflClosure J (fcomb J g' '' s3Set)) :=
        (models_high.2.1 g' hg' s3Set (by simp)).1.1
      have h23 : reflClosure J (fcomb J g' '' s2Set) ≤ reflClosure J (fcomb J g' '' s3Set) :=
        Subgroup.closure_mono (by
          rintro r ⟨a, ⟨x, hx, rfl⟩, hr⟩; exact ⟨_, ⟨x, s2Set_subset_s3Set hx, rfl⟩, hr⟩)
      have c23 := Subgroup.card_le_of_le h23
      exact reflClosure_s2Set_ne_s3Set hg'.1 (Subgroup.eq_of_le_of_card_ge h23 (by omega))
  refine ⟨fun h => key hf hf' h, fun h => key hf' hf (u := w⁻¹) ?_⟩
  rw [← h, map_conj_inv_map_conj]

end S1Sep

end SymplecticReflectionGroup
