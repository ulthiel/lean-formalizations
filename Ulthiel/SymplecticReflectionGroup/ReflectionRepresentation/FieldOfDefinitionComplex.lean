/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CharacterAlgebra
public import Ulthiel.RepresentationTheory.FieldOfDefinition
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Complex symplectic reflection groups over their character field

A symplectically irreducible symplectic reflection group `G` on `V` is *complex* if
`V = W ⊕ J W` for an invariant subspace `W`; for a suitable `W` it then acts on `W` as a unitary
reflection group. This file shows that `V` has a basis in which the elements of `G` and the
symplectic form have their matrix entries in any field `K` of real numbers which contains the traces
of the elements of `G` on `V`
(`SymplecticReflectionGroup.IsSymplecticReflectionGroup.exists_basis_of_isComplex`).

The traces of `G` on `W` need not lie in `K`, so the corresponding result for `G` on `W`
[LT, Theorem 1.39] gives the statement only after a restriction of scalars. The direct proof given
here is our own. Let `G ≠ 1`, and let `w ∈ W` be a unit root of `G`. If `⟪w, g w⟫` is real for all
`g ∈ G`, then the orbit of `w` contains a basis `B` of `W` whose `K`-span is invariant, and
`B ∪ J B` is the basis of `V`. Otherwise the linear forms `v ↦ ⟪w + J w, g v⟫` separate the points
of `V` and have values in `K` on the orbit of `w + J w`, so this orbit contains a basis of `V` whose
`K`-span is invariant. The symplectic form takes values in `K` on a suitable multiple of this basis.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion DefiniteQuaternionAlgebra
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ}

/-- An invariant subspace is invariant under the algebra spanned by `G`. -/
theorem apply_mem_of_mem_spanAlg {W : Submodule ℂ V} (hW : ∀ g ∈ G, W.map (linMap g) ≤ W)
    {x : End ℂ V} (hx : x ∈ spanAlg K G) {v : V} (hv : v ∈ W) : x v ∈ W := by
  induction hx using Algebra.adjoin_induction generalizing v with
  | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hW g hg ⟨v, hv, rfl⟩
  | algebraMap c => exact W.smul_mem _ hv
  | add x y _ _ hx hy => exact W.add_mem (hx hv) (hy hv)
  | mul x y _ _ hx hy => exact hx (hy hv)

/-- Let `W` be an invariant subspace with `J W = Wᗮ`. If the projection onto the quaternionic line
of `a` lies in the algebra spanned by `G`, then this line contains a unit vector of `W`. -/
theorem exists_root_mem [FiniteDimensional ℂ V] {W : Submodule ℂ V}
    (hW : ∀ g ∈ G, W.map (linMap g) ≤ W)
    (hL : J.mapSubmodule W = Wᗮ) {a : V} (ha : ‖a‖ = 1) (hf : qrankOne J a a ∈ spanAlg K G)
    (hfJ : ∀ v, J (qrankOne J a a v) = qrankOne J a a (J v)) :
    ∃ w ∈ W, ‖w‖ = 1 ∧ qrankOne J w w = qrankOne J a a := by
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ W, qrankOne J a a p ≠ 0 := by
    by_contra! h
    have haW : a ∈ W ⊔ J.mapSubmodule W := by
      rw [hL, Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp haW
    obtain ⟨q', hq', rfl⟩ := hq
    have h1 : qrankOne J a a a = a := by
      rw [qrankOne_apply, qinner_self, ha]; simp
    have h2 : qrankOne J a a (p + J q') = 0 := by
      rw [map_add, h p hp, ← hfJ, h q' hq', J.map_zero, add_zero]
    rw [show p + J q' = a from hpq, h1] at h2
    rw [h2, norm_zero] at ha
    exact zero_ne_one ha
  set c := J.qinner a p
  have hc : qrankOne J a a p = J.qsmul c a := qrankOne_apply a a p
  have hnc : ‖c‖ ≠ 0 := by
    intro h
    rw [hc, norm_eq_zero.mp h, zero_qsmul] at hp0
    exact hp0 rfl
  have hmem := apply_mem_of_mem_spanAlg hW hf hp
  rw [hc] at hmem
  have hw : ((‖c‖⁻¹ : ℝ) : ℂ) • J.qsmul c a = J.qsmul (((‖c‖⁻¹ : ℝ) : ℍ) * c) a := by
    rw [mul_qsmul, ← J.coe_qsmul]
    congr 1
  have hn : normSq (((‖c‖⁻¹ : ℝ) : ℍ) * c) = 1 := by
    rw [map_mul, normSq_coe, normSq_eq_norm_mul_self]
    field_simp
  refine ⟨_, hw ▸ W.smul_mem _ hmem, ?_, qrankOne_qsmul_self hn a⟩
  rw [norm_qsmul, ha, mul_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, pow_two,
    ← normSq_eq_norm_mul_self, hn]

/-- A basis whose `K`-span is invariant under `G` gives matrices over `K`. -/
theorem exists_basis_fin_of_map_mem_span {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    (hb : ∀ g ∈ G, ∀ i, g (b i) ∈ Submodule.span K (Set.range b))
    (hω : ∀ i j, J.symplecticForm (b i) (b j) ∈ K) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      (∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) ∧
      ∀ i j, J.symplecticForm (b i) (b j) ∈ K := by
  let e : ι ≃ Fin (finrank ℂ V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  have hr : Set.range (b.reindex e) = Set.range b := Basis.range_reindex b e
  refine ⟨b.reindex e, fun g hg i j => ?_, fun i j => ?_⟩
  · rw [LinearMap.toMatrix_apply]
    refine Representation.repr_mem_of_mem_span_subfield _ K ?_ i
    rw [hr, b.reindex_apply]
    exact hb g hg _
  · rw [b.reindex_apply, b.reindex_apply]; exact hω _ _

/-- **Complex symplectic reflection groups are defined over their character field.** Let `G` be a
symplectically irreducible symplectic reflection group on `V ≠ 0` which is complex, and let `K` be a
subfield of `ℂ` which consists of real numbers and contains the traces of the elements of `G`. Then
`V` has a basis in which every element of `G` and the symplectic form have their matrix entries in
`K`. -/
theorem IsSymplecticReflectionGroup.exists_basis_of_isComplex [FiniteDimensional ℂ V]
    (hG : IsSymplecticReflectionGroup J G) [Nontrivial V]
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hc : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hK : ∀ x ∈ K, x.im = 0)
    (htr : ∀ g ∈ G, LinearMap.trace ℂ V (linMap g) ∈ K) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      (∀ g ∈ G, ∀ i j, LinearMap.toMatrix b b (linMap g) i j ∈ K) ∧
      ∀ i j, J.symplecticForm (b i) (b j) ∈ K := by
  by_cases hrefl : ∃ r ∈ G, IsSymplecticReflection (linMap r)
  swap
  · -- The trivial group: `V` is a quaternionic line.
    have hG1 : ∀ g ∈ G, g = 1 := fun g hg => by
      rw [← hG.2.2, show {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun g hg => hrefl ⟨g, hg⟩, Subgroup.closure_empty] at hg
      exact Subgroup.mem_bot.mp hg
    obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    have hspan : Submodule.span ℂ (Set.range ![v, J v]) = ⊤ := by
      refine (hirr _ ?_ ?_).resolve_left fun h => hv0 ?_
      · intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          fin_cases i
          · exact Submodule.subset_span ⟨1, rfl⟩
          · change J (J v) ∈ _
            rw [J.map_map]
            exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        | zero => rw [J.map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [J.map_add]; exact add_mem hx hy
        | smul c x _ hx => rw [J.map_smul]; exact Submodule.smul_mem _ _ hx
      · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
        rw [hG1 g hg]; exact hx
      · have : v ∈ Submodule.span ℂ (Set.range ![v, J v]) := Submodule.subset_span ⟨0, rfl⟩
        rwa [h, Submodule.mem_bot] at this
    have hcard : Fintype.card (Fin 2) = finrank ℂ V := by
      have h1 := finrank_range_le_card (R := ℂ) ![v, J v]
      rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h1
      have h2 := J.finrank_eq
      have h3 : 0 < finrank ℂ V := finrank_pos
      rw [Fintype.card_fin]
      omega
    have hb := coe_basisOfTopLeSpanOfCardEqFinrank ![v, J v] hspan.ge hcard
    refine exists_basis_fin_of_map_mem_span
      (basisOfTopLeSpanOfCardEqFinrank ![v, J v] hspan.ge hcard) (fun g hg i => ?_) ?_
    · rw [hG1 g hg]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [hb]
      intro i j
      have h1 : ⟪J v, v⟫_ℂ = 0 := by rw [← inner_conj_symm, J.inner_self_map, map_zero]
      have h2 : ⟪v, J v⟫_ℂ = 0 := J.inner_self_map v
      have hJv : ‖J v‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.ofReal_inj]
        have h3 := J.inner_map_map v v
        rw [hvv, inner_self_eq_norm_sq_to_K] at h3
        simpa using h3
      fin_cases i <;> fin_cases j <;> simp [h1, h2, hv, hJv, K.zero_mem, K.one_mem]
  obtain ⟨r, hr, hs⟩ := hrefl
  have hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v) := fun x hx =>
    map_comm_of_mem_spanAlg hK hG.2.1 hx
  obtain ⟨W, hW, hL⟩ := exists_lagrangian (fun g hg => hG.2.1 g hg) hirr hc
  obtain ⟨a, ha, -, hfa⟩ := exists_qrankOne_mem_spanAlg hr (hG.2.1 r hr) hs
  obtain ⟨w, hwW, hw1, hwf⟩ := exists_root_mem hW hL ha (hfa K) (hxJ _ (hfa K))
  have hf : qrankOne J w w ∈ spanAlg K G := hwf ▸ hfa K
  have hWA : ∀ x ∈ spanAlg K G, ∀ v ∈ W, x v ∈ W := fun x hx v hv =>
    apply_mem_of_mem_spanAlg hW hx hv
  have hWJ : ∀ u ∈ W, ∀ v ∈ W, ⟪J u, v⟫_ℂ = 0 := fun u hu v hv => by
    have : J u ∈ Wᗮ := hL ▸ J.map_mem_mapSubmodule hu
    exact Submodule.inner_left_of_mem_orthogonal hv this
  have hWJ' : ∀ u ∈ W, ∀ v ∈ W, ⟪u, J v⟫_ℂ = 0 := fun u hu v hv => by
    rw [← inner_conj_symm, hWJ v hv u hu, map_zero]
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
  have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw1]; simp
  -- The values `⟪w, x w⟫`.
  have hmul : ∀ x ∈ spanAlg K G, ∀ v ∈ W, ⟪w, (x * qrankOne J w w) v⟫_ℂ =
      ⟪w, x w⟫_ℂ * ⟪w, v⟫_ℂ := fun x hx v hv => by
    have h1 : qrankOne J w w v = ⟪w, v⟫_ℂ • w := by
      rw [qrankOne_apply, qsmul_def, fst_qinner, snd_qinner, hWJ w hwW v hv, zero_smul, add_zero]
    rw [mul_apply_eq_comp, h1, map_smul, inner_smul_right, mul_comm]
  have hre : ∀ x ∈ spanAlg K G, ⟪w, x w⟫_ℂ + conj ⟪w, x w⟫_ℂ ∈ K := fun x hx => by
    have h1 := trace_mem_of_mem_spanAlg htr (mul_mem hx hf)
    rw [mul_qrankOne (hxJ x hx), trace_qrankOne] at h1
    rw [Complex.add_conj]
    exact h1
  -- The orbit of `w` and its image under `J` span `V`.
  set E := Submodule.span ℂ {v | ∃ g ∈ G, v = g w} with hE
  have hEW : E ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨g, hg, rfl⟩; exact hW g hg ⟨w, hwW, rfl⟩)
  have hEinv : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), E.map g ≤ E := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Submodule.map_span_le]
    rintro _ ⟨h, hh, rfl⟩
    exact Submodule.subset_span ⟨g * h, G.mul_mem hg hh, rfl⟩
  have hGJ : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), ∀ x, J (g x) = g (J x) := by
    rintro _ ⟨g, hg, rfl⟩; exact hG.2.1 g hg
  have hwE : w ∈ E := Submodule.subset_span ⟨1, G.one_mem, rfl⟩
  have hsup : E ⊔ J.mapSubmodule E = ⊤ := by
    refine (hirr _ (J.isStable_sup E) fun g hg => ?_).resolve_left fun h => hw0 ?_
    · rw [Submodule.map_sup]
      exact sup_le_sup (hEinv g hg) (map_mapSubmodule_le hGJ hEinv g hg)
    · have : w ∈ E ⊔ J.mapSubmodule E := Submodule.mem_sup_left hwE
      rwa [h, Submodule.mem_bot] at this
  -- A vector of `W` with `⟪w, g p⟫ = 0` for all `g` is zero.
  have hzero : ∀ p ∈ W, (∀ g ∈ G, ⟪w, g p⟫_ℂ = 0) → p = 0 := by
    intro p hp h
    have h1 : ∀ v ∈ E, ⟪v, p⟫_ℂ = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g, hg, rfl⟩ := hv
        have h2 := h g⁻¹ (G.inv_mem hg)
        rw [← g.inner_map_map] at h2
        rw [← h2]
        congr 1
        exact (g.apply_symm_apply p).symm
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have h2 : p ∈ E ⊔ J.mapSubmodule E := hsup ▸ Submodule.mem_top
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.mp h2
    have h3 : ⟪u + J v, p⟫_ℂ = 0 := by
      rw [inner_add_left, h1 u hu, hWJ v (hEW hv) p hp, add_zero]
    rw [show u + J v = p from huv] at h3
    exact inner_self_eq_zero.mp h3
  let ρ : Representation ℂ G V := linMapHom.comp G.subtype
  have hρ : ∀ (g : G) v, ρ g v = g.1 v := fun _ _ => rfl
  have hrange : ∀ v : V, Set.range (fun g : G => ρ g v) = {u | ∃ g ∈ G, u = g v} := fun v => by
    ext u
    exact ⟨fun ⟨g, hg⟩ => ⟨g.1, g.2, hg.symm⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h.symm⟩⟩
  have hωG : ∀ (g h : G) (u v : V), J.symplecticForm (ρ g u) (ρ h v) =
      J.symplecticForm u (ρ (g⁻¹ * h) v) := fun g h u v => by
    rw [← hG.symplecticForm_map_map g.2 u]
    congr 1
    exact (g.1.apply_symm_apply (h.1 v)).symm
  by_cases hreal : ∀ x ∈ spanAlg K G, (⟪w, x w⟫_ℂ).im = 0
  · -- All values are real: the orbit of `w` spans a `K`-form of `E`, and `J` maps it to one of
    -- `J E`.
    have hzK : ∀ x ∈ spanAlg K G, ⟪w, x w⟫_ℂ ∈ K := fun x hx => by
      have h1 := hre x hx
      rw [Complex.conj_eq_iff_im.mpr (hreal x hx), ← two_mul] at h1
      have h2 := K.mul_mem (K.inv_mem (natCast_mem K 2)) h1
      rwa [Nat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero] at h2
    obtain ⟨B, hBorb, hBli, hBspan, hB⟩ :=
      Representation.exists_linearIndependent_orbit_map_mem_span_subfield (ρ := ρ) K (a := w)
        (ψ := (innerSL ℂ w).toLinearMap) (fun g => hzK _ (linMap_mem_spanAlg g.2))
        (fun p hp h => hzero p (hEW (by rwa [hrange] at hp)) fun g hg => h ⟨g, hg⟩)
    rw [hrange, ← hE] at hBspan
    have hBfin : Finite B := hBli.finite
    have : Fintype B := Fintype.ofFinite B
    have hBE : ∀ v ∈ B, v ∈ E := fun v hv => hBspan ▸ Submodule.subset_span hv
    have hBval : ∀ u ∈ B, ∀ v ∈ B, ⟪u, v⟫_ℂ ∈ K := fun u hu v hv => by
      obtain ⟨g, rfl⟩ := hBorb hu
      obtain ⟨h, rfl⟩ := hBorb hv
      have h1 : ⟪ρ g w, ρ h w⟫_ℂ = ⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ := by
        rw [hρ, hρ, ← g.1.inner_map_map w]
        congr 1
        exact (g.1.apply_symm_apply (h.1 w)).symm
      rw [h1]
      exact hzK _ (linMap_mem_spanAlg (g⁻¹ * h).2)
    let v : B ⊕ B → V := Sum.elim (fun u => (u : V)) fun u => J (u : V)
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      have hl : E ≤ Submodule.span ℂ (Set.range v) := by
        rw [← hBspan]
        exact Submodule.span_mono fun u hu => ⟨Sum.inl ⟨u, hu⟩, rfl⟩
      rw [← hsup]
      refine sup_le hl ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← hBspan] at hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨Sum.inr ⟨u, hu⟩, rfl⟩
      | zero => rw [J.map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [J.map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [J.map_smul]; exact Submodule.smul_mem _ _ hx
    have hcard : Fintype.card (B ⊕ B) = finrank ℂ V := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq E (J.mapSubmodule E)
      have h2 : E ⊓ J.mapSubmodule E = ⊥ := by
        rw [eq_bot_iff, ← Submodule.inf_orthogonal_eq_bot W, ← hL]
        exact inf_le_inf hEW (J.mapSubmodule_mono hEW)
      have h3 : finrank ℂ E = Fintype.card B := by
        rw [← hBspan, finrank_span_set_eq_card hBli, Set.toFinset_card]
      rw [hsup, h2, finrank_top, finrank_bot, J.finrank_mapSubmodule, h3] at h1
      rw [Fintype.card_sum]
      omega
    have hv : ⇑(basisOfTopLeSpanOfCardEqFinrank v hspan hcard) = v :=
      coe_basisOfTopLeSpanOfCardEqFinrank v hspan hcard
    refine exists_basis_fin_of_map_mem_span (basisOfTopLeSpanOfCardEqFinrank v hspan hcard) ?_ ?_
    · rw [hv]
      rintro g hg (u | u)
      · have h1 : B ⊆ Set.range v := fun t ht => ⟨Sum.inl ⟨t, ht⟩, rfl⟩
        exact Submodule.span_mono h1 (hB ⟨g, hg⟩ u u.2)
      · change g (J u) ∈ _
        rw [← hG.2.1 g hg]
        have h1 : g (u : V) ∈ Submodule.span K B := hB ⟨g, hg⟩ u u.2
        generalize g (u : V) = t at h1 ⊢
        induction h1 using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span ⟨Sum.inr ⟨u, hu⟩, rfl⟩
        | zero => rw [J.map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [J.map_add]; exact add_mem hx hy
        | smul c x _ hx =>
          have h2 : J (c • x) = c • J x := by
            change J ((c : ℂ) • x) = (c : ℂ) • J x
            rw [J.map_smul, Complex.conj_eq_iff_im.mpr (hK _ c.2)]
          rw [h2]; exact Submodule.smul_mem _ _ hx
    · rw [hv]
      rintro (u | u) (u' | u')
      · change ⟪J u, (u' : V)⟫_ℂ ∈ K
        rw [hWJ _ (hEW (hBE u u.2)) _ (hEW (hBE u' u'.2))]; exact K.zero_mem
      · change ⟪J u, J u'⟫_ℂ ∈ K
        rw [J.inner_map_map]; exact hBval _ u'.2 _ u.2
      · change ⟪J (J u), (u' : V)⟫_ℂ ∈ K
        rw [J.map_map, inner_neg_left]; exact K.neg_mem (hBval _ u.2 _ u'.2)
      · change ⟪J (J u), J u'⟫_ℂ ∈ K
        rw [J.map_map, inner_neg_left, hWJ' _ (hEW (hBE u u.2)) _ (hEW (hBE u' u'.2)), neg_zero]
        exact K.zero_mem
  · -- Some value is not real: the orbit of a multiple of `w + J w` spans a `K`-form of `V`.
    push Not at hreal
    obtain ⟨x₀, hx₀, him⟩ := hreal
    set z₀ := ⟪w, x₀ w⟫_ℂ with hz₀
    set δ := z₀ - conj z₀ with hδ
    have hδ0 : δ ≠ 0 := by
      rw [hδ, Complex.sub_conj]
      simpa using him
    have hdiff : ∀ x ∈ spanAlg K G, ∀ y ∈ spanAlg K G, (⟪w, x w⟫_ℂ - conj ⟪w, x w⟫_ℂ) *
        (⟪w, y w⟫_ℂ - conj ⟪w, y w⟫_ℂ) ∈ K := fun x hx y hy => by
      obtain ⟨y', hy', hyy'⟩ := exists_adjoint_mem_spanAlg hK hy
      have h1 : ⟪w, y' w⟫_ℂ = conj ⟪w, y w⟫_ℂ := by rw [← hyy', inner_conj_symm]
      have h2 := hre _ (mul_mem (mul_mem hx hf) hy)
      have h3 := hre _ (mul_mem (mul_mem hx hf) hy')
      rw [mul_apply_eq_comp, hmul x hx _ (hWA y hy w hwW)] at h2
      rw [mul_apply_eq_comp, hmul x hx _ (hWA y' hy' w hwW), h1] at h3
      have h4 := K.sub_mem h2 h3
      convert h4 using 1
      simp only [map_mul, Complex.conj_conj]
      ring
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = δ⁻¹ := IsAlgClosed.exists_pow_nat_eq _ two_pos
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hc
      exact inv_ne_zero hδ0 hc.symm
    set u := w + J w with hu
    have huv : ∀ x ∈ spanAlg K G, ∀ p ∈ W, ∀ q ∈ W, ⟪u, x (p + J q)⟫_ℂ =
        ⟪w, x p⟫_ℂ + conj ⟪w, x q⟫_ℂ := fun x hx p hp q hq => by
      rw [map_add, ← hxJ x hx, hu, inner_add_left, inner_add_right, inner_add_right,
        hWJ' w hwW _ (hWA x hx q hq), hWJ w hwW _ (hWA x hx p hp), J.inner_map_map,
        inner_conj_symm]
      ring
    have hsupW : ∀ v : V, ∃ p ∈ W, ∃ q ∈ W, v = p + J q := fun v => by
      have h1 : v ∈ E ⊔ J.mapSubmodule E := hsup ▸ Submodule.mem_top
      obtain ⟨p, hp, _, ⟨q, hq, rfl⟩, h⟩ := Submodule.mem_sup.mp h1
      exact ⟨p, hEW hp, q, hEW hq, h.symm⟩
    -- The forms `v ↦ ⟪u, g v⟫` separate points.
    have hker : ∀ v, (∀ g ∈ G, ⟪u, g v⟫_ℂ = 0) → v = 0 := by
      intro v hv
      obtain ⟨p, hp, q, hq, rfl⟩ := hsupW v
      have h1 : ∀ x ∈ spanAlg K G, ⟪u, x (p + J q)⟫_ℂ = 0 := by
        intro x hx
        rw [← Subalgebra.mem_toSubmodule, toSubmodule_spanAlg] at hx
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hv g hg
        | zero => exact inner_zero_right _
        | add x y _ _ hx hy => rw [LinearMap.add_apply, inner_add_right, hx, hy, add_zero]
        | smul c x _ hx =>
          change ⟪u, (c : ℂ) • x (p + J q)⟫_ℂ = 0
          rw [inner_smul_right, hx, mul_zero]
      have h2 : ∀ y ∈ spanAlg K G, ⟪w, y p⟫_ℂ = 0 ∧ ⟪w, y q⟫_ℂ = 0 := fun y hy => by
        have h3 := h1 y hy
        have h4 := h1 _ (mul_mem (mul_mem hx₀ hf) hy)
        rw [huv y hy p hp q hq] at h3
        rw [huv _ (mul_mem (mul_mem hx₀ hf) hy) p hp q hq, mul_apply_eq_comp (x₀ * _),
          mul_apply_eq_comp (x₀ * _), hmul x₀ hx₀ _ (hWA y hy p hp), hmul x₀ hx₀ _ (hWA y hy q hq),
          map_mul] at h4
        have h5 : δ * ⟪w, y p⟫_ℂ = 0 := by
          rw [hδ]; linear_combination h4 - conj z₀ * h3
        have h6 := (mul_eq_zero.mp h5).resolve_left hδ0
        rw [h6, zero_add] at h3
        exact ⟨h6, (map_eq_zero _).mp h3⟩
      rw [hzero p hp fun g hg => (h2 _ (linMap_mem_spanAlg hg)).1,
        hzero q hq fun g hg => (h2 _ (linMap_mem_spanAlg hg)).2, J.map_zero, add_zero]
    have hval : ∀ g : G, ⟪u, ρ g u⟫_ℂ ∈ K := fun g => by
      have h1 := huv _ (linMap_mem_spanAlg g.2) w hwW w hwW
      rw [← hu] at h1
      change ⟪u, linMap g.1 u⟫_ℂ ∈ K
      rw [h1]; exact hre _ (linMap_mem_spanAlg g.2)
    obtain ⟨B, hBorb, hBli, hBspan, hB⟩ :=
      Representation.exists_linearIndependent_orbit_map_mem_span_subfield (ρ := ρ) K (a := c • u)
        (ψ := c⁻¹ • (innerSL ℂ u).toLinearMap) (fun g => by
          change c⁻¹ * ⟪u, ρ g (c • u)⟫_ℂ ∈ K
          rw [map_smul, inner_smul_right, inv_mul_cancel_left₀ hc0]; exact hval g)
        (fun p _ h => hker p fun g hg =>
          (mul_eq_zero.mp (h ⟨g, hg⟩ : c⁻¹ * ⟪u, g p⟫_ℂ = 0)).resolve_left (inv_ne_zero hc0))
    have hBtop : Submodule.span ℂ B = ⊤ := by
      rw [hBspan, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro v hv
      refine hker v fun g hg => ?_
      have h1 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (⟨g, hg⟩ : G)⁻¹)) hv
      rw [map_smul, inner_smul_left, mul_eq_zero, or_iff_right ((map_ne_zero _).mpr hc0), hρ,
        ← g.inner_map_map] at h1
      rw [← h1]
      congr 1
      exact (g.apply_symm_apply u).symm
    have hBfin : Finite B := hBli.finite
    have : Fintype B := Fintype.ofFinite B
    let b : Basis B ℂ V := Basis.mk hBli (by rw [Subtype.range_coe, hBtop])
    have hb : ∀ i, b i = i := fun i => Basis.mk_apply _ _ i
    have hbr : Set.range b = B := by rw [Basis.coe_mk, Subtype.range_coe]
    refine exists_basis_fin_of_map_mem_span b (fun g hg i => ?_) fun i j => ?_
    · rw [hbr, hb]; exact hB ⟨g, hg⟩ i i.2
    · rw [hb, hb]
      obtain ⟨g, hgi⟩ := hBorb i.2
      obtain ⟨h, hhj⟩ := hBorb j.2
      rw [← hgi, ← hhj]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hωG, J.symplecticForm_apply]
      have hx := linMap_mem_spanAlg (K := K) (g⁻¹ * h : G).2
      have h1 : ⟪J u, ρ (g⁻¹ * h) u⟫_ℂ = -(⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ -
          conj ⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ) := by
        change ⟪J u, linMap (g⁻¹ * h : G).1 u⟫_ℂ = _
        have hx' := hWA _ hx w hwW
        have hxw : linMap (g⁻¹ * h : G).1 (J w) = J (linMap (g⁻¹ * h : G).1 w) := (hxJ _ hx w).symm
        rw [hu, J.map_add, map_add, hxw, J.map_map, inner_add_left, inner_add_right,
          inner_add_right, inner_neg_left, inner_neg_left, hWJ w hwW _ hx', hWJ' w hwW _ hx',
          J.inner_map_map, inner_conj_symm]
        ring
      rw [h1]
      have h2 := K.mul_mem (hdiff _ hx x₀ hx₀) (K.inv_mem (hdiff x₀ hx₀ x₀ hx₀))
      rw [← hz₀, ← hδ] at h2
      have h3 := K.neg_mem h2
      convert h3 using 1
      have h4 : c * (c * (-(⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ -
          conj ⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ))) = c ^ 2 * (-(⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ -
          conj ⟪w, linMap (g⁻¹ * h : G).1 w⟫_ℂ)) := by ring
      rw [h4, hc]
      field_simp

end SymplecticReflectionGroup
