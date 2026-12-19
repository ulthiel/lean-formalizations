/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyComplex
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyRankTwoComplete
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyE
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyPrimitive
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyRankOne
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyMonomial
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyFour

/-!
# Groups of the same type are conjugate

The groups of Cohen's classification [Coh80] are defined with respect to a frame (or a Lagrangian
subspace with a basis). This file shows that the choice does not matter: two groups of the same
type are conjugate by a unitary transformation commuting with `J`. This is one direction of the
conjugacy criterion of the classification (`SymplecticReflectionGroup.cohen_classification`). The
arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem comm_inv_of_comm {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x)) (x : V) :
    J (w⁻¹ x) = w⁻¹ (J x) := by
  apply w.injective
  rw [← hwJ]
  change J (w (w.symm x)) = w (w.symm (J x))
  rw [w.apply_symm_apply, w.apply_symm_apply]

/-! ### Monomial groups -/

section Monomial

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem monomialGroup_comp_le (e : ι → V) (σ : ι' ≃ ι) (K H : Subgroup ℍˣ) :
    monomialGroup J (e ∘ σ) K H ≤ monomialGroup J e K H := by
  rintro g ⟨hgJ, π, d, hd, hg⟩
  refine ⟨hgJ, σ.permCongr π, fun i => d (σ.symm i), ?_, fun i => ?_⟩
  · rwa [Equiv.prod_comp σ.symm (fun i' => Group.Abelianization.of (d i'))]
  · have := hg (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this, Equiv.permCongr_apply]

/-- Reindexing the frame does not change `G_n(K, H)`. -/
theorem monomialGroup_comp_equiv (e : ι → V) (σ : ι' ≃ ι) (K H : Subgroup ℍˣ) :
    monomialGroup J (e ∘ σ) K H = monomialGroup J e K H := by
  refine le_antisymm (monomialGroup_comp_le e σ K H) ?_
  have := monomialGroup_comp_le (J := J) (e ∘ σ) σ.symm K H
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

theorem map_conj_monomialGroup_le {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x)) (e : ι → V)
    (K H : Subgroup ℍˣ) :
    (monomialGroup J e K H).map (MulAut.conj w).toMonoidHom ≤
      monomialGroup J (fun i => w (e i)) K H := by
  rintro _ ⟨g, ⟨hgJ, π, d, hd, hg⟩, rfl⟩
  refine ⟨fun x => ?_, π, d, hd, fun i => ?_⟩
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
    rw [hwJ, hgJ, comm_inv_of_comm hwJ]
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
    rw [show w⁻¹ (w (e i)) = e i from w.symm_apply_apply _, hg, J.map_qsmul w hwJ]

/-- Conjugation by a unitary transformation commuting with `J` moves the frame. -/
theorem map_conj_monomialGroup' {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x)) (e : ι → V)
    (K H : Subgroup ℍˣ) :
    (monomialGroup J e K H).map (MulAut.conj w).toMonoidHom =
      monomialGroup J (fun i => w (e i)) K H := by
  refine le_antisymm (map_conj_monomialGroup_le hwJ e K H) fun g hg => ?_
  have h := map_conj_monomialGroup_le (comm_inv_of_comm hwJ) (fun i => w (e i)) K H
    ⟨g, hg, rfl⟩
  simp only [show ∀ i, w⁻¹ (w (e i)) = e i from fun i => w.symm_apply_apply _] at h
  refine ⟨_, h, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

theorem monomialGroup_le_qsmul (e : ι → V) (K H : Subgroup ℍˣ) (r : ℍˣ) :
    monomialGroup J e K H ≤ monomialGroup J (fun i => J.qsmul (r : ℍ) (e i))
      (K.map (MulAut.conj r).toMonoidHom) (H.map (MulAut.conj r).toMonoidHom) := by
  rintro g ⟨hgJ, π, d, hd, hg⟩
  set φ := (MulAut.conj r).toMonoidHom.subgroupMap K
  refine ⟨hgJ, π, fun i => φ (d i), ?_, fun i => ?_⟩
  · have hmap : (∏ i, Group.Abelianization.of (φ (d i))) =
        Group.Abelianization.map φ (∏ i, Group.Abelianization.of (d i)) := by
      rw [map_prod]; simp only [Group.Abelianization.map_of]
    show (∏ i, Group.Abelianization.of (φ (d i))) ∈ _
    rw [hmap]
    obtain ⟨⟨h, hhK⟩, hhH, hx⟩ := hd
    rw [← hx, Group.Abelianization.map_of]
    refine ⟨⟨_, ⟨h, hhK, rfl⟩⟩, ⟨h, Subgroup.mem_subgroupOf.mp hhH, rfl⟩, rfl⟩
  · rw [J.map_qsmul g hgJ, hg, ← J.mul_qsmul, ← J.mul_qsmul]
    congr 1
    simp only [φ, MonoidHom.subgroupMap_apply_coe, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero r), mul_one]

/-- Multiplying the frame by a unit quaternion conjugates `K` and `H`. -/
theorem monomialGroup_qsmul (e : ι → V) (K H : Subgroup ℍˣ) (r : ℍˣ) :
    monomialGroup J (fun i => J.qsmul (r : ℍ) (e i))
      (K.map (MulAut.conj r).toMonoidHom) (H.map (MulAut.conj r).toMonoidHom) =
      monomialGroup J e K H := by
  refine le_antisymm ?_ (monomialGroup_le_qsmul e K H r)
  have h := monomialGroup_le_qsmul (J := J) (fun i => J.qsmul (r : ℍ) (e i))
    (K.map (MulAut.conj r).toMonoidHom) (H.map (MulAut.conj r).toMonoidHom) r⁻¹
  simp only [map_conj_map_conj, inv_mul_cancel, map_conj_one, ← J.mul_qsmul, Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (Units.ne_zero r), J.one_qsmul] at h
  exact h

end Monomial

/-- A conjugation given elementwise. -/
theorem map_wconj_eq_of_iff {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (h : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) : G.map (MulAut.conj w).toMonoidHom = G' := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩; exact (h k).mpr hk
  · intro hg
    refine ⟨w⁻¹ * g * w, (h _).mp ?_, ?_⟩
    · convert hg using 1; group
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group

/-- Conjugation by `r` and by `r / ‖r‖` agree. -/
theorem exists_conj_eq_norm_one (r : ℍˣ) :
    ∃ r' : ℍˣ, ‖(r' : ℍ)‖ = 1 ∧ (MulAut.conj r').toMonoidHom = (MulAut.conj r).toMonoidHom := by
  have hr : ‖(r : ℍ)‖ ≠ 0 := norm_ne_zero_iff.mpr r.ne_zero
  set c : ℝ := ‖(r : ℍ)‖⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hr
  have hc : (c : ℍ) ≠ 0 := fun h => hc0 (Quaternion.coe_injective (by rw [h]; rfl))
  refine ⟨Units.mk0 _ (mul_ne_zero hc r.ne_zero), ?_, ?_⟩
  · rw [Units.val_mk0, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr r.ne_zero)), inv_mul_cancel₀ hr]
  · refine MonoidHom.ext fun x => Units.ext ?_
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, Units.val_mk0,
      Units.val_inv_eq_inv_val]
    have hcomm' : ∀ q : ℍ, (c : ℍ)⁻¹ * q = q * (c : ℍ)⁻¹ := fun q => by
      rw [← Quaternion.coe_inv]; exact Quaternion.coe_commutes _ q
    rw [mul_inv_rev, show (c : ℍ) * r * x * ((r : ℍ)⁻¹ * (c : ℍ)⁻¹) =
        (c : ℍ) * ((r * x * (r : ℍ)⁻¹) * (c : ℍ)⁻¹) by simp only [mul_assoc],
      ← hcomm', ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-! ### The types -/

/-- `G` is the monomial group `G_n(K, H)` with respect to a frame of `n` vectors. -/
def IsMonomialOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (n : ℕ)
    (K H : Subgroup ℍˣ) : Prop :=
  ∃ e : Fin n → V, J.IsFrame e ∧ G = monomialGroup J e K H

/-- **Monomial groups with conjugate `(K, H)` are conjugate.** -/
theorem IsMonomialOf.exists_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {n : ℕ} {K H K' H' : Subgroup ℍˣ}
    (hG : IsMonomialOf J G n K H) (hG' : IsMonomialOf J G' n K' H') {r : ℍˣ}
    (hK : K.map (MulAut.conj r).toMonoidHom = K') (hH : H.map (MulAut.conj r).toMonoidHom = H') :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  obtain ⟨e, he, rfl⟩ := hG
  obtain ⟨e', he', rfl⟩ := hG'
  obtain ⟨r₁, hr₁, hconj⟩ := exists_conj_eq_norm_one r
  rw [← hconj] at hK hH
  have hinv : ‖((r₁⁻¹ : ℍˣ) : ℍ)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hr₁, inv_one]
  set x : Fin n → V := fun i => J.qsmul ((r₁⁻¹ : ℍˣ) : ℍ) (e' i)
  have hx : J.IsFrame x := by
    have := he'.qsmul_perm 1 (d := fun _ => ((r₁⁻¹ : ℍˣ) : ℍ)) fun _ => hinv
    simpa only [Equiv.Perm.one_apply] using this
  have hxe : (fun i => J.qsmul (r₁ : ℍ) (x i)) = e' := funext fun i => by
    simp only [x, ← J.mul_qsmul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero r₁),
      J.one_qsmul]
  refine ⟨he.map hx, he.map_comm hx, ?_⟩
  rw [map_conj_monomialGroup' (he.map_comm hx), ← hK, ← hH, ← hxe, monomialGroup_qsmul]
  simp only [he.map_apply hx]

/-- `G` is the group `G(B)` of pairs `B` with respect to a frame `e₁, e₂`. -/
def IsPairOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (B : Subgroup (ℍˣ × ℍˣ)) :
    Prop :=
  ∃ e₁ e₂ : V, J.IsFrame ![e₁, e₂] ∧ ∃ hB : ∀ p ∈ B, p.swap ∈ B, G = pairGroup J e₁ e₂ B hB

/-- **Groups of the same pairs are conjugate.** -/
theorem IsPairOf.exists_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {B : Subgroup (ℍˣ × ℍˣ)}
    (hG : IsPairOf J G B) (hG' : IsPairOf J G' B) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  obtain ⟨e₁, e₂, he, hB, rfl⟩ := hG
  obtain ⟨f₁, f₂, hf, hB', rfl⟩ := hG'
  refine ⟨he.map hf, he.map_comm hf, map_wconj_eq_of_iff fun g => ?_⟩
  rw [pairGroup_congr (hA := hB') (hA' := hB) rfl]
  exact mem_pairGroup_conj_iff hB (he.map_comm hf) (by simpa using he.map_apply hf 0)
    (by simpa using he.map_apply hf 1) g

/-- `G` is the group `quatGroup J u K` of a unit vector `u`. -/
def IsQuatOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (K : Subgroup ℍˣ) : Prop :=
  ∃ u : V, ‖u‖ = 1 ∧ G = quatGroup J u K

/-! ### The primitive groups -/

section Primitive

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- **Change of frame for `O₃`.** -/
theorem o3Model_map_conj {a f a' f' : V} (h : OrderThree.IsQFrame J a f)
    (h' : OrderThree.IsQFrame J a' f') (hV : finrank ℂ V = 4) {u : V ≃ₗᵢ[ℂ] V}
    (huJ : ∀ x, J (u x) = u (J x)) (hua : u a = a') (huf : u f = f') :
    (OrderThree.o3Model h hV OrderThree.dot_a5Vec).map (MulAut.conj u).toMonoidHom =
      OrderThree.o3Model h' hV OrderThree.dot_a5Vec := by
  have key : ∀ k : V ≃ₗᵢ[ℂ] V, OrderThree.qmat J a' f' ⇑(u * k * u⁻¹) =
      OrderThree.qmat J a f k := fun k => by
    rw [← OrderThree.qmat_conj huJ hua huf]
    congr 1; funext x; simp
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, ⟨hk, hkT⟩, rfl⟩
    refine ⟨fun x => ?_, by rw [key]; exact hkT⟩
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [huJ, hk, comm_inv_of_comm huJ]
  · rintro ⟨hg, hgT⟩
    refine ⟨u⁻¹ * g * u, ⟨fun x => ?_, ?_⟩, by group⟩
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [comm_inv_of_comm huJ, hg, huJ]
    · rw [← key]; convert hgT using 3; group

/-- **Primitive groups of the same type are conjugate.** -/
theorem IsCohenPrimitiveOf.exists_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : CohenPrimType}
    (hG : IsCohenPrimitiveOf J G t) (hG' : IsCohenPrimitiveOf J G' t) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  have hrefl : ∀ {k : ℕ} {f f' : Fin k → V} (hf : IsSpanningFrame J f)
      (hf' : IsSpanningFrame J f') (X : Set (Fin k → ℍ)),
      ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧
        (reflClosure J (fcomb J f '' X)).map (MulAut.conj w).toMonoidHom =
          reflClosure J (fcomb J f' '' X) := fun hf hf' X => by
    refine ⟨frameIso hf hf', frameIso_comm hf hf', ?_⟩
    rw [reflClosure_map_conj (frameIso_comm hf hf'), Set.image_image]
    simp only [frameIso_fcomb]
  cases t with
  | four i =>
    obtain ⟨hV, a, f, h, rfl⟩ := hG
    obtain ⟨-, a', f', h', rfl⟩ := hG'
    obtain ⟨u, huJ, hu, hua, huf⟩ := h.exists_crd_iso h' hV
    refine ⟨u, huJ, ?_⟩
    fin_cases i
    · exact OrderThree.wGroup_map_conj huJ hu _
    · exact OrderThree.wGroup_map_conj huJ hu _
    · exact o3Model_map_conj h h' hV huJ hua huf
    · exact OrderThree.pModel_map_conj h h' hV huJ hua huf _
    · exact OrderThree.pModel_map_conj h h' hV huJ hua huf _
    · exact OrderThree.pModel_map_conj h h' hV huJ hua huf _
  | six i =>
    obtain ⟨f, hf, rfl⟩ := hG
    obtain ⟨f', hf', rfl⟩ := hG'
    exact hrefl hf hf' _
  | eight i =>
    obtain ⟨f, hf, rfl⟩ := hG
    obtain ⟨f', hf', rfl⟩ := hG'
    exact hrefl hf hf' _
  | ten =>
    obtain ⟨f, hf, rfl⟩ := hG
    obtain ⟨f', hf', rfl⟩ := hG'
    exact hrefl hf hf' _

end Primitive

/-! ### Transport of Cohen's groups `H` -/

section HTransport

open ComplexReflectionGroup

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (σ : E ≃ₗᵢ[ℂ] F) (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) {e₁ e₂ : E}
  (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℂ = 0)

/-- The vertex lines move with the frame. -/
noncomputable def vtxEquiv : vtxLines 4 e₁ e₂ ≃ vtxLines 4 (σ e₁) (σ e₂) where
  toFun ℓ := ⟨mapS σ ℓ.1, by
    obtain ⟨i, hi, hℓ⟩ := ℓ.2
    refine ⟨i, hi, ?_⟩
    rw [hℓ, mapS_span_singleton]
    congr 1
    rw [vtx_four, vtx_four]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [vO]⟩
  invFun ℓ := ⟨mapS σ.symm ℓ.1, by
    obtain ⟨i, hi, hℓ⟩ := ℓ.2
    refine ⟨i, hi, ?_⟩
    rw [hℓ, mapS_span_singleton]
    congr 1
    rw [vtx_four, vtx_four]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [vO]⟩
  left_inv ℓ := Subtype.ext (mapS_symm σ ℓ.1)
  right_inv ℓ := Subtype.ext (mapS_symm' σ ℓ.1)

include hE hF he₁ he₂ h₁₂ in
theorem octSign_semiConj {x : E ≃ₗᵢ[ℂ] E} (hx : x ∈ modelGroup e₁ e₂ 4) :
    octSign (σ e₁) (σ e₂) (semiConj σ x) = octSign e₁ e₂ x := by
  classical
  have he₁' : ‖σ e₁‖ = 1 := by rw [σ.norm_map, he₁]
  have he₂' : ‖σ e₂‖ = 1 := by rw [σ.norm_map, he₂]
  have h₁₂' : ⟪σ e₁, σ e₂⟫_ℂ = 0 := by rw [σ.inner_map_map, h₁₂]
  have hx' : semiConj σ x ∈ modelGroup (σ e₁) (σ e₂) 4 := by
    rw [← map_semiConj_modelGroup σ (Or.inl rfl) he₁ he₂ h₁₂]; exact ⟨x, hx, rfl⟩
  rw [octSign_eq hE he₁ he₂ h₁₂ hx, octSign_eq hF he₁' he₂' h₁₂' hx']
  have key : linePerm _ _ (modelGroup_four_mapsTo hF he₁' he₂' h₁₂') ⟨semiConj σ x, hx'⟩ =
      (vtxEquiv σ).permCongr (linePerm _ _ (modelGroup_four_mapsTo hE he₁ he₂ h₁₂) ⟨x, hx⟩) := by
    refine Equiv.ext fun ℓ => Subtype.ext ?_
    rw [Equiv.permCongr_apply]
    change ℓ.1.map (linMap (semiConj σ x)) = mapS σ ((mapS σ.symm ℓ.1).map (linMap x))
    rw [← map_linMap_semiConj σ x, mapS_symm']
  rw [key]
  let _ : Fintype (vtxLines 4 e₁ e₂) := (vtxSet_finite _ _).fintype
  let _ : Fintype (vtxLines 4 (σ e₁) (σ e₂)) := (vtxSet_finite _ _).fintype
  convert Equiv.Perm.sign_permCongr (vtxEquiv σ) _ using 2 <;> congr 1

include hE hF he₁ he₂ h₁₂ in
/-- **Transport of Cohen's group `H`** along a unitary isomorphism. -/
theorem map_semiConj_cohenH {t n : ℕ} {tw : Bool} (htw : tw = true → t = 4) :
    (cohenH e₁ e₂ t n tw).map (semiConj σ).toMonoidHom = cohenH (σ e₁) (σ e₂) t n tw := by
  rw [cohenH, MonoidHom.map_closure, cohenH]
  congr 1
  refine image_semiConj σ fun g => ?_
  have hmem : semiConj σ g ∈ modelGroup (σ e₁) (σ e₂) t ↔ g ∈ modelGroup e₁ e₂ t := by
    rw [← map_semiConj_modelGroup σ (Or.inl rfl) he₁ he₂ h₁₂ t]
    exact ⟨fun ⟨k, hk, e⟩ => (semiConj σ).injective e ▸ hk, fun h => ⟨g, h, rfl⟩⟩
  have hdet : LinearMap.det (linMap (semiConj σ g)) = LinearMap.det (linMap g) := by
    have : linMap (semiConj σ g) = (σ.toLinearEquiv : E →ₗ[ℂ] F) ∘ₗ linMap g ∘ₗ
        (σ.toLinearEquiv.symm : F →ₗ[ℂ] E) := LinearMap.ext fun y => by simp
    rw [this, LinearMap.det_conj]
  have hchar : g ∈ modelGroup e₁ e₂ t →
      cohenChar (σ e₁) (σ e₂) tw (semiConj σ g) = cohenChar e₁ e₂ tw g := by
    intro hg
    unfold cohenChar
    split_ifs with h
    · obtain rfl := htw h
      rw [octSign_semiConj σ hE hF he₁ he₂ h₁₂ hg]
    · rfl
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hg := hmem.mp h1
    exact ⟨hg, by rw [← hdet, h2, hchar hg]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hmem.mpr h1, by rw [hdet, h2, hchar h1]⟩

end HTransport

/-! ### Cohen's reflections -/

/-- The rows `(a, b)`, `(c, d)` of a unitary `2 × 2` matrix are `(a, b)` and
`ν (-b̄, ā)` with `ν = ad - bc`, `|ν| = 1`. -/
theorem unitary_two {a b c d : ℂ}
    (h1 : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1)
    (h12 : starRingEnd ℂ a * c + starRingEnd ℂ b * d = 0)
    (h2 : starRingEnd ℂ c * c + starRingEnd ℂ d * d = 1) :
    ‖a * d - b * c‖ = 1 ∧ a = (a * d - b * c) * starRingEnd ℂ d ∧
      -b = (a * d - b * c) * starRingEnd ℂ c ∧ c = -(a * d - b * c) * starRingEnd ℂ b ∧
      d = (a * d - b * c) * starRingEnd ℂ a := by
  have hc : a * starRingEnd ℂ c + b * starRingEnd ℂ d = 0 := by
    have := congrArg (starRingEnd ℂ) h12
    simpa [mul_comm] using this
  have ha : a = (a * d - b * c) * starRingEnd ℂ d := by
    linear_combination (-a) * h2 + c * hc
  have hb : -b = (a * d - b * c) * starRingEnd ℂ c := by
    linear_combination b * h2 - d * hc
  refine ⟨?_, ha, hb, by linear_combination a * h12 - c * h1,
    by linear_combination b * h12 - d * h1⟩
  have hn : starRingEnd ℂ (a * d - b * c) * (a * d - b * c) = 1 := by
    simp only [map_sub, map_mul]
    linear_combination (-starRingEnd ℂ a) * ha + starRingEnd ℂ b * hb + h1
  rw [Complex.conj_mul'] at hn
  have h' : ‖a * d - b * c‖ ^ 2 = 1 := by exact_mod_cast hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h'

section Swap

variable [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : IsLagrangian J W)
  (hdim : finrank ℂ W = 2) {u₁ u₂ : V} (hu₁ : u₁ ∈ W) (hu₂ : u₂ ∈ W) (hn₁ : ‖u₁‖ = 1)
  (hn₂ : ‖u₂‖ = 1) (h₁₂ : ⟪u₁, u₂⟫_ℂ = 0) {s : V ≃ₗᵢ[ℂ] V} (hs : IsCohenSwap J s u₁ u₂)
include hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hs

/-- **Two Cohen reflections differ by a scalar**: for orthonormal bases `u` and `v` of `W`,
`s_v = c s_u` for a scalar `c` of `W` with `|c| = 1`. -/
theorem IsCohenSwap.eq_scalar_mul {v₁ v₂ : V} (hv₁ : v₁ ∈ W) (hv₂ : v₂ ∈ W) (hm₁ : ‖v₁‖ = 1)
    (hm₂ : ‖v₂‖ = 1) (hv₁₂ : ⟪v₁, v₂⟫_ℂ = 0) {s' : V ≃ₗᵢ[ℂ] V} (hs' : IsCohenSwap J s' v₁ v₂) :
    ∃ (μ : ℂ) (hμ : ‖μ‖ = 1), s' = extend hW hW (scalarIso μ hμ : W ≃ₗᵢ[ℂ] W) * s := by
  obtain ⟨a, b, hab⟩ := exists_eq_add_of_mem hdim hv₁ hv₂ hm₁ hm₂ hv₁₂ hu₁
  obtain ⟨c, d, hcd⟩ := exists_eq_add_of_mem hdim hv₁ hv₂ hm₁ hm₂ hv₁₂ hu₂
  have hv₂₁ : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hv₁₂, map_zero]
  have hi₁ : ⟪v₁, v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hm₁]; norm_num
  have hi₂ : ⟪v₂, v₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hm₂]; norm_num
  have hexp : ∀ p q r t : ℂ, ⟪p • v₁ + q • v₂, r • v₁ + t • v₂⟫_ℂ =
      starRingEnd ℂ p * r + starRingEnd ℂ q * t := fun p q r t => by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hv₁₂, hv₂₁,
      hi₁, hi₂]
    ring
  have h1 : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1 := by
    rw [← hexp, ← hab, inner_self_eq_norm_sq_to_K, hn₁]; norm_num
  have h2 : starRingEnd ℂ c * c + starRingEnd ℂ d * d = 1 := by
    rw [← hexp, ← hcd, inner_self_eq_norm_sq_to_K, hn₂]; norm_num
  have h12 : starRingEnd ℂ a * c + starRingEnd ℂ b * d = 0 := by
    rw [← hexp, ← hab, ← hcd, h₁₂]
  obtain ⟨hν, ha, hb, hc, hd⟩ := unitary_two h1 h12 h2
  set ν := a * d - b * c
  have hμ : ‖starRingEnd ℂ ν‖ = 1 := by rw [Complex.norm_conj, hν]
  refine ⟨starRingEnd ℂ ν, hμ, ?_⟩
  have hfr := hW.isFrame hdim hu₁ hu₂ hn₁ hn₂ h₁₂
  have hext : ∀ {y : V}, y ∈ W →
      extend hW hW (scalarIso _ hμ : W ≃ₗᵢ[ℂ] W) (J y) = ν • J y := fun hy => by
    rw [extend_scalarIso_apply_of_mem hW hμ (J.map_mem_mapSubmodule hy), Complex.conj_conj]
  refine LinearIsometryEquiv.ext fun x => hfr.ext_of_comm (g := s') hs'.1
    (fun y => by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, extend_map_J, hs.1])
    (fun i => ?_) x
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
    rw [hs.2.1, hext hu₂, hab, hcd, map_add, map_smul, map_smul, hs'.2.1, hs'.2.2, J.map_add,
      J.map_smul, J.map_smul, smul_add, smul_smul, smul_smul, smul_neg, ← neg_smul, hb]
    conv_lhs => rw [ha]
    abel
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hs.2.2, map_neg, hext hu₁, hab, hcd, map_add, map_smul, map_smul, hs'.2.1, hs'.2.2,
      J.map_add, J.map_smul, J.map_smul, smul_add, smul_smul, smul_smul, smul_neg]
    conv_lhs => rw [hc, hd]
    simp only [neg_mul, neg_smul]
    abel

omit hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hs in
/-- Conjugation by the extension of `k` maps the extension of `H` to that of `k H k⁻¹`. -/
theorem map_conj_extendGroup (H : Subgroup (W ≃ₗᵢ[ℂ] W)) (k : W ≃ₗᵢ[ℂ] W) :
    (extendGroup hW H).map (MulAut.conj (extend hW hW k)).toMonoidHom =
      extendGroup hW (H.map (MulAut.conj k).toMonoidHom) := by
  rw [extendGroup, extendGroup, Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun h => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [map_mul, map_mul, map_inv]
  rfl

omit [FiniteDimensional ℂ V] hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hs in
theorem map_conj_scalarIso (H : Subgroup (W ≃ₗᵢ[ℂ] W)) {c : ℂ} (hc : ‖c‖ = 1) :
    H.map (MulAut.conj (scalarIso c hc : W ≃ₗᵢ[ℂ] W)).toMonoidHom = H := by
  have : (MulAut.conj (scalarIso c hc : W ≃ₗᵢ[ℂ] W)).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun h => by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]
      rw [mul_inv_eq_iff_eq_mul]
      ext x
      simp [scalarIso_apply]
  rw [this, Subgroup.map_id]

/-- **Conjugation by a scalar rotates Cohen's reflection**: the extension of `c` (`|c| = 1`)
conjugates `s` to `c² s`. -/
theorem IsCohenSwap.conj_scalar {c : ℂ} (hc : ‖c‖ = 1) (hc2 : ‖c ^ 2‖ = 1) :
    extend hW hW (scalarIso c hc : W ≃ₗᵢ[ℂ] W) * s * (extend hW hW (scalarIso c hc))⁻¹ =
      extend hW hW (scalarIso (c ^ 2) hc2 : W ≃ₗᵢ[ℂ] W) * s := by
  rw [mul_inv_eq_iff_eq_mul]
  have hfr := hW.isFrame hdim hu₁ hu₂ hn₁ hn₂ h₁₂
  have hcc : c * starRingEnd ℂ c = 1 := by
    rw [Complex.mul_conj', hc]; norm_num
  refine LinearIsometryEquiv.ext fun x => hfr.ext_of_comm
    (fun y => by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, extend_map_J, hs.1])
    (fun y => by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, extend_map_J, hs.1])
    (fun i => ?_) x
  have hsu : ∀ i, s (![u₁, u₂] i) ∈ J.mapSubmodule W := fun i => by
    fin_cases i
    · exact hs.map_mem hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hu₁
    · exact hs.map_mem hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hu₂
  have hui : ∀ i, ![u₁, u₂] i ∈ W := fun i => by fin_cases i <;> simpa
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [extend_scalarIso_apply_of_mem hW hc (hsu i), extend_apply_of_mem hW hW _ (hui i)]
  change _ = extend hW hW _ (s (c • ![u₁, u₂] i))
  rw [map_smul, map_smul, extend_scalarIso_apply_of_mem hW hc2 (hsu i), smul_smul, map_pow]
  congr 1
  linear_combination (-(starRingEnd ℂ c)) * hcc

end Swap

theorem map_map_conj (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a b : V ≃ₗᵢ[ℂ] V) :
    G.map (MulAut.conj (a * b)).toMonoidHom =
      (G.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1

/-- **Groups `E(H)` with the same parameters are conjugate.** -/
theorem IsCohenEOf.exists_conj [FiniteDimensional ℂ V] {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {t n : ℕ} {tw : Bool} (hG : IsCohenEOf J G t n tw) (hG' : IsCohenEOf J G' t n tw) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  obtain ⟨W, hW, hdim, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, hpar, -,
    rfl⟩ := hG
  obtain ⟨W', hW', hdim', f₁', f₂', hf₁', hf₂', hf₁₂', u₁', u₂', hu₁', hu₂', hn₁', hn₂', h₁₂', s',
    hs', -, -, rfl⟩ := hG'
  have htw : tw = true → t = 4 := by
    rintro rfl
    rcases hpar.2 with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -, -⟩ | ⟨-, -, h⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact h
    · exact absurd h (by simp)
  have hF := hW.isFrame hdim f₁.2 f₂.2 hf₁ hf₂ hf₁₂
  have hF' := hW'.isFrame hdim' f₁'.2 f₂'.2 hf₁' hf₂' hf₁₂'
  set Φ := hF.map hF'
  have hΦJ : ∀ x, J (Φ x) = Φ (J x) := hF.map_comm hF'
  have hinv : ∀ v, Φ⁻¹ (Φ v) = v := Φ.symm_apply_apply
  have hΦ₁ : Φ (f₁ : V) = f₁' := by simpa using hF.map_apply hF' 0
  have hΦ₂ : Φ (f₂ : V) = f₂' := by simpa using hF.map_apply hF' 1
  have hmapW : ∀ x ∈ W, Φ x ∈ W' := fun x hx => by
    obtain ⟨a, b, rfl⟩ := exists_eq_add_of_mem hdim f₁.2 f₂.2 hf₁ hf₂ hf₁₂ hx
    rw [map_add, map_smul, map_smul, hΦ₁, hΦ₂]
    exact W'.add_mem (W'.smul_mem _ f₁'.2) (W'.smul_mem _ f₂'.2)
  have hmapW' : ∀ y ∈ W', Φ.symm y ∈ W := fun y hy => by
    obtain ⟨a, b, rfl⟩ := exists_eq_add_of_mem hdim' f₁'.2 f₂'.2 hf₁' hf₂' hf₁₂' hy
    rw [map_add, map_smul, map_smul, ← hΦ₁, ← hΦ₂, Φ.symm_apply_apply, Φ.symm_apply_apply]
    exact W.add_mem (W.smul_mem _ f₁.2) (W.smul_mem _ f₂.2)
  let σ : W ≃ₗᵢ[ℂ] W' :=
    { toFun := fun x => ⟨Φ x, hmapW x x.2⟩
      invFun := fun y => ⟨Φ.symm y, hmapW' y y.2⟩
      map_add' := fun x y => Subtype.ext (map_add Φ (x : V) y)
      map_smul' := fun c x => Subtype.ext (map_smul Φ c (x : V))
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y)
      norm_map' := fun x => Φ.norm_map x }
  have hσf₁ : σ f₁ = f₁' := Subtype.ext hΦ₁
  have hσf₂ : σ f₂ = f₂' := Subtype.ext hΦ₂
  -- Conjugation by `Φ` on the extensions.
  have hext : ∀ h : W ≃ₗᵢ[ℂ] W,
      Φ * extend hW hW h * Φ⁻¹ = extend hW' hW' (ComplexReflectionGroup.semiConj σ h) := by
    intro h
    have key : ∀ y : W, (Φ * extend hW hW h * Φ⁻¹) (Φ y) =
        extend hW' hW' (ComplexReflectionGroup.semiConj σ h) (Φ y) := fun y => by
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hinv, extend_apply_of_mem hW hW h y.2, extend_apply_of_mem hW' hW' _ (hmapW y y.2)]
      change (Φ (h y) : V) = (σ (h (σ.symm (σ y))) : V)
      rw [σ.symm_apply_apply]
      rfl
    refine LinearIsometryEquiv.ext fun x => hF'.ext_of_comm (fun y => ?_)
      (extend_map_J hW' hW' _) (fun i => ?_) x
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hΦJ, extend_map_J, comm_inv_of_comm hΦJ]
    · fin_cases i
      · simpa [hΦ₁] using key f₁
      · simpa [hΦ₂] using key f₂
  have hEx : (extendGroup hW (cohenH f₁ f₂ t n tw)).map (MulAut.conj Φ).toMonoidHom =
      extendGroup hW' (cohenH f₁' f₂' t n tw) := by
    rw [← hσf₁, ← hσf₂, ← map_semiConj_cohenH σ hdim hdim' hf₁ hf₂ hf₁₂ htw, extendGroup,
      extendGroup, Subgroup.map_map, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext hext
  -- The transported reflection.
  set s₁ := Φ * s * Φ⁻¹
  have hs₁ : IsCohenSwap J s₁ (Φ u₁) (Φ u₂) := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [s₁, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hΦJ, hs.1, comm_inv_of_comm hΦJ]
    · simp only [s₁, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hinv, hs.2.1, hΦJ]
    · simp only [s₁, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hinv, hs.2.2, map_neg, hΦJ]
  have hm₁ : ‖Φ u₁‖ = 1 := by rw [Φ.norm_map, hn₁]
  have hm₂ : ‖Φ u₂‖ = 1 := by rw [Φ.norm_map, hn₂]
  have hm₁₂ : ⟪Φ u₁, Φ u₂⟫_ℂ = 0 := by rw [Φ.inner_map_map, h₁₂]
  obtain ⟨μ, hμ, hss⟩ := hs₁.eq_scalar_mul hW' hdim' (hmapW _ hu₁) (hmapW _ hu₂) hm₁ hm₂ hm₁₂
    hu₁' hu₂' hn₁' hn₂' h₁₂' hs'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hc1 : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rw [norm_pow, hμ] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  subst hc
  set k := extend hW' hW' (scalarIso c hc1 : W' ≃ₗᵢ[ℂ] W')
  have hkJ : ∀ x, J (k x) = k (J x) := fun x => (extend_map_J hW' hW' _ x)
  refine ⟨k * Φ, fun x => ?_, ?_⟩
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hkJ, hΦJ]
  rw [map_map_conj, cohenE, Subgroup.map_sup, Subgroup.map_sup, hEx, MonoidHom.map_zpowers,
    MonoidHom.map_zpowers, map_conj_extendGroup hW', map_conj_scalarIso, cohenE, hss]
  congr 2
  exact hs₁.conj_scalar hW' hdim' (hmapW _ hu₁) (hmapW _ hu₂) hm₁ hm₂ hm₁₂ hc1 hμ

end SymplecticReflectionGroup
