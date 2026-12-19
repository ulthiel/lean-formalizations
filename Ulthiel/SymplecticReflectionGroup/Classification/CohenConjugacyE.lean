/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexImprimitiveGroups

/-!
# The groups `E(H)` are pairwise non-conjugate

Cohen's groups `H = cohenH f₁ f₂ t n χ` on a plane are determined up to conjugacy by three
invariants: the scalars in `H` are the `2n`-th roots of unity, `|H| = N |Z(H)|` with
`N = 12, 24, 60` for `t = 3, 4, 5`, and `det(h)^n = 1` for all `h ∈ H` if and only if `χ = 1`.
A conjugation of `E(H)` onto `E(H')` maps the system `{W, J W}` onto `{W', J W'}`, hence conjugates
`H` onto `H'`.

This is the part of the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`) for the groups `E(H)`. The arguments are our
own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Tay26] D. E. Taylor, *Systems of imprimitivity for rank two quaternionic reflection groups*,
  J. London Math. Soc. 114 (2026), e70751; arXiv:2510.22134.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End UnitaryGroup ComplexReflectionGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

section Invariants

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `|A| = |A Z / Z| |A ∩ Z|` for the scalars `Z`. -/
theorem card_eq_card_map_mul (A : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Nat.card A = Nat.card (A.map (QuotientGroup.mk' scalars)) *
      Nat.card (scalars.subgroupOf A) := by
  set f := (QuotientGroup.mk' (scalars : Subgroup (V ≃ₗᵢ[ℂ] V))).comp A.subtype
  have hker : f.ker = scalars.subgroupOf A := by
    ext x
    simp [f, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrange : f.range = A.map (QuotientGroup.mk' scalars) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← Subgroup.card_mul_index f.ker, Subgroup.index_ker, hker, hrange, mul_comm]

theorem map_mk_eq_of_sup_eq {A B : Subgroup (V ≃ₗᵢ[ℂ] V)} (h : A ⊔ scalars = B ⊔ scalars) :
    A.map (QuotientGroup.mk' scalars) = B.map (QuotientGroup.mk' scalars) := by
  have key : ∀ C : Subgroup (V ≃ₗᵢ[ℂ] V), C.map (QuotientGroup.mk' scalars) =
      (C ⊔ scalars).map (QuotientGroup.mk' scalars) := fun C => by
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge,
      sup_bot_eq]
  rw [key A, h, ← key B]

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1)
  (he₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
include hV he₁ he₂ h₁₂

/-- **The order of `H`**: `|H| = N |Z(H)|` with `N = 12, 24, 60` for `t = 3, 4, 5`. -/
theorem card_cohenH {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw) :
    Nat.card (cohenH e₁ e₂ t n tw) =
      typeCard t * Nat.card (scalars.subgroupOf (cohenH e₁ e₂ t n tw)) := by
  obtain ⟨k, hk4, hk22, hkt, -⟩ := exists_stGroup_le_cohenH hV he₁ he₂ h₁₂ hpar
  have hsup : cohenH e₁ e₂ t n tw ⊔ scalars = stGroup k e₁ e₂ ⊔ scalars := by
    rw [cohenH_sup_scalars hV he₁ he₂ h₁₂ (tw_imp_of_isCohenParam hpar) hpar.1,
      stGroup_sup_scalars hV he₁ he₂ h₁₂ hk4 hk22, hkt]
  have hG := (stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).1
  have : Finite (stGroup k e₁ e₂) := (isUnitaryReflectionGroup_stGroup hV he₁ he₂ h₁₂ k).1
  have hz : 0 < Nat.card (scalars.subgroupOf (stGroup k e₁ e₂)) := Nat.card_pos
  rw [card_eq_card_map_mul (stGroup k e₁ e₂), hkt] at hG
  have hq := Nat.eq_of_mul_eq_mul_right hz hG
  rw [card_eq_card_map_mul, map_mk_eq_of_sup_eq hsup, hq]

omit [FiniteDimensional ℂ V] in
/-- **The scalars of `H`** are the `2n`-th roots of unity. -/
theorem scalarIso_mem_cohenH_iff {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw) {c : ℂ}
    (hc : ‖c‖ = 1) :
    (scalarIso c hc : V ≃ₗᵢ[ℂ] V) ∈ cohenH e₁ e₂ t n tw ↔ c ^ (2 * n) = 1 := by
  refine ⟨fun h => ?_, scalarIso_mem_cohenH hV he₁ he₂ h₁₂ hpar hc⟩
  have h' := ((mem_cohenH hV he₁ he₂ h₁₂ (tw_imp_of_isCohenParam hpar)).mp h).2
  rwa [cohenChar_of_mem_scalars hV he₁ he₂ h₁₂ (scalarIso_mem _ hc),
    det_of_mem_scalars hV (fun v => scalarIso_apply _ hc v), ← pow_mul] at h'

/-- **The determinants of `H`**: `det(h)^n = 1` for all `h ∈ H` if and only if `χ = 1`. -/
theorem forall_det_pow_eq_one_iff {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw) :
    (∀ h ∈ cohenH e₁ e₂ t n tw, LinearMap.det (linMap h) ^ n = 1) ↔ tw = false := by
  have htw := tw_imp_of_isCohenParam hpar
  constructor
  · intro h
    by_contra htrue
    have ht : tw = true := by simpa using htrue
    subst ht
    obtain rfl := htw rfl
    -- A reflection of order `4` with root line a vertex line has sign `-1`.
    have hz : ‖zetaT 4‖ = 1 := norm_zetaT 4
    set r := reflIso e₁ (zetaT 4) he₁ hz
    have hrM : r ∈ modelGroup e₁ e₂ 4 :=
      le_sup_left (b := scalars) (Subgroup.subset_closure (Or.inl (reflIso_mem _ _ _ _)))
    have hne := zetaT_four_ne
    have h0 : (ℂ ∙ e₁) ∈ vtxLines 4 e₁ e₂ :=
      (mem_vtxLines_four_iff hV he₁ he₂ h₁₂).mpr ⟨1, Subgroup.one_mem _, by
        rw [UnitaryGroup.map_linMap_one]⟩
    have hsq : zetaT 4 ^ 2 ≠ 1 := by rw [zetaT_sq_four]; norm_num
    have hr4 : zetaT 4 ^ 4 = 1 := by
      rw [show zetaT 4 ^ 4 = (zetaT 4 ^ 2) ^ 2 by ring, zetaT_sq_four]; norm_num
    have hsign := (octSign_of_mem_reflSet hV he₁ he₂ h₁₂ he₁ hne.1 (reflIso_mem _ _ _ _)
      hrM).1 h0 hr4 hsq
    -- Multiply by a scalar to land in `H`.
    have hrH : r ∈ cohenH e₁ e₂ 4 n true ⊔ scalars := by
      rw [cohenH_sup_scalars hV he₁ he₂ h₁₂ htw hpar.1]; exact hrM
    obtain ⟨c, hc, x, hx, hrx⟩ := mem_sup_scalars_iff.mp hrH
    have hxM := ((mem_cohenH hV he₁ he₂ h₁₂ htw).mp hx)
    have hcM : c ∈ modelGroup e₁ e₂ 4 := le_sup_right (a := Subgroup.closure _) hc
    have hsx : octSign e₁ e₂ x = -1 := by
      have := octSign_mul hV he₁ he₂ h₁₂ hcM hxM.1
      rw [← hrx, hsign, octSign_of_mem_scalars hV he₁ he₂ h₁₂ hc, one_mul] at this
      exact this.symm
    have := hxM.2
    simp only [h x hx, cohenChar, ↓reduceIte, hsx] at this
    norm_num at this
  · rintro rfl h hh
    have := ((mem_cohenH hV he₁ he₂ h₁₂ htw).mp hh).2
    simpa [cohenChar] using this

end Invariants

section System

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {W : Submodule ℂ V} (hW : IsLagrangian J W)
  (hdim : finrank ℂ W = 2)
include hW hdim

/-- **The system `{W, J W}` is unique.** Let `H` be primitive on `W` and contain an element whose
square is a non-real scalar `c`. If a plane `L` with `L ∩ J L = 0` is mapped to `L` or `J L` by
the extensions of the elements of `H`, then `L = W` or `L = J W`. The extension of `h²` fixes `L`
and acts as `c` on `W` and as `c̄` on `J W`, so `L = (L ∩ W) ⊕ (L ∩ J W)`; if both summands were
lines, `L ∩ W` and `J L ∩ W` would form a system of imprimitivity of `H`. -/
theorem eq_or_eq_of_perm {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    (hH : IsPrimitive (linMaps (H : Set (W ≃ₗᵢ[ℂ] W)))) {h : W ≃ₗᵢ[ℂ] W} (hh : h ∈ H) {c : ℂ}
    (hhc : ∀ v, h (h v) = c • v) (hc : starRingEnd ℂ c ≠ c) {L : Submodule ℂ V}
    (hL : finrank ℂ L = 2) (hLJ : Disjoint L (J.mapSubmodule L))
    (hperm : ∀ g ∈ H, L.map (linMap (extend hW hW g)) = L ∨
      L.map (linMap (extend hW hW g)) = J.mapSubmodule L) :
    L = W ∨ L = J.mapSubmodule W := by
  have hJg : ∀ g : W ≃ₗᵢ[ℂ] W, ∀ x, J (extend hW hW g x) = extend hW hW g (J x) :=
    fun g x => extend_map_J hW hW g x
  -- The image of `J L`.
  have hpermJ : ∀ g ∈ H, (J.mapSubmodule L).map (linMap (extend hW hW g)) = J.mapSubmodule L ∨
      (J.mapSubmodule L).map (linMap (extend hW hW g)) = L := fun g hg => by
    rw [mapSubmodule_map (hJg g)]
    rcases hperm g hg with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr (J.mapSubmodule_mapSubmodule L)
  -- `h²` fixes `L`.
  have hinv : ∀ x ∈ L, extend hW hW (h * h) x ∈ L := fun x hx => by
    have hL' : L.map (linMap (extend hW hW (h * h))) = L := by
      rw [extend_mul, map_linMap_mul]
      rcases hperm h hh with e | e
      · rw [e, e]
      · rw [e]
        rcases hpermJ h hh with e' | e'
        · exfalso
          have h1 : L = J.mapSubmodule L := Submodule.map_injective_of_injective
            (extend hW hW h).injective (e.trans e'.symm)
          have : L = ⊥ := by
            have := hLJ.eq_bot; rwa [← h1, inf_idem] at this
          rw [this, finrank_bot] at hL; omega
        · exact e'
    exact hL' ▸ ⟨x, hx, rfl⟩
  have hz : ∀ v, (h * h) v = c • v := hhc
  have hdec := le_inf_sup_inf_of_scalar hW hz hc hinv
  have heq : (L ⊓ W) ⊔ (L ⊓ J.mapSubmodule W) = L :=
    le_antisymm (sup_le inf_le_left inf_le_left) hdec
  have hd : Disjoint (L ⊓ W) (L ⊓ J.mapSubmodule W) :=
    hW.disjoint.mono inf_le_right inf_le_right
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ W) (L ⊓ J.mapSubmodule W)
  rw [heq, hd.eq_bot, finrank_bot, add_zero, hL] at hsum
  have hJW : finrank ℂ (J.mapSubmodule W) = 2 := by rw [J.finrank_mapSubmodule, hdim]
  have hle2 : finrank ℂ (L ⊓ W : Submodule ℂ V) ≤ 2 := hL ▸ Submodule.finrank_mono inf_le_left
  rcases (by omega : finrank ℂ (L ⊓ W : Submodule ℂ V) = 2 ∨
      finrank ℂ (L ⊓ W : Submodule ℂ V) = 0 ∨ finrank ℂ (L ⊓ W : Submodule ℂ V) = 1)
    with h2 | h0 | h1
  · left
    have hLW : L ⊓ W = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h2, hL])
    exact Submodule.eq_of_le_of_finrank_eq (hLW ▸ inf_le_right) (by rw [hL, hdim])
  · right
    have hb : L ⊓ W = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hLJW : L ≤ J.mapSubmodule W := by
      rw [← heq, hb, bot_sup_eq]; exact inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hLJW (by rw [hL, hJW])
  · exfalso
    -- The two lines in `W`.
    set ℓ := L.comap W.subtype
    set ℓ' := (J.mapSubmodule L).comap W.subtype
    have hfℓ : finrank ℂ ℓ = 1 := by rw [finrank_comap_subtype]; exact h1
    have hfℓ' : finrank ℂ ℓ' = 1 := by
      rw [finrank_comap_subtype]
      have e : J.mapSubmodule L ⊓ W = J.mapSubmodule (L ⊓ J.mapSubmodule W) := by
        rw [J.mapSubmodule_inf, J.mapSubmodule_mapSubmodule]
      rw [e, J.finrank_mapSubmodule]; omega
    have hdisjW : Disjoint ℓ ℓ' := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      exact Subtype.ext (Submodule.disjoint_def.mp hLJ x hx hx')
    have hne0 : ∀ X : Submodule ℂ W, finrank ℂ X = 1 → X ≠ ⊥ := fun X hX h0 => by
      rw [h0, finrank_bot] at hX; exact zero_ne_one hX
    have hℓℓ' : ℓ ≠ ℓ' := fun e => hne0 ℓ hfℓ (disjoint_self.mp (e ▸ hdisjW))
    apply hH
    refine ⟨{ℓ, ℓ'}, ⟨ℓ, Or.inl rfl, ℓ', Or.inr rfl, hℓℓ'⟩, ?_, (sSupIndep_pair hℓℓ').mpr hdisjW,
      ?_, ?_⟩
    · rintro (e | e)
      exacts [hne0 ℓ hfℓ e.symm, hne0 ℓ' hfℓ' e.symm]
    · rw [sSup_pair]
      refine Submodule.eq_top_of_finrank_eq ?_
      have := Submodule.finrank_sup_add_finrank_inf_eq ℓ ℓ'
      rw [hdisjW.eq_bot, finrank_bot, hfℓ, hfℓ'] at this
      rw [hdim]; omega
    · rintro _ ⟨g, hg, rfl⟩ X (rfl | rfl)
      · rw [map_comap_extend hW]
        rcases hperm g hg with e | e <;> rw [e]
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [map_comap_extend hW]
        rcases hpermJ g hg with e | e <;> rw [e]
        · exact Or.inr rfl
        · exact Or.inl rfl

end System

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {W W' : Submodule ℂ V} (hW : IsLagrangian J W)
  (hW' : IsLagrangian J W') (hdim' : finrank ℂ W' = 2) {u₁' u₂' : V} (hu₁' : u₁' ∈ W')
  (hu₂' : u₂' ∈ W') (hn₁' : ‖u₁'‖ = 1) (hn₂' : ‖u₂'‖ = 1) (h₁₂' : ⟪u₁', u₂'⟫_ℂ = 0)
  {s s' : V ≃ₗᵢ[ℂ] V} (hs' : IsCohenSwap J s' u₁' u₂')
include hW' hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' hs'

/-- **A conjugation of `E(H)` into `E(H')` with `w W = W'` conjugates `H` into `H'`.** -/
theorem exists_transfer {H : Subgroup (W ≃ₗᵢ[ℂ] W)} {H' : Subgroup (W' ≃ₗᵢ[ℂ] W')}
    (hdet' : ∀ h ∈ H', ∃ k ∈ H', ∀ v, k v = LinearMap.det (linMap h) • v)
    {w : V ≃ₗᵢ[ℂ] V} (hwW : W.map (linMap w) = W') (hW0 : W ≠ ⊥)
    (hle : ∀ g ∈ cohenE hW H s, w * g * w⁻¹ ∈ cohenE hW' H' s') {h : W ≃ₗᵢ[ℂ] W} (hh : h ∈ H) :
    ∃ h' ∈ H', ∀ x : W, w (h x : V) = extend hW' hW' h' (w x) := by
  have hg : extend hW hW h ∈ cohenE hW H s := Subgroup.mem_sup_left ⟨h, hh, rfl⟩
  have hwx : ∀ x ∈ W, w x ∈ W' := fun x hx => hwW ▸ Submodule.mem_map_of_mem hx
  have hinv : ∀ x, w⁻¹ (w x) = x := fun x => w.symm_apply_apply x
  obtain ⟨h', hh', e | e⟩ :=
    (hs'.mem_cohenE hW' hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' hdet').mp (hle _ hg)
  · refine ⟨h', hh', fun x => ?_⟩
    have := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f (w x)) e
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hinv] at this
    rw [← this, extend_apply_of_mem hW hW h x.2]
  · exfalso
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f (w x)) e
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hinv] at this
    have h1 : w (extend hW hW h x) ∈ W' := by
      rw [extend_apply_of_mem hW hW h hxW]; exact hwx _ (Submodule.coe_mem _)
    have h2 : extend hW' hW' h' (s' (w x)) ∈ J.mapSubmodule W' := by
      have hy := hs'.map_mem hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' (hwx x hxW)
      rw [J.mem_mapSubmodule, extend_map_J, extend_apply_of_mem hW' hW' _
        (J.mem_mapSubmodule.mp hy)]
      exact Submodule.coe_mem _
    rw [this] at h1
    have h0 := Submodule.disjoint_def.mp hW'.disjoint _ h1 h2
    rw [← this, LinearIsometryEquiv.map_eq_zero_iff, LinearIsometryEquiv.map_eq_zero_iff] at h0
    exact hx0 h0

/-- **Invariants transported by a conjugation of `E(H)` into `E(H')`**: scalars, determinants and
the orders of `H` and of its group of scalars. -/
theorem transfer_invariants {H : Subgroup (W ≃ₗᵢ[ℂ] W)} {H' : Subgroup (W' ≃ₗᵢ[ℂ] W')} [Finite H']
    (hdet' : ∀ h ∈ H', ∃ k ∈ H', ∀ v, k v = LinearMap.det (linMap h) • v)
    {w : V ≃ₗᵢ[ℂ] V} (hwW : W.map (linMap w) = W') (hW0 : W ≠ ⊥)
    (hle : ∀ g ∈ cohenE hW H s, w * g * w⁻¹ ∈ cohenE hW' H' s') :
    (∀ (c : ℂ) (hc : ‖c‖ = 1), (scalarIso c hc : W ≃ₗᵢ[ℂ] W) ∈ H →
      (scalarIso c hc : W' ≃ₗᵢ[ℂ] W') ∈ H') ∧
    (∀ h ∈ H, ∃ h' ∈ H', LinearMap.det (linMap h') = LinearMap.det (linMap h)) ∧
    Nat.card H ≤ Nat.card H' ∧
    Nat.card (scalars.subgroupOf H) ≤ Nat.card (scalars.subgroupOf H') := by
  have hT := fun {h} (hh : h ∈ H) =>
    exists_transfer hW hW' hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' hs' hdet' hwW hW0 hle hh
  set u : W ≃ₗ[ℂ] W' := (w.toLinearEquiv.submoduleMap W).trans (LinearEquiv.ofEq _ _ hwW)
  have hu : ∀ x : W, (u x : V) = w x := fun _ => rfl
  -- `h' u = u h`.
  have hcomm : ∀ {h : W ≃ₗᵢ[ℂ] W} {h' : W' ≃ₗᵢ[ℂ] W'},
      (∀ x : W, w (h x : V) = extend hW' hW' h' (w x)) →
      ∀ x : W, h' (u x) = u (h x) := fun {h h'} hx x => by
    apply Subtype.ext
    rw [hu, hx x, ← hu, extend_apply_of_mem hW' hW' h' (u x).2]
  have hlin : ∀ {h : W ≃ₗᵢ[ℂ] W} {h' : W' ≃ₗᵢ[ℂ] W'},
      (∀ x : W, w (h x : V) = extend hW' hW' h' (w x)) →
      linMap h' = (u : W →ₗ[ℂ] W') ∘ₗ linMap h ∘ₗ (u.symm : W' →ₗ[ℂ] W) := fun hx =>
    LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, linMap_apply, LinearEquiv.coe_coe]
      rw [← hcomm hx, u.apply_symm_apply]
  have hscal : ∀ {h : W ≃ₗᵢ[ℂ] W} {h' : W' ≃ₗᵢ[ℂ] W'} {c : ℂ},
      (∀ x : W, w (h x : V) = extend hW' hW' h' (w x)) →
      (∀ v, h v = c • v) → ∀ y, h' y = c • y := fun {h h'} {c} hx hc y => by
    rw [← u.apply_symm_apply y, hcomm hx, hc, map_smul]
  refine ⟨fun c hc hcH => ?_, fun h hh => ?_, ?_⟩
  · obtain ⟨h', hh', hx⟩ := hT hcH
    convert hh'
    exact LinearIsometryEquiv.ext fun y => (hscal hx (scalarIso_apply c hc) y).symm
  · obtain ⟨h', hh', hx⟩ := hT hh
    exact ⟨h', hh', by rw [hlin hx, LinearMap.det_conj]⟩
  choose φ hφH hφ using fun h : H => hT h.2
  have hφinj : Function.Injective fun h : H => (⟨φ h, hφH h⟩ : H') := fun a b e => by
    have e' : φ a = φ b := congrArg Subtype.val e
    apply Subtype.ext
    refine LinearIsometryEquiv.ext fun x => u.injective ?_
    rw [← hcomm (hφ a), ← hcomm (hφ b), e']
  have : Finite H := Finite.of_injective _ hφinj
  refine ⟨Nat.card_le_card_of_injective _ hφinj, ?_⟩
  have hφZ : ∀ z : scalars.subgroupOf H, (φ z.1 : W' ≃ₗᵢ[ℂ] W') ∈ scalars := fun z => by
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp z.2
    exact ⟨c, hscal (hφ z.1) hc⟩
  refine Nat.card_le_card_of_injective
    (fun z : scalars.subgroupOf H => (⟨⟨φ z.1, hφH z.1⟩, Subgroup.mem_subgroupOf.mpr (hφZ z)⟩ :
      scalars.subgroupOf H')) fun a b e => ?_
  apply Subtype.ext
  apply hφinj
  exact congrArg Subtype.val e

end Transfer

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

/-- `G` is Cohen's group `E(H)` for `H = cohenH f₁ f₂ t n χ` with parameters in Cohen's list
other than the three excluded ones ([Coh80, Lemma 3.3 and Theorem 3.6]; [Tay26, Theorem 7.9];
[Wal26b, Lemma 2.4]). -/
def IsCohenEOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (t n : ℕ) (tw : Bool) :
    Prop :=
  ∃ W : Submodule ℂ V, ∃ hW : IsLagrangian J W, finrank ℂ W = 2 ∧
    ∃ f₁ f₂ : W, ‖f₁‖ = 1 ∧ ‖f₂‖ = 1 ∧ ⟪f₁, f₂⟫_ℂ = 0 ∧
    ∃ u₁ u₂ : V, u₁ ∈ W ∧ u₂ ∈ W ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℂ = 0 ∧
    ∃ s, IsCohenSwap J s u₁ u₂ ∧ IsCohenParam t n tw ∧ ¬ IsCohenExcluded n tw ∧
      G = cohenE hW (cohenH f₁ f₂ t n tw) s

omit [FiniteDimensional ℂ V] in
theorem typeCard_injective {t t' : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) (ht' : t' = 3 ∨ t' = 4 ∨ t' = 5)
    (h : typeCard t = typeCard t') : t = t' := by
  rcases ht with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;> simp_all [typeCard]

/-- The parameters from a conjugation with `w W = W'`. -/
theorem params_eq_of_map_eq {W W' : Submodule ℂ V} (hW : IsLagrangian J W)
    (hW' : IsLagrangian J W') (hdim : finrank ℂ W = 2) (hdim' : finrank ℂ W' = 2)
    {f₁ f₂ : W} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) (hf₁₂ : ⟪f₁, f₂⟫_ℂ = 0)
    {f₁' f₂' : W'} (hf₁' : ‖f₁'‖ = 1) (hf₂' : ‖f₂'‖ = 1) (hf₁₂' : ⟪f₁', f₂'⟫_ℂ = 0)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ W) (hu₂ : u₂ ∈ W) (hn₁ : ‖u₁‖ = 1) (hn₂ : ‖u₂‖ = 1)
    (h₁₂ : ⟪u₁, u₂⟫_ℂ = 0) {u₁' u₂' : V} (hu₁' : u₁' ∈ W') (hu₂' : u₂' ∈ W') (hn₁' : ‖u₁'‖ = 1)
    (hn₂' : ‖u₂'‖ = 1) (h₁₂' : ⟪u₁', u₂'⟫_ℂ = 0) {s s' : V ≃ₗᵢ[ℂ] V} (hs : IsCohenSwap J s u₁ u₂)
    (hs' : IsCohenSwap J s' u₁' u₂') {t n t' n' : ℕ} {tw tw' : Bool} (hpar : IsCohenParam t n tw)
    (hpar' : IsCohenParam t' n' tw') {w : V ≃ₗᵢ[ℂ] V} (hwW : W.map (linMap w) = W')
    (hle₁ : ∀ g ∈ cohenE hW (cohenH f₁ f₂ t n tw) s,
      w * g * w⁻¹ ∈ cohenE hW' (cohenH f₁' f₂' t' n' tw') s')
    (hle₂ : ∀ g ∈ cohenE hW' (cohenH f₁' f₂' t' n' tw') s',
      w⁻¹ * g * w⁻¹⁻¹ ∈ cohenE hW (cohenH f₁ f₂ t n tw) s) :
    t = t' ∧ n = n' ∧ tw = tw' := by
  have := finite_cohenH hdim hf₁ hf₂ hf₁₂ hpar
  have := finite_cohenH hdim' hf₁' hf₂' hf₁₂' hpar'
  have hdet := fun h (hh : h ∈ cohenH f₁ f₂ t n tw) =>
    exists_det_mem_cohenH hdim hf₁ hf₂ hf₁₂ hpar hh
  have hdet' := fun h (hh : h ∈ cohenH f₁' f₂' t' n' tw') =>
    exists_det_mem_cohenH hdim' hf₁' hf₂' hf₁₂' hpar' hh
  have hne : ∀ {X : Submodule ℂ V}, finrank ℂ X = 2 → X ≠ ⊥ := fun hX h0 => by
    rw [h0, finrank_bot] at hX; omega
  have hwW' : W'.map (linMap w⁻¹) = W := by
    rw [← hwW, ← map_linMap_mul, inv_mul_cancel, UnitaryGroup.map_linMap_one]
  obtain ⟨a1, a2, a3, a4⟩ := transfer_invariants hW hW' hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' hs' hdet'
    hwW (hne hdim) hle₁
  obtain ⟨b1, b2, b3, b4⟩ := transfer_invariants hW' hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hs hdet
    hwW' (hne hdim') hle₂
  -- `n`.
  have hn : ∀ {m m' : ℕ} (_ : 0 < m),
      (∀ (c : ℂ), ‖c‖ = 1 → c ^ (2 * m) = 1 → c ^ (2 * m') = 1) → 2 * m ∣ 2 * m' :=
    fun {m m'} hm h => by
      have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))) (2 * m) :=
        Complex.isPrimitiveRoot_exp _ (by omega)
      exact hζ.dvd_of_pow_eq_one _ (h _ (hζ.norm'_eq_one (by omega)) hζ.pow_eq_one)
  have hnn : n = n' := by
    have h1 := hn hpar.1 fun c hc h => (scalarIso_mem_cohenH_iff hdim' hf₁' hf₂' hf₁₂' hpar' hc).mp
      (a1 c hc ((scalarIso_mem_cohenH_iff hdim hf₁ hf₂ hf₁₂ hpar hc).mpr h))
    have h2 := hn hpar'.1 fun c hc h => (scalarIso_mem_cohenH_iff hdim hf₁ hf₂ hf₁₂ hpar hc).mp
      (b1 c hc ((scalarIso_mem_cohenH_iff hdim' hf₁' hf₂' hf₁₂' hpar' hc).mpr h))
    have := Nat.dvd_antisymm h1 h2
    omega
  subst hnn
  -- `t`.
  have htt : t = t' := by
    have hc := card_cohenH hdim hf₁ hf₂ hf₁₂ hpar
    have hc' := card_cohenH hdim' hf₁' hf₂' hf₁₂' hpar'
    have hz : 0 < Nat.card (scalars.subgroupOf (cohenH f₁ f₂ t n tw)) := Nat.card_pos
    rw [le_antisymm a3 b3, le_antisymm a4 b4] at hc
    rw [le_antisymm a4 b4] at hz
    exact typeCard_injective (type_of_isCohenParam hpar) (type_of_isCohenParam hpar')
      (Nat.eq_of_mul_eq_mul_right hz (hc.symm.trans hc'))
  subst htt
  -- `χ`.
  have hdetf := forall_det_pow_eq_one_iff hdim hf₁ hf₂ hf₁₂ hpar
  have hdetf' := forall_det_pow_eq_one_iff hdim' hf₁' hf₂' hf₁₂' hpar'
  have h1 : tw' = false → tw = false := fun h => hdetf.mp fun x hx => by
    obtain ⟨x', hx', e⟩ := a2 x hx
    rw [← e]; exact hdetf'.mpr h x' hx'
  have h2 : tw = false → tw' = false := fun h => hdetf'.mp fun x hx => by
    obtain ⟨x', hx', e⟩ := b2 x hx
    rw [← e]; exact hdetf.mpr h x' hx'
  refine ⟨rfl, rfl, ?_⟩
  cases tw <;> cases tw' <;> simp_all

/-- **The groups `E(H)` are pairwise non-conjugate.** If `w` commutes with `J` and conjugates
`E(H)` onto `E(H')` for `H = cohenH f₁ f₂ t n χ` and `H' = cohenH f₁' f₂' t' n' χ'`, then
`(t, n, χ) = (t', n', χ')`. -/
theorem IsCohenEOf.eq_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {t n t' n' : ℕ} {tw tw' : Bool}
    (hG : IsCohenEOf J G t n tw) (hG' : IsCohenEOf J G' t' n' tw') {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) (e : G.map (MulAut.conj w).toMonoidHom = G') :
    t = t' ∧ n = n' ∧ tw = tw' := by
  obtain ⟨W, hW, hdim, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, hpar, hex,
    rfl⟩ := hG
  obtain ⟨W', hW', hdim', f₁', f₂', hf₁', hf₂', hf₁₂', u₁', u₂', hu₁', hu₂', hn₁', hn₂', h₁₂', s',
    hs', hpar', hex', rfl⟩ := hG'
  set E := cohenE hW (cohenH f₁ f₂ t n tw) s
  set E' := cohenE hW' (cohenH f₁' f₂' t' n' tw') s'
  have hle₁ : ∀ g ∈ E, w * g * w⁻¹ ∈ E' := fun g hg => e ▸ ⟨g, hg, rfl⟩
  have hle₂ : ∀ g ∈ E', w⁻¹ * g * w⁻¹⁻¹ ∈ E := fun g hg => by
    rw [← e] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    simpa [mul_assoc] using hk
  have hdet := fun h (hh : h ∈ cohenH f₁ f₂ t n tw) =>
    exists_det_mem_cohenH hdim hf₁ hf₂ hf₁₂ hpar hh
  have hmapS : ∀ {X Y : Submodule ℂ V} {g : V ≃ₗᵢ[ℂ] V}, (∀ x ∈ X, g x ∈ Y) → finrank ℂ X = 2 →
      finrank ℂ Y = 2 → X.map (linMap g) = Y := fun {X Y g} hXY hX hY =>
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨x, hx, rfl⟩; exact hXY x hx)
      (by rw [LinearEquiv.finrank_map_eq, hX, hY])
  have hJW : finrank ℂ (J.mapSubmodule W) = 2 := by rw [J.finrank_mapSubmodule, hdim]
  have hJW' : finrank ℂ (J.mapSubmodule W') = 2 := by rw [J.finrank_mapSubmodule, hdim']
  -- The elements of `E` map `W` to `W` or to `J W`.
  have hEW : ∀ k ∈ E, W.map (linMap k) = W ∨ W.map (linMap k) = J.mapSubmodule W := by
    intro k hk
    obtain ⟨h, -, rfl | rfl⟩ := (hs.mem_cohenE hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hdet).mp hk
    · exact Or.inl (extend_mem_stab hW h)
    · right
      rw [map_linMap_mul, hmapS (fun x hx => hs.map_mem hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hx) hdim hJW,
        mapSubmodule_map (extend_map_J hW hW h), extend_mem_stab hW h]
  -- `L = w W` is mapped to `L` or `J L` by `E'`.
  set L := W.map (linMap w)
  have hJL : (J.mapSubmodule W).map (linMap w) = J.mapSubmodule L := mapSubmodule_map hwJ W
  have hperm : ∀ g ∈ cohenH f₁' f₂' t' n' tw', L.map (linMap (extend hW' hW' g)) = L ∨
      L.map (linMap (extend hW' hW' g)) = J.mapSubmodule L := by
    intro g hg
    have hk := hle₂ _ (Subgroup.mem_sup_left ⟨g, hg, rfl⟩ : extend hW' hW' g ∈ E')
    have he : extend hW' hW' g * w = w * (w⁻¹ * extend hW' hW' g * w⁻¹⁻¹) := by group
    have : L.map (linMap (extend hW' hW' g)) =
        (W.map (linMap (w⁻¹ * extend hW' hW' g * w⁻¹⁻¹))).map (linMap w) := by
      rw [← map_linMap_mul, ← map_linMap_mul, ← he]
    rw [this]
    rcases hEW _ hk with h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · exact Or.inr hJL
  have hL : finrank ℂ L = 2 := by rw [LinearEquiv.finrank_map_eq, hdim]
  have hLJ : Disjoint L (J.mapSubmodule L) := by
    rw [← hJL, disjoint_iff, ← Submodule.map_inf _ w.injective, hW.disjoint.eq_bot,
      Submodule.map_bot]
  obtain ⟨h', hh', c', hc', hhc'⟩ := exists_sq_scalar_mem_cohenH hdim' hf₁' hf₂' hf₁₂' hpar' hex'
  have hprim' := isPrimitive_cohenH hdim' hf₁' hf₂' hf₁₂' hpar'
  have key := fun (w₀ : V ≃ₗᵢ[ℂ] V) => params_eq_of_map_eq hW hW' hdim hdim' hf₁ hf₂ hf₁₂ hf₁' hf₂'
    hf₁₂' hu₁ hu₂ hn₁ hn₂ h₁₂ hu₁' hu₂' hn₁' hn₂' h₁₂' hs hs' hpar hpar' (w := w₀)
  rcases eq_or_eq_of_perm hW' hdim' hprim' hh' hhc' hc' hL hLJ hperm with hLW | hLW
  · exact key w hLW hle₁ hle₂
  · -- Compose with `s'`.
    have hs'E : s' ∈ E' := Subgroup.mem_sup_right (Subgroup.mem_zpowers s')
    refine key (s' * w) ?_ (fun g hg => ?_) (fun g hg => ?_)
    · rw [map_linMap_mul]
      change L.map _ = _
      rw [hLW]
      exact hmapS (fun x hx => hs'.map_mem' hdim' hu₁' hu₂' hn₁' hn₂' h₁₂' hx) hJW' hdim'
    · have := E'.mul_mem (E'.mul_mem hs'E (hle₁ g hg)) (E'.inv_mem hs'E)
      convert this using 1
      group
    · have := hle₂ _ (E'.mul_mem (E'.mul_mem (E'.inv_mem hs'E) hg) hs'E)
      convert this using 1
      group

end Main

end SymplecticReflectionGroup
