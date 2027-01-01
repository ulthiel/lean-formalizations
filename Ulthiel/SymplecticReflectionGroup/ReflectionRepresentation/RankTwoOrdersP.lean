/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RankTwoOrders
import Mathlib.Tactic.NormNum.Prime

/-!
# Orders of the groups `P₁`, `P₂`, `P₃`

The groups `P₁`, `P₂`, `P₃` of rank two act on `ℝ⁵` with kernel `{±1}`. Their images are extensions
of the diagonal sign matrices of determinant `1` by a group of permutations, which gives the orders
`320`, `1920` and `3840` of [Coh80, Table III]
(`SymplecticReflectionGroup.OrderThree.IsQFrame.card_pModel`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

namespace OrderThree

open Equiv

/-! ### The dihedral group of order `10` -/

theorem card_diffSubgroup : Nat.card diffSubgroup = 10 := by
  classical
  have h : (Finset.univ.filter fun σ : Perm (Fin 5) =>
      ∀ x y : Fin 5, σ x - σ y = x - y ∨ σ x - σ y = y - x).card = 10 := by decide +kernel
  rw [← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

/-- The dihedral group `dihedral5` has order `10`. -/
theorem card_dihedral5 : Nat.card dihedral5 = 10 := by
  have h1 : Nat.card dihedral5 ∣ 10 :=
    card_diffSubgroup ▸ Subgroup.card_dvd_of_le dihedral5_le_diffSubgroup
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : orderOf (finRotate 5) = 5 := orderOf_eq_prime (by decide) (by decide)
  have h2 : orderOf (Equiv.neg (Fin 5)) = 2 := orderOf_eq_prime (by decide) (by decide)
  have h5' : 5 ∣ Nat.card dihedral5 := by
    have := Subgroup.orderOf_dvd_natCard dihedral5 (x := finRotate 5)
      (Subgroup.subset_closure (by simp))
    rwa [h5] at this
  have h2' : 2 ∣ Nat.card dihedral5 := by
    have := Subgroup.orderOf_dvd_natCard dihedral5 (x := Equiv.neg (Fin 5))
      (Subgroup.subset_closure (by simp))
    rwa [h2] at this
  exact Nat.dvd_antisymm h1 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2' h5')

/-! ### The sign matrices -/

variable [FiniteDimensional ℂ V] {a f : V}

/-- The signs with product `1`, as real numbers. -/
def signVec (ε : Fin 5 → ℤˣ) : Fin 5 → ℝ := fun k => ((ε k : ℤ) : ℝ)

theorem isSigns_signVec (ε : Fin 5 → ℤˣ) : IsSigns (signVec ε) := fun k => by
  rcases Int.units_eq_one_or (ε k) with e | e <;> simp [signVec, e]

/-- Different signs give different vectors. -/
theorem signVec_injective : Function.Injective signVec := fun ε δ h => by
  funext k
  have h1 : (((ε k : ℤ) : ℝ)) = ((δ k : ℤ) : ℝ) := congrFun h k
  exact Units.ext (by exact_mod_cast h1)

omit [FiniteDimensional ℂ V] in
/-- `ρ(g)` determines `g` up to sign. -/
theorem IsQFrame.eq_or_eq_neg_mul_of_rho_eq (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {g k : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (hk : ∀ x, J (k x) = k (J x))
    (e : rho (qmat J a f g) = rho (qmat J a f k)) :
    g = k ∨ g = LinearIsometryEquiv.neg ℂ * k := by
  have hm : ∀ y, rho (qmat J a f (k.symm * g)) y = y := fun y => by
    rw [LinearIsometryEquiv.coe_mul, h.rho_comp hV (symm_comm hk) hg, e, h.rho_symm_comp hV hk]
  have hkg : ∀ x, J ((k.symm * g) x) = (k.symm * g) (J x) := fun x => by
    simp [symm_comm hk, hg]
  rcases h.eq_or_eq_neg_of_rho hV hkg hm with h1 | h1
  · left; ext v
    have := congrArg k (h1 v); simpa using this
  · right; ext v
    have := congrArg k (h1 v); simpa using this

/-- The preimage under `ρ` of the diagonal sign matrices of determinant `1` has order `32`. -/
theorem IsQFrame.card_signSet (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    Nat.card (signSet J a f) = 32 := by
  classical
  let E := {ε : Fin 5 → ℤˣ // ∏ k, ε k = 1}
  have hE : Nat.card (Bool × E) = 32 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hex : ∀ ε : E, ∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧
      rho (qmat J a f g) = spm 1 (signVec ε) := fun ε => by
    have hp : ∏ k, signVec ε k = 1 := by
      have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) ε.2
      simpa [signVec] using this
    obtain ⟨g, hg, e⟩ := h.exists_mem_pModel hV (T := ⊤) (A := spm 1 (signVec ε))
      ⟨1, Subgroup.mem_top _, _, isSigns_signVec _, by simp [hp], rfl⟩
    exact ⟨g, hg.1, e⟩
  choose g hgJ hg using hex
  have ha : a ≠ 0 := fun h0 => by have := h.norm_a; rw [h0, norm_zero] at this; simp at this
  have hprod : ∀ ε : E, ∏ k, signVec ε k = 1 := fun ε => by
    have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) ε.2
    simpa [signVec] using this
  let F : Bool × E → signSet J a f := fun p =>
    ⟨if p.1 then g p.2 else LinearIsometryEquiv.neg ℂ * g p.2, by
      split_ifs
      · exact ⟨hgJ _, _, isSigns_signVec _, hprod _, hg _⟩
      · refine ⟨fun x => by simp [hgJ], _, isSigns_signVec _, hprod p.2, ?_⟩
        rw [h.rho_mul hV (fun x => by simp) (hgJ _), rho_qmat_neg, h.rho_refl hV, hg]
        rfl⟩
  have hFrho : ∀ p, rho (qmat J a f (F p : V ≃ₗᵢ[ℂ] V)) = spm 1 (signVec p.2) := fun p => by
    simp only [F]
    split_ifs
    · exact hg _
    · rw [h.rho_mul hV (fun x => by simp) (hgJ _), rho_qmat_neg, h.rho_refl hV, hg]
      rfl
  rw [← hE]
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · rintro ⟨b, ε⟩ ⟨c, δ⟩ e
    have e1 : spm 1 (signVec ε) = spm 1 (signVec δ) := by
      rw [← hFrho (b, ε), ← hFrho (c, δ), e]
    have e2 : ε = δ := Subtype.ext (signVec_injective (funext fun k => by
      have := congrFun (LinearMap.congr_fun e1 fun _ => 1) k
      simp only [spm_apply, mul_one] at this
      exact this))
    subst e2
    have hne : g ε ≠ LinearIsometryEquiv.neg ℂ * g ε := fun e0 => by
      have e1 := congrArg (fun k : V ≃ₗᵢ[ℂ] V => k ((g ε).symm a)) e0
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.coe_neg] at e1
      have e2 : (2 : ℂ) • a = 0 := by
        rw [two_smul]; nth_rewrite 2 [e1]; exact add_neg_cancel a
      exact ha ((smul_eq_zero.mp e2).resolve_left two_ne_zero)
    have e3 := congrArg Subtype.val e
    cases b <;> cases c <;> simp only [F, Bool.false_eq_true, ↓reduceIte] at e3 ⊢
    · exact absurd e3.symm hne
    · exact absurd e3 hne
  · rintro ⟨k, hk, ε, hε, hp, e⟩
    let δ : Fin 5 → ℤˣ := fun j => if ε j = 1 then 1 else -1
    have hδ : signVec δ = ε := funext fun j => by
      rcases hε j with e | e <;> simp [signVec, δ, e]
      norm_num
    have hδp : ∏ j, δ j = 1 := by
      have h1 : ((∏ j, ((δ j : ℤ) : ℝ)) : ℝ) = 1 := by rw [← hp, ← hδ]; rfl
      have h2 : (((∏ j, δ j : ℤˣ) : ℤ) : ℝ) = 1 := by rw [← h1, Units.coe_prod]; push_cast; rfl
      rcases Int.units_eq_one_or (∏ j, δ j) with e | e
      · exact e
      · rw [e] at h2; norm_num at h2
    rcases h.eq_or_eq_neg_mul_of_rho_eq hV hk (hgJ ⟨δ, hδp⟩) (by rw [e, hg, hδ]) with e1 | e1
    · exact ⟨(true, ⟨δ, hδp⟩), Subtype.ext e1.symm⟩
    · exact ⟨(false, ⟨δ, hδp⟩), Subtype.ext e1.symm⟩

/-- **The orders of `P₁`, `P₂`, `P₃`** are `320`, `1920` and `3840` ([Coh80, Table III]). -/
theorem IsQFrame.card_pModel (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    (T : Subgroup (Perm (Fin 5))) : Nat.card (pModel h hV T) = 32 * Nat.card T := by
  obtain ⟨n, hn⟩ := exists_card_pModel h hV
  let B : Subgroup (Perm (Fin 5)) := ⊥
  have h1 := hn B
  have h2 : Nat.card (pModel h hV B) = 32 := by
    rw [← h.card_signSet hV]
    have : (sigHom h hV B).ker = ⊤ := by
      refine eq_top_iff.mpr fun g _ => ?_
      exact Subgroup.mem_bot.mp (Classical.choose_spec (OrderThree.exists_spm h hV B g)).1
    rw [← Nat.card_congr (kerSigEquiv h hV B), this, Subgroup.card_top]
  rw [h2, show Nat.card B = 1 from Subgroup.card_bot, mul_one] at h1
  rw [hn, ← h1]

end OrderThree

end SymplecticReflectionGroup
