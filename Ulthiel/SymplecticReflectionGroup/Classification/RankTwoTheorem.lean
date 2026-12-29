/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoDicyclic

/-!
# The imprimitive symplectic reflection groups of rank two

Cohen's Theorem 2.6 lists the imprimitive irreducible proper groups of rank two in Table I
[Coh80, Theorem 2.6]. This file assembles the cases `K = C_m, D_m, T, O, I` into one theorem.

`SymplecticReflectionGroup.IsCohenRankTwo` is the corrected list of groups of pairs: Waldron's
groups `G_m(a, b, r)` and the groups `(D_m, H, inversion)` with `C_m ⊆ H ⊄ C_{2m}` for `K = D_m`,
and the proper groups found for `K = T, O, I`. Every member is a symplectically irreducible proper
symplectic reflection group (`SymplecticReflectionGroup.isCohenRankTwo_proper`), and every
symplectically irreducible symplectic reflection group with a system of imprimitivity of two
quaternionic lines is complex or conjugate to a member (`SymplecticReflectionGroup.cohen_rankTwo`).

Used for the classification (`SymplecticReflectionGroup.classification`) and for the list of all
groups (`SymplecticReflectionGroup.cohen_classification`).

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

/-! ### The corrected list -/

/-- **The corrected list of Cohen's Table I** [Coh80, Theorem 2.6, Table I], as groups of pairs:
* `G_m(a, b, r)` for `m ≥ 2`, `a ≤ b`, `a, b ∣ m`, `gcd(a, b) = 1`, and `r = 2ab`, or `r = ab`
  with `ab` odd, except `G_m(1, m, 2m)` [Wal25, Equation (5.34)];
* `(D_m, H, inversion)` for `m ≥ 2` and `C_m ⊆ H ⊆ D_m`, `H ⊄ C_{2m}`;
* `G(T, C₂, c_{o₀})`, `G(T, D₂, inversion)`, `G(T, T, 1)`;
* `G(O, C₂, 1)`, `G(O, D₂, 1)`, `G(O, T, 1)`, `G(O, O, 1)`;
* `G(I, 1, α)`, `G(I, C₂, 1)`, `G(I, C₂, α)`, `G(I, I, 1)`. -/
def IsCohenRankTwo (B : Subgroup (ℍˣ × ℍˣ)) : Prop :=
  (∃ m a b r : ℕ, 2 ≤ m ∧ 0 < a ∧ a ≤ b ∧ a ∣ m ∧ b ∣ m ∧ Nat.Coprime a b ∧
    (r = 2 * (a * b) ∨ (r = a * b ∧ Odd (a * b))) ∧ ¬ (b = m ∧ r = 2 * m) ∧
    B = dicPairs m a b r) ∨
  (∃ (m : ℕ) (H : Subgroup ℍˣ) (hn : ∀ t ∈ dicyclicQ m, ∀ h ∈ H, t * h * t⁻¹ ∈ H)
    (hc : ∀ x ∈ dicyclicQ m, ∀ y ∈ dicyclicQ m, x * y * x⁻¹ * y⁻¹ ∈ H),
    2 ≤ m ∧ cyclicQ m ≤ H ∧ H ≤ dicyclicQ m ∧ ¬ H ≤ cyclicQ (2 * m) ∧
      B = khPairs (dicyclicQ m) H hn hc) ∨
  B = signedGraph o₀u ∨ B = tD2Pairs ∨ B = tTPairs ∨
  B = signedGraphK cohenO 1 ∨ B = dPairs ∨
  (∃ hn hc, B = khPairs cohenO cohenT hn hc) ∨ (∃ hn hc, B = khPairs cohenO cohenO hn hc) ∨
  B = galPairs ∨ B = signedGraphK cohenI 1 ∨ B = galPairsC2 ∨
  (∃ hn hc, B = khPairs cohenI cohenI hn hc)

theorem swap_mem_of_isCohenRankTwo {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwo B) :
    ∀ p ∈ B, p.swap ∈ B := by
  rcases hB with ⟨m, a, b, r, -, -, -, -, -, -, -, -, rfl⟩ | ⟨m, H, hn, hc, -, -, -, -, rfl⟩ |
    rfl | rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · exact swap_mem_dicPairs m a b r
  · exact swap_mem_khPairs
  · exact swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq
  · exact swap_mem_tD2Pairs
  · exact swap_mem_tTPairs
  · exact swap_mem_signedGraphK_one neg_one_mem_cohenO
  · exact swap_mem_dPairs
  · exact swap_mem_khPairs
  · exact swap_mem_khPairs
  · exact swap_mem_galPairs
  · exact swap_mem_signedGraphK_one neg_one_mem_cohenI
  · exact swap_mem_galPairsC2
  · exact swap_mem_khPairs

/-! ### Irreducibility -/

/-- If `L = {x : (x, x⁻¹) ∈ A}` generates `K`, then `L_α` generates `K` for the corresponding
`(K, H, α)`. -/
theorem closure_reflSystem_eq_top {A : Subgroup (ℍˣ × ℍˣ)} {K H : Subgroup ℍˣ}
    [(H.subgroupOf K).Normal] {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hAeq : cohenPairs K H α = A)
    (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    Subgroup.closure (reflSystem K H α) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨k, hk⟩ -
  have hk' := hgen hk
  have hL : {x | (x, x⁻¹) ∈ A} = K.subtype '' reflSystem K H α := by
    ext x
    constructor
    · intro hx
      have hxK : x ∈ K := hfst ▸ ⟨_, hx, rfl⟩
      refine ⟨⟨x, hxK⟩, ?_, rfl⟩
      rw [← hAeq] at hx
      obtain ⟨_, _, h⟩ := hx
      exact h.symm
    · rintro ⟨y, hy, rfl⟩
      rw [← hAeq]
      exact ⟨y.2, (y⁻¹).2, hy.symm⟩
  rw [hL, ← MonoidHom.map_closure] at hk'
  obtain ⟨y, hy, hyk⟩ := hk'
  have : y = ⟨k, hk⟩ := Subtype.ext hyk
  rwa [← this]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])

include hfr in
/-- **Irreducibility of `G(A)`** [Coh80, Notation 2.1]. If `L` generates the finite first projection
`K` of `A` and `K ≠ C₁, C₂`, then `G(A)` is symplectically irreducible. -/
theorem isSymplecticallyIrreducible_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K)
    (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) (hK : ∃ x ∈ K, x ≠ 1 ∧ x ≠ -1) :
    IsSymplecticallyIrreducible J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨H, hN, α, hα, -, -, hAeq⟩ := exists_cohenPairs_eq_of A hA K hfst
  have := isSymplecticallyIrreducible_cohenGroup hfr hα
    (closure_reflSystem_eq_top hfst hAeq hgen) hK
  rwa [cohenGroup, pairGroup_congr (hA' := hA) hAeq] at this

/-! ### The groups of the list are proper -/

theorem kD_ne_one : kD ≠ 1 ∧ kD ≠ -1 := by
  refine ⟨fun h => kD_not_mem 1 (h ▸ one_mem _), fun h => kD_not_mem 2 ?_⟩
  rw [h, mem_cyclicQ_two_iff]
  exact Or.inr rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- The data needed for the members of the list: the first projection, generation by `L`, and an
element other than `±1`. -/
theorem exists_data_of_isCohenRankTwo {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwo B) :
    ∃ K : Subgroup ℍˣ, Finite K ∧ B.map (MonoidHom.fst ℍˣ ℍˣ) = K ∧
      K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ B} ∧ ∃ x ∈ K, x ≠ 1 ∧ x ≠ -1 := by
  have hall : ∀ {K : Subgroup ℍˣ} {B : Subgroup (ℍˣ × ℍˣ)}, (∀ x ∈ K, (x, x⁻¹) ∈ B) →
      K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ B} := fun h x hx => Subgroup.subset_closure (h x hx)
  have hiO : iu ∈ cohenO := cohenT_le_cohenO iu_mem_cohenT
  rcases hB with ⟨m, a, b, r, hm, -, -, -, -, hcop, -, -, rfl⟩ | ⟨m, H, hn, hc, hm, -, -, -, rfl⟩ |
    rfl | rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · have hm0 : 0 < m := by omega
    exact ⟨_, finite_dicyclicQ hm0, map_fst_dicPairs hm0 hcop, dicyclicQ_le_closure_L hm0 hcop,
      kD, kD_mem m, kD_ne_one⟩
  · have hm0 : 0 < m := by omega
    exact ⟨_, finite_dicyclicQ hm0, map_fst_khPairs,
      hall fun x hx => ⟨hx, inv_mem hx, by simp⟩, kD, kD_mem m, kD_ne_one⟩
  · refine ⟨_, inferInstance, map_fst_signedGraph _,
      cohenT_le_closure_graphPairs.trans (Subgroup.closure_mono ?_), iu, iu_mem_cohenT, iu_ne_one⟩
    intro x hx
    obtain ⟨h1, h2⟩ := mem_graphPairs.mp hx
    exact ⟨h1, Or.inl h2⟩
  · exact ⟨_, inferInstance, map_fst_tD2Pairs,
      hall fun x hx => ⟨hx, cohenT.inv_mem hx, by simp⟩, iu, iu_mem_cohenT, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_tTPairs, hall fun x hx => ⟨hx, cohenT.inv_mem hx⟩,
      iu, iu_mem_cohenT, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_signedGraphK _ _, cohenO_le_closure_signedGraphK,
      iu, hiO, iu_ne_one⟩
  · refine ⟨_, inferInstance, map_fst_dPairs, cohenO_le_of_sq
      fun x hx _ h => Subgroup.subset_closure ⟨hx, cohenO.inv_mem hx, ?_⟩, iu, hiO, iu_ne_one⟩
    have : x⁻¹ * x⁻¹ = -1 := by
      rw [← mul_inv_rev]
      exact inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, Units.val_mul, h, Units.val_neg, Units.val_one]; simp))
    simp only
    rw [this]; exact neg_one_mem_dicyclicQ_two
  · exact ⟨_, inferInstance, map_fst_khPairs,
      hall fun x hx => ⟨hx, inv_mem hx, by simp⟩, iu, hiO, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_khPairs,
      hall fun x hx => ⟨hx, inv_mem hx, by simp⟩, iu, hiO, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_galPairs,
      cohenI_le_closure_of_mem swap_mem_galPairs map_fst_galPairs iu_mem_galPairs iu_ne_one.1
        iu_ne_one.2, iu, iu_mem_cohenI, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_signedGraphK _ _,
      cohenI_le_closure_of_mem (swap_mem_signedGraphK_one neg_one_mem_cohenI)
        (map_fst_signedGraphK _ _)
        (⟨iu_mem_cohenI, Or.inr (by simp [iu_inv])⟩ : (iu, iu⁻¹) ∈ signedGraphK cohenI 1)
        iu_ne_one.1 iu_ne_one.2, iu, iu_mem_cohenI, iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_galPairsC2,
      cohenI_le_closure_of_mem swap_mem_galPairsC2 map_fst_galPairsC2
        (galPairs_le_galPairsC2 iu_mem_galPairs) iu_ne_one.1 iu_ne_one.2, iu, iu_mem_cohenI,
      iu_ne_one⟩
  · exact ⟨_, inferInstance, map_fst_khPairs,
      hall fun x hx => ⟨hx, inv_mem hx, by simp⟩, iu, iu_mem_cohenI,
      iu_ne_one⟩

include hfr in
/-- **The groups of the corrected list are proper** [Coh80, Theorem 2.6, Table I]. Every member
of `IsCohenRankTwo` gives a symplectically irreducible symplectic reflection group which is not
complex. -/
theorem isCohenRankTwo_proper [FiniteDimensional ℂ V] {B : Subgroup (ℍˣ × ℍˣ)}
    (hB : IsCohenRankTwo B) (hB' : ∀ p ∈ B, p.swap ∈ B) :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ B hB') ∧
    IsSymplecticallyIrreducible J (linMaps (pairGroup J e₁ e₂ B hB' : Set (V ≃ₗᵢ[ℂ] V))) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ B hB' : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨K, hKfin, hfst, hgen, hK⟩ := exists_data_of_isCohenRankTwo hB
  refine ⟨isSymplecticReflectionGroup_pairGroup hfr hB' hfst hgen,
    isSymplecticallyIrreducible_pairGroup hfr hB' hfst hgen hK, ?_⟩
  have hiO : iu ∈ cohenO := cohenT_le_cohenO iu_mem_cohenT
  have hjO : ju ∈ cohenO := cohenT_le_cohenO ju_mem_cohenT
  rcases hB with ⟨m, a, b, r, hm, ha, hab, ham, hbm, hcop, hr, hex, rfl⟩ |
    ⟨m, H, hn, hc, hm, hmH, -, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ |
    rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · exact (dicPairs_proper hfr hm ha hab ham hbm hcop (hr.imp id And.left) hex).2
  · exact (khPairs_dicyclicQ_proper hfr hm hmH).2
  · exact not_isComplex_of_neg_one_mem hfr _ (map_fst_signedGraph _) iu_mem_cohenT ju_mem_cohenT
      ⟨neg_one_mem_of iu_mem_cohenT, Or.inr (by simp)⟩
  · exact not_isComplex_of_neg_one_mem hfr _ map_fst_tD2Pairs iu_mem_cohenT ju_mem_cohenT
      ⟨neg_one_mem_of iu_mem_cohenT, cohenT.one_mem, by simpa using neg_one_mem_dicyclicQ_two⟩
  · exact not_isComplex_of_neg_one_mem hfr _ map_fst_tTPairs iu_mem_cohenT ju_mem_cohenT
      ⟨neg_one_mem_of iu_mem_cohenT, cohenT.one_mem⟩
  · exact (signedGraphK_cohenO_proper hfr).2
  · exact (dPairs_proper hfr).2
  · exact (khPairs_proper hfr hiO hjO (cohenT_le_cohenO.trans le_rfl |> fun _ =>
      neg_one_mem_of iu_mem_cohenT)).2
  · exact (khPairs_proper hfr hiO hjO neg_one_mem_cohenO).2
  · exact (galPairs_proper hfr).2
  · exact (signedGraphK_cohenI_proper hfr).2
  · exact (galPairsC2_proper hfr).2
  · exact (khPairs_proper hfr iu_mem_cohenI ju_mem_cohenI neg_one_mem_cohenI).2

/-! ### Classification -/

/-- The conclusion of the classification for a group of pairs `A`. -/
def CohenRankTwoConcl (J : QuaternionicStructure V) (e₁ e₂ : V) (A : Subgroup (ℍˣ × ℍˣ))
    (hA : ∀ p ∈ A, p.swap ∈ A) : Prop :=
  IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) ∨
  ∃ (B : Subgroup (ℍˣ × ℍˣ)) (hB : ∀ p ∈ B, p.swap ∈ B), IsCohenRankTwo B ∧
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔ g ∈ pairGroup J e₁ e₂ A hA

theorem concl_of_conj {A A' : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {hA' : ∀ p ∈ A', p.swap ∈ A'} {u : V ≃ₗᵢ[ℂ] V} (hu : ∀ x, J (u x) = u (J x))
    (h : ∀ g, u * g * u⁻¹ ∈ pairGroup J e₁ e₂ A' hA' ↔ g ∈ pairGroup J e₁ e₂ A hA)
    (hc : CohenRankTwoConcl J e₁ e₂ A' hA') : CohenRankTwoConcl J e₁ e₂ A hA := by
  rcases hc with hc | ⟨B, hB, hBl, w, hw, hwg⟩
  · exact Or.inl (isComplex_of_conj hu h hc)
  · obtain ⟨v, hv, hvg⟩ := conj_trans' hu hw h hwg
    exact Or.inr ⟨B, hB, hBl, v, hv, hvg⟩

theorem concl_of_eq {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    (h : IsCohenRankTwo A) : CohenRankTwoConcl J e₁ e₂ A hA :=
  Or.inr ⟨A, hA, h, 1, fun _ => rfl, fun g => by simp⟩

theorem concl_of_conj_mem {A B : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {hB : ∀ p ∈ B, p.swap ∈ B} (h : IsCohenRankTwo B)
    (hw : ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔ g ∈ pairGroup J e₁ e₂ A hA) :
    CohenRankTwoConcl J e₁ e₂ A hA :=
  Or.inr ⟨B, hB, h, hw⟩

include hfr in
/-- The classification for the standard groups `D_m`, `T`, `O`, `I`. -/
theorem concl_of_std [FiniteDimensional ℂ V] {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K)
    (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A})
    (hK : (∃ m, 2 ≤ m ∧ K = dicyclicQ m) ∨ K = cohenT ∨ K = cohenO ∨ K = cohenI) :
    CohenRankTwoConcl J e₁ e₂ A hA := by
  rcases hK with ⟨m, hm, rfl⟩ | rfl | rfl | rfl
  · rcases classification_cohenD hfr hm hA hfst hgen with hc | ⟨a, b, r, ha, hab, ham, hbm, hcop,
      hr, hex, hw⟩ | ⟨H, hn, hc, hmH, hHK, hHC, he⟩
    · exact Or.inl hc
    · exact concl_of_conj_mem (Or.inl ⟨m, a, b, r, hm, ha, hab, ham, hbm, hcop, hr, hex, rfl⟩) hw
    · subst he
      exact concl_of_eq (Or.inr (Or.inl ⟨m, H, hn, hc, hm, hmH, hHK, hHC, rfl⟩))
  · rcases classification_cohenT hfr hA hfst hgen with ⟨w, hw, hwg⟩ | hw | rfl | rfl
    · exact Or.inl (isComplex_of_conj hw hwg (isComplex_pairGroup_of_conj hfr o₀u_sq _
        fun _ hp => (mem_graphPairs.mp hp).2))
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inl rfl))) hw
    · exact concl_of_eq (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact concl_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases classification_cohenO hfr hA hfst hgen with ⟨w, hw, hwg⟩ | ⟨w, hw, hwg⟩ | hw | hw |
      ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩
    · exact Or.inl (isComplex_of_conj hw hwg (isComplex_pairGroup_of_conj hfr o₀u_sq _
        fun _ hp => (mem_graphPairsO.mp hp).2))
    · -- `G(O, 1, ε)` is conjugate to `G(T, C₂, c_{o₀})`.
      obtain ⟨u, hu, hug⟩ := conj_sgnPairs_signedGraph hfr
      have hu' : ∀ x, J (u⁻¹ x) = u⁻¹ (J x) := fun x => by
        change J (u.symm x) = u.symm (J x)
        apply u.injective
        rw [← hu, u.apply_symm_apply, u.apply_symm_apply]
      have hug' : ∀ g, u⁻¹ * g * u⁻¹⁻¹ ∈ pairGroup J e₁ e₂ (signedGraph o₀u)
          (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq) ↔
            g ∈ pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs := fun g => by
        rw [← hug]; group
      obtain ⟨v, hv, hvg⟩ := conj_trans' hw hu' hwg hug'
      exact concl_of_conj_mem (Or.inr (Or.inr (Or.inl rfl))) ⟨v, hv, hvg⟩
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hw
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hw
    · exact concl_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hn, hc, rfl⟩))))))))
    · exact concl_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hn, hc, rfl⟩)))))))))
  · rcases classification_cohenI hfr hA hfst hgen with hc | hw | hw | hw | ⟨hn, hc, rfl⟩
    · exact Or.inl hc
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))) hw
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl rfl))))))))))) hw
    · exact concl_of_conj_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) hw
    · exact concl_of_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨hn, hc, rfl⟩))))))))))))

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- Conjugating both entries by `r` moves the first projection `K` to `r K r⁻¹` and keeps the
generation by `L`. -/
theorem map_conjPair_facts {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {K : Subgroup ℍˣ}
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A})
    (r : ℍˣ) :
    (∀ p ∈ A.map (conjPair r r), p.swap ∈ A.map (conjPair r r)) ∧
    (A.map (conjPair r r)).map (MonoidHom.fst ℍˣ ℍˣ) = K.map (MulAut.conj r).toMonoidHom ∧
    K.map (MulAut.conj r).toMonoidHom ≤
      Subgroup.closure {x | (x, x⁻¹) ∈ A.map (conjPair r r)} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.swap, hA q hq, rfl⟩
  · rw [← hfst, Subgroup.map_map, Subgroup.map_map]
    rfl
  · rw [Subgroup.map_le_iff_le_comap]
    refine hgen.trans ((Subgroup.closure_le _).mpr fun x hx => ?_)
    refine Subgroup.subset_closure ⟨(x, x⁻¹), hx, ?_⟩
    change (r * x * r⁻¹, r * x⁻¹ * r⁻¹) = (r * x * r⁻¹, (r * x * r⁻¹)⁻¹)
    simp [mul_assoc]

include hfr in
/-- **Classification of the groups of pairs** [Coh80, Theorem 2.6]. If `L` generates the finite
first projection of `A`, then `G(A)` is complex or conjugate to a member of the corrected list. -/
theorem cohenRankTwoConcl [FiniteDimensional ℂ V] {A : Subgroup (ℍˣ × ℍˣ)}
    (hA : ∀ p ∈ A, p.swap ∈ A) {K : Subgroup ℍˣ} [Finite K]
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    CohenRankTwoConcl J e₁ e₂ A hA := by
  -- Move `K` to a standard group by a conjugation `r` of norm `1`.
  have hmove : ∀ (r : ℍˣ) (K₀ : Subgroup ℍˣ), K.map (MulAut.conj r).toMonoidHom = K₀ →
      ((∃ m, 2 ≤ m ∧ K₀ = dicyclicQ m) ∨ K₀ = cohenT ∨ K₀ = cohenO ∨ K₀ = cohenI) →
      CohenRankTwoConcl J e₁ e₂ A hA := by
    intro r K₀ hr hK₀
    obtain ⟨r', hr', hrr⟩ := exists_norm_one_conj r
    obtain ⟨hA', hfst', hgen'⟩ := map_conjPair_facts hA hfst hgen r'
    rw [hrr, hr] at hfst' hgen'
    obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hA hr' hr'
      (by rw [inv_mul_cancel]; exact A.one_mem) hA'
    exact concl_of_conj hw hwg (concl_of_std hfr hA' hfst' hgen' hK₀)
  rcases finite_subgroup_quaternion K with ⟨r, hr⟩ | ⟨r, m, hm, hr⟩ | hcard
  · -- Cyclic `K`: complex.
    obtain ⟨H, hN, α, hα, -, -, hAeq⟩ := exists_cohenPairs_eq_of A hA K hfst
    have := isComplex_cohenGroup_of_conj_cyclicQ hfr hα hr (J := J)
    rw [cohenGroup, pairGroup_congr (hA' := hA) hAeq] at this
    exact Or.inl this
  · exact hmove r _ hr (Or.inl ⟨m, hm, rfl⟩)
  · by_cases hst : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
        K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m
    · rcases hcard with h | h | h
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenT hst cohenT_not_conj (by rw [h, card_cohenT])
        exact hmove r _ hr (Or.inr (Or.inl rfl))
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenO hst cohenO_not_conj (by rw [h, card_cohenO])
        exact hmove r _ hr (Or.inr (Or.inr (Or.inl rfl)))
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenI hst cohenI_not_conj (by rw [h, card_cohenI])
        exact hmove r _ hr (Or.inr (Or.inr (Or.inr rfl)))
    · push Not at hst
      obtain ⟨r, m, hrm⟩ := hst
      by_cases hc : K.map (MulAut.conj r).toMonoidHom = cyclicQ m
      · obtain ⟨H, hN, α, hα, -, -, hAeq⟩ := exists_cohenPairs_eq_of A hA K hfst
        have := isComplex_cohenGroup_of_conj_cyclicQ hfr hα hc (J := J)
        rw [cohenGroup, pairGroup_congr (hA' := hA) hAeq] at this
        exact Or.inl this
      · have hd := hrm hc
        -- `|K| ≥ 24` forces `m ≥ 2`.
        have hm : 2 ≤ m := by
          by_contra hm
          push Not at hm
          have hcK : Nat.card (K.map (MulAut.conj r).toMonoidHom) = Nat.card K :=
            Nat.card_congr (Subgroup.equivMapOfInjective K _
              (MulAut.conj r).injective).toEquiv.symm
          rw [hd] at hcK
          exact card_dicyclicQ_ne_of_le (m := m) (by omega) (by rw [hcK]; omega)
        exact hmove r _ hd (Or.inl ⟨m, hm, rfl⟩)

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `L_α` generates `K`, then the `x` with `(x, x⁻¹)` in the group of pairs of `(K, H, α)`
generate `K`. -/
theorem le_closure_of_reflSystem {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hgen : Subgroup.closure (reflSystem K H α) = ⊤) :
    K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ cohenPairs K H α} := by
  intro k hk
  have h1 : (⟨k, hk⟩ : K) ∈ Subgroup.closure (reflSystem K H α) := by rw [hgen]; trivial
  have h2 := Subgroup.mem_map_of_mem K.subtype h1
  rw [MonoidHom.map_closure] at h2
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2, (y⁻¹).2, hy.symm⟩

/-- **The imprimitive symplectic reflection groups of rank two** [Coh80, Theorem 2.6, Table I],
corrected. Let `G` be a symplectically irreducible symplectic reflection group with a system of
imprimitivity of two quaternionic lines. Then `G` is complex, or `G` is conjugate, by a
transformation commuting with `J`, to the group `G(B)` of a member `B` of the corrected list
`IsCohenRankTwo` with respect to a quaternionic frame. -/
theorem cohen_rankTwo [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {𝒲 : Set (Submodule ℂ V)} [Fintype 𝒲] (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) (hn : Fintype.card 𝒲 = 2) :
    IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ∨
    ∃ e₁ e₂ : V, J.IsFrame ![e₁, e₂] ∧ ∃ (B : Subgroup (ℍˣ × ℍˣ)) (hB : ∀ p ∈ B, p.swap ∈ B),
      IsCohenRankTwo B ∧ ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧
        ∀ g, w * g * w⁻¹ ∈ pairGroup J e₁ e₂ B hB ↔ g ∈ G := by
  obtain ⟨e₁, e₂, K, H, hN, α, hα, hfr, hKfin, -, hgen, rfl⟩ := eq_cohenGroup hG hirr h𝒲 h𝒲J hn
  rcases cohenRankTwoConcl hfr (swap_mem_cohenPairs hα) map_fst_cohenPairs
      (le_closure_of_reflSystem hgen) with hc | ⟨B, hB, hBl, w, hw, hwg⟩
  · exact Or.inl hc
  · exact Or.inr ⟨e₁, e₂, hfr, B, hB, hBl, w, hw, hwg⟩

end SymplecticReflectionGroup
