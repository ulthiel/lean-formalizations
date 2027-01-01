/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootLineCounts
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime divisors of the stabilizers of roots

For the groups of the systems `Q`, `S₃` and `U` we show that certain primes `p` do not divide the
order of the stabilizer of a root. By counting the root lines orthogonal to the vectors already
fixed, an element of order `p` in the stabilizer fixes further roots, until it fixes a frame and is
trivial.

The proofs are our own.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem cinner_cbasis_left {k : ℕ} (i : Fin k) (w : Fin k → ℍ) : cinner (cbasis i) w = w i := by
  rw [cinner, Finset.sum_eq_single i (fun j _ hj => by simp [cbasis, hj]) (by simp)]
  simp [cbasis]

theorem star_isq' : star isq = isq := by rw [isq, Quaternion.star_coe]

theorem cinner_pv_left {k : ℕ} {l m : Fin k} (hlm : l ≠ m) (u : ℍ) (w : Fin k → ℍ) :
    cinner (pv l m u) w = (w l + w m * star u) * isq := by
  rw [cinner, Finset.sum_eq_add l m hlm (fun j _ hj => by simp [pv, cbasis, hj.1, hj.2])
    (by simp) (by simp), pv_self hlm, pv_right hlm, star_mul, star_isq', add_mul, mul_assoc]

namespace IsRootFrame

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {k : ℕ} {f : Fin k → V} {X : Set (Fin k → ℍ)} {κ : ℕ}
  (h : IsRootFrame J G f X κ) {p : ℕ} (hp : p.Prime) (hκ : ¬ p ∣ κ) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
  (hgp : g ^ p = 1)
include h

theorem apply_of_smul (hg : g ∈ G) {w : Fin k → ℍ} {q : ℍ} (hq : q ≠ 0)
    (hw : g (fcomb J f fun l => q * w l) = fcomb J f fun l => q * w l) :
    g (fcomb J f w) = fcomb J f w := by
  rw [← qsmul_fcomb, J.map_qsmul g (h.comm g hg)] at hw
  have := congrArg (J.qsmul q⁻¹) hw
  rwa [← mul_qsmul, ← mul_qsmul, inv_mul_cancel₀ hq, one_qsmul, one_qsmul] at this

include hp hκ hg hgp

/-- One of the representatives of the root lines orthogonal to fixed vectors is fixed. -/
theorem exists_fixed_rep {A : Set (Fin k → ℍ)} (hA : ∀ a ∈ A, g (fcomb J f a) = fcomb J f a)
    {ι : Type*} {φ : ι → Fin k → ℍ} (hφ : IsRepSystem φ {w ∈ X | ∀ a ∈ A, cinner a w = 0})
    (hι : ¬ p ∣ Nat.card ι) : ∃ i, g (fcomb J f (φ i)) = fcomb J f (φ i) := by
  obtain ⟨w, hw, hwA, hfix⟩ := h.exists_fixed hp hκ hg hgp hA
    (by rwa [h.ncard_coordLines_eq φ hφ.mem hφ.exists_eq hφ.inj])
  obtain ⟨i, q, hq, rfl⟩ := hφ.exists_eq w ⟨hw, hwA⟩
  exact ⟨i, h.apply_of_smul hg hq hfix⟩

/-- If the number of the root lines orthogonal to fixed vectors is at least `2` modulo `p`, two of
their representatives are fixed. -/
theorem exists_two_fixed_rep {A : Set (Fin k → ℍ)}
    (hA : ∀ a ∈ A, g (fcomb J f a) = fcomb J f a)
    {ι : Type*} {φ : ι → Fin k → ℍ} (hφ : IsRepSystem φ {w ∈ X | ∀ a ∈ A, cinner a w = 0})
    (hι : 2 ≤ Nat.card ι % p) : ∃ i j, i ≠ j ∧ g (fcomb J f (φ i)) = fcomb J f (φ i) ∧
      g (fcomb J f (φ j)) = fcomb J f (φ j) := by
  have : Fact p.Prime := ⟨hp⟩
  set L := coordLines J f {w ∈ X | ∀ a ∈ A, cinner a w = 0}
  have hcard : L.ncard = Nat.card ι := h.ncard_coordLines_eq φ hφ.mem hφ.exists_eq hφ.inj
  have hL : L.Finite := Set.finite_of_ncard_ne_zero fun h0 => by
    rw [← hcard, h0, Nat.zero_mod] at hι; omega
  have hgL : ∀ ℓ ∈ L, ℓ.map (linMap g) ∈ L := by
    rintro _ ⟨w, ⟨hw, hwA⟩, rfl⟩
    obtain ⟨w', hw', e⟩ := h.exists_coord (apply_mem_roots2 h.comm hg ((h.mem_iff w).mpr hw))
    refine ⟨w', ⟨hw', fun a ha => ?_⟩, ?_⟩
    · rw [← qinner_fcomb_fcomb h.frame.1, ← e, ← hA a ha, J.qinner_map (h.comm g hg),
        qinner_fcomb_fcomb h.frame.1]
      exact hwA a ha
    · change jline J (fcomb J f w') = _
      rw [← e, map_jline (h.comm g hg)]
  have hmod := ncard_fixed_modEq hgp hL hgL
  have hlt : 1 < {ℓ ∈ L | ℓ.map (linMap g) = ℓ}.ncard := by
    have h1 := Nat.mod_le {ℓ ∈ L | ℓ.map (linMap g) = ℓ}.ncard p
    rw [← show L.ncard % p = _ from hmod, hcard] at h1
    omega
  obtain ⟨ℓ, ⟨hℓ, hfix⟩, ℓ', ⟨hℓ', hfix'⟩, hne⟩ := (Set.one_lt_ncard
    (hL.subset (Set.sep_subset _ _))).mp hlt
  have rep : ∀ ℓ ∈ L, ℓ.map (linMap g) = ℓ → ∃ i, ℓ = jline J (fcomb J f (φ i)) ∧
      g (fcomb J f (φ i)) = fcomb J f (φ i) := by
    rintro _ ⟨w, hw, rfl⟩ hf
    obtain ⟨i, q, hq, rfl⟩ := hφ.exists_eq w hw
    have e : jline J (fcomb J f fun l => q * φ i l) = jline J (fcomb J f (φ i)) := by
      rw [← qsmul_fcomb, jline_qsmul hq]
    refine ⟨i, e, apply_eq_self_of_map_jline_eq h.comm hp hg hgp
      (by rwa [h.card_unitStab _ (hφ.mem i).1]) ?_⟩
    rw [← e]; exact hf
  obtain ⟨i, e, hi⟩ := rep ℓ hℓ hfix
  obtain ⟨j, e', hj⟩ := rep ℓ' hℓ' hfix'
  exact ⟨i, j, fun hij => hne (by rw [e, e', hij]), hi, hj⟩

/-- An element of order `p` which fixes all but one of the frame vectors is trivial. -/
theorem eq_one_of_frame (c : Fin k) (hc : cbasis c ∈ X)
    (hfix : ∀ x, x ≠ c → g (fcomb J f (cbasis x)) = fcomb J f (cbasis x)) : g = 1 := by
  have h1 := h.apply_eq_self_of_orthogonal hp hκ hg hgp (A := {a | ∃ x, x ≠ c ∧ a = cbasis x})
    (by rintro _ ⟨x, hx, rfl⟩; exact hfix x hx) hc
    (by rintro _ ⟨x, hx, rfl⟩; rw [cinner_cbasis_left]; simp [cbasis, hx]) fun w hw => by
      refine ⟨w c, funext fun x => ?_⟩
      by_cases hx : x = c
      · subst hx; simp [cbasis]
      · have := hw _ ⟨x, hx, rfl⟩
        rw [cinner_cbasis_left] at this
        simp [cbasis, hx, this]
  refine h.eq_one_of_fixed hg (A := {a | ∃ x, a = cbasis x}) ?_ fun w hw => funext fun x => ?_
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = c
    · rw [hx, h1]
    · exact hfix x hx
  · have := hw _ ⟨x, rfl⟩
    rwa [cinner_cbasis_left] at this

/-- An element of order `p` which fixes `(eₗ + u eₘ)/√2` and the frame vectors other than `eₗ`
and `eₘ` is trivial. -/
theorem eq_one_of_pv {l m : Fin k} (hlm : l ≠ m) {u : ℍ} (hu : normSq u = 1)
    (hX : pv l m (-u) ∈ X) (h0 : g (fcomb J f (pv l m u)) = fcomb J f (pv l m u))
    (hfix : ∀ x, x ≠ l → x ≠ m → g (fcomb J f (cbasis x)) = fcomb J f (cbasis x)) : g = 1 := by
  have huu : star u * u = 1 := by rw [star_mul_self, hu, Quaternion.coe_one]
  have huu' : u * star u = 1 := by rw [self_mul_star, hu, Quaternion.coe_one]
  have pv0 : ∀ {v : ℍ} {x : Fin k}, x ≠ l → x ≠ m → pv l m v x = 0 := fun h1 h2 => by
    simp [pv, cbasis, h1, h2]
  have h1 := h.apply_eq_self_of_orthogonal hp hκ hg hgp
    (A := insert (pv l m u) {a | ∃ x, x ≠ l ∧ x ≠ m ∧ a = cbasis x})
    (by rintro _ (rfl | ⟨x, hx, hx', rfl⟩); exacts [h0, hfix x hx hx']) hX
    (by
      rintro _ (rfl | ⟨x, hx, hx', rfl⟩)
      · rw [cinner_pv_left hlm, pv_self hlm, pv_right hlm, mul_neg, neg_mul, mul_assoc, huu',
          mul_one, add_neg_cancel, zero_mul]
      · rw [cinner_cbasis_left, pv0 hx hx']) fun w hw => by
      have hw1 := hw _ (Or.inl rfl)
      rw [cinner_pv_left hlm] at hw1
      have hw2 : w l = -(w m * star u) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hw1).resolve_right isq_ne_zero)
      have hw3 : w m = -(w l * u) := by rw [hw2, neg_mul, neg_neg, mul_assoc, huu, mul_one]
      refine ⟨w l * isq⁻¹, funext fun x => ?_⟩
      by_cases hx : x = l
      · subst hx; rw [pv_self hlm, mul_assoc, inv_mul_cancel₀ isq_ne_zero, mul_one]
      by_cases hx' : x = m
      · subst hx'
        rw [pv_right hlm, mul_assoc, ← mul_assoc isq⁻¹, inv_mul_cancel₀ isq_ne_zero, one_mul,
          mul_neg]
        exact hw3
      · have := hw _ (Or.inr ⟨x, hx, hx', rfl⟩)
        rw [cinner_cbasis_left] at this
        rw [this, pv0 hx hx', mul_zero]
  refine h.eq_one_of_fixed hg (A := insert (pv l m (-u)) (insert (pv l m u)
    {a | ∃ x, x ≠ l ∧ x ≠ m ∧ a = cbasis x})) ?_ fun w hw => ?_
  · rintro _ (rfl | rfl | ⟨x, hx, hx', rfl⟩)
    exacts [h1, h0, hfix x hx hx']
  · have hw1 := hw _ (Or.inl rfl)
    have hw2 := hw _ (Or.inr (Or.inl rfl))
    rw [cinner_pv_left hlm] at hw1 hw2
    have hw1 := (mul_eq_zero.mp hw1).resolve_right isq_ne_zero
    have hw2 := (mul_eq_zero.mp hw2).resolve_right isq_ne_zero
    rw [star_neg, mul_neg] at hw1
    have h2 : (2 : ℝ) • w l = 0 := by
      rw [two_smul]; calc w l + w l = (w l + -(w m * star u)) + (w l + w m * star u) := by abel
        _ = 0 := by rw [hw1, hw2, add_zero]
    have hl : w l = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hl, zero_add] at hw2
    have hm : w m = 0 := by
      calc w m = w m * star u * u := by rw [mul_assoc, huu, mul_one]
        _ = 0 := by rw [hw2, zero_mul]
    funext x
    by_cases hx : x = l
    · rw [hx, hl]; rfl
    by_cases hx' : x = m
    · rw [hx', hm]; rfl
    · have := hw _ (Or.inr (Or.inr ⟨x, hx, hx', rfl⟩))
      rwa [cinner_cbasis_left] at this

omit hp hκ in
/-- If an element of order `p` fixes `a` and `c`, and `u ∈ G` fixes `a` and maps `b` to a multiple
of `c`, it is trivial as soon as this holds for the elements fixing `a` and `b`. -/
theorem eq_one_of_conj {a b c : V} {u : V ≃ₗᵢ[ℂ] V} (huG : u ∈ G) (hu : u a = a) {μ : ℍ}
    (hμ0 : μ ≠ 0) (hμ : c = J.qsmul μ (u b))
    (key : ∀ g ∈ G, g ^ p = 1 → g a = a → g b = b → g = 1) (h0 : g a = a) (hi : g c = c) :
    g = 1 := by
  have inv1 : ∀ v, u⁻¹ (u v) = v := fun v => by
    show (u⁻¹ * u) v = v; rw [inv_mul_cancel]; rfl
  have h1 : u⁻¹ * g * u = 1 := by
    refine key _ (G.mul_mem (G.mul_mem (G.inv_mem huG) hg) huG) ?_ ?_ ?_
    · have := conj_pow (i := p) (a := u⁻¹) (b := g)
      rw [inv_inv] at this
      rw [this, hgp, mul_one, inv_mul_cancel]
    · show u⁻¹ (g (u _)) = _
      rw [hu, h0]
      nth_rewrite 1 [← hu]
      rw [inv1]
    · show u⁻¹ (g (u _)) = _
      have h2 : g (u b) = u b := by
        rw [hμ, J.map_qsmul g (h.comm g hg)] at hi
        have := congrArg (J.qsmul μ⁻¹) hi
        rwa [← mul_qsmul, ← mul_qsmul, inv_mul_cancel₀ hμ0, one_qsmul, one_qsmul] at this
      rw [h2, inv1]
  calc g = u * (u⁻¹ * g * u) * u⁻¹ := by group
    _ = 1 := by rw [h1]; group

end IsRootFrame

/-! ### Frame vectors orthogonal to the first one -/

/-- The indices of the representatives `eᵢ`, `(eₗ + u eₘ)/√2` orthogonal to `e₀`. -/
def succIdx {k : ℕ} {P : Set ℍ} : Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × P) →
    Fin (k + 1) ⊕ ({p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} × P)
  | .inl i => .inl i.succ
  | .inr (p, u) => .inr (⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩, u)

theorem succIdx_injective {k : ℕ} {P : Set ℍ} :
    Function.Injective (succIdx : Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × P) → _) := by
  rintro (i | ⟨⟨⟨a, b⟩, hab⟩, u⟩) (j | ⟨⟨⟨a', b'⟩, hab'⟩, u'⟩) e <;> simp [succIdx] at e ⊢
  · exact e
  · exact e

/-- The representatives with index `succIdx i` are orthogonal to the first frame vector. -/
theorem frameRep_succIdx_zero {k : ℕ} {P : Set ℍ}
    (i : Fin k ⊕ ({p : Fin k × Fin k // p.1 < p.2} × P)) :
    frameRep (k + 1) P (succIdx i) 0 = 0 := by
  rcases i with i | ⟨⟨⟨a, b⟩, hab⟩, u⟩
  · simp [succIdx, frameRep, cbasis, (Fin.succ_ne_zero i).symm]
  · simp [succIdx, frameRep, pv, cbasis, (Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm]

/-- Every representative orthogonal to the first frame vector has an index `succIdx i`. -/
theorem exists_succIdx {k : ℕ} {P : Set ℍ} (hP : ∀ u ∈ P, u ≠ 0)
    (i : Fin (k + 1) ⊕ ({p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} × P))
    (hi : frameRep (k + 1) P i 0 = 0) : ∃ i', succIdx i' = i := by
  rcases i with i | ⟨⟨⟨a, b⟩, hab⟩, u⟩
  · have h0 : i ≠ 0 := fun h => by subst h; simp [frameRep, cbasis] at hi
    exact ⟨.inl (i.pred h0), by simp [succIdx]⟩
  · have ha : a ≠ 0 := fun h => (pv_ne_zero_iff hab.ne (hP _ u.2) 0).mpr (Or.inl h.symm) hi
    have hb : b ≠ 0 := fun h => (pv_ne_zero_iff hab.ne (hP _ u.2) 0).mpr (Or.inr h.symm) hi
    exact ⟨.inr (⟨(a.pred ha, b.pred hb), by
      rw [Fin.pred_lt_pred_iff]; exact hab⟩, u), by simp [succIdx]⟩

/-! ### The system `Q` -/

section Stab

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- Representatives of the lines of `Q` orthogonal to the first frame vector. -/
theorem isRepSystem_qLineRep_orthogonal :
    IsRepSystem (qLineRep ∘ fun i => Sum.inl (succIdx i))
      {w ∈ qSet | ∀ a ∈ ({cbasis 0} : Set (Fin 3 → ℍ)), cinner a w = 0} := by
  refine isRepSystem_qLineRep.orthogonal _ _ (Sum.inl_injective.comp succIdx_injective) ?_ ?_
  · rintro i _ rfl
    rw [cinner_cbasis_left]; exact frameRep_succIdx_zero i
  · intro i hi
    have h0 := hi _ rfl
    rw [cinner_cbasis_left] at h0
    rcases i with i | ⟨p, u, v⟩
    · obtain ⟨i', rfl⟩ := exists_succIdx (fun _ => ne_zero_of_mem_phC4) i h0
      exact ⟨i', rfl⟩
    · exact absurd h0 (triVec_ne_zero p u.2 v.2 0)

/-- `5` does not divide the order of the stabilizer of a root of `Q`. -/
theorem IsRootFrame.five_not_dvd_of_qSet [Finite G] {f : Fin 3 → V}
    (h : IsRootFrame J G f qSet 12) : ¬ 5 ∣ Nat.card (fixVec G (fcomb J f (cbasis 0))) := by
  have h5 : Nat.Prime 5 := by norm_num
  have mC : ∀ i, cbasis i ∈ qSet := fun i => ⟨1, normSq.map_one, Or.inl ⟨i, by simp⟩⟩
  refine not_dvd_card_fixVec h5 fun g hg hg5 h0 => ?_
  obtain ⟨i, hi⟩ := h.exists_fixed_rep h5 (by norm_num) hg hg5 (A := {cbasis 0})
    (by rintro _ rfl; exact h0) isRepSystem_qLineRep_orthogonal (by
      simp only [Nat.card_sum, Nat.card_prod, natCard_phC4, Nat.card_fin]
      rw [natCard_lt_pairs, show Fintype.card {p : Fin 2 × Fin 2 // p.1 < p.2} = 1 from by decide]
      norm_num)
  rcases i with i | ⟨⟨⟨a, b⟩, hab⟩, u⟩
  · refine h.eq_one_of_frame h5 (by norm_num) hg hg5 (![2, 1] i) (mC _) fun x hx => ?_
    have hx' : x = 0 ∨ x = i.succ := by clear hi; revert i x; decide
    rcases hx' with rfl | rfl
    exacts [h0, hi]
  · have hab' : a = 0 ∧ b = 1 := by clear hi; revert a b; decide
    obtain ⟨rfl, rfl⟩ := hab'
    refine h.eq_one_of_pv h5 (by norm_num) hg hg5 (l := 1) (m := 2) (by decide)
      (isPhaseGroup_phC4.normSq_eq _ u.2) ⟨1, normSq.map_one, Or.inr (Or.inl ⟨1, 2, -u, by decide,
        by rw [← neg_one_mul]; exact isPhaseGroup_phC4.mul_mem _ isPhaseGroup_phC4.neg_one_mem _
            u.2,
        by simp⟩)⟩ hi fun x h1 h2 => ?_
    have : x = 0 := by revert x; decide
    rw [this, h0]

/-! ### The system `S₃` -/

/-- Representatives of the lines of `S₃` orthogonal to the first frame vector. -/
theorem isRepSystem_s3LineRep_orthogonal :
    IsRepSystem (s3LineRep ∘ fun i => Sum.inl (succIdx i))
      {w ∈ s3Set | ∀ a ∈ ({cbasis 0} : Set (Fin 4 → ℍ)), cinner a w = 0} := by
  refine isRepSystem_s3LineRep.orthogonal _ _ (Sum.inl_injective.comp succIdx_injective) ?_ ?_
  · rintro i _ rfl
    rw [cinner_cbasis_left]; exact frameRep_succIdx_zero i
  · intro i hi
    have h0 := hi _ rfl
    rw [cinner_cbasis_left] at h0
    rcases i with i | ⟨a, b, c⟩
    · obtain ⟨i', rfl⟩ := exists_succIdx (fun _ => ne_zero_of_mem_phQ8) i h0
      exact ⟨i', rfl⟩
    · exact absurd h0 (mul_ne_zero half_ne_zero_q one_ne_zero)

/-- The root lines of `S₃` orthogonal to `e₀` and `(eₗ + u eₘ)/√2`. -/
theorem isRepSystem_s3Set_pv {a b c : Fin 3} (hab : a < b) (hac : c ≠ a) (hbc : c ≠ b) {u : ℍ}
    (hu : u ∈ phQ8) :
    IsRepSystem (![cbasis c.succ, pv a.succ b.succ (-u)] : Fin 2 → Fin 4 → ℍ)
      {w ∈ s3Set | ∀ x ∈ ({cbasis 0, pv a.succ b.succ u} : Set (Fin 4 → ℍ)), cinner x w = 0} := by
  have hlm : a.succ ≠ b.succ := fun h => hab.ne (Fin.succ_injective _ h)
  have hun := normSq_of_mem_phQ8 hu
  have huu' : u * star u = 1 := by rw [self_mul_star, hun, Quaternion.coe_one]
  have huu : star u * u = 1 := by rw [star_mul_self, hun, Quaternion.coe_one]
  have hnu : -u ∈ phQ8 := by
    rw [← neg_one_mul]; exact mul_mem_phQ8' (by simp [phQ8]) hu
  have hc : ∀ {x : Fin 3} {y : Fin 4}, y ≠ x.succ → (cbasis x.succ : Fin 4 → ℍ) y = 0 :=
    fun h => by simp [cbasis, h]
  have hca : a.succ ≠ c.succ := fun h => hac (Fin.succ_injective _ h).symm
  have hcb : b.succ ≠ c.succ := fun h => hbc (Fin.succ_injective _ h).symm
  refine ⟨fun i => ?_, fun w hw => ?_, fun i j q hq => ?_⟩
  · fin_cases i
    · refine ⟨cbasis_mem_s3Set _, ?_⟩
      rintro _ (rfl | rfl)
      · rw [cinner_cbasis_left]; exact hc (Fin.succ_ne_zero c).symm
      · rw [cinner_pv_left hlm]
        change (cbasis c.succ a.succ + cbasis c.succ b.succ * star u) * isq = 0
        rw [hc hca, hc hcb]; simp
    · refine ⟨pv_mem_s3Set hlm hnu, ?_⟩
      rintro _ (rfl | rfl)
      · rw [cinner_cbasis_left]
        change pv a.succ b.succ (-u) 0 = 0
        simp [pv, cbasis, (Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm]
      · rw [cinner_pv_left hlm]
        change (pv a.succ b.succ (-u) a.succ + pv a.succ b.succ (-u) b.succ * star u) * isq = 0
        rw [pv_self hlm, pv_right hlm, mul_neg, neg_mul, mul_assoc, huu', mul_one, add_neg_cancel,
          zero_mul]
  · obtain ⟨i, q, hq, rfl⟩ := isRepSystem_s3LineRep_orthogonal.exists_eq w
      ⟨hw.1, fun x hx => hw.2 x (Or.inl hx)⟩
    have h1 := hw.2 _ (Or.inr rfl)
    rw [cinner_smul_right, cinner_pv_left hlm] at h1
    have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hq)).resolve_right isq_ne_zero
    rcases i with x | ⟨⟨⟨a', b'⟩, hab'⟩, u'⟩
    · change cbasis x.succ a.succ + cbasis x.succ b.succ * star u = 0 at h2
      have hx : x = c := by
        have hx1 : x ≠ a := fun e => by
          subst e
          rw [hc hlm.symm] at h2; simp [cbasis] at h2
        have hx2 : x ≠ b := fun e => by
          subst e
          rw [hc hlm] at h2
          simp only [cbasis, ite_true, one_mul, zero_add] at h2
          rw [h2, mul_zero] at huu'; exact zero_ne_one huu'
        clear h1 h2 hw
        revert a b c x; decide
      subst hx
      exact ⟨0, q, hq, rfl⟩
    · change pv a'.succ b'.succ (u' : ℍ) a.succ + pv a'.succ b'.succ (u' : ℍ) b.succ * star u = 0
        at h2
      have hlm' : a'.succ ≠ b'.succ := fun h => hab'.ne (Fin.succ_injective _ h)
      have hs := pv_ne_zero_iff hlm' (ne_zero_of_mem_phQ8 u'.2)
      have hsu : star u ≠ 0 := star_ne_zero.mpr (ne_zero_of_mem_phQ8 hu)
      have cases3 : (a' = a ∧ b' = b) ∨
          ((a.succ = a'.succ ∨ a.succ = b'.succ) ∧ ¬ (b.succ = a'.succ ∨ b.succ = b'.succ)) ∨
          (¬ (a.succ = a'.succ ∨ a.succ = b'.succ) ∧ (b.succ = a'.succ ∨ b.succ = b'.succ)) := by
        clear h1 h2 hw hs hlm' hc hca hcb hlm hac hbc
        simp only at hab'
        simp only [Fin.succ_inj]
        omega
      rcases cases3 with ⟨rfl, rfl⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [pv_self hlm, pv_right hlm, mul_assoc] at h2
        have h3 : (u' : ℍ) * star u = -1 := by
          have h4 : isq * (1 + (u' : ℍ) * star u) = 0 := by rw [mul_add, mul_one]; exact h2
          exact (neg_eq_of_add_eq_zero_right
            ((mul_eq_zero.mp h4).resolve_left isq_ne_zero)).symm
        have h4 : (u' : ℍ) = -u := by
          calc (u' : ℍ) = u' * star u * u := by rw [mul_assoc, huu, mul_one]
            _ = -u := by rw [h3, neg_one_mul]
        refine ⟨1, q, hq, ?_⟩
        rw [← h4]; rfl
      · rw [not_ne_iff.mp (fun h => h4 ((hs _).mp h)), zero_mul, add_zero] at h2
        exact absurd h2 ((hs _).mpr h3)
      · rw [not_ne_iff.mp (fun h => h3 ((hs _).mp h)), zero_add] at h2
        exact absurd h2 (mul_ne_zero ((hs _).mpr h4) hsu)
  · have e0 : ∀ v : ℍ, pv a.succ b.succ v c.succ = 0 := fun v => by
      simp [pv, cbasis, hca.symm, hcb.symm]
    fin_cases i <;> fin_cases j
    · rfl
    · have := congrFun hq c.succ
      change cbasis c.succ c.succ = q * pv a.succ b.succ (-u) c.succ at this
      rw [e0, mul_zero] at this
      simp [cbasis] at this
    · have := congrFun hq a.succ
      change pv a.succ b.succ (-u) a.succ = q * cbasis c.succ a.succ at this
      rw [pv_self hlm, hc hca, mul_zero] at this
      exact absurd this isq_ne_zero
    · rfl

/-- `5`, `7` and `11` do not divide the order of the stabilizer of a root of `S₃`. -/
theorem IsRootFrame.not_dvd_of_s3Set [Finite G] {f : Fin 4 → V}
    (h : IsRootFrame J G f s3Set 24) {p : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11) :
    ¬ p ∣ Nat.card (fixVec G (fcomb J f (cbasis 0))) := by
  have hpp : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hκ : ¬ p ∣ 24 := by rcases hp with rfl | rfl | rfl <;> norm_num
  have h2p : ¬ p ∣ Nat.card (Fin 2) := by
    rw [Nat.card_fin]; rcases hp with rfl | rfl | rfl <;> norm_num
  refine not_dvd_card_fixVec hpp fun g hg hgp h0 => ?_
  have pvcase : ∀ (a b : Fin 3) (hab : a < b) (u : phQ8),
      g (fcomb J f (pv a.succ b.succ (u : ℍ))) = fcomb J f (pv a.succ b.succ (u : ℍ)) →
      g = 1 := by
    intro a b hab u hfix
    have hlm : a.succ ≠ b.succ := fun h => hab.ne (Fin.succ_injective _ h)
    have hun := normSq_of_mem_phQ8 u.2
    have hnu : -(u : ℍ) ∈ phQ8 := by
      rw [← neg_one_mul]; exact mul_mem_phQ8' (by simp [phQ8]) u.2
    obtain ⟨c, hca, hcb, hc⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧
        ∀ x : Fin 4, x ≠ a.succ → x ≠ b.succ → x = 0 ∨ x = c.succ := by
      clear hlm hfix
      revert a b; decide
    have key : g (fcomb J f (cbasis c.succ)) = fcomb J f (cbasis c.succ) → g = 1 := fun hcfix =>
      h.eq_one_of_pv hpp hκ hg hgp hlm hun (pv_mem_s3Set hlm hnu) hfix fun x h1 h2 => by
        rcases hc x h1 h2 with rfl | rfl
        exacts [h0, hcfix]
    obtain ⟨i, hi⟩ := h.exists_fixed_rep hpp hκ hg hgp
      (A := {cbasis 0, pv a.succ b.succ (u : ℍ)})
      (by rintro _ (rfl | rfl); exacts [h0, hfix]) (isRepSystem_s3Set_pv hab hca hcb u.2) h2p
    fin_cases i
    · exact key hi
    · change g (fcomb J f (pv a.succ b.succ (-(u : ℍ)))) = fcomb J f (pv a.succ b.succ (-(u : ℍ)))
        at hi
      refine key (h.apply_eq_self_of_orthogonal hpp hκ hg hgp
        (A := {cbasis 0, pv a.succ b.succ (u : ℍ), pv a.succ b.succ (-(u : ℍ))})
        (by rintro _ (rfl | rfl | rfl); exacts [h0, hfix, hi]) (cbasis_mem_s3Set _) ?_ ?_)
      · have hz : ∀ {y : Fin 4}, y ≠ c.succ → (cbasis c.succ : Fin 4 → ℍ) y = 0 :=
          fun h => by simp [cbasis, h]
        have h1 : a.succ ≠ c.succ := fun h => hca (Fin.succ_injective _ h).symm
        have h2 : b.succ ≠ c.succ := fun h => hcb (Fin.succ_injective _ h).symm
        rintro _ (rfl | rfl | rfl)
        · rw [cinner_cbasis_left]; exact hz (Fin.succ_ne_zero c).symm
        · rw [cinner_pv_left hlm, hz h1, hz h2]; simp
        · rw [cinner_pv_left hlm, hz h1, hz h2]; simp
      · intro w hw
        have hw0 := hw _ (Or.inl rfl)
        have hw1 := hw _ (Or.inr (Or.inl rfl))
        have hw2 := hw _ (Or.inr (Or.inr rfl))
        rw [cinner_cbasis_left] at hw0
        rw [cinner_pv_left hlm] at hw1 hw2
        have hw1 := (mul_eq_zero.mp hw1).resolve_right isq_ne_zero
        have hw2 := (mul_eq_zero.mp hw2).resolve_right isq_ne_zero
        rw [star_neg, mul_neg] at hw2
        have e2 : (2 : ℝ) • w a.succ = 0 := by
          rw [two_smul]
          calc w a.succ + w a.succ = (w a.succ + w b.succ * star (u : ℍ)) +
                (w a.succ + -(w b.succ * star (u : ℍ))) := by abel
            _ = 0 := by rw [hw1, hw2, add_zero]
        have ha : w a.succ = 0 := (smul_eq_zero.mp e2).resolve_left two_ne_zero
        rw [ha, zero_add] at hw1
        have hb : w b.succ = 0 := (mul_eq_zero.mp hw1).resolve_right
          (star_ne_zero.mpr (ne_zero_of_mem_phQ8 u.2))
        refine ⟨w c.succ, funext fun x => ?_⟩
        by_cases hx : x = c.succ
        · subst hx; simp [cbasis]
        have hxw : w x = 0 := by
          by_cases h1 : x = a.succ
          · rw [h1, ha]
          by_cases h2 : x = b.succ
          · rw [h2, hb]
          rcases hc x h1 h2 with rfl | rfl
          · exact hw0
          · exact absurd rfl hx
        simp [cbasis, hx, hxw]
  obtain ⟨i, j, hij, hi, hj⟩ := h.exists_two_fixed_rep hpp hκ hg hgp (A := {cbasis 0})
    (by rintro _ rfl; exact h0) isRepSystem_s3LineRep_orthogonal (by
      simp only [Nat.card_sum, Nat.card_prod, natCard_phQ8, Nat.card_fin]
      rw [natCard_lt_pairs, show Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 from by decide]
      rcases hp with rfl | rfl | rfl <;> norm_num)
  rcases i with i | ⟨⟨⟨a, b⟩, hab⟩, u⟩
  · rcases j with j | ⟨⟨⟨a, b⟩, hab⟩, u⟩
    · obtain ⟨c, hc⟩ : ∃ c : Fin 4, ∀ x, x ≠ c → x = 0 ∨ x = i.succ ∨ x = j.succ := by
        have hij' : i ≠ j := fun e => hij (by rw [e])
        clear hi hj hij
        revert i j; decide
      refine h.eq_one_of_frame hpp hκ hg hgp c (cbasis_mem_s3Set c) fun x hx => ?_
      rcases hc x hx with rfl | rfl | rfl
      exacts [h0, hi, hj]
    · exact pvcase a b hab u hj
  · exact pvcase a b hab u hi

/-! ### The system `U` -/

theorem fcomb_ext5 (f : Fin 5 → V) (z : Fin 4 → ℍ) (x : ℍ) :
    fcomb J f (ext5 z x) =
      fcomb J (fun i : Fin 4 => f i.castSucc) z + J.qsmul x (f (Fin.last 4)) := by
  simp only [fcomb, Fin.sum_univ_castSucc, ext5_castSucc, ext5_last]

/-- Representatives of the lines of `U` orthogonal to the last frame vector. -/
theorem isRepSystem_uLineRep_orthogonal :
    IsRepSystem (uLineRep ∘ fun i => Sum.inl (Sum.map Fin.castSucc id i))
      {w ∈ uSet | ∀ a ∈ ({cbasis (Fin.last 4)} : Set (Fin 5 → ℍ)), cinner a w = 0} := by
  refine isRepSystem_uLineRep.orthogonal _ _ (Sum.inl_injective.comp
    (Sum.map_injective.mpr ⟨Fin.castSucc_injective _, Function.injective_id⟩)) ?_ ?_
  · rintro i _ rfl
    rw [cinner_cbasis_left]
    rcases i with i | ⟨t, s⟩
    · exact cbasis_of_ne (Fin.castSucc_lt_last i).ne'
    · exact ext5_last _ _
  · intro i hi
    have h0 := hi _ rfl
    rw [cinner_cbasis_left] at h0
    rcases i with (i | ⟨t, s⟩) | ⟨l, t, s⟩
    · have hne : i ≠ Fin.last 4 := fun h => by subst h; simp [uLineRep, cbasis] at h0
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨.inl j, rfl⟩
    · exact ⟨.inr (t, s), rfl⟩
    · rw [uLineRep, ext5_last] at h0
      exact absurd h0 half_ne_zero_q

/-- Representatives of the lines of `U` orthogonal to the first and the last frame vector. -/
theorem isRepSystem_uLineRep_orthogonal_two :
    IsRepSystem (uLineRep ∘ fun i : Fin 3 => Sum.inl (Sum.inl i.succ.castSucc))
      {w ∈ uSet | ∀ a ∈ ({cbasis (Fin.last 4), cbasis (Fin.castSucc 0)} : Set (Fin 5 → ℍ)),
        cinner a w = 0} := by
  refine isRepSystem_uLineRep.orthogonal _ _ (fun i j h => ?_) ?_ ?_
  · exact Fin.succ_injective _ (Fin.castSucc_injective _ (Sum.inl_injective (Sum.inl_injective h)))
  · rintro i _ (rfl | rfl) <;> rw [cinner_cbasis_left]
    · exact cbasis_of_ne (Fin.castSucc_lt_last _).ne'
    · have : (Fin.castSucc 0 : Fin 5) ≠ i.succ.castSucc := fun h =>
        (Fin.succ_ne_zero i) (Fin.castSucc_injective _ h).symm
      simp only [uLineRep, cbasis, this, ite_false]
  · intro i hi
    have h0 := hi _ (Or.inl rfl)
    have h1 := hi _ (Or.inr rfl)
    rw [cinner_cbasis_left] at h0 h1
    rcases i with (i | ⟨t, s⟩) | ⟨l, t, s⟩
    · have hne : i ≠ Fin.last 4 := fun h => by subst h; simp [uLineRep, cbasis] at h0
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      have hj : j ≠ 0 := fun h => by subst h; simp [uLineRep, cbasis] at h1
      exact ⟨j.pred hj, by simp⟩
    · rw [uLineRep, ext5_castSucc] at h1
      exact absurd h1 (sRep_ne_zero _ _ _)
    · rw [uLineRep, ext5_last] at h0
      exact absurd h0 half_ne_zero_q

/-- The stabilizer of the last frame vector is transitive on the root lines of `S₁`. -/
theorem IsRootFrame.exists_fixVec_of_uSet [FiniteDimensional ℂ V] {f : Fin 5 → V} (h
    : IsRootFrame J G f uSet 24)
    {z : Fin 4 → ℍ} (hz : z ∈ sSet) : ∃ u ∈ fixVec G (fcomb J f (cbasis (Fin.last 4))), ∃ μ : ℍ,
      fcomb J f (ext5 z 0) = J.qsmul μ (u (fcomb J f (cbasis (Fin.castSucc 0)))) := by
  set f' : Fin 4 → V := fun i => f i.castSucc
  have hf' : ∀ i j, J.qinner (f' i) (f' j) = if i = j then 1 else 0 := fun i j => by
    rw [h.frame.1]; simp
  have e : ∀ z : Fin 4 → ℍ, fcomb J f (ext5 z 0) = fcomb J f' z := fun z => by
    rw [fcomb_ext5, zero_qsmul, add_zero]
  have hle : reflClosure J (fcomb J f' '' sSet) ≤ fixVec G (fcomb J f (cbasis (Fin.last 4))) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨_, ⟨w, hw, rfl⟩, hg⟩
    have hwU : ext5 w 0 ∈ uSet := by
      obtain ⟨q, hq, b, ⟨i, rfl⟩ | ⟨t, hb⟩, rfl⟩ := hw
      · refine ⟨q, hq, Or.inl ⟨i.castSucc, funext fun j => ?_⟩⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [ext5_last, cbasis_castSucc, ext5_last, mul_zero]
        · rw [ext5_castSucc, cbasis_castSucc, ext5_castSucc]
      · refine ⟨q, hq, Or.inr (Or.inl ⟨t, b, hb, funext fun j => ?_⟩)⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [ext5_last, ext5_last, mul_zero]
        · rw [ext5_castSucc, ext5_castSucc]
    obtain ⟨-, r, hr, hrv⟩ := (h.mem_iff _).mpr hwU
    have hgr : g = r := by
      ext1 v
      rw [hg, hrv, e, qrefl_eq_sub_qproj]
    refine ⟨hgr ▸ hr, ?_⟩
    rw [hg, qrefl_eq_sub_qproj, ← e, qproj_eq_qsmul, qinner_fcomb_fcomb h.frame.1]
    have h0 : cinner (ext5 w 0) (cbasis (Fin.last 4)) = 0 := by
      rw [cinner, Finset.sum_eq_single (Fin.last 4)
        (fun j _ hj => by rw [cbasis_of_ne hj, zero_mul]) (by simp),
        ext5_last, star_zero, mul_zero]
    rw [h0, zero_qsmul, smul_zero, sub_zero]
  obtain ⟨u, hu, -, μ, hμ⟩ := lineOrbit_sSet hf' hz
  refine ⟨u, hle hu, μ, ?_⟩
  rw [e, hμ, cbasis_castSucc, e]

/-- `7` does not divide the order of the stabilizer of a root of `U`. -/
theorem IsRootFrame.seven_not_dvd_of_uSet [FiniteDimensional ℂ V] [Finite G] {f : Fin 5 → V}
    (h : IsRootFrame J G f uSet 24) :
    ¬ 7 ∣ Nat.card (fixVec G (fcomb J f (cbasis (Fin.last 4)))) := by
  have h7 : Nat.Prime 7 := by norm_num
  have h24 : ¬ 7 ∣ 24 := by norm_num
  refine not_dvd_card_fixVec h7 fun g hg hg7 h0 => ?_
  have key : ∀ g ∈ G, g ^ 7 = 1 →
      g (fcomb J f (cbasis (Fin.last 4))) = fcomb J f (cbasis (Fin.last 4)) →
      g (fcomb J f (cbasis (Fin.castSucc 0))) = fcomb J f (cbasis (Fin.castSucc 0)) → g = 1 := by
    intro g hg hg7 h0 h1
    obtain ⟨i, j, hij, hi, hj⟩ := h.exists_two_fixed_rep h7 h24 hg hg7
      (A := {cbasis (Fin.last 4), cbasis (Fin.castSucc 0)})
      (by rintro _ (rfl | rfl); exacts [h0, h1]) isRepSystem_uLineRep_orthogonal_two (by simp)
    obtain ⟨c, hc⟩ : ∃ c : Fin 5, ∀ x, x ≠ c → x = Fin.last 4 ∨ x = Fin.castSucc 0 ∨
        x = i.succ.castSucc ∨ x = j.succ.castSucc := by
      clear hi hj
      revert i j; decide
    refine h.eq_one_of_frame h7 h24 hg hg7 c (cbasis_mem_uSet c) fun x hx => ?_
    rcases hc x hx with rfl | rfl | rfl | rfl
    exacts [h0, h1, hi, hj]
  obtain ⟨i, hi⟩ := h.exists_fixed_rep h7 h24 hg hg7 (A := {cbasis (Fin.last 4)})
    (by rintro _ rfl; exact h0) isRepSystem_uLineRep_orthogonal (by
      rw [natCard_s1LineRep]; norm_num)
  obtain ⟨z, hz, e⟩ : ∃ z ∈ sSet, (uLineRep ∘ fun i => Sum.inl (Sum.map Fin.castSucc id i)) i =
      ext5 z 0 := by
    rcases i with i | ⟨t, s⟩
    · exact ⟨_, isRepSystem_s1LineRep.mem (.inl i), cbasis_castSucc i⟩
    · exact ⟨_, isRepSystem_s1LineRep.mem (.inr (t, s)), rfl⟩
  rw [e] at hi
  obtain ⟨u, ⟨huG, hu⟩, μ, hμ⟩ := h.exists_fixVec_of_uSet hz
  have hμ0 : μ ≠ 0 := fun h1 => by
    have hm : ext5 z 0 ∈ uSet := e ▸ (isRepSystem_uLineRep_orthogonal.mem i).1
    exact h.ne_zero hm (by rw [hμ, h1, zero_qsmul])
  exact h.eq_one_of_conj hg hg7 huG hu hμ0 hμ key h0 hi

end Stab

end SymplecticReflectionGroup
