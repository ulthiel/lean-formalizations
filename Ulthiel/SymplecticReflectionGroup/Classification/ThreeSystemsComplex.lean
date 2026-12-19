/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ThreeSystemsS

/-!
# Quaternionic `3`-systems: configuration or complex form

Let `R` be a quaternionic `3`-system, `a ∈ R`, and `B = {a} ∪ nbr a`, where `nbr a` consists of
the roots `b` with `2 ⟨a, b⟩ = -1`. If two values `2 ⟨b, c⟩`, `2 ⟨b, d⟩` with `b, c, d ∈ nbr a`
do not commute, then `R` contains the configuration of the system of `36` lines
(`SymplecticReflectionGroup.IsThreeSystem.exists_isSConfig_of_not_commute`). Otherwise all values
commute (`SymplecticReflectionGroup.IsThreeSystem.commute_of_local`), so they commute with a
non-real quaternion `t`: a value that is a sixth root of unity, or `i` if all values are real.
The quaternions commuting with `t` form a copy of `ℂ`, and the additive span `W` of the vectors
`z • g` with `z t = t z` and `g ∈ B` is a complex form: all inner products of vectors of `W`
commute with `t` (`SymplecticReflectionGroup.commute_qinner_closure`).

Every root `d` that is not orthogonal to `B` is a unit multiple of a vector of `W`: if
`⟨a, d⟩ ≠ 0`, then `d` is a unit multiple of `a` or of a neighbour of `a`; if `d ⊥ a` and
`⟨b, d⟩ ≠ 0` for some `b ∈ nbr a`, then `r_d b ∈ nbr a` and `d` is a unit multiple of
`b - r_d b` (`SymplecticReflectionGroup.IsThreeSystem.exists_qsmul_of_qinner_ne_zero`). Thus, if
`R` is indecomposable, every root is a unit multiple of a vector of the complex form `W`
(`SymplecticReflectionGroup.IsThreeSystem.isSConfig_or_complex`).

Used for the case of angles in `{0, 1/4, 1}` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which leads to the systems `S₁` and
`U`. The arguments are our own.
-/

@[expose] public section

open Quaternion QuaternionicStructure

namespace SymplecticReflectionGroup

/-! ### The centralizer of a non-real quaternion -/

theorem commute_coe (r : ℝ) (t : ℍ) : Commute (r : ℍ) t := Quaternion.coe_commute r t

theorem commute_star_left {x t : ℍ} (h : Commute x t) : Commute (star x) t := by
  have e : star t = ((2 * t.re : ℝ) : ℍ) - t := by rw [← Quaternion.self_add_star']; abel
  have h' : Commute (star x) (star t) := by
    have := h.star_star; exact this
  rw [e] at h'
  have := (commute_coe (2 * t.re) (star x)).symm.sub_right h'
  simpa using this

/-! ### The complex form -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The vectors `z • g` with `z` commuting with `t` and `g ∈ B`; their additive span is the
complex form. -/
def formGen (J : QuaternionicStructure V) (t : ℍ) (B : Set V) : Set V :=
  {v | ∃ z g, Commute z t ∧ g ∈ B ∧ v = J.qsmul z g}

/-- If the inner products of `B` commute with the quaternion `t`, then so do the
inner products of the additive span of `formGen J t B`. -/
theorem commute_qinner_closure {t : ℍ} {B : Set V}
    (hB : ∀ g ∈ B, ∀ g' ∈ B, Commute (J.qinner g g') t) {x y : V}
    (hx : x ∈ AddSubgroup.closure (formGen J t B))
    (hy : y ∈ AddSubgroup.closure (formGen J t B)) :
    Commute (J.qinner x y) t := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨z, g, hz, hg, rfl⟩ := hx
      obtain ⟨z', g', hz', hg', rfl⟩ := hy
      rw [qinner_qsmul_right, qinner_qsmul_left]
      exact hz'.mul_left ((hB g hg g' hg').mul_left (commute_star_left hz))
    | zero => simp
    | add y y' _ _ h h' => rw [qinner_add_right]; exact h.add_left h'
    | neg y _ h => rw [qinner_neg_right]; exact h.neg_left
  | zero => simp
  | add x x' _ _ h h' => rw [qinner_add_left]; exact h.add_left h'
  | neg x _ h => rw [qinner_neg_left]; exact h.neg_left

theorem half_mul_two (x : ℍ) : x = ((1 / 2 : ℝ) : ℍ) * (2 * x) := by
  rw [← mul_assoc, show ((1 / 2 : ℝ) : ℍ) * 2 = 1 by
    rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num, one_mul]

namespace IsThreeSystem

variable {R : Set V} (hR : IsThreeSystem J R)
include hR

/-- **Roots near `a`.** Let `B = {a} ∪ nbr a`. Every root of `R` that is not orthogonal to `B`
is a unit multiple of `a`, of an element of `B`, or of a difference of two elements of `B`; in
particular it is a unit multiple of a vector in the additive span of `formGen J t B`. -/
theorem exists_qsmul_of_qinner_ne_zero {a : V} (ha : a ∈ R) (t : ℍ) {d : V} (hd : d ∈ R)
    (h : ∃ g ∈ insert a (nbr J R a), J.qinner g d ≠ 0) :
    ∃ q : ℍ, normSq q = 1 ∧
      ∃ w ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))), d = J.qsmul q w := by
  have gen : ∀ g ∈ insert a (nbr J R a),
      g ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))) :=
    fun g hg => AddSubgroup.subset_closure ⟨1, g, Commute.one_left t, hg, (one_qsmul J g).symm⟩
  have two : (2 : ℍ) ≠ 0 := two_ne_zero_quat
  -- roots not orthogonal to `a`
  have caseA : J.qinner a d ≠ 0 → ∃ q : ℍ, normSq q = 1 ∧
      ∃ w ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))), d = J.qsmul q w := by
    intro had
    rcases hR.angle a ha d hd with h0 | h4 | h1
    · exact absurd (normSq_eq_zero.mp h0) had
    · set s := 2 * J.qinner a d
      have hs : normSq s = 1 := by rw [normSq_two_mul, h4]; norm_num
      have hss : s * star s = 1 := mul_star_self_of_normSq hs
      have hb : J.qsmul (-star s) d ∈ nbr J R a := by
        refine ⟨hR.qsmul_mem d hd _ (by rw [normSq_neg, Quaternion.normSq_star, hs]), ?_⟩
        rw [qinner_qsmul_right, ← mul_assoc, (Commute.ofNat_left 2 (-star s)).eq, mul_assoc,
          neg_mul, star_mul_self_of_normSq hs]
      refine ⟨-s, by rw [normSq_neg, hs], _, gen _ (Set.mem_insert_of_mem _ hb), ?_⟩
      rw [← mul_qsmul, neg_mul_neg, hss, one_qsmul]
    · exact ⟨_, h1, a, gen a (Set.mem_insert a _),
        eq_qsmul_of_normSq (hR.norm_eq a ha) (hR.norm_eq d hd) h1⟩
  obtain ⟨g, hg, hgd⟩ := h
  by_cases had : J.qinner a d ≠ 0
  · exact caseA had
  push Not at had
  rcases hg with rfl | hb
  · exact absurd had hgd
  -- `d ⊥ a` and `⟨b, d⟩ ≠ 0` for some neighbour `b`
  rcases hR.angle g hb.1 d hd with h0 | h4 | h1
  · exact absurd (normSq_eq_zero.mp h0) hgd
  · set s := 2 * J.qinner d g
    have hs : normSq s = 1 := by
      rw [normSq_two_mul, J.qinner_comm, Quaternion.normSq_star, h4]; norm_num
    have hb' : qrefl J d g ∈ nbr J R a := by
      refine ⟨hR.qrefl_mem d hd g hb.1, ?_⟩
      rw [qinner_qrefl, mul_sub, hb.2, had]; simp
    refine ⟨star s, by rw [Quaternion.normSq_star, hs], g - qrefl J d g,
      sub_mem (gen g (Set.mem_insert_of_mem _ hb)) (gen _ (Set.mem_insert_of_mem _ hb')), ?_⟩
    rw [qrefl, sub_sub_cancel, ← mul_qsmul, star_mul_self_of_normSq hs, one_qsmul]
  · have e := eq_qsmul_of_normSq (hR.norm_eq g hb.1) (hR.norm_eq d hd) h1
    rw [e, qinner_qsmul_right] at had
    have hab : J.qinner a g ≠ 0 := by
      intro h0; have := hb.2; rw [h0, mul_zero] at this
      exact absurd (congrArg (·.re) this) (by norm_num)
    exact absurd had (mul_ne_zero hgd hab)

/-- **Configuration or complex form.** Let `a ∈ R` and `B = {a} ∪ nbr a`. Either `R` contains a
quadruple with Gram matrix `sGram`, or there is a non-real quaternion `t` such that all inner
products of the additive span `W` of `{z • g : z t = t z, g ∈ B}` commute with `t`, and every
root of `R` is a unit multiple of a vector of `W` or orthogonal to `B`. -/
theorem isSConfig_or_complex {a : V} (ha : a ∈ R) :
    (∃ g, IsSConfig J R g) ∨
      ∃ t : ℍ, (t.imI ≠ 0 ∨ t.imJ ≠ 0 ∨ t.imK ≠ 0) ∧
        (∀ x ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))),
          ∀ y ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))),
            Commute (J.qinner x y) t) ∧
        ∀ d ∈ R, (∃ q : ℍ, normSq q = 1 ∧
            ∃ w ∈ AddSubgroup.closure (formGen J t (insert a (nbr J R a))), d = J.qsmul q w) ∨
          ∀ g ∈ insert a (nbr J R a), J.qinner g d = 0 := by
  by_cases hloc : ∀ b ∈ nbr J R a, ∀ c ∈ nbr J R a, ∀ d ∈ nbr J R a,
      Commute (2 * J.qinner b c) (2 * J.qinner b d)
  swap
  · push Not at hloc
    obtain ⟨b, hb, c, hc, d, hd, h⟩ := hloc
    exact Or.inl (hR.exists_isSConfig_of_not_commute ha hb hc hd h)
  right
  have hglob := fun {b c d e : V} (hb : b ∈ nbr J R a) (hc : c ∈ nbr J R a)
    (hd : d ∈ nbr J R a) (he : e ∈ nbr J R a) => hR.commute_of_local ha hloc hb hc hd he
  -- a non-real quaternion commuting with all values
  obtain ⟨t, ht, hct⟩ : ∃ t : ℍ, (t.imI ≠ 0 ∨ t.imJ ≠ 0 ∨ t.imK ≠ 0) ∧
      ∀ b ∈ nbr J R a, ∀ c ∈ nbr J R a, Commute (2 * J.qinner b c) t := by
    by_cases hs : ∃ b ∈ nbr J R a, ∃ c ∈ nbr J R a, IsSixth (2 * J.qinner b c)
    · obtain ⟨b, hb, c, hc, h6⟩ := hs
      exact ⟨_, im_ne_zero_of_re h6.1 h6.2, fun d hd e he => hglob hd he hb hc⟩
    · push Not at hs
      refine ⟨⟨0, 1, 0, 0⟩, Or.inl (by simp), fun b hb c hc => ?_⟩
      rcases hR.tval ha hb hc with h | h | h | h | h
      · exact commute_of_real (Or.inl h) _
      · exact commute_of_real (Or.inr (Or.inl h)) _
      · exact commute_of_real (Or.inr (Or.inr (Or.inl h))) _
      · exact commute_of_real (Or.inr (Or.inr (Or.inr h))) _
      · exact absurd h (hs b hb c hc)
  have hB : ∀ g ∈ insert a (nbr J R a), ∀ g' ∈ insert a (nbr J R a),
      Commute (J.qinner g g') t := by
    have real : ∀ x : ℍ, 2 * x = -1 → Commute x t := by
      intro x hx; rw [half_mul_two x, hx]
      exact (commute_coe _ t).mul_left (Commute.one_left t).neg_left
    intro g hg g' hg'
    rcases hg with hg | hg <;> rcases hg' with hg' | hg'
    · rw [hg, hg', qinner_self_of_norm (hR.norm_eq a ha)]; exact Commute.one_left t
    · rw [hg]; exact real _ hg'.2
    · rw [hg']; exact real _ (qinner_swap_of_mem_nbr hg)
    · rw [half_mul_two (J.qinner g g')]; exact (commute_coe _ t).mul_left (hct g hg g' hg')
  refine ⟨t, ht, fun x hx y hy => commute_qinner_closure hB hx hy, fun d hd => ?_⟩
  by_cases h : ∀ g ∈ insert a (nbr J R a), J.qinner g d = 0
  · exact Or.inr h
  push Not at h
  exact Or.inl (hR.exists_qsmul_of_qinner_ne_zero ha t hd h)

end IsThreeSystem

end SymplecticReflectionGroup
