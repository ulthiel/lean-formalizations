/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoLinesR
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoT

/-!
# The number of root lines of `T` in Cohen's Table II

The `180` lines of `T` [Coh80, Table II] fall into three families of `60`: the lines of the real
vectors, and the lines of the proper vectors `½(p eₘ p̄)ₘ` and of the improper vectors
`½(p ēₘ p̄)ₘ` for `p ∈ I`. The elements `p` and `-p` give the same proper and improper vectors and
no others, so each of the last two families has `|I|/2 = 60` lines. The real lines are counted by
representatives. The families are disjoint: for a vector `x` with real coordinates and a unit `t`,
the products `(xᵢ t) (x_j t)‾` are real, whereas for the proper and improper vectors the product
of the first two coordinates is not.

This checks an entry of the column "lines" of Cohen's table (`CohenTableTwoLines`). The count is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Equiv Quaternion Matrix

namespace SymplecticReflectionGroup

/-! ### A two-to-one image -/

/-- If `f` identifies exactly the pairs `x, g x` of a finite set `S` on which `g` has no fixed
points, then the image of `S` has half as many elements as `S`. -/
theorem two_mul_ncard_image {α β : Type*} {S : Set α} (hS : S.Finite) (f : α → β) (g : α → α)
    (hg : ∀ x ∈ S, g x ∈ S) (hne : ∀ x ∈ S, g x ≠ x) (hfg : ∀ x ∈ S, f (g x) = f x)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → y = x ∨ y = g x) : 2 * (f '' S).ncard = S.ncard := by
  classical
  have hf : f '' S = ↑(hS.toFinset.image f) := by simp
  rw [hf, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card S hS,
    Finset.card_eq_sum_card_image f hS.toFinset, Finset.sum_congr rfl (g := fun _ => 2) ?_]
  · simp [mul_comm]
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hxS : x ∈ S := by simpa using hx
    rw [show hS.toFinset.filter (fun a => f a = f x) = {x, g x} by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨hy, e⟩; exact hinj x hxS y hy e.symm
      · rintro (rfl | rfl)
        · exact ⟨hxS, rfl⟩
        · exact ⟨hg x hxS, hfg x hxS⟩]
    exact Finset.card_pair (hne x hxS).symm

/-! ### Proper and improper vectors -/

/-- The vector `½(p e p̄)` with `e = eₘ` (proper) or `e = ēₘ` (improper). -/
noncomputable def tVec (e : Fin 4 → ℍ) (p : ℍ) : Fin 4 → ℍ := fun m => half * (p * e m * star p)

theorem conj_key {p p' e e' : ℍ} (hp : normSq p = 1) (hp' : normSq p' = 1)
    (h : p * e * star p = p' * e' * star p') : star p' * p * e = e' * (star p' * p) := by
  have h1 : star p * p = 1 := star_mul_of_normSq hp
  have h2 : star p' * p' = 1 := star_mul_of_normSq hp'
  calc star p' * p * e = star p' * (p * e * star p) * p := by
        rw [show star p' * (p * e * star p) * p = star p' * p * e * (star p * p) by noncomm_ring,
          h1, mul_one]
    _ = star p' * p' * e' * (star p' * p) := by rw [h]; noncomm_ring
    _ = e' * (star p' * p) := by rw [h2, one_mul]

theorem tVec_zero {e : Fin 4 → ℍ} (he : e 0 = 1) {p : ℍ} (hp : normSq p = 1) :
    tVec e p 0 = half := by
  rw [tVec, he, mul_one, mul_star_of_normSq hp, mul_one]

theorem eq_or_eq_neg_of_conj {p p' : ℍ} (hp : normSq p = 1) (hp' : normSq p' = 1)
    (hi : star p' * p * qI = qI * (star p' * p)) (hj : star p' * p * qJ = qJ * (star p' * p)) :
    p' = p ∨ p' = -p := by
  set u := star p' * p with hu
  have hre : u = (u.re : ℍ) := by
    clear_value u
    simp [Quaternion.ext_iff, qI, qJ] at hi hj
    ext <;> simp <;> linarith
  have hn : u.re ^ 2 = 1 := by
    have : normSq u = 1 := by rw [hu, map_mul, normSq_star, hp, hp', one_mul]
    rwa [hre, Quaternion.normSq_coe] at this
  have hpu : p = p' * u := by rw [hu, ← mul_assoc, mul_star_of_normSq hp', one_mul]
  have : (u.re - 1) * (u.re + 1) = 0 := by linear_combination hn
  rcases mul_eq_zero.mp this with h | h
  · left
    rw [hpu, hre, show u.re = 1 by linarith, Quaternion.coe_one, mul_one]
  · right
    rw [hpu, hre, show u.re = -1 by linarith, Quaternion.coe_neg, Quaternion.coe_one, mul_neg_one,
      neg_neg]

theorem commute_neg_iff {u x : ℍ} : u * -x = -x * u ↔ u * x = x * u := by
  rw [mul_neg, neg_mul, neg_inj]

/-- A proper or improper vector determines its unit up to sign. -/
theorem tVec_inj {e : Fin 4 → ℍ} (he0 : e 0 = 1) (he1 : e 1 = qI ∨ e 1 = -qI)
    (he2 : e 2 = qJ ∨ e 2 = -qJ) {p p' : ℍ} (hp : normSq p = 1) (hp' : normSq p' = 1)
    (h : qline (tVec e p) = qline (tVec e p')) : p' = p ∨ p' = -p := by
  have e0 := eq_of_qline_eq h (k := 0) (by rw [tVec_zero he0 hp, tVec_zero he0 hp'])
    (by rw [tVec_zero he0 hp]; exact half_ne_zero'')
  have k1 := conj_key hp hp' (mul_left_cancel₀ half_ne_zero'' (congrFun e0 1))
  have k2 := conj_key hp hp' (mul_left_cancel₀ half_ne_zero'' (congrFun e0 2))
  refine eq_or_eq_neg_of_conj hp hp' ?_ ?_
  · rcases he1 with h1 | h1 <;> rw [h1] at k1
    exacts [k1, commute_neg_iff.mp k1]
  · rcases he2 with h2 | h2 <;> rw [h2] at k2
    exacts [k2, commute_neg_iff.mp k2]

theorem tVec_neg (e : Fin 4 → ℍ) (p : ℍ) : tVec e (-p) = tVec e p := by
  funext m
  simp only [tVec, star_neg, neg_mul, mul_neg, neg_neg]

/-- The improper coordinates `ēₘ`. -/
def qbasisBar : Fin 4 → ℍ := fun m => star (qbasis m)

theorem qbasis_zero : qbasis 0 = 1 := rfl

theorem qbasisBar_zero : qbasisBar 0 = 1 := by simp [qbasisBar, qbasis]

theorem qbasis_one : qbasis 1 = qI ∨ qbasis 1 = -qI := Or.inl rfl

theorem qbasis_two : qbasis 2 = qJ ∨ qbasis 2 = -qJ := Or.inl rfl

theorem qbasisBar_one : qbasisBar 1 = qI ∨ qbasisBar 1 = -qI :=
  Or.inr (by ext <;> simp [qbasisBar, qbasis, qI])

theorem qbasisBar_two : qbasisBar 2 = qJ ∨ qbasisBar 2 = -qJ :=
  Or.inr (by ext <;> simp [qbasisBar, qbasis, qJ])

/-- Proper and improper vectors span different lines. -/
theorem tVec_proper_ne_improper {p p' : ℍ} (hp : normSq p = 1) (hp' : normSq p' = 1) :
    qline (tVec qbasis p) ≠ qline (tVec qbasisBar p') := by
  intro h
  have e0 := eq_of_qline_eq h (k := 0) (by rw [tVec_zero qbasis_zero hp, tVec_zero qbasisBar_zero hp'])
    (by rw [tVec_zero qbasis_zero hp]; exact half_ne_zero'')
  have k : ∀ m, star p' * p * qbasis m = qbasisBar m * (star p' * p) := fun m =>
    conj_key hp hp' (mul_left_cancel₀ half_ne_zero'' (congrFun e0 m))
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have hn : normSq (star p' * p) = 1 := by rw [map_mul, normSq_star, hp, hp', one_mul]
  generalize star p' * p = u at k1 k2 k3 hn
  simp [qbasis, qbasisBar, qI, qJ, qK, Quaternion.ext_iff] at k1 k2 k3
  rw [normSq_def'] at hn
  have : u.re = 0 ∧ u.imI = 0 ∧ u.imJ = 0 ∧ u.imK = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [this.1, this.2.1, this.2.2.1, this.2.2.2] at hn
  norm_num at hn

/-- A vector with real coordinates does not span the line of a proper or improper vector. -/
theorem real_ne_tVec (x : Fin 4 → ℝ) {e : Fin 4 → ℍ} (he0 : e 0 = 1) (he1 : (e 1).imI ≠ 0)
    {p : ℍ} (hp : normSq p = 1) : qline (fun m => (x m : ℍ)) ≠ qline (tVec e p) := by
  intro h
  obtain ⟨t, ht⟩ := exists_rmul_of_qline_eq h
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  rw [tVec_zero he0 hp] at h0
  simp only [tVec] at h1
  have hr : half * star (half * (p * e 1 * star p)) = ((x 0 * normSq t * x 1 : ℝ) : ℍ) := by
    rw [h1, h0, star_mul, Quaternion.star_coe, show (x 0 : ℍ) * t * (star t * (x 1 : ℍ)) =
      (x 0 : ℍ) * (t * star t) * (x 1 : ℍ) by noncomm_ring, Quaternion.self_mul_star]
    push_cast; rfl
  have hc : half * half * star (e 1) = ((x 0 * normSq t * x 1 : ℝ) : ℍ) := by
    have hpp := star_mul_of_normSq hp
    calc half * half * star (e 1) = star p * (half * star (half * (p * e 1 * star p))) * p := by
          simp only [star_mul, star_star, half, Quaternion.star_coe]
          rw [show star p * (((1 / 2 : ℝ) : ℍ) * (p * (star (e 1) * star p) *
            ((1 / 2 : ℝ) : ℍ))) * p = ((1 / 2 : ℝ) : ℍ) * ((1 / 2 : ℝ) : ℍ) * ((star p * p) *
            star (e 1) * (star p * p)) by
              simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
                mul_smul_comm, smul_smul]
              noncomm_ring, hpp, one_mul, mul_one]
      _ = star p * ((x 0 * normSq t * x 1 : ℝ) : ℍ) * p := by rw [hr]
      _ = ((x 0 * normSq t * x 1 : ℝ) : ℍ) := by
          rw [← Quaternion.coe_commutes, mul_assoc, hpp, mul_one]
  rw [show half * half = ((1 / 4 : ℝ) : ℍ) by
    simp only [half, ← Quaternion.coe_mul]; norm_num, Quaternion.coe_mul_eq_smul] at hc
  have := congrArg (fun z : ℍ => z.imI) hc
  simp at this
  exact he1 this

theorem ncard_cohenI : (cohenI : Set ℍˣ).ncard = 120 := by
  rw [← Nat.card_coe_set_eq]; exact card_cohenI

/-- The proper or the improper vectors of `T` span `60` lines. -/
theorem ncard_tVec {e : Fin 4 → ℍ} (he0 : e 0 = 1) (he1 : e 1 = qI ∨ e 1 = -qI)
    (he2 : e 2 = qJ ∨ e 2 = -qJ) :
    ((fun p : ℍˣ => qline (tVec e p)) '' (cohenI : Set ℍˣ)).ncard = 60 := by
  have hfin : (cohenI : Set ℍˣ).Finite := Set.finite_of_ncard_ne_zero (by rw [ncard_cohenI]; norm_num)
  have := two_mul_ncard_image hfin (fun p : ℍˣ => qline (tVec e p)) (fun p => -p)
    (fun p hp => by simpa using cohenI.mul_mem (neg_one_mem_of iu_mem_cohenI) hp)
    (fun p _ h => by
      have := congrArg Units.val h
      simp only [Units.val_neg] at this
      have h2 : (2 : ℝ) • (p : ℍ) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
      exact p.ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero))
    (fun p _ => by simp only [Units.val_neg, tVec_neg])
    (fun p hp q hq h => (tVec_inj he0 he1 he2 (normSq_of_mem_cohenI hp) (normSq_of_mem_cohenI hq)
      h).imp Units.ext (fun h' => Units.ext (by rw [h', Units.val_neg])))
  rw [ncard_cohenI] at this
  omega

/-! ### Real vectors -/

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

@[simp] theorem sgn_true' : sgn true = 1 := by simp [sgn]

theorem sgn_mul_mul_sgn (u v : Bool) (r : ℝ) : sgn v * r * sgn u = sgn (u == v) * r := by
  cases u <;> cases v <;> simp [sgn]

theorem sgn_inj' {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> first | rfl | norm_num [sgn] at h

theorem exists_sgn_of_isSgn {e : ℝ} (h : IsSgn e) : ∃ b, e = sgn b := by
  rcases h with rfl | rfl
  exacts [⟨true, by simp [sgn]⟩, ⟨false, by simp [sgn]⟩]

theorem isSgn_sgn (b : Bool) : IsSgn (sgn b) := by cases b <;> simp [IsSgn, sgn]

/-- The vector `(ρ, ±σ, ∓1, 0)/2` before permuting the coordinates. -/
noncomputable def tB (a b : Bool) : Fin 4 → ℝ := ![gr / 2, sgn a * ((1 - gr) / 2), sgn b * (-1 / 2), 0]

/-- The vector `(1, ±1, ±1, ±1)/2`. -/
noncomputable def tH (a b c : Bool) : Fin 4 → ℝ := ![1 / 2, sgn a / 2, sgn b / 2, sgn c / 2]

/-- The vectors with real coordinates among Cohen's root vectors of `T`. -/
def tRealW : Set (Fin 4 → ℍ) := {w | ∃ x ∈ cohenTReal, w = fun m => (x m : ℍ)}

/-- Representatives of the `60` real lines of `T`. -/
noncomputable def tRealRep :
    Fin 4 ⊕ (Bool × Bool × Bool) ⊕ (alternatingGroup (Fin 4) × Bool × Bool) → Fin 4 → ℍ
  | .inl s => cbasis s
  | .inr (.inl (a, b, c)) => fun m => (tH a b c m : ℍ)
  | .inr (.inr (σ, a, b)) => fun m => (tB a b ((σ : Perm (Fin 4)) m) : ℍ)

theorem card_tRealIdx :
    Fintype.card (Fin 4 ⊕ (Bool × Bool × Bool) ⊕ (alternatingGroup (Fin 4) × Bool × Bool)) = 60 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_alternatingGroup]
  rfl

/-- Multiplying a real vector by a sign does not change its line. -/
theorem qline_real_sgn (x : Fin 4 → ℝ) (b : Bool) :
    qline (fun m => ((x m * sgn b : ℝ) : ℍ)) = qline (fun m => (x m : ℍ)) := by
  simp only [Quaternion.coe_mul]
  exact qline_rmul _ (coe_ne_zero' (sgn_ne_zero b))

theorem tB_ne_zero (a b : Bool) {n : Fin 4} (hn : n ≠ 3) : tB a b n ≠ 0 := by
  have := gr_gt_one
  fin_cases n <;> simp [tB] at hn ⊢ <;> first | linarith | exact sgn_ne_zero _ |
    exact ⟨sgn_ne_zero _, by linarith⟩

theorem tH_ne_zero (a b c : Bool) (m : Fin 4) : tH a b c m ≠ 0 := by
  fin_cases m <;> simp [tH, sgn_ne_zero]

/-- The squared entries of `tB`. -/
noncomputable def tSq : Fin 4 → ℝ := ![gr ^ 2 / 4, (1 - gr) ^ 2 / 4, 1 / 4, 0]

theorem tSq_injective : Function.Injective tSq := by
  have h1 := gr_gt_one
  have h2 := gr_sq
  intro m m' h
  fin_cases m <;> fin_cases m' <;> simp [tSq] at h ⊢ <;> nlinarith

theorem sq_tB (a b : Bool) (n : Fin 4) : tB a b n ^ 2 = tSq n := by
  fin_cases n <;> cases a <;> cases b <;> simp [tB, tSq, sgn] <;> ring

theorem sum_tB (a b : Bool) (σ : Perm (Fin 4)) :
    ∑ m, normSq ((tB a b (σ m) : ℝ) : ℍ) = 1 := by
  simp only [Quaternion.normSq_coe, sq_tB]
  rw [Equiv.sum_comp σ tSq, Fin.sum_univ_four]
  have := gr_sq
  simp [tSq]
  nlinarith

theorem exists_even_perm (s : Fin 4) : ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ σ s = 0 := by
  fin_cases s
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨swap 0 1 * swap 2 3, by simp [Perm.sign_mul], by decide⟩
  · exact ⟨swap 0 2 * swap 1 3, by simp [Perm.sign_mul], by decide⟩
  · exact ⟨swap 0 3 * swap 1 2, by simp [Perm.sign_mul], by decide⟩

/-- **The real root vectors of `T` span `60` lines.** -/
theorem ncard_qline_tRealW : (qline '' tRealW).ncard = 60 := by
  have hs1 : ∀ s : Fin 4, s + 1 ≠ s := by decide
  have hfree : ∀ s t : Fin 4, ∃ l, l ≠ s ∧ l ≠ t := by decide
  have hc : ∀ {r : ℝ}, r ≠ 0 → (r : ℍ) ≠ 0 := fun h => coe_ne_zero' h
  rw [← card_tRealIdx]
  refine ncard_qline_eq_card tRealRep ?_ ?_ ?_
  · rintro _ ⟨_, ⟨σ, hσ, ε, hε, b, hb, rfl⟩, rfl⟩
    choose β hβ using fun m => exists_sgn_of_isSgn (hε m)
    simp only [hβ]
    rcases hb with rfl | rfl | rfl
    · refine ⟨.inr (.inr (⟨σ, Perm.mem_alternatingGroup.mpr hσ⟩, β (σ.symm 0) == β (σ.symm 1),
        β (σ.symm 0) == β (σ.symm 2))), ?_⟩
      rw [← qline_real_sgn _ (β (σ.symm 0))]
      congr 1
      funext m
      obtain ⟨n, rfl⟩ := σ.symm.surjective m
      simp only [tRealRep, apply_symm_apply]
      congr 1
      fin_cases n <;> simp [tB, sgn_mul_mul_sgn]
    · refine ⟨.inl (σ.symm 0), ?_⟩
      rw [← qline_real_sgn _ (β (σ.symm 0))]
      congr 1
      funext m
      obtain ⟨n, rfl⟩ := σ.symm.surjective m
      simp only [tRealRep, apply_symm_apply]
      fin_cases n
      · simp [cbasis_self, sgn_mul_self]
      · rw [cbasis_of_ne (σ.symm.injective.ne (by decide))]; simp
      · rw [cbasis_of_ne (σ.symm.injective.ne (by decide))]; simp
      · rw [cbasis_of_ne (σ.symm.injective.ne (by decide))]; simp
    · refine ⟨.inr (.inl (β 0 == β 1, β 0 == β 2, β 0 == β 3)), ?_⟩
      rw [← qline_real_sgn _ (β 0)]
      congr 1
      funext m
      have h2 : ∀ n : Fin 4, (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) n = 1 / 2 := by
        intro n; fin_cases n <;> rfl
      simp only [tRealRep, h2]
      congr 1
      fin_cases m <;> simp [tH, sgn_mul_mul_sgn] <;> ring
  · rintro (s | ⟨a, b, c⟩ | ⟨⟨σ, hσ⟩, a, b⟩)
    · obtain ⟨σ, hσ, hs⟩ := exists_even_perm s
      refine ⟨_, ⟨_, ⟨σ, hσ, fun _ => 1, fun _ => Or.inl rfl, ![1, 0, 0, 0],
        Or.inr (Or.inl rfl), rfl⟩, rfl⟩, ?_⟩
      congr 1
      funext m
      by_cases hm : m = s
      · subst hm; simp [tRealRep, cbasis_self, hs]
      · have : σ m ≠ 0 := fun h => hm (σ.injective (h.trans hs.symm))
        simp only [tRealRep, cbasis_of_ne hm, one_mul]
        generalize σ m = n at this
        fin_cases n <;> simp at this ⊢
    · refine ⟨_, ⟨_, ⟨1, by simp, ![1, sgn a, sgn b, sgn c], fun m => ?_, ![1 / 2, 1 / 2, 1 / 2, 1 / 2],
        Or.inr (Or.inr rfl), rfl⟩, rfl⟩, ?_⟩
      · fin_cases m
        exacts [Or.inl rfl, isSgn_sgn a, isSgn_sgn b, isSgn_sgn c]
      · congr 1
        funext m
        fin_cases m <;> simp [tRealRep, tH, div_eq_mul_inv]
    · refine ⟨_, ⟨_, ⟨σ, Perm.mem_alternatingGroup.mp hσ, fun m => ![1, sgn a, sgn b, 1] (σ m),
        fun m => ?_, ![gr / 2, (1 - gr) / 2, -1 / 2, 0], Or.inl rfl, rfl⟩, rfl⟩, ?_⟩
      · show IsSgn (![1, sgn a, sgn b, 1] (σ m))
        generalize σ m = n
        fin_cases n
        exacts [Or.inl rfl, isSgn_sgn a, isSgn_sgn b, Or.inl rfl]
      · congr 1
        funext m
        simp only [tRealRep]
        generalize σ m = n
        fin_cases n <;> simp [tB]
  · rintro (s | ⟨a, b, c⟩ | ⟨⟨σ, hσ⟩, a, b⟩) (s' | ⟨a', b', c'⟩ | ⟨⟨σ', hσ'⟩, a', b'⟩) h
    · rw [cbasis_inj h]
    · exact absurd h (qline_ne_of_nonzero (fun l => hc (tH_ne_zero a' b' c' l))
        (cbasis_of_ne (l := s + 1) (hs1 s)))
    · obtain ⟨l, h1, h2⟩ := hfree s (σ'.symm 3)
      exact absurd h (qline_ne_of_zero (cbasis_of_ne h1) (hc (tB_ne_zero a' b'
        (fun e => h2 (by rw [← e, symm_apply_apply])))))
    · exact absurd h.symm (qline_ne_of_nonzero (fun l => hc (tH_ne_zero a b c l))
        (cbasis_of_ne (l := s' + 1) (hs1 s')))
    · have e := eq_of_qline_eq h (k := 0) (by simp [tRealRep, tH]) (hc (tH_ne_zero a b c 0))
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      have e3 := congrFun e 3
      simp only [tRealRep, tH, Quaternion.coe_inj] at e1 e2 e3
      simp only [Matrix.cons_val, div_left_inj₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at e1 e2 e3
      rw [sgn_inj' e1, sgn_inj' e2, sgn_inj' e3]
    · exact absurd h.symm (qline_ne_of_nonzero (fun l => hc (tH_ne_zero a b c l))
        (l := σ'.symm 3) (by simp [tRealRep, tB]))
    · obtain ⟨l, h1, h2⟩ := hfree s' (σ.symm 3)
      exact absurd h.symm (qline_ne_of_zero (cbasis_of_ne h1) (hc (tB_ne_zero a b
        (fun e => h2 (by rw [← e, symm_apply_apply])))))
    · exact absurd h (qline_ne_of_nonzero (fun l => hc (tH_ne_zero a' b' c' l))
        (l := σ.symm 3) (by simp [tRealRep, tB]))
    · have hm := normSq_eq_of_qline_eq_one h (sum_tB a b σ) (sum_tB a' b' σ')
      have hσσ : σ = σ' := Equiv.ext fun l => by
        have := hm l
        simp only [tRealRep, Quaternion.normSq_coe, sq_tB] at this
        exact (tSq_injective this).symm
      subst hσσ
      have e := eq_of_qline_eq h (k := σ.symm 0) (by simp [tRealRep, tB])
        (by simp only [tRealRep, apply_symm_apply]; exact hc (tB_ne_zero a b (by decide)))
      have e1 := congrFun e (σ.symm 1)
      have e2 := congrFun e (σ.symm 2)
      have hg : (1 - gr) / 2 ≠ 0 := by linarith [gr_gt_one]
      simp only [tRealRep, apply_symm_apply, tB, Quaternion.coe_inj, Matrix.cons_val] at e1 e2
      rw [sgn_inj' (mul_right_cancel₀ hg e1), sgn_inj' (mul_right_cancel₀ (by norm_num) e2)]

/-! ### The count -/

/-- **The root system `T` has `180` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenT : (qline '' cohenTLines).ncard = 180 := by
  set P := (fun p : ℍˣ => qline (tVec qbasis p)) '' (cohenI : Set ℍˣ)
  set M := (fun p : ℍˣ => qline (tVec qbasisBar p)) '' (cohenI : Set ℍˣ)
  have hP : P.ncard = 60 := ncard_tVec qbasis_zero qbasis_one qbasis_two
  have hM : M.ncard = 60 := ncard_tVec qbasisBar_zero qbasisBar_one qbasisBar_two
  have hR := ncard_qline_tRealW
  have fin : ∀ {S : Set (Set (Fin 4 → ℍ))}, S.ncard = 60 → S.Finite := fun h =>
    Set.finite_of_ncard_ne_zero (by rw [h]; norm_num)
  have he : qline '' cohenTLines = qline '' tRealW ∪ (P ∪ M) := by
    ext L
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩ | ⟨p, hp, rfl | rfl⟩, rfl⟩
      exacts [Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩, Or.inr (Or.inl ⟨p, hp, rfl⟩),
        Or.inr (Or.inr ⟨p, hp, rfl⟩)]
    · rintro (⟨w, ⟨x, hx, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [⟨_, Or.inl ⟨x, hx, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨p, hp, Or.inl rfl⟩, rfl⟩,
        ⟨_, Or.inr ⟨p, hp, Or.inr rfl⟩, rfl⟩]
  have hPM : Disjoint P M := Set.disjoint_left.mpr fun L ⟨p, hp, hL⟩ ⟨p', hp', hL'⟩ =>
    tVec_proper_ne_improper (normSq_of_mem_cohenI hp) (normSq_of_mem_cohenI hp') (hL.trans hL'.symm)
  have hRPM : Disjoint (qline '' tRealW) (P ∪ M) := by
    refine Set.disjoint_left.mpr ?_
    rintro L ⟨w, ⟨x, hx, rfl⟩, rfl⟩ (⟨p, hp, hL⟩ | ⟨p, hp, hL⟩)
    · exact real_ne_tVec x qbasis_zero (by simp [qbasis, qI]) (normSq_of_mem_cohenI hp) hL.symm
    · exact real_ne_tVec x qbasisBar_zero (by simp [qbasisBar, qbasis, qI])
        (normSq_of_mem_cohenI hp) hL.symm
  rw [he, Set.ncard_union_eq hRPM (fin hR) ((fin hP).union (fin hM)),
    Set.ncard_union_eq hPM (fin hP) (fin hM), hR, hP, hM]

end SymplecticReflectionGroup
