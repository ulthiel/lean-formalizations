/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.MonomialStructure

/-!
# Abelian normal subgroups of `G(m, p, n)`

We show that, apart from five exceptions, every abelian normal subgroup of `G(m, p, n)` lies in
the diagonal subgroup `A` (`ComplexReflectionGroup.le_diagonalPart_of_isAbelianNormal`). Then `A`
is the largest abelian normal subgroup, so an isomorphism of abstract groups maps `A` onto `A`.
The exceptions are `G(2, 1, 2)`, `G(4, 2, 2)`, `G(3, 3, 3)`, `G(2, 1, 4)` and `G(2, 2, 4)`
(`ComplexReflectionGroup.IsExceptionalMonomial`); they have the pairwise distinct orders `8`,
`16`, `54`, `384` and `192`.

Let `B` be an abelian normal subgroup and `x ∈ B` an element with permutation `τ ≠ 1`. For a
diagonal element `d` with entries `t`, the elements `x` and `d x d⁻¹` of `B` commute, which gives
`t (τ² i) t i = t (τ i)²` for all `i`. Choosing `t` with one or two entries different from `1`
bounds `m` and `n`. For `m = 2`, `τ` is an involution which commutes with all its conjugates,
and this forces `n = 4`. The argument is our own.
-/

@[expose] public section

open Module

namespace ComplexReflectionGroup

/-! ### Involutions commuting with their conjugates -/

section Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_ne_ne_ne_ne (h : 5 ≤ Fintype.card ι) (a b c d : ι) :
    ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
  by_contra hk
  push Not at hk
  have : (Finset.univ : Finset ι) ⊆ {a, b, c, d} := fun k _ => by
    by_cases hka : k = a
    · simp [hka]
    by_cases hkb : k = b
    · simp [hkb]
    by_cases hkc : k = c
    · simp [hkc]
    · simp [hk k hka hkb hkc]
  have := Finset.card_le_card this
  rw [Finset.card_univ] at this
  have := Finset.card_le_four (a := a) (b := b) (c := c) (d := d)
  omega

theorem four_le_card_of_ne {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ Fintype.card ι := by
  have h : ({a, b, c, d} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  rw [← h]
  exact Finset.card_le_univ _

/-- A nontrivial involution `τ` of a set with at least three elements which commutes with all its
conjugates is fixed point free, and the set has four elements. -/
theorem card_eq_four_of_commute_conj {τ : Equiv.Perm ι} (h1 : τ ≠ 1) (h2 : ∀ j, τ (τ j) = j)
    (h3 : ∀ σ : Equiv.Perm ι, Commute τ (σ * τ * σ⁻¹)) (hn : 3 ≤ Fintype.card ι) :
    Fintype.card ι = 4 := by
  obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by
    by_contra h
    push Not at h
    exact h1 (Equiv.ext h)
  set j := τ i with hj
  have hji : j ≠ i := hi
  have hτj : τ j = i := h2 i
  -- `τ` has no fixed point.
  have hfpf : ∀ k, τ k ≠ k := by
    intro k hk
    have hki : k ≠ i := fun h => by rw [h] at hk; exact hi hk
    have hkj : k ≠ j := fun h => by rw [h] at hk; exact hji (hk.symm.trans hτj)
    have := congrArg (fun f : Equiv.Perm ι => f i) (h3 (Equiv.swap j k)).eq
    simp only [Equiv.Perm.mul_apply, Equiv.swap_inv] at this
    rw [Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm, ← hj, Equiv.swap_apply_left, hk,
      Equiv.swap_apply_right] at this
    exact hkj this
  by_contra h4
  obtain ⟨k, hki, hkj⟩ := exists_ne_ne hn i j
  set l := τ k with hl
  have hlk : l ≠ k := hfpf k
  have hli : l ≠ i := fun h => hkj (by rw [← h2 k, ← hl, h])
  have hlj : l ≠ j := fun h => hki (by rw [← h2 k, ← hl, h, hτj])
  have h5 : 5 ≤ Fintype.card ι := by
    have := four_le_card_of_ne hji.symm hki.symm hli.symm hkj.symm hlj.symm hlk.symm
    omega
  obtain ⟨x, hxi, hxj, hxk, hxl⟩ := exists_ne_ne_ne_ne h5 i j k l
  set y := τ x with hy
  have hyx : y ≠ x := hfpf x
  have hyj : y ≠ j := fun h => hxi (by rw [← h2 x, ← hy, h, hτj])
  have hyk : y ≠ k := fun h => hxl (by rw [← h2 x, ← hy, h])
  have := congrArg (fun f : Equiv.Perm ι => f i) (h3 (Equiv.swap j k * Equiv.swap k x)).eq
  simp only [Equiv.Perm.mul_apply, mul_inv_rev, Equiv.swap_inv] at this
  simp only [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_left, ne_eq, hji.symm, hki.symm,
    hkj.symm, hxi.symm, hxj.symm, hyx, hyj, hyk, not_false_eq_true, hj.symm,
    hl.symm, hy.symm] at this
  exact hxk (τ.injective this).symm

end Perm

/-! ### The relation for elements outside the diagonal subgroup -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ}

omit [DecidableEq ι] in
/-- The inverse of a map which multiplies `b k` by `c ≠ 0`. -/
theorem inv_apply_of_apply {g : V ≃ₗᵢ[ℂ] V} {k : ι} {c : ℂ} (hc : c ≠ 0) (h : g (b k) = c • b k) :
    g⁻¹ (b k) = c⁻¹ • b k := by
  have := congrArg (fun v => g⁻¹ v) h
  simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply, map_smul] at this
  rw [LinearIsometryEquiv.coe_inv]
  conv_rhs => rw [this]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [DecidableEq ι] in
/-- Let `x` be an element of an abelian normal subgroup `B` of `G(m, p, n)` with permutation
`τ`. For every diagonal element with entries `t`, `t (τ² i) t i = t (τ i)²`. -/
theorem relation_of_isAbelianNormal {B : Subgroup (monomialGroup b m p)} (hB : B.IsAbelianNormal)
    {x : monomialGroup b m p} (hx : x ∈ B) {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1)
    (htm : ∀ i, t i ^ m = 1) (hprod : (∏ i, t i) ^ (m / p) = 1) (i : ι) :
    t (permOf b x (permOf b x i)) * t i = t (permOf b x i) ^ 2 := by
  set d := diagElem b ht htm hprod
  have hcomm := (hB.2 x hx _ (hB.1.conj_mem x hx d)).eq
  obtain ⟨θ, -, -, hθ⟩ := permOf_spec b x
  set τ := permOf b x
  have ht0 : ∀ k, t k ≠ 0 := fun k h => by simpa [h] using ht k
  have hθ0 : ∀ k, θ k ≠ 0 := fun k => ne_zero_of_apply_basis_eq b (hθ k)
  have hd : ∀ k, (d : V ≃ₗᵢ[ℂ] V) (b k) = t k • b k := diagElem_apply b ht htm hprod
  have hdi : ∀ k, (d : V ≃ₗᵢ[ℂ] V)⁻¹ (b k) = (t k)⁻¹ • b k := fun k =>
    inv_apply_of_apply b (ht0 k) (hd k)
  have hy : ∀ k, ((d * x * d⁻¹ : monomialGroup b m p) : V ≃ₗᵢ[ℂ] V) (b k) =
      ((t k)⁻¹ * θ k * t (τ k)) • b (τ k) := by
    intro k
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, hdi, hθ, hd, map_smul, smul_smul]
  generalize d * x * d⁻¹ = y at hcomm hy
  have h := congrArg (fun y : monomialGroup b m p => (y : V ≃ₗᵢ[ℂ] V) (b i)) hcomm
  simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hy, hθ,
    map_smul, smul_smul] at h
  have h' := smul_left_injective ℂ (b.orthonormal.ne_zero _) h
  have := ht0 i; have := ht0 (τ i); have := hθ0 i; have := hθ0 (τ i)
  field_simp at h'
  linear_combination -h'

/-- Let `x` be an element of an abelian normal subgroup of `G(m, p, n)` with permutation `τ`.
Then `τ` commutes with all its conjugates. -/
theorem commute_conj_permOf {B : Subgroup (monomialGroup b m p)} (hB : B.IsAbelianNormal)
    {x : monomialGroup b m p} (hx : x ∈ B) (σ : Equiv.Perm ι) :
    Commute (permOf b x) (σ * permOf b x * σ⁻¹) := by
  let P : monomialGroup b m p := ⟨permIsometry b σ, permIsometry_mem b σ⟩
  have h := (hB.2 x hx _ (hB.1.conj_mem x hx P)).map (permHom b)
  simpa only [map_mul, map_inv, permHom_apply, P, permOf_permIsometry] using h

/-- The parameters of `G(2, 1, 2)`, `G(4, 2, 2)`, `G(3, 3, 3)`, `G(2, 1, 4)` and `G(2, 2, 4)`. -/
def IsExceptionalMonomial (m p n : ℕ) : Prop :=
  (m = 2 ∧ p = 1 ∧ n = 2) ∨ (m = 4 ∧ p = 2 ∧ n = 2) ∨ (m = 3 ∧ p = 3 ∧ n = 3) ∨
    (m = 2 ∧ p = 1 ∧ n = 4) ∨ (m = 2 ∧ p = 2 ∧ n = 4)

theorem isExceptionalMonomial_two_four {p : ℕ} (hp : p ∣ 2) : IsExceptionalMonomial 2 p 4 := by
  have := Nat.le_of_dvd two_pos hp
  have := Nat.pos_of_dvd_of_pos hp two_pos
  interval_cases p <;> simp [IsExceptionalMonomial]

theorem isExceptionalMonomial_two {m p : ℕ} (hm : 2 ≤ m) (h4 : m ∣ 4) (hpm : p ∣ m)
    (h2p : m ∣ 2 * p) : IsExceptionalMonomial m p 2 ∨ (m = 2 ∧ p = 2) ∨ (m = 4 ∧ p = 4) := by
  have := Nat.le_of_dvd four_pos h4
  have := Nat.le_of_dvd (by omega) hpm
  have := Nat.pos_of_dvd_of_pos hpm (by omega)
  interval_cases m <;> interval_cases p <;> simp_all [IsExceptionalMonomial]

/-- **Abelian normal subgroups of `G(m, p, n)`.** For the parameters of the list other than
`(2, 1, 2)`, `(4, 2, 2)`, `(3, 3, 3)`, `(2, 1, 4)` and `(2, 2, 4)`, every abelian normal subgroup
of `G(m, p, n)` lies in the diagonal subgroup. -/
theorem le_diagonalPart_of_isAbelianNormal (hm : 2 ≤ m) (hpm : p ∣ m)
    (hn : 2 ≤ Fintype.card ι) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2))
    (h442 : ¬ (Fintype.card ι = 2 ∧ m = 4 ∧ p = 4))
    (hE : ¬ IsExceptionalMonomial m p (Fintype.card ι)) {B : Subgroup (monomialGroup b m p)}
    (hB : B.IsAbelianNormal) : B ≤ diagonalPart b m p := by
  intro x hx
  by_contra hxA
  rw [mem_diagonalPart_iff] at hxA
  set τ := permOf b x with hτ
  have hm0 : 0 < m := by omega
  have hζ := isPrimitiveRoot_zeta hm0
  have hζ0 : zeta m ≠ 0 := hζ.ne_zero hm0.ne'
  have hζn := norm_zeta hm0
  have hinj : ∀ j, τ j ≠ j → τ (τ j) ≠ τ j := fun j hj h => hj (τ.injective h)
  -- The relation for the entries `ζ` at `τ j` and `ζ⁻¹` at `j`.
  have hR1 : ∀ j, τ j ≠ j → twoPt (τ j) j (zeta m) (τ (τ j)) * (zeta m)⁻¹ = zeta m ^ 2 := by
    intro j hj
    have := relation_of_isAbelianNormal b hB hx (norm_twoPt hζn (τ j) j)
      (twoPt_pow hζ.pow_eq_one (τ j) j) (by rw [prod_twoPt hζ0, one_pow]) j
    rwa [twoPt_apply_right hj, twoPt_apply_left hj] at this
  have hA : ∀ j, τ j ≠ j → τ (τ j) ≠ j → m ∣ 3 := by
    intro j hj hjj
    have h := hR1 j hj
    rw [twoPt_apply_of_ne (hinj j hj) hjj, one_mul] at h
    refine hζ.dvd_of_pow_eq_one 3 ?_
    field_simp at h
    linear_combination -h
  have hB4 : ∀ j, τ j ≠ j → τ (τ j) = j → m ∣ 4 := by
    intro j hj hjj
    have h := hR1 j hj
    rw [hjj, twoPt_apply_right hj] at h
    refine hζ.dvd_of_pow_eq_one 4 ?_
    field_simp at h
    linear_combination -h
  have hC : ∀ j k, τ j ≠ j → k ≠ j → k ≠ τ j → k ≠ τ (τ j) → m ∣ 2 := by
    intro j k hj hkj hkτ hkττ
    have h := relation_of_isAbelianNormal b hB hx (norm_twoPt hζn (τ j) k)
      (twoPt_pow hζ.pow_eq_one (τ j) k) (by rw [prod_twoPt hζ0, one_pow]) j
    rw [twoPt_apply_of_ne (hinj j hj) (Ne.symm hkττ), twoPt_apply_of_ne (Ne.symm hj) (Ne.symm hkj),
      twoPt_apply_left (Ne.symm hkτ), one_mul] at h
    exact hζ.dvd_of_pow_eq_one 2 h.symm
  have hD : ∀ j, τ j ≠ j → (τ (τ j) = j → m ∣ 2 * p) ∧ (τ (τ j) ≠ j → m ∣ p) := by
    intro j hj
    have hpow : (zeta m ^ p) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have h := relation_of_isAbelianNormal b hB hx (norm_mulSingle (by rw [norm_pow, hζn, one_pow]) j)
      (mulSingle_pow hpow j)
      (by rw [prod_mulSingle, ← pow_mul, Nat.mul_div_cancel' hpm, hζ.pow_eq_one]) j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj, one_pow] at h
    constructor
    · intro hjj
      rw [hjj, Pi.mulSingle_eq_same, ← pow_add, ← two_mul] at h
      exact hζ.dvd_of_pow_eq_one _ h
    · intro hjj
      rw [Pi.mulSingle_eq_of_ne hjj, one_mul] at h
      exact hζ.dvd_of_pow_eq_one _ h
  obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by
    by_contra h
    push Not at h
    exact hxA (Equiv.ext h)
  by_cases h3 : τ (τ i) = i
  · have h4 := hB4 i hi h3
    have h2p := (hD i hi).1 h3
    by_cases hn3 : 3 ≤ Fintype.card ι
    · obtain ⟨k, hki, hkτ⟩ := exists_ne_ne hn3 i (τ i)
      have h2 : m ∣ 2 := hC i k hi hki hkτ (by rw [h3]; exact hki)
      have hm2 : m = 2 := le_antisymm (Nat.le_of_dvd two_pos h2) hm
      have hinv : ∀ j, τ (τ j) = j := by
        intro j
        by_cases hj : τ j = j
        · rw [hj, hj]
        by_contra hjj
        have := hA j hj hjj
        rw [hm2] at this
        norm_num at this
      have h4' := card_eq_four_of_commute_conj (τ := τ) hxA hinv (commute_conj_permOf b hB hx) hn3
      rw [hm2] at hE hpm
      exact hE (h4' ▸ isExceptionalMonomial_two_four hpm)
    · have hc2 : Fintype.card ι = 2 := by omega
      rw [hc2] at hE h222 h442
      rcases isExceptionalMonomial_two hm h4 hpm h2p with h | h | h
      · exact hE h
      · exact h222 ⟨rfl, h⟩
      · exact h442 ⟨rfl, h⟩
  · have hm3 : m = 3 := by
      have h := hA i hi h3
      have := Nat.le_of_dvd three_pos h
      have : m ≠ 2 := by rintro rfl; norm_num at h
      omega
    have hp : p = 3 := by
      have h1 := (hD i hi).2 h3
      have h2 := Nat.le_of_dvd hm0 hpm
      rw [hm3] at h1 h2
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hpm hm0) h1
      omega
    by_cases hn4 : 4 ≤ Fintype.card ι
    · obtain ⟨k, hki, hkτ, hkττ⟩ := exists_ne_ne_ne hn4 i (τ i) (τ (τ i))
      have := hC i k hi hki hkτ hkττ
      rw [hm3] at this
      norm_num at this
    · have h3c : 2 < Fintype.card ι :=
        Fintype.two_lt_card_iff.mpr ⟨i, τ i, τ (τ i), Ne.symm hi, Ne.symm h3, Ne.symm (hinj i hi)⟩
      exact hE (Or.inr (Or.inr (Or.inl ⟨hm3, hp, by omega⟩)))

end ComplexReflectionGroup
