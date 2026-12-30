/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.ThreeSystems

/-!
# The indecomposable `3`-systems without `D_3^{(3)}`

The classification of the indecomposable `3`-systems that contain no `D_3^{(3)}`, part of
[LT, Theorem 7.31]. The systems without `D_4^{(2)}` are the systems `A_n`; we
describe `A_n` by a *simplex family* `b 0, …, b n` with `(b i, b j) = δ_ij - 1/(n+1)`, so that no
room outside the span of the system is needed.

The file also proves the complete list of the indecomposable finite `3`-systems
(`threeSystem_classification`), which enters the classification of Shephard and Todd in
`FirstList`. As in `ThreeSystems`, the systems are built from a maximal subsystem, here
`D_m^{(2)}` or `A_n`, instead of a chain of extensions from a star as in [LT]; the extension steps
follow the proofs of [LT, Theorems 7.21, 7.28 and 7.29].

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Simplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → V}

/-- A *simplex family*: `(b i, b j) = δ_ij - 1/N` with `N = |ι|`. These are the projections of an
orthonormal basis to the hyperplane orthogonal to its sum; `dLines b 1` is `A_{N-1}`. -/
def IsSimplex (b : ι → V) : Prop :=
  ∀ i j, inner ℂ (b i) (b j) = (if i = j then (1 : ℂ) else 0) - 1 / (Fintype.card ι : ℂ)

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.inner_sub_left (hb : IsSimplex b) (i j k : ι) :
    inner ℂ (b i - b j) (b k) = (if i = k then (1 : ℂ) else 0) - (if j = k then 1 else 0) := by
  rw [_root_.inner_sub_left, hb, hb]; ring

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.inner_sub_sub (hb : IsSimplex b) (i j k l : ι) :
    inner ℂ (b i - b j) (b k - b l) = (if i = k then (1 : ℂ) else 0) - (if i = l then 1 else 0) -
      (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  rw [_root_.inner_sub_right, hb.inner_sub_left, hb.inner_sub_left]; ring

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.inner_self_sub (hb : IsSimplex b) {i j : ι} (hij : i ≠ j) :
    inner ℂ (b i - b j) (b i - b j) = (2 : ℂ) := by
  rw [hb.inner_sub_sub]; simp [hij, Ne.symm hij]; norm_num

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.sum_eq_zero (hb : IsSimplex b) [Nonempty ι] : ∑ i, b i = 0 := by
  have hb' : ∀ i j, inner ℂ (b i) (b j) =
      (if i = j then (1 : ℂ) else 0) - 1 / (Fintype.card ι : ℂ) := hb
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [sum_inner]
  simp_rw [inner_sum, hb']
  have hN : (Fintype.card ι : ℂ) ≠ 0 := by simp
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The reflection in the root `b i - b j` swaps `b i` and `b j`. -/
theorem IsSimplex.lineReflection_apply (hb : IsSimplex b) {i j : ι} (hij : i ≠ j) (k : ι) :
    lineReflection (ℂ ∙ (b i - b j)) (b k) = b (Equiv.swap i j k) := by
  rw [lineReflection_apply_of_inner_self_eq_two (hb.inner_self_sub hij), hb.inner_sub_left]
  by_cases hki : k = i
  · subst hki; simp [Equiv.swap_apply_left, Ne.symm hij]
  by_cases hkj : k = j
  · subst hkj; simp [Equiv.swap_apply_right, hij]
  · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    simp [Ne.symm hki, Ne.symm hkj]

/-- `A_{N-1}` is star-closed. -/
theorem IsSimplex.isStarClosed_dLines (hb : IsSimplex b) : IsStarClosed (dLines b 1) := by
  rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩ m hm
  rw [pow_one] at hζ
  subst hζ
  rw [one_smul]
  refine map_mem_dLines (m := 1) (by norm_num) (θ := fun _ => 1) (fun _ => one_pow 1)
    (σ := Equiv.swap i j) (fun k => ?_) hm
  rw [linMap_apply, hb.lineReflection_apply hij, one_smul]

omit [FiniteDimensional ℂ V] in
/-- A simplex family without its last vector is linearly independent. -/
theorem IsSimplex.linearIndependent_castSucc {n : ℕ} {b : Fin (n + 1) → V} (hb : IsSimplex b) :
    LinearIndependent ℂ (fun i : Fin n => b i.castSucc) := by
  have hb' : ∀ i j, inner ℂ (b i) (b j) =
      (if i = j then (1 : ℂ) else 0) - 1 / ((n + 1 : ℕ) : ℂ) := fun i j => by
    rw [hb i j, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hj : ∀ j : Fin n, g j - (∑ i, g i) / (n + 1 : ℕ) = 0 := fun j => by
    have := congrArg (fun v => inner ℂ (b j.castSucc) v) hg
    simp only [inner_sum, inner_smul_right, hb', inner_zero_right] at this
    rw [← this]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Fin.castSucc_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
    push_cast; ring
  have hsum : ∑ i, g i = 0 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    field_simp at this
    push_cast at this
    linear_combination this
  intro j
  have := hj j
  rwa [hsum, zero_div, sub_zero] at this

/-- `L` contains `A_n` for a simplex family indexed by `Fin (n + 1)`. -/
def HasALines (L : Set (Submodule ℂ V)) (n : ℕ) : Prop :=
  ∃ b : Fin (n + 1) → V, IsSimplex b ∧ dLines b 1 ⊆ L

theorem HasALines.le_finrank {L : Set (Submodule ℂ V)} {n : ℕ} (h : HasALines L n) :
    n ≤ finrank ℂ V := by
  obtain ⟨b, hb, -⟩ := h
  simpa using hb.linearIndependent_castSucc.fintype_card_le_finrank

end Simplex

section AExtension

/-- If `|p| = |q| = |p + q| = 1`, then `q / p` is a primitive cube root of unity. -/
theorem sq_add_add_one_of_norm {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ‖p + q‖ = 1) :
    (q / p) ^ 2 + q / p + 1 = 0 := by
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp; exact zero_ne_one hp
  set β := q / p with hβ
  have hβn : ‖β‖ = 1 := by rw [hβ, norm_div, hp, hq, div_one]
  have h1β : ‖1 + β‖ = 1 := by
    rw [show 1 + β = (p + q) / p by rw [hβ]; field_simp, norm_div, hpq, hp, div_one]
  have hcβ : starRingEnd ℂ β * β = 1 := by rw [Complex.conj_mul', hβn]; simp
  have hc1β : starRingEnd ℂ (1 + β) * (1 + β) = 1 := by rw [Complex.conj_mul', h1β]; simp
  rw [map_add, map_one] at hc1β
  have hsum : starRingEnd ℂ β = -1 - β := by linear_combination hc1β - hcβ
  rw [hsum] at hcβ
  linear_combination -hcβ

variable {n : ℕ} {b : Fin (n + 1) → V} {L : Set (Submodule ℂ V)}

/-- Three pairwise distinct coordinates `(b i, x)` at unit distance give `D_3^{(3)}`. -/
theorem hasDLines_three_of_three_values (hb : IsSimplex b) (hL : IsStarClosed L)
    (hAL : dLines b 1 ⊆ L) {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    {i j k : Fin (n + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : ‖inner ℂ (b i) x - inner ℂ (b j) x‖ = 1) (h2 : ‖inner ℂ (b j) x - inner ℂ (b k) x‖ = 1)
    (h3 : ‖inner ℂ (b i) x - inner ℂ (b k) x‖ = 1) : HasDLines 3 L 3 := by
  set p := inner ℂ (b i) x - inner ℂ (b j) x with hp
  set q := inner ℂ (b j) x - inner ℂ (b k) x with hq
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hβ := sq_add_add_one_of_norm h1 h2 (by rw [hp, hq]; ring_nf; exact h3)
  have hmem : ∀ {i j : Fin (n + 1)}, i ≠ j → ℂ ∙ (b i - b j) ∈ L := fun {i j} h =>
    hAL ⟨i, j, h, 1, one_pow 1, by rw [one_smul]⟩
  have haa := hb.inner_self_sub hij
  have hcc := hb.inner_self_sub hjk
  have hac : inner ℂ (b i - b j) (b j - b k) = (-1 : ℂ) := by
    rw [hb.inner_sub_sub]; simp [hij, hjk, hik]
  have hpn : starRingEnd ℂ p⁻¹ * p⁻¹ = 1 := by
    rw [Complex.conj_mul', norm_inv, h1]; simp
  have hvv : inner ℂ (p⁻¹ • x) (p⁻¹ • x) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, hx2, ← mul_assoc, hpn, one_mul]
  have hav : inner ℂ (b i - b j) (p⁻¹ • x) = (1 : ℂ) := by
    rw [inner_smul_right, inner_sub_left, ← hp, inv_mul_cancel₀ hp0]
  have hcv : inner ℂ (b j - b k) (p⁻¹ • x) = q / p := by
    rw [inner_smul_right, inner_sub_left, ← hq]; ring
  obtain ⟨f, hf, ha, hc, hv⟩ := exists_orthonormal_of_star haa hcc hvv hac hav
    (Or.inr (by rw [hcv]; exact hβ))
  rw [hcv] at hv
  refine ⟨f, hf, dLines_three_subset hf hβ hL ?_ ?_ ?_⟩
  · rw [← ha]; exact hmem hij
  · rw [← hc]; exact hmem hjk
  · rw [← hv]; exact span_smul_mem (inv_ne_zero hp0) hxL

/-- The reflection in `b j - b i` moves the root `∑_{l ∈ S} b l + z` (with `z ⟂ b`) to the root
for `S` with `i` replaced by `j`. -/
theorem mem_of_swap (hb : IsSimplex b) (hL : IsStarClosed L) (hAL : dLines b 1 ⊆ L) {z : V}
    (hbz : ∀ i, inner ℂ (b i) z = 0) {S : Finset (Fin (n + 1))} {i j : Fin (n + 1)} (hi : i ∈ S)
    (hj : j ∉ S) (hS : ℂ ∙ (∑ l ∈ S, b l + z) ∈ L) :
    ℂ ∙ (∑ l ∈ insert j (S.erase i), b l + z) ∈ L := by
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  have hr := span_reflect_mem hL (hb.inner_self_sub hij)
    (hAL ⟨j, i, hij, 1, one_pow 1, by rw [one_smul]⟩) hS
  have hin : inner ℂ (b j - b i) (∑ l ∈ S, b l + z) = -1 := by
    rw [inner_add_right, inner_sum, inner_sub_left, hbz, hbz, sub_zero, add_zero]
    simp only [hb.inner_sub_left, Finset.sum_sub_distrib, Finset.sum_ite_eq, hi, hj, ite_true,
      ite_false]
    ring
  rw [hin] at hr
  have heq : ∑ l ∈ S, b l + z - (-1 : ℂ) • (b j - b i) = ∑ l ∈ insert j (S.erase i), b l + z := by
    rw [Finset.sum_insert (by simp [hij, hj]), ← Finset.add_sum_erase S _ hi]
    module
  rwa [heq] at hr

/-- All roots `∑_{l ∈ S} b l + z` with `|S| = |K|` lie in `L` once the one for `K` does. -/
theorem mem_of_card_eq (hb : IsSimplex b) (hL : IsStarClosed L) (hAL : dLines b 1 ⊆ L) {z : V}
    (hbz : ∀ i, inner ℂ (b i) z = 0) {K : Finset (Fin (n + 1))}
    (hK : ℂ ∙ (∑ l ∈ K, b l + z) ∈ L) :
    ∀ S : Finset (Fin (n + 1)), S.card = K.card → ℂ ∙ (∑ l ∈ S, b l + z) ∈ L := by
  intro S
  induction h : (S \ K).card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    intro hSK
    by_cases hd : (S \ K).Nonempty
    · obtain ⟨j, hj⟩ := hd
      have hKS : (K \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h1 : K ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp he
        have := Finset.eq_of_subset_of_card_le h1 (by omega)
        rw [this, Finset.sdiff_self] at hj
        simp at hj
      obtain ⟨i, hi⟩ := hKS
      rw [Finset.mem_sdiff] at hi hj
      set S' := insert i (S.erase j) with hS'
      have hS'card : S'.card = K.card := by
        rw [hS', Finset.card_insert_of_notMem (by simp [hi.2]),
          Finset.card_erase_of_mem hj.1]
        have := Finset.card_pos.mpr ⟨j, hj.1⟩
        omega
      have hlt : (S' \ K).card < m := by
        rw [← h]
        apply Finset.card_lt_card
        refine ⟨fun l hl => ?_, fun hsub => ?_⟩
        · rw [Finset.mem_sdiff, hS', Finset.mem_insert, Finset.mem_erase] at hl
          rcases hl with ⟨rfl | ⟨-, hlS⟩, hlK⟩
          · exact absurd hi.1 hlK
          · exact Finset.mem_sdiff.mpr ⟨hlS, hlK⟩
        · have := hsub (Finset.mem_sdiff.mpr hj)
          rw [Finset.mem_sdiff, hS', Finset.mem_insert, Finset.mem_erase] at this
          rcases this.1 with h' | ⟨hne, -⟩
          · exact hi.2 (h' ▸ hj.1)
          · exact hne rfl
      have hS'L := ih _ hlt S' rfl hS'card
      have hiS' : i ∈ S' := Finset.mem_insert_self _ _
      have hjS' : j ∉ S' := by simp [hS', Finset.mem_insert, Finset.mem_erase, show j ≠ i from
        fun h' => hi.2 (h' ▸ hj.1)]
      have := mem_of_swap hb hL hAL hbz hiS' hjS' hS'L
      have hSeq : insert j (S'.erase i) = S := by
        ext l
        simp only [hS', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hli, rfl | ⟨-, hl⟩⟩)
          · exact hj.1
          · exact absurd rfl hli
          · exact hl
        · intro hl
          by_cases hlj : l = j
          · left; exact hlj
          · right; refine ⟨?_, Or.inr ⟨hlj, hl⟩⟩
            rintro rfl; exact hi.2 hl
      rwa [hSeq] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hd
      have h1 : S ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hd
      rw [Finset.eq_of_subset_of_card_le h1 (by omega)]
      exact hK

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 7.28] If all roots `∑_{l ∈ S} b l + z` with `|S| = k ∈ {2, 3, 4}` lie
in `L`, then `L` contains `D_4^{(2)}`. The frame is `½(b₀ - b₁ + b₂ - b₃)`, `½(b₀ - b₁ - b₂ + b₃)`,
`½(b₀ + b₁ - b₂ - b₃)` and `½(b₀ + b₁ + b₂ + b₃) + ∑_{p ∈ P} b p + z` with `|P| = k - 2`. -/
theorem hasDLines_two_four_of_simplex (hb : IsSimplex b) (hAL : dLines b 1 ⊆ L) {z : V}
    (hbz : ∀ i, inner ℂ (b i) z = 0) {k : ℕ}
    (hz : inner ℂ z z = 2 - k + (k : ℂ) ^ 2 / (n + 1 : ℕ)) {i₀ i₁ i₂ i₃ : Fin (n + 1)}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃)
    (h23 : i₂ ≠ i₃) {P : Finset (Fin (n + 1))} (hPk : P.card + 2 = k) (hP0 : i₀ ∉ P)
    (hP1 : i₁ ∉ P) (hP2 : i₂ ∉ P) (hP3 : i₃ ∉ P)
    (hX : ∀ S : Finset (Fin (n + 1)), S.card = k → ℂ ∙ (∑ l ∈ S, b l + z) ∈ L) :
    HasDLines 2 L 4 := by
  have hb' : ∀ i j, inner ℂ (b i) (b j) =
      (if i = j then (1 : ℂ) else 0) - 1 / ((n + 1 : ℕ) : ℂ) := fun i j => by
    rw [hb i j, Fintype.card_fin]
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set sP := ∑ p ∈ P, b p with hsP
  have hzb : ∀ i, inner ℂ z (b i) = 0 := fun i => by rw [← inner_conj_symm, hbz, map_zero]
  have hbP : ∀ i, i ∉ P → inner ℂ (b i) sP = -(P.card : ℂ) / ((n + 1 : ℕ) : ℂ) := fun i hi => by
    rw [hsP, inner_sum]
    simp only [hb', Finset.sum_sub_distrib, Finset.sum_ite_eq, hi, ite_false, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hPb : ∀ i, i ∉ P → inner ℂ sP (b i) = -(P.card : ℂ) / ((n + 1 : ℕ) : ℂ) := fun i hi => by
    rw [← inner_conj_symm, hbP i hi]; simp
  have hPP : inner ℂ sP sP = P.card - (P.card : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) := by
    rw [hsP, sum_inner]
    simp_rw [inner_sum, hb']
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i (hi : i ∈ P) => ite_eq_left hi]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hzP : inner ℂ z sP = 0 := by rw [hsP, inner_sum]; simp [hzb]
  have hPz : inner ℂ sP z = 0 := by rw [← inner_conj_symm, hzP, map_zero]
  have hk : (k : ℂ) = P.card + 2 := by rw [← hPk]; push_cast; ring
  set g0 := (1 / 2 : ℂ) • (b i₀ - b i₁ + b i₂ - b i₃) with hg0
  set g1 := (1 / 2 : ℂ) • (b i₀ - b i₁ - b i₂ + b i₃) with hg1
  set g2 := (1 / 2 : ℂ) • (b i₀ + b i₁ - b i₂ - b i₃) with hg2
  set g3 := (1 / 2 : ℂ) • (b i₀ + b i₁ + b i₂ + b i₃) + sP + z with hg3
  have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have G : inner ℂ g0 g0 = 1 ∧ inner ℂ g0 g1 = 0 ∧ inner ℂ g0 g2 = 0 ∧ inner ℂ g0 g3 = 0 ∧
      inner ℂ g1 g1 = 1 ∧ inner ℂ g1 g2 = 0 ∧ inner ℂ g1 g3 = 0 ∧ inner ℂ g2 g2 = 1 ∧
      inner ℂ g2 g3 = 0 ∧ inner ℂ g3 g3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hg0, hg1, hg2, hg3, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, hb', hbz, hzb, hbP _ hP0, hbP _ hP1,
        hbP _ hP2, hbP _ hP3, hPb _ hP0, hPb _ hP1, hPb _ hP2, hPb _ hP3, hPP, hzP, hPz, hz, hk,
        hc, h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12,
        Ne.symm h13, Ne.symm h23, ite_true, ite_false]
      field_simp
      ring
  obtain ⟨G00, G01, G02, G03, G11, G12, G13, G22, G23, G33⟩ := G
  have hcj : ∀ {x y : V}, inner ℂ x y = 0 → inner ℂ y x = 0 := fun h => by
    rw [← inner_conj_symm, h, map_zero]
  have hn1 : ∀ {x : V}, inner ℂ x x = 1 → ‖x‖ = 1 := fun {x} h => by
    have := norm_sq_of_inner_self (r := 1) (by rw [h]; simp)
    nlinarith [norm_nonneg x]
  have N0 := hn1 G00
  have N1 := hn1 G11
  have N2 := hn1 G22
  have N3 := hn1 G33
  set g : Fin 4 → V := ![g0, g1, g2, g3] with hg
  have hgo : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro a c
    fin_cases a <;> fin_cases c <;>
      simp [hg, N0, N1, N2, N3, G01, G02, G03, G12, G13, G23, hcj G01, hcj G02, hcj G03,
        hcj G12, hcj G13, hcj G23]
  have hD : ∀ {i j : Fin (n + 1)}, i ≠ j → ℂ ∙ (b i - b j) ∈ L := fun {i j} h =>
    hAL ⟨i, j, h, 1, one_pow 1, by rw [one_smul]⟩
  have hXp : ∀ {i j : Fin (n + 1)}, i ≠ j → i ∉ P → j ∉ P → ℂ ∙ (b i + b j + sP + z) ∈ L := by
    intro i j hij hi hj
    have := hX (insert i (insert j P)) (by
      rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj]
      omega)
    rwa [Finset.sum_insert (by simp [hij, hi]), Finset.sum_insert hj, ← add_assoc] at this
  have hXm : ∀ {i j : Fin (n + 1)}, i ≠ j → i ∉ P → j ∉ P →
      ℂ ∙ (-(b i + b j + sP + z)) ∈ L := fun hij hi hj => by
    have := span_smul_mem (neg_ne_zero.mpr one_ne_zero) (hXp hij hi hj)
    rwa [neg_one_smul] at this
  have hDm : ∀ {i j : Fin (n + 1)}, i ≠ j → ℂ ∙ (b j - b i) ∈ L := fun h => hD (Ne.symm h)
  have l01p : ℂ ∙ (g0 - (1 : ℂ) • g1) ∈ L := by
    rw [show g0 - (1 : ℂ) • g1 = b i₂ - b i₃ by rw [hg0, hg1]; module]; exact hD h23
  have l01m : ℂ ∙ (g0 - (-1 : ℂ) • g1) ∈ L := by
    rw [show g0 - (-1 : ℂ) • g1 = b i₀ - b i₁ by rw [hg0, hg1]; module]; exact hD h01
  have l02p : ℂ ∙ (g0 - (1 : ℂ) • g2) ∈ L := by
    rw [show g0 - (1 : ℂ) • g2 = b i₂ - b i₁ by rw [hg0, hg2]; module]; exact hDm h12
  have l02m : ℂ ∙ (g0 - (-1 : ℂ) • g2) ∈ L := by
    rw [show g0 - (-1 : ℂ) • g2 = b i₀ - b i₃ by rw [hg0, hg2]; module]; exact hD h03
  have l12p : ℂ ∙ (g1 - (1 : ℂ) • g2) ∈ L := by
    rw [show g1 - (1 : ℂ) • g2 = b i₃ - b i₁ by rw [hg1, hg2]; module]; exact hDm h13
  have l12m : ℂ ∙ (g1 - (-1 : ℂ) • g2) ∈ L := by
    rw [show g1 - (-1 : ℂ) • g2 = b i₀ - b i₂ by rw [hg1, hg2]; module]; exact hD h02
  have l03p : ℂ ∙ (g0 - (1 : ℂ) • g3) ∈ L := by
    rw [show g0 - (1 : ℂ) • g3 = -(b i₁ + b i₃ + sP + z) by rw [hg0, hg3]; module]
    exact hXm h13 hP1 hP3
  have l03m : ℂ ∙ (g0 - (-1 : ℂ) • g3) ∈ L := by
    rw [show g0 - (-1 : ℂ) • g3 = b i₀ + b i₂ + sP + z by rw [hg0, hg3]; module]
    exact hXp h02 hP0 hP2
  have l13p : ℂ ∙ (g1 - (1 : ℂ) • g3) ∈ L := by
    rw [show g1 - (1 : ℂ) • g3 = -(b i₁ + b i₂ + sP + z) by rw [hg1, hg3]; module]
    exact hXm h12 hP1 hP2
  have l13m : ℂ ∙ (g1 - (-1 : ℂ) • g3) ∈ L := by
    rw [show g1 - (-1 : ℂ) • g3 = b i₀ + b i₃ + sP + z by rw [hg1, hg3]; module]
    exact hXp h03 hP0 hP3
  have l23p : ℂ ∙ (g2 - (1 : ℂ) • g3) ∈ L := by
    rw [show g2 - (1 : ℂ) • g3 = -(b i₂ + b i₃ + sP + z) by rw [hg2, hg3]; module]
    exact hXm h23 hP2 hP3
  have l23m : ℂ ∙ (g2 - (-1 : ℂ) • g3) ∈ L := by
    rw [show g2 - (-1 : ℂ) • g3 = b i₀ + b i₁ + sP + z by rw [hg2, hg3]; module]
    exact hXp h01 hP0 hP1
  have hpair : ∀ a c : Fin 4, a < c → ∀ ζ : ℂ, (ζ = 1 ∨ ζ = -1) → ℂ ∙ (g a - ζ • g c) ∈ L := by
    intro a c hac ζ hζ
    rcases hζ with rfl | rfl <;> fin_cases a <;> fin_cases c <;>
      first
      | exact l01p | exact l01m | exact l02p | exact l02m | exact l12p | exact l12m
      | exact l03p | exact l03m | exact l13p | exact l13m | exact l23p | exact l23m
      | (exfalso; simp [Fin.lt_def] at hac)
  refine ⟨g, hgo, ?_⟩
  rintro _ ⟨a, c, hac, ζ, hζ, rfl⟩
  have hζ' : ζ = 1 ∨ ζ = -1 := by
    have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hζ0 : ζ ≠ 0 := by rcases hζ' with rfl | rfl <;> norm_num
  rcases lt_or_gt_of_ne hac with h | h
  · exact hpair a c h ζ hζ'
  · rw [span_sub_smul_comm hζ0]
    have hinv : ζ⁻¹ = ζ := by rcases hζ' with rfl | rfl <;> norm_num
    rw [hinv]
    exact hpair c a h ζ hζ'

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 7.28, case `k = 1`] If all roots `b i + z` with `z ⟂ b`,
`(z, z) = (n + 2)/(n + 1)` lie in `L`, then `L` contains `A_{n+1}`: the simplex family
`b i + z/(n + 2)`, `-(n + 1) z/(n + 2)`. -/
theorem hasALines_succ_of_simplex (hb : IsSimplex b) (hAL : dLines b 1 ⊆ L) {z : V}
    (hbz : ∀ i, inner ℂ (b i) z = 0) (hz : inner ℂ z z = ((n + 2 : ℕ) : ℂ) / (n + 1 : ℕ))
    (hX : ∀ i, ℂ ∙ (b i + z) ∈ L) : HasALines L (n + 1) := by
  have hb' : ∀ i j, inner ℂ (b i) (b j) =
      (if i = j then (1 : ℂ) else 0) - 1 / ((n + 1 : ℕ) : ℂ) := fun i j => by
    rw [hb i j, Fintype.card_fin]
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hN2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hzb : ∀ i, inner ℂ z (b i) = 0 := fun i => by rw [← inner_conj_symm, hbz, map_zero]
  set t : ℂ := 1 / ((n + 2 : ℕ) : ℂ) with ht
  have htc : starRingEnd ℂ t = t := by rw [ht, map_div₀, map_one, map_natCast]
  set b' : Fin (n + 2) → V := Fin.snoc (fun i => b i + t • z) ((t - 1) • z) with hb'def
  have hlast : b' (Fin.last (n + 1)) = (t - 1) • z := by simp [hb'def]
  have hcs : ∀ i : Fin (n + 1), b' i.castSucc = b i + t • z := fun i => by simp [hb'def]
  refine ⟨b', fun i j => ?_, ?_⟩
  · rw [Fintype.card_fin]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, inner_smul_left, inner_smul_right, hz, map_sub, htc, map_one, ite_eq_left rfl,
          ht]
        field_simp; push_cast; ring
      | cast j =>
        rw [hlast, hcs, inner_smul_left, inner_add_right, inner_smul_right, hzb, hz, map_sub, htc,
          map_one, ite_eq_right (Fin.castSucc_ne_last j).symm, ht]
        field_simp; push_cast; ring
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcs, inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left, hbz,
          hz, htc, ite_eq_right (Fin.castSucc_ne_last i), ht]
        field_simp; push_cast; ring
      | cast j =>
        rw [hcs, hcs, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_left, hbz, hzb, hz, hb', htc]
        simp only [Fin.castSucc_inj]
        rw [ht]
        split_ifs <;> field_simp <;> push_cast <;> ring
  · rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    rw [pow_one] at hζ
    subst hζ
    rw [one_smul]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        rw [hlast, hcs, show (t - 1) • z - (b j + t • z) = (-1 : ℂ) • (b j + z) by module]
        exact span_smul_mem (by norm_num) (hX j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcs, show b i + t • z - (t - 1) • z = b i + z by module]
        exact hX i
      | cast j =>
        rw [hcs, hcs, show b i + t • z - (b j + t • z) = b i - (1 : ℂ) • b j by module]
        exact hAL ⟨i, j, fun h => hij (by rw [h]), 1, one_pow 1, rfl⟩

/-- [LT, proof of Theorem 7.28] The core of the extension theorem for `A_n`, after normalising
the coordinates `(b i, x)` to `a` and `a + 1`. -/
theorem aExtension_core (hb : IsSimplex b) (hL : IsKSystem 3 L) (hAL : dLines b 1 ⊆ L) {x : V}
    (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) {K : Finset (Fin (n + 1))}
    (hK1 : 1 ≤ K.card) (hK2 : 2 * K.card ≤ n + 1) {a : ℂ}
    (hα : ∀ i, inner ℂ (b i) x = a + if i ∈ K then 1 else 0) :
    HasALines L (n + 1) ∨ HasDLines 2 L 4 := by
  have hb' : ∀ i j, inner ℂ (b i) (b j) =
      (if i = j then (1 : ℂ) else 0) - 1 / ((n + 1 : ℕ) : ℂ) := fun i j => by
    rw [hb i j, Fintype.card_fin]
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  -- The coordinates sum to zero.
  have ha : a = -(K.card : ℂ) / ((n + 1 : ℕ) : ℂ) := by
    have h0 : ∑ i, inner ℂ (b i) x = 0 := by rw [← sum_inner, hb.sum_eq_zero, inner_zero_left]
    simp only [hα, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, mul_one] at h0
    field_simp
    push_cast at h0 ⊢
    linear_combination h0
  set y := ∑ i ∈ K, b i with hy
  set z := x - y with hz
  have hby : ∀ j, inner ℂ (b j) y = (if j ∈ K then 1 else 0) - (K.card : ℂ) / ((n + 1 : ℕ) : ℂ) := by
    intro j
    rw [hy, inner_sum]
    simp only [hb', Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  have hbz : ∀ j, inner ℂ (b j) z = 0 := fun j => by
    rw [hz, inner_sub_right, hα, hby, ha]; ring
  have hyz : inner ℂ y z = 0 := by rw [hy, sum_inner]; simp [hbz]
  have hzy : inner ℂ z y = 0 := by rw [← inner_conj_symm, hyz, map_zero]
  have hyy : inner ℂ y y = K.card - (K.card : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) := by
    rw [hy, sum_inner]
    simp_rw [← hy, hby]
    rw [Finset.sum_congr rfl fun i (hi : i ∈ K) => by rw [ite_eq_left hi]]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hzz : inner ℂ z z = 2 - K.card + (K.card : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) := by
    have hxyz : x = y + z := by rw [hz]; abel
    have := hx2
    rw [hxyz, inner_add_left, inner_add_right, inner_add_right, hyz, hzy, hyy] at this
    linear_combination this
  -- `k ≤ 4`.
  have hk4 : K.card ≤ 4 := by
    have h0 := inner_self_nonneg (𝕜 := ℂ) (x := z)
    rw [hzz] at h0
    have h' : (0 : ℝ) ≤ 2 - K.card + (K.card : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) := by
      have : (2 - (K.card : ℂ) + (K.card : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ)) =
          ((2 - K.card + (K.card : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this] at h0
      exact_mod_cast h0
    have hN' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h'' : (0 : ℝ) ≤ (2 - K.card) * ((n + 1 : ℕ) : ℝ) + (K.card : ℝ) ^ 2 := by
      have := mul_nonneg h' hN'.le
      rwa [add_mul, div_mul_cancel₀ _ hN'.ne'] at this
    have hK2' : (2 * K.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hK2
    by_contra hcon
    have h5 : (5 : ℝ) ≤ K.card := by exact_mod_cast (by omega : 5 ≤ K.card)
    nlinarith
  have hxS : ℂ ∙ (∑ l ∈ K, b l + z) ∈ L := by rw [hz, ← hy, add_sub_cancel]; exact hxL
  have hall := mem_of_card_eq hb hL.2.1 hAL hbz hxS
  obtain h | h | h | h : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 := by omega
  · -- `k = 1`
    left
    refine hasALines_succ_of_simplex hb hAL hbz ?_ fun i => ?_
    · rw [hzz, h]; field_simp; push_cast; ring
    · have := hall {i} (by rw [Finset.card_singleton, h])
      rwa [Finset.sum_singleton] at this
  · right
    refine hasDLines_two_four_of_simplex (k := 2) hb hAL hbz (by rw [hzz, h])
      (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (i₃ := ⟨3, by omega⟩)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (P := ∅) (by simp)
      (by simp) (by simp) (by simp) (by simp) fun S hS => hall S (by rw [hS, h])
  · right
    refine hasDLines_two_four_of_simplex (k := 3) hb hAL hbz (by rw [hzz, h])
      (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (i₃ := ⟨3, by omega⟩)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (P := {⟨4, by omega⟩}) (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) fun S hS => hall S (by rw [hS, h])
  · right
    refine hasDLines_two_four_of_simplex (k := 4) hb hAL hbz (by rw [hzz, h])
      (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (i₃ := ⟨3, by omega⟩)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (P := {⟨4, by omega⟩, ⟨5, by omega⟩}) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      fun S hS => hall S (by rw [hS, h])

/-- [LT, proof of Theorem 7.28] Let `L` be a `3`-system containing `A_n` and a root `x` with
`⟨x⟩ ∉ A_n`, not orthogonal to `A_n`. Then `L` contains `A_{n+1}`, `D_4^{(2)}` or `D_3^{(3)}`. -/
theorem aLines_extension (hb : IsSimplex b) (hL : IsKSystem 3 L) (hAL : dLines b 1 ⊆ L)
    {x : V} (hx2 : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L) (hxA : ℂ ∙ x ∉ dLines b 1)
    {p q : Fin (n + 1)} (hpq : inner ℂ (b p) x ≠ inner ℂ (b q) x) :
    HasALines L (n + 1) ∨ HasDLines 2 L 4 ∨ HasDLines 3 L 3 := by
  set α := fun i => inner ℂ (b i) x with hα
  have hdiff : ∀ i j, α i = α j ∨ ‖α i - α j‖ = 1 := by
    intro i j
    by_cases hij : i = j
    · left; rw [hij]
    have hD : ℂ ∙ (b i - (1 : ℂ) • b j) ∈ dLines b 1 := ⟨i, j, hij, 1, one_pow 1, rfl⟩
    rw [one_smul] at hD
    have hne : (ℂ ∙ (b i - b j)) ≠ ℂ ∙ x := fun h => hxA (h ▸ hD)
    rcases norm_inner_sq_of_isKSystem (by norm_num) hL (hb.inner_self_sub hij) hx2 (hAL hD) hxL
      hne with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · left
      rw [inner_sub_left] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h))
    · right
      rw [inner_sub_left] at h
      nlinarith [norm_nonneg (α i - α j)]
    all_goals omega
  have hpq' : p ≠ q := fun h => hpq (by rw [h])
  by_cases h3 : ∃ i, α i ≠ α p ∧ α i ≠ α q
  · obtain ⟨i, hip, hiq⟩ := h3
    right; right
    exact hasDLines_three_of_three_values hb hL.2.1 hAL hx2 hxL
      (fun h => hip (by rw [h])) hpq' (fun h => hiq (by rw [h]))
      ((hdiff i p).resolve_left hip) ((hdiff p q).resolve_left hpq) ((hdiff i q).resolve_left hiq)
  push Not at h3
  have h2v : ∀ i, α i = α p ∨ α i = α q := fun i => by
    by_cases h : α i = α p
    · exact Or.inl h
    · exact Or.inr (h3 i h)
  set u := α q - α p with hu
  have hu1 : ‖u‖ = 1 := by
    rcases hdiff q p with h | h
    · exact absurd h.symm hpq
    · exact h
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  set c := u⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hu0
  have hcn : starRingEnd ℂ c * c = 1 := by rw [Complex.conj_mul', hc, norm_inv, hu1]; simp
  set K := Finset.univ.filter fun i => α i = α q with hK
  have hcoord : ∀ i, inner ℂ (b i) (c • x) = c * α p + if i ∈ K then 1 else 0 := by
    intro i
    rw [inner_smul_right]
    by_cases hi : i ∈ K
    · rw [ite_eq_left hi]
      have : α i = α q := (Finset.mem_filter.mp hi).2
      change c * α i = _
      rw [this, show α q = α p + u by rw [hu]; ring, mul_add, hc, inv_mul_cancel₀ hu0]
    · rw [ite_eq_right hi, add_zero]
      have : α i = α p := (h2v i).resolve_right fun h => hi (Finset.mem_filter.mpr ⟨by simp, h⟩)
      change c * α i = _
      rw [this]
  have hx2' : inner ℂ (c • x) (c • x) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, hx2, ← mul_assoc, hcn, one_mul]
  have hxL' : ℂ ∙ (c • x) ∈ L := span_smul_mem hc0 hxL
  have hqK : q ∈ K := Finset.mem_filter.mpr ⟨by simp, rfl⟩
  have hpK : p ∉ K := fun h => hpq (Finset.mem_filter.mp h).2
  by_cases hK2 : 2 * K.card ≤ n + 1
  · rcases aExtension_core hb hL hAL hx2' hxL' (Finset.card_pos.mpr ⟨q, hqK⟩) hK2 hcoord with
      h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · -- Replace `x` by `-x` and `K` by its complement.
    have hcoord' : ∀ i, inner ℂ (b i) (-(c • x)) =
        (-(c * α p) - 1) + if i ∈ Finset.univ \ K then 1 else 0 := by
      intro i
      rw [inner_neg_right, hcoord]
      by_cases hi : i ∈ K
      · simp [hi]; ring
      · simp [hi]
    have hcard : (Finset.univ \ K).card = n + 1 - K.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
    have hKle : K.card ≤ n + 1 := by
      simpa using Finset.card_le_univ K
    rcases aExtension_core hb hL hAL (by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hx2')
      (by simpa using span_smul_mem (neg_ne_zero.mpr one_ne_zero) hxL')
      (Finset.card_pos.mpr ⟨p, by simp [hpK]⟩) (by omega) hcoord' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end AExtension

section AChain

/-- A `3`-system contains `A_2`. -/
theorem hasALines_two {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) : HasALines L 2 := by
  obtain ⟨ℓ, hℓ, m, hm, hord⟩ := hL.2.2.2
  obtain ⟨a₀, ha₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hℓ)
  obtain ⟨b₀, hb₀, rfl⟩ := exists_norm_eq_one_eq_span (hL.1 _ hm)
  have h77 := orderOf_lineReflection_mul ha₀ hb₀ (hL.2.2.1 _ hℓ _ hm).1
  obtain ⟨a, c, haa, hcc, hac, hℓa, hmc⟩ :=
    exists_roots_of_isAtSixty ⟨a₀, b₀, ha₀, hb₀, rfl, rfl, h77.2.1.mp hord⟩
  rw [hℓa] at hℓ
  rw [hmc] at hm
  have hca : inner ℂ c a = (-1 : ℂ) := by rw [← inner_conj_symm, hac]; simp
  have hacL : ℂ ∙ (a + c) ∈ L := by
    have := span_reflect_mem hL.2.1 haa hℓ hm
    rwa [hac, show c - (-1 : ℂ) • a = a + c by module] at this
  set b : Fin 3 → V := ![(1 / 3 : ℂ) • (2 • a + c), (1 / 3 : ℂ) • (c - a),
    (1 / 3 : ℂ) • (-(a + 2 • c))] with hbdef
  have hc3 : starRingEnd ℂ (1 / 3 : ℂ) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  refine ⟨b, fun i j => ?_, ?_⟩
  · rw [Fintype.card_fin]
    fin_cases i <;> fin_cases j <;>
      simp only [hbdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_neg_left, inner_neg_right, two_smul, haa, hcc, hac, hca, hc3] <;>
      norm_num
  · have hmem : ∀ v : V, (v = a ∨ v = c ∨ v = a + c) → ℂ ∙ v ∈ L := by
      rintro v (rfl | rfl | rfl)
      exacts [hℓ, hm, hacL]
    have hneg : ∀ v : V, ℂ ∙ v ∈ L → ℂ ∙ (-v) ∈ L := fun v h => by
      simpa using span_smul_mem (neg_ne_zero.mpr one_ne_zero) h
    rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
    rw [pow_one] at hζ
    subst hζ
    rw [one_smul]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (show ℂ ∙ (b 0 - b 1) ∈ L
         rw [show b 0 - b 1 = a by simp only [hbdef]; simp; module]; exact hℓ)
      | (show ℂ ∙ (b 1 - b 2) ∈ L
         rw [show b 1 - b 2 = c by simp only [hbdef]; simp; module]; exact hm)
      | (show ℂ ∙ (b 0 - b 2) ∈ L
         rw [show b 0 - b 2 = a + c by simp only [hbdef]; simp; module]; exact hacL)
      | (show ℂ ∙ (b 1 - b 0) ∈ L
         rw [show b 1 - b 0 = -a by simp only [hbdef]; simp; module]; exact hneg _ hℓ)
      | (show ℂ ∙ (b 2 - b 1) ∈ L
         rw [show b 2 - b 1 = -c by simp only [hbdef]; simp; module]; exact hneg _ hm)
      | (show ℂ ∙ (b 2 - b 0) ∈ L
         rw [show b 2 - b 0 = -(a + c) by simp only [hbdef]; simp; module]; exact hneg _ hacL)

/-- [LT, proof of Theorem 7.28] An indecomposable `3`-system without `D_3^{(3)}` and without
`D_4^{(2)}` is `A_n` for some `n ≥ 2`; part of [LT, Theorem 7.31]. -/
theorem threeSystem_A {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L)
    (h3 : ¬ HasDLines 3 L 3) (h4 : ¬ HasDLines 2 L 4) :
    ∃ n, 2 ≤ n ∧ ∃ b : Fin (n + 1) → V, IsSimplex b ∧ L = dLines b 1 := by
  classical
  have h2 := hasALines_two hL
  set m := Nat.findGreatest (HasALines L) (finrank ℂ V) with hm
  have hmA : HasALines L m := Nat.findGreatest_spec h2.le_finrank h2
  have hm2 : 2 ≤ m := Nat.le_findGreatest h2.le_finrank h2
  have hmax : ¬ HasALines L (m + 1) := fun hA =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hA.le_finrank hA
  obtain ⟨b, hb, hAL⟩ := hmA
  refine ⟨m, hm2, b, hb, ?_⟩
  by_contra hne
  have hi01 : (0 : Fin (m + 1)) ≠ 1 := by simp [Fin.ext_iff]; omega
  have hA0 : ℂ ∙ (b 0 - (1 : ℂ) • b 1) ∈ dLines b 1 := ⟨0, 1, hi01, 1, one_pow 1, rfl⟩
  obtain ⟨ℓ, hℓL, hℓA, a, haA, haℓ⟩ : ∃ ℓ ∈ L, ℓ ∉ dLines b 1 ∧ ∃ a ∈ dLines b 1, ¬ a ⟂ ℓ := by
    by_contra! h
    obtain ⟨ℓ, hℓL, hℓA⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hAL (Ne.symm hne))
    exact hind ⟨dLines b 1, L \ dLines b 1, Set.union_sdiff_cancel hAL, Set.disjoint_sdiff_right,
      ⟨_, hA0⟩, ⟨ℓ, hℓL, hℓA⟩, fun a ha c hc => h c hc.1 hc.2 a ha⟩
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
  obtain ⟨i, j, hij, ζ, hζ, rfl⟩ := haA
  rw [pow_one] at hζ
  subst hζ
  rw [one_smul] at haℓ
  have hij' : inner ℂ (b i) x ≠ inner ℂ (b j) x := by
    intro h
    apply haℓ
    rw [Submodule.isOrtho_span]
    intro u hu v hv
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, inner_sub_left, h, sub_self]
  rcases aLines_extension hb hL hAL hx2 hℓL hℓA hij' with h | h | h
  · exact hmax h
  · exact h4 h
  · exact h3 h

end AChain

section DTools

/-- [LT, proof of Theorem 7.21] The lines of `dThetaLattice` contain `D_3^{(3)}`. -/
theorem hasDLines_three_of_dTheta {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f) {w : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 4 : ℝ)) {h₀ j l : ι} (h0j : h₀ ≠ j)
    (h0l : h₀ ≠ l) (hjl : j ≠ l) {N : Set (Submodule ℂ V)} (hN : IsStarClosed N)
    (hDN : dLines f 2 ⊆ N) (hhN : ℂ ∙ dThetaCoset f w h₀ ∅ ∈ N) : HasDLines 3 N 3 := by
  have hω2 := omega_sq
  have hω3 := omega_cube
  have hω0 : omega ≠ 0 := fun h0 => by rw [h0] at hω3; norm_num at hω3
  set h := dThetaCoset f w h₀ ∅ with hh
  have hcoef : ∀ a, inner ℂ (f a) h = (if a = h₀ then theta else 1) / 2 := fun a => by
    rw [hh, inner_f_dThetaCoset hf hfw]; simp [thetaCoeff]
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have haa : inner ℂ (f h₀ - f j) (f h₀ - f j) = (2 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, hee, h0j, Ne.symm h0j]; norm_num
  have hbb : inner ℂ (f j + f l) (f j + f l) = (2 : ℂ) := by
    simp only [inner_add_left, inner_add_right, hee, hjl, Ne.symm hjl]; norm_num
  have hab : inner ℂ (f h₀ - f j) (f j + f l) = (-1 : ℂ) := by
    simp only [inner_sub_left, inner_add_right, hee, h0j, h0l, hjl]; norm_num
  have hhh : inner ℂ h h = 2 := inner_dThetaCoset_self hf hfw hw h₀ ∅
  have hωn : starRingEnd ℂ omega⁻¹ * omega⁻¹ = 1 := by
    rw [Complex.conj_mul', norm_inv, norm_eq_one_of_pow (by norm_num) hω3]; simp
  have hvv : inner ℂ (omega⁻¹ • h) (omega⁻¹ • h) = (2 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, hhh, ← mul_assoc, hωn, one_mul]
  have hav : inner ℂ (f h₀ - f j) (omega⁻¹ • h) = (1 : ℂ) := by
    rw [inner_smul_right, inner_sub_left, hcoef, hcoef, ite_eq_left rfl, ite_eq_right (Ne.symm h0j)]
    simp only [theta]
    field_simp
    ring
  have hbv : inner ℂ (f j + f l) (omega⁻¹ • h) = omega ^ 2 := by
    rw [inner_smul_right, inner_add_left, hcoef, hcoef, ite_eq_right (Ne.symm h0j),
      ite_eq_right (Ne.symm h0l)]
    field_simp
    linear_combination (-2) * hω3
  have hβ : (omega ^ 2) ^ 2 + omega ^ 2 + 1 = 0 := by
    linear_combination omega * hω3 + hω2
  obtain ⟨g, hg, ha, hb, hv⟩ := exists_orthonormal_of_star haa hbb hvv hab hav
    (Or.inr (by rw [hbv]; exact hβ))
  rw [hbv] at hv
  refine ⟨g, hg, dLines_three_subset hg hβ hN ?_ ?_ ?_⟩
  · rw [← ha]; exact hDN ⟨h₀, j, h0j, 1, one_pow 2, by rw [one_smul]⟩
  · rw [← hb]; exact hDN ⟨j, l, hjl, -1, by norm_num, by rw [neg_one_smul, sub_neg_eq_add]⟩
  · rw [← hv]; exact span_smul_mem (inv_ne_zero hω0) hhN

/-- If an orthonormal family `h` and a unit vector `u ⟂ h` have all lines `h a ± u` in a
star-closed `N`, then `D^{(2)}(h, u) ⊆ N`. -/
theorem dLines_two_extendFamily_subset {κ : Type*} {h : κ → V} (hh : Orthonormal ℂ h) {u : V}
    (hu : ‖u‖ = 1) (hhu : ∀ a, inner ℂ (h a) u = 0) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hmem : ∀ a, ∀ η : ℂ, η ^ 2 = 1 → ℂ ∙ (h a + η • u) ∈ N) :
    dLines (extendFamily h u) 2 ⊆ N := by
  have huu : inner ℂ u u = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have huh : ∀ a, inner ℂ u (h a) = 0 := fun a => by rw [← inner_conj_symm, hhu, map_zero]
  have hpm : ∀ {ζ : ℂ}, ζ ^ 2 = 1 → ζ = 1 ∨ ζ = -1 := fun {ζ} hζ => by
    have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
  have hζ' := hpm hζ
  have hnζ : (-ζ) ^ 2 = 1 := by rw [neg_sq, hζ]
  rcases i with _ | a <;> rcases j with _ | b
  · exact absurd rfl hij
  · have := span_smul_mem (show -ζ ≠ 0 by rcases hζ' with rfl | rfl <;> norm_num) (hmem b (-ζ) hnζ)
    have heq : (-ζ) • (h b + (-ζ) • u) = extendFamily h u none - ζ • extendFamily h u (some b) := by
      simp only [extendFamily, Option.elim]
      rw [smul_add, smul_smul, neg_mul_neg, ← sq, hζ, one_smul]; module
    rwa [heq] at this
  · have heq : h a + (-ζ) • u = extendFamily h u (some a) - ζ • extendFamily h u none := by
      simp only [extendFamily, Option.elim]; module
    rw [← heq]; exact hmem a (-ζ) hnζ
  · have hab : a ≠ b := fun h' => hij (by rw [h'])
    have hy : inner ℂ (h b + ζ • u) (h b + ζ • u) = (2 : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, huu, hhu, huh, inner_self_eq_norm_sq_to_K, hh.1 b]
      rcases hζ' with rfl | rfl <;> norm_num
    have := span_reflect_mem hN hy (hmem b ζ hζ) (hmem a 1 (one_pow 2))
    have hin : inner ℂ (h b + ζ • u) (h a + (1 : ℂ) • u) = ζ := by
      rw [one_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, huu, hhu, huh, hh.2 (Ne.symm hab)]
      rcases hζ' with rfl | rfl <;> norm_num
    rw [hin] at this
    have heq : h a + (1 : ℂ) • u - ζ • (h b + ζ • u) =
        extendFamily h u (some a) - ζ • extendFamily h u (some b) := by
      simp only [extendFamily, Option.elim]
      rw [smul_add, smul_smul, ← sq, hζ]; module
    rwa [heq] at this

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} {w : V}

/-- The roots `½ ∑ σ i f i + w` for signs `σ i = ±1`. -/
noncomputable def dPlusRoot (f : ι → V) (w : V) (σ : ι → ℂ) : V :=
  ∑ i, (σ i / 2) • f i + w

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem dPlusRoot_smul_family (f : ι → V) (w : V) (ε σ : ι → ℂ) :
    dPlusRoot (fun i => ε i • f i) w σ = dPlusRoot f w (fun i => σ i * ε i) := by
  simp only [dPlusRoot, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem dPlusRoot_smul (f : ι → V) (w : V) (l : ℂ) (σ : ι → ℂ) :
    dPlusRoot f (l • w) (fun i => l * σ i) = l • dPlusRoot f w σ := by
  simp only [dPlusRoot, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem dPlusRoot_one (f : ι → V) (w : V) : dPlusRoot f w (fun _ => 1) = dPlusVector f w := by
  simp [dPlusRoot, dPlusVector]

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem inner_dPlusRoot_dPlusRoot (hf : Orthonormal ℂ f) {w w' : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw' : ∀ i, inner ℂ (f i) w' = 0) (σ σ' : ι → ℂ) :
    inner ℂ (dPlusRoot f w σ) (dPlusRoot f w' σ') =
      (1 / 4 : ℂ) * ∑ i, starRingEnd ℂ (σ i) * σ' i + inner ℂ w w' := by
  rw [dPlusRoot, dPlusRoot]
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
  simp only [inner_smul_left, inner_smul_right, hfw', hwf, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, map_div₀, map_ofNat, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [FiniteDimensional ℂ V] in
/-- A sign pattern with product `1` is the pattern of a set of even size. -/
theorem dPlusRoot_eq_dPlusCoset {σ : ι → ℂ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hp : ∏ i, σ i = 1) :
    ∃ S : Finset ι, Even S.card ∧ dPlusRoot f w σ = dPlusCoset f w S := by
  set S := Finset.univ.filter fun i => σ i = -1 with hS
  have hσS : ∀ i, σ i = if i ∈ S then -1 else 1 := fun i => by
    rcases hσ i with h | h <;> simp [hS, h]
  refine ⟨S, ?_, ?_⟩
  · have : ∏ i, σ i = (-1 : ℂ) ^ S.card := by
      rw [Finset.prod_congr rfl fun i _ => hσS i, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_const]
    rw [this] at hp
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hp
  · simp only [dPlusRoot, dPlusCoset]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσS i]

theorem dPlusRoot_mem (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) (hDN : dLines f 2 ⊆ N)
    (hhN : ℂ ∙ dPlusVector f w ∈ N) {σ : ι → ℂ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hp : ∏ i, σ i = 1) : ℂ ∙ dPlusRoot f w σ ∈ N := by
  obtain ⟨S, hS, heq⟩ := dPlusRoot_eq_dPlusCoset (f := f) (w := w) hσ hp
  rw [heq]; exact dPlusCoset_mem hf hfw hN hDN hhN S hS

theorem dPlusRoot_mem_latticeLines (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((8 - Fintype.card ι : ℝ) / 4 : ℝ)) {σ : ι → ℂ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hp : ∏ i, σ i = 1) :
    ℂ ∙ dPlusRoot f w σ ∈ latticeLines (dPlusLattice f w) := by
  have hs := seeds_subset_latticeLines_dPlusLattice hf hfw hw
  have hh : inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfw, hw]; push_cast; ring
  exact dPlusRoot_mem hf hfw (isStarClosed_latticeLines (isIntegralLattice_dPlusLattice hf hfw hh))
    (fun ℓ h => hs (Or.inl h)) (hs (Or.inr rfl)) hσ hp

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
theorem inner_self_dPlusRoot (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    {σ : ι → ℂ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    inner ℂ (dPlusRoot f w σ) (dPlusRoot f w σ) = (Fintype.card ι : ℂ) / 4 + inner ℂ w w := by
  rw [inner_dPlusRoot_dPlusRoot hf hfw hfw]
  have : ∀ i, starRingEnd ℂ (σ i) * σ i = 1 := fun i => by
    rcases hσ i with h | h <;> rw [h] <;> simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end DTools

section DFrames

omit [FiniteDimensional ℂ V] in
theorem norm_eq_one_of_inner_self {u : V} (h : inner ℂ u u = (1 : ℂ)) : ‖u‖ = 1 := by
  have := norm_sq_of_inner_self (r := 1) (by rw [h]; simp)
  nlinarith [norm_nonneg u]

/-- [LT, proof of Theorem 7.21] The lines of `D_4 + ℤ(½ ∑ f i + w)`, `|w| = 1`, contain
`D_5^{(2)}`: the frame `½(1, 1, 1, 1)`, `½(1, 1, -1, -1)`, `½(1, -1, 1, -1)`, `½(1, -1, -1, 1)`,
`w`. -/
theorem hasDLines_five_of_dPlus_four {f : Fin 4 → V} (hf : Orthonormal ℂ f) {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((8 - Fintype.card (Fin 4) : ℝ) / 4 : ℝ)) :
    HasDLines 2 (latticeLines (dPlusLattice f w)) 5 := by
  have hf0 : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun i => inner_zero_right _
  set σs : Fin 4 → Fin 4 → ℂ :=
    ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] with hσs
  have hσ : ∀ a i, σs a i = 1 ∨ σs a i = -1 := fun a i => by
    fin_cases a <;> fin_cases i <;> simp [hσs]
  have hσp : ∀ a, ∏ i, σs a i = 1 := fun a => by
    fin_cases a <;> simp [hσs, Fin.prod_univ_four]
  set g : Fin 4 → V := fun a => dPlusRoot f 0 (σs a) with hg
  have hgo : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro a c
    rw [hg, inner_dPlusRoot_dPlusRoot hf hf0 hf0, inner_zero_right, add_zero]
    fin_cases a <;> fin_cases c <;> simp [hσs, Fin.sum_univ_four] <;> norm_num
  have hw' : inner ℂ w w = (1 : ℂ) := by rw [hw]; norm_num
  have hw1 := norm_eq_one_of_inner_self hw'
  have hgw : ∀ a, inner ℂ (g a) w = 0 := fun a => by
    simp [hg, dPlusRoot, sum_inner, inner_smul_left, hfw]
  have hmem : ∀ a, ∀ η : ℂ, η ^ 2 = 1 → ℂ ∙ (g a + η • w) ∈ latticeLines (dPlusLattice f w) := by
    intro a η hη
    have : η = 1 ∨ η = -1 := by
      have : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases this with rfl | rfl
    · have := dPlusRoot_mem_latticeLines hf hfw hw (hσ a) (hσp a)
      convert this using 2
      simp [hg, dPlusRoot]
    · have hσ' : ∀ i, -σs a i = 1 ∨ -σs a i = -1 := fun i => by
        rcases hσ a i with h | h <;> simp [h]
      have hp' : ∏ i, -σs a i = 1 := by
        rw [Finset.prod_neg, hσp a]; norm_num
      have := span_smul_mem (neg_ne_zero.mpr one_ne_zero)
        (dPlusRoot_mem_latticeLines hf hfw hw hσ' hp')
      have heq : (-1 : ℂ) • dPlusRoot f w (fun i => -σs a i) = g a + (-1 : ℂ) • w := by
        simp only [hg, dPlusRoot, smul_add, Finset.smul_sum, smul_smul, add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; ring
      rwa [heq] at this
  have hD := dLines_two_extendFamily_subset hgo hw1 hgw
    (isStarClosed_latticeLines (isIntegralLattice_dPlusLattice hf hfw
      (by rw [inner_dPlusVector_self hf hfw, hw]; push_cast; ring))) hmem
  simpa using hasDLines_of (orthonormal_extendFamily hgo hw1 hgw) hD

/-- [LT, proof of Theorem 7.21] The lines of `D_7 + ℤ(½ ∑ f i + w)`, `|w| = ½`, contain
`D_8^{(2)}`: the frame `f`, `2w`. -/
theorem hasDLines_eight_of_dPlus_seven {f : Fin 7 → V} (hf : Orthonormal ℂ f) {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((8 - Fintype.card (Fin 7) : ℝ) / 4 : ℝ)) :
    HasDLines 2 (latticeLines (dPlusLattice f w)) 8 := by
  have hw' : inner ℂ w w = (1 / 4 : ℂ) := by rw [hw]; norm_num
  have huu : inner ℂ ((2 : ℂ) • w) ((2 : ℂ) • w) = (1 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, hw', map_ofNat]; norm_num
  have hu1 := norm_eq_one_of_inner_self huu
  have hfu : ∀ a, inner ℂ (f a) ((2 : ℂ) • w) = 0 := fun a => by
    rw [inner_smul_right, hfw, mul_zero]
  have hwf : ∀ a, inner ℂ w (f a) = 0 := fun a => by rw [← inner_conj_symm, hfw, map_zero]
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  have hZ : ∀ z : ℤ, ∀ x : ℂ, x = z → x ∈ (⊥ : Subring ℂ) := fun z x h => h ▸ int_mem_bot z
  have hmem : ∀ a, ∀ η : ℂ, η ^ 2 = 1 →
      ℂ ∙ (f a + η • (2 : ℂ) • w) ∈ latticeLines (dPlusLattice f w) := by
    intro a η hη
    have hη' : η = 1 ∨ η = -1 := by
      have : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hnorm : inner ℂ (f a + η • (2 : ℂ) • w) (f a + η • (2 : ℂ) • w) = (2 : ℂ) := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hfw, hwf,
        hw', hee, map_ofNat]
      rcases hη' with rfl | rfl <;> norm_num
    refine ⟨f a + η • (2 : ℂ) • w, ⟨⟨∑ i, ((if i = a then (1 : ℂ) else 0) - η) • f i,
      ⟨fun i => (if i = a then (1 : ℂ) else 0) - η, fun i => ?_, ⟨(1 - 7 * η) / 2, ?_, ?_⟩, rfl⟩,
      2 * η, ?_, ?_⟩, hnorm⟩, rfl⟩
    · dsimp only
      rcases hη' with rfl | rfl <;> split_ifs <;>
        first
        | (refine hZ 0 _ ?_; norm_num; done) | (refine hZ (-1) _ ?_; norm_num; done)
        | (refine hZ 2 _ ?_; norm_num; done) | (refine hZ 1 _ ?_; norm_num)
    · rcases hη' with rfl | rfl
      · exact hZ (-3) _ (by norm_num)
      · exact hZ 4 _ (by norm_num)
    · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · rcases hη' with rfl | rfl
      · exact hZ 2 _ (by norm_num)
      · exact hZ (-2) _ (by norm_num)
    · simp only [dPlusVector, smul_add, Finset.smul_sum, smul_smul, sub_smul, ite_smul,
        one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, show (2 * η * (1 / 2) : ℂ) = η by ring]
      module
  have hD := dLines_two_extendFamily_subset hf hu1 hfu
    (isStarClosed_latticeLines (isIntegralLattice_dPlusLattice hf hfw
      (by rw [inner_dPlusVector_self hf hfw, hw]; push_cast; ring))) hmem
  simpa using hasDLines_of (orthonormal_extendFamily hf hu1 hfu) hD

end DFrames

section DCompare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_sign_pattern {a b : ι} (hab : a ≠ b) {η : ℂ} (hη : η = 1 ∨ η = -1) :
    ∃ σ : ι → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ σ a = η ∧ ∏ i, σ i = 1 := by
  refine ⟨Function.update (Function.update (fun _ => 1) a η) b η, fun i => ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · exact hη
    · exact hη
    · exact Or.inl rfl
  · rw [Function.update_of_ne hab, Function.update_self]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ b),
      Finset.prod_update_of_mem (by simp [hab] : a ∈ Finset.univ \ {b})]
    simp only [Finset.prod_const_one, mul_one]
    rcases hη with rfl | rfl <;> norm_num

theorem prod_flip (σ : ι → ℂ) (a : ι) :
    ∏ i, (if i = a then σ i else -σ i) = (-1) ^ (Fintype.card ι - 1) * ∏ i, σ i := by
  rw [show (fun i => if i = a then σ i else -σ i) = fun i => (if i = a then 1 else -1) * σ i from
    funext fun i => by split_ifs <;> ring, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

/-- [LT, proof of Theorem 7.21] Two copies `½ ∑ σ i f i + w` (`∏ σ i = 1`) and
`½ ∑ τ i f i + w'` (`∏ τ i = (-1)^(n-1)`) with `(w, w') = (n - 6)/4` produce all lines
`f a ± (w + w')`. -/
theorem dPlus_extension_lines {f : ι → V} (hf : Orthonormal ℂ f) (h2 : 2 ≤ Fintype.card ι)
    {w w' : V} (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw' : ∀ i, inner ℂ (f i) w' = 0)
    (hw : (Fintype.card ι : ℂ) / 4 + inner ℂ w w = 2)
    (hc : inner ℂ w w' = ((Fintype.card ι : ℂ) - 6) / 4) {L : Set (Submodule ℂ V)}
    (hL : IsStarClosed L)
    (h1 : ∀ σ : ι → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) → ∏ i, σ i = 1 → ℂ ∙ dPlusRoot f w σ ∈ L)
    (h2' : ∀ τ : ι → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = (-1) ^ (Fintype.card ι - 1) →
      ℂ ∙ dPlusRoot f w' τ ∈ L) :
    ∀ a, ∀ η : ℂ, η ^ 2 = 1 → ℂ ∙ (f a + η • (w + w')) ∈ L := by
  intro a η hη
  have hη' : η = 1 ∨ η = -1 := by
    have : (η - 1) * (η + 1) = 0 := by linear_combination hη
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  obtain ⟨b, hab⟩ : ∃ b, a ≠ b := by
    by_contra! h
    have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun i j => (h i).symm.trans (h j)
    omega
  obtain ⟨σ, hσ, hσa, hσp⟩ := exists_sign_pattern hab hη'
  set τ : ι → ℂ := fun i => if i = a then σ i else -σ i with hτ
  have hτs : ∀ i, τ i = 1 ∨ τ i = -1 := fun i => by
    simp only [hτ]; split_ifs
    · exact hσ i
    · rcases hσ i with h | h <;> simp [h]
  have hτp : ∏ i, τ i = (-1) ^ (Fintype.card ι - 1) := by rw [hτ, prod_flip, hσp, mul_one]
  have hr := h1 σ hσ hσp
  have hr' := h2' τ hτs hτp
  have hhh := inner_self_dPlusRoot hf hfw hσ
  rw [hw] at hhh
  have hsum : ∑ i, starRingEnd ℂ (σ i) * τ i = 2 - Fintype.card ι := by
    have : ∀ i, starRingEnd ℂ (σ i) * τ i = 2 * (if i = a then 1 else 0) - 1 := fun i => by
      simp only [hτ]
      rcases hσ i with h | h <;> split_ifs <;> simp [h] <;> norm_num
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ]
    simp
  have hin : inner ℂ (dPlusRoot f w σ) (dPlusRoot f w' τ) = -1 := by
    rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', hsum, hc]; ring
  have := span_reflect_mem hL hhh hr hr'
  rw [hin] at this
  have heq : η • (dPlusRoot f w' τ - (-1 : ℂ) • dPlusRoot f w σ) = f a + η • (w + w') := by
    simp only [dPlusRoot, hτ]
    rw [show ∑ i, ((if i = a then σ i else -σ i) / 2) • f i =
        (σ a) • f a - ∑ i, (σ i / 2) • f i by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
        Fintype.sum_eq_single a fun i hi => by rw [ite_eq_right hi, ← add_smul]; ring_nf; simp]
      rw [ite_eq_left rfl, ← add_smul]; congr 1; ring]
    rw [hσa]
    linear_combination (norm := module) hη • f a
  have := span_smul_mem (show η ≠ 0 by rcases hη' with rfl | rfl <;> norm_num) this
  rwa [heq] at this

/-- The lines `f a ± (w + w')` of `dPlus_extension_lines` form `D_{n+1}^{(2)}`. -/
theorem hasDLines_of_dPlus_extension {f : ι → V} (hf : Orthonormal ℂ f)
    (h2 : 2 ≤ Fintype.card ι) {w w' : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hfw' : ∀ i, inner ℂ (f i) w' = 0) (hw : (Fintype.card ι : ℂ) / 4 + inner ℂ w w = 2)
    (hw' : (Fintype.card ι : ℂ) / 4 + inner ℂ w' w' = 2)
    (hc : inner ℂ w w' = ((Fintype.card ι : ℂ) - 6) / 4) {L : Set (Submodule ℂ V)}
    (hL : IsStarClosed L)
    (h1 : ∀ σ : ι → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) → ∏ i, σ i = 1 → ℂ ∙ dPlusRoot f w σ ∈ L)
    (h2' : ∀ τ : ι → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = (-1) ^ (Fintype.card ι - 1) →
      ℂ ∙ dPlusRoot f w' τ ∈ L) : HasDLines 2 L (Fintype.card ι + 1) := by
  have hc' : inner ℂ w' w = ((Fintype.card ι : ℂ) - 6) / 4 := by
    rw [← inner_conj_symm, hc]; simp [map_div₀, map_sub, map_natCast, map_ofNat]
  have huu : inner ℂ (w + w') (w + w') = (1 : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, hc, hc']
    linear_combination hw + hw'
  have hu1 := norm_eq_one_of_inner_self huu
  have hfu : ∀ a, inner ℂ (f a) (w + w') = 0 := fun a => by rw [inner_add_right, hfw, hfw', add_zero]
  have hD := dLines_two_extendFamily_subset hf hu1 hfu hL
    (dPlus_extension_lines hf h2 hfw hfw' hw hc hL h1 h2')
  simpa using hasDLines_of (orthonormal_extendFamily hf hu1 hfu) hD

/-- [LT, proof of Theorem 7.21, `n = 8`] Two copies of the roots `½ ∑ τ i f i` with
`∏ τ i = λ` and `∏ τ i = 1` in a `3`-system force `λ = 1`. -/
theorem dPlus_eight_compare {f : Fin 8 → V} (hf : Orthonormal ℂ f) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) {l : ℂ} (hl : l = 1 ∨ l = -1)
    (h1 : ℂ ∙ dPlusRoot f 0 (fun _ => 1) ∈ L)
    (h2 : ∀ τ : Fin 8 → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = l →
      ℂ ∙ dPlusRoot f 0 τ ∈ L) : l = 1 := by
  have hf0 : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun i => inner_zero_right _
  set τ : Fin 8 → ℂ := fun i => if i = 0 then l else 1 with hτ
  have hτs : ∀ i, τ i = 1 ∨ τ i = -1 := fun i => by
    simp only [hτ]; split_ifs
    · exact hl
    · exact Or.inl rfl
  have hτp : ∏ i, τ i = l := by simp [hτ]
  have hn := inner_self_dPlusRoot (f := f) (w := 0) hf hf0 (σ := fun _ => 1) (fun _ => Or.inl rfl)
  have hnτ := inner_self_dPlusRoot (f := f) (w := 0) hf hf0 hτs
  simp only [inner_zero_right, Fintype.card_fin, add_zero] at hn hnτ
  have hA := norm_inner_sq_of_three hL (by rw [hn]; norm_num) (by rw [hnτ]; norm_num) h1
    (h2 τ hτs hτp)
  rw [inner_dPlusRoot_dPlusRoot hf hf0 hf0, inner_zero_right] at hA
  rcases hl with rfl | rfl
  · rfl
  · exfalso
    simp [hτ, Fin.sum_univ_succ] at hA
    norm_num at hA

/-- [LT, proof of Theorem 7.21, `n = 6`] Comparison of two copies of the roots
`½ ∑ σ i f i + w` with `|w|² = ½`. -/
theorem dPlus_six_compare {f : Fin 6 → V} (hf : Orthonormal ℂ f) {w w' : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw' : ∀ i, inner ℂ (f i) w' = 0)
    (hw : inner ℂ w w = (1 / 2 : ℂ)) (hw' : inner ℂ w' w' = (1 / 2 : ℂ))
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) {l : ℂ} (hl : l = 1 ∨ l = -1)
    (h1 : ∀ σ : Fin 6 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) → ∏ i, σ i = 1 → ℂ ∙ dPlusRoot f w σ ∈ L)
    (h2 : ∀ τ : Fin 6 → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = l →
      ℂ ∙ dPlusRoot f w' τ ∈ L) :
    (l = 1 ∧ (w' = w ∨ w' = -w)) ∨ HasDLines 2 L 7 := by
  set c := inner ℂ w w' with hc
  have hn : ∀ {u : V} {σ : Fin 6 → ℂ}, (∀ i, inner ℂ (f i) u = 0) → inner ℂ u u = (1 / 2 : ℂ) →
      (∀ i, σ i = 1 ∨ σ i = -1) → inner ℂ (dPlusRoot f u σ) (dPlusRoot f u σ) = (2 : ℂ) := by
    intro u σ hfu hu hσ
    rw [inner_self_dPlusRoot hf hfu hσ, hu]; norm_num
  have hC : c.re ^ 2 + c.im ^ 2 ≤ 1 / 4 := by
    rw [← sq_norm_eq]
    have h1' := norm_sq_of_inner_self (r := 1 / 2) (by rw [hw]; push_cast; ring)
    have h2' := norm_sq_of_inner_self (r := 1 / 2) (by rw [hw']; push_cast; ring)
    calc ‖c‖ ^ 2 ≤ (‖w‖ * ‖w'‖) ^ 2 := by gcongr; exact norm_inner_le_norm (𝕜 := ℂ) w w'
      _ = 1 / 4 := by rw [mul_pow, h1', h2']; norm_num
  have hone : ∀ i : Fin 6, ((fun _ => (1 : ℂ)) i) = 1 ∨ ((fun _ => (1 : ℂ)) i) = -1 :=
    fun _ => Or.inl rfl
  have hr0 := h1 _ hone (by simp)
  have hn0 := hn hfw hw hone
  rcases hl with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    set π₁ : Fin 6 → ℂ := ![1, 1, 1, 1, -1, -1]
    set π₂ : Fin 6 → ℂ := ![1, 1, -1, -1, -1, -1]
    have hs₁ : ∀ i, π₁ i = 1 ∨ π₁ i = -1 := fun i => by fin_cases i <;> simp [π₁]
    have hs₂ : ∀ i, π₂ i = 1 ∨ π₂ i = -1 := fun i => by fin_cases i <;> simp [π₂]
    have hA := norm_inner_sq_of_three hL hn0 (hn hfw' hw' hs₁) hr0
      (h2 π₁ hs₁ (by simp [π₁, Fin.prod_univ_succ]))
    have hB := norm_inner_sq_of_three hL hn0 (hn hfw' hw' hs₂) hr0
      (h2 π₂ hs₂ (by simp [π₂, Fin.prod_univ_succ]))
    have hi1 : inner ℂ (dPlusRoot f w fun _ => 1) (dPlusRoot f w' π₁) = 1 / 2 + c := by
      rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', ← hc]
      simp [π₁, Fin.sum_univ_succ]; ring
    have hi2 : inner ℂ (dPlusRoot f w fun _ => 1) (dPlusRoot f w' π₂) = -1 / 2 + c := by
      rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', ← hc]
      simp [π₂, Fin.sum_univ_succ]; ring
    rw [hi1, sq_norm_eq] at hA
    rw [hi2, sq_norm_eq] at hB
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] at hA hB
    have hcases : c = 1 / 2 ∨ c = -1 / 2 := by
      set p := c.re
      set q := c.im
      have key : (p = 1 / 2 ∧ q = 0) ∨ (p = -1 / 2 ∧ q = 0) := by
        rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
        all_goals first
          | exact Or.inl ⟨by nlinarith [sq_nonneg q, sq_nonneg p],
              by nlinarith [sq_nonneg q, sq_nonneg p]⟩
          | exact Or.inr ⟨by nlinarith [sq_nonneg q, sq_nonneg p],
              by nlinarith [sq_nonneg q, sq_nonneg p]⟩
      rcases key with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · left; apply Complex.ext <;> simp [hp, hq, p, q]
      · right; apply Complex.ext <;> simp [hp, hq, p, q]
    rcases hcases with h | h
    · left
      have h0 : inner ℂ (w' - w) (w' - w) = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hw, hw', ← inner_conj_symm w' w,
          show inner ℂ w w' = 1 / 2 from hc.symm.trans h]
        simp only [map_div₀, map_one, map_ofNat]; norm_num
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    · right
      have h0 : inner ℂ (w' + w) (w' + w) = 0 := by
        rw [inner_add_left, inner_add_right, inner_add_right, hw, hw', ← inner_conj_symm w' w,
          show inner ℂ w w' = -1 / 2 from hc.symm.trans h]
        simp only [map_div₀, map_neg, map_one, map_ofNat]; norm_num
      exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp h0)
  · right
    set τ₁ : Fin 6 → ℂ := ![-1, 1, 1, 1, 1, 1]
    set τ₂ : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]
    have hs₁ : ∀ i, τ₁ i = 1 ∨ τ₁ i = -1 := fun i => by fin_cases i <;> simp [τ₁]
    have hs₂ : ∀ i, τ₂ i = 1 ∨ τ₂ i = -1 := fun i => by fin_cases i <;> simp [τ₂]
    have hB := norm_inner_sq_of_three hL hn0 (hn hfw' hw' hs₂) hr0
      (h2 τ₂ hs₂ (by simp [τ₂, Fin.prod_univ_succ]))
    have hi2 : inner ℂ (dPlusRoot f w fun _ => 1) (dPlusRoot f w' τ₂) = c := by
      rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', ← hc]
      simp [τ₂, Fin.sum_univ_succ]
    rw [hi2, sq_norm_eq] at hB
    have hc0 : c = 0 := by
      rcases hB with hB | hB | hB
      · apply Complex.ext <;> simp <;> nlinarith [sq_nonneg c.re, sq_nonneg c.im]
      all_goals exfalso; nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    simpa using hasDLines_of_dPlus_extension hf (by simp) hfw hfw' (by rw [hw]; norm_num)
      (by rw [hw']; norm_num) (by rw [← hc, hc0]; norm_num) hL.2.1 h1
      fun τ hτ hτp => h2 τ hτ (by rw [hτp]; norm_num)

/-- [LT, proof of Theorem 7.21, `n = 5`] Comparison of two copies of the roots
`½ ∑ σ i f i + w` with `|w|² = ¾`. -/
theorem dPlus_five_compare {f : Fin 5 → V} (hf : Orthonormal ℂ f) {w w' : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hfw' : ∀ i, inner ℂ (f i) w' = 0)
    (hw : inner ℂ w w = (3 / 4 : ℂ)) (hw' : inner ℂ w' w' = (3 / 4 : ℂ))
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L)
    (h1 : ∀ σ : Fin 5 → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) → ∏ i, σ i = 1 → ℂ ∙ dPlusRoot f w σ ∈ L)
    (h2 : ∀ τ : Fin 5 → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = 1 →
      ℂ ∙ dPlusRoot f w' τ ∈ L) :
    w' = w ∨ HasDLines 2 L 6 := by
  set c := inner ℂ w w' with hc
  have hn : ∀ {u : V} {σ : Fin 5 → ℂ}, (∀ i, inner ℂ (f i) u = 0) → inner ℂ u u = (3 / 4 : ℂ) →
      (∀ i, σ i = 1 ∨ σ i = -1) → inner ℂ (dPlusRoot f u σ) (dPlusRoot f u σ) = (2 : ℂ) := by
    intro u σ hfu hu hσ
    rw [inner_self_dPlusRoot hf hfu hσ, hu]; norm_num
  have hC : c.re ^ 2 + c.im ^ 2 ≤ 9 / 16 := by
    rw [← sq_norm_eq]
    have h1' := norm_sq_of_inner_self (r := 3 / 4) (by rw [hw]; push_cast; ring)
    have h2' := norm_sq_of_inner_self (r := 3 / 4) (by rw [hw']; push_cast; ring)
    calc ‖c‖ ^ 2 ≤ (‖w‖ * ‖w'‖) ^ 2 := by gcongr; exact norm_inner_le_norm (𝕜 := ℂ) w w'
      _ = 9 / 16 := by rw [mul_pow, h1', h2']; norm_num
  have hone : ∀ i : Fin 5, ((fun _ => (1 : ℂ)) i) = 1 ∨ ((fun _ => (1 : ℂ)) i) = -1 :=
    fun _ => Or.inl rfl
  have hr0 := h1 _ hone (by simp)
  have hn0 := hn hfw hw hone
  set π₁ : Fin 5 → ℂ := ![1, 1, 1, -1, -1]
  set π₂ : Fin 5 → ℂ := ![1, -1, -1, -1, -1]
  have hs₁ : ∀ i, π₁ i = 1 ∨ π₁ i = -1 := fun i => by fin_cases i <;> simp [π₁]
  have hs₂ : ∀ i, π₂ i = 1 ∨ π₂ i = -1 := fun i => by fin_cases i <;> simp [π₂]
  have hA := norm_inner_sq_of_three hL hn0 (hn hfw' hw' hs₁) hr0
    (h2 π₁ hs₁ (by simp [π₁, Fin.prod_univ_succ]))
  have hB := norm_inner_sq_of_three hL hn0 (hn hfw' hw' hs₂) hr0
    (h2 π₂ hs₂ (by simp [π₂, Fin.prod_univ_succ]))
  have hi1 : inner ℂ (dPlusRoot f w fun _ => 1) (dPlusRoot f w' π₁) = 1 / 4 + c := by
    rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', ← hc]
    simp [π₁, Fin.sum_univ_succ]
  have hi2 : inner ℂ (dPlusRoot f w fun _ => 1) (dPlusRoot f w' π₂) = -3 / 4 + c := by
    rw [inner_dPlusRoot_dPlusRoot hf hfw hfw', ← hc]
    simp [π₂, Fin.sum_univ_succ]; ring
  rw [hi1, sq_norm_eq] at hA
  rw [hi2, sq_norm_eq] at hB
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat] at hA hB
  have hcases : c = 3 / 4 ∨ c = -1 / 4 := by
    set p := c.re
    set q := c.im
    have key : (p = 3 / 4 ∧ q = 0) ∨ (p = -1 / 4 ∧ q = 0) := by
      rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
      all_goals first
        | exact Or.inl ⟨by nlinarith [sq_nonneg q, sq_nonneg p],
            by nlinarith [sq_nonneg q, sq_nonneg p]⟩
        | exact Or.inr ⟨by nlinarith [sq_nonneg q, sq_nonneg p],
            by nlinarith [sq_nonneg q, sq_nonneg p]⟩
    rcases key with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · left; apply Complex.ext <;> simp [hp, hq, p, q]
    · right; apply Complex.ext <;> simp [hp, hq, p, q]
  rcases hcases with h | h
  · left
    have h0 : inner ℂ (w' - w) (w' - w) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hw, hw', ← inner_conj_symm w' w,
        show inner ℂ w w' = 3 / 4 from hc.symm.trans h]
      simp only [map_div₀, map_ofNat]; norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · right
    simpa using hasDLines_of_dPlus_extension hf (by simp) hfw hfw' (by rw [hw]; norm_num)
      (by rw [hw']; norm_num) (by rw [← hc, h]; norm_num) hL.2.1 h1
      fun τ hτ hτp => h2 τ hτ (by rw [hτp]; norm_num)

end DCompare

section DMax

/-- A star-closed subsystem of a `3`-system containing `D_m^{(2)}`, `m ≥ 3`, is a `3`-system. -/
theorem isKSystem_three_of_dLines_two_subset {m : ℕ} (hm : 3 ≤ m) {g : Fin m → V}
    (hg : Orthonormal ℂ g) {L N : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hNL : N ⊆ L)
    (hNs : IsStarClosed N) (hDN : dLines g 2 ⊆ N) : IsKSystem 3 N := by
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have i1 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have i2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h1n : starRingEnd ℂ (1 : ℂ) * 1 = 1 := by simp
  refine IsKSystem.of_subset hL hNL hNs (hDN ⟨_, _, i0, 1, one_pow 2, rfl⟩)
    (hDN ⟨_, _, i1, 1, one_pow 2, rfl⟩) ?_
  refine (orderOf_lineReflection_mul_of_inner_self_eq_two (inner_self_sub_smul hg i0 h1n)
    (inner_self_sub_smul hg i1 h1n)).1 ?_
  rw [inner_sub_smul_sub_smul hg]
  simp [i0, i1, i2]

omit [FiniteDimensional ℂ V] in
/-- A line `⟨x⟩` with `(f i, x) ≠ 0` for some `i` is not orthogonal to all of `D_m^{(2)}`. -/
theorem exists_dLines_two_not_isOrtho {m : ℕ} (hm : 2 ≤ m) {g : Fin m → V} {x : V} {i : Fin m}
    (hi : inner ℂ (g i) x ≠ 0) : ∃ a ∈ dLines g 2, ¬ a ⟂ ℂ ∙ x := by
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  by_contra! h
  have h1 := h _ ⟨i, j, hij, 1, one_pow 2, rfl⟩
  have h2 := h _ ⟨i, j, hij, -1, by norm_num, rfl⟩
  rw [Submodule.isOrtho_span] at h1 h2
  have e1 := h1 rfl rfl
  have e2 := h2 rfl rfl
  rw [inner_sub_left, inner_smul_left] at e1 e2
  simp only [map_one, one_mul, map_neg, neg_mul] at e1 e2
  exact hi (by linear_combination (e1 + e2) / 2)

/-- [LT, proof of Theorem 7.31] If the lines of `D_n + ℤ(½ ∑ f i + w)` form a proper subsystem of
an indecomposable `3`-system `L`, then `L` has a further line `⟨x⟩` with `(f i, x) ≠ 0` for some
`i`. -/
theorem exists_root_not_isOrtho_dPlus {n : ℕ} (hn : 0 < n) {f : Fin n → V} (hf : Orthonormal ℂ f)
    {w : V}
    (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((8 - Fintype.card (Fin n) : ℝ) / 4 : ℝ)) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L)
    (hML : latticeLines (dPlusLattice f w) ⊆ L) (hne : latticeLines (dPlusLattice f w) ≠ L) :
    ∃ x : V, inner ℂ x x = (2 : ℂ) ∧ ℂ ∙ x ∈ L ∧ ℂ ∙ x ∉ latticeLines (dPlusLattice f w) ∧
      ∃ i, inner ℂ (f i) x ≠ 0 := by
  set M := latticeLines (dPlusLattice f w) with hM
  have hh : inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfw, hw]; push_cast; ring
  have hMs : IsStarClosed M := isStarClosed_latticeLines (isIntegralLattice_dPlusLattice hf hfw hh)
  have hh₀M := seeds_subset_latticeLines_dPlusLattice hf hfw hw (Or.inr rfl)
  obtain ⟨ℓ, hℓL, hℓM, a, haM, haℓ⟩ : ∃ ℓ ∈ L, ℓ ∉ M ∧ ∃ a ∈ M, ¬ a ⟂ ℓ := by
    by_contra! h
    obtain ⟨ℓ, hℓL, hℓM⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hML hne)
    exact hind ⟨M, L \ M, Set.union_sdiff_cancel hML, Set.disjoint_sdiff_right, ⟨_, hh₀M⟩,
      ⟨ℓ, hℓL, hℓM⟩, fun a ha b hb => h b hb.1 hb.2 a ha⟩
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 hℓL
  by_cases hx : ∃ i, inner ℂ (f i) x ≠ 0
  · exact ⟨x, hx2, hℓL, hℓM, hx⟩
  push Not at hx
  obtain ⟨r, ⟨hrΛ, -⟩, rfl⟩ := haM
  have hrx : inner ℂ r x ≠ 0 := fun h => haℓ (Submodule.isOrtho_span.mpr fun u hu v hv => by
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]; exact h)
  -- `r = m + c h` with `m ⟂ x`, so `(h, x) ≠ 0`.
  set h := dPlusVector f w with hhdef
  have hsum0 : ∀ y : Fin n → ℂ, inner ℂ (∑ i, y i • f i) x = 0 := fun y => by
    rw [sum_inner]; simp [inner_smul_left, hx]
  have hhx : inner ℂ h x ≠ 0 := by
    obtain ⟨_, ⟨y, -, -, rfl⟩, c, -, rfl⟩ := hrΛ
    intro h0
    apply hrx
    rw [inner_add_left, hsum0, inner_smul_left, h0, mul_zero, zero_add]
  set c := inner ℂ h x with hc
  have hxh : inner ℂ x h = starRingEnd ℂ c := by rw [hc, inner_conj_symm]
  refine ⟨x - c • h, ?_, span_reflect_mem hL.2.1 hh (hML hh₀M) hℓL, ?_, ?_⟩
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hx2, hh, hxh, ← hc]
    ring
  · intro hmem
    have := span_reflect_mem hMs hh hh₀M hmem
    rw [inner_sub_right, inner_smul_right, hh, ← hc,
      show x - c • h - (c - c * 2) • h = x by module] at this
    exact hℓM this
  · refine ⟨⟨0, hn⟩, ?_⟩
    have hfh : inner ℂ (f ⟨0, hn⟩) h = 1 / 2 := by
      have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
        orthonormal_iff_ite.mp hf i j
      simp only [hhdef, dPlusVector, inner_add_right, inner_sum, inner_smul_right, hee, hfw,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]
    rw [inner_sub_right, inner_smul_right, hx, hfh, zero_sub, neg_ne_zero]
    exact mul_ne_zero hhx (by norm_num)

/-- [LT, proofs of Theorems 7.28 and 7.29] If `m = 5, 6, 8` is maximal with `D_m^{(2)} ⊆ L`,
`L` has no `D_3^{(3)}`, and the lines of `D_m + ℤ(½ ∑ f i + w)` lie in `L`, then `L` is this line
system. -/
theorem eq_latticeLines_dPlusLattice_of_max {n : ℕ} (hn : n = 5 ∨ n = 6 ∨ n = 8)
    {f : Fin n → V} (hf : Orthonormal ℂ f) {w : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((8 - Fintype.card (Fin n) : ℝ) / 4 : ℝ)) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L) (h3 : ¬ HasDLines 3 L 3)
    (hML : latticeLines (dPlusLattice f w) ⊆ L) (hmax : ∀ k, n < k → ¬ HasDLines 2 L k) :
    L = latticeLines (dPlusLattice f w) := by
  have hn3 : 3 ≤ n := by omega
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn3
  by_contra hne
  set M := latticeLines (dPlusLattice f w) with hM
  have hh : inner ℂ (dPlusVector f w) (dPlusVector f w) = (2 : ℂ) := by
    rw [inner_dPlusVector_self hf hfw, hw]; push_cast; ring
  have hMs : IsStarClosed M := isStarClosed_latticeLines (isIntegralLattice_dPlusLattice hf hfw hh)
  obtain ⟨x, hx2, hxL, hxM, i, hi⟩ :=
    exists_root_not_isOrtho_dPlus (by omega) hf hfw hw hL hind hML (Ne.symm hne)
  have hseeds := seeds_subset_latticeLines_dPlusLattice hf hfw hw
  have hDM : dLines f 2 ⊆ M := fun ℓ h => hseeds (Or.inl h)
  have hxD : ℂ ∙ x ∉ dLines f 2 := fun h => hxM (hDM h)
  have hSL : dLines f 2 ∪ {ℂ ∙ x} ⊆ L :=
    Set.union_subset (hDM.trans hML) (Set.singleton_subset_iff.mpr hxL)
  set N := starClosure L (dLines f 2 ∪ {ℂ ∙ x}) with hN
  have hNL : N ⊆ L := starClosure_subset_of le_rfl hL.2.1 hSL
  have hNs : IsStarClosed N := isStarClosed_starClosure
  have hDN : dLines f 2 ⊆ N := fun ℓ h => subset_starClosure (Or.inl h)
  have hxN : ℂ ∙ x ∈ N := subset_starClosure (Or.inr rfl)
  have hXind : ¬ IsDecomposable (dLines f 2 ∪ {ℂ ∙ x}) := by
    rw [Set.union_singleton]
    obtain ⟨a, ha, hax⟩ := exists_dLines_two_not_isOrtho (by omega) hi
    exact not_isDecomposable_insert (not_isDecomposable_dLines hf hcard (by norm_num)) hxD ha hax
  have hNind := not_isDecomposable_starClosure hL.2.1 hSL hXind
  have hN3 := isKSystem_three_of_dLines_two_subset hn3 hf hL hNL hNs hDN
  have hNeq := starClosure_starClosure hL.2.1 hSL
  have h3i : ∃ h j l : Fin n, h ≠ j ∧ h ≠ l ∧ j ≠ l :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  rcases dTwo_extension hf h3i hN3 hNind hDN hx2 hxN hxD hNeq with
    ⟨g', hg'1, hfg', hNeq'⟩ | ⟨-, ε, hε, w₃, hw₃f, hw₃w, hNlat⟩ |
    ⟨-, ε, hε, h₀, w₃, hw₃f, hw₃w, hNlat⟩
  · exact hmax (n + 1) (by omega)
      (by simpa using hasDLines_of (orthonormal_extendFamily hf hg'1 hfg') (hNeq' ▸ hNL))
  rotate_left
  · -- `dThetaLattice` contains `D_3^{(3)}`.
    exfalso
    apply h3
    have hεn : ∀ i, starRingEnd ℂ (ε i) * ε i = 1 := fun i => by
      rcases hε i with h | h <;> rw [h] <;> simp
    have hf₃ := orthonormal_smul_family hf hεn
    have hD₃ : dLines (fun i => ε i • f i) 2 ⊆ N := by
      rw [dLines_smul_eq (by norm_num) (fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num)]
      exact hDN
    obtain ⟨j, l, hj, hl, hjl⟩ : ∃ j l : Fin n, h₀ ≠ j ∧ h₀ ≠ l ∧ j ≠ l := by
      by_cases h0 : h₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by rw [h0]; simp [Fin.ext_iff],
          by rw [h0]; simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      by_cases h1 : h₀ = ⟨1, by omega⟩
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by rw [h1]; simp [Fin.ext_iff],
          by rw [h1]; simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h0, h1, by simp [Fin.ext_iff]⟩
    have hhN : ℂ ∙ dThetaCoset (fun i => ε i • f i) w₃ h₀ ∅ ∈ N := by
      rw [hNlat]
      exact ⟨_, ⟨⟨0, ⟨0, fun _ => eisenstein.zero_mem, ⟨0, eisenstein.zero_mem, by simp⟩,
        by simp⟩, 1, eisenstein.one_mem, by simp⟩, inner_dThetaCoset_self hf₃ hw₃f hw₃w h₀ ∅⟩,
        rfl⟩
    exact (hasDLines_three_of_dTheta hf₃ hw₃f hw₃w hj hl hjl hNs hD₃ hhN).mono hNL
  -- `dPlusLattice`: `N ⊆ M`.
  apply hxM
  have hε0 : ∀ i, ε i ^ 2 = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hεn : ∀ i, starRingEnd ℂ (ε i) * ε i = 1 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> simp
  have hf₃ : Orthonormal ℂ fun i => ε i • f i := orthonormal_smul_family hf hεn
  have hfw₃ : ∀ i, inner ℂ (f i) w₃ = 0 := fun i => by
    have := hw₃f i
    rw [inner_smul_left] at this
    exact (mul_eq_zero.mp this).resolve_left (by rcases hε i with h | h <;> rw [h] <;> simp)
  set l := ∏ i, ε i with hl
  have hl' : l = 1 ∨ l = -1 := by
    rw [hl]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hε a with h | h <;> rcases ih with h' | h' <;> rw [h, h'] <;> norm_num
  have hl2 : l * l = 1 := by rcases hl' with h | h <;> rw [h] <;> norm_num
  have hl0 : l ≠ 0 := by rcases hl' with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ σ : Fin n → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) → ∏ i, σ i = 1 →
      ℂ ∙ dPlusRoot f w σ ∈ L := fun σ hσ hp =>
    hML (dPlusRoot_mem_latticeLines hf hfw hw hσ hp)
  have h2 : ∀ τ : Fin n → ℂ, (∀ i, τ i = 1 ∨ τ i = -1) → ∏ i, τ i = l →
      ℂ ∙ dPlusRoot f w₃ τ ∈ L := by
    intro τ hτ hτp
    have hσ : ∀ i, τ i * ε i = 1 ∨ τ i * ε i = -1 := fun i => by
      rcases hτ i with h | h <;> rcases hε i with h' | h' <;> rw [h, h'] <;> norm_num
    have hσp : ∏ i, τ i * ε i = 1 := by rw [Finset.prod_mul_distrib, hτp, ← hl, hl2]
    have := dPlusRoot_mem_latticeLines hf₃ hw₃f hw₃w hσ hσp
    rw [← hNlat, dPlusRoot_smul_family] at this
    have heq : (fun i => τ i * ε i * ε i) = τ := funext fun i => by
      rw [mul_assoc, ← sq, hε0, mul_one]
    rw [heq] at this
    exact hNL this
  rw [hNlat] at hxN
  -- It suffices to show that the generator of the second lattice lies in `M`.
  suffices hgen : ℂ ∙ dPlusRoot f w₃ ε ∈ M by
    refine latticeLines_dPlusLattice_subset hf₃ hw₃f hw₃w
      (by rcases hn with rfl | rfl | rfl <;> simp) hMs
      (by rw [dLines_smul_eq (by norm_num) hε0]; exact hDM) ?_ hxN
    rw [← dPlusRoot_one, dPlusRoot_smul_family]
    simpa using hgen
  have hlε : ∀ i, l * ε i = 1 ∨ l * ε i = -1 := fun i => by
    rcases hl' with h | h <;> rcases hε i with h' | h' <;> rw [h, h'] <;> norm_num
  rcases hn with rfl | rfl | rfl
  · -- `n = 5`: normalise the second copy by `l`.
    set w₂ := l • w₃ with hw₂
    have hfw₂ : ∀ i, inner ℂ (f i) w₂ = 0 := fun i => by rw [hw₂, inner_smul_right, hfw₃, mul_zero]
    have hwc : inner ℂ w w = (3 / 4 : ℂ) := by rw [hw]; norm_num
    have hw₂c : inner ℂ w₂ w₂ = (3 / 4 : ℂ) := by
      rw [hw₂, inner_smul_left, inner_smul_right, hw₃w, ← mul_assoc]
      rcases hl' with h | h <;> rw [h] <;> norm_num
    have h2' : ∀ π : Fin 5 → ℂ, (∀ i, π i = 1 ∨ π i = -1) → ∏ i, π i = 1 →
        ℂ ∙ dPlusRoot f w₂ π ∈ L := by
      intro π hπ hπp
      have hlπ : ∀ i, l * π i = 1 ∨ l * π i = -1 := fun i => by
        rcases hl' with h | h <;> rcases hπ i with h' | h' <;> rw [h, h'] <;> norm_num
      have hlπp : ∏ i, l * π i = l := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hπp,
          mul_one]
        rcases hl' with h | h <;> rw [h] <;> norm_num
      have := span_smul_mem hl0 (h2 _ hlπ hlπp)
      rw [← dPlusRoot_smul] at this
      have heq : (fun i => l * (l * π i)) = π := funext fun i => by rw [← mul_assoc, hl2, one_mul]
      rwa [heq] at this
    rcases dPlus_five_compare hf hfw hfw₂ hwc hw₂c hL h1 h2' with hww | hD6
    · have hw₃ : w₃ = l • w := by rw [← hww, hw₂, smul_smul, hl2, one_smul]
      have := span_smul_mem hl0 (dPlusRoot_mem_latticeLines hf hfw hw hlε (by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hl]
          rcases hl' with h | h <;> rw [h] <;> norm_num))
      rw [← dPlusRoot_smul, ← hw₃] at this
      have heq : (fun i => l * (l * ε i)) = ε := funext fun i => by rw [← mul_assoc, hl2, one_mul]
      rwa [heq] at this
    · exact absurd hD6 (hmax 6 (by norm_num))
  · -- `n = 6`.
    have hwc : inner ℂ w w = (1 / 2 : ℂ) := by rw [hw]; norm_num
    have hw₃c : inner ℂ w₃ w₃ = (1 / 2 : ℂ) := by rw [hw₃w]; norm_num
    rcases dPlus_six_compare hf hfw hfw₃ hwc hw₃c hL hl' h1 h2 with ⟨hl1, hww | hww⟩ | hD7
    · rw [hww]
      exact dPlusRoot_mem_latticeLines hf hfw hw hε (by rw [← hl, hl1])
    · rw [hww]
      have hnε : ∀ i, -ε i = 1 ∨ -ε i = -1 := fun i => by
        rcases hε i with h | h <;> rw [h] <;> norm_num
      have := span_smul_mem (show (-1 : ℂ) ≠ 0 by norm_num)
        (dPlusRoot_mem_latticeLines hf hfw hw hnε (by
          rw [Finset.prod_neg, ← hl, hl1]; norm_num))
      rw [← dPlusRoot_smul] at this
      have heq : (fun i => (-1 : ℂ) * -ε i) = ε := funext fun i => by ring
      rwa [heq, neg_one_smul] at this
    · exact absurd hD7 (hmax 7 (by norm_num))
  · -- `n = 8`: here `w = w₃ = 0`.
    have hw0 : w = 0 := inner_self_eq_zero.mp (by rw [hw]; norm_num)
    have hw₃0 : w₃ = 0 := inner_self_eq_zero.mp (by rw [hw₃w]; norm_num)
    subst hw0 hw₃0
    have hl1 := dPlus_eight_compare hf hL hl' (h1 _ (fun _ => Or.inl rfl) (by simp)) h2
    exact dPlusRoot_mem_latticeLines hf hfw hw hε (by rw [← hl, hl1])

end DMax

section Assembly

/-- The lines of `dThetaLattice` for a sign change of an orthonormal family contain
`D_3^{(3)}`. -/
theorem hasDLines_three_of_dThetaLattice {n : ℕ} (hn : 3 ≤ n) {f : Fin n → V}
    (hf : Orthonormal ℂ f) {ε : Fin n → ℂ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {h₀ : Fin n} {w : V}
    (hw₃f : ∀ i, inner ℂ (ε i • f i) w = 0)
    (hw₃w : inner ℂ w w = ((6 - Fintype.card (Fin n) : ℝ) / 4 : ℝ)) :
    HasDLines 3 (latticeLines (dThetaLattice (fun i => ε i • f i) h₀ w)) 3 := by
  have hεn : ∀ i, starRingEnd ℂ (ε i) * ε i = 1 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> simp
  have hf₃ := orthonormal_smul_family hf hεn
  have hΛ := isIntegralLattice_dThetaLattice hf₃ hw₃f h₀ hw₃w
  obtain ⟨j, l, hj, hl, hjl⟩ : ∃ j l : Fin n, h₀ ≠ j ∧ h₀ ≠ l ∧ j ≠ l := by
    by_cases h0 : h₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by rw [h0]; simp [Fin.ext_iff],
        by rw [h0]; simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    by_cases h1 : h₀ = ⟨1, by omega⟩
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by rw [h1]; simp [Fin.ext_iff],
        by rw [h1]; simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h0, h1, by simp [Fin.ext_iff]⟩
  have hhN : ℂ ∙ dThetaCoset (fun i => ε i • f i) w h₀ ∅ ∈
      latticeLines (dThetaLattice (fun i => ε i • f i) h₀ w) :=
    ⟨_, ⟨⟨0, ⟨0, fun _ => eisenstein.zero_mem, ⟨0, eisenstein.zero_mem, by simp⟩,
      by simp⟩, 1, eisenstein.one_mem, by simp⟩, inner_dThetaCoset_self hf₃ hw₃f hw₃w h₀ ∅⟩, rfl⟩
  have hD : dLines (fun i => ε i • f i) 2 ⊆ latticeLines (dThetaLattice (fun i => ε i • f i) h₀ w) := by
    rintro _ ⟨a, b, hab, η, hη, rfl⟩
    have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
    have hη' : η = 1 ∨ η = -1 := by
      have : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    set e := fun i => ε i • f i
    refine ⟨e a - η • e b, ⟨⟨e a - η • e b, ⟨Pi.single a 1 + Pi.single b (-η), fun k => ?_,
      ⟨(1 - η) / 2, ?_, ?_⟩, ?_⟩, 0, eisenstein.zero_mem, by simp⟩,
      inner_self_sub_smul hf₃ hab hηn⟩, rfl⟩
    · refine eisenstein.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs <;>
        rcases hη' with rfl | rfl <;>
        first | exact eisenstein.one_mem | exact eisenstein.zero_mem |
          exact eisenstein.neg_mem eisenstein.one_mem |
          simp
    · rcases hη' with rfl | rfl
      · simp
      · simp
    · simp [Finset.sum_add_distrib, Finset.sum_pi_single']; ring
    · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, sub_eq_add_neg]
  exact hasDLines_three_of_dTheta hf₃ hw₃f hw₃w hj hl hjl (isStarClosed_latticeLines hΛ) hD hhN

/-- [LT, Theorem 7.21 and proofs of Theorems 7.28 and 7.29] The indecomposable `3`-systems
without `D_3^{(3)}`, for a maximal `D_m^{(2)}`, `m ≥ 4`; part of [LT, Theorem 7.31]. -/
theorem threeSystem_D_of_max {m : ℕ} (hm4 : 4 ≤ m) {g : Fin m → V} (hg : Orthonormal ℂ g)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L) (hfin : L.Finite)
    (h3 : ¬ HasDLines 3 L 3) (hDL : dLines g 2 ⊆ L) (hmax : ∀ k, m < k → ¬ HasDLines 2 L k) :
    (∃ m, 4 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 2) ∨
    (∃ f : Fin 5 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (3 / 4 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (1 / 2 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 8 → V, Orthonormal ℂ f ∧ L = latticeLines (dPlusLattice f 0)) := by
  have hcard : 3 ≤ Fintype.card (Fin m) := by simp; omega
  have hDs := isStarClosed_dLines hg (by norm_num : 0 < 2)
  have hDind := not_isDecomposable_dLines hg hcard (by norm_num : 0 < 2)
  have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hDne : (dLines g 2).Nonempty := ⟨_, ⟨_, _, hi01, 1, one_pow 2, rfl⟩⟩
  by_cases hLD : dLines g 2 = L
  · exact Or.inl ⟨m, hm4, g, hg, hLD.symm⟩
  obtain ⟨M₁, hDM, hM₁L, hM₁s, hM₁ind, ℓ, hℓM, hℓD, hM₁eq⟩ :=
    exists_simpleExtension hDs hL.2.1 hDL hDind hind hDne hfin hLD
  have hM₁3 := isKSystem_three_of_dLines_two_subset (by omega) hg hL hM₁L hM₁s hDM
  obtain ⟨x, hx2, rfl⟩ := exists_root_of_mem hL.1 (hM₁L hℓM)
  have h3i : ∃ h j l : Fin m, h ≠ j ∧ h ≠ l ∧ j ≠ l :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  rcases dTwo_extension hg h3i hM₁3 hM₁ind hDM hx2 hℓM hℓD hM₁eq with
    ⟨g', hg'1, hgg', hM₁eq'⟩ | ⟨hc8, ε, hε, w, hw, hww, hM₁lat⟩ |
    ⟨-, ε, hε, h₀, w, hw, hww, hM₁lat⟩
  · exfalso
    exact hmax (m + 1) (by omega)
      (by simpa using hasDLines_of (orthonormal_extendFamily hg hg'1 hgg') (hM₁eq' ▸ hM₁L))
  · have hεn : ∀ i, starRingEnd ℂ (ε i) * ε i = 1 := fun i => by
      rcases hε i with h | h <;> rw [h] <;> simp
    have hf' : Orthonormal ℂ fun i => ε i • g i := orthonormal_smul_family hg hεn
    have hM₁L' := hM₁lat ▸ hM₁L
    simp only [Fintype.card_fin] at hc8
    obtain rfl | rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    · exact absurd ((hasDLines_five_of_dPlus_four hf' hw hww).mono hM₁L') (hmax 5 (by norm_num))
    · exact Or.inr (Or.inl ⟨_, hf', w, hw, by rw [hww]; norm_num,
        eq_latticeLines_dPlusLattice_of_max (Or.inl rfl) hf' hw hww hL hind h3 hM₁L' hmax⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hf', w, hw, by rw [hww]; norm_num,
        eq_latticeLines_dPlusLattice_of_max (Or.inr (Or.inl rfl)) hf' hw hww hL hind h3 hM₁L'
          hmax⟩))
    · exact absurd ((hasDLines_eight_of_dPlus_seven hf' hw hww).mono hM₁L')
        (hmax 8 (by norm_num))
    · have hw0 : w = 0 := inner_self_eq_zero.mp (by rw [hww]; norm_num)
      subst hw0
      exact Or.inr (Or.inr (Or.inr ⟨_, hf',
        eq_latticeLines_dPlusLattice_of_max (Or.inr (Or.inr rfl)) hf' hw hww hL hind h3 hM₁L'
          hmax⟩))
  · exfalso
    exact h3 ((hasDLines_three_of_dThetaLattice (by omega) hg hε hw hww).mono (hM₁lat ▸ hM₁L))

/-- [LT, proofs of Theorems 7.28 and 7.29] An indecomposable finite `3`-system without
`D_3^{(3)}` is `A_n` (`n ≥ 2`), `D_m^{(2)}` (`m ≥ 4`), or the line system of
`D_n + ℤ(½ ∑ f i + w)` for `n = 5, 6, 8` (`E_6`, `E_7`, `E_8`); part of [LT, Theorem 7.31]. -/
theorem threeSystem_real {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L)
    (hind : ¬ IsDecomposable L) (hfin : L.Finite) (h3 : ¬ HasDLines 3 L 3) :
    (∃ n, 2 ≤ n ∧ ∃ b : Fin (n + 1) → V, IsSimplex b ∧ L = dLines b 1) ∨
    (∃ m, 4 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 2) ∨
    (∃ f : Fin 5 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (3 / 4 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (1 / 2 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 8 → V, Orthonormal ℂ f ∧ L = latticeLines (dPlusLattice f 0)) := by
  classical
  by_cases h4 : HasDLines 2 L 4
  · right
    have hm : HasDLines 2 L (Nat.findGreatest (HasDLines 2 L) (finrank ℂ V)) :=
      Nat.findGreatest_spec h4.le_finrank h4
    have hm4 : 4 ≤ Nat.findGreatest (HasDLines 2 L) (finrank ℂ V) :=
      Nat.le_findGreatest h4.le_finrank h4
    have hmax : ∀ k, Nat.findGreatest (HasDLines 2 L) (finrank ℂ V) < k → ¬ HasDLines 2 L k :=
      fun k hk hD => Nat.findGreatest_is_greatest hk hD.le_finrank hD
    obtain ⟨g, hg, hDL⟩ := hm
    exact threeSystem_D_of_max hm4 hg hL hind hfin h3 hDL hmax
  · exact Or.inl (threeSystem_A hL hind h3 h4)

/-- [LT, Theorem 7.31] The indecomposable finite `3`-systems: `A_n` (`n ≥ 2`), `D_m^{(2)}`
(`m ≥ 4`), `D_m^{(3)}` (`m ≥ 3`), `E_6`, `E_7`, `E_8`, `K_5` and `K_6`, given by their models. -/
theorem threeSystem_classification {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L)
    (hind : ¬ IsDecomposable L) (hfin : L.Finite) :
    (∃ n, 2 ≤ n ∧ ∃ b : Fin (n + 1) → V, IsSimplex b ∧ L = dLines b 1) ∨
    (∃ m, 4 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 2) ∨
    (∃ m, 3 ≤ m ∧ ∃ g : Fin m → V, Orthonormal ℂ g ∧ L = dLines g 3) ∨
    (∃ f : Fin 5 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (3 / 4 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (1 / 2 : ℂ) ∧ L = latticeLines (dPlusLattice f w)) ∨
    (∃ f : Fin 8 → V, Orthonormal ℂ f ∧ L = latticeLines (dPlusLattice f 0)) ∨
    (∃ f : Fin 4 → V, Orthonormal ℂ f ∧ ∃ w : V, (∀ i, inner ℂ (f i) w = 0) ∧
      inner ℂ w w = (2 / 3 : ℂ) ∧ L = latticeLines (dOmegaLattice f w)) ∨
    (∃ f : Fin 6 → V, Orthonormal ℂ f ∧ L = latticeLines (dOmegaLattice f 0)) := by
  by_cases h3 : HasDLines 3 L 3
  · rcases threeSystem_complex hL hind hfin h3 with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rcases threeSystem_real hL hind hfin h3 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

end Assembly

end ComplexReflectionGroup
