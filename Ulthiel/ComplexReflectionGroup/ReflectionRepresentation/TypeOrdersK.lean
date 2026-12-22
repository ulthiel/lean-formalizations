/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrders

/-!
# The orders of the groups of type `K`

The line systems `K₅` and `K₆` are those of [LT, §7.6.1]. Lehrer and Taylor compute the orders of
their groups by reduction modulo primes [LT, Theorems 8.52 and 8.53]; our computation via the
order formula is our own.

The lattices of type `K` are modules over the Eisenstein integers `ℤ[ω]`, `ω = e^{2πi/3}`; we
write `θ = 1 + 2ω`, so that `θ² = -3`. The roots are the vectors `fₐ - η f_b` with `η³ = 1` and
the vectors `c_ζ = θ⁻¹ ∑ ζᵢ fᵢ + w` with `ζᵢ³ = 1` and `∏ ζᵢ = 1`. If `ζ` and `ζ'` differ in two
places in a suitable way, then `(c_ζ, c_ζ') = 1`; by induction on the number of `i` with `ζᵢ ≠ 1`,
every line that can be mapped to the line of `c_1` can be mapped to the line of every `c_ζ` and
of every `fₐ - η f_b` (`ComplexReflectionGroup.reach_cosets`,
`ComplexReflectionGroup.reach_dLines`). In both cases the scalars `c` with `c v` in the orbit of
the chosen root `v` are the six units of `ℤ[ω]`.

## The groups of type `K₅`

Let `f₀, …, f₃` be orthonormal and `w ⊥ fᵢ` with `(w, w) = 2/3`. The lines of `K₅` are the `18`
lines of the vectors `fₐ - η f_b` and the `27` lines of the vectors `c_ζ`
(`ComplexReflectionGroup.ncard_k5`). We take `v = c_1`. The lines orthogonal to `v` are the lines
of `gₐ ± g_b` for the orthonormal vectors `gₖ = fₖ + ⅙ (ω - 1) ∑ fᵢ + ½ w`, so they form the real
system `D₄`. Hence `|W(K₅)| = 45 · 6 · 192 = 51840`
(`ComplexReflectionGroup.card_of_isPrimGroup_k5`).

## The groups of type `K₆`

Let `f₀, …, f₅` be orthonormal and `w = 0`. The lines of `K₆` are the `45` lines of the vectors
`fₐ - η f_b` and the `81` lines of the vectors `c_ζ`, since `c_{ωζ} = ω c_ζ`
(`ComplexReflectionGroup.ncard_k6`). We take `v = f₄ - f₅`, whose line is mapped to the line of
`c_1` through the line of `c_ζ` with `ζ = (1, 1, 1, 1, ω, ω²)`. The lines orthogonal to `v` are
the lines of `K₅` on `f₀, …, f₃` and `θ⁻¹ (f₄ + f₅)` (`ComplexReflectionGroup.orthLines_k6`). By
restriction to their span, the group they generate has the order of `W(K₅)`. Hence
`|W(K₆)| = 126 · 6 · 51840 = 39191040` (`ComplexReflectionGroup.card_of_isPrimGroup_k6`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

section CubeRoots

theorem omega_ne_one : omega ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp [omega] at this; norm_num at this

theorem omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  rw [omega_sq]; intro h; have := congrArg Complex.re h; simp [omega] at this; norm_num at this

theorem omega_ne_omega_sq : omega ≠ omega ^ 2 := by
  rw [omega_sq]; intro h; have := congrArg Complex.im h; simp [omega] at this
  have h3 : (0 : ℝ) < √3 := by positivity
  linarith

theorem omega_pow_mod (m : ℕ) : omega ^ m = omega ^ (m % 3) := by
  conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul, omega_cube, one_pow, mul_one]

theorem omega_pow_eq_one_iff (m : ℕ) : omega ^ m = 1 ↔ m % 3 = 0 := by
  rw [omega_pow_mod]
  have : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 3
  · simp
  · rw [pow_one]; exact iff_of_false omega_ne_one (by norm_num)
  · exact iff_of_false omega_sq_ne_one (by norm_num)

theorem omega_ne_zero : omega ≠ 0 := by
  intro h; have := omega_cube; rw [h] at this; norm_num at this

theorem omega_pow_injective : Function.Injective fun k : Fin 3 => omega ^ (k : ℕ) := by
  have key : ∀ a b : Fin 3, a ≤ b → omega ^ (a : ℕ) = omega ^ (b : ℕ) → a = b := by
    intro a b hab h
    have hb : omega ^ (b : ℕ) = omega ^ (a : ℕ) * omega ^ ((b : ℕ) - a) := by
      rw [← pow_add, Nat.add_sub_cancel' (Fin.le_def.mp hab)]
    rw [hb] at h
    have h1 : omega ^ ((b : ℕ) - a) = 1 :=
      (mul_left_cancel₀ (pow_ne_zero _ omega_ne_zero) (h.symm.trans (mul_one _).symm))
    rw [omega_pow_eq_one_iff] at h1
    have := b.isLt
    ext; omega
  intro a b h
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm

theorem exists_omega_pow_of_cube {ζ : ℂ} (hζ : ζ ^ 3 = 1) : ∃ k : Fin 3, ζ = omega ^ (k : ℕ) := by
  rcases cube_root_cases hζ with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, rfl⟩

theorem omega_pow_cube (m : ℕ) : (omega ^ m) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]

theorem conj_mul_self_of_cube {ζ : ℂ} (hζ : ζ ^ 3 = 1) : starRingEnd ℂ ζ * ζ = 1 := by
  rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp

theorem conj_of_cube {ζ : ℂ} (hζ : ζ ^ 3 = 1) : starRingEnd ℂ ζ = ζ ^ 2 := by
  have h := conj_mul_self_of_cube hζ
  calc starRingEnd ℂ ζ = starRingEnd ℂ ζ * ζ ^ 3 := by rw [hζ, mul_one]
    _ = (starRingEnd ℂ ζ * ζ) * ζ ^ 2 := by ring
    _ = ζ ^ 2 := by rw [h, one_mul]

theorem add_conj_of_cube {ζ : ℂ} (hζ : ζ ^ 3 = 1) (h1 : ζ ≠ 1) : ζ + starRingEnd ℂ ζ = -1 := by
  rw [conj_of_cube hζ]
  have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · linear_combination h

theorem prod_omega_pow {ι : Type*} [Fintype ι] (k : ι → Fin 3) :
    ∏ i, omega ^ (k i : ℕ) = 1 ↔ (∑ i, (k i : ℕ)) % 3 = 0 := by
  rw [Finset.prod_pow_eq_pow_sum, omega_pow_eq_one_iff]

end CubeRoots

/-- The units of `ℤ[ω]` are `±1, ±ω, ±ω²`. -/
theorem mem_units_of_mem_eisenstein {c : ℂ} (hcO : c ∈ eisenstein) (hnorm : ‖c‖ = 1) :
    c ∈ ({1, -1, omega, -omega, omega ^ 2, -omega ^ 2} : Set ℂ) := by
  obtain ⟨a, b, rfl⟩ := exists_coords_of_mem hcO
  have hq := norm_sq_eq_of_coords (z := (a : ℂ) + b * omega) rfl
  rw [hnorm, one_pow] at hq
  have hint : a ^ 2 - a * b + b ^ 2 = 1 := by exact_mod_cast hq.symm
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg (2 * b - a)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, omega_sq]
  interval_cases a <;> interval_cases b <;> simp at hint
  all_goals first
    | (simp; done)
    | (right; right; right; right; left; push_cast; ring1)
    | (right; right; right; right; right; push_cast; ring1)

theorem ncard_units_eisenstein :
    ({1, -1, omega, -omega, omega ^ 2, -omega ^ 2} : Set ℂ).ncard = 6 := by
  rw [omega_sq]
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_pair]
  all_goals simp [Complex.ext_iff, omega]
  all_goals norm_num
  all_goals linarith

theorem omega_re : omega.re = -1 / 2 := rfl

theorem omega_im : omega.im = √3 / 2 := rfl

/-- If four cube roots of unity have sum `-2`, then two of them are `ω` and two are `ω²`. -/
theorem exists_pattern_of_sum_eq_neg_two {ζ : Fin 4 → ℂ} (hζ : ∀ i, ζ i ^ 3 = 1)
    (hs : ∑ i, ζ i = -2) :
    ∃ p q, p ≠ q ∧ ∀ i, ζ i = if i = p ∨ i = q then omega else omega ^ 2 := by
  classical
  have hcases : ∀ i, ζ i = 1 ∨ ζ i = omega ∨ ζ i = omega ^ 2 := fun i => cube_root_cases (hζ i)
  have hre : ∀ i, -1 / 2 ≤ (ζ i).re := fun i => by
    rcases hcases i with h | h | h <;> rw [h]
    · norm_num
    · rw [omega_re]
    · rw [omega_sq]; simp [omega_re]; norm_num
  have hsre : ∑ i, (ζ i).re = ∑ _i : Fin 4, (-1 / 2 : ℝ) := by
    rw [← Complex.re_sum, hs]; simp; norm_num
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hre i).mp hsre.symm
  have hne : ∀ i, ζ i = omega ∨ ζ i = omega ^ 2 := fun i => by
    rcases hcases i with h | h | h
    · have := heq i (Finset.mem_univ _); rw [h] at this; norm_num at this
    · exact Or.inl h
    · exact Or.inr h
  set M : Fin 4 → ℤ := fun i => if ζ i = omega then 1 else 0
  have hM : ∀ i, M i = 0 ∨ M i = 1 := fun i => by simp only [M]; split_ifs <;> simp
  have him : ∀ i, (ζ i).im = (2 * M i - 1 : ℤ) * (√3 / 2) := fun i => by
    rcases hne i with h | h
    · simp [M, h, omega_im]
    · have : ζ i ≠ omega := by rw [h]; exact omega_ne_omega_sq.symm
      have hM0 : M i = 0 := by simp [M, this]
      rw [hM0, h, omega_sq]; simp [omega_im]
  have hsum : ∑ i, M i = 2 := by
    have h0 : ∑ i, (ζ i).im = 0 := by rw [← Complex.im_sum, hs]; simp
    simp only [him, ← Finset.sum_mul] at h0
    have h3 : (√3 / 2 : ℝ) ≠ 0 := by positivity
    have h1 : ((∑ i, (2 * M i - 1) : ℤ) : ℝ) = 0 := by
      push_cast at h0 ⊢; exact (mul_eq_zero.mp h0).resolve_right h3
    have h2 : ∑ i, (2 * M i - 1) = 0 := by exact_mod_cast h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    simp at h2
    omega
  obtain ⟨p, q, hpq, hp, hq, hrest⟩ := exists_pair_of_sum_eq_two hM hsum
  refine ⟨p, q, hpq, fun i => ?_⟩
  by_cases hi : i = p ∨ i = q
  · simp only [hi, ↓reduceIte]
    rcases hi with rfl | rfl
    · simpa [M] using hp
    · simpa [M] using hq
  · simp only [hi, ↓reduceIte]
    push Not at hi
    have := hrest i hi.1 hi.2
    rcases hne i with h | h
    · simp [M, h] at this
    · exact h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- If `a, b` have norm² `2`, span lines of `L` and `|(b, a)| = 1`, then `r_a r_b` maps `a` to
`-(b, a) b`. -/
theorem exists_apply_eq_neg_inner_smul {L : Set (Submodule ℂ V)} {a b : V} (ha : ℂ ∙ a ∈ L)
    (hb : ℂ ∙ b ∈ L) (haa : inner ℂ a a = (2 : ℂ)) (hbb : inner ℂ b b = (2 : ℂ))
    (hab : inner ℂ b a * starRingEnd ℂ (inner ℂ b a) = 1) :
    ∃ g ∈ lineReflectionGroup L, g a = (-inner ℂ b a) • b := by
  refine ⟨lineReflection (ℂ ∙ a) * lineReflection (ℂ ∙ b),
    mul_mem (Subgroup.subset_closure ⟨_, ha, rfl⟩) (Subgroup.subset_closure ⟨_, hb, rfl⟩), ?_⟩
  rw [LinearIsometryEquiv.coe_mul, Function.comp_apply,
    lineReflection_apply_of_inner_self_eq_two hbb, lineReflection_apply_of_inner_self_eq_two haa,
    inner_sub_right, inner_smul_right, haa, ← inner_conj_symm a b, hab]
  module


section Cosets

/-- The coset roots `θ⁻¹ ∑ ωᵏⁱ fᵢ + w`. -/
noncomputable def kCoset {n : ℕ} (f : Fin n → V) (w : V) (k : Fin n → Fin 3) : V :=
  dOmegaCoset f w fun i => omega ^ (k i : ℕ)

variable {n : ℕ} {f : Fin n → V} {w : V} (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
  (hw : inner ℂ w w = ((6 - Fintype.card (Fin n) : ℝ) / 3 : ℝ))
include hf hfw hw

omit [FiniteDimensional ℂ V] in
theorem inner_dOmegaCoset_self_cube {ζ : Fin n → ℂ} (hζ : ∀ i, ζ i ^ 3 = 1) :
    inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w ζ) = (2 : ℂ) := by
  rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
  simp only [fun i => conj_mul_self_of_cube (hζ i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

omit [FiniteDimensional ℂ V] in
theorem inner_dOmegaCoset_update {ζ : Fin n → ℂ} (hζ : ∀ i, ζ i ^ 3 = 1) {a b : Fin n}
    (hab : a ≠ b) (ha : ζ a ≠ 1) :
    inner ℂ (dOmegaCoset f w fun i => if i = a then 1 else if i = b then ζ a * ζ b else ζ i)
      (dOmegaCoset f w ζ) = 1 := by
  classical
  have hb : b ∈ ({a}ᶜ : Finset (Fin n)) := by simp [Ne.symm hab]
  have h2 : 2 ≤ n := by
    have := Finset.card_le_univ ({a, b} : Finset (Fin n))
    rwa [Finset.card_pair hab, Fintype.card_fin] at this
  rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw, Fintype.sum_eq_add_sum_compl a,
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem hb]
  have hrest : ∑ i ∈ {a}ᶜ \ {b}, starRingEnd ℂ (if i = a then 1 else if i = b then ζ a * ζ b
      else ζ i) * ζ i = (n : ℂ) - 2 := by
    trans ∑ i ∈ {a}ᶜ \ {b}, (1 : ℂ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton] at hi
      simp only [hi.1, hi.2, ↓reduceIte, conj_mul_self_of_cube (hζ i)]
    rw [Finset.sum_const, Finset.card_sdiff, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin, Finset.singleton_inter_of_mem hb, Finset.card_singleton, nsmul_eq_mul,
      mul_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hrest]
  simp only [↓reduceIte, Ne.symm hab, map_one, one_mul, map_mul, Fintype.card_fin]
  rw [mul_assoc, conj_mul_self_of_cube (hζ b), mul_one]
  have := add_conj_of_cube (hζ a) ha
  push_cast
  linear_combination (1 / 3 : ℂ) * this

/-- If `ℂ v₀` is mapped to the line of `h = θ⁻¹ ∑ fᵢ + w`, then it is mapped to the line of every
coset root. -/
theorem reach_cosets {v₀ : V} (hv₀ : v₀ ≠ 0)
    (h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dOmegaCoset f w fun _ => 1) :
    ∀ ζ : Fin n → ℂ, (∀ i, ζ i ^ 3 = 1) → ∏ i, ζ i = 1 →
      ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
        (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dOmegaCoset f w ζ := by
  classical
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw hw
  have hmem : ∀ ζ : Fin n → ℂ, (∀ i, ζ i ^ 3 = 1) → ∏ i, ζ i = 1 →
      ℂ ∙ dOmegaCoset f w ζ ∈ latticeLines (dOmegaLattice f w) := fun ζ hζ hp =>
    dOmegaCoset_mem hf hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
      (hseeds (Or.inr rfl)) ζ hζ hp
  intro ζ
  induction hn : (Finset.univ.filter fun i => ζ i ≠ 1).card using Nat.strong_induction_on
    generalizing ζ with
  | _ m ih =>
  intro hζ hprod
  by_cases hall : ∀ i, ζ i = 1
  · have : ζ = fun _ => 1 := funext hall
    subst this
    exact h0
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ ζ b ≠ 1 := by
    by_contra! h
    have : ∏ i, ζ i = ζ a := Fintype.prod_eq_single a fun i hi => h i hi
    exact ha (this ▸ hprod)
  have hbmem : b ∈ ({a}ᶜ : Finset (Fin n)) := by simp [hba]
  set ζ' : Fin n → ℂ := fun i => if i = a then 1 else if i = b then ζ a * ζ b else ζ i
  have hζ' : ∀ i, ζ' i ^ 3 = 1 := fun i => by
    simp only [ζ']; split_ifs
    · exact one_pow 3
    · rw [mul_pow, hζ, hζ, one_mul]
    · exact hζ i
  have hprod' : ∏ i, ζ' i = 1 := by
    rw [← hprod, Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hbmem,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hbmem]
    have hrest : ∏ i ∈ {a}ᶜ \ {b}, ζ' i = ∏ i ∈ {a}ᶜ \ {b}, ζ i :=
      Finset.prod_congr rfl fun i hi => by
        simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton] at hi
        simp only [ζ', hi.1, hi.2, ↓reduceIte]
    rw [hrest]
    simp only [ζ', ↓reduceIte, hba]
    ring
  have hlt : (Finset.univ.filter fun i => ζ' i ≠ 1).card < m := by
    rw [← hn]
    refine lt_of_le_of_lt (Finset.card_le_card (t := (Finset.univ.filter fun i => ζ i ≠ 1).erase a)
      fun i hi => ?_) (Finset.card_erase_lt_of_mem (by simp [ha]))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
    by_cases hia : i = a
    · simp [ζ', hia] at hi
    · refine ⟨hia, ?_⟩
      by_cases hib : i = b
      · rw [hib]; exact hb
      · simpa [ζ', hia, hib] using hi
  obtain ⟨g, hg, hgv⟩ := ih _ hlt ζ' rfl hζ' hprod'
  refine exists_map_eq_of_inner hv₀ (hmem ζ hζ hprod) (hmem ζ' hζ' hprod')
    (inner_dOmegaCoset_self_cube hf hfw hw hζ) (inner_dOmegaCoset_self_cube hf hfw hw hζ') ?_
    ⟨g, hg, hgv⟩
  rw [inner_dOmegaCoset_update hf hfw hw hζ (Ne.symm hba) ha]
  simp

/-- If `ℂ v₀` is mapped to the line of `h = θ⁻¹ ∑ fᵢ + w`, then it is mapped to every line of
`D_n^{(3)}`. -/
theorem reach_dLines (hn : ∀ a b : Fin n, ∃ c, c ≠ a ∧ c ≠ b) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      (ℂ ∙ v₀).map (linMap g) = ℂ ∙ dOmegaCoset f w fun _ => 1) :
    ∀ ℓ ∈ dLines f 3, ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      (ℂ ∙ v₀).map (linMap g) = ℓ := by
  classical
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw hw
  rintro _ ⟨a, b, hab, η, hη, rfl⟩
  have hd : ℂ ∙ (f a - η • f b) ∈ latticeLines (dOmegaLattice f w) :=
    hseeds (Or.inl ⟨a, b, hab, η, hη, rfl⟩)
  have hd2 := inner_self_sub_smul hf hab (conj_mul_self_of_cube hη)
  have hc : ∀ ζ : Fin n → ℂ, inner ℂ (dOmegaCoset f w ζ) (f a - η • f b) =
      starRingEnd ℂ theta⁻¹ * (starRingEnd ℂ (ζ a) - η * starRingEnd ℂ (ζ b)) := fun ζ => by
    rw [inner_sub_right, inner_smul_right, ← inner_conj_symm _ (f a), ← inner_conj_symm _ (f b),
      inner_f_dOmegaCoset hf hfw, inner_f_dOmegaCoset hf hfw]
    simp only [map_mul]; ring
  have hθ : theta⁻¹ * theta⁻¹ = -1 / 3 := by rw [← mul_inv, theta_mul_theta]; norm_num
  by_cases hη1 : η = 1
  · subst hη1
    obtain ⟨c, hca, hcb⟩ := hn a b
    have hcmem : c ∈ ({a}ᶜ : Finset (Fin n)) := by simp [hca]
    set ζ : Fin n → ℂ := fun i => if i = a then omega else if i = c then omega ^ 2 else 1
    have hζ : ∀ i, ζ i ^ 3 = 1 := fun i => by
      simp only [ζ]; split_ifs
      · exact omega_cube
      · exact omega_pow_cube 2
      · exact one_pow 3
    have hprod : ∏ i, ζ i = 1 := by
      rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hcmem,
        Finset.prod_eq_one fun i hi => by
          simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton] at hi
          simp [ζ, hi.1, hi.2]]
      simp only [ζ, ↓reduceIte, hca]
      rw [mul_one, ← pow_succ', omega_cube]
    refine exists_map_eq_of_inner hv₀ hd (dOmegaCoset_mem hf hfw (isStarClosed_latticeLines hΛ)
      (fun ℓ hℓ => hseeds (Or.inl hℓ)) (hseeds (Or.inr rfl)) ζ hζ hprod) hd2
      (inner_dOmegaCoset_self_cube hf hfw hw hζ) ?_ (reach_cosets hf hfw hw hv₀ h0 ζ hζ hprod)
    rw [hc]
    simp only [ζ, ↓reduceIte, Ne.symm hab, hcb.symm, one_mul, map_one, map_mul, map_sub,
      conj_omega, conj_theta_inv]
    simp only [map_neg, map_one, conj_theta_inv, neg_neg]
    linear_combination (2 + omega) * (omega - 1) * hθ - (1 / 3 : ℂ) * omega_sq
  · refine exists_map_eq_of_inner hv₀ hd (hseeds (Or.inr rfl)) hd2
      (inner_dOmegaCoset_self_cube hf hfw hw (fun _ => one_pow 3)) ?_ h0
    rw [hc]
    simp only [map_one, mul_one, map_mul, map_sub, conj_theta_inv]
    simp only [map_neg, neg_neg, conj_theta_inv]
    have h1 := add_conj_of_cube hη hη1
    have h2 := conj_mul_self_of_cube hη
    linear_combination -(1 - η) * (1 - starRingEnd ℂ η) * hθ - (1 / 3 : ℂ) * h1 +
      (1 / 3 : ℂ) * h2

end Cosets

section K5

variable {f : Fin 4 → V} {w : V} (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
  (hw : inner ℂ w w = (2 / 3 : ℂ))
include hf hfw hw

omit [FiniteDimensional ℂ V] hf hfw in
theorem k5_hw : inner ℂ w w = ((6 - Fintype.card (Fin 4) : ℝ) / 3 : ℝ) := by
  rw [hw, Fintype.card_fin]; push_cast; norm_num

omit [FiniteDimensional ℂ V] hf in
theorem inner_w_dOmegaCoset_k5 (ζ : Fin 4 → ℂ) : inner ℂ w (dOmegaCoset f w ζ) = 2 / 3 := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  simp only [dOmegaCoset, inner_add_right, inner_sum, inner_smul_right, hwf, mul_zero,
    Finset.sum_const_zero, zero_add, hw]

omit [FiniteDimensional ℂ V] in
theorem inner_dOmegaCoset_self_k5 {ζ : Fin 4 → ℂ} (hζ : ∀ i, ζ i ^ 3 = 1) :
    inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w ζ) = (2 : ℂ) :=
  inner_dOmegaCoset_self_cube hf hfw (k5_hw hw) hζ

theorem latticeLines_k5 : latticeLines (dOmegaLattice f w) =
    dLines f 3 ∪ (fun k => ℂ ∙ kCoset f w k) '' {k | (∑ i, (k i : ℕ)) % 3 = 0} := by
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw (k5_hw hw)
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw (k5_hw hw)
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rcases dOmega_root_lines hf hfw (k5_hw hw) (by simp) (by simp) hr with
      h | ⟨ζ, hζ, hprod, h⟩ | ⟨h5, -⟩
    · exact Or.inl h
    · choose k hk using fun i => exists_omega_pow_of_cube (hζ i)
      refine Or.inr ⟨k, ?_, ?_⟩
      · show (∑ i, (k i : ℕ)) % 3 = 0
        rw [← prod_omega_pow, ← hprod]
        exact Finset.prod_congr rfl fun i _ => (hk i).symm
      · show ℂ ∙ kCoset f w k = ℂ ∙ r
        rw [h, kCoset]; exact congrArg (fun ζ => ℂ ∙ dOmegaCoset f w ζ) (funext fun i => (hk i).symm)
    · simp at h5
  · rintro _ (h | ⟨k, hk, rfl⟩)
    · exact hseeds (Or.inl h)
    · exact dOmegaCoset_mem hf hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
        (hseeds (Or.inr rfl)) _ (fun i => omega_pow_cube _) ((prod_omega_pow k).mpr hk)

/-- **`K₅` has `45` lines** [LT, Table D.2]. -/
theorem ncard_k5 : (latticeLines (dOmegaLattice f w)).ncard = 45 := by
  classical
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [latticeLines_k5 hf hfw hw]
  set P := Finset.univ.filter fun k : Fin 4 → Fin 3 => (∑ i, (k i : ℕ)) % 3 = 0
  have hP : {k : Fin 4 → Fin 3 | (∑ i, (k i : ℕ)) % 3 = 0} = ↑P := by ext; simp [P]
  have hinj : Function.Injective fun k : Fin 4 → Fin 3 => ℂ ∙ kCoset f w k := by
    intro k k' h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ kCoset f w k = ℂ ∙ kCoset f w k' from h) ▸
        Submodule.mem_span_singleton_self (kCoset f w k))
    have h1 := congrArg (inner ℂ w) ht
    rw [inner_smul_right, kCoset, kCoset, inner_w_dOmegaCoset_k5 hfw hw,
      inner_w_dOmegaCoset_k5 hfw hw] at h1
    have ht1 : t = 1 := by linear_combination (3 / 2 : ℂ) * h1
    rw [ht1, one_smul] at ht
    funext a
    have h2 := congrArg (inner ℂ (f a)) ht
    rw [kCoset, kCoset, inner_f_dOmegaCoset hf hfw, inner_f_dOmegaCoset hf hfw] at h2
    exact (omega_pow_injective (mul_left_cancel₀ (inv_ne_zero theta_ne_zero) h2 :)).symm
  have hdisj : Disjoint (dLines f 3)
      ((fun k => ℂ ∙ kCoset f w k) '' {k | (∑ i, (k i : ℕ)) % 3 = 0}) := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨a, b, -, η, -, rfl⟩ ⟨k, -, hk⟩
    have hk' : ℂ ∙ kCoset f w k = ℂ ∙ (f a - η • f b) := hk
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hk' ▸ Submodule.mem_span_singleton_self (kCoset f w k))
    have := congrArg (inner ℂ w) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hwf a, hwf b, kCoset,
      inner_w_dOmegaCoset_k5 hfw hw] at this
    norm_num at this
  rw [Set.ncard_union_eq hdisj
    (Set.finite_of_ncard_ne_zero (by rw [ncard_dLines hf (by norm_num)]; decide))
    ((Set.toFinite _)), ncard_dLines hf (by norm_num), hP,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  decide


/-- **`W(K₅)` is transitive on its lines.** -/
theorem orbit_k5 : {m | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
    (ℂ ∙ dOmegaCoset f w fun _ => 1).map (linMap g) = m} = latticeLines (dOmegaLattice f w) := by
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw (k5_hw hw)
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw (k5_hw hw)
  have hh0 : dOmegaCoset f w (fun _ => 1) ≠ 0 := by
    intro h0
    have := inner_dOmegaCoset_self_k5 hf hfw hw (ζ := fun _ => 1) (fun _ => one_pow 3)
    rw [h0, inner_zero_left] at this; norm_num at this
  have h0 : ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      (ℂ ∙ dOmegaCoset f w fun _ => 1).map (linMap g) = ℂ ∙ dOmegaCoset f w fun _ => 1 :=
    ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup ((finite_latticeRoots hΛ one_le_of_mem_eisenstein).image _)
      (isStarClosed_latticeLines hΛ) hg _ (hseeds (Or.inr rfl))
  intro ℓ hℓ
  rw [latticeLines_k5 hf hfw hw] at hℓ
  rcases hℓ with hℓ | ⟨k, hk, rfl⟩
  · exact reach_dLines hf hfw (k5_hw hw) (by decide) hh0 h0 ℓ hℓ
  · exact reach_cosets hf hfw (k5_hw hw) hh0 h0 _ (fun i => omega_pow_cube _)
      ((prod_omega_pow k).mpr hk)

/-- The scalars `c` with `c h` in the orbit of `h = θ⁻¹ ∑ fᵢ + w` are the units of `ℤ[ω]`. -/
theorem scalars_k5 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      g (dOmegaCoset f w fun _ => 1) = c • dOmegaCoset f w fun _ => 1} =
      {1, -1, omega, -omega, omega ^ 2, -omega ^ 2} := by
  classical
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw (k5_hw hw)
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw (k5_hw hw)
  set h := dOmegaCoset f w fun _ => 1
  have hh2 : inner ℂ h h = (2 : ℂ) := inner_dOmegaCoset_self_k5 hf hfw hw fun _ => one_pow 3
  have hh0 : h ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hh2; norm_num at hh2
  have hhL : ℂ ∙ h ∈ latticeLines (dOmegaLattice f w) := hseeds (Or.inr rfl)
  ext c
  constructor
  · rintro ⟨g, hg, hgc⟩
    set y : V := ∑ k, (![omega ^ 2, -omega, 0, 0] k) • f k
    have hy : y ∈ dOmegaLattice f w := by
      refine ⟨y, ⟨_, fun k => ?_, ⟨-1, eisenstein.neg_mem eisenstein.one_mem, ?_⟩, rfl⟩, 0,
        eisenstein.zero_mem, by simp⟩
      · fin_cases k
        · rw [sq]; exact eisenstein.mul_mem omega_mem_eisenstein omega_mem_eisenstein
        · exact eisenstein.neg_mem omega_mem_eisenstein
        · exact eisenstein.zero_mem
        · exact eisenstein.zero_mem
      · simp only [Fin.sum_univ_four, theta]
        simp
        linear_combination omega_sq
    have hhΛ : h ∈ dOmegaLattice f w :=
      ⟨0, ⟨0, fun _ => eisenstein.zero_mem, ⟨0, eisenstein.zero_mem, by simp⟩, by simp⟩, 1,
        eisenstein.one_mem, by simp [h]⟩
    have hyh : inner ℂ y h = 1 := by
      simp only [y]
      rw [sum_inner]
      simp only [inner_smul_left, h, inner_f_dOmegaCoset hf hfw, Fin.sum_univ_four]
      simp [conj_omega]
      have := inv_mul_cancel₀ theta_ne_zero
      simp only [theta] at this ⊢
      linear_combination (1 + 2 * omega)⁻¹ * omega_sq + this
    have hcO := mem_of_apply_eq_smul hΛ hhΛ hy hyh hg hgc
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hgc
      rw [LinearIsometryEquiv.norm_map, norm_smul] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hh0)).mp this.symm
    exact mem_units_of_mem_eisenstein hcO hnorm
  · have hu : ∀ ζ : Fin 4 → ℂ, (∀ i, ζ i ^ 3 = 1) → ∏ i, ζ i = 1 →
        ℂ ∙ dOmegaCoset f w ζ ∈ latticeLines (dOmegaLattice f w) := fun ζ hζ hp =>
      dOmegaCoset_mem hf hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
        hhL ζ hζ hp
    set u := dOmegaCoset f w ![omega, omega ^ 2, 1, 1]
    set x := dOmegaCoset f w ![1, omega, omega ^ 2, 1]
    have hζu : ∀ i, (![omega, omega ^ 2, 1, 1] : Fin 4 → ℂ) i ^ 3 = 1 := fun i => by
      fin_cases i <;> simp [omega_cube, omega_pow_cube]
    have hζx : ∀ i, (![1, omega, omega ^ 2, 1] : Fin 4 → ℂ) i ^ 3 = 1 := fun i => by
      fin_cases i <;> simp [omega_cube, omega_pow_cube]
    have hpu : ∏ i, (![omega, omega ^ 2, 1, 1] : Fin 4 → ℂ) i = 1 := by
      simp [Fin.prod_univ_four, ← pow_succ', omega_cube]
    have hpx : ∏ i, (![1, omega, omega ^ 2, 1] : Fin 4 → ℂ) i = 1 := by
      simp [Fin.prod_univ_four, ← pow_succ', omega_cube]
    have hu2 := inner_dOmegaCoset_self_k5 hf hfw hw hζu
    have hx2 := inner_dOmegaCoset_self_k5 hf hfw hw hζx
    have huh : inner ℂ u h = 1 := by
      rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
      simp [Fin.sum_univ_four, conj_omega]
      linear_combination (1 / 3 : ℂ) * omega_sq
    have hxu : inner ℂ x u = 1 + omega := by
      rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
      simp [Fin.sum_univ_four, conj_omega]
      linear_combination (1 / 3 - omega / 3 : ℂ) * omega_sq
    have hhx : inner ℂ h x = 1 := by
      rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
      simp [Fin.sum_univ_four]
      linear_combination (1 / 3 : ℂ) * omega_sq
    have hmod : (1 + omega) * starRingEnd ℂ (1 + omega) = 1 := by
      rw [map_add, map_one, conj_omega]; linear_combination -omega_sq
    obtain ⟨g1, hg1, e1⟩ := exists_apply_eq_neg_inner_smul hhL (hu _ hζu hpu) hh2 hu2
      (by rw [huh]; simp)
    obtain ⟨g2, hg2, e2⟩ := exists_apply_eq_neg_inner_smul (hu _ hζu hpu) (hu _ hζx hpx) hu2 hx2
      (by rw [hxu]; exact hmod)
    obtain ⟨g3, hg3, e3⟩ := exists_apply_eq_neg_inner_smul (hu _ hζx hpx) hhL hx2 hh2
      (by rw [hhx]; simp)
    set G := g3 * g2 * g1
    have hG : G ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)) :=
      mul_mem (mul_mem hg3 hg2) hg1
    have eG : G h = omega ^ 2 • h := by
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, e1, map_smul, e2, map_smul, map_smul, e3, huh, hxu, hhx,
        smul_smul, smul_smul]
      congr 1; linear_combination -omega_sq
    set R := lineReflection (ℂ ∙ h)
    have hR : R ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)) :=
      Subgroup.subset_closure ⟨_, hhL, rfl⟩
    have eR : R h = (-1 : ℂ) • h := by
      rw [lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _), neg_one_smul]
    have eGG : (G * G) h = omega • h := by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eG, smul_smul]
      congr 1
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_add, omega_cube, one_mul, pow_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨R, hR, eR⟩
    · exact ⟨G * G, mul_mem hG hG, eGG⟩
    · refine ⟨R * (G * G), mul_mem hR (mul_mem hG hG), ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eGG, map_smul, eR, smul_smul]
      congr 1; ring
    · exact ⟨G, hG, eG⟩
    · refine ⟨R * G, mul_mem hR hG, ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eR, smul_smul]
      congr 1; ring

theorem ncard_scalars_k5 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f w)),
      g (dOmegaCoset f w fun _ => 1) = c • dOmegaCoset f w fun _ => 1}.ncard = 6 := by
  rw [scalars_k5 hf hfw hw, ncard_units_eisenstein]

/-- The frame `gᵢ = fᵢ + (ω - 1)/6 ∑ fⱼ + ½ w` of `D₄` orthogonal to `h = θ⁻¹ ∑ fᵢ + w`. -/
noncomputable def k5Frame (f : Fin 4 → V) (w : V) (i : Fin 4) : V :=
  f i + ((omega - 1) / 6 : ℂ) • ∑ j, f j + (1 / 2 : ℂ) • w

omit [FiniteDimensional ℂ V] in
theorem orthonormal_k5Frame : Orthonormal ℂ (k5Frame f w) := by
  have ho := orthonormal_iff_ite.mp hf
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [orthonormal_iff_ite]
  intro i j
  simp only [k5Frame, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner, ho, hfw, hwf, hw, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [map_div₀, map_sub, map_one, conj_omega, map_ofNat, nsmul_eq_mul, mul_zero, add_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  split_ifs
  · linear_combination (-1 / 9 : ℂ) * omega_sq
  · linear_combination (-1 / 9 : ℂ) * omega_sq

omit [FiniteDimensional ℂ V] in
theorem inner_k5Frame_h (i : Fin 4) :
    inner ℂ (k5Frame f w i) (dOmegaCoset f w fun _ => 1) = 0 := by
  have hs : inner ℂ (∑ j, f j) (dOmegaCoset f w fun _ => 1) = 4 * theta⁻¹ := by
    rw [sum_inner]; simp [inner_f_dOmegaCoset hf hfw]
  rw [k5Frame, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hs,
    inner_f_dOmegaCoset hf hfw, inner_w_dOmegaCoset_k5 hfw hw]
  simp only [map_div₀, map_sub, map_one, conj_omega, map_ofNat, mul_one]
  have hθ : theta⁻¹ * (1 + 2 * omega) = 1 := inv_mul_cancel₀ theta_ne_zero
  linear_combination (-1 / 3 : ℂ) * hθ

omit [FiniteDimensional ℂ V] hf hfw hw in
theorem k5Frame_sub (a b : Fin 4) : k5Frame f w a - k5Frame f w b = f a - f b := by
  simp only [k5Frame]; abel

/-- The pattern with `ω` at `a, b` and `ω²` elsewhere. -/
noncomputable def k5Pattern (a b : Fin 4) (i : Fin 4) : ℂ :=
  if i = a ∨ i = b then omega else omega ^ 2

omit [FiniteDimensional ℂ V] hf hfw hw in
theorem k5Frame_add {a b : Fin 4} (hab : a ≠ b) :
    k5Frame f w a + k5Frame f w b = dOmegaCoset f w (k5Pattern a b) := by
  classical
  have hθ : theta⁻¹ * (1 + 2 * omega) = 1 := inv_mul_cancel₀ theta_ne_zero
  have hc : ∀ i, theta⁻¹ * k5Pattern a b i =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) + 2 * ((omega - 1) / 6) := by
    intro i
    simp only [k5Pattern]
    by_cases hia : i = a
    · subst hia
      simp only [true_or, ↓reduceIte, hab]
      linear_combination (2 / 3 + omega / 3) * hθ - (2 / 3 : ℂ) * theta⁻¹ * omega_sq
    · by_cases hib : i = b
      · subst hib
        simp only [hia, or_true, ↓reduceIte]
        linear_combination (2 / 3 + omega / 3) * hθ - (2 / 3 : ℂ) * theta⁻¹ * omega_sq
      · simp only [hia, hib, or_self, ↓reduceIte]
        linear_combination (-1 / 3 + omega / 3) * hθ + (1 / 3 : ℂ) * theta⁻¹ * omega_sq
  rw [dOmegaCoset, Finset.sum_congr rfl fun i _ => by rw [hc i]]
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum, k5Frame]
  module

/-- The lines of `K₅` orthogonal to `h = θ⁻¹ ∑ fᵢ + w` form `D₄` on the frame `k5Frame`. -/
theorem orthLines_k5 : orthLines (latticeLines (dOmegaLattice f w)) (dOmegaCoset f w fun _ => 1) =
    dLines (k5Frame f w) 2 := by
  classical
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw (k5_hw hw)
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw (k5_hw hw)
  have hfh : ∀ a, inner ℂ (f a) (dOmegaCoset f w fun _ => 1) = theta⁻¹ := fun a => by
    rw [inner_f_dOmegaCoset hf hfw, mul_one]
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hv⟩
    rw [latticeLines_k5 hf hfw hw] at hℓ
    rcases hℓ with ⟨a, b, hab, η, hη, rfl⟩ | ⟨k, -, rfl⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_smul_left,
        hfh, hfh] at hv
      have hη1 : η = 1 := by
        have h1 : starRingEnd ℂ η = 1 := by
          have := mul_left_cancel₀ (inv_ne_zero theta_ne_zero)
            (show theta⁻¹ * starRingEnd ℂ η = theta⁻¹ * 1 by linear_combination -hv)
          exact this
        simpa using congrArg (starRingEnd ℂ) h1
      subst hη1
      exact ⟨a, b, hab, 1, one_pow 2, by rw [one_smul, one_smul, k5Frame_sub]⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, kCoset,
        inner_dOmegaCoset_dOmegaCoset hf hfw, hw] at hv
      simp only [mul_one] at hv
      have hs : ∑ i, omega ^ (k i : ℕ) = -2 := by
        have h1 : ∑ i, starRingEnd ℂ (omega ^ (k i : ℕ)) = -2 := by linear_combination 3 * hv
        simpa [map_sum, map_ofNat] using congrArg (starRingEnd ℂ) h1
      obtain ⟨p, q, hpq, hpat⟩ := exists_pattern_of_sum_eq_neg_two (fun i => omega_pow_cube _) hs
      refine ⟨p, q, hpq, -1, by norm_num, ?_⟩
      dsimp only [kCoset]
      rw [neg_one_smul, sub_neg_eq_add, k5Frame_add hpq]
      exact congrArg (fun ζ => ℂ ∙ dOmegaCoset f w ζ) (funext hpat)
  · rintro ℓ ⟨a, b, hab, ε, hε, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases eq_one_or_neg_one_of_sq hε with rfl | rfl
      · rw [one_smul, k5Frame_sub]
        exact hseeds (Or.inl ⟨a, b, hab, 1, one_pow 3, by rw [one_smul]⟩)
      · rw [neg_one_smul, sub_neg_eq_add, k5Frame_add hab]
        have hcard : ∀ a b : Fin 4, a ≠ b →
            (Finset.univ.filter fun i => i = a ∨ i = b).card = 2 ∧
              (Finset.univ.filter fun i => ¬(i = a ∨ i = b)).card = 2 := by decide
        refine dOmegaCoset_mem hf hfw (isStarClosed_latticeLines hΛ)
          (fun ℓ hℓ => hseeds (Or.inl hℓ)) (hseeds (Or.inr rfl)) _ (fun i => ?_) ?_
        · simp only [k5Pattern]; split_ifs
          · exact omega_cube
          · exact omega_pow_cube 2
        · simp only [k5Pattern]
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, (hcard a b hab).1,
            (hcard a b hab).2, ← pow_mul, ← pow_add]
          exact (omega_pow_eq_one_iff _).mpr rfl
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_smul_left,
        inner_k5Frame_h hf hfw hw, inner_k5Frame_h hf hfw hw, mul_zero, sub_zero]

/-- **The order of `W(K₅)`** is `51840` [LT, Theorem 8.53]. -/
theorem card_k5 (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (dOmegaLattice f w))) = 51840 := by
  have hM := isFrameModel_dOmegaLattice hf hfw (by rw [hw]; push_cast; norm_num) (by norm_num)
    (by norm_num) hspan
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  have hh2 := inner_dOmegaCoset_self_k5 hf hfw hw (ζ := fun _ => 1) fun _ => one_pow 3
  have hh0 : (dOmegaCoset f w fun _ => 1) ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hh2; norm_num at hh2
  have := finite_lineReflectionGroup hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  rw [card_lineReflectionGroup isLineSystem_latticeLines hM.rootLines_eq _,
    ncard_orbit_eq_mul hh0, orbit_k5 hf hfw hw, ncard_k5 hf hfw hw, ncard_scalars_k5 hf hfw hw,
    orthLines_k5 hf hfw hw, card_dGroup (m := 3) (orthonormal_k5Frame hf hfw hw)]
  rfl

omit hf hfw hw in
/-- **The groups of type `K₅`** have order `51840` [LT, Theorem 8.53]. -/
theorem card_of_isPrimGroup_k5 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .K5) :
    Nat.card G = 51840 := by
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  exact card_k5 hf hfw hw hspan

end K5

section Transfer

omit [FiniteDimensional ℂ V] in
/-- The model `D_n^{(3)} + ℤ[ω](θ⁻¹ ∑ fᵢ + w)` within the span `K` of the `fᵢ` and `w`. -/
theorem restrictLines_dOmega {n : ℕ} (F : Fin n → V) (W : V) :
    restrictLines (span ℂ (Set.range F ∪ {W})) (latticeLines (dOmegaLattice F W)) =
      latticeLines (dOmegaLattice (fun i => (⟨F i, (le_span_union F W).1 i⟩ :
        span ℂ (Set.range F ∪ {W}))) ⟨W, (le_span_union F W).2⟩) := by
  set K := span ℂ (Set.range F ∪ {W})
  set F' : Fin n → K := fun i => ⟨F i, (le_span_union F W).1 i⟩
  set W' : K := ⟨W, (le_span_union F W).2⟩
  have hcoe : ∀ (x : Fin n → ℂ) (c : ℂ),
      ((∑ i, x i • F' i + c • dOmegaCoset F' W' (fun _ => 1) : K) : V) =
        ∑ i, x i • F i + c • dOmegaCoset F W (fun _ => 1) := by
    intro x c
    simp [dOmegaCoset, F', W']
  have hmem : ∀ x : K, (x : V) ∈ dOmegaLattice F W ↔ x ∈ dOmegaLattice F' W' := by
    intro x
    constructor
    · rintro ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, hx⟩
      exact ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, Subtype.ext (by rw [hx, hcoe])⟩
    · rintro ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, rfl⟩
      exact ⟨_, ⟨y, hy, hs, rfl⟩, c, hc, hcoe y c⟩
  have hcomap : ∀ x : K, (ℂ ∙ (x : V)).comap K.subtype = ℂ ∙ x := by
    intro x
    rw [← Submodule.comap_map_eq_of_injective K.injective_subtype (ℂ ∙ x), Submodule.map_span,
      Set.image_singleton]
    rfl
  ext ℓ'
  constructor
  · rintro ⟨_, ⟨r, ⟨hrΛ, hrr⟩, rfl⟩, rfl⟩
    have hrK : r ∈ K := (dOmegaLines_le F W _ ⟨r, ⟨hrΛ, hrr⟩, rfl⟩)
      (Submodule.mem_span_singleton_self r)
    refine ⟨⟨r, hrK⟩, ⟨(hmem ⟨r, hrK⟩).mp hrΛ, ?_⟩, (hcomap ⟨r, hrK⟩).symm⟩
    rw [Submodule.coe_inner]; exact hrr
  · rintro ⟨r', ⟨hrΛ, hrr⟩, rfl⟩
    refine ⟨ℂ ∙ (r' : V), ⟨r', ⟨(hmem r').mpr hrΛ, ?_⟩, rfl⟩, hcomap r'⟩
    rw [← Submodule.coe_inner]; exact hrr

/-- The group generated by the reflections in the lines of `K₅` on an orthonormal family
`f₀, …, f₃` and `w` has order `51840`, also if these vectors do not span `V`. -/
theorem card_k5_of_family {F : Fin 4 → V} {W : V} (hF : Orthonormal ℂ F)
    (hFW : ∀ i, inner ℂ (F i) W = 0) (hW : inner ℂ W W = (2 / 3 : ℂ)) :
    Nat.card (lineReflectionGroup (latticeLines (dOmegaLattice F W))) = 51840 := by
  have ho := orthonormal_iff_ite.mp hF
  set K := span ℂ (Set.range F ∪ {W})
  set F' : Fin 4 → K := fun i => ⟨F i, (le_span_union F W).1 i⟩
  set W' : K := ⟨W, (le_span_union F W).2⟩
  have hF' : Orthonormal ℂ F' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    exact ho i j
  have hFW' : ∀ i, inner ℂ (F' i) W' = 0 := fun i => by rw [Submodule.coe_inner]; exact hFW i
  have hW' : inner ℂ W' W' = (2 / 3 : ℂ) := by rw [Submodule.coe_inner]; exact hW
  have hspan : span ℂ (Set.range F' ∪ {W'}) = ⊤ := by
    have : Set.range F' ∪ {W'} = ((↑) : K → V) ⁻¹' (Set.range F ∪ {W}) := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro (⟨i, rfl⟩ | rfl)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hi⟩ | hx)
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr (Subtype.ext hx)
    rw [this]
    exact Submodule.span_span_coe_preimage
  rw [← card_restrictLines (dOmegaLines_le F W), restrictLines_dOmega]
  exact card_k5 hF' hFW' hW' hspan

end Transfer

section K6

variable {f : Fin 6 → V} (hf : Orthonormal ℂ f)
include hf

omit [FiniteDimensional ℂ V] hf in
theorem k6_hw : inner ℂ (0 : V) 0 = ((6 - Fintype.card (Fin 6) : ℝ) / 3 : ℝ) := by simp

omit [FiniteDimensional ℂ V] hf in
theorem k6_hfw : ∀ i, inner ℂ (f i) (0 : V) = 0 := fun _ => inner_zero_right _

omit [FiniteDimensional ℂ V] hf in
theorem dOmegaCoset_smul_k6 (c : ℂ) (ζ : Fin 6 → ℂ) :
    dOmegaCoset f 0 (fun i => c * ζ i) = c • dOmegaCoset f 0 ζ := by
  simp only [dOmegaCoset, add_zero, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by ring_nf

theorem latticeLines_k6 : latticeLines (dOmegaLattice f 0) =
    dLines f 3 ∪ (fun k => ℂ ∙ kCoset f 0 k) '' {k | k 5 = 0 ∧ (∑ i, (k i : ℕ)) % 3 = 0} := by
  have hΛ := isIntegralLattice_dOmegaLattice hf k6_hfw k6_hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf k6_hfw k6_hw
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rcases dOmega_root_lines hf k6_hfw k6_hw (by simp) (by simp) hr with
      h | ⟨ζ, hζ, hprod, h⟩ | ⟨h5, -⟩
    · exact Or.inl h
    · set ζ' : Fin 6 → ℂ := fun i => starRingEnd ℂ (ζ 5) * ζ i
      have hζ' : ∀ i, ζ' i ^ 3 = 1 := fun i => by
        simp only [ζ']; rw [mul_pow, ← map_pow, hζ, hζ, map_one, one_mul]
      choose k hk using fun i => exists_omega_pow_of_cube (hζ' i)
      have hk5 : k 5 = 0 := by
        apply omega_pow_injective
        show omega ^ (k 5 : ℕ) = omega ^ ((0 : Fin 3) : ℕ)
        rw [← hk, Fin.val_zero, pow_zero]
        exact conj_mul_self_of_cube (hζ 5)
      have h50 : ζ 5 ≠ 0 := by intro h0; have := hζ 5; rw [h0] at this; norm_num at this
      refine Or.inr ⟨k, ⟨hk5, ?_⟩, ?_⟩
      · have h6 : starRingEnd ℂ (ζ 5) ^ 6 = 1 := by
          have h3 : starRingEnd ℂ (ζ 5) ^ 3 = 1 := by rw [← map_pow, hζ, map_one]
          calc _ = (starRingEnd ℂ (ζ 5) ^ 3) ^ 2 := by ring
            _ = 1 := by rw [h3, one_pow]
        rw [← prod_omega_pow, ← Finset.prod_congr rfl fun i _ => hk i]
        simp only [ζ', Finset.prod_mul_distrib, hprod, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_one, h6]
      · show ℂ ∙ kCoset f 0 k = ℂ ∙ r
        have hζeq : ζ = fun i => ζ 5 * omega ^ (k i : ℕ) := funext fun i => by
          rw [← hk]; simp only [ζ']
          rw [← mul_assoc, mul_comm (ζ 5), conj_mul_self_of_cube (hζ 5), one_mul]
        rw [h, hζeq, dOmegaCoset_smul_k6, span_smul_of_ne_zero h50, kCoset]
    · simp at h5
  · rintro _ (h | ⟨k, hk, rfl⟩)
    · exact hseeds (Or.inl h)
    · exact dOmegaCoset_mem hf k6_hfw (isStarClosed_latticeLines hΛ)
        (fun ℓ hℓ => hseeds (Or.inl hℓ)) (hseeds (Or.inr rfl)) _ (fun i => omega_pow_cube _)
        ((prod_omega_pow k).mpr hk.2)

/-- **`K₆` has `126` lines** [LT, Table D.2]. -/
theorem ncard_k6 : (latticeLines (dOmegaLattice f 0)).ncard = 126 := by
  classical
  have ho := orthonormal_iff_ite.mp hf
  rw [latticeLines_k6 hf]
  set P := Finset.univ.filter fun k : Fin 6 → Fin 3 => k 5 = 0 ∧ (∑ i, (k i : ℕ)) % 3 = 0
  have hP : {k : Fin 6 → Fin 3 | k 5 = 0 ∧ (∑ i, (k i : ℕ)) % 3 = 0} = ↑P := by ext; simp [P]
  have hinj : Set.InjOn (fun k : Fin 6 → Fin 3 => ℂ ∙ kCoset f 0 k) ↑P := by
    intro k hk k' hk' h
    have h5 := (Finset.mem_filter.mp hk).2.1
    have h5' := (Finset.mem_filter.mp hk').2.1
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ kCoset f 0 k = ℂ ∙ kCoset f 0 k' from h) ▸
        Submodule.mem_span_singleton_self (kCoset f 0 k))
    have h1 := congrArg (inner ℂ (f 5)) ht
    rw [inner_smul_right, kCoset, kCoset, inner_f_dOmegaCoset hf k6_hfw,
      inner_f_dOmegaCoset hf k6_hfw, h5, h5', Fin.val_zero, pow_zero, mul_one] at h1
    have ht1 : t = 1 := by
      have := mul_right_cancel₀ (inv_ne_zero theta_ne_zero) (h1.trans (one_mul _).symm)
      exact this
    rw [ht1, one_smul] at ht
    funext a
    have h2 := congrArg (inner ℂ (f a)) ht
    rw [kCoset, kCoset, inner_f_dOmegaCoset hf k6_hfw, inner_f_dOmegaCoset hf k6_hfw] at h2
    exact (omega_pow_injective (mul_left_cancel₀ (inv_ne_zero theta_ne_zero) h2 :)).symm
  have hdisj : Disjoint (dLines f 3)
      ((fun k => ℂ ∙ kCoset f 0 k) '' {k | k 5 = 0 ∧ (∑ i, (k i : ℕ)) % 3 = 0}) := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨a, b, -, η, -, rfl⟩ ⟨k, -, hk⟩
    have hk' : ℂ ∙ kCoset f 0 k = ℂ ∙ (f a - η • f b) := hk
    obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      have : ∀ a b : Fin 6, ∃ c, c ≠ a ∧ c ≠ b := by decide
      exact this a b
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hk' ▸ Submodule.mem_span_singleton_self (kCoset f 0 k))
    have := congrArg (inner ℂ (f c)) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, ho, ho, kCoset,
      inner_f_dOmegaCoset hf k6_hfw] at this
    simp only [hca, hcb, ↓reduceIte, mul_zero, sub_zero] at this
    exact mul_ne_zero (inv_ne_zero theta_ne_zero) (pow_ne_zero _ omega_ne_zero) this.symm
  have hcard : P.card = 81 := by decide
  rw [Set.ncard_union_eq hdisj
    (Set.finite_of_ncard_ne_zero (by rw [ncard_dLines hf (by norm_num)]; decide))
    (Set.toFinite _), ncard_dLines hf (by norm_num), hP, hinj.ncard_image, Set.ncard_coe_finset,
    hcard]
  decide

omit [FiniteDimensional ℂ V] in
theorem inner_v_dOmegaCoset_k6 (ζ : Fin 6 → ℂ) :
    inner ℂ (f 4 - f 5) (dOmegaCoset f 0 ζ) = theta⁻¹ * (ζ 4 - ζ 5) := by
  rw [inner_sub_left, inner_f_dOmegaCoset hf k6_hfw, inner_f_dOmegaCoset hf k6_hfw]; ring

omit [FiniteDimensional ℂ V] in
theorem inner_v_self_k6 : inner ℂ (f 4 - f 5) (f 4 - f 5) = (2 : ℂ) := by
  have := inner_self_sub_smul hf (show (4 : Fin 6) ≠ 5 by decide) (η := 1) (by simp)
  rwa [one_smul] at this

/-- The line of `f₄ - f₅` is mapped to the line of `h = θ⁻¹ ∑ fᵢ`. -/
theorem reach_h_k6 : ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)),
    (ℂ ∙ (f 4 - f 5)).map (linMap g) = ℂ ∙ dOmegaCoset f 0 fun _ => 1 := by
  have hΛ := isIntegralLattice_dOmegaLattice hf k6_hfw k6_hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf k6_hfw k6_hw
  have hv2 := inner_v_self_k6 hf
  have hv0 : f 4 - f 5 ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  have hvL : ℂ ∙ (f 4 - f 5) ∈ latticeLines (dOmegaLattice f 0) :=
    hseeds (Or.inl ⟨4, 5, by decide, 1, one_pow 3, by rw [one_smul]⟩)
  set ζ : Fin 6 → ℂ := ![1, 1, 1, 1, omega, omega ^ 2]
  have hζ : ∀ i, ζ i ^ 3 = 1 := fun i => by fin_cases i <;> simp [ζ, omega_cube, omega_pow_cube]
  have hprod : ∏ i, ζ i = 1 := by simp [ζ, Fin.prod_univ_succ, ← pow_succ', omega_cube]
  have huL := dOmegaCoset_mem hf k6_hfw (isStarClosed_latticeLines hΛ)
    (fun ℓ hℓ => hseeds (Or.inl hℓ)) (hseeds (Or.inr rfl)) ζ hζ hprod
  have hθ : theta⁻¹ * (1 + 2 * omega) = 1 := inv_mul_cancel₀ theta_ne_zero
  have h1 := exists_map_eq_of_inner hv0 huL hvL (inner_dOmegaCoset_self_cube hf k6_hfw k6_hw hζ)
    hv2 (by
      rw [inner_v_dOmegaCoset_k6 hf]
      simp only [ζ, Matrix.cons_val]
      have : theta⁻¹ * (omega - omega ^ 2) = 1 := by
        rw [omega_sq]; linear_combination hθ
      rw [this]; simp) ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩
  refine exists_map_eq_of_inner hv0 (hseeds (Or.inr rfl)) huL
    (inner_dOmegaCoset_self_cube hf k6_hfw k6_hw fun _ => one_pow 3)
    (inner_dOmegaCoset_self_cube hf k6_hfw k6_hw hζ) ?_ h1
  have hval : inner ℂ (dOmegaCoset f 0 ζ) (dOmegaCoset f 0 fun _ => 1) = 1 := by
    rw [inner_dOmegaCoset_dOmegaCoset hf k6_hfw, inner_zero_left]
    simp [ζ, Fin.sum_univ_succ, conj_omega]
    linear_combination (1 / 3 : ℂ) * omega_sq
  rw [hval]; simp

/-- **`W(K₆)` is transitive on its lines.** -/
theorem orbit_k6 : {m | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)),
    (ℂ ∙ (f 4 - f 5)).map (linMap g) = m} = latticeLines (dOmegaLattice f 0) := by
  have hΛ := isIntegralLattice_dOmegaLattice hf k6_hfw k6_hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf k6_hfw k6_hw
  have hv2 := inner_v_self_k6 hf
  have hv0 : f 4 - f 5 ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  have hvL : ℂ ∙ (f 4 - f 5) ∈ latticeLines (dOmegaLattice f 0) :=
    hseeds (Or.inl ⟨4, 5, by decide, 1, one_pow 3, by rw [one_smul]⟩)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup ((finite_latticeRoots hΛ one_le_of_mem_eisenstein).image _)
      (isStarClosed_latticeLines hΛ) hg _ hvL
  intro ℓ hℓ
  rw [latticeLines_k6 hf] at hℓ
  rcases hℓ with hℓ | ⟨k, hk, rfl⟩
  · exact reach_dLines hf k6_hfw k6_hw (by decide) hv0 (reach_h_k6 hf) ℓ hℓ
  · exact reach_cosets hf k6_hfw k6_hw hv0 (reach_h_k6 hf) _ (fun i => omega_pow_cube _)
      ((prod_omega_pow k).mpr hk.2)

/-- The scalars `c` with `c (f₄ - f₅)` in the orbit of `f₄ - f₅` are the units of `ℤ[ω]`. -/
theorem scalars_k6 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)),
      g (f 4 - f 5) = c • (f 4 - f 5)} = {1, -1, omega, -omega, omega ^ 2, -omega ^ 2} := by
  classical
  have ho := orthonormal_iff_ite.mp hf
  have hΛ := isIntegralLattice_dOmegaLattice hf k6_hfw k6_hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf k6_hfw k6_hw
  set v := f 4 - f 5
  have hv2 : inner ℂ v v = (2 : ℂ) := inner_v_self_k6 hf
  have hv0 : v ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  have hvL : ℂ ∙ v ∈ latticeLines (dOmegaLattice f 0) :=
    hseeds (Or.inl ⟨4, 5, by decide, 1, one_pow 3, by rw [one_smul]⟩)
  have hθ : theta⁻¹ * (1 + 2 * omega) = 1 := inv_mul_cancel₀ theta_ne_zero
  ext c
  constructor
  · rintro ⟨g, hg, hgc⟩
    set y : V := ∑ k, (![0, 0, 0, 0, -1, -2] k : ℂ) • f k
    have hy : y ∈ dOmegaLattice f 0 := by
      refine ⟨y, ⟨_, fun k => ?_, ⟨theta, theta_mem_eisenstein, ?_⟩, rfl⟩, 0,
        eisenstein.zero_mem, by simp⟩
      · fin_cases k <;> simp
      · simp [Fin.sum_univ_succ, theta_mul_theta]; norm_num
    have hvΛ : v ∈ dOmegaLattice f 0 := by
      refine ⟨v, ⟨![0, 0, 0, 0, 1, -1], fun k => ?_, ⟨0, eisenstein.zero_mem, ?_⟩, ?_⟩, 0,
        eisenstein.zero_mem, by simp⟩
      · fin_cases k <;> simp
      · simp [Fin.sum_univ_succ]
      · simp [Fin.sum_univ_succ, v, sub_eq_add_neg]
    have hyv : inner ℂ y v = 1 := by
      simp only [y, v]
      rw [sum_inner]
      simp [inner_smul_left, inner_sub_right, ho, map_ofNat]
      norm_num
    have hcO := mem_of_apply_eq_smul hΛ hvΛ hy hyv hg hgc
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hgc
      rw [LinearIsometryEquiv.norm_map, norm_smul] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hv0)).mp this.symm
    exact mem_units_of_mem_eisenstein hcO hnorm
  · have hu : ∀ ζ : Fin 6 → ℂ, (∀ i, ζ i ^ 3 = 1) → ∏ i, ζ i = 1 →
        ℂ ∙ dOmegaCoset f 0 ζ ∈ latticeLines (dOmegaLattice f 0) := fun ζ hζ hp =>
      dOmegaCoset_mem hf k6_hfw (isStarClosed_latticeLines hΛ) (fun ℓ hℓ => hseeds (Or.inl hℓ))
        (hseeds (Or.inr rfl)) ζ hζ hp
    set ζ1 : Fin 6 → ℂ := ![1, 1, 1, 1, omega, omega ^ 2]
    set ζ2 : Fin 6 → ℂ := ![1, 1, 1, omega, 1, omega ^ 2]
    have hζ1 : ∀ i, ζ1 i ^ 3 = 1 := fun i => by
      fin_cases i <;> simp [ζ1, omega_cube, omega_pow_cube]
    have hζ2 : ∀ i, ζ2 i ^ 3 = 1 := fun i => by
      fin_cases i <;> simp [ζ2, omega_cube, omega_pow_cube]
    have hp1 : ∏ i, ζ1 i = 1 := by simp [ζ1, Fin.prod_univ_succ, ← pow_succ', omega_cube]
    have hp2 : ∏ i, ζ2 i = 1 := by simp [ζ2, Fin.prod_univ_succ, ← pow_succ', omega_cube]
    set u := dOmegaCoset f 0 ζ1
    set x := dOmegaCoset f 0 ζ2
    have hu2 := inner_dOmegaCoset_self_cube hf k6_hfw k6_hw hζ1
    have hx2 := inner_dOmegaCoset_self_cube hf k6_hfw k6_hw hζ2
    have hvu : inner ℂ v u = 1 := by
      rw [inner_v_dOmegaCoset_k6 hf]
      simp only [ζ1, Matrix.cons_val]
      rw [omega_sq]; linear_combination hθ
    have huv : inner ℂ u v = 1 := by rw [← inner_conj_symm, hvu, map_one]
    have hxu : inner ℂ x u = 1 := by
      rw [inner_dOmegaCoset_dOmegaCoset hf k6_hfw, inner_zero_left]
      simp [ζ1, ζ2, Fin.sum_univ_succ, conj_omega]
      linear_combination (omega ^ 2 / 3 + omega / 3 - 1 / 3 : ℂ) * omega_sq
    have hvx : inner ℂ v x = theta⁻¹ * (1 - omega ^ 2) := by
      rw [inner_v_dOmegaCoset_k6 hf]
      simp [ζ2]
    have hmod : theta⁻¹ * (1 - omega ^ 2) * starRingEnd ℂ (theta⁻¹ * (1 - omega ^ 2)) = 1 := by
      rw [map_mul, conj_theta_inv, map_sub, map_one, map_pow, conj_omega]
      have hθ2 : theta⁻¹ * theta⁻¹ = -1 / 3 := by rw [← mul_inv, theta_mul_theta]; norm_num
      linear_combination (-(1 - omega ^ 2) * (1 - (-1 - omega) ^ 2)) * hθ2 +
        (1 / 3 * (omega ^ 2 + omega - 3)) * omega_sq
    obtain ⟨g1, hg1, e1⟩ := exists_apply_eq_neg_inner_smul hvL (hu _ hζ1 hp1) hv2 hu2
      (by rw [huv]; simp)
    obtain ⟨g2, hg2, e2⟩ := exists_apply_eq_neg_inner_smul (hu _ hζ1 hp1) (hu _ hζ2 hp2) hu2 hx2
      (by rw [hxu]; simp)
    obtain ⟨g3, hg3, e3⟩ := exists_apply_eq_neg_inner_smul (hu _ hζ2 hp2) hvL hx2 hv2
      (by rw [hvx]; exact hmod)
    set G := g3 * g2 * g1
    have hG : G ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)) :=
      mul_mem (mul_mem hg3 hg2) hg1
    have eG : G v = omega • v := by
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, e1, map_smul, e2, map_smul, map_smul, e3, huv, hxu, hvx,
        smul_smul, smul_smul]
      congr 1
      linear_combination (-theta⁻¹) * omega_sq + omega * hθ
    set R := lineReflection (ℂ ∙ v)
    have hR : R ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)) :=
      Subgroup.subset_closure ⟨_, hvL, rfl⟩
    have eR : R v = (-1 : ℂ) • v := by
      rw [lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _), neg_one_smul]
    have eGG : (G * G) v = omega ^ 2 • v := by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eG, smul_smul, sq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨R, hR, eR⟩
    · exact ⟨G, hG, eG⟩
    · refine ⟨R * G, mul_mem hR hG, ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eR, smul_smul]
      congr 1; ring
    · exact ⟨G * G, mul_mem hG hG, eGG⟩
    · refine ⟨R * (G * G), mul_mem hR (mul_mem hG hG), ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eGG, map_smul, eR, smul_smul]
      congr 1; ring

theorem ncard_scalars_k6 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (latticeLines (dOmegaLattice f 0)),
      g (f 4 - f 5) = c • (f 4 - f 5)}.ncard = 6 := by
  rw [scalars_k6 hf, ncard_units_eisenstein]

omit [FiniteDimensional ℂ V] hf in
theorem castSucc_castSucc_ne_four (i : Fin 4) : (i.castSucc.castSucc : Fin 6) ≠ 4 := by
  rw [Ne, Fin.ext_iff]; simp; omega

omit [FiniteDimensional ℂ V] hf in
theorem castSucc_castSucc_ne_five (i : Fin 4) : (i.castSucc.castSucc : Fin 6) ≠ 5 := by
  rw [Ne, Fin.ext_iff]; simp; omega

omit [FiniteDimensional ℂ V] hf in
theorem fin6_cases (a : Fin 6) : a = 4 ∨ a = 5 ∨ ∃ a' : Fin 4, a = a'.castSucc.castSucc := by
  revert a; decide

omit [FiniteDimensional ℂ V] hf in
theorem sum_fin6 {M : Type*} [AddCommMonoid M] (g : Fin 6 → M) :
    ∑ i, g i = ∑ i : Fin 4, g i.castSucc.castSucc + g 4 + g 5 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

omit [FiniteDimensional ℂ V] hf in
/-- A coset root with `k₄ = k₅ = 0` is a coset root of `K₅` on `f₀, …, f₃` and `θ⁻¹ (f₄ + f₅)`. -/
theorem kCoset_k6_eq (k : Fin 6 → Fin 3) (h4 : k 4 = 0) (h5 : k 5 = 0) :
    kCoset f 0 k = kCoset (fun i : Fin 4 => f i.castSucc.castSucc) (theta⁻¹ • (f 4 + f 5))
      (fun i => k i.castSucc.castSucc) := by
  simp only [kCoset, dOmegaCoset, add_zero]
  rw [sum_fin6, h4, h5]
  simp only [Fin.val_zero, pow_zero, mul_one]
  module

/-- The lines of `K₆` orthogonal to `f₄ - f₅` form `K₅` on `f₀, …, f₃` and `θ⁻¹ (f₄ + f₅)`. -/
theorem orthLines_k6 : orthLines (latticeLines (dOmegaLattice f 0)) (f 4 - f 5) =
    latticeLines (dOmegaLattice (fun i : Fin 4 => f i.castSucc.castSucc) (theta⁻¹ • (f 4 + f 5))) := by
  classical
  have ho := orthonormal_iff_ite.mp hf
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf k6_hfw k6_hw
  have hinj : Function.Injective fun i : Fin 4 => (i.castSucc.castSucc : Fin 6) :=
    (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
  have hF : Orthonormal ℂ (fun i : Fin 4 => f i.castSucc.castSucc) := hf.comp _ hinj
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have hFW : ∀ i : Fin 4, inner ℂ (f i.castSucc.castSucc) (theta⁻¹ • (f 4 + f 5)) = 0 := fun i => by
    simp [inner_smul_right, inner_add_right, ho, castSucc_castSucc_ne_four,
      castSucc_castSucc_ne_five]
  have hW : inner ℂ (theta⁻¹ • (f 4 + f 5)) (theta⁻¹ • (f 4 + f 5)) = (2 / 3 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      ho, ho, ho, ho]
    simp only [↓reduceIte, h45, h45.symm]
    rw [← mul_assoc, theta_inv_mul_conj]; norm_num
  have hv : ∀ x : V, f 4 - f 5 ∈ (ℂ ∙ x)ᗮ ↔ inner ℂ x (f 4 - f 5) = 0 := fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right
  have hη : ∀ {η : ℂ}, η ^ 3 = 1 → η ≠ 0 ∧ 1 + starRingEnd ℂ η ≠ 0 := fun {η} h => by
    have hη0 : η ≠ 0 := by rintro rfl; norm_num at h
    refine ⟨hη0, fun h1 => ?_⟩
    have : η = -1 := by
      have := congrArg (starRingEnd ℂ) h1
      simp at this
      linear_combination this
    rw [this] at h; norm_num at h
  rw [latticeLines_k5 hF hFW hW]
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hvℓ⟩
    rw [latticeLines_k6 hf] at hℓ
    rcases hℓ with ⟨a, b, hab, η, hη3, rfl⟩ | ⟨k, ⟨hk5, hk⟩, rfl⟩
    · rw [hv, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, ho, ho, ho, ho] at hvℓ
      obtain ⟨hη0, hη1⟩ := hη hη3
      have hη0' : starRingEnd ℂ η ≠ 0 := by simpa using hη0
      rcases fin6_cases a with rfl | rfl | ⟨a', rfl⟩ <;>
        rcases fin6_cases b with rfl | rfl | ⟨b', rfl⟩
      · exact absurd rfl hab
      · simp [h45] at hvℓ; exact absurd (by linear_combination hvℓ) hη1
      · simp [castSucc_castSucc_ne_four, castSucc_castSucc_ne_five, h45] at hvℓ
      · simp [h45.symm] at hvℓ; exact absurd (by linear_combination -hvℓ) hη1
      · exact absurd rfl hab
      · simp [castSucc_castSucc_ne_four, castSucc_castSucc_ne_five, h45.symm] at hvℓ
      · simp [castSucc_castSucc_ne_four, castSucc_castSucc_ne_five, hη0'] at hvℓ
      · simp [castSucc_castSucc_ne_four, castSucc_castSucc_ne_five, hη0', h45.symm] at hvℓ
      · exact Or.inl ⟨a', b', fun h => hab (by rw [h]), η, hη3, rfl⟩
    · rw [hv, ← inner_conj_symm, kCoset, inner_v_dOmegaCoset_k6 hf, hk5] at hvℓ
      have hk4 : k 4 = 0 := by
        have h' := (map_eq_zero (starRingEnd ℂ)).mp hvℓ
        exact omega_pow_injective
          (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (inv_ne_zero theta_ne_zero)))
      refine Or.inr ⟨fun i => k i.castSucc.castSucc, ?_, ?_⟩
      · show (∑ i : Fin 4, (k i.castSucc.castSucc : ℕ)) % 3 = 0
        have := hk
        rw [sum_fin6, hk4, hk5] at this
        simpa using this
      · show ℂ ∙ _ = ℂ ∙ kCoset f 0 k
        rw [kCoset_k6_eq k hk4 hk5]
  · rintro ℓ (⟨a, b, hab, η, hη3, rfl⟩ | ⟨k', hk', rfl⟩)
    · refine ⟨hseeds (Or.inl ⟨a.castSucc.castSucc, b.castSucc.castSucc, hinj.ne hab, η, hη3, rfl⟩),
        ?_⟩
      rw [hv]
      simp [inner_sub_left, inner_sub_right, inner_smul_left, ho, castSucc_castSucc_ne_four,
        castSucc_castSucc_ne_five]
    · set k : Fin 6 → Fin 3 := fun i => if h : (i : ℕ) < 4 then k' ⟨i, h⟩ else 0
      have hk4 : k 4 = 0 := rfl
      have hk5 : k 5 = 0 := rfl
      have hkk : (fun i : Fin 4 => k i.castSucc.castSucc) = k' := funext fun i => by
        simp [k, i.isLt]
      have hsum : (∑ i, (k i : ℕ)) % 3 = 0 := by
        rw [sum_fin6, hk4, hk5]
        have : ∀ i : Fin 4, k i.castSucc.castSucc = k' i := fun i => congrFun hkk i
        simpa [this] using hk'
      have heq := kCoset_k6_eq (f := f) k hk4 hk5
      rw [hkk] at heq
      refine ⟨?_, ?_⟩
      · show ℂ ∙ kCoset _ _ k' ∈ _
        rw [← heq, latticeLines_k6 hf]
        exact Or.inr ⟨k, ⟨hk5, hsum⟩, rfl⟩
      · show f 4 - f 5 ∈ (ℂ ∙ kCoset _ _ k')ᗮ
        rw [← heq, hv, ← inner_conj_symm, kCoset, inner_v_dOmegaCoset_k6 hf, hk4, hk5]
        simp

/-- **The order of `W(K₆)`** is `39191040` [LT, Theorem 8.52]. -/
theorem card_k6 (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    Nat.card (lineReflectionGroup (latticeLines (dOmegaLattice f 0))) = 39191040 := by
  have ho := orthonormal_iff_ite.mp hf
  have hspan' : Submodule.span ℂ (Set.range f ∪ {0}) = ⊤ := by
    rw [Set.union_singleton, Submodule.span_insert_zero, hspan]
  have hM := isFrameModel_dOmegaLattice hf k6_hfw (by simp) (by norm_num) (by norm_num) hspan'
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  have hv2 := inner_v_self_k6 hf
  have hv0 : f 4 - f 5 ≠ 0 := by intro h0; rw [h0, inner_zero_left] at hv2; norm_num at hv2
  have := finite_lineReflectionGroup hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  have hinj : Function.Injective fun i : Fin 4 => (i.castSucc.castSucc : Fin 6) :=
    (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have hFW : ∀ i : Fin 4, inner ℂ (f i.castSucc.castSucc) (theta⁻¹ • (f 4 + f 5)) = 0 := fun i => by
    simp [inner_smul_right, inner_add_right, ho, castSucc_castSucc_ne_four,
      castSucc_castSucc_ne_five]
  have hW : inner ℂ (theta⁻¹ • (f 4 + f 5)) (theta⁻¹ • (f 4 + f 5)) = (2 / 3 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      ho, ho, ho, ho]
    simp only [↓reduceIte, h45, h45.symm]
    rw [← mul_assoc, theta_inv_mul_conj]; norm_num
  rw [card_lineReflectionGroup isLineSystem_latticeLines hM.rootLines_eq (f 4 - f 5),
    ncard_orbit_eq_mul hv0, orbit_k6 hf, ncard_k6 hf, ncard_scalars_k6 hf, orthLines_k6 hf,
    card_k5_of_family (F := fun i : Fin 4 => f i.castSucc.castSucc) (hf.comp _ hinj) hFW hW]

omit hf in
/-- **The groups of type `K₆`** have order `39191040` [LT, Theorem 8.52]. -/
theorem card_of_isPrimGroup_k6 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .K6) :
    Nat.card G = 39191040 := by
  obtain ⟨f, hf, hspan, rfl⟩ := hG
  exact card_k6 hf hspan

end K6

end ComplexReflectionGroup
