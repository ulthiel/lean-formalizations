/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.FiveExistence
public import Ulthiel.ComplexReflectionGroup.Classification.TernarySystems

/-!
# The groups `W(L₃)`, `W(M₃)` and `W(L₄)`

The ternary systems `L₃` and `L₄` of [LT, §8.5.3, §8.5.4] are realized by Eisenstein lattices whose
inner products lie in `θ ℤ[ω]`, `θ = ω - ω²`. In such a lattice the ternary reflections in the
vectors of norm `3` preserve the lattice, so these vectors span a finite ternary system. The
lattices are the lattices of two codes over `ℤ[ω] / θ ≅ 𝔽₃`, the repetition code for `L₃` and the
tetracode for `L₄`, and their tall lines are `L₃` and `L₄`.

The groups `W(L₃)`, `W(M₃)` [LT, §8.5.5] and `W(L₄)` preserve the finite set of tall roots, hence
are finite. They act irreducibly, and they are primitive: in `G(m, p, n)` a reflection of order `3`
has a coordinate line, while `L₃` has distinct non-orthogonal lines. Determinants separate
`W(M₃)`, which contains reflections of order `2`, from `W(L₃)` and `W(L₄)`, which do not.

This is the existence of the primitive groups with reflections of order `3` in the classification
of Shephard and Todd (`spec_l3`, `spec_m3`, `spec_l4`). [LT] give `L₃` and `L₄` by lists of roots;
the description by codes and the arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section ThetaLattice

theorem omegaC_eq_omega : omegaC = omega := rfl

/-- `ω^p ≡ 1` modulo `θ`. -/
theorem exists_omega_pow (p : ℕ) : ∃ c ∈ eisenstein, omega ^ p = 1 + theta * c := by
  induction p with
  | zero => exact ⟨0, eisenstein.zero_mem, by simp⟩
  | succ p ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨omega * c - omega ^ 2, ?_, ?_⟩
    · exact eisenstein.sub_mem (eisenstein.mul_mem omega_mem_eisenstein hc)
        (eisenstein.pow_mem omega_mem_eisenstein 2)
    · rw [pow_succ, h]; simp only [theta]; linear_combination (2 * omega - 1) * omega_sq

/-- A *`θ`-lattice*: a `ℤ[ω]`-lattice whose inner products lie in `θ ℤ[ω]`. -/
structure IsThetaLattice (Λ : Set V) : Prop where
  add_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, u + v ∈ Λ
  smul_mem : ∀ c ∈ eisenstein, ∀ v ∈ Λ, c • v ∈ Λ
  inner_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ c ∈ eisenstein, inner ℂ u v = theta * c

variable {Λ : Set V}

theorem IsThetaLattice.isIntegralLattice (hΛ : IsThetaLattice Λ) :
    IsIntegralLattice eisenstein Λ := by
  refine ⟨hΛ.add_mem, hΛ.smul_mem, fun u hu v hv => ?_⟩
  obtain ⟨c, hc, h⟩ := hΛ.inner_mem u hu v hv
  rw [h]; exact eisenstein.mul_mem theta_mem_eisenstein hc

/-- The vectors of norm `3` of a lattice. -/
def tallRoots (Λ : Set V) : Set V := {v | v ∈ Λ ∧ inner ℂ v v = (3 : ℂ)}

/-- The lines spanned by the vectors of norm `3` of a lattice. -/
def tallLines (Λ : Set V) : Set (Submodule ℂ V) := (fun v => ℂ ∙ v) '' tallRoots Λ

/-- A vector spanning the line of a tall root `b` is a unit multiple of `b`. -/
theorem exists_unit_of_span_eq {a b : V} (hb : inner ℂ b b = (3 : ℂ))
    (ha : inner ℂ a a = (3 : ℂ)) (h : ℂ ∙ a = ℂ ∙ b) :
    ∃ c : ℂ, starRingEnd ℂ c * c = 1 ∧ a = c • b := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self a)
  refine ⟨c, ?_, rfl⟩
  rw [inner_smul_left, inner_smul_right, hb] at ha
  linear_combination ha / 3

theorem tref_smul_left {b : V} (c : ℂ) (hc : starRingEnd ℂ c * c = 1) (x : V) :
    tref (c • b) x = tref b x := by
  simp only [tref, inner_smul_left, smul_smul]
  congr 2; linear_combination ((omegaC - 1) / 3 * inner ℂ b x) * hc

theorem tref_smul_right (b : V) (c : ℂ) (x : V) : tref b (c • x) = c • tref b x := by
  simp only [tref, inner_smul_right, smul_add, smul_smul]; congr 2; ring

theorem unit_ne_zero {c : ℂ} (hc : starRingEnd ℂ c * c = 1) : c ≠ 0 := by
  rintro rfl; simp at hc

theorem norm_unit {c : ℂ} (hc : starRingEnd ℂ c * c = 1) : ‖c‖ = 1 := by
  have := congrArg Complex.re hc
  rw [Complex.conj_mul'] at this; norm_cast at this
  nlinarith [norm_nonneg c]

theorem normSq_theta : ‖theta‖ ^ 2 = 3 := by
  have := congrArg Complex.re (show starRingEnd ℂ theta * theta = 3 by
    rw [conj_theta, neg_mul, theta_mul_theta, neg_neg])
  rw [Complex.conj_mul'] at this; norm_cast at this

/-- The norms of the Eisenstein integers are the integers `a² - ab + b²`; below `3` only `0`
and `1` occur. -/
theorem normSq_cases_of_mem_eisenstein {z : ℂ} (hz : z ∈ eisenstein) (h : ‖z‖ ^ 2 < 3) :
    z = 0 ∨ ‖z‖ ^ 2 = 1 := by
  have h2 := normSq_ne_two_of_mem_eisenstein z hz
  obtain ⟨a, b, rfl⟩ := hz
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖(a : ℂ) + b * omega‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [omega]
    linear_combination (b : ℝ) ^ 2 * h3 / 4
  rw [hn] at h h2 ⊢
  have h' : a ^ 2 - a * b + b ^ 2 < 3 := by exact_mod_cast h
  have h2' : a ^ 2 - a * b + b ^ 2 ≠ 2 := fun e => h2 (by exact_mod_cast e)
  have h0 : 0 ≤ a ^ 2 - a * b + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  rcases (show a ^ 2 - a * b + b ^ 2 = 0 ∨ a ^ 2 - a * b + b ^ 2 = 1 by omega) with e | e
  · left
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    subst hb
    have ha : a = 0 := by nlinarith
    simp [ha]
  · right; exact_mod_cast e

theorem isLineSystem_tallLines : IsLineSystem (tallLines Λ) := by
  rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact finrank_span_singleton hv0

/-- The ternary reflection in a vector of a `θ`-lattice preserves the lattice. -/
theorem tref_mem (hΛ : IsThetaLattice Λ) {a x : V} (ha : a ∈ Λ) (hx : x ∈ Λ) : tref a x ∈ Λ := by
  obtain ⟨e, he, hae⟩ := hΛ.inner_mem a ha x hx
  have hcoef : (omegaC - 1) / 3 * inner ℂ a x = omega ^ 2 * e := by
    rw [hae, omegaC_eq_omega]; simp only [theta]
    linear_combination (-e / 3) * omega_sq
  rw [tref, hcoef]
  exact hΛ.add_mem _ hx _ (hΛ.smul_mem _ (eisenstein.mul_mem
    (eisenstein.pow_mem omega_mem_eisenstein 2) he) _ ha)

/-- The tall roots of a `θ`-lattice span a ternary system. -/
theorem isTernarySystem_tallLines (hΛ : IsThetaLattice Λ) : IsTernarySystem (tallLines Λ) := by
  refine ⟨isLineSystem_tallLines, ?_, ?_⟩
  · rintro a x ha ⟨b, ⟨hbΛ, hb⟩, hab⟩ ⟨y, ⟨hyΛ, hy⟩, hxy⟩
    obtain ⟨c, hc, rfl⟩ := exists_unit_of_span_eq hb ha hab.symm
    simp only at hxy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ ℂ ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self x)
    rw [tref_smul_left c hc]
    have hd : d ≠ 0 := by
      rintro rfl
      rw [zero_smul, Submodule.span_singleton_eq_bot.mpr rfl,
        Submodule.span_singleton_eq_bot] at hxy
      subst hxy; simp at hy
    rw [tref_smul_right, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hd)]
    exact ⟨tref b y, ⟨tref_mem hΛ hbΛ hyΛ, by rw [inner_tref_tref hb, hy]⟩, rfl⟩
  · rintro a b ha hb ⟨a', ⟨ha'Λ, ha'⟩, haa⟩ ⟨b', ⟨hb'Λ, hb'⟩, hbb⟩ hne
    obtain ⟨c, hc, rfl⟩ := exists_unit_of_span_eq ha' ha haa.symm
    obtain ⟨d, hd, rfl⟩ := exists_unit_of_span_eq hb' hb hbb.symm
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (unit_ne_zero hc)),
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (unit_ne_zero hd))] at hne
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, norm_unit hc,
      norm_unit hd, one_mul, one_mul]
    suffices key : inner ℂ a' b' = 0 ∨ ‖inner ℂ a' b'‖ ^ 2 = 3 by
      rcases key with h | h
      · left; rw [h, mul_zero, mul_zero]
      · right; exact h
    obtain ⟨e, he, hab⟩ := hΛ.inner_mem a' ha'Λ b' hb'Λ
    -- `|(a', b')|² = 3 |e|²` is less than `9`, as equality would make the lines equal.
    obtain ⟨hle, heq⟩ := norm_inner_sq_le_sq (r := 3) (by norm_num) (a := a') (b := b')
      (by simpa using ha') (by simpa using hb')
    have hlt : ‖inner ℂ a' b'‖ ^ 2 < 3 ^ 2 := hle.lt_of_ne fun h => hne (heq h)
    rw [hab, norm_mul, mul_pow, normSq_theta] at hlt ⊢
    rcases normSq_cases_of_mem_eisenstein he (by linarith) with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (by rw [h, mul_one])

/-- A `θ`-lattice has only finitely many tall roots. -/
theorem finite_tallLines [FiniteDimensional ℂ V] (hΛ : IsThetaLattice Λ) :
    (tallLines Λ).Finite := by
  have := finite_of_inner_self_eq hΛ.isIntegralLattice one_le_of_mem_eisenstein 3
  exact (by simpa [tallRoots] using this : (tallRoots Λ).Finite).image _

end ThetaLattice

section CodeLattice

variable {ι : Type*} [Fintype ι]

/-- The lattice of a code `C ⊆ ℤ[ω]^ι` with respect to an orthonormal family `f`: the vectors
`∑ (c i + θ y i) f i` with `c ∈ C` and `y i ∈ ℤ[ω]`. -/
def codeLattice (f : ι → V) (C : Set (ι → ℂ)) : Set V :=
  {v | ∃ c ∈ C, ∃ y : ι → ℂ, (∀ i, y i ∈ eisenstein) ∧ v = ∑ i, (c i + theta * y i) • f i}

/-- The lattice of a `ℤ[ω]`-submodule of `ℤ[ω]^ι` on which the standard form takes values in
`θ ℤ[ω]` is a `θ`-lattice. -/
theorem isThetaLattice_codeLattice {f : ι → V} (hf : Orthonormal ℂ f) {C : Set (ι → ℂ)}
    (hadd : ∀ c ∈ C, ∀ d ∈ C, c + d ∈ C) (hsmul : ∀ a ∈ eisenstein, ∀ c ∈ C, a • c ∈ C)
    (hmem : ∀ c ∈ C, ∀ i, c i ∈ eisenstein)
    (horth : ∀ c ∈ C, ∀ d ∈ C, ∃ k ∈ eisenstein, ∑ i, starRingEnd ℂ (c i) * d i = theta * k) :
    IsThetaLattice (codeLattice f C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, y, hy, rfl⟩ _ ⟨d, hd, z, hz, rfl⟩
    refine ⟨c + d, hadd c hc d hd, y + z, fun i => eisenstein.add_mem (hy i) (hz i), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; module
  · rintro a ha _ ⟨c, hc, y, hy, rfl⟩
    refine ⟨a • c, hsmul a ha c hc, a • y, fun i => eisenstein.mul_mem ha (hy i), ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; module
  · rintro _ ⟨c, hc, y, hy, rfl⟩ _ ⟨d, hd, z, hz, rfl⟩
    obtain ⟨k, hk, hck⟩ := horth c hc d hd
    have hconj := conj_mem_eisenstein
    refine ⟨k + ∑ i, (starRingEnd ℂ (c i) * z i - starRingEnd ℂ (y i) * d i -
      theta * (starRingEnd ℂ (y i) * z i)), eisenstein.add_mem hk (Subring.sum_mem _ fun i _ =>
        eisenstein.sub_mem (eisenstein.sub_mem (eisenstein.mul_mem (hconj _ (hmem c hc i)) (hz i))
          (eisenstein.mul_mem (hconj _ (hy i)) (hmem d hd i))) (eisenstein.mul_mem
            theta_mem_eisenstein (eisenstein.mul_mem (hconj _ (hy i)) (hz i)))), ?_⟩
    rw [hf.inner_sum, mul_add, ← hck, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_mul, conj_theta]
    ring

theorem coords_of_mem_codeLattice {f : ι → V} (hf : Orthonormal ℂ f) {C : Set (ι → ℂ)} {v : V}
    (hv : v ∈ codeLattice f C) : v = ∑ i, inner ℂ (f i) v • f i := by
  obtain ⟨c, -, y, -, rfl⟩ := hv
  exact Finset.sum_congr rfl fun i _ => by rw [hf.inner_right_fintype]

/-- The code of `L₃`: the constant vectors in `ℤ[ω]³`. -/
def l3Code : Set (Fin 3 → ℂ) := {c | ∃ s ∈ eisenstein, c = fun _ => s}

/-- The code of `L₄`, the tetracode: the `ℤ[ω]`-span of `(1, 1, 1, 0)` and `(0, 1, -1, -1)`. -/
def l4Code : Set (Fin 4 → ℂ) :=
  {c | ∃ s ∈ eisenstein, ∃ t ∈ eisenstein, c = ![s, s + t, s - t, -t]}

/-- The lattice of `L₃`: `θ ℤ[ω]³ + ℤ[ω] (1, 1, 1)`, the `ℤ[ω]`-span of the tall roots of `L₃`
listed in [LT, proof of Theorem 8.42 (ii)]. -/
def l3Lattice (f : Fin 3 → V) : Set V := codeLattice f l3Code

/-- The lattice of `L₄`: `θ ℤ[ω]⁴` together with the tetracode. Its tall roots span the lines of
`L₄` [LT, §8.5.4] (`tallLines_l4Lattice`). -/
def l4Lattice (f : Fin 4 → V) : Set V := codeLattice f l4Code

theorem isThetaLattice_l3Lattice {f : Fin 3 → V} (hf : Orthonormal ℂ f) :
    IsThetaLattice (l3Lattice f) := by
  refine isThetaLattice_codeLattice hf ?_ ?_ ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact ⟨s + t, eisenstein.add_mem hs ht, rfl⟩
  · rintro a ha _ ⟨s, hs, rfl⟩; exact ⟨a * s, eisenstein.mul_mem ha hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩ i; exact hs
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    refine ⟨-theta * (starRingEnd ℂ s * t), eisenstein.mul_mem (eisenstein.neg_mem
      theta_mem_eisenstein) (eisenstein.mul_mem (conj_mem_eisenstein _ hs) ht), ?_⟩
    rw [Fin.sum_univ_three]; linear_combination (starRingEnd ℂ s * t) * theta_mul_theta

theorem isThetaLattice_l4Lattice {f : Fin 4 → V} (hf : Orthonormal ℂ f) :
    IsThetaLattice (l4Lattice f) := by
  have E := eisenstein
  refine isThetaLattice_codeLattice hf ?_ ?_ ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    refine ⟨s + s', eisenstein.add_mem hs hs', t + t', eisenstein.add_mem ht ht', ?_⟩
    ext i; fin_cases i <;> simp <;> ring
  · rintro a ha _ ⟨s, hs, t, ht, rfl⟩
    refine ⟨a * s, eisenstein.mul_mem ha hs, a * t, eisenstein.mul_mem ha ht, ?_⟩
    ext i; fin_cases i <;> simp <;> ring
  · rintro _ ⟨s, hs, t, ht, rfl⟩ i
    fin_cases i
    · exact hs
    · exact eisenstein.add_mem hs ht
    · exact eisenstein.sub_mem hs ht
    · exact eisenstein.neg_mem ht
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    have hc := conj_mem_eisenstein
    refine ⟨-theta * (starRingEnd ℂ s * s' + starRingEnd ℂ t * t'),
      eisenstein.mul_mem (eisenstein.neg_mem theta_mem_eisenstein) (eisenstein.add_mem
        (eisenstein.mul_mem (hc _ hs) hs') (eisenstein.mul_mem (hc _ ht) ht')), ?_⟩
    simp [Fin.sum_univ_four]
    linear_combination (starRingEnd ℂ s * s' + starRingEnd ℂ t * t') * theta_mul_theta

theorem mem_codeLattice {f : ι → V} {C : Set (ι → ℂ)} {c : ι → ℂ} (hc : c ∈ C) :
    ∑ i, c i • f i ∈ codeLattice f C :=
  ⟨c, hc, 0, fun _ => eisenstein.zero_mem, by simp⟩

/-- A codeword of norm `3` spans a line of tall roots. -/
theorem span_mem_tallLines {f : ι → V} (hf : Orthonormal ℂ f) {C : Set (ι → ℂ)} {c : ι → ℂ}
    (hc : c ∈ C) (hn : ∑ i, starRingEnd ℂ (c i) * c i = 3) :
    ℂ ∙ (∑ i, c i • f i) ∈ tallLines (codeLattice f C) :=
  ⟨_, ⟨mem_codeLattice hc, by rw [hf.inner_sum, hn]⟩, rfl⟩

/-- The lattice of a code contains `θ ℤ[ω] f j`. -/
theorem theta_mul_smul_mem [DecidableEq ι] {f : ι → V} {C : Set (ι → ℂ)} (h0 : 0 ∈ C) {c : ℂ}
    (hc : c ∈ eisenstein) (j : ι) : (theta * c) • f j ∈ codeLattice f C := by
  refine ⟨0, h0, Pi.single j c, fun i => ?_, ?_⟩
  · by_cases h : i = j
    · subst h; simpa using hc
    · simp [h]
  · simp [Pi.single_apply]

theorem theta_smul_mem_tallRoots [DecidableEq ι] {f : ι → V} (hf : Orthonormal ℂ f)
    {C : Set (ι → ℂ)} (h0 : 0 ∈ C) (j : ι) : theta • f j ∈ tallRoots (codeLattice f C) := by
  refine ⟨by simpa using theta_mul_smul_mem h0 eisenstein.one_mem j, ?_⟩
  have h1 : inner ℂ (f j) (f j) = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hf.1 j]; simp
  rw [inner_smul_left, inner_smul_right, h1, conj_theta]
  linear_combination -theta_mul_theta

/-- The lines of the `f i` consist of tall roots `θ f i`. -/
theorem span_basis_mem_tallLines [DecidableEq ι] {f : ι → V} (hf : Orthonormal ℂ f)
    {C : Set (ι → ℂ)} (h0 : 0 ∈ C) (j : ι) : ℂ ∙ f j ∈ tallLines (codeLattice f C) :=
  ⟨_, theta_smul_mem_tallRoots hf h0 j,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ theta_ne_zero) _⟩

/-- A line `ℂ v` is orthogonal to `ℂ f i` exactly if the coordinate `(f i, v)` vanishes. -/
theorem not_isOrtho_basis {f : ι → V} (hf : Orthonormal ℂ f) {c : ι → ℂ} {i : ι} (hc : c i ≠ 0) :
    ¬ ℂ ∙ f i ⟂ ℂ ∙ (∑ j, c j • f j) := by
  rw [isOrtho_iff_inner, hf.inner_left_fintype]; simpa using hc

theorem not_isDecomposable_singleton (ℓ : Submodule ℂ V) : ¬ IsDecomposable {ℓ} := by
  rintro ⟨A, B, hAB, hdisj, ⟨a, ha⟩, ⟨b, hb⟩, -⟩
  have hsub : ∀ x ∈ A ∪ B, x = ℓ := fun x hx => by rw [hAB] at hx; exact hx
  have hab : a = b := (hsub a (Or.inl ha)).trans (hsub b (Or.inr hb)).symm
  subst hab
  exact Set.disjoint_left.mp hdisj ha hb

omit [Fintype ι] in
/-- A set of lines `L` containing the lines `ℂ f i`, each line of which meets some `ℂ f i`
non-orthogonally, is indecomposable if some indecomposable subset meets each `ℂ f i`
non-orthogonally. -/
theorem not_isDecomposable_of_basis_lines [FiniteDimensional ℂ V] {L : Set (Submodule ℂ V)}
    {f : ι → V} (hfL : ∀ i, ℂ ∙ f i ∈ L) (hself : ∀ ℓ ∈ L, ¬ ℓ ⟂ ℓ)
    (hcov : ∀ ℓ ∈ L, ∃ i, ¬ ℓ ⟂ ℂ ∙ f i) {K : Set (Submodule ℂ V)} (hK : K ⊆ L)
    (hKind : ¬ IsDecomposable K) (hKf : ∀ i, ∃ k ∈ K, ¬ ℂ ∙ f i ⟂ k) : ¬ IsDecomposable L := by
  have hB : ¬ IsDecomposable (K ∪ Set.range fun i => ℂ ∙ f i) := by
    refine not_isDecomposable_of_core Set.subset_union_left hKind ?_
    rintro ℓ (hℓ | ⟨i, rfl⟩)
    · exact ⟨ℓ, hℓ, hself ℓ (hK hℓ)⟩
    · exact hKf i
  refine not_isDecomposable_of_core (Set.union_subset hK (Set.range_subset_iff.mpr hfL)) hB ?_
  intro ℓ hℓ
  obtain ⟨i, hi⟩ := hcov ℓ hℓ
  exact ⟨_, Or.inr ⟨i, rfl⟩, hi⟩

/-- A line spanned by a nonzero vector is not orthogonal to itself. -/
theorem not_isOrtho_self {v : V} (hv : v ≠ 0) : ¬ (ℂ ∙ v) ⟂ (ℂ ∙ v) := by
  rw [isOrtho_iff_inner, inner_self_eq_zero]; exact hv

/-- The tall lines of a code lattice are indecomposable if some indecomposable subset meets each
line `ℂ f i` non-orthogonally. -/
theorem not_isDecomposable_tallLines [FiniteDimensional ℂ V] [DecidableEq ι] {f : ι → V}
    (hf : Orthonormal ℂ f)
    {C : Set (ι → ℂ)} (h0 : 0 ∈ C) {K : Set (Submodule ℂ V)}
    (hK : K ⊆ tallLines (codeLattice f C)) (hKind : ¬ IsDecomposable K)
    (hKf : ∀ i, ∃ k ∈ K, ¬ ℂ ∙ f i ⟂ k) : ¬ IsDecomposable (tallLines (codeLattice f C)) := by
  refine not_isDecomposable_of_basis_lines (span_basis_mem_tallLines hf h0) ?_ ?_ hK hKind hKf
  · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact not_isOrtho_self fun h => by rw [h] at hv; simp at hv
  · rintro _ ⟨v, ⟨hvΛ, hv⟩, rfl⟩
    by_contra! h
    have hv0 : v = 0 := by
      rw [coords_of_mem_codeLattice hf hvΛ]
      exact Finset.sum_eq_zero fun i _ => by rw [isOrtho_iff_inner.mp (h i), zero_smul]
    subst hv0; simp at hv

theorem orthonormal_three_of_four {f : Fin 4 → V} (hf : Orthonormal ℂ f) :
    Orthonormal ℂ ![f 0, f 1, f 2] := by
  have : ![f 0, f 1, f 2] = f ∘ Fin.castSucc := by funext i; fin_cases i <;> rfl
  rw [this]; exact hf.comp _ (Fin.castSucc_injective 3)

theorem zero_mem_l3Code : (0 : Fin 3 → ℂ) ∈ l3Code := ⟨0, eisenstein.zero_mem, rfl⟩

theorem zero_mem_l4Code : (0 : Fin 4 → ℂ) ∈ l4Code :=
  ⟨0, eisenstein.zero_mem, 0, eisenstein.zero_mem, by ext i; fin_cases i <;> simp⟩

variable {f3 : Fin 3 → V} {f4 : Fin 4 → V}

/-- The lines of `L₃(f)` contained in the tall lines of the lattice `Λ₃(f)`. -/
theorem l3Lines_subset_tallLines (hf : Orthonormal ℂ f3) :
    l3Lines f3 ⊆ tallLines (l3Lattice f3) := by
  refine l3Lines_subset hf (isTernarySystem_tallLines (isThetaLattice_l3Lattice hf)).2.1
    (span_basis_mem_tallLines hf zero_mem_l3Code 0) (span_basis_mem_tallLines hf zero_mem_l3Code 1)
    ?_
  have := span_mem_tallLines hf (C := l3Code) ⟨1, eisenstein.one_mem, rfl⟩
    (by simp)
  simpa [Fin.sum_univ_three, l3Lattice] using this

/-- [LT, §8.5.3] The tall roots of `Λ₃(f)` span the lines of `L₃(f)`. -/
theorem tallLines_l3Lattice (hf : Orthonormal ℂ f3) : tallLines (l3Lattice f3) = l3Lines f3 := by
  refine subset_antisymm ?_ (l3Lines_subset_tallLines hf)
  rintro _ ⟨v, ⟨hvΛ, hv⟩, rfl⟩
  refine mem_l3Lines_of_span (isTernarySystem_tallLines (isThetaLattice_l3Lattice hf)) hf
    (l3Lines_subset_tallLines hf) hv ⟨v, ⟨hvΛ, hv⟩, rfl⟩ ?_
  have := coords_of_mem_codeLattice hf hvΛ
  rwa [Fin.sum_univ_three] at this

/-- The lines of `L₄(f)` contained in the tall lines of the lattice `Λ₄(f)`. -/
theorem l4Lines_subset_tallLines (hf : Orthonormal ℂ f4) :
    l4Lines f4 ⊆ tallLines (l4Lattice f4) := by
  have hN := (isTernarySystem_tallLines (isThetaLattice_l4Lattice hf)).2.1
  refine l4Lines_subset hf hN (l3Lines_subset (orthonormal_three_of_four hf) hN
    (span_basis_mem_tallLines hf zero_mem_l4Code 0) (span_basis_mem_tallLines hf zero_mem_l4Code 1)
    ?_) ?_
  · have := span_mem_tallLines hf (C := l4Code)
      ⟨1, eisenstein.one_mem, 0, eisenstein.zero_mem, rfl⟩ (by simp [Fin.sum_univ_four]; norm_num)
    simpa [Fin.sum_univ_four, l4Lattice] using this
  · have := span_mem_tallLines hf (C := l4Code)
      ⟨0, eisenstein.zero_mem, 1, eisenstein.one_mem, rfl⟩ (by simp [Fin.sum_univ_four]; norm_num)
    simpa [Fin.sum_univ_four, l4Lattice, sub_eq_add_neg, add_assoc] using this

/-- [LT, §8.5.4] The tall roots of `Λ₄(f)` span the lines of `L₄(f)`. -/
theorem tallLines_l4Lattice (hf : Orthonormal ℂ f4) : tallLines (l4Lattice f4) = l4Lines f4 := by
  refine subset_antisymm ?_ (l4Lines_subset_tallLines hf)
  rintro _ ⟨v, ⟨hvΛ, hv⟩, rfl⟩
  refine mem_l4Lines (isTernarySystem_tallLines (isThetaLattice_l4Lattice hf)) hf
    (l4Lines_subset_tallLines hf) hv ⟨v, ⟨hvΛ, hv⟩, rfl⟩ fun h => ?_
  have hv0 : v = 0 := by
    rw [coords_of_mem_codeLattice hf hvΛ]
    exact Finset.sum_eq_zero fun i _ => by rw [isOrtho_iff_inner.mp (h i), zero_smul]
  subst hv0; simp at hv

theorem isTernarySystem_l3Lines (hf : Orthonormal ℂ f3) : IsTernarySystem (l3Lines f3) :=
  tallLines_l3Lattice hf ▸ isTernarySystem_tallLines (isThetaLattice_l3Lattice hf)

theorem isTernarySystem_l4Lines (hf : Orthonormal ℂ f4) : IsTernarySystem (l4Lines f4) :=
  tallLines_l4Lattice hf ▸ isTernarySystem_tallLines (isThetaLattice_l4Lattice hf)

theorem finite_l3Lines [FiniteDimensional ℂ V] (hf : Orthonormal ℂ f3) : (l3Lines f3).Finite :=
  tallLines_l3Lattice hf ▸ finite_tallLines (isThetaLattice_l3Lattice hf)

theorem finite_l4Lines [FiniteDimensional ℂ V] (hf : Orthonormal ℂ f4) : (l4Lines f4).Finite :=
  tallLines_l4Lattice hf ▸ finite_tallLines (isThetaLattice_l4Lattice hf)

end CodeLattice


section Groups

variable [FiniteDimensional ℂ V]

theorem orderOf_omega : orderOf omega = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (by rw [← omegaC_eq_omega]; exact omegaC_cube) ?_
  intro h; have := congrArg Complex.re h; simp [omega] at this; norm_num at this

/-- The ternary reflection in a tall root `a` is a unitary reflection of order `3` with line
`ℂ a`. -/
theorem exists_tref_reflection {a : V} (ha : inner ℂ a a = (3 : ℂ)) :
    ∃ r : V ≃ₗᵢ[ℂ] V, IsReflection (linMap r) ∧ orderOf r = 3 ∧
      LinearMap.range (1 - linMap r) = ℂ ∙ a ∧ ∀ x, r x = tref a x := by
  set u := ((√3 : ℂ)⁻¹) • a
  have hu := norm_unit_of_tall ha
  have hω1 : omega ≠ 1 := fun h => by
    have := orderOf_omega; rw [h, orderOf_one] at this; norm_num at this
  have hω3 : omega ^ 3 = 1 := by rw [← omegaC_eq_omega]; exact omegaC_cube
  have hω : ‖omega‖ = 1 := norm_eq_one_of_pow (by norm_num) hω3
  have hr := reflIso_mem u omega hu hω
  have h0 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  refine ⟨_, isReflection_of_mem_reflSet hu hω1 (by norm_num) hω3 hr,
    (orderOf_eq_of_mem_reflSet hu hr).trans orderOf_omega, ?_, fun x => ?_⟩
  · rw [range_one_sub_eq_span hu hω1 hr]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero h0)) a
  · rw [hr x, tref, ← omegaC_eq_omega, inner_smul_left, smul_smul]
    congr 2
    rw [map_inv₀, Complex.conj_ofReal]
    field_simp
    linear_combination -(omegaC - 1) * inner ℂ a x * h3

/-- A reflection of order `3` whose line is spanned by a vector of a `θ`-lattice preserves the
lattice: it is a power of the ternary reflection in this vector. -/
theorem mem_of_order_three (hΛ : IsThetaLattice Λ) {a : V} (ha : a ∈ tallRoots Λ)
    {s : V ≃ₗᵢ[ℂ] V} (hs : IsReflection (linMap s)) (hs3 : orderOf s = 3)
    (hsa : LinearMap.range (1 - linMap s) = ℂ ∙ a) {x : V} (hx : x ∈ Λ) : s x ∈ Λ := by
  obtain ⟨r, hr, hr3, hra, hrx⟩ := exists_tref_reflection ha.2
  obtain ⟨j, rfl⟩ := exists_eq_pow_of_range_eq hs hr hs3 hr3 (hsa.trans hra.symm)
  clear hs hs3 hsa
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ']
    show r ((r ^ j) x) ∈ Λ
    rw [hrx]; exact tref_mem hΛ ha.1 ih

omit [FiniteDimensional ℂ V] in
/-- A group generated by isometries mapping a finite spanning set into itself is finite. -/
theorem finite_closure_of_mapsTo {S : Set (V ≃ₗᵢ[ℂ] V)} {X : Set V} (hX : X.Finite)
    (hspan : Submodule.span ℂ X = ⊤) (hS : ∀ g ∈ S, ∀ x ∈ X, g x ∈ X) :
    Finite (Subgroup.closure S) := by
  -- The isometries mapping `X` into itself form a group, as `X` is finite.
  let H : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {g | ∀ x ∈ X, g x ∈ X}
      one_mem' := fun x hx => hx
      mul_mem' := fun hg hh x hx => hg _ (hh x hx)
      inv_mem' := by
        intro g hg x hx
        have hbij := (hX.injOn_iff_bijOn_of_mapsTo (f := g) hg).mp g.injective.injOn
        obtain ⟨y, hy, rfl⟩ := hbij.surjOn hx
        simpa using hy }
  have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr hS
  have : Finite X := hX.to_subtype
  refine Finite.of_injective (β := X → X)
    (fun g x => ⟨(g : V ≃ₗᵢ[ℂ] V) x, hle g.2 x x.2⟩) fun g h hgh => ?_
  have heq : ∀ x ∈ X, (g : V ≃ₗᵢ[ℂ] V) x = (h : V ≃ₗᵢ[ℂ] V) x := fun x hx =>
    congrArg Subtype.val (congrFun hgh ⟨x, hx⟩)
  have hlin := LinearMap.ext_on hspan (f := ((g : V ≃ₗᵢ[ℂ] V) : V →ₗ[ℂ] V))
    (g := ((h : V ≃ₗᵢ[ℂ] V) : V →ₗ[ℂ] V)) heq
  exact Subtype.ext (LinearIsometryEquiv.ext fun v => LinearMap.congr_fun hlin v)

/-- The group generated by the reflections of order `3` in the tall lines of a `θ`-lattice whose
tall roots span `V`, and by line reflections preserving the lattice, is finite. -/
theorem finite_reflGroup (hΛ : IsThetaLattice Λ) (hspan : Submodule.span ℂ (tallRoots Λ) = ⊤)
    {D : Set (Submodule ℂ V)} (hD : ∀ ℓ ∈ D, ∀ x ∈ Λ, lineReflection ℓ x ∈ Λ) :
    Finite (reflGroup (tallLines Λ) D) := by
  have hX : (tallRoots Λ).Finite := by
    have := finite_of_inner_self_eq hΛ.isIntegralLattice one_le_of_mem_eisenstein 3
    simpa [tallRoots] using this
  refine finite_closure_of_mapsTo hX hspan ?_
  rintro g (⟨hg, hg3, a, ha, hga⟩ | ⟨ℓ, hℓ, rfl⟩) x ⟨hxΛ, hx⟩
  · exact ⟨mem_of_order_three hΛ ha hg hg3 hga.symm hxΛ, by rw [g.inner_map_map, hx]⟩
  · exact ⟨hD ℓ hℓ x hxΛ, by rw [LinearIsometryEquiv.inner_map_map, hx]⟩

/-- A finite group `reflGroup T D` with `D` a set of lines is a unitary reflection group. -/
theorem isUnitaryReflectionGroup_reflGroup {T D : Set (Submodule ℂ V)}
    [hfin : Finite (reflGroup T D)] (hD : ∀ ℓ ∈ D, finrank ℂ ℓ = 1) :
    IsUnitaryReflectionGroup (reflGroup T D) := by
  refine ⟨hfin, le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_⟩
  refine Subgroup.closure_mono fun g hg => ⟨Subgroup.subset_closure hg, ?_⟩
  rcases hg with ⟨hg, -, -⟩ | ⟨ℓ, hℓ, rfl⟩
  · exact hg
  · exact isReflection_lineReflection (hD ℓ hℓ)

omit [FiniteDimensional ℂ V] in
/-- A reflection of order `3` in `G(m, p, n)` has a coordinate line. -/
theorem range_eq_of_mem_monomialGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) {m p : ℕ} (hm : 0 < m) {r : V ≃ₗᵢ[ℂ] V}
    (hrM : r ∈ monomialGroup b m p) (hr : IsReflection (linMap r)) (hr3 : orderOf r = 3) :
    ∃ i, LinearMap.range (1 - linMap r) = ℂ ∙ b i := by
  rcases (isReflection_iff_of_mem_monomialGroup b hm hrM).mp hr with
    ⟨i, θ, hθ1, -, hri, hrk⟩ | ⟨i, j, θ, hij, -, hri, hrj, hrk⟩
  · refine ⟨i, range_eq_span_of_le b (fun k => ?_) ⟨i, ?_⟩⟩
    · by_cases hki : k = i
      · subst hki
        simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
        exact Submodule.mem_span_singleton.mpr ⟨1 - θ, by module⟩
      · simp [hrk k hki]
    · simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
      rw [← one_smul ℂ (b i), smul_smul, mul_one, ← sub_smul]
      exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) (b.orthonormal.ne_zero i)
  · -- A reflection swapping two coordinate lines is an involution.
    exfalso
    have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
    have hsq : r ^ 2 = 1 := by
      have hk : ∀ k, (r ^ 2) (b k) = b k := by
        intro k
        rw [pow_two]
        show r (r (b k)) = b k
        by_cases hki : k = i
        · subst hki; rw [hri, map_smul, hrj, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
        · by_cases hkj : k = j
          · subst hkj; rw [hrj, map_smul, hri, smul_smul, inv_mul_cancel₀ hθ0, one_smul]
          · rw [hrk k hki hkj, hrk k hki hkj]
      refine LinearIsometryEquiv.ext fun v => ?_
      rw [← b.sum_repr' v]
      simp only [map_sum, map_smul, hk, LinearIsometryEquiv.coe_one, id_eq]
    have := orderOf_dvd_of_pow_eq_one hsq
    rw [hr3] at this; norm_num at this

/-- An irreducible unitary reflection group containing reflections of order `3` with distinct,
non-orthogonal lines is primitive: in `G(m, p, n)` such reflections have coordinate lines. -/
theorem isPrimitive_of_order_three {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {r s : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hsG : s ∈ G) (hr : IsReflection (linMap r)) (hs : IsReflection (linMap s))
    (hr3 : orderOf r = 3) (hs3 : orderOf s = 3)
    (hne : LinearMap.range (1 - linMap r) ≠ LinearMap.range (1 - linMap s))
    (horth : ¬ LinearMap.range (1 - linMap r) ⟂ LinearMap.range (1 - linMap s)) :
    IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  obtain ⟨-, b, m, p, hm, -, hGb⟩ := exists_eq_monomialGroup hG hirr himp
  obtain ⟨i, hi⟩ := range_eq_of_mem_monomialGroup b (by omega) (hGb ▸ hrG) hr hr3
  obtain ⟨j, hj⟩ := range_eq_of_mem_monomialGroup b (by omega) (hGb ▸ hsG) hs hs3
  rw [hi, hj] at hne horth
  have hij : i ≠ j := fun e => hne (by rw [e])
  apply horth
  rw [Submodule.isOrtho_span]
  rintro _ rfl _ rfl
  exact b.orthonormal.2 hij

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The group generated by the reflections of order `3` in the tall lines of a code lattice and
by line reflections preserving the lattice is a primitive unitary reflection group, provided the
tall lines are indecomposable and some tall codeword has two nonzero coordinates. -/
theorem spec_reflGroup_codeLattice {f : ι → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) {C : Set (ι → ℂ)}
    (hΛ : IsThetaLattice (codeLattice f C)) (h0 : 0 ∈ C)
    (hind : ¬ IsDecomposable (tallLines (codeLattice f C))) {c : ι → ℂ} (hc : c ∈ C)
    (hn : ∑ i, starRingEnd ℂ (c i) * c i = 3) {j k : ι} (hjk : j ≠ k) (hcj : c j ≠ 0)
    (hck : c k ≠ 0) {D : Set (Submodule ℂ V)} (hD1 : ∀ ℓ ∈ D, finrank ℂ ℓ = 1)
    (hD : ∀ ℓ ∈ D, ∀ x ∈ codeLattice f C, lineReflection ℓ x ∈ codeLattice f C) :
    IsUnitaryReflectionGroup (reflGroup (tallLines (codeLattice f C)) D) ∧
      IsIrreducible (linMaps (reflGroup (tallLines (codeLattice f C)) D :
        Set (V ≃ₗᵢ[ℂ] V))) ∧
      IsPrimitive (linMaps (reflGroup (tallLines (codeLattice f C)) D :
        Set (V ≃ₗᵢ[ℂ] V))) := by
  set Λ := codeLattice f C
  set G := reflGroup (tallLines Λ) D
  have hX : Submodule.span ℂ (tallRoots Λ) = ⊤ := by
    refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem _ theta⁻¹
      (Submodule.subset_span (R := ℂ) (theta_smul_mem_tallRoots hf h0 i))
    rwa [smul_smul, inv_mul_cancel₀ theta_ne_zero, one_smul] at this
  have : Finite G := finite_reflGroup hΛ hX hD
  have hG : IsUnitaryReflectionGroup G := isUnitaryReflectionGroup_reflGroup hD1
  have hrefl : ∀ ℓ ∈ tallLines Λ, ∃ r ∈ G, IsReflection (linMap r) ∧ orderOf r = 3 ∧
      LinearMap.range (1 - linMap r) = ℓ := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr, hr3, hra, -⟩ := exists_tref_reflection ha.2
    exact ⟨r, Subgroup.subset_closure (Or.inl ⟨hr, hr3, a, ha, hra.symm⟩), hr, hr3, hra⟩
  have htop : sSup (tallLines Λ) = ⊤ := by
    refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact le_sSup (span_basis_mem_tallLines hf h0 i) (Submodule.mem_span_singleton_self _)
  have hirr := isIrreducible_of_forall_exists_reflection hind htop fun ℓ hℓ => by
    obtain ⟨r, hrG, hr, -, hrℓ⟩ := hrefl ℓ hℓ; exact ⟨r, hrG, hr, hrℓ⟩
  refine ⟨hG, hirr, ?_⟩
  obtain ⟨r, hrG, hr, hr3, hrℓ⟩ := hrefl _ (span_basis_mem_tallLines hf h0 j)
  obtain ⟨s, hsG, hs, hs3, hsℓ⟩ := hrefl _ (span_mem_tallLines hf hc hn)
  refine isPrimitive_of_order_three hG hirr hrG hsG hr hs hr3 hs3 ?_ (hrℓ ▸ hsℓ ▸
    not_isOrtho_basis hf hcj)
  rw [hrℓ, hsℓ]
  intro h
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
    (h ▸ Submodule.mem_span_singleton_self (∑ i, c i • f i))
  have := congrArg (inner ℂ (f k)) hd
  rw [inner_smul_right, hf.inner_right_fintype, orthonormal_iff_ite.mp hf, ite_eq_right hjk.symm,
    mul_zero] at this
  exact hck this.symm

/-- Cube roots of unity are `≡ 1` modulo `θ`. -/
theorem exists_of_pow_three {ζ : ℂ} (h : ζ ^ 3 = 1) : ∃ e ∈ eisenstein, ζ = 1 + theta * e := by
  have hf : (ζ - 1) * (ζ - omega) * (ζ - omega ^ 2) = 0 := by
    linear_combination h + (ζ - 1) * (omega - 1 - ζ) * omega_sq
  rcases mul_eq_zero.mp hf with hf | hf
  · rcases mul_eq_zero.mp hf with hf | hf
    · exact ⟨0, eisenstein.zero_mem, by rw [sub_eq_zero.mp hf]; ring⟩
    · rw [sub_eq_zero.mp hf]; simpa using exists_omega_pow 1
  · rw [sub_eq_zero.mp hf]; exact exists_omega_pow 2

/-- The reflections in the lines of `D_3^{(3)}(f)` preserve the lattice `Λ₃(f)`. -/
theorem lineReflection_mem_l3Lattice {f : Fin 3 → V} (hf : Orthonormal ℂ f) {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ dLines f 3) {x : V} (hx : x ∈ l3Lattice f) : lineReflection ℓ x ∈ l3Lattice f := by
  obtain ⟨h, j, hhj, ζ, hζ, rfl⟩ := hℓ
  have hΛ := isThetaLattice_l3Lattice hf
  have hee : ∀ i l, inner ℂ (f i) (f l) = if i = l then (1 : ℂ) else 0 := fun i l =>
    orthonormal_iff_ite.mp hf i l
  have hζ1 : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
  have ha : inner ℂ (f h - ζ • f j) (f h - ζ • f j) = (2 : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
      ite_eq_right hhj, ite_eq_right (Ne.symm hhj), ite_true]
    linear_combination hζ1
  rw [lineReflection_apply_of_inner_self_eq_two ha]
  obtain ⟨e, he, hζe⟩ := exists_of_pow_three hζ
  obtain ⟨e', he', hζe'⟩ := exists_of_pow_three (show (starRingEnd ℂ ζ) ^ 3 = 1 by
    rw [← map_pow, hζ, map_one])
  have hxΛ := hx
  obtain ⟨_, ⟨s, hs, rfl⟩, y, hy, rfl⟩ := hx
  set w := y h - e' * s - (1 + theta * e') * y j
  have hw : w ∈ eisenstein := eisenstein.sub_mem (eisenstein.sub_mem (hy h)
    (eisenstein.mul_mem he' hs)) (eisenstein.mul_mem (eisenstein.add_mem eisenstein.one_mem
      (eisenstein.mul_mem theta_mem_eisenstein he')) (hy j))
  have hinner : inner ℂ (f h - ζ • f j) (∑ i, (s + theta * y i) • f i) = theta * w := by
    rw [inner_sub_left, inner_smul_left, hf.inner_right_fintype, hf.inner_right_fintype, hζe']
    simp only [w]; ring
  rw [hinner]
  have hζm : ζ ∈ eisenstein := by
    rw [hζe]
    exact eisenstein.add_mem eisenstein.one_mem (eisenstein.mul_mem theta_mem_eisenstein he)
  have e1 := theta_mul_smul_mem (f := f) zero_mem_l3Code (eisenstein.neg_mem hw) h
  have e2 := theta_mul_smul_mem (f := f) zero_mem_l3Code (eisenstein.mul_mem hw hζm) j
  have := hΛ.add_mem _ (hΛ.add_mem _ hxΛ _ e1) _ e2
  convert this using 1
  module

theorem not_isDecomposable_l3 {f : Fin 3 → V} (hf : Orthonormal ℂ f) :
    ¬ IsDecomposable (tallLines (l3Lattice f)) :=
  not_isDecomposable_tallLines hf zero_mem_l3Code (K := {ℂ ∙ ∑ i, (1 : ℂ) • f i})
    (Set.singleton_subset_iff.mpr (span_mem_tallLines hf ⟨1, eisenstein.one_mem, rfl⟩ (by simp)))
    (not_isDecomposable_singleton _) fun _ => ⟨_, rfl, not_isOrtho_basis hf one_ne_zero⟩

/-- [LT, §8.5.3] `W(L₃)`, the group generated by the reflections of order `3` in the
lines of `L₃(f)`, is a primitive unitary reflection group. -/
theorem spec_l3 {f : Fin 3 → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    IsUnitaryReflectionGroup (reflGroup (l3Lines f) ∅) ∧
      IsIrreducible (linMaps (reflGroup (l3Lines f) ∅ : Set (V ≃ₗᵢ[ℂ] V))) ∧
      IsPrimitive (linMaps (reflGroup (l3Lines f) ∅ : Set (V ≃ₗᵢ[ℂ] V))) := by
  rw [← tallLines_l3Lattice hf]
  exact spec_reflGroup_codeLattice hf hspan (isThetaLattice_l3Lattice hf) zero_mem_l3Code
    (not_isDecomposable_l3 hf) (c := fun _ => 1) ⟨1, eisenstein.one_mem, rfl⟩ (by simp) (j := 0)
    (k := 1) (by simp) one_ne_zero one_ne_zero (by simp) (by simp)

/-- [LT, §8.5.5] `W(M₃)`, the group generated by the reflections of order `3` in the
lines of `L₃(f)` and the reflections in the lines of `D_3^{(3)}(f)`, is a primitive unitary
reflection group. -/
theorem spec_m3 {f : Fin 3 → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    IsUnitaryReflectionGroup (reflGroup (l3Lines f) (dLines f 3)) ∧
      IsIrreducible (linMaps (reflGroup (l3Lines f) (dLines f 3) : Set (V ≃ₗᵢ[ℂ] V))) ∧
      IsPrimitive (linMaps (reflGroup (l3Lines f) (dLines f 3) : Set (V ≃ₗᵢ[ℂ] V))) := by
  rw [← tallLines_l3Lattice hf]
  refine spec_reflGroup_codeLattice hf hspan (isThetaLattice_l3Lattice hf) zero_mem_l3Code
    (not_isDecomposable_l3 hf) (c := fun _ => 1) ⟨1, eisenstein.one_mem, rfl⟩ (by simp) (j := 0)
    (k := 1) (by simp) one_ne_zero one_ne_zero ?_
    fun ℓ hℓ x hx => lineReflection_mem_l3Lattice hf hℓ hx
  rintro _ ⟨h, j, hhj, ζ, -, rfl⟩
  refine finrank_span_singleton fun h0 => ?_
  have := congrArg (inner ℂ (f h)) h0
  simp [inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp hf, hhj] at this
  exact hf.ne_zero h this

/-- [LT, §8.5.4] `W(L₄)`, the group generated by the reflections of order `3` in the
lines of `L₄(f)`, is a primitive unitary reflection group. -/
theorem spec_l4 {f : Fin 4 → V} (hf : Orthonormal ℂ f)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    IsUnitaryReflectionGroup (reflGroup (l4Lines f) ∅) ∧
      IsIrreducible (linMaps (reflGroup (l4Lines f) ∅ : Set (V ≃ₗᵢ[ℂ] V))) ∧
      IsPrimitive (linMaps (reflGroup (l4Lines f) ∅ : Set (V ≃ₗᵢ[ℂ] V))) := by
  rw [← tallLines_l4Lattice hf]
  have h1 : ![(1 : ℂ), 1 + 0, 1 - 0, -0] ∈ l4Code :=
    ⟨1, eisenstein.one_mem, 0, eisenstein.zero_mem, rfl⟩
  have h2 : ![(0 : ℂ), 0 + 1, 0 - 1, -1] ∈ l4Code :=
    ⟨0, eisenstein.zero_mem, 1, eisenstein.one_mem, rfl⟩
  have hn1 : ∑ i, starRingEnd ℂ (![(1 : ℂ), 1 + 0, 1 - 0, -0] i) * ![(1 : ℂ), 1 + 0, 1 - 0, -0] i
      = 3 := by simp [Fin.sum_univ_four]; norm_num
  have hn2 : ∑ i, starRingEnd ℂ (![(0 : ℂ), 0 + 1, 0 - 1, -1] i) * ![(0 : ℂ), 0 + 1, 0 - 1, -1] i
      = 3 := by simp [Fin.sum_univ_four]; norm_num
  refine spec_reflGroup_codeLattice hf hspan (isThetaLattice_l4Lattice hf) zero_mem_l4Code
    ?_ h1 hn1 (j := 0) (k := 1) (by simp) (by simp) (by simp) (by simp) (by simp)
  set K : Set (Submodule ℂ V) := {ℂ ∙ ∑ i, ![(1 : ℂ), 1 + 0, 1 - 0, -0] i • f i,
    ℂ ∙ ∑ i, ![(0 : ℂ), 0 + 1, 0 - 1, -1] i • f i, ℂ ∙ f 1}
  have hKind : ¬ IsDecomposable K := by
    refine not_isDecomposable_of_core (C := {ℂ ∙ f 1}) (by simp [K])
      (not_isDecomposable_singleton _) ?_
    rintro ℓ (rfl | rfl | rfl)
    · exact ⟨_, rfl, fun h => not_isOrtho_basis hf (i := 1) (by simp) h.symm⟩
    · exact ⟨_, rfl, fun h => not_isOrtho_basis hf (i := 1) (by simp) h.symm⟩
    · refine ⟨_, rfl, fun h => ?_⟩
      rw [isOrtho_iff_inner, inner_self_eq_norm_sq_to_K, hf.1 1] at h; simp at h
  refine not_isDecomposable_tallLines hf zero_mem_l4Code (K := K) ?_ hKind fun i => ?_
  · rintro ℓ (rfl | rfl | rfl)
    · exact span_mem_tallLines hf h1 hn1
    · exact span_mem_tallLines hf h2 hn2
    · exact span_basis_mem_tallLines hf zero_mem_l4Code 1
  · fin_cases i
    · exact ⟨_, Or.inl rfl, not_isOrtho_basis hf (by simp)⟩
    · exact ⟨_, Or.inl rfl, not_isOrtho_basis hf (by simp)⟩
    · exact ⟨_, Or.inl rfl, not_isOrtho_basis hf (by simp)⟩
    · exact ⟨_, Or.inr (Or.inl rfl), not_isOrtho_basis hf (by simp)⟩

/-- The elements of a group generated by reflections of order `3` have determinant a cube root of
unity. -/
theorem det_pow_three_of_mem_reflGroup {T : Set (Submodule ℂ V)} {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ reflGroup T ∅) : LinearMap.det (linMap g) ^ 3 = 1 := by
  let χ : (V ≃ₗᵢ[ℂ] V) →* ℂ := (powMonoidHom 3).comp (LinearMap.det.comp linMapHom)
  suffices hle : reflGroup T ∅ ≤ χ.ker from hle hg
  refine (Subgroup.closure_le _).mpr ?_
  rintro r (⟨-, hr3, -⟩ | ⟨ℓ, hℓ, -⟩)
  · change (LinearMap.det.comp linMapHom) r ^ 3 = 1
    rw [← map_pow, ← hr3, pow_orderOf_eq_one, map_one]
  · exact absurd hℓ (Set.notMem_empty ℓ)

/-- `W(L₃)` and `W(L₄)` contain no reflection of order `2`: its determinant would be `-1`. -/
theorem orderOf_ne_two_of_mem_reflGroup {T : Set (Submodule ℂ V)} {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ reflGroup T ∅) (hr : IsReflection (linMap g)) : orderOf g ≠ 2 := fun h2 => by
  have := det_pow_three_of_mem_reflGroup hg
  rw [eq_lineReflection hr h2, det_lineReflection hr.2] at this
  norm_num at this

/-- `W(M₃)` contains reflections of order `2`. -/
theorem exists_orderOf_two_mem_m3 {f : Fin 3 → V} (hf : Orthonormal ℂ f) :
    ∃ r ∈ reflGroup (l3Lines f) (dLines f 3), IsReflection (linMap r) ∧ orderOf r = 2 := by
  have hℓ : ℂ ∙ (f 0 - (1 : ℂ) • f 1) ∈ dLines f 3 := ⟨0, 1, by simp, 1, one_pow 3, rfl⟩
  have h1 : finrank ℂ (ℂ ∙ (f 0 - (1 : ℂ) • f 1)) = 1 := by
    refine finrank_span_singleton fun h0 => ?_
    have := congrArg (inner ℂ (f 0)) h0
    simp [inner_sub_right, orthonormal_iff_ite.mp hf] at this
    exact hf.ne_zero 0 this
  have hr := isReflection_lineReflection h1
  refine ⟨_, Subgroup.subset_closure (Or.inr ⟨_, hℓ, rfl⟩), hr, ?_⟩
  refine orderOf_eq_prime ?_ fun h => ?_
  · rw [pow_two]; nth_rewrite 1 [← lineReflection_inv]; exact inv_mul_cancel _
  · have := hr.2
    rw [h] at this
    have h0 : (1 : End ℂ V) - linMap (1 : V ≃ₗᵢ[ℂ] V) = 0 := sub_eq_zero.mpr rfl
    rw [h0, LinearMap.range_zero, finrank_bot] at this
    exact zero_ne_one this

end Groups

end ComplexReflectionGroup
