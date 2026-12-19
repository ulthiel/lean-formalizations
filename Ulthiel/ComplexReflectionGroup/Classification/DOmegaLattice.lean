/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.DThetaLattice

/-!
# The lattices `D_n^{(3)} + ℤ[ω] h` with `h = θ⁻¹ (1, …, 1) + w`

Let `f` be an orthonormal family of `n` vectors and `w` a vector orthogonal to `f` with
`|w|² = (6 - n)/3`, `n ≤ 6`. Over the Eisenstein integers, the lattice of `D_n^{(3)}` (vectors
`∑ x i f i` with `∑ x i ∈ θ ℤ[ω]`) glued with `h = θ⁻¹ ∑ f i + w` is integral. Its line system is
`D_3^{(2)}`, `D_4^{(3)}`, `K_5`, `K_6`, `K_6` for `n = 2, …, 6` ([LT, proof of Theorem 7.22]).

This gives [LT, Theorem 7.22] (`dThree_extension`): the indecomposable `3`-systems that are simple
extensions of `D_n^{(3)}`, `n ≥ 2`. It is used for the classification of the `3`-systems
containing `D_3^{(3)}` (`ThreeSystems`). [LT] identify each extension with an explicit line
system; here the extensions are described as lattices.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

section Basic

theorem omega_cube : omega ^ 3 = 1 := by
  have := omega_sq; linear_combination (omega - 1) * this

theorem conj_theta_inv : starRingEnd ℂ theta⁻¹ = -theta⁻¹ := by
  rw [map_inv₀, conj_theta, inv_neg]

theorem theta_mem_eisenstein : theta ∈ eisenstein :=
  eisenstein.add_mem eisenstein.one_mem (eisenstein.mul_mem (int_mem_eisenstein 2)
    self_mem_quadraticInt)

theorem theta_inv_mul_conj : starRingEnd ℂ theta⁻¹ * theta⁻¹ = 1 / 3 := by
  rw [conj_theta_inv, neg_mul, ← mul_inv, theta_mul_theta]; norm_num

end Basic

section ModTheta

theorem inMulO_theta_iff (a b : ℤ) : InMulO theta ((a : ℂ) + b * omega) ↔ (3 : ℤ) ∣ a + b := by
  constructor
  · rintro ⟨t, ⟨p, q, rfl⟩, ht⟩
    rw [theta_mul_coords] at ht
    obtain ⟨h1, h2⟩ := eq_of_add_mul_omega ht
    exact ⟨p - q, by omega⟩
  · rintro ⟨m, hm⟩
    refine ⟨((2 * m - a : ℤ) : ℂ) + ((m - a : ℤ) : ℂ) * omega, ⟨_, _, rfl⟩, ?_⟩
    rw [theta_mul_coords]
    have e1 : 2 * m - a - 2 * (m - a) = a := by ring
    have e2 : 2 * (2 * m - a) - (m - a) = b := by omega
    rw [e1, e2]

/-- `θ ∣ 3`, so `3 ℤ[ω] ⊆ θ ℤ[ω]`. -/
theorem InMulO.of_three {z : ℂ} (h : InMulO 3 z) : InMulO theta z := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨-theta * t, eisenstein.mul_mem (eisenstein.neg_mem theta_mem_eisenstein) ht, ?_⟩
  have := theta_mul_theta; linear_combination t * this

/-- A unit congruent to `1` modulo `θ` is a cube root of unity. -/
theorem eq_cube_root_of_unit_congr_one {ρ : ℂ} (hρ : ρ ∈ eisenstein) (hn : ‖ρ‖ = 1)
    (h : InMulO theta (ρ - 1)) : ρ = 1 ∨ ρ = omega ∨ ρ = omega ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hρ
  have h1 : a ^ 2 - a * b + b ^ 2 = 1 := (norm_eq_one_iff_coords).mp hn
  have h2 : (3 : ℤ) ∣ (a - 1) + b := (inMulO_theta_iff (a - 1) b).mp
    (by convert h using 1; push_cast; ring)
  have hω := omega_sq
  rcases units_of_norm_one h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h2
  · left; simp
  · right; left; simp
  · right; right; push_cast; linear_combination -hω

/-- Units congruent modulo `θ` differ by a cube root of unity. -/
theorem eq_mul_cube_root_of_congr {u c : ℂ} (hu : u ∈ eisenstein) (hc : c ∈ eisenstein)
    (hun : ‖u‖ = 1) (hcn : ‖c‖ = 1) (h : InMulO theta (u - c)) :
    ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ u = ζ * c := by
  set ρ := u * starRingEnd ℂ c
  have hcc : starRingEnd ℂ c * c = 1 := by rw [Complex.conj_mul', hcn]; simp
  have hρ : ρ ∈ eisenstein := eisenstein.mul_mem hu (conj_mem_eisenstein c hc)
  have hρn : ‖ρ‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hun, hcn, one_mul]
  have hρ1 : InMulO theta (ρ - 1) := by
    have := h.mul (conj_mem_eisenstein c hc)
    convert this using 1; rw [← hcc]; ring
  refine ⟨ρ, ?_, by rw [mul_assoc, hcc, mul_one]⟩
  have hω3 := omega_cube
  rcases eq_cube_root_of_unit_congr_one hρ hρn hρ1 with h' | h' | h' <;> rw [h']
  · ring
  · exact hω3
  · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow]

/-- The cube roots of unity. -/
theorem cube_root_cases {ζ : ℂ} (h : ζ ^ 3 = 1) : ζ = 1 ∨ ζ = omega ∨ ζ = omega ^ 2 := by
  have hω := omega_sq
  have : (ζ - 1) * (ζ - omega) * (ζ - omega ^ 2) = 0 := by
    linear_combination h + (-ζ ^ 2 + ζ * omega - omega + 1) * hω
  rcases mul_eq_zero.mp this with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · left; linear_combination h''
    · right; left; linear_combination h''
  · right; right; linear_combination h'

/-- Cube roots of unity `ζ i` with `∑ ζ i ≡ n` modulo `3` have product `1`. -/
theorem prod_eq_one_of_sum_congr {ι : Type*} [Fintype ι] {ζ : ι → ℂ} (hζ : ∀ i, ζ i ^ 3 = 1)
    (h : InMulO 3 (∑ i, ζ i - Fintype.card ι)) : ∏ i, ζ i = 1 := by
  classical
  have hω := omega_sq
  set e : ι → ℕ := fun i => if ζ i = 1 then 0 else if ζ i = omega then 1 else 2
  set b : ι → ℤ := fun i => if ζ i = 1 then 0 else if ζ i = omega then 1 else -1
  have hζe : ∀ i, ζ i = omega ^ e i := fun i => by
    rcases cube_root_cases (hζ i) with h' | h' | h'
    · simp [e, h']
    · have : omega ≠ 1 := fun h1 => by
        have := congrArg Complex.re h1; simp [omega] at this; norm_num at this
      simp [e, h', this]
    · have h1 : omega ^ 2 ≠ 1 := fun h1 => by
        rw [hω] at h1
        have := congrArg Complex.re h1; simp [omega] at this; norm_num at this
      have h2 : omega ^ 2 ≠ omega := fun h2 => by
        rw [hω] at h2
        have := congrArg Complex.im h2; simp [omega] at this
        have h3 : (0 : ℝ) < √3 := by positivity
        linarith
      simp [e, h', h1, h2]
  have hcoord : ∀ i, ζ i - 1 = ((-(e i : ℤ) : ℤ) : ℂ) + (b i : ℂ) * omega := fun i => by
    rw [hζe i]
    simp only [e, b]
    by_cases h1 : ζ i = 1
    · simp [h1]
    have hω1 : omega ≠ 1 := fun h1 => by
      have := congrArg Complex.re h1; simp [omega] at this; norm_num at this
    by_cases h2 : ζ i = omega
    · simp [h1, h2, hω1]; ring
    · simp only [h1, h2, if_false]; push_cast; linear_combination hω
  have hsum : ∑ i, ζ i - Fintype.card ι = ((-(∑ i, (e i : ℤ)) : ℤ) : ℂ) +
      ((∑ i, b i : ℤ) : ℂ) * omega := by
    rw [show ∑ i, ζ i - (Fintype.card ι : ℂ) = ∑ i, (ζ i - 1) by
      rw [Finset.sum_sub_distrib]; simp]
    rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; simp [Finset.sum_neg_distrib]
  rw [hsum] at h
  obtain ⟨t, ⟨p, q, rfl⟩, ht⟩ := h
  have := eq_of_add_mul_omega (a := -(∑ i, (e i : ℤ))) (b := ∑ i, b i) (c := 3 * p) (d := 3 * q)
    (by rw [ht]; push_cast; ring)
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ ∑ i, (e i : ℤ) := ⟨-p, by omega⟩
  have hk' : ∑ i, e i = 3 * k.toNat := by
    have : (0 : ℤ) ≤ ∑ i, (e i : ℤ) := Finset.sum_nonneg fun i _ => by positivity
    have : ((∑ i, e i : ℕ) : ℤ) = 3 * k.toNat := by push_cast; omega
    exact_mod_cast this
  rw [Finset.prod_congr rfl fun i _ => hζe i, Finset.prod_pow_eq_pow_sum, hk', pow_mul,
    omega_cube, one_pow]

end ModTheta


section Lattice

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} {w : V}

/-- The roots `θ⁻¹ ∑ ζ i f i + w`. -/
noncomputable def dOmegaCoset (f : ι → V) (w : V) (ζ : ι → ℂ) : V :=
  ∑ i, (theta⁻¹ * ζ i) • f i + w

/-- The lattice `D_n^{(3)} + ℤ[ω] (θ⁻¹ ∑ f i + w)`. -/
noncomputable def dOmegaLattice (f : ι → V) (w : V) : Set V :=
  glue eisenstein (dLattice eisenstein theta f) (dOmegaCoset f w fun _ => 1)

omit [DecidableEq ι] in
theorem inner_dOmegaCoset_dOmegaCoset (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (ζ ζ' : ι → ℂ) :
    inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w ζ') =
      (1 / 3 : ℂ) * ∑ i, starRingEnd ℂ (ζ i) * ζ' i + inner ℂ w w := by
  rw [dOmegaCoset, dOmegaCoset]
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, hf.inner_sum, inner_sum, sum_inner]
  simp only [inner_smul_left, inner_smul_right, hfw, hwf, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, map_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show starRingEnd ℂ theta⁻¹ * starRingEnd ℂ (ζ i) * (theta⁻¹ * ζ' i) =
    (starRingEnd ℂ theta⁻¹ * theta⁻¹) * (starRingEnd ℂ (ζ i) * ζ' i) by ring,
    theta_inv_mul_conj]

theorem isIntegralLattice_dOmegaLattice (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ)) :
    IsIntegralLattice eisenstein (dOmegaLattice f w) := by
  refine isIntegralLattice_glue conj_mem_eisenstein
    (isIntegralLattice_dLattice conj_mem_eisenstein theta hf) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [dOmegaCoset, inner_sum_add_left hf hfw]
    simp only [mul_one, conj_theta_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, hxc]
    rw [← mul_assoc, inv_mul_cancel₀ theta_ne_zero, one_mul]
    exact eisenstein.neg_mem hc
  · rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
    simp only [map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    convert int_mem_eisenstein 2 using 1
    push_cast; ring

/-- The elements of `dOmegaLattice` in coordinates: `r = ∑ θ⁻¹ y i f i + c w` with
`y i ≡ c` modulo `θ` and `∑ y i ≡ n c` modulo `3`. -/
theorem dOmega_coords {r : V} (hr : r ∈ dOmegaLattice f w) :
    ∃ y : ι → ℂ, ∃ c ∈ eisenstein, (∀ i, y i ∈ eisenstein) ∧ (∀ i, InMulO theta (y i - c)) ∧
      InMulO 3 (∑ i, y i - Fintype.card ι * c) ∧ r = ∑ i, (theta⁻¹ * y i) • f i + c • w := by
  obtain ⟨_, ⟨x, hx, ⟨d, hd, hxd⟩, rfl⟩, c, hc, rfl⟩ := hr
  refine ⟨fun i => theta * x i + c, c, hc, fun i => eisenstein.add_mem
    (eisenstein.mul_mem theta_mem_eisenstein (hx i)) hc, fun i => ⟨x i, hx i, by ring⟩,
    ⟨-d, eisenstein.neg_mem hd, ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxd, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have := theta_mul_theta
    linear_combination d * this
  · simp only [dOmegaCoset, smul_add, Finset.smul_sum, smul_smul, mul_one]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1
    field_simp [theta_ne_zero]

omit [DecidableEq ι] in
theorem inner_dOmega_coords (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (y : ι → ℂ) (c : ℂ) :
    inner ℂ (∑ i, (theta⁻¹ * y i) • f i + c • w) (∑ i, (theta⁻¹ * y i) • f i + c • w) =
      ((∑ i, ‖y i‖ ^ 2 / 3 : ℝ) : ℂ) + ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ w w := by
  rw [inner_sum_add_smul_self' hf hfw]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, show starRingEnd ℂ theta⁻¹ * starRingEnd ℂ (y i) * (theta⁻¹ * y i) =
      (starRingEnd ℂ theta⁻¹ * theta⁻¹) * (starRingEnd ℂ (y i) * y i) by ring,
      theta_inv_mul_conj, Complex.conj_mul']; ring
  · rw [Complex.conj_mul']

theorem norm_eq_one_of_coords {z : ℂ} {a b : ℤ} (h : z = a + b * omega)
    (hn : a ^ 2 - a * b + b ^ 2 = 1) : ‖z‖ = 1 := by
  rw [h]; exact (norm_eq_one_iff_coords).mpr hn

theorem exists_pair_of_sum_eq_two {M : ι → ℤ} (hM : ∀ i, M i = 0 ∨ M i = 1)
    (h : ∑ i, M i = 2) : ∃ p q, p ≠ q ∧ M p = 1 ∧ M q = 1 ∧ ∀ i, i ≠ p → i ≠ q → M i = 0 := by
  have hnn : ∀ i, 0 ≤ M i := fun i => by rcases hM i with h | h <;> omega
  obtain ⟨p, hp⟩ : ∃ p, M p = 1 := by
    by_contra! h'; simp [show ∀ i, M i = 0 from fun i => (hM i).resolve_right (h' i)] at h
  have h1 : ∑ i ∈ Finset.univ.erase p, M i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hp] at h; linarith
  obtain ⟨q, hq, hq1⟩ : ∃ q ∈ Finset.univ.erase p, M q = 1 := by
    by_contra! h'
    have : ∑ i ∈ Finset.univ.erase p, M i = 0 :=
      Finset.sum_eq_zero fun i hi => (hM i).resolve_right (h' i hi)
    omega
  refine ⟨p, q, (Finset.ne_of_mem_erase hq).symm, hp, hq1, fun i hip hiq => ?_⟩
  rw [← Finset.add_sum_erase _ _ hq] at h1
  have h1' : ∑ j ∈ (Finset.univ.erase p).erase q, M j = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h1' i (by simp [hip, hiq])

/-- `a² - a b + b² ≡ (a + b)²` modulo `3`. -/
theorem norm_mod_three (a b : ℤ) : a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 - 3 * (a * b) := by ring

/-- [LT, proof of Theorem 7.22] The roots of `dOmegaLattice` span the lines of `D_n^{(3)}`, the
lines of `θ⁻¹ ∑ ζ i f i + w` with cube roots of unity `ζ i` of product `1`, and, for `n = 5`, the
lines of `f a - η θ w` with `η³ = 1`. -/
theorem dOmega_root_lines (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ)) (hn6 : Fintype.card ι ≤ 6)
    (hn2 : 2 ≤ Fintype.card ι) {r : V} (hr : r ∈ latticeRoots (dOmegaLattice f w)) :
    (ℂ ∙ r) ∈ dLines f 3 ∨
      (∃ ζ : ι → ℂ, (∀ i, ζ i ^ 3 = 1) ∧ ∏ i, ζ i = 1 ∧ (ℂ ∙ r) = ℂ ∙ dOmegaCoset f w ζ) ∨
      (Fintype.card ι = 5 ∧ ∃ a, ∃ η : ℂ, η ^ 3 = 1 ∧ (ℂ ∙ r) = ℂ ∙ (f a - η • (theta • w))) := by
  set n := Fintype.card ι
  obtain ⟨hrΛ, hrr⟩ := hr
  obtain ⟨y, c, hc, hy, hyc, hP, rfl⟩ := dOmega_coords hrΛ
  rw [inner_dOmega_coords hf hfw, hw] at hrr
  have hreal : ∑ i, ‖y i‖ ^ 2 + ‖c‖ ^ 2 * (6 - n) = 6 := by
    have : ∑ i, ‖y i‖ ^ 2 / 3 + ‖c‖ ^ 2 * ((6 - n) / 3) = 2 := by exact_mod_cast hrr
    rw [← Finset.sum_div] at this; linarith
  choose A B hAB using fun i => exists_coords_of_mem (hy i)
  obtain ⟨C1, C2, hC⟩ := exists_coords_of_mem hc
  set N := fun i => A i ^ 2 - A i * B i + B i ^ 2
  set Nc := C1 ^ 2 - C1 * C2 + C2 ^ 2
  have hint : ∑ i, N i + Nc * (6 - n) = 6 := by
    simp only [norm_sq_eq_of_coords (hAB _), norm_sq_eq_of_coords hC] at hreal
    exact_mod_cast hreal
  have hNnn : ∀ i, 0 ≤ N i := fun i => by
    have := norm_sq_eq_of_coords (hAB i); have h0 := sq_nonneg ‖y i‖
    rw [this] at h0; exact_mod_cast h0
  have hNcnn : 0 ≤ Nc := by
    have := norm_sq_eq_of_coords hC; have h0 := sq_nonneg ‖c‖
    rw [this] at h0; exact_mod_cast h0
  have hcong : ∀ i, (3 : ℤ) ∣ (A i - C1) + (B i - C2) := fun i =>
    (inMulO_theta_iff _ _).mp (by convert hyc i using 1; rw [hAB i, hC]; push_cast; ring)
  have hw0 : n = 6 → w = 0 := fun h6 => by
    have : inner ℂ w w = 0 := by rw [hw, h6]; simp
    exact inner_self_eq_zero.mp this
  have hn0 : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hct : (3 : ℤ) ∣ C1 + C2
  · -- `c ∈ θ ℤ[ω]`: then all `y i ∈ θ ℤ[ω]`.
    have hyt : ∀ i, InMulO theta (y i) := fun i => by
      rw [hAB i]; exact (inMulO_theta_iff _ _).mpr (by have := hcong i; omega)
    have hct' : InMulO theta c := by rw [hC]; exact (inMulO_theta_iff _ _).mpr hct
    choose z hz hyz using hyt
    obtain ⟨c', hc', hcc'⟩ := hct'
    have hr : ∑ i, (theta⁻¹ * y i) • f i + c • w = ∑ i, z i • f i + (theta * c') • w := by
      rw [hcc']; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hyz i, ← mul_assoc,
        inv_mul_cancel₀ theta_ne_zero, one_mul]
    rw [hr]
    choose a b hab using fun i => exists_coords_of_mem (hz i)
    obtain ⟨c1, c2, hc12⟩ := exists_coords_of_mem hc'
    set M := fun i => a i ^ 2 - a i * b i + b i ^ 2
    set Mc := c1 ^ 2 - c1 * c2 + c2 ^ 2
    have hMnn : ∀ i, 0 ≤ M i := fun i => by
      have := norm_sq_eq_of_coords (hab i); have h0 := sq_nonneg ‖z i‖
      rw [this] at h0; exact_mod_cast h0
    have hMcnn : 0 ≤ Mc := by
      have := norm_sq_eq_of_coords hc12; have h0 := sq_nonneg ‖c'‖
      rw [this] at h0; exact_mod_cast h0
    have hint' : ∑ i, M i + Mc * (6 - n) = 2 := by
      have h3 : ∀ i, ‖y i‖ ^ 2 = 3 * ‖z i‖ ^ 2 := fun i => by
        rw [hyz i, norm_mul, mul_pow]
        have : ‖theta‖ ^ 2 = 3 := by
          have := theta_mul_conj
          rw [Complex.conj_mul'] at this; exact_mod_cast this
        rw [this]
      have h3c : ‖c‖ ^ 2 = 3 * ‖c'‖ ^ 2 := by
        rw [hcc', norm_mul, mul_pow]
        have : ‖theta‖ ^ 2 = 3 := by
          have := theta_mul_conj
          rw [Complex.conj_mul'] at this; exact_mod_cast this
        rw [this]
      rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, h3c] at hreal
      have : ∑ i, ‖z i‖ ^ 2 + ‖c'‖ ^ 2 * (6 - n) = 2 := by linarith
      simp only [norm_sq_eq_of_coords (hab _), norm_sq_eq_of_coords hc12] at this
      exact_mod_cast this
    -- The parity condition divided by `θ`.
    have hP' : InMulO theta (∑ i, z i - n * c') := by
      obtain ⟨t, ht, h'⟩ := hP
      refine ⟨-t, eisenstein.neg_mem ht, ?_⟩
      have h2 : theta * (∑ i, z i - n * c') = 3 * t := by
        rw [← h', mul_sub, Finset.mul_sum, hcc']; simp only [hyz]; ring
      have := theta_mul_theta
      have h3 : theta * (∑ i, z i - n * c') = theta * (theta * -t) := by
        rw [h2]; linear_combination t * this
      exact mul_left_cancel₀ theta_ne_zero h3
    have hMle : ∀ i, M i ≤ 2 := fun i => by
      have := Finset.single_le_sum (f := M) (fun i _ => hMnn i) (Finset.mem_univ i)
      have : 0 ≤ Mc * (6 - n) := mul_nonneg hMcnn (by omega)
      linarith
    have hM01 : ∀ i, M i = 0 ∨ M i = 1 := fun i => by
      have := hMle i; have := hMnn i; have : M i ≠ 2 := norm_ne_two (a i) (b i); omega
    have hzero : ∀ i, M i = 0 → z i = 0 := fun i h => by
      have : ‖z i‖ ^ 2 = 0 := by rw [norm_sq_eq_of_coords (hab i)]; exact_mod_cast h
      simpa using this
    -- A pair of unit coordinates gives a root of `D_n^{(3)}`.
    have hpair : ∑ i, M i = 2 → InMulO theta (∑ i, z i) →
        (ℂ ∙ (∑ i, z i • f i)) ∈ dLines f 3 := by
      intro h2 hpar
      obtain ⟨p, q, hpq, hp, hq, h0⟩ := exists_pair_of_sum_eq_two hM01 h2
      rw [Fintype.sum_eq_add p q hpq fun i ⟨h1, h2⟩ => by rw [hzero i (h0 i h1 h2), zero_smul]]
      rw [Fintype.sum_eq_add p q hpq fun i ⟨h1, h2⟩ => hzero i (h0 i h1 h2)] at hpar
      have hpn := norm_eq_one_of_coords (hab p) hp
      have hqn := norm_eq_one_of_coords (hab q) hq
      have hneg : InMulO theta (-z q - z p) := by
        have := hpar.mul (eisenstein.neg_mem eisenstein.one_mem)
        convert this using 1; ring
      obtain ⟨ζ, hζ, hζq⟩ := eq_mul_cube_root_of_congr (eisenstein.neg_mem (hz q)) (hz p)
        (by rw [norm_neg]; exact hqn) hpn hneg
      have hp0 : z p ≠ 0 := fun h' => by rw [h', norm_zero] at hpn; exact zero_ne_one hpn
      refine ⟨p, q, hpq, ζ, hζ, ?_⟩
      rw [show z p • f p + z q • f q = z p • (f p - ζ • f q) by
        rw [show z q = -(ζ * z p) by linear_combination -hζq]; module]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hp0) _
    have hc'0 : Mc = 0 → c' = 0 := fun h => by
      have : ‖c'‖ ^ 2 = 0 := by rw [norm_sq_eq_of_coords hc12]; exact_mod_cast h
      simpa using this
    have h3O : ∀ {u : ℂ}, u ∈ eisenstein → InMulO theta (3 * u) := fun hu =>
      InMulO.of_three ⟨_, hu, rfl⟩
    by_cases hMc0 : Mc = 0
    · left
      rw [hc'0 hMc0, mul_zero, zero_smul, add_zero]
      exact hpair (by rw [hMc0] at hint'; linarith) (by simpa [hc'0 hMc0] using hP')
    have hMc1 : 1 ≤ Mc := by omega
    have hsumM : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hMnn i
    have hn4 : 4 ≤ n := by
      by_contra h
      have : (n : ℤ) ≤ 3 := by omega
      nlinarith
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with h4 | h5 | h6
    · -- `n = 4` is impossible: `4 c' ∈ θ ℤ[ω]` would force `c' ∈ θ ℤ[ω]`.
      exfalso
      rw [h4] at hint'; push_cast at hint'
      have hMc : Mc = 1 := by nlinarith
      have hM0 : ∑ i, M i = 0 := by nlinarith
      have hall : ∀ i, z i = 0 := fun i => hzero i
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hMnn j).mp hM0 i (Finset.mem_univ i))
      simp only [hall, Finset.sum_const_zero, zero_sub, h4] at hP'
      have : (3 : ℤ) ∣ (-4 * c1) + (-4 * c2) := (inMulO_theta_iff _ _).mp
        (by convert hP' using 1; rw [hc12]; push_cast; ring)
      have h3 : (3 : ℤ) ∣ c1 + c2 := by omega
      obtain ⟨k, hk⟩ := h3
      have : Mc = 3 * (3 * k ^ 2 - c1 * c2) := by
        simp only [Mc]; rw [norm_mod_three, hk]; ring
      omega
    · -- `n = 5`: the root is `- ζ c' (f a - ζ⁻¹ θ w)`.
      right; right
      refine ⟨h5, ?_⟩
      rw [h5] at hint'; push_cast at hint'
      have hMc : Mc = 1 := by
        have : Mc ≤ 2 := by nlinarith
        have : Mc ≠ 2 := norm_ne_two c1 c2
        omega
      rw [hMc] at hint'
      obtain ⟨a₀, ha₀, h0⟩ := exists_single_of_sum_eq_one hMnn (by linarith)
      have hsumz : ∑ i, z i = z a₀ := Fintype.sum_eq_single a₀ fun i hi => hzero i (h0 i hi)
      rw [Fintype.sum_eq_single a₀ fun i hi => by rw [hzero i (h0 i hi), zero_smul]]
      have hpar : InMulO theta (-z a₀ - c') := by
        rw [hsumz, h5] at hP'
        have := (hP'.sub (h3O (u := -2 * c') (eisenstein.mul_mem (eisenstein.neg_mem
          (int_mem_eisenstein 2)) hc'))).mul (eisenstein.neg_mem eisenstein.one_mem)
        convert this using 1; push_cast; ring
      have hc'n := norm_eq_one_of_coords hc12 hMc
      have hzn := norm_eq_one_of_coords (hab a₀) ha₀
      obtain ⟨ζ, hζ, hζz⟩ := eq_mul_cube_root_of_congr (eisenstein.neg_mem (hz a₀)) hc'
        (by rw [norm_neg]; exact hzn) hc'n hpar
      have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
      have hc'0' : c' ≠ 0 := fun h' => by rw [h', norm_zero] at hc'n; exact zero_ne_one hc'n
      refine ⟨a₀, ζ⁻¹, by rw [inv_pow, hζ, inv_one], ?_⟩
      rw [show z a₀ • f a₀ + (theta * c') • w = (-(ζ * c')) • (f a₀ - ζ⁻¹ • (theta • w)) by
        rw [show z a₀ = -(ζ * c') by linear_combination -hζz, smul_sub, smul_smul, smul_smul,
          show -(ζ * c') * ζ⁻¹ = -c' by field_simp]; module]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (neg_ne_zero.mpr
        (mul_ne_zero hζ0 hc'0'))) _
    · -- `n = 6`: `w = 0` and the root is a root of `D_6^{(3)}`.
      left
      rw [hw0 h6, smul_zero, add_zero]
      refine hpair (by rw [h6] at hint'; push_cast at hint'; linarith) ?_
      rw [h6] at hP'
      have := hP'.add (h3O (u := 2 * c') (eisenstein.mul_mem (int_mem_eisenstein 2) hc'))
      convert this using 1; push_cast; ring
  · -- `c ∉ θ ℤ[ω]`: all coordinates are units.
    right; left
    have hN3 : ∀ i, ¬ (3 : ℤ) ∣ A i + B i := fun i h => hct (by have := hcong i; omega)
    have hN1 : ∀ i, 1 ≤ N i := fun i => by
      have h0 := hNnn i
      by_contra h
      have : N i = 0 := by omega
      apply hN3 i
      have := norm_mod_three (A i) (B i)
      have hsq : (A i + B i) ^ 2 = 3 * (A i * B i) := by simp only [N] at *; linarith
      have : (3 : ℤ) ∣ (A i + B i) ^ 2 := ⟨A i * B i, hsq⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    have hNc1 : 1 ≤ Nc := by
      by_contra h
      have : Nc = 0 := by omega
      apply hct
      have hsq : (C1 + C2) ^ 2 = 3 * (C1 * C2) := by
        have := norm_mod_three C1 C2; simp only [Nc] at *; linarith
      exact Int.prime_three.dvd_of_dvd_pow (⟨C1 * C2, hsq⟩ : (3 : ℤ) ∣ (C1 + C2) ^ 2)
    have hsumN : ∑ i, N i ≤ n := by
      have : Nc * (6 - n) ≥ 6 - n := by nlinarith
      linarith
    have hall1 : ∀ i, N i = 1 := by
      have hs : ∑ i, (N i - 1) = 0 := by
        apply le_antisymm
        · rw [Finset.sum_sub_distrib]; simp; linarith
        · exact Finset.sum_nonneg fun i _ => by linarith [hN1 i]
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by linarith [hN1 j]).mp hs i
        (Finset.mem_univ i)
      linarith
    obtain ⟨q⟩ := hn0
    set c₀ := y q with hc₀def
    have hc₀n : ‖c₀‖ = 1 := norm_eq_one_of_coords (hAB q) (hall1 q)
    have hc₀ : c₀ ∈ eisenstein := hy q
    have hc₀0 : c₀ ≠ 0 := fun h => by rw [h, norm_zero] at hc₀n; exact zero_ne_one hc₀n
    have hc₀c : starRingEnd ℂ c₀ * c₀ = 1 := by rw [Complex.conj_mul', hc₀n]; simp
    have hyζ : ∀ i, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y i = ζ * c₀ := fun i =>
      eq_mul_cube_root_of_congr (hy i) hc₀ (norm_eq_one_of_coords (hAB i) (hall1 i)) hc₀n
        (by convert (hyc i).sub (hyc q) using 1; ring)
    choose ζ hζ hyζ' using hyζ
    have hsumy : ∑ i, y i = c₀ * ∑ i, ζ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hyζ' i]; ring
    have hcoset : ∑ i, (theta⁻¹ * y i) • f i = c₀ • ∑ i, (theta⁻¹ * ζ i) • f i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by
        rw [hyζ' i, smul_smul]; ring_nf
    by_cases h6 : n = 6
    · refine ⟨ζ, hζ, ?_, ?_⟩
      · obtain ⟨t, ht, hct'⟩ : InMulO theta (c - c₀) := by
          have := (hyc q).mul (eisenstein.neg_mem eisenstein.one_mem)
          convert this using 1; ring
        have h6' := hP
        rw [hsumy, show c = c₀ + theta * t by linear_combination hct'] at h6'
        have hcard6 : (Fintype.card ι : ℂ) = 6 := by exact_mod_cast h6
        have h3 : InMulO 3 (c₀ * (∑ i, ζ i - Fintype.card ι)) := by
          have := h6'.add (⟨2 * theta * t, eisenstein.mul_mem (eisenstein.mul_mem
            (int_mem_eisenstein 2) theta_mem_eisenstein) ht, by rw [hcard6]; ring⟩ :
              InMulO 3 (Fintype.card ι * (theta * t)))
          convert this using 1; ring
        have := h3.mul (conj_mem_eisenstein c₀ hc₀)
        rw [← mul_assoc, hc₀c, one_mul] at this
        exact prod_eq_one_of_sum_congr hζ this
      · rw [hcoset, hw0 h6, smul_zero, add_zero, dOmegaCoset, add_zero]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc₀0) _
    · have hNc : Nc = 1 := by
        have : ((6 : ℤ) - n) * (Nc - 1) = 0 := by
          have : ∑ i, N i = n := by
            rw [Finset.sum_congr rfl fun i _ => hall1 i]; simp; rfl
          linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by omega : n = 6) h6
        · linarith
      obtain ⟨ζc, hζc, hcζ⟩ := eq_mul_cube_root_of_congr hc hc₀
        (norm_eq_one_of_coords hC hNc) hc₀n
        (by convert (hyc q).mul (eisenstein.neg_mem eisenstein.one_mem) using 1; ring)
      have hζc0 : ζc ≠ 0 := by rintro rfl; norm_num at hζc
      refine ⟨fun i => ζ i * ζc ^ 2, fun i => by rw [mul_pow, hζ i, ← pow_mul,
        show 2 * 3 = 3 * 2 by rfl, pow_mul, hζc, one_pow, one_mul], ?_, ?_⟩
      · have h3 : InMulO 3 ((ζc * c₀) * (∑ i, ζ i * ζc ^ 2 - Fintype.card ι)) := by
          convert hP using 1
          rw [hsumy, hcζ, mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by
              rw [show ζc * c₀ * (ζ i * ζc ^ 2) = c₀ * ζ i * ζc ^ 3 by ring, hζc]; ring
          · ring
        have hu : starRingEnd ℂ (ζc * c₀) * (ζc * c₀) = 1 := by
          rw [Complex.conj_mul', norm_mul, hc₀n, norm_eq_one_of_pow (by norm_num) hζc]; simp
        have := h3.mul (conj_mem_eisenstein _ (eisenstein.mul_mem (by
          rw [hcζ] at hc
          exact (show ζc ∈ eisenstein by
            have := eisenstein.mul_mem hc (conj_mem_eisenstein c₀ hc₀)
            rwa [mul_assoc, mul_comm c₀, hc₀c, mul_one] at this)) hc₀))
        rw [← mul_assoc, hu, one_mul] at this
        exact prod_eq_one_of_sum_congr (fun i => by rw [mul_pow, hζ i, ← pow_mul,
          show 2 * 3 = 3 * 2 by rfl, pow_mul, hζc, one_pow, one_mul]) this
      · rw [hcoset, hcζ, dOmegaCoset, show c₀ • ∑ i, (theta⁻¹ * ζ i) • f i + (ζc * c₀) • w =
          (ζc * c₀) • (∑ i, (theta⁻¹ * (ζ i * ζc ^ 2)) • f i + w) by
          rw [smul_add, Finset.smul_sum, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul]; congr 1
          rw [show ζc * c₀ * (theta⁻¹ * (ζ i * ζc ^ 2)) = c₀ * (theta⁻¹ * ζ i) * ζc ^ 3 by ring,
            hζc, mul_one]]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero hζc0 hc₀0)) _

end Lattice

section Generation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} {w : V}

omit [FiniteDimensional ℂ V] in
theorem inner_f_dOmegaCoset (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0) (a : ι)
    (ζ : ι → ℂ) : inner ℂ (f a) (dOmegaCoset f w ζ) = theta⁻¹ * ζ a := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  simp only [dOmegaCoset, inner_add_right, inner_sum, inner_smul_right, hee, hfw, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]

/-- All roots `θ⁻¹ ∑ ζ i f i + w` with `∏ ζ i = 1` are generated by `D_n^{(3)}` and `h`. -/
theorem dOmegaCoset_mem (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    {N : Set (Submodule ℂ V)} (hN : IsStarClosed N) (hDN : dLines f 3 ⊆ N)
    (hh : ℂ ∙ dOmegaCoset f w (fun _ => 1) ∈ N) (ζ : ι → ℂ) (hζ : ∀ i, ζ i ^ 3 = 1)
    (hprod : ∏ i, ζ i = 1) : ℂ ∙ dOmegaCoset f w ζ ∈ N := by
  have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hf i j
  induction hk : (Finset.univ.filter fun i => ζ i ≠ 1).card using Nat.strong_induction_on
    generalizing ζ with
  | _ k ih =>
  by_cases hall : ∀ i, ζ i = 1
  · rw [show ζ = fun _ => 1 from funext hall]; exact hh
  push_neg at hall
  obtain ⟨a, ha⟩ := hall
  -- A second index with `ζ b ≠ 1`, since the product is `1`.
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ ζ b ≠ 1 := by
    by_contra! h
    have : ∏ i, ζ i = ζ a := Fintype.prod_eq_single a fun i hi => h i hi
    rw [this] at hprod; exact ha hprod
  have hη : ζ b ^ 3 = 1 := hζ b
  have hηn : starRingEnd ℂ (ζ b) * ζ b = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
  have hb0 : ζ b ≠ 0 := by rintro h; rw [h] at hη; norm_num at hη
  set ζ' : ι → ℂ := Function.update (Function.update ζ a 1) b (ζ a * ζ b)
  have hζ'a : ζ' a = 1 := by simp [ζ', Function.update_of_ne (Ne.symm hba)]
  have hζ'b : ζ' b = ζ a * ζ b := by simp [ζ']
  have hζ'i : ∀ i, i ≠ a → i ≠ b → ζ' i = ζ i := fun i hia hib => by
    simp [ζ', Function.update_of_ne hib, Function.update_of_ne hia]
  have hζ'3 : ∀ i, ζ' i ^ 3 = 1 := fun i => by
    by_cases hia : i = a
    · subst hia; rw [hζ'a]; ring
    by_cases hib : i = b
    · subst hib; rw [hζ'b, mul_pow, hζ, hζ, one_mul]
    · rw [hζ'i i hia hib]; exact hζ i
  have hprod' : ∏ i, ζ' i = 1 := by
    have hab' : a ∈ Finset.univ \ {b} := by simp [Ne.symm hba]
    rw [← hprod]
    simp only [ζ']
    rw [Finset.prod_update_of_mem (Finset.mem_univ b), Finset.prod_update_of_mem hab', one_mul,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ b) ζ,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hab' ζ]
    ring
  have hcard : (Finset.univ.filter fun i => ζ' i ≠ 1).card < k := by
    rw [← hk]
    apply Finset.card_lt_card
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hia : i = a
      · exact hia ▸ ha
      by_cases hib : i = b
      · exact hib ▸ hb
      · rwa [hζ'i i hia hib] at hi
    · have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      simp [hζ'a] at this
  have hv := ih _ hcard ζ' hζ'3 hprod' rfl
  -- The reflection in `f a - ζ b f b` maps the root of `ζ'` to the root of `ζ`.
  have hr : inner ℂ (f a - ζ b • f b) (f a - ζ b • f b) = (2 : ℂ) :=
    inner_self_sub_smul hf (Ne.symm hba) hηn
  have := span_reflect_mem hN hr (hDN (mem_dLines_of_pow (Ne.symm hba) hη)) hv
  convert this using 3
  rw [inner_sub_left, inner_smul_left, inner_f_dOmegaCoset hf hfw,
    inner_f_dOmegaCoset hf hfw, hζ'a, hζ'b]
  simp only [dOmegaCoset]
  rw [show f a - ζ b • f b = ∑ i, ((if i = a then 1 else 0) - (if i = b then ζ b else 0) : ℂ) •
    f i by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
  rw [Finset.smul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  by_cases hia : i = a
  · subst hia; simp [hba, Ne.symm hba, hζ'a]
    rw [show starRingEnd ℂ (ζ b) * (theta⁻¹ * (ζ i * ζ b)) =
      (starRingEnd ℂ (ζ b) * ζ b) * theta⁻¹ * ζ i by ring, hηn]; ring
  by_cases hib : i = b
  · subst hib; simp [hia, hζ'b]
    rw [show starRingEnd ℂ (ζ i) * (theta⁻¹ * (ζ a * ζ i)) =
      (starRingEnd ℂ (ζ i) * ζ i) * theta⁻¹ * ζ a by ring, hηn]; ring
  · simp [hia, hib, hζ'i i hia hib]

/-- [LT, proof of Theorem 7.22] The roots of `dOmegaLattice` are generated by `D_n^{(3)}` and
`h`. -/
theorem latticeLines_dOmegaLattice_subset (hf : Orthonormal ℂ f)
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ))
    (hn6 : Fintype.card ι ≤ 6) (hn2 : 2 ≤ Fintype.card ι) {N : Set (Submodule ℂ V)}
    (hN : IsStarClosed N) (hDN : dLines f 3 ⊆ N) (hhN : ℂ ∙ dOmegaCoset f w (fun _ => 1) ∈ N) :
    latticeLines (dOmegaLattice f w) ⊆ N := by
  have hcoset := dOmegaCoset_mem hf hfw hN hDN hhN
  have hω := omega_sq
  have hω3 := omega_cube
  have hcube : ∀ {z : ℂ}, z ^ 3 = 1 → starRingEnd ℂ z * z = 1 := fun hz => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hz]; simp
  rintro _ ⟨r, hr, rfl⟩
  show ℂ ∙ r ∈ N
  rcases dOmega_root_lines hf hfw hw hn6 hn2 hr with hD | ⟨ζ, hζ, hprod, hrζ⟩ |
    ⟨h5, a, η, hη, hra⟩
  · exact hDN hD
  · rw [hrζ]; exact hcoset ζ hζ hprod
  · -- `n = 5`: reflect a coset root in another one with inner product `ω²`.
    rw [hra]
    obtain ⟨b, hba⟩ : ∃ b, b ≠ a := by
      by_contra! h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun i j => (h i).trans (h j).symm
      omega
    set za := omega * η ^ 2
    have hza : za ^ 3 = 1 := by
      simp only [za]; rw [mul_pow, hω3, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hη,
        one_pow, one_mul]
    set ζ : ι → ℂ := fun i => if i = a then za else if i = b then za ^ 2 else 1
    have hζ3 : ∀ i, ζ i ^ 3 = 1 := fun i => by
      simp only [ζ]; split_ifs
      · exact hza
      · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hza, one_pow]
      · ring
    have hζprod : ∏ i, ζ i = 1 := by
      rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (show b ∈ ({a} : Finset ι)ᶜ by simp [hba])]
      rw [Finset.prod_eq_one fun i hi => by
        simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton] at hi
        simp [ζ, hi.1, hi.2]]
      simp only [ζ, if_pos rfl, if_neg hba, ite_true, mul_one]
      rw [← pow_succ', hza]
    set ζ'' : ι → ℂ := fun i => if i = a then omega * ζ i else omega ^ 2 * ζ i
    have hζ''3 : ∀ i, ζ'' i ^ 3 = 1 := fun i => by
      simp only [ζ'']; split_ifs
      · rw [mul_pow, hω3, hζ3, one_mul]
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, hζ3, one_mul]
    have hζ''prod : ∏ i, ζ'' i = 1 := by
      rw [Fintype.prod_eq_mul_prod_compl a]
      simp only [ζ'', if_pos rfl]
      rw [Finset.prod_congr rfl fun i hi => if_neg (by simpa using hi), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_compl, Finset.card_singleton, h5]
      rw [show omega * ζ a * ((omega ^ 2) ^ (5 - 1) * ∏ i ∈ {a}ᶜ, ζ i) =
        omega ^ 9 * (ζ a * ∏ i ∈ {a}ᶜ, ζ i) by ring, ← Fintype.prod_eq_mul_prod_compl a,
        hζprod, show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hω3, one_pow, one_mul]
    have hval : inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w ζ'') = omega ^ 2 := by
      rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw, h5]
      rw [Fintype.sum_eq_add_sum_compl a]
      simp only [ζ'', if_pos rfl]
      rw [Finset.sum_congr rfl fun i hi => by rw [if_neg (by simpa using hi),
        show starRingEnd ℂ (ζ i) * (omega ^ 2 * ζ i) = omega ^ 2 * (starRingEnd ℂ (ζ i) * ζ i)
          by ring, hcube (hζ3 i)]]
      rw [show starRingEnd ℂ (ζ a) * (omega * ζ a) = omega * (starRingEnd ℂ (ζ a) * ζ a) by ring,
        hcube (hζ3 a), Finset.sum_const, Finset.card_compl, Finset.card_singleton, h5]
      push_cast
      linear_combination (1 / 3 : ℂ) * hω
    have hv2 : inner ℂ (dOmegaCoset f w ζ) (dOmegaCoset f w ζ) = (2 : ℂ) := by
      rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw, h5]
      simp only [hcube (hζ3 _), Finset.sum_const, Finset.card_univ, h5, nsmul_eq_mul]
      push_cast; ring
    have := span_reflect_mem hN hv2 (hcoset ζ hζ3 hζprod) (hcoset ζ'' hζ''3 hζ''prod)
    rw [hval] at this
    have hza0 : za ≠ 0 := by rintro h; rw [h] at hza; norm_num at hza
    have hζa : ζ a = za := by simp [ζ]
    have hθ : omega - omega ^ 2 = theta := by simp only [theta]; linear_combination -hω
    have h1 : theta⁻¹ * (omega * za) - omega ^ 2 * (theta⁻¹ * za) = za := by
      rw [show theta⁻¹ * (omega * za) - omega ^ 2 * (theta⁻¹ * za) =
        theta⁻¹ * (omega - omega ^ 2) * za by ring, hθ, inv_mul_cancel₀ theta_ne_zero, one_mul]
    have h2 : (1 - omega ^ 2) = -(za * η * theta) := by
      simp only [za, theta]; linear_combination hω + (omega * (1 + 2 * omega)) * hη
    rw [show dOmegaCoset f w ζ'' - omega ^ 2 • dOmegaCoset f w ζ =
      za • (f a - η • (theta • w)) by
      simp only [dOmegaCoset]
      rw [show (∑ i, (theta⁻¹ * ζ'' i) • f i + w) - omega ^ 2 • (∑ i, (theta⁻¹ * ζ i) • f i + w)
        = ∑ i, (theta⁻¹ * ζ'' i - omega ^ 2 * (theta⁻¹ * ζ i)) • f i + (1 - omega ^ 2) • w by
        simp only [sub_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul,
          one_smul]; abel]
      rw [Fintype.sum_eq_single a fun i hi => by
        simp only [ζ'', if_neg hi]
        rw [show theta⁻¹ * (omega ^ 2 * ζ i) - omega ^ 2 * (theta⁻¹ * ζ i) = 0 by ring,
          zero_smul]]
      simp only [ζ'', if_pos rfl, hζa]
      linear_combination (norm := module) h1 • f a + h2 • w] at this
    rwa [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hza0)] at this

/-- `D_n^{(3)}` and `h = θ⁻¹ ∑ f i + w` are lines of `dOmegaLattice`. -/
theorem seeds_subset_latticeLines_dOmegaLattice (hf : Orthonormal ℂ f)
    (hfw : ∀ i, inner ℂ (f i) w = 0) (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ)) :
    dLines f 3 ∪ {ℂ ∙ dOmegaCoset f w (fun _ => 1)} ⊆ latticeLines (dOmegaLattice f w) := by
  have hω := omega_sq
  rintro _ (⟨a, b, hab, η, hη, rfl⟩ | rfl)
  · have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
    have hηO : η ∈ eisenstein := by
      rcases cube_root_cases hη with rfl | rfl | rfl
      · exact eisenstein.one_mem
      · exact omega_mem_eisenstein
      · rw [sq]; exact eisenstein.mul_mem omega_mem_eisenstein omega_mem_eisenstein
    have hc : ∃ c ∈ eisenstein, 1 - η = theta * c := by
      rcases cube_root_cases hη with rfl | rfl | rfl
      · exact ⟨0, eisenstein.zero_mem, by ring⟩
      · have h2 : omega ^ 2 ∈ eisenstein := by
          rw [sq]; exact eisenstein.mul_mem omega_mem_eisenstein omega_mem_eisenstein
        refine ⟨omega ^ 2, h2, ?_⟩
        simp only [theta]; linear_combination (1 - 2 * omega) * hω
      · refine ⟨-omega, eisenstein.neg_mem omega_mem_eisenstein, ?_⟩
        simp only [theta]; linear_combination hω
    obtain ⟨c, hcO, hcη⟩ := hc
    refine ⟨f a - η • f b, ⟨⟨f a - η • f b, ⟨Pi.single a 1 + Pi.single b (-η), fun k => ?_,
      ⟨c, hcO, ?_⟩, ?_⟩, 0, eisenstein.zero_mem, by simp⟩,
      inner_self_sub_smul hf hab hηn⟩, rfl⟩
    · refine eisenstein.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs
      exacts [eisenstein.one_mem, eisenstein.zero_mem, eisenstein.neg_mem hηO,
        eisenstein.zero_mem]
    · simp [Finset.sum_add_distrib, Finset.sum_pi_single']; linear_combination hcη
    · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, sub_eq_add_neg]
  · refine ⟨_, ⟨⟨0, ⟨0, fun _ => eisenstein.zero_mem, ⟨0, eisenstein.zero_mem, by simp⟩,
      by simp⟩, 1, eisenstein.one_mem, by simp⟩, ?_⟩, rfl⟩
    rw [inner_dOmegaCoset_dOmegaCoset hf hfw, hw]
    simp only [map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring

/-- [LT, proof of Theorem 7.22] If `L` is the star-closure of `D_n^{(3)}` and
`h = θ⁻¹ ∑ f i + w`, then `L` is the line system of `dOmegaLattice`. -/
theorem eq_latticeLines_dOmegaLattice (hf : Orthonormal ℂ f) (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hw : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ)) (hn6 : Fintype.card ι ≤ 6)
    (hn2 : 2 ≤ Fintype.card ι) {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L)
    (hL : L = starClosure L (dLines f 3 ∪ {ℂ ∙ dOmegaCoset f w (fun _ => 1)})) :
    L = latticeLines (dOmegaLattice f w) := by
  have hΛ := isIntegralLattice_dOmegaLattice hf hfw hw
  have hseeds := seeds_subset_latticeLines_dOmegaLattice hf hfw hw
  refine eq_of_eq_starClosure hL hLs (isStarClosed_latticeLines hΛ) hseeds ?_
  exact latticeLines_dOmegaLattice_subset hf hfw hw hn6 hn2 isStarClosed_starClosure
    (fun ℓ hℓ => subset_starClosure (Or.inl hℓ)) (subset_starClosure (Or.inr rfl))

end Generation

section Theorem722

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V}

/-- If `Re (ζ̄ u) = 0` for the three cube roots of unity `ζ`, then `u = 0`. -/
theorem eq_zero_of_re_cube_roots {u : ℂ} (h1 : u.re = 0) (hω : (starRingEnd ℂ omega * u).re = 0) :
    u = 0 := by
  have : (starRingEnd ℂ omega * u).re = -(1 / 2) * u.re + (√3 / 2) * u.im := by
    simp [omega, Complex.mul_re]; ring
  rw [this, h1] at hω
  have h3 : (0 : ℝ) < √3 := by positivity
  have : u.im = 0 := by nlinarith
  exact Complex.ext h1 this

/-- [LT, proof of Theorem 7.22] In a `3`-system containing `D_n^{(3)}(f)`, the coordinates of a
root `x ∉ D_n^{(3)}(f)` with all coordinates nonzero are `ζ h a` with cube roots of unity
`ζ h` and `|a|² = 1/3`. -/
theorem coords_of_dThree (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j) {L : Set (Submodule ℂ V)}
    (hL : IsKSystem 3 L) (hDL : dLines f 3 ⊆ L) {x : V} (hx : inner ℂ x x = (2 : ℂ))
    (hxL : ℂ ∙ x ∈ L) (hxD : (ℂ ∙ x) ∉ dLines f 3) (h0 : ∀ h, inner ℂ (f h) x ≠ 0) :
    ∃ a : ℂ, ‖a‖ ^ 2 = 1 / 3 ∧ ∀ h, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ inner ℂ (f h) x = ζ * a := by
  set α := fun h => inner ℂ (f h) x
  have hω := omega_sq
  have hω3 := omega_cube
  -- For `h ≠ j` and `η³ = 1`: `|α h - η̄ α j|² ∈ {0, 1}`.
  have hval : ∀ {h j : ι}, h ≠ j → ∀ {η : ℂ}, η ^ 3 = 1 →
      ‖α h - starRingEnd ℂ η * α j‖ ^ 2 = 0 ∨ ‖α h - starRingEnd ℂ η * α j‖ ^ 2 = 1 := by
    intro h j hhj η hη
    have hηn : starRingEnd ℂ η * η = 1 := by
      rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
    have hr := inner_self_sub_smul hf hhj hηn
    have hne : (ℂ ∙ (f h - η • f j)) ≠ ℂ ∙ x := fun he => hxD (he ▸ mem_dLines_of_pow hhj hη)
    have := norm_inner_sq_of_isKSystem (by norm_num) hL hr hx (hDL (mem_dLines_of_pow hhj hη))
      hxL hne
    rw [inner_sub_smul_left hf hhj] at this
    rcases this with h' | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact Or.inl h'
    · exact Or.inr h'
    · omega
    · omega
  -- Every coordinate is a cube root of unity times a fixed one.
  obtain ⟨h₁, j₁, hhj₁⟩ := hn
  have hrel : ∀ j, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ α j = ζ * α h₁ := by
    intro j
    by_cases hj : j = h₁
    · exact ⟨1, by norm_num, by rw [hj, one_mul]⟩
    by_contra! hcon
    -- All three values are `1`.
    have hone : ∀ η : ℂ, η ^ 3 = 1 → ‖α h₁ - starRingEnd ℂ η * α j‖ ^ 2 = 1 := fun η hη => by
      rcases hval (Ne.symm hj) hη with h' | h'
      · exfalso
        have : α h₁ = starRingEnd ℂ η * α j := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        have hηn : η * starRingEnd ℂ η = 1 := by
          rw [mul_comm, Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hη]; simp
        apply hcon η hη
        rw [this, ← mul_assoc, hηn, one_mul]
      · exact h'
    obtain ⟨n1, n2⟩ := norm_sub_add_sq (α h₁) (α j)
    have e1 := hone 1 (by norm_num)
    have eω := hone omega hω3
    have eω2 := hone (omega ^ 2) (by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3,
      one_pow])
    -- `Re (α h₁ ᾱ j) = Re (α h₁ ω ᾱ j) = 0` by comparing the three values.
    have hsq : ∀ η : ℂ, η ^ 3 = 1 → ‖α h₁ - starRingEnd ℂ η * α j‖ ^ 2 =
        ‖α h₁‖ ^ 2 + ‖α j‖ ^ 2 - 2 * (α h₁ * starRingEnd ℂ (starRingEnd ℂ η * α j)).re := by
      intro η hη
      have := (norm_sub_add_sq (α h₁) (starRingEnd ℂ η * α j)).1
      rw [norm_mul, RCLike.norm_conj, norm_eq_one_of_pow (by norm_num) hη, one_mul] at this
      exact this
    have hω2 : (omega ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow]
    rw [hsq 1 (by norm_num)] at e1
    rw [hsq omega hω3] at eω
    rw [hsq (omega ^ 2) hω2] at eω2
    set u := α h₁ * starRingEnd ℂ (α j)
    have r1 : (α h₁ * starRingEnd ℂ (starRingEnd ℂ 1 * α j)).re = u.re := by simp [u]
    have rω : (α h₁ * starRingEnd ℂ (starRingEnd ℂ omega * α j)).re = (omega * u).re := by
      simp only [map_mul, Complex.conj_conj, u]; ring_nf
    have rω2 : (α h₁ * starRingEnd ℂ (starRingEnd ℂ (omega ^ 2) * α j)).re =
        (omega ^ 2 * u).re := by
      simp only [map_mul, map_pow, Complex.conj_conj, u]; ring_nf
    rw [r1] at e1; rw [rω] at eω; rw [rω2] at eω2
    have hsum3 : u.re + (omega * u).re + (omega ^ 2 * u).re = 0 := by
      rw [← Complex.add_re, ← Complex.add_re,
        show u + omega * u + omega ^ 2 * u = (1 + omega + omega ^ 2) * u by ring,
        show (1 : ℂ) + omega + omega ^ 2 = 0 by linear_combination hω]
      simp
    have hu1 : u.re = 0 := by linarith
    have hu2 : (starRingEnd ℂ omega * u).re = 0 := by
      rw [conj_omega, show -1 - omega = omega ^ 2 by linear_combination -hω]; linarith
    have hu0 := eq_zero_of_re_cube_roots hu1 hu2
    rcases mul_eq_zero.mp hu0 with h' | h'
    · exact h0 h₁ h'
    · exact h0 j (by simpa using h')
  -- `|α h₁|² = 1/3`.
  obtain ⟨j, hj⟩ : ∃ j, j ≠ h₁ := ⟨j₁, Ne.symm hhj₁⟩
  obtain ⟨ζ, hζ, hjζ⟩ := hrel j
  have hζn : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) hζ]; simp
  have hη : (ζ * omega) ^ 3 = 1 := by rw [mul_pow, hζ, hω3, one_mul]
  have hv := hval (Ne.symm hj) hη
  rw [hjζ, map_mul, show α h₁ - starRingEnd ℂ ζ * starRingEnd ℂ omega * (ζ * α h₁) =
    (1 - starRingEnd ℂ omega * (starRingEnd ℂ ζ * ζ)) * α h₁ by ring, hζn, mul_one, conj_omega,
    norm_mul, mul_pow] at hv
  have h3 : ‖(1 : ℂ) - (-1 - omega)‖ ^ 2 = 3 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [omega]; ring_nf
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [h3] at hv
  have hne : ‖α h₁‖ ^ 2 ≠ 0 := by
    have := norm_ne_zero_iff.mpr (h0 h₁); positivity
  refine ⟨α h₁, ?_, fun h => ?_⟩
  · rcases hv with h' | h'
    · exfalso; exact hne (by linarith)
    · linarith
  · obtain ⟨ζ', hζ', h'⟩ := hrel h
    exact ⟨ζ', hζ', h'⟩

/-- [LT, proof of Theorem 7.22] Normalization: with coordinates `ζ h a`, `|a|² = 1/3`, the
star-closure of `D_n^{(3)}(f)` and `x` is the line system of `dOmegaLattice` for the family
`ζ h f h` and a vector `w` with `|w|² = (6 - n)/3`; in particular `n ≤ 6`. -/
theorem eq_latticeLines_dOmega_of_coords (hf : Orthonormal ℂ f) (hn2 : 2 ≤ Fintype.card ι)
    {L : Set (Submodule ℂ V)} (hLs : IsStarClosed L) {x : V} (hx : inner ℂ x x = (2 : ℂ))
    (hL : L = starClosure L (dLines f 3 ∪ {ℂ ∙ x})) {a : ℂ} (ha : ‖a‖ ^ 2 = 1 / 3)
    {ζ : ι → ℂ} (hζ : ∀ h, ζ h ^ 3 = 1) (hα : ∀ h, inner ℂ (f h) x = ζ h * a) :
    Fintype.card ι ≤ 6 ∧ ∃ w : V, (∀ i, inner ℂ (ζ i • f i) w = 0) ∧
      inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ) ∧
      L = latticeLines (dOmegaLattice (fun i => ζ i • f i) w) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hζn : ∀ i, starRingEnd ℂ (ζ i) * ζ i = 1 := fun i => by
    rw [Complex.conj_mul', norm_eq_one_of_pow (by norm_num) (hζ i)]; simp
  set f' := fun i => ζ i • f i
  have hf' : Orthonormal ℂ f' := orthonormal_smul_family hf hζn
  have hD : dLines f' 3 = dLines f 3 := dLines_smul_eq (by norm_num) hζ
  set x' := (theta * a)⁻¹ • x
  have hcoord : ∀ i, inner ℂ (f' i) x' = theta⁻¹ := fun i => by
    simp only [f', x', inner_smul_left, inner_smul_right, hα]
    rw [show (theta * a)⁻¹ * (starRingEnd ℂ (ζ i) * (ζ i * a)) =
      (starRingEnd ℂ (ζ i) * ζ i) * (a * (theta * a)⁻¹) by ring, hζn, one_mul]
    field_simp
  have hta : ‖(theta * a)⁻¹‖ = 1 := by
    rw [norm_inv, norm_mul]
    have h1 : ‖theta‖ ^ 2 = 3 := by
      have := theta_mul_conj; rw [Complex.conj_mul'] at this; exact_mod_cast this
    have : (‖theta‖ * ‖a‖) ^ 2 = 1 := by rw [mul_pow, h1, ha]; norm_num
    have hpos : 0 ≤ ‖theta‖ * ‖a‖ := by positivity
    have : ‖theta‖ * ‖a‖ = 1 := by nlinarith
    rw [this, inv_one]
  have hx' : ‖x'‖ ^ 2 = 2 := by
    rw [norm_smul, mul_pow, hta, one_pow, one_mul, norm_sq_of_inner_self_eq_two hx]
  obtain ⟨horth, hnorm⟩ := norm_sq_eq_sum_add hf' x'
  set w := x' - ∑ j, inner ℂ (f' j) x' • f' j
  have hθ3 : ‖theta⁻¹‖ ^ 2 = 1 / 3 := by
    have h1 : ‖theta‖ ^ 2 = 3 := by
      have := theta_mul_conj; rw [Complex.conj_mul'] at this; exact_mod_cast this
    rw [norm_inv, inv_pow, h1]; norm_num
  have hsum : ∑ i, ‖inner ℂ (f' i) x'‖ ^ 2 = Fintype.card ι / 3 := by
    simp only [hcoord, hθ3]; simp; ring
  rw [hx', hsum] at hnorm
  have hw2 : ‖w‖ ^ 2 = (6 - Fintype.card ι) / 3 := by linarith
  have hcard : Fintype.card ι ≤ 6 := by
    have := sq_nonneg ‖w‖
    have : (Fintype.card ι : ℝ) ≤ 6 := by linarith
    exact_mod_cast this
  have hww : inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ) := by
    rw [show inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, hw2]
  refine ⟨hcard, w, horth, hww, ?_⟩
  have hxeq : x' = dOmegaCoset f' w (fun _ => 1) := by
    simp only [dOmegaCoset, w, hcoord, mul_one]; abel
  have hspan : (ℂ ∙ x) = ℂ ∙ dOmegaCoset f' w (fun _ => 1) := by
    rw [← hxeq]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero
      (mul_ne_zero theta_ne_zero ha0))) x).symm
  refine eq_latticeLines_dOmegaLattice hf' horth hww hcard hn2 hLs ?_
  rw [hD, ← hspan]; exact hL

/-- [LT, Theorem 7.22] Let `L` be an indecomposable `3`-system which is the star-closure of
`D_n^{(3)}(f)`, `n ≥ 2`, and a root `x ∉ D_n^{(3)}(f)`. Then `L` is `D_{n+1}^{(3)}(f, g)` for a
unit vector `g` orthogonal to `f`, or, after multiplying the `f h` by cube roots of unity, the
line system of `D_n^{(3)} + ℤ[ω] (θ⁻¹ ∑ f h + w)`, `|w|² = (6 - n)/3`, `n ≤ 6`: this is
`D_3^{(2)}`, `D_4^{(3)}`, `K_5`, `K_6`, `K_6` for `n = 2, …, 6`. -/
theorem dThree_extension (hf : Orthonormal ℂ f) (hn : ∃ h j : ι, h ≠ j)
    {L : Set (Submodule ℂ V)} (hL : IsKSystem 3 L) (hind : ¬ IsDecomposable L)
    (hDL : dLines f 3 ⊆ L) {x : V} (hx : inner ℂ x x = (2 : ℂ)) (hxL : ℂ ∙ x ∈ L)
    (hxD : (ℂ ∙ x) ∉ dLines f 3) (hLeq : L = starClosure L (dLines f 3 ∪ {ℂ ∙ x})) :
    (∃ g : V, ‖g‖ = 1 ∧ (∀ i, inner ℂ (f i) g = 0) ∧ L = dLines (extendFamily f g) 3) ∨
    (Fintype.card ι ≤ 6 ∧ ∃ ζ : ι → ℂ, (∀ i, ζ i ^ 3 = 1) ∧ ∃ w : V,
      (∀ i, inner ℂ (ζ i • f i) w = 0) ∧ inner ℂ w w = ((6 - Fintype.card ι : ℝ) / 3 : ℝ) ∧
      L = latticeLines (dOmegaLattice (fun i => ζ i • f i) w)) := by
  have hn2 : 2 ≤ Fintype.card ι := by
    obtain ⟨h, j, hhj⟩ := hn
    rw [← Finset.card_pair hhj]; exact Finset.card_le_univ _
  by_cases h0 : ∃ s, inner ℂ (f s) x = 0
  · obtain ⟨s, hs⟩ := h0
    exact Or.inl (eq_dLines_of_inner_eq_zero hf hn (Or.inr rfl) hL hDL hx hxL hxD hLeq hind hs)
  push_neg at h0
  obtain ⟨a, ha, hα⟩ := coords_of_dThree hf hn hL hDL hx hxL hxD h0
  choose ζ hζ hαζ using hα
  obtain ⟨hc, w, hw, hww, hLw⟩ :=
    eq_latticeLines_dOmega_of_coords hf hn2 hL.2.1 hx hLeq ha hζ hαζ
  exact Or.inr ⟨hc, ζ, hζ, w, hw, hww, hLw⟩

end Theorem722

end ComplexReflectionGroup
