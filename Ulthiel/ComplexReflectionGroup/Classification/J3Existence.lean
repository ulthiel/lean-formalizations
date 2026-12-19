/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.TernaryExistence

/-!
# The group `W(J₃^{(5)})`

The line system `J₃^{(5)}` [LT, §7.6.3] is realized by a lattice over `O = ℤ[τ, ω]`. With
`π = τ + ω`, `|π|² = 2`, the lattice consists of the vectors `π x + (π/2)(p h₁ + q h₃)` with
`x ∈ O³`, `p, q ∈ O`, `h₁ = (1, τ, τ⁻¹)` (twice a root of `H₃`) and `h₃ = (τ + ω, τ⁻¹ ω - 1, 0)`
(twice a root of `J₃^{(5)}` in [LT, §7.6.3]).

* Its roots, the vectors of norm `√2`, are finite in number: comparing the coefficients of `1`
  and `τ` in their norms bounds their coordinates.
* `W` is primitive: in an imprimitive group two roots at an angle with `|(a, b)|² ∉ {0, 1, 2, 4}`
  lie in one coordinate plane, and the roots `h₁'`, `π e₁`, `π e₂` are linearly independent.
* No unit vector is orthogonal or at `45°` to all lines, so the root lines of `W` are the lattice
  lines, and they form a `5`-system.
* By the classification of `5`-systems the lattice lines are a model `J₃^{(5)}`; transport by
  unitary maps gives every model in dimension `3`.

This is the existence of `W(J₃^{(5)})` in the classification of Shephard and Todd
(`spec_j3Lines`). [LT] give `J₃^{(5)}` by a list of roots; the lattice and the arguments are our
own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section TauEis

/-- The ring `ℤ[τ, ω] = ℤ[ω] + ℤ[ω] τ`. -/
noncomputable def tauEis : Subring ℂ where
  carrier := {z | ∃ α ∈ eisenstein, ∃ β ∈ eisenstein, z = α + β * tau}
  mul_mem' := by
    rintro _ _ ⟨α, hα, β, hβ, rfl⟩ ⟨γ, hγ, δ, hδ, rfl⟩
    refine ⟨α * γ + β * δ, eisenstein.add_mem (eisenstein.mul_mem hα hγ)
      (eisenstein.mul_mem hβ hδ), α * δ + β * γ + β * δ, eisenstein.add_mem (eisenstein.add_mem
        (eisenstein.mul_mem hα hδ) (eisenstein.mul_mem hβ hγ)) (eisenstein.mul_mem hβ hδ), ?_⟩
    linear_combination (β * δ) * tau_sq
  one_mem' := ⟨1, eisenstein.one_mem, 0, eisenstein.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, hα, β, hβ, rfl⟩ ⟨γ, hγ, δ, hδ, rfl⟩
    exact ⟨α + γ, eisenstein.add_mem hα hγ, β + δ, eisenstein.add_mem hβ hδ, by ring⟩
  zero_mem' := ⟨0, eisenstein.zero_mem, 0, eisenstein.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨α, hα, β, hβ, rfl⟩
    exact ⟨-α, eisenstein.neg_mem hα, -β, eisenstein.neg_mem hβ, by ring⟩

theorem mem_tauEis_of_eisenstein {z : ℂ} (hz : z ∈ eisenstein) : z ∈ tauEis :=
  ⟨z, hz, 0, eisenstein.zero_mem, by simp⟩

theorem tau_mem_tauEis : tau ∈ tauEis := ⟨0, eisenstein.zero_mem, 1, eisenstein.one_mem, by simp⟩

theorem omega_mem_tauEis : omega ∈ tauEis := mem_tauEis_of_eisenstein omega_mem_eisenstein

theorem int_mem_tauEis (n : ℤ) : (n : ℂ) ∈ tauEis :=
  mem_tauEis_of_eisenstein (int_mem_eisenstein n)

theorem conj_mem_tauEis : ∀ z ∈ tauEis, starRingEnd ℂ z ∈ tauEis := by
  rintro _ ⟨α, hα, β, hβ, rfl⟩
  exact ⟨_, conj_mem_eisenstein α hα, _, conj_mem_eisenstein β hβ, by simp [conj_tau]⟩

/-- The norm of `a + b ω`. -/
theorem normSq_eis (a b : ℤ) :
    starRingEnd ℂ (a + b * omega) * (a + b * omega) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  simp only [map_add, map_mul, map_intCast, conj_omega]; push_cast
  linear_combination (-(b : ℂ) ^ 2) * omega_sq

/-- The trace form of `a + b ω` and `c + d ω`. -/
theorem trace_eis (a b c d : ℤ) :
    starRingEnd ℂ (a + b * omega) * (c + d * omega) +
      starRingEnd ℂ (c + d * omega) * (a + b * omega)
      = ((2 * a * c - a * d - b * c + 2 * b * d : ℤ) : ℂ) := by
  simp only [map_add, map_mul, map_intCast, conj_omega]; push_cast
  linear_combination (-2 * (b : ℂ) * d) * omega_sq

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- **Finiteness.** A set of vectors of norm `√2` whose coordinates with respect to an orthonormal
family lie in `½ ℤ[τ, ω]` is finite: writing `2 c_i = α_i + β_i τ`, the norm equation
`∑ |α_i + β_i τ|² = 8` gives `∑ (|α_i|² + |β_i|²) = 8` by comparing the coefficients of `1` and
`τ`, which bounds the integer coordinates of `α_i` and `β_i`. -/
theorem finite_of_coord_mem_tauEis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ι : Type*} [Fintype ι] {e : ι → V} (he : Orthonormal ℂ e) {R : Set V}
    (hR : ∀ v ∈ R, inner ℂ v v = 2 ∧ ∃ c : ι → ℂ, (∀ i, 2 * c i ∈ tauEis) ∧ v = ∑ i, c i • e i) :
    R.Finite := by
  classical
  let toC : ℤ × ℤ × ℤ × ℤ → ℂ := fun z =>
    ((z.1 : ℂ) + z.2.1 * omega + (z.2.2.1 + z.2.2.2 * omega) * tau) / 2
  let f : (ι → ℤ × ℤ × ℤ × ℤ) → V := fun z => ∑ i, toC (z i) • e i
  let I : Set ℤ := Set.Icc (-4) 4
  let box : Set (ℤ × ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I ×ˢ I
  have hbox : box.Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      (Set.finite_Icc _ _)))
  refine ((Set.Finite.pi (t := fun _ : ι => box) fun _ => hbox).image f).subset ?_
  intro v hv
  obtain ⟨hvv, c, hc, rfl⟩ := hR v hv
  have hc' : ∀ i, ∃ z : ℤ × ℤ × ℤ × ℤ, c i = toC z := fun i => by
    obtain ⟨_, ⟨a, b, rfl⟩, _, ⟨a', b', rfl⟩, h⟩ := hc i
    exact ⟨(a, b, a', b'), by simp only [toC]; linear_combination h / 2⟩
  choose z hz using hc'
  refine ⟨z, ?_, by simp only [f, hz]⟩
  rw [he.inner_sum] at hvv
  -- `|2 c_i|² = A_i + B_i τ` with integers `A_i`, `B_i`.
  let A : ℤ × ℤ × ℤ × ℤ → ℤ := fun w => (w.1 ^ 2 - w.1 * w.2.1 + w.2.1 ^ 2) +
    (w.2.2.1 ^ 2 - w.2.2.1 * w.2.2.2 + w.2.2.2 ^ 2)
  let B : ℤ × ℤ × ℤ × ℤ → ℤ := fun w => (2 * w.1 * w.2.2.1 - w.1 * w.2.2.2 -
    w.2.1 * w.2.2.1 + 2 * w.2.1 * w.2.2.2) + (w.2.2.1 ^ 2 - w.2.2.1 * w.2.2.2 + w.2.2.2 ^ 2)
  have key : ∀ w, starRingEnd ℂ (toC w) * toC w = ((A w : ℂ) + B w * tau) / 4 := by
    rintro ⟨a, b, a', b'⟩
    have h1 := normSq_eis a b
    have h2 := normSq_eis a' b'
    have h3 := trace_eis a b a' b'
    simp only [toC, A, B, map_div₀, map_add, map_mul, conj_tau, map_ofNat] at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    linear_combination (1 / 4 : ℂ) * h1 + ((tau + 1) / 4) * h2 + (tau / 4) * h3 +
      (((starRingEnd ℂ (a' : ℂ) + starRingEnd ℂ (b' : ℂ) * starRingEnd ℂ omega) *
        (a' + b' * omega)) / 4) * tau_sq
  have hbd : ∀ w, A w ≤ 8 → w ∈ box := by
    rintro ⟨a, b, a', b'⟩ h
    simp only [A] at h
    simp only [box, I, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * b - a), sq_nonneg (2 * a' - b'),
        sq_nonneg (2 * b' - a'), sq_nonneg (a - b), sq_nonneg (a' - b')]
  have hApos : ∀ w, 0 ≤ A w := by
    rintro ⟨a, b, a', b'⟩
    simp only [A]; nlinarith [sq_nonneg (a - b), sq_nonneg (a' - b')]
  simp only [hz, key] at hvv
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul] at hvv
  have hexp : (((∑ i, A (z i) : ℤ) : ℂ) + ((∑ i, B (z i) : ℤ) : ℂ) * tau) = ((8 : ℤ) : ℂ) +
      ((0 : ℤ) : ℂ) * tau := by
    push_cast; linear_combination 4 * hvv
  obtain ⟨hA, -⟩ := eq_of_add_mul_tau hexp
  intro i _
  refine hbd _ ?_
  rw [← hA]
  exact Finset.single_le_sum (f := fun j => A (z j)) (fun j _ => hApos _) (Finset.mem_univ i)

end TauEis

section Lattice

/-- `π = τ + ω`, an element of `ℤ[τ, ω]` of norm `2`. -/
noncomputable def piJ : ℂ := tau + omega

theorem conj_piJ_mul : starRingEnd ℂ piJ * piJ = 2 := by
  simp only [piJ, map_add, conj_tau, conj_omega]; linear_combination tau_sq - omega_sq

theorem piJ_mem : piJ ∈ tauEis := tauEis.add_mem tau_mem_tauEis omega_mem_tauEis

/-- `h₁ = (1, τ, τ⁻¹)`, twice a root of `H₃`. -/
noncomputable def h1c : Fin 3 → ℂ := ![1, tau, tau - 1]

/-- `h₃ = (τ + ω, τ⁻¹ ω - 1, 0)`. -/
noncomputable def h3c : Fin 3 → ℂ := ![tau + omega, (tau - 1) * omega - 1, 0]

theorem h1c_mem (i : Fin 3) : h1c i ∈ tauEis := by
  fin_cases i
  · exact tauEis.one_mem
  · exact tau_mem_tauEis
  · exact tauEis.sub_mem tau_mem_tauEis tauEis.one_mem

theorem h3c_mem (i : Fin 3) : h3c i ∈ tauEis := by
  fin_cases i
  · exact piJ_mem
  · exact tauEis.sub_mem (tauEis.mul_mem (tauEis.sub_mem tau_mem_tauEis tauEis.one_mem)
      omega_mem_tauEis) tauEis.one_mem
  · exact tauEis.zero_mem

theorem sum_h1c_h1c : ∑ i, starRingEnd ℂ (h1c i) * h1c i = 4 := by
  simp only [Fin.sum_univ_three, h1c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_sub, conj_tau]
  linear_combination 2 * tau_sq

theorem sum_h3c_h3c : ∑ i, starRingEnd ℂ (h3c i) * h3c i = 4 := by
  simp only [Fin.sum_univ_three, h3c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_one,
    map_zero, conj_tau, conj_omega]
  linear_combination (1 - omega - omega ^ 2) * tau_sq + (tau - 3) * omega_sq

theorem sum_h3c_h1c : ∑ i, starRingEnd ℂ (h3c i) * h1c i = -2 - 2 * omega := by
  simp only [Fin.sum_univ_three, h3c, h1c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_one,
    map_zero, conj_tau, conj_omega]
  linear_combination (-1 - omega) * tau_sq

variable {e : Fin 3 → V}

/-- The lattice `π ℤ[τ, ω]³`. -/
def cubeJ (e : Fin 3 → V) : Set V :=
  {v | ∃ x : Fin 3 → ℂ, (∀ i, x i ∈ tauEis) ∧ v = ∑ i, (piJ * x i) • e i}

/-- `h₁' = (π/2) h₁`. -/
noncomputable def glueA (e : Fin 3 → V) : V := ∑ i, (piJ / 2 * h1c i) • e i

/-- `h₃' = (π/2) h₃`. -/
noncomputable def glueB (e : Fin 3 → V) : V := ∑ i, (piJ / 2 * h3c i) • e i

/-- The lattice of `J₃^{(5)}` over `ℤ[τ, ω]` with respect to an orthonormal family `e₀, e₁, e₂`:
`π ℤ[τ, ω]³` glued with `(π/2) h₁` and `(π/2) h₃`. -/
noncomputable def j5Lattice (e : Fin 3 → V) : Set V :=
  glue tauEis (glue tauEis (cubeJ e) (glueA e)) (glueB e)

/-- Inner products of vectors with coordinates `κ a_i` and `κ' b_i`. -/
theorem inner_scaled (he : Orthonormal ℂ e) (κ κ' : ℂ) (a b : Fin 3 → ℂ) :
    inner ℂ (∑ i, (κ * a i) • e i) (∑ i, (κ' * b i) • e i) =
      starRingEnd ℂ κ * κ' * ∑ i, starRingEnd ℂ (a i) * b i := by
  rw [he.inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem conj_half_piJ : starRingEnd ℂ (piJ / 2) * (piJ / 2) = 1 / 2 := by
  rw [map_div₀, map_ofNat]; linear_combination conj_piJ_mul / 4

theorem isIntegralLattice_cubeJ (he : Orthonormal ℂ e) : IsIntegralLattice tauEis (cubeJ e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨x + y, fun i => tauEis.add_mem (hx i) (hy i), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; module
  · rintro c hc _ ⟨x, hx, rfl⟩
    refine ⟨c • x, fun i => tauEis.mul_mem hc (hx i), ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; module
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [inner_scaled he, conj_piJ_mul]
    exact tauEis.mul_mem (int_mem_tauEis 2) (Subring.sum_mem _ fun i _ =>
      tauEis.mul_mem (conj_mem_tauEis _ (hx i)) (hy i))

theorem isIntegralLattice_j5Lattice (he : Orthonormal ℂ e) :
    IsIntegralLattice tauEis (j5Lattice e) := by
  have hA : ∀ m ∈ cubeJ e, inner ℂ (glueA e) m ∈ tauEis := by
    rintro _ ⟨x, hx, rfl⟩
    rw [glueA, inner_scaled he, map_div₀, map_ofNat,
      show starRingEnd ℂ piJ / 2 * piJ = 1 by linear_combination conj_piJ_mul / 2, one_mul]
    exact Subring.sum_mem _ fun i _ => tauEis.mul_mem (conj_mem_tauEis _ (h1c_mem i)) (hx i)
  have hAA : inner ℂ (glueA e) (glueA e) = 2 := by
    rw [glueA, inner_scaled he, conj_half_piJ, sum_h1c_h1c]; norm_num
  have hBB : inner ℂ (glueB e) (glueB e) = 2 := by
    rw [glueB, inner_scaled he, conj_half_piJ, sum_h3c_h3c]; norm_num
  have hBA : inner ℂ (glueB e) (glueA e) = -1 - omega := by
    rw [glueB, glueA, inner_scaled he, conj_half_piJ, sum_h3c_h1c]; ring
  have h1 := isIntegralLattice_glue conj_mem_tauEis (isIntegralLattice_cubeJ he) hA
    (by rw [hAA]; exact int_mem_tauEis 2)
  refine isIntegralLattice_glue conj_mem_tauEis h1 ?_ (by rw [hBB]; exact int_mem_tauEis 2)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, c, hc, rfl⟩
  rw [inner_add_right, inner_smul_right, hBA]
  refine tauEis.add_mem ?_ (tauEis.mul_mem hc (tauEis.sub_mem (tauEis.neg_mem tauEis.one_mem)
    omega_mem_tauEis))
  rw [glueB, inner_scaled he, map_div₀, map_ofNat,
    show starRingEnd ℂ piJ / 2 * piJ = 1 by linear_combination conj_piJ_mul / 2, one_mul]
  exact Subring.sum_mem _ fun i _ => tauEis.mul_mem (conj_mem_tauEis _ (h3c_mem i)) (hx i)

/-- The coordinates of the vectors of `j5Lattice e` lie in `½ ℤ[τ, ω]`. -/
theorem coords_j5Lattice {v : V} (hv : v ∈ j5Lattice e) :
    ∃ c : Fin 3 → ℂ, (∀ i, 2 * c i ∈ tauEis) ∧ v = ∑ i, c i • e i := by
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, p, hp, rfl⟩, q, hq, rfl⟩ := hv
  refine ⟨fun i => piJ * x i + p * (piJ / 2 * h1c i) + q * (piJ / 2 * h3c i), fun i => ?_, ?_⟩
  · rw [show 2 * (piJ * x i + p * (piJ / 2 * h1c i) + q * (piJ / 2 * h3c i)) =
      2 * (piJ * x i) + p * (piJ * h1c i) + q * (piJ * h3c i) by ring]
    exact tauEis.add_mem (tauEis.add_mem (tauEis.mul_mem (int_mem_tauEis 2)
      (tauEis.mul_mem piJ_mem (hx i))) (tauEis.mul_mem hp (tauEis.mul_mem piJ_mem (h1c_mem i))))
      (tauEis.mul_mem hq (tauEis.mul_mem piJ_mem (h3c_mem i)))
  · simp only [glueA, glueB, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]

theorem finite_latticeRoots_j5Lattice (he : Orthonormal ℂ e) :
    (latticeRoots (j5Lattice e)).Finite :=
  finite_of_coord_mem_tauEis he fun _ hv => ⟨hv.2, coords_j5Lattice hv.1⟩

end Lattice

section Exotic

/-! ### Exotic angles in imprimitive line systems -/

variable {ι : Type*} [DecidableEq ι] {g : ι → V}

/-- An angle is *exotic* if `|(x, y)|²` is not `0`, `1`, `2` or `4`. -/
def IsExotic (x y : V) : Prop :=
  ‖inner ℂ x y‖ ^ 2 ≠ 0 ∧ ‖inner ℂ x y‖ ^ 2 ≠ 1 ∧ ‖inner ℂ x y‖ ^ 2 ≠ 2 ∧ ‖inner ℂ x y‖ ^ 2 ≠ 4

omit [DecidableEq ι] in
theorem exists_smul_of_span_eq {x w : V} (h : ℂ ∙ x = ℂ ∙ w) : ∃ c : ℂ, x = c • w := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self x)
  exact ⟨c, hc.symm⟩

omit [DecidableEq ι] in
theorem normSq_of_smul {r : ℝ} {c : ℂ} {w : V} (hw : inner ℂ w w = (r : ℂ))
    (h : inner ℂ (c • w) (c • w) = (2 : ℂ))
    (hr : r ≠ 0) : ‖c‖ ^ 2 = 2 / r := by
  rw [inner_smul_left, inner_smul_right, hw, ← mul_assoc, Complex.conj_mul'] at h
  have : ((‖c‖ ^ 2 * r : ℝ) : ℂ) = (2 : ℝ) := by push_cast; exact h
  have := Complex.ofReal_injective this
  field_simp; linarith

/-- The norm `|(x, y)|²` for `x = c w`, `y = d w'`. -/
theorem normSq_inner_smul (c d : ℂ) (w w' : V) :
    ‖inner ℂ (c • w) (d • w')‖ ^ 2 = ‖c‖ ^ 2 * ‖d‖ ^ 2 * ‖inner ℂ w w'‖ ^ 2 := by
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]; ring

theorem inner_dvec (hg : Orthonormal ℂ g) {i j k l : ι} (ζ ζ' : ℂ) :
    inner ℂ (g i - ζ • g j) (g k - ζ' • g l) =
      (if i = k then 1 else 0) - ζ' * (if i = l then 1 else 0) -
        starRingEnd ℂ ζ * (if j = k then 1 else 0) +
        starRingEnd ℂ ζ * ζ' * (if j = l then 1 else 0) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hg]
  ring

theorem inner_dvec_self (hg : Orthonormal ℂ g) {i j : ι} (hij : i ≠ j) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    inner ℂ (g i - ζ • g j) (g i - ζ • g j) = ((2 : ℝ) : ℂ) := by
  rw [inner_dvec hg, ite_eq_left rfl, ite_eq_right hij, ite_eq_right (Ne.symm hij), ite_eq_left rfl,
    Complex.conj_mul', hζ]; push_cast; ring

theorem inner_dvec_coord (hg : Orthonormal ℂ g) {i j k : ι} (ζ : ℂ) :
    inner ℂ (g i - ζ • g j) (g k) =
      (if i = k then 1 else 0) - starRingEnd ℂ ζ * (if j = k then 1 else 0) := by
  simp only [inner_sub_left, inner_smul_left, orthonormal_iff_ite.mp hg]

/-- [Lemma A] If `x` spans the line of `g i - ζ g j` and the angle between `x` and a root `y` of
`D^{(m)}(g)` or of a coordinate line is exotic, then `y` lies in the span of `g i`, `g j`. -/
theorem mem_span_of_isExotic (hg : Orthonormal ℂ g) {m : ℕ} (hm : 0 < m) {x y : V} {i j : ι}
    (hij : i ≠ j) {ζ : ℂ} (hζ : ζ ^ m = 1) (hx : ℂ ∙ x = ℂ ∙ (g i - ζ • g j))
    (hy : ℂ ∙ y ∈ dLines g m ∪ Set.range (fun k => ℂ ∙ g k))
    (hxx : inner ℂ x x = (2 : ℂ)) (hyy : inner ℂ y y = (2 : ℂ)) (hex : IsExotic x y) :
    y ∈ Submodule.span ℂ (Set.range ![g i, g j]) := by
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow hm hζ
  obtain ⟨c, rfl⟩ := exists_smul_of_span_eq hx
  have hww := inner_dvec_self hg hij hζ1
  have hc := normSq_of_smul hww hxx (by norm_num)
  have hgi : g i ∈ Submodule.span ℂ (Set.range ![g i, g j]) := Submodule.subset_span ⟨0, rfl⟩
  have hgj : g j ∈ Submodule.span ℂ (Set.range ![g i, g j]) := Submodule.subset_span ⟨1, rfl⟩
  rcases hy with ⟨k, l, hkl, ζ', hζ', hyl⟩ | ⟨k, hk⟩
  · have hζ1' : ‖ζ'‖ = 1 := norm_eq_one_of_pow hm hζ'
    obtain ⟨d, rfl⟩ := exists_smul_of_span_eq hyl
    have hww' := inner_dvec_self hg hkl hζ1'
    have hd := normSq_of_smul hww' hyy (by norm_num)
    by_cases hp : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgi (Submodule.smul_mem _ _ hgj))
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgj (Submodule.smul_mem _ _ hgi))
    · exfalso
      obtain ⟨h0, h1, -, -⟩ := hex
      rw [normSq_inner_smul, hc, hd, inner_dvec hg] at h0 h1
      push Not at hp
      by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
        by_cases hjl : j = l <;> simp_all
  · obtain ⟨d, rfl⟩ := exists_smul_of_span_eq hk.symm
    by_cases hp : k = i ∨ k = j
    · rcases hp with rfl | rfl
      · exact Submodule.smul_mem _ _ hgi
      · exact Submodule.smul_mem _ _ hgj
    · exfalso
      push Not at hp
      obtain ⟨h0, -, -, -⟩ := hex
      rw [normSq_inner_smul, inner_dvec_coord hg, ite_eq_right (Ne.symm hp.1),
        ite_eq_right (Ne.symm hp.2)]
        at h0
      simp at h0

/-- [Lemma B] A root of a coordinate line has no exotic angle with a root of `D^{(m)}(g)` or of
a coordinate line. -/
theorem not_isExotic_of_coord (hg : Orthonormal ℂ g) {m : ℕ} (hm : 0 < m) {x y : V} {k : ι}
    (hx : ℂ ∙ x = ℂ ∙ g k) (hy : ℂ ∙ y ∈ dLines g m ∪ Set.range (fun k => ℂ ∙ g k))
    (hxx : inner ℂ x x = (2 : ℂ)) (hyy : inner ℂ y y = (2 : ℂ)) : ¬ IsExotic x y := by
  rintro ⟨h0, h1, h2, h4⟩
  obtain ⟨c, rfl⟩ := exists_smul_of_span_eq hx
  have hgg : ∀ k, inner ℂ (g k) (g k) = ((1 : ℝ) : ℂ) := fun k => by
    rw [orthonormal_iff_ite.mp hg, ite_eq_left rfl]; simp
  have hc := normSq_of_smul (hgg k) hxx (by norm_num)
  rcases hy with ⟨l, n, hln, ζ', hζ', hyl⟩ | ⟨l, hl⟩
  · have hζ1' : ‖ζ'‖ = 1 := norm_eq_one_of_pow hm hζ'
    obtain ⟨d, rfl⟩ := exists_smul_of_span_eq hyl
    have hww' := inner_dvec_self hg hln hζ1'
    have hd := normSq_of_smul hww' hyy (by norm_num)
    rw [normSq_inner_smul, hc, hd, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp hg, orthonormal_iff_ite.mp hg] at h0 h2
    by_cases hkl : k = l <;> by_cases hkn : k = n <;> simp_all
  · obtain ⟨d, rfl⟩ := exists_smul_of_span_eq hl.symm
    have hd := normSq_of_smul (hgg l) hyy (by norm_num)
    rw [normSq_inner_smul, hc, hd, orthonormal_iff_ite.mp hg] at h0 h4
    by_cases hkl : k = l
    · rw [ite_eq_left hkl] at h4; norm_num at h4
    · rw [ite_eq_right hkl] at h0; simp at h0

/-- Three linearly independent roots of a set of lines contained in `D^{(m)}(g)` together with
the coordinate lines cannot have exotic angles `(x, y)` and `(x, z)`. -/
theorem not_isExotic_pair (hg : Orthonormal ℂ g) {m : ℕ} (hm : 0 < m) {x y z : V}
    (hx : ℂ ∙ x ∈ dLines g m ∪ Set.range (fun k => ℂ ∙ g k))
    (hy : ℂ ∙ y ∈ dLines g m ∪ Set.range (fun k => ℂ ∙ g k))
    (hz : ℂ ∙ z ∈ dLines g m ∪ Set.range (fun k => ℂ ∙ g k))
    (hxx : inner ℂ x x = (2 : ℂ)) (hyy : inner ℂ y y = (2 : ℂ)) (hzz : inner ℂ z z = (2 : ℂ))
    (hxy : IsExotic x y) (hxz : IsExotic x z) (hind : LinearIndependent ℂ ![x, y, z]) : False := by
  rcases hx with ⟨i, j, hij, ζ, hζ, hxl⟩ | ⟨k, hk⟩
  · have hxs : x ∈ Submodule.span ℂ (Set.range ![g i, g j]) := by
      obtain ⟨c, rfl⟩ := exists_smul_of_span_eq hxl
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    have hys := mem_span_of_isExotic hg hm hij hζ hxl hy hxx hyy hxy
    have hzs := mem_span_of_isExotic hg hm hij hζ hxl hz hxx hzz hxz
    have hle : Submodule.span ℂ (Set.range ![x, y, z]) ≤
        Submodule.span ℂ (Set.range ![g i, g j]) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      fin_cases t
      · exact hxs
      · exact hys
      · exact hzs
    have h3 := finrank_span_eq_card hind
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![g i, g j])) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := finrank_range_le_card (R := ℂ) ![g i, g j]
    unfold Set.finrank at h2
    have := Submodule.finrank_mono hle
    rw [h3, Fintype.card_fin] at this
    rw [Fintype.card_fin] at h2
    omega
  · exact not_isExotic_of_coord hg hm hk.symm hy hxx hyy hxy

end Exotic

section Lines

/-! ### The lines of the lattice -/

variable {e : Fin 3 → V} (he : Orthonormal ℂ e)

theorem piJ_ne_zero : piJ ≠ 0 := fun h => by
  have := conj_piJ_mul; rw [h, mul_zero] at this; norm_num at this

theorem mem_glue_left {O : Subring ℂ} {M : Set V} {h v : V} (hv : v ∈ M) : v ∈ glue O M h :=
  ⟨v, hv, 0, O.zero_mem, by simp⟩

theorem zero_mem_cubeJ : (0 : V) ∈ cubeJ e := ⟨0, fun _ => tauEis.zero_mem, by simp⟩

theorem smul_e_mem {c : ℂ} (hc : c ∈ tauEis) (k : Fin 3) : (piJ * c) • e k ∈ j5Lattice e := by
  refine mem_glue_left (mem_glue_left ⟨Pi.single k c, fun i => ?_, ?_⟩)
  · by_cases h : i = k
    · subst h; simpa using hc
    · simp [h]
  · simp [Pi.single_apply]

theorem glueA_mem : glueA e ∈ j5Lattice e :=
  mem_glue_left ⟨0, zero_mem_cubeJ, 1, tauEis.one_mem, by simp⟩

theorem glueB_mem : glueB e ∈ j5Lattice e :=
  ⟨0, mem_glue_left zero_mem_cubeJ, 1, tauEis.one_mem, by simp⟩

theorem conj_h1c (k : Fin 3) : starRingEnd ℂ (h1c k) = h1c k := by
  fin_cases k <;> simp [h1c, conj_tau]

include he

theorem inner_glueA_self : inner ℂ (glueA e) (glueA e) = (2 : ℂ) := by
  rw [glueA, inner_scaled he, conj_half_piJ, sum_h1c_h1c]; norm_num

theorem inner_glueB_self : inner ℂ (glueB e) (glueB e) = (2 : ℂ) := by
  rw [glueB, inner_scaled he, conj_half_piJ, sum_h3c_h3c]; norm_num

theorem inner_glueA_glueB : inner ℂ (glueA e) (glueB e) = omega := by
  rw [← inner_conj_symm, glueB, glueA, inner_scaled he, conj_half_piJ, sum_h3c_h1c]
  simp only [map_mul, map_sub, map_neg, map_ofNat, conj_omega, map_div₀, map_one]; ring

theorem inner_pe_self (k : Fin 3) : inner ℂ (piJ • e k) (piJ • e k) = (2 : ℂ) := by
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he, ite_eq_left rfl, mul_one,
    conj_piJ_mul]

theorem inner_glueA_pe (k : Fin 3) : inner ℂ (glueA e) (piJ • e k) = h1c k := by
  rw [inner_smul_right, glueA, he.inner_left_fintype, map_mul, conj_h1c, map_div₀, map_ofNat]
  linear_combination (h1c k / 2) * conj_piJ_mul

theorem inner_glueB_pe (k : Fin 3) : inner ℂ (glueB e) (piJ • e k) = starRingEnd ℂ (h3c k) := by
  rw [inner_smul_right, glueB, he.inner_left_fintype, map_mul, map_div₀, map_ofNat]
  linear_combination (starRingEnd ℂ (h3c k) / 2) * conj_piJ_mul

theorem span_e_mem (k : Fin 3) : ℂ ∙ e k ∈ latticeLines (j5Lattice e) :=
  ⟨piJ • e k, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem k, inner_pe_self he k⟩,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ piJ_ne_zero) _⟩

theorem finite_j5Lines : (latticeLines (j5Lattice e)).Finite :=
  (finite_latticeRoots_j5Lattice he).image _

theorem isStarClosed_j5Lines [FiniteDimensional ℂ V] :
    IsStarClosed (latticeLines (j5Lattice e)) :=
  isStarClosed_latticeLines (isIntegralLattice_j5Lattice he)

theorem sSup_j5Lines (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    sSup (latticeLines (j5Lattice e)) = ⊤ := by
  refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact le_sSup (span_e_mem he i) (Submodule.mem_span_singleton_self _)

theorem not_isDecomposable_j5Lines [FiniteDimensional ℂ V] :
    ¬ IsDecomposable (latticeLines (j5Lattice e)) := by
  refine not_isDecomposable_of_basis_lines (span_e_mem he) ?_ ?_
    (K := {ℂ ∙ glueA e}) (Set.singleton_subset_iff.mpr ⟨_, ⟨glueA_mem, inner_glueA_self he⟩, rfl⟩)
    (not_isDecomposable_singleton _) fun i => ⟨_, rfl, ?_⟩
  · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact not_isOrtho_self fun h => by rw [h] at hv; simp at hv
  · rintro _ ⟨v, ⟨hvΛ, hv⟩, rfl⟩
    by_contra! h
    obtain ⟨c, -, rfl⟩ := coords_j5Lattice hvΛ
    have hc : ∀ i, c i = 0 := fun i => by
      have := isOrtho_iff_inner.mp (h i); rwa [he.inner_right_fintype] at this
    simp [hc] at hv
  · rw [isOrtho_iff_inner, glueA, he.inner_left_fintype, map_mul, conj_h1c]
    have hπ2 : starRingEnd ℂ (piJ / 2) ≠ 0 :=
      (map_ne_zero _).mpr (div_ne_zero piJ_ne_zero two_ne_zero)
    refine mul_ne_zero hπ2 ?_
    have h5 := sqrt_five_bounds
    fin_cases i <;> intro h <;> have := congrArg Complex.re h <;> simp [h1c, tau] at this <;>
      nlinarith

omit he in
theorem tau_isExotic_values : ‖tau‖ ^ 2 ≠ 0 ∧ ‖tau‖ ^ 2 ≠ 1 ∧ ‖tau‖ ^ 2 ≠ 2 ∧ ‖tau‖ ^ 2 ≠ 4 ∧
    ‖tau - 1‖ ^ 2 ≠ 0 ∧ ‖tau - 1‖ ^ 2 ≠ 1 ∧ ‖tau - 1‖ ^ 2 ≠ 2 ∧ ‖tau - 1‖ ^ 2 ≠ 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨l, u⟩ := sqrt_five_bounds
  have ht : tau = (((1 + √5) / 2 : ℝ) : ℂ) := rfl
  have ht1 : tau - 1 = (((√5 - 1) / 2 : ℝ) : ℂ) := by rw [ht]; push_cast; ring
  rw [ht1, ht, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> nlinarith

theorem linearIndependent_j5 : LinearIndependent ℂ ![glueA e, piJ • e 1, piJ • e 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hk : ∀ k, inner ℂ (e k) (∑ i, c i • ![glueA e, piJ • e 1, piJ • e 2] i) = 0 := fun k => by
    rw [hc, inner_zero_right]
  have hee := orthonormal_iff_ite.mp he
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inner_add_right, inner_smul_right, glueA,
    hee, h1c] at h0 h1 h2
  norm_num at h0 h1 h2
  have hπ := piJ_ne_zero
  have c0 : c 0 = 0 := by
    rcases h0 with h | h
    · exact h
    · exact absurd h hπ
  rw [c0] at h1 h2
  simp only [zero_mul, zero_add, mul_eq_zero] at h1 h2
  intro i; fin_cases i
  · exact c0
  · exact h1.resolve_right hπ
  · exact h2.resolve_right hπ

/-- The lattice lines are not contained in `D^{(m)}(g)` together with the coordinate lines of an
orthonormal family `g`: the roots `h₁'`, `π e₁`, `π e₂` have exotic angles `(h₁', π e₁) = τ`,
`(h₁', π e₂) = τ⁻¹` and are linearly independent. -/
theorem not_subset_dLines {ι : Type*} [DecidableEq ι] {g : ι → V} (hg : Orthonormal ℂ g) {m : ℕ}
    (hm : 0 < m) (hL : latticeLines (j5Lattice e) ⊆ dLines g m ∪ Set.range (fun k => ℂ ∙ g k)) :
    False := by
  have hx := hL ⟨_, ⟨glueA_mem, inner_glueA_self he⟩, rfl⟩
  have hy := hL ⟨_, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem 1, inner_pe_self he 1⟩, rfl⟩
  have hz := hL ⟨_, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem 2, inner_pe_self he 2⟩, rfl⟩
  obtain ⟨t0, t1, t2, t4, s0, s1, s2, s4⟩ := tau_isExotic_values
  refine not_isExotic_pair hg hm hx hy hz (inner_glueA_self he)
    (inner_pe_self he 1) (inner_pe_self he 2) ?_ ?_ (linearIndependent_j5 he)
  · rw [IsExotic, inner_glueA_pe he]; exact ⟨t0, t1, t2, t4⟩
  · rw [IsExotic, inner_glueA_pe he]; exact ⟨s0, s1, s2, s4⟩

/-- `W(Λ)` is primitive (`not_subset_dLines`). -/
theorem isPrimitive_j5Lines [FiniteDimensional ℂ V] (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    IsPrimitive (linMaps (lineReflectionGroup (latticeLines (j5Lattice e)) :
      Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h3 : finrank ℂ V = 3 := by
    exact finrank_of_frame he hspan
  obtain ⟨b, m, hm1, -, hL⟩ := dLines_subset_of_imprimitive (finite_j5Lines he)
    isLineSystem_latticeLines (isStarClosed_j5Lines he) (not_isDecomposable_j5Lines he)
    (sSup_j5Lines he hspan) (by omega) himp
  exact not_subset_dLines he b.orthonormal (by omega) hL

end Lines

section Identification

variable [FiniteDimensional ℂ V] {e : Fin 3 → V} (he : Orthonormal ℂ e)
  (hspan : Submodule.span ℂ (Set.range e) = ⊤)

theorem normSq_half_piJ : ‖piJ / 2‖ ^ 2 = 1 / 2 := by
  have h2 : ((‖piJ / 2‖ ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; rw [← conj_half_piJ, Complex.conj_mul']
  exact_mod_cast h2

theorem normSq_tau : ‖tau‖ ^ 2 = ((1 + √5) / 2) ^ 2 := by
  rw [show tau = (((1 + √5) / 2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem normSq_tau_sub_one : ‖tau - 1‖ ^ 2 = ((√5 - 1) / 2) ^ 2 := by
  have ht : tau - 1 = (((√5 - 1) / 2 : ℝ) : ℂ) := by
    rw [show tau = (((1 + √5) / 2 : ℝ) : ℂ) from rfl]; push_cast; ring
  rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]

include he hspan

omit [FiniteDimensional ℂ V] in
theorem finrank_j5 : finrank ℂ V = 3 := by
  exact finrank_of_frame he hspan

/-- No unit vector is orthogonal or at `45°` to every line of the lattice: the frame forces two
coordinates of absolute value `1/√2`, and the parallelogram law for two roots of the form
`(π/2)(±1, ±τ, ±τ⁻¹)` gives a sum `1 + τ²`, `1 + τ⁻²` or `τ² + τ⁻²` outside `{0, 2, 4}`. -/
theorem no_bad_j5 : ∀ a : V, ‖a‖ = 1 → ¬ ∀ ℓ ∈ latticeLines (j5Lattice e), ∀ x : V, ‖x‖ = 1 →
    ℓ = ℂ ∙ x → inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro a ha hall
  set α : Fin 3 → ℂ := fun i => inner ℂ a (e i)
  have hf : ∀ k, ‖α k‖ ^ 2 = 0 ∨ ‖α k‖ ^ 2 = 1 / 2 := fun k => by
    rcases hall _ (span_e_mem he k) (e k) (he.1 k) rfl with h | h
    · left; simp [α, h]
    · right; exact h
  have hsum : ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 + ‖α 2‖ ^ 2 = 1 := by
    have := sum_normSq_inner_eq he hspan a
    rw [Fin.sum_univ_three, ha, one_pow] at this; exact this
  -- A root with coordinates `(π/2) s` gives `|∑ s_i α_i|² ∈ {0, 2}`.
  have hroot : ∀ s : Fin 3 → ℂ, ∑ i, starRingEnd ℂ (s i) * s i = 4 →
      ∑ i, (piJ / 2 * s i) • e i ∈ j5Lattice e →
      ‖∑ i, s i * α i‖ ^ 2 = 0 ∨ ‖∑ i, s i * α i‖ ^ 2 = 2 := by
    intro s hs hmem
    set v := ∑ i, (piJ / 2 * s i) • e i
    have hvv : inner ℂ v v = (2 : ℂ) := by rw [inner_scaled he, conj_half_piJ, hs]; norm_num
    obtain ⟨hnorm, hspan', -⟩ := scale_inv_sqrt_two (V := V)
    have hav : inner ℂ a (((√2 : ℝ) : ℂ)⁻¹ • v) =
        ((√2 : ℝ) : ℂ)⁻¹ * (piJ / 2) * ∑ i, s i * α i := by
      simp only [v, inner_smul_right, inner_sum, Finset.mul_sum, α]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hn : ‖inner ℂ a (((√2 : ℝ) : ℂ)⁻¹ • v)‖ ^ 2 = ‖∑ i, s i * α i‖ ^ 2 / 4 := by
      rw [hav, norm_mul, norm_mul, mul_pow, mul_pow, normSq_half_piJ, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
      ring
    rcases hall _ ⟨v, ⟨hmem, hvv⟩, rfl⟩ _ (hnorm v hvv) (hspan' v).symm with h | h
    · left; rw [h, norm_zero] at hn; linarith [hn]
    · right; rw [h] at hn; linarith
  have hsA : ∑ i, starRingEnd ℂ (h1c i) * h1c i = 4 := sum_h1c_h1c
  have hA := hroot h1c hsA glueA_mem
  have hΛ := isIntegralLattice_j5Lattice he
  have hB := hroot ![1, -tau, tau - 1]
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_neg, map_sub,
          conj_tau]
        linear_combination 2 * tau_sq)
    (by
      convert hΛ.sub_mem glueA_mem (smul_e_mem (e := e) tau_mem_tauEis 1) using 1
      simp only [glueA, h1c, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      module)
  have hC := hroot ![1, tau, -(tau - 1)]
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_neg, map_sub,
          conj_tau]
        linear_combination 2 * tau_sq)
    (by
      convert hΛ.sub_mem glueA_mem (smul_e_mem (e := e)
        (tauEis.sub_mem tau_mem_tauEis tauEis.one_mem) 2) using 1
      simp only [glueA, h1c, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      module)
  simp only [Fin.sum_univ_three, h1c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hA hB hC
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨l5, u5⟩ := sqrt_five_bounds
  have nt := normSq_tau
  have nt1 := normSq_tau_sub_one
  -- The parallelogram law for `p ± q`.
  have par : ∀ p q : ℂ, (‖p + q‖ ^ 2 = 0 ∨ ‖p + q‖ ^ 2 = 2) → (‖p - q‖ ^ 2 = 0 ∨ ‖p - q‖ ^ 2 = 2) →
      ‖p‖ ^ 2 + ‖q‖ ^ 2 = 0 ∨ ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 ∨ ‖p‖ ^ 2 + ‖q‖ ^ 2 = 2 := by
    intro p q h1 h2
    have := parallelogram_law_with_norm ℝ p q
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; linarith
  have zero_of : ∀ k, ‖α k‖ ^ 2 = 0 → α k = 0 := fun k h => by
    simpa using h
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2
  all_goals try linarith
  · -- `α₀ = 0`: the roots `h₁` and `(1, τ, -τ⁻¹)`.
    have e0 := zero_of 0 h0
    rw [e0, mul_zero, zero_add] at hA hC
    have := par (tau * α 1) ((tau - 1) * α 2) hA
      (by rwa [show tau * α 1 - (tau - 1) * α 2 = tau * α 1 + -(tau - 1) * α 2 by ring])
    rw [norm_mul, mul_pow, norm_mul, mul_pow, nt, nt1, h1, h2] at this
    rcases this with h | h | h <;> nlinarith
  · -- `α₁ = 0`: the roots `h₁` and `(1, τ, -τ⁻¹)`.
    have e0 := zero_of 1 h1
    rw [e0, mul_zero, add_zero] at hA hC
    have := par (α 0) ((tau - 1) * α 2)
      (by rwa [show α 0 + (tau - 1) * α 2 = 1 * α 0 + (tau - 1) * α 2 by ring])
      (by rwa [show α 0 - (tau - 1) * α 2 = 1 * α 0 + -(tau - 1) * α 2 by ring])
    rw [norm_mul, mul_pow, nt1, h0, h2] at this
    rcases this with h | h | h <;> nlinarith
  · -- `α₂ = 0`: the roots `h₁` and `(1, -τ, τ⁻¹)`.
    have e0 := zero_of 2 h2
    rw [e0, mul_zero, add_zero] at hA hB
    have := par (α 0) (tau * α 1)
      (by rwa [show α 0 + tau * α 1 = 1 * α 0 + tau * α 1 by ring])
      (by rwa [show α 0 - tau * α 1 = 1 * α 0 + -tau * α 1 by ring])
    rw [norm_mul, mul_pow, nt, h0, h1] at this
    rcases this with h | h | h <;> nlinarith

theorem rootLines_j5 :
    rootLines (lineReflectionGroup (latticeLines (j5Lattice e))) = latticeLines (j5Lattice e) :=
  rootLines_eq_of_no_bad (finite_j5Lines he) isLineSystem_latticeLines (isStarClosed_j5Lines he)
    (not_isDecomposable_j5Lines he) (sSup_j5Lines he hspan) (by rw [finrank_j5 he hspan])
    (isPrimitive_j5Lines he hspan) (no_bad_j5 he hspan)

/-- The lines of the lattice form a `5`-system: the root lines of a finite primitive group without
reflections of order `3` form a `k`-system with `k ≤ 5`, and `(h₁', π e₁) = τ` gives order `5`. -/
theorem isKSystem_j5 : IsKSystem 5 (latticeLines (j5Lattice e)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [finrank_j5 he hspan]; norm_num)
  have hspec := lineReflectionGroup_spec (finite_j5Lines he) isLineSystem_latticeLines
    (isStarClosed_j5Lines he) (not_isDecomposable_j5Lines he) (sSup_j5Lines he hspan)
  have : Finite (lineReflectionGroup (latticeLines (j5Lattice e))) := hspec.1.1
  obtain ⟨k, -, hk5, hK, -, -, -⟩ := isKSystem_rootLines_of_primitive hspec.1
    (isPrimitive_j5Lines he hspan) (by rw [finrank_j5 he hspan])
    (fun r hr hrr => by rw [hspec.2.2 r hr hrr]; norm_num)
  rw [rootLines_j5 he hspan] at hK
  have h5 : orderOf (lineReflection (ℂ ∙ glueA e) * lineReflection (ℂ ∙ (piJ • e 1))) = 5 := by
    refine (orderOf_lineReflection_mul_of_inner_self_eq_two (inner_glueA_self he)
      (inner_pe_self he 1)).2.2 (Or.inl ?_)
    rw [inner_glueA_pe he]
    rw [show h1c 1 = tau from rfl, normSq_tau]
    have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination this / 4
  have hle := (hK.2.2.1 _ ⟨_, ⟨glueA_mem, inner_glueA_self he⟩, rfl⟩ _
    ⟨_, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem 1, inner_pe_self he 1⟩, rfl⟩).2
  rw [h5] at hle
  obtain rfl : k = 5 := by omega
  exact hK

end Identification

section Classification

variable [FiniteDimensional ℂ V] {e : Fin 3 → V} (he : Orthonormal ℂ e)
  (hspan : Submodule.span ℂ (Set.range e) = ⊤)

omit [FiniteDimensional ℂ V] in
theorem orthonormal_starFrame {e0 e1 : V} (hst : IsStarFrame e0 e1) : Orthonormal ℂ ![e0, e1] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_one_of_inner hst.e00, norm_one_of_inner hst.e11, hst.e01, hst.e10]

include he hspan

/-- The lines of the lattice form a line system `J₃^{(5)}`. By the classification of `5`-systems
(`fiveSystem_classification`) it is `J₃^{(5)}`: the systems `D_m^{(5)}` are excluded by
`not_subset_dLines`, `H₃` is real while `(π e₀, h₁')(h₁', h₃')(h₃', π e₀) = 1 + τ ω` is not, and
`H₄` does not fit into dimension `3`. -/
theorem exists_j3Lines_eq : ∃ e0 e1 u : V, IsStarFrame e0 e1 ∧ IsStarDir e0 e1 u ∧
    latticeLines (j5Lattice e) = j3Lines e0 e1 u := by
  have h3 := finrank_j5 he hspan
  rcases fiveSystem_classification (isKSystem_j5 he hspan) (not_isDecomposable_j5Lines he) with
    ⟨m, -, g, hg, hL⟩ | ⟨e0, e1, hst, hL | ⟨u, hu, hL⟩ | ⟨u, hu, hL⟩ | ⟨p0, p2, h0, h2, hκ, hL⟩⟩
  · exact (not_subset_dLines he hg (m := 5) (by norm_num)
      (by rw [hL]; exact Set.subset_union_left)).elim
  · exact (not_subset_dLines he (orthonormal_starFrame hst) (m := 5) (by norm_num)
      (by rw [hL]; exact Set.subset_union_left)).elim
  · exfalso
    have hR := isRealSet_h3Lines hst hu h3
    rw [← hL] at hR
    have := hR _ ⟨_, ⟨by simpa using smul_e_mem (e := e) tauEis.one_mem 0, inner_pe_self he 0⟩, rfl⟩
      _ ⟨_, ⟨glueA_mem, inner_glueA_self he⟩, rfl⟩ _ ⟨_, ⟨glueB_mem, inner_glueB_self he⟩, rfl⟩
      _ (Submodule.mem_span_singleton_self _) _ (Submodule.mem_span_singleton_self _)
      _ (Submodule.mem_span_singleton_self _)
    rw [← inner_conj_symm, inner_glueA_pe he, conj_h1c, inner_glueA_glueB he,
      inner_glueB_pe he] at this
    rw [show h1c 0 * omega * starRingEnd ℂ (h3c 0) = 1 + tau * omega by
      simp only [h1c, h3c, Matrix.cons_val_zero, map_add, conj_tau, conj_omega]
      linear_combination -omega_sq] at this
    rw [show tau = (((1 + √5) / 2 : ℝ) : ℂ) from rfl] at this
    simp [omega, Complex.mul_im] at this
    have : 0 < √3 := by positivity
    have : 0 < √5 := by positivity
    nlinarith
  · exact ⟨e0, e1, u, hst, hu, hL⟩
  · exfalso
    have hb := h3_basis_orthonormal hst h0
    have hbs := hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, h3])
    have := sum_normSq_inner_eq hb hbs p2
    rw [Fin.sum_univ_three] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h2.ue0, h2.ue1, norm_zero] at this
    rw [← inner_conj_symm, hκ, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_one_of_inner h2.uu] at this
    obtain ⟨l5, u5⟩ := sqrt_five_bounds
    nlinarith

end Classification

section Transport

variable [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V)

omit [FiniteDimensional ℂ V] in
theorem image_j5Lattice (e : Fin 3 → V) : U '' j5Lattice e = j5Lattice (fun i => U (e i)) := by
  ext v; constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, p, hp, rfl⟩, q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, p, hp, rfl⟩, q, hq, by simp [glueA, glueB, map_sum, map_smul]⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, p, hp, rfl⟩, q, hq, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, p, hp, rfl⟩, q, hq, rfl⟩,
      by simp [glueA, glueB, map_sum, map_smul]⟩

theorem mapLines_j3Lines (e0 e1 u : V) :
    mapLines U (j3Lines e0 e1 u) = j3Lines (U e0) (U e1) (U u) := by
  rw [j3Lines, j3Lines, mapLines_starClosure, mapLines_union, mapLines_h3Lines, mapLines_h3Lines,
    map_smul]

variable {e0 e1 u : V}

/-- **`J₃^{(5)}` is a lattice system.** In dimension `3`, every model `j3Lines e₀ e₁ u` is the
line system of the lattice `j5Lattice f` for some orthonormal basis `f`. -/
theorem exists_j5Lattice_eq (h3 : finrank ℂ V = 3) (hst : IsStarFrame e0 e1)
    (hu : IsStarDir e0 e1 u) :
    ∃ f : Fin 3 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      j3Lines e0 e1 u = latticeLines (j5Lattice f) := by
  have hb := h3_basis_orthonormal hst hu
  have hbs := hb.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, h3])
  obtain ⟨e0', e1', u', hst', hu', hL⟩ := exists_j3Lines_eq hb hbs
  have hb' := h3_basis_orthonormal hst' hu'
  obtain ⟨U, hU⟩ := exists_unitary_of_gram (x := ![e0', e1', u']) (y := ![e0, e1, u])
    hb'.linearIndependent h3.symm (fun i j => by
      rw [orthonormal_iff_ite.mp hb, orthonormal_iff_ite.mp hb'])
  refine ⟨fun i => U (![e0, e1, u] i), hb.comp_linearIsometryEquiv U, ?_, ?_⟩
  · exact (hb.comp_linearIsometryEquiv U).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, h3])
  · have := mapLines_j3Lines U e0' e1' u'
    rw [← hL, mapLines_latticeLines, image_j5Lattice] at this
    rw [show U e0' = e0 from hU 0, show U e1' = e1 from hU 1, show U u' = u from hU 2] at this
    exact this.symm

/-- **`W(J₃^{(5)})`.** In dimension `3`, the model `j3Lines e₀ e₁ u` is a finite indecomposable
`5`-system spanning `V`, `W(J₃^{(5)})` is primitive, and its root lines are the lines of
`J₃^{(5)}`. -/
theorem spec_j3Lines (h3 : finrank ℂ V = 3) (hst : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) :
    (j3Lines e0 e1 u).Finite ∧ IsKSystem 5 (j3Lines e0 e1 u) ∧
      ¬ IsDecomposable (j3Lines e0 e1 u) ∧ sSup (j3Lines e0 e1 u) = ⊤ ∧
      IsPrimitive (linMaps (lineReflectionGroup (j3Lines e0 e1 u) : Set (V ≃ₗᵢ[ℂ] V))) ∧
      rootLines (lineReflectionGroup (j3Lines e0 e1 u)) = j3Lines e0 e1 u := by
  obtain ⟨f, hf, hspan, hL⟩ := exists_j5Lattice_eq h3 hst hu
  rw [hL]
  exact ⟨finite_j5Lines hf, isKSystem_j5 hf hspan, not_isDecomposable_j5Lines hf,
    sSup_j5Lines hf hspan, isPrimitive_j5Lines hf hspan, rootLines_j5 hf hspan⟩

end Transport

end ComplexReflectionGroup
