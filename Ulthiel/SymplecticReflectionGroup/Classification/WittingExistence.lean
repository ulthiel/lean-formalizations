/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisModels
public import Ulthiel.ComplexReflectionGroup.Classification.Lattice

/-!
# The groups `O₁` and `O₂` exist

Let `V` have a quaternionic frame `(a, f)`, `dim_ℂ V = 4`. The reflections with eigenvalue `ω`
whose roots have coordinates in `Witting.o1Set` (resp. `Witting.o2Set`) generate a primitive
symplectic reflection group (`OrderThree.IsQFrame.wGroup_spec`). Conversely, a primitive
symplectic reflection group all of whose reflections have order three is one of these two groups
in a suitable frame (`OrderThree.eq_wGroup`), since by `OrderThree.roots_eq_o1_or_o2` its roots
are those of `O₁` or `O₂`.

Used for the classification in rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). Cohen takes `O₁` and `O₂` from the
lists of primitive linear groups of degree four (proof of [Coh80, Proposition 4.1]); the arguments
here are our own.

*Finiteness.* Let `E = ℤ[ω]` and `θ = 1 + 2ω`. The `E`-lattice `L ⊆ E⁴` of vectors that are
congruent modulo `θ` to a word of the tetracode, spanned modulo `θ E⁴` by `g₁ = (0, 1, -1, -1)` and
`g₂ = (1, 1, 1, 0)`, has all inner products in `θ E`, since the tetracode is self-orthogonal
(`Witting.cinner_mem_wLat`), and is stable under `J` (`Witting.cJ_mem_wLat`). A reflection with
eigenvalue `ω` or `ω̄` and root `u (θ/3) t`, `|u| = 1`, `t ∈ L`, maps `L` to itself, since
`(ω - 1) θ / 3` and `(ω̄ - 1) θ / 3` lie in `E` (`Witting.crefl_mem_wLat`). The roots of `O₂`
are of this form: they are the images of `a` and `f` under words in `r_a`, `r_b` (`Witting.word_a`,
`Witting.word_f`). Hence both groups permute the finitely many vectors of norm `3` of `L`, which
span `ℂ⁴`.

*Primitivity.* The `ρ` of a reflection `r` with eigenvalue `ζ`, `Re ζ = -1/2`, satisfies
`1 + ρ(r) + ρ(r)² = 3 P_z` for the orthogonal projection `P_z` onto the axis `z` of its root.
Hence a `ρ(G)`-invariant subspace containing a vector `y` with `(z, y) ≠ 0` contains `z`. The axes
of the ten lines of `O₁` span `ℝ⁵` and are pairwise non-orthogonal, so `ρ(G)` is irreducible.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Equiv UnitaryGroup QuaternionicStructure Submodule ComplexReflectionGroup
open scoped InnerProductSpace ComplexConjugate Quaternion

namespace SymplecticReflectionGroup

namespace Witting

theorem ω_eq_omega : ω = omega := rfl

theorem θ_eq_theta : θ = theta := rfl

theorem ω_mem : ω ∈ eisenstein := ⟨0, 1, by simp [ω_eq_omega]⟩

theorem θ_mem : θ ∈ eisenstein := by
  rw [θ_eq_theta, theta]
  exact add_mem (one_mem _) (mul_mem (int_mem_eisenstein 2) ω_mem)

/-- The tetracode generator `g₁ = (0, 1, -1, -1)`. -/
def tg₁ : Fin 4 → ℂ := ![0, 1, -1, -1]

/-- The tetracode generator `g₂ = (1, 1, 1, 0)`. -/
def tg₂ : Fin 4 → ℂ := ![1, 1, 1, 0]

/-- The `E`-lattice of vectors congruent modulo `θ` to the tetracode. -/
def wLat : Set (Fin 4 → ℂ) :=
  {x | ∃ c₁ ∈ eisenstein, ∃ c₂ ∈ eisenstein, ∃ y : Fin 4 → ℂ, (∀ i, y i ∈ eisenstein) ∧
    x = c₁ • tg₁ + c₂ • tg₂ + θ • y}

theorem add_mem_wLat {x x' : Fin 4 → ℂ} (hx : x ∈ wLat) (hx' : x' ∈ wLat) : x + x' ∈ wLat := by
  obtain ⟨c₁, h₁, c₂, h₂, y, hy, rfl⟩ := hx
  obtain ⟨d₁, k₁, d₂, k₂, y', hy', rfl⟩ := hx'
  refine ⟨c₁ + d₁, add_mem h₁ k₁, c₂ + d₂, add_mem h₂ k₂, y + y', fun i => add_mem (hy i) (hy' i),
    ?_⟩
  simp only [add_smul, smul_add]; abel

theorem smul_mem_wLat {c : ℂ} (hc : c ∈ eisenstein) {x : Fin 4 → ℂ} (hx : x ∈ wLat) :
    c • x ∈ wLat := by
  obtain ⟨c₁, h₁, c₂, h₂, y, hy, rfl⟩ := hx
  refine ⟨c * c₁, mul_mem hc h₁, c * c₂, mul_mem hc h₂, c • y, fun i => mul_mem hc (hy i), ?_⟩
  simp only [smul_add, smul_smul, mul_comm c θ]

theorem θ_smul_mem_wLat {y : Fin 4 → ℂ} (hy : ∀ i, y i ∈ eisenstein) : θ • y ∈ wLat :=
  ⟨0, zero_mem _, 0, zero_mem _, y, hy, by simp⟩

theorem cinner_mem_of_mem {x y : Fin 4 → ℂ} (hx : ∀ i, x i ∈ eisenstein)
    (hy : ∀ i, y i ∈ eisenstein) : cinner x y ∈ eisenstein :=
  sum_mem fun i _ => mul_mem (conj_mem_eisenstein _ (hx i)) (hy i)

theorem tg₁_mem : ∀ i, tg₁ i ∈ eisenstein := fun i => by
  fin_cases i <;> simp [tg₁, one_mem, zero_mem]

theorem tg₂_mem : ∀ i, tg₂ i ∈ eisenstein := fun i => by
  fin_cases i <;> simp [tg₂, one_mem, zero_mem]

theorem conj_θ' : conj θ = -θ := conj_θ

/-- **The tetracode is self-orthogonal:** inner products of `L` lie in `θ E`. -/
theorem cinner_mem_wLat {x x' : Fin 4 → ℂ} (hx : x ∈ wLat) (hx' : x' ∈ wLat) :
    ∃ e ∈ eisenstein, cinner x x' = θ * e := by
  obtain ⟨c₁, h₁, c₂, h₂, y, hy, rfl⟩ := hx
  obtain ⟨d₁, k₁, d₂, k₂, y', hy', rfl⟩ := hx'
  have hc₁ := conj_mem_eisenstein _ h₁
  have hc₂ := conj_mem_eisenstein _ h₂
  refine ⟨-θ * (conj c₁ * d₁ + conj c₂ * d₂) + conj c₁ * cinner tg₁ y' + conj c₂ * cinner tg₂ y' -
    (cinner y tg₁ * d₁ + cinner y tg₂ * d₂) - θ * cinner y y', ?_, ?_⟩
  · have := cinner_mem_of_mem tg₁_mem hy'
    have := cinner_mem_of_mem tg₂_mem hy'
    have := cinner_mem_of_mem hy tg₁_mem
    have := cinner_mem_of_mem hy tg₂_mem
    have := cinner_mem_of_mem hy hy'
    have := θ_mem
    apply_rules [add_mem, sub_mem, mul_mem, neg_mem]
  · have hθ := θ_sq
    simp [cinner, Fin.sum_univ_four, tg₁, tg₂, conj_θ']
    ring_nf
    simp only [hθ]
    ring

/-- **`L` is stable under `J`.** -/
theorem cJ_mem_wLat {x : Fin 4 → ℂ} (hx : x ∈ wLat) : cJ x ∈ wLat := by
  obtain ⟨c₁, h₁, c₂, h₂, y, hy, rfl⟩ := hx
  have hc₁ := conj_mem_eisenstein _ h₁
  have hc₂ := conj_mem_eisenstein _ h₂
  refine ⟨conj c₁ + 2 * conj c₂, ?_, 2 * conj c₁ + 2 * conj c₂, ?_,
    conj c₁ • ![θ, θ, 0, 0] + conj c₂ • ![θ, θ, 0, -θ] - cJ y, fun i => ?_, ?_⟩
  · exact add_mem hc₁ (mul_mem (int_mem_eisenstein 2) hc₂)
  · exact add_mem (mul_mem (int_mem_eisenstein 2) hc₁) (mul_mem (int_mem_eisenstein 2) hc₂)
  · have := θ_mem
    have hJ : ∀ i, cJ y i ∈ eisenstein := fun i => by
      fin_cases i <;> simp only [cJ, Fin.isValue] <;>
        first | exact neg_mem (conj_mem_eisenstein _ (hy _)) | exact conj_mem_eisenstein _ (hy _)
    fin_cases i <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
      apply_rules [add_mem, sub_mem, mul_mem, neg_mem, zero_mem, hJ]
  · have hθ := θ_sq
    funext i
    fin_cases i <;>
      simp [cJ, tg₁, tg₂, conj_θ'] <;> ring_nf <;> simp only [hθ] <;> ring

theorem cinner_smul_right (c : ℂ) (x z : Fin 4 → ℂ) : cinner x (c • z) = c * cinner x z := by
  simp only [cinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem crefl_smul (ζ : ℂ) (x : Fin 4 → ℂ) (c : ℂ) (z : Fin 4 → ℂ) :
    crefl ζ x (c • z) = c • crefl ζ x z := by
  simp only [crefl, cinner_smul_right, smul_add, smul_smul]
  congr 2 <;> ring_nf

theorem mul_conj_of_norm {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

theorem coeff_ω : (ω - 1) * θ / 3 = -1 - ω := by
  simp only [θ]; linear_combination (2 / 3 : ℂ) * ω_sq

theorem coeff_conj_ω : (conj ω - 1) * θ / 3 = -ω := by
  simp only [θ, conj_ω]; linear_combination (-2 / 3 : ℂ) * ω_sq

/-- **The reflections preserve `L`.** A reflection with eigenvalue `ω` or `ω̄` and root
`u (θ/3) t`, `|u| = 1`, `t ∈ L`, maps `L` to itself. -/
theorem crefl_mem_wLat {ζ : ℂ} (hζ : ζ = ω ∨ ζ = conj ω) {u : ℂ} (hu : ‖u‖ = 1)
    {t : Fin 4 → ℂ} (ht : t ∈ wLat) {z : Fin 4 → ℂ} (hz : z ∈ wLat) :
    crefl ζ ((u * (θ / 3)) • t) z ∈ wLat := by
  obtain ⟨e, he, hte⟩ := cinner_mem_wLat ht hz
  obtain ⟨e', he', hte'⟩ := cinner_mem_wLat (cJ_mem_wLat ht) hz
  have huu := mul_conj_of_norm hu
  have hθ := θ_sq
  have key : crefl ζ ((u * (θ / 3)) • t) z =
      z + (((ζ - 1) * θ / 3) * e) • t + (((conj ζ - 1) * θ / 3) * e') • cJ t := by
    have c1 : (ζ - 1) * (conj (u * (θ / 3)) * (θ * e)) * (u * (θ / 3)) = (ζ - 1) * θ / 3 * e := by
      simp only [_root_.map_mul, map_div₀, conj_θ', map_ofNat]
      linear_combination (-(ζ - 1) * θ ^ 3 * e / 9) * huu + (-(ζ - 1) * θ * e / 9) * hθ
    have c2 : (conj ζ - 1) * (conj (conj (u * (θ / 3))) * (θ * e')) * conj (u * (θ / 3)) =
        (conj ζ - 1) * θ / 3 * e' := by
      simp only [Complex.conj_conj, _root_.map_mul, map_div₀, conj_θ', map_ofNat, _root_.map_neg]
      linear_combination (-(conj ζ - 1) * θ ^ 3 * e' / 9) * huu +
        (-(conj ζ - 1) * θ * e' / 9) * hθ
    rw [crefl, cJ_smul, cinner_smul_left, cinner_smul_left, hte, hte', smul_smul, smul_smul, c1,
      c2]
  have hω := ω_mem
  have h1 : (ζ - 1) * θ / 3 ∈ eisenstein := by
    rcases hζ with rfl | rfl
    · rw [coeff_ω]; apply_rules [sub_mem, neg_mem, one_mem]
    · rw [coeff_conj_ω]; exact neg_mem hω
  have h2 : (conj ζ - 1) * θ / 3 ∈ eisenstein := by
    rcases hζ with rfl | rfl
    · rw [coeff_conj_ω]; exact neg_mem hω
    · rw [Complex.conj_conj, coeff_ω]; apply_rules [sub_mem, neg_mem, one_mem]
  rw [key]
  exact add_mem_wLat (add_mem_wLat hz (smul_mem_wLat (mul_mem h1 he) ht))
    (smul_mem_wLat (mul_mem h2 he') (cJ_mem_wLat ht))

/-- `t₀ = -θ e₀ ∈ L`, the lattice vector on the root `a = e₀`. -/
noncomputable def t₀ : Fin 4 → ℂ := ![-θ, 0, 0, 0]

/-- `t₂ = -θ e₂ ∈ L`, the lattice vector on `f = e₂`. -/
noncomputable def t₂ : Fin 4 → ℂ := ![0, 0, -θ, 0]

theorem t₀_mem : t₀ ∈ wLat := by
  have : t₀ = θ • ![-1, 0, 0, 0] := by funext i; fin_cases i <;> simp [t₀]
  rw [this]
  exact θ_smul_mem_wLat fun i => by fin_cases i <;> simp [one_mem, zero_mem]

theorem t₂_mem : t₂ ∈ wLat := by
  have : t₂ = θ • ![0, 0, -1, 0] := by funext i; fin_cases i <;> simp [t₂]
  rw [this]
  exact θ_smul_mem_wLat fun i => by fin_cases i <;> simp [one_mem, zero_mem]

theorem e₀_eq : (![1, 0, 0, 0] : Fin 4 → ℂ) = (1 * (θ / 3)) • t₀ := by
  have hθ := θ_sq
  funext i; fin_cases i
  · simp [t₀]; linear_combination (1 / 3 : ℂ) * hθ
  all_goals simp [t₀]

theorem bvec_eq : bvec = (1 * (θ / 3)) • tg₂ := by
  rw [one_mul]; rfl

theorem t₀_eq : t₀ = (-θ) • ![1, 0, 0, 0] := by funext i; fin_cases i <;> simp [t₀]

theorem t₂_eq : t₂ = (-θ) • ![0, 0, 1, 0] := by funext i; fin_cases i <;> simp [t₂]

theorem word_mem (T : Fin 10) {z : Fin 4 → ℂ} (hz : z ∈ wLat) : word T z ∈ wLat := by
  have hra : ∀ z ∈ wLat, ra z ∈ wLat := fun z hz => by
    rw [ra, e₀_eq]; exact crefl_mem_wLat (Or.inl rfl) (by simp) t₀_mem hz
  have hrb : ∀ z ∈ wLat, rb z ∈ wLat := fun z hz => by
    rw [rb, bvec_eq]; exact crefl_mem_wLat (Or.inl rfl) (by simp) (⟨0, zero_mem _, 1, one_mem _, 0,
      fun _ => zero_mem _, by simp⟩) hz
  have hrbi : ∀ z ∈ wLat, rbi z ∈ wLat := fun z hz => by
    rw [rbi, bvec_eq]; exact crefl_mem_wLat (Or.inr rfl) (by simp) (⟨0, zero_mem _, 1, one_mem _, 0,
      fun _ => zero_mem _, by simp⟩) hz
  fin_cases T <;> simp only [word] <;>
    simp <;> apply_rules [hra, hrb, hrbi]

theorem word_smul (T : Fin 10) (c : ℂ) (z : Fin 4 → ℂ) : word T (c • z) = c • word T z := by
  fin_cases T <;> simp [word, ra, rb, rbi, crefl_smul]

theorem uline_mem (T : Fin 10) : uline T ∈ eisenstein := by
  have := ω_mem
  fin_cases T <;> simp [uline] <;> apply_rules [neg_mem, add_mem, sub_mem, one_mem]

/-- The ten lines of `O₁` lie in `L`. -/
theorem line_mem (T : Fin 10) : line T ∈ wLat := by
  have hθ := θ_sq
  have e : word T t₀ = uline T • line T := by
    rw [t₀_eq, word_smul, word_a, smul_smul]
    congr 1; linear_combination (-uline T / 3) * hθ
  have hl : line T = conj (uline T) • word T t₀ := by
    rw [e, smul_smul, mul_comm, mul_conj_of_norm (norm_uline T), one_smul]
  rw [hl]
  exact smul_mem_wLat (conj_mem_eisenstein _ (uline_mem T)) (word_mem T t₀_mem)

/-- The ten further lines of `O₂` lie in `L`. -/
theorem eline_mem (T : Fin 10) : eline T ∈ wLat := by
  have hθ := θ_sq
  have e : word T t₂ = eline T := by
    rw [t₂_eq, word_smul, word_f, smul_smul]
    convert one_smul ℂ (eline T) using 2; linear_combination (-1 / 3 : ℂ) * hθ
  rw [← e]
  exact word_mem T t₂_mem

/-- **The roots of `O₂` lie in `L` up to the factor `u θ/3`.** -/
theorem exists_of_mem_o2Set {z : Fin 4 → ℂ} (hz : z ∈ o2Set) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ t ∈ wLat, z = (u * (θ / 3)) • t := by
  rcases hz with ⟨T, u, hu, rfl | rfl⟩ | ⟨T, u, hu, rfl | rfl⟩
  · exact ⟨u, hu, _, line_mem T, rfl⟩
  · exact ⟨u, hu, _, cJ_mem_wLat (line_mem T), rfl⟩
  · exact ⟨u, hu, _, eline_mem T, rfl⟩
  · exact ⟨u, hu, _, cJ_mem_wLat (eline_mem T), rfl⟩

/-! ### The axes of the ten lines -/

/-- The signs relating `Φ` to the axis map. -/
def sgn5 : Fin 5 → ℝ := ![1, 1, -1, 1, -1]

/-- The axes of the roots `(θ/3) T` of the ten lines. -/
noncomputable def wline (T : Fin 10) : Fin 5 → ℝ := fun k => sgn5 k * vline T k / 3

/-- **The axes form a tight frame:** `∑_T (w_T, y) w_T = 2 y`. -/
theorem sum_dot_wline (y : Fin 5 → ℝ) : ∑ T, dot (wline T) y • wline T = (2 : ℝ) • y := by
  have h3 := sqrt3_sq
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, wline, sgn5,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vline]
  fin_cases l <;> simp <;> ring_nf <;> simp only [h3] <;> ring

/-- **The axes are pairwise non-orthogonal:** `(w_T, w_S) = g_{TS}/3`. -/
theorem dot_wline (T S : Fin 10) : dot (wline T) (wline S) = gram3 T S / 3 := by
  have h3 := sqrt3_sq
  simp only [dot, Fin.sum_univ_five, wline, sgn5]
  fin_cases T <;> fin_cases S <;> simp [vline, gram3] <;> ring_nf <;> simp only [h3] <;> norm_num

theorem dot_wline_ne_zero (T S : Fin 10) : dot (wline T) (wline S) ≠ 0 := by
  rw [dot_wline]
  by_cases hTS : S = T
  · rw [hTS, gram3_self]; norm_num
  · have := abs_gram3 T S hTS
    intro h0
    have : (gram3 T S : ℚ) = 0 := by exact_mod_cast (by linarith : (gram3 T S : ℝ) = 0)
    simp_all

end Witting

namespace OrderThree

open Witting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The quaternion `z₀ + z₁ j`. -/
def qOf (z w : ℂ) : ℍ[ℝ] := ⟨z.re, z.im, w.re, w.im⟩

theorem axis_qOf (z : Fin 4 → ℂ) :
    axis ![qOf (z 0) (z 1), qOf (z 2) (z 3)] = fun k => sgn5 k * phi z k := by
  funext k
  fin_cases k <;>
    simp [axis, qOf, phi, pD, pA, pB, sgn5, Quaternion.normSq_def', Complex.sq_norm,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- **The axis map in complex coordinates:** `axis = sgn ⊙ Φ`. -/
theorem axis_qcrd (a f v : V) :
    axis (qcrd J a f v) = fun k => sgn5 k * phi (crd J a f v) k := by
  rw [← axis_qOf]
  rfl

theorem dot_sub_left (y y' z : Fin 5 → ℝ) : dot (y - y') z = dot y z - dot y' z := by
  rw [dot_comm, dot_sub_right, dot_comm z, dot_comm z]

variable [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
/-- **`ρ` of a reflection of order three.** If `Re ζ = -1/2`, then `1 + ρ(r) + ρ(r)² = 3 P_z` for
the orthogonal projection `P_z` onto the axis `z` of the root. -/
theorem IsQFrame.rho_sq_add {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ x, J (r x) = r (J x)) {b : V} {ζ : ℂ}
    (hq : IsQRoot J r b ζ) (hζ : ζ.re = -1 / 2) (y : Fin 5 → ℝ) :
    rho (qmat J a f r) (rho (qmat J a f r) y) + rho (qmat J a f r) y + y =
      (3 * dot (axis (qcrd J a f b)) y) • axis (qcrd J a f b) := by
  set R := rho (qmat J a f r)
  set z := axis (qcrd J a f b)
  have hz : dot z z = 1 := h.dot_axis_self hV hq.1
  have hq' : ∀ y, dot (R y) y = dot z y ^ 2 + -1 / 2 * (dot y y - dot z y ^ 2) := fun y => by
    rw [← hζ]; exact h.dot_rho_isQRoot hV hr hq y
  have horth : ∀ y y', dot (R y) (R y') = dot y y' := h.dot_rho hV hr
  have pol : ∀ x y, dot (R x) y + dot (R y) x = 3 * dot z x * dot z y - dot x y := by
    intro x y
    have e := hq' (x + y)
    have ex := hq' x
    have ey := hq' y
    have hc := dot_comm y x
    simp only [_root_.map_add, dot_add_left, dot_add_right] at e
    linear_combination e - ex - ey - (1 / 2 : ℝ) * hc
  have hRz : R z = z := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dot_self
    rw [dot_sub_left, dot_sub_right, dot_sub_right, horth, hq' z, hz, dot_comm z (R z), hq' z, hz]
    ring
  have hzR : ∀ y, dot z (R y) = dot z y := fun y => by
    rw [show dot z (R y) = dot (R z) (R y) by rw [hRz], horth]
  rw [← sub_eq_zero]
  apply eq_zero_of_dot_self
  set w := R (R y) + R y + y - (3 * dot z y) • z
  have hw : ∀ x, dot w x = 0 := fun x => by
    have e := pol (R y) x
    rw [horth, hzR] at e
    simp only [w, dot_sub_left, dot_add_left, dot_smul_left]
    linear_combination e + dot_comm y x
  exact hw w

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] h hV in
theorem eq_zero_of_dot_span {ι : Type*} {z : ι → Fin 5 → ℝ}
    (hspan : ∀ y, y ∈ span ℝ (Set.range z)) {y : Fin 5 → ℝ} (hy : ∀ i, dot (z i) y = 0) :
    y = 0 := by
  have hle : span ℝ (Set.range z) ≤ LinearMap.ker (dotB.flip y) :=
    span_le.mpr fun _ ⟨i, e⟩ => by rw [← e]; exact hy i
  have := hle (hspan y)
  rw [LinearMap.mem_ker, LinearMap.flip_apply, dotB_apply] at this
  exact eq_zero_of_dot_self this

omit [FiniteDimensional ℂ V] in
/-- **Irreducibility from reflections of order three.** If `G` contains reflections with
eigenvalues of real part `-1/2` whose axes `zᵢ` span `ℝ⁵` and are pairwise non-orthogonal, then
`ρ(G)` is irreducible. -/
theorem IsQFrame.irreducible_of_order_three {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ι : Type*}
    {b : ι → V} (hrefl : ∀ i, ∃ g ∈ G, (∀ x, J (g x) = g (J x)) ∧ ∃ ζ : ℂ,
      IsQRoot J g (b i) ζ ∧ ζ.re = -1 / 2)
    (hspan : ∀ y, y ∈ span ℝ (Set.range fun i => axis (qcrd J a f (b i))))
    (hne : ∀ i j, dot (axis (qcrd J a f (b i))) (axis (qcrd J a f (b j))) ≠ 0)
    (U : Submodule ℝ (Fin 5 → ℝ)) (hU : ∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  set z := fun i => axis (qcrd J a f (b i))
  -- an invariant subspace containing `y` with `(zᵢ, y) ≠ 0` contains `zᵢ`
  have step : ∀ i, ∀ y ∈ U, dot (z i) y ≠ 0 → z i ∈ U := by
    intro i y hy hzy
    obtain ⟨g, hg, hgJ, ζ, hq, hζ⟩ := hrefl i
    have e := h.rho_sq_add hV hgJ hq hζ y
    have hmem : (3 * dot (z i) y) • z i ∈ U := by
      rw [← e]
      exact add_mem (add_mem (hU g hg _ (hU g hg y hy)) (hU g hg y hy)) hy
    have := U.smul_mem (3 * dot (z i) y)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff U).mp h0
  obtain ⟨i, hi⟩ : ∃ i, dot (z i) y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy0 (eq_zero_of_dot_span hspan hall)
  have hzi := step i y hy hi
  refine eq_top_iff.mpr fun x _ => (span_le.mpr ?_) (hspan x)
  rintro _ ⟨j, rfl⟩
  exact step j _ hzi (by rw [dot_comm]; exact hne i j)

omit h hV

/-! ### The groups -/

/-- The group generated by the reflections with eigenvalue `ω` whose roots have coordinates in
`S`. -/
noncomputable def wGroup (J : QuaternionicStructure V) (a f : V) (S : Set (Fin 4 → ℂ)) :
    Subgroup (V ≃ₗᵢ[ℂ] V) :=
  Subgroup.closure {r | ∃ b : V, ∃ hb : ‖b‖ = 1, crd J a f b ∈ S ∧ r = zreflIso J hb norm_ω}

theorem wGroup_comm {S : Set (Fin 4 → ℂ)} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ wGroup J a f S) (x : V) :
    J (g x) = g (J x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem r hr =>
    obtain ⟨b, hb, -, rfl⟩ := hr
    exact zreflIso_comm hb norm_ω x
  | one => rfl
  | mul g g' _ _ hg hg' =>
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]; rw [hg, hg']
  | inv g _ hg => exact symm_comm (fun x => hg x) x

/-- The lattice `L` in the coordinates of the frame. -/
def wLatV (J : QuaternionicStructure V) (a f : V) : Set V := {v | crd J a f v ∈ wLat}

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.isIntegralLattice_wLatV (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    IsIntegralLattice eisenstein (wLatV J a f) where
  add_mem u hu v hv := by
    show crd J a f (u + v) ∈ wLat
    rw [crd_add]; exact add_mem_wLat hu hv
  smul_mem c hc v hv := by
    show crd J a f (c • v) ∈ wLat
    rw [crd_smul]; exact smul_mem_wLat hc hv
  inner_mem u hu v hv := by
    obtain ⟨e, he, hte⟩ := cinner_mem_wLat hu hv
    rw [h.inner_eq hV, hte]
    exact mul_mem θ_mem he

/-- The unitary maps preserving a set and its complement. -/
def setStab (Λ : Set V) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | ∀ v, v ∈ Λ ↔ g v ∈ Λ}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hg hg' v => (hg' v).trans (hg _)
  inv_mem' := fun {g} hg v => by
    have := hg (g⁻¹ v)
    rw [show g (g⁻¹ v) = v from g.apply_symm_apply v] at this
    exact this.symm

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.crd_sum (h : IsQFrame J a f) (c : Fin 4 → ℂ) :
    crd J a f (∑ j, c j • qframe J a f j) = c := by
  funext i
  simp only [crd, inner_sum, inner_smul_right, orthonormal_iff_ite.mp h.orthonormal]
  simp

/-- **The stabilizer of `L` is finite:** it permutes the finitely many vectors of norm `3` of
`L`, among which are the vectors `θ eᵢ` of a basis. -/
theorem IsQFrame.finite_setStab (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    Finite (setStab (wLatV J a f)) := by
  set Λ := wLatV J a f
  have hΛ := h.isIntegralLattice_wLatV hV
  set S3 := {v | v ∈ Λ ∧ inner ℂ v v = ((3 : ℝ) : ℂ)}
  have hS3 : S3.Finite := finite_of_inner_self_eq hΛ one_le_of_mem_eisenstein 3
  have := hS3.to_subtype
  let F : setStab Λ → (S3 → S3) := fun g s =>
    ⟨g.1 s, (g.2 s).mp s.2.1, by rw [LinearIsometryEquiv.inner_map_map]; exact s.2.2⟩
  refine Finite.of_injective F fun g g' hgg => ?_
  have hθ0 : θ ≠ 0 := θ_eq_theta ▸ theta_ne_zero
  have hbasis : ∀ i, θ • qframe J a f i ∈ S3 := fun i => by
    refine ⟨?_, ?_⟩
    · show crd J a f (θ • qframe J a f i) ∈ wLat
      rw [crd_smul, h.crd_qframe]
      exact θ_smul_mem_wLat fun l => by by_cases hl : l = i <;> simp [hl, one_mem, zero_mem]
    · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp h.orthonormal]
      simp only [↓reduceIte, mul_one, conj_θ']
      have := θ_sq
      push_cast
      linear_combination -this
  have hval : ∀ i, g.1 (qframe J a f i) = g'.1 (qframe J a f i) := fun i => by
    have := congrArg Subtype.val (congrFun hgg ⟨_, hbasis i⟩)
    simp only [F, _root_.map_smul] at this
    exact smul_right_injective V hθ0 this
  apply Subtype.ext
  apply LinearIsometryEquiv.toLinearEquiv_injective
  refine (h.basis hV).toBasis.ext' fun i => ?_
  rw [OrthonormalBasis.coe_toBasis, h.basis_apply]
  exact hval i

/-- The reflections whose roots lie in `L` up to `u θ/3` preserve `L`. -/
theorem IsQFrame.zreflIso_mem_setStab (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {b : V}
    (hb : ‖b‖ = 1) (hbS : crd J a f b ∈ o2Set) :
    zreflIso J hb norm_ω ∈ setStab (wLatV J a f) := by
  set r := zreflIso J hb norm_ω
  have hq := isQRoot_zreflIso (J := J) hb norm_ω
  obtain ⟨u, hu, t, ht, hbt⟩ := exists_of_mem_o2Set hbS
  have fwd : ∀ v ∈ wLatV J a f, r v ∈ wLatV J a f := fun v hv => by
    show crd J a f (r v) ∈ wLat
    rw [h.crd_refl hV hq, hbt]
    exact crefl_mem_wLat (Or.inl rfl) hu ht hv
  have h3 : r ^ 3 = 1 := by
    have := hq.pow 3
    rw [ω_cube] at this
    exact this.eq_one
  intro v
  refine ⟨fwd v, fun hv => ?_⟩
  have e : v = r (r (r v)) := by
    have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g v) h3
    simpa [pow_succ] using this.symm
  rw [e]
  exact fwd _ (fwd _ hv)

omit [FiniteDimensional ℂ V] in
theorem nsq_smul (c : ℂ) (z : Fin 4 → ℂ) : nsq (c • z) = ‖c‖ ^ 2 * nsq z := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

omit [FiniteDimensional ℂ V] in
theorem phi_smul (c : ℂ) (z : Fin 4 → ℂ) : phi (c • z) = ‖c‖ ^ 2 • phi z := by
  funext k
  fin_cases k
  · simp only [phi, pD, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simp; ring
  all_goals
    simp [phi, pD, pA, pB, Complex.mul_re, Complex.mul_im]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring

theorem ω_ne_one : ω ≠ 1 := fun e => by
  have := congrArg Complex.re e
  rw [ω_re] at this; norm_num at this

/-- **Existence of `O₁` and `O₂`.** The reflections with eigenvalue `ω` whose roots have
coordinates in `o1Set`, resp. `o2Set`, generate a primitive symplectic reflection group. -/
theorem IsQFrame.wGroup_spec (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {S : Set (Fin 4 → ℂ)}
    (hS : S = o1Set ∨ S = o2Set) :
    IsSymplecticReflectionGroup J (wGroup J a f S) ∧
      Module.End.IsPrimitive (linMaps (wGroup J a f S : Set (V ≃ₗᵢ[ℂ] V))) := by
  have h1 : o1Set ⊆ S := by rcases hS with rfl | rfl; exacts [le_rfl, Set.subset_union_left]
  have h2 : S ⊆ o2Set := by rcases hS with rfl | rfl; exacts [Set.subset_union_left, le_rfl]
  set G := wGroup J a f S
  have hle : G ≤ setStab (wLatV J a f) := (Subgroup.closure_le _).mpr fun r hr => by
    obtain ⟨b, hb, hbS, rfl⟩ := hr
    exact h.zreflIso_mem_setStab hV hb (h2 hbS)
  have hfin : Finite G := by
    have := h.finite_setStab hV
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have hSRG : IsSymplecticReflectionGroup J G := by
    refine ⟨hfin, fun g hg => wGroup_comm hg, le_antisymm
      ((Subgroup.closure_le G).mpr fun g hg => hg.1) ((Subgroup.closure_le _).mpr ?_)⟩
    rintro r ⟨b, hb, hbS, rfl⟩
    exact Subgroup.subset_closure ⟨Subgroup.subset_closure ⟨b, hb, hbS, rfl⟩,
      isSymplecticReflection_zreflIso hb norm_ω ω_ne_one (n := 3) (by norm_num) ω_cube⟩
  -- the roots `(θ/3) T` of the ten lines
  set bT : Fin 10 → V := fun T => ∑ j, ((θ / 3) • line T) j • qframe J a f j
  have hcrd : ∀ T, crd J a f (bT T) = (θ / 3) • line T := fun T => h.crd_sum _
  have hnorm : ∀ T, ‖bT T‖ = 1 := fun T => by
    have e := h.nsq_crd hV (bT T)
    rw [hcrd, nsq_smul, sq_norm_θ3, nsq_line] at e
    have : ‖bT T‖ ^ 2 = 1 ^ 2 := by rw [← e]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp this
  have hax : ∀ T, axis (qcrd J a f (bT T)) = wline T := fun T => by
    rw [axis_qcrd, hcrd, phi_smul, phi_line, sq_norm_θ3]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, wline]
    ring
  refine ⟨hSRG, h.isPrimitive_of_irreducible hV hSRG
    (h.irreducible_of_order_three hV (b := bT) (fun T => ?_) (fun y => ?_) (fun T S => ?_))⟩
  · refine ⟨zreflIso J (hnorm T) norm_ω, Subgroup.subset_closure ⟨bT T, hnorm T, h1 ?_, rfl⟩,
      zreflIso_comm (hnorm T) norm_ω, ω, isQRoot_zreflIso (hnorm T) norm_ω, ω_re⟩
    exact ⟨T, 1, by simp, Or.inl (by rw [hcrd, one_mul])⟩
  · simp only [hax]
    have e := sum_dot_wline y
    have hy : y = (1 / 2 : ℝ) • ∑ T, dot (wline T) y • wline T := by
      rw [e, smul_smul]; norm_num
    rw [hy]
    exact Submodule.smul_mem _ _ (sum_mem fun T _ => Submodule.smul_mem _ _
      (subset_span ⟨T, rfl⟩))
  · rw [hax, hax]; exact dot_wline_ne_zero T S

omit [FiniteDimensional ℂ V] in
/-- A reflection is determined by its root and eigenvalue. -/
theorem _root_.SymplecticReflectionGroup.IsQRoot.eq_of_isQRoot {r r' : V ≃ₗᵢ[ℂ] V} {b : V} {ζ : ℂ} (hr : IsQRoot J r b ζ)
    (hr' : IsQRoot J r' b ζ) : r = r' :=
  LinearIsometryEquiv.ext fun v => by rw [hr.2.2, hr'.2.2]

/-- **The groups `O₁` and `O₂`.** A primitive symplectic reflection group in dimension four all
of whose reflections have eigenvalues of real part `-1/2` is `wGroup J a f o1Set` or
`wGroup J a f o2Set` in a suitable quaternionic frame. -/
theorem eq_wGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsSymplecticReflectionGroup J G)
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : finrank ℂ V = 4)
    {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a₀ : V} {ζ₀ : ℂ} (hpa : IsQRoot J p a₀ ζ₀)
    (hζ₀ : ζ₀.re = -1 / 2)
    (hall : ∀ r ∈ G, IsSymplecticReflection (linMap r) → ∃ b ζ, IsQRoot J r b ζ ∧ ζ.re = -1 / 2) :
    ∃ a f : V, IsQFrame J a f ∧ (G = wGroup J a f o1Set ∨ G = wGroup J a f o2Set) := by
  have := hG.1
  obtain ⟨a, f, h, hS⟩ := roots_eq_o1_or_o2 hprim hV hG.2.1 hp hpa hζ₀
  have hR : roots J G ζ₀ = roots J G ω := by
    rcases eq_ω_or_conj hpa hζ₀ with e | e
    · rw [e]
    · rw [e, roots_conj]
  rw [hR] at hS
  refine ⟨a, f, h, ?_⟩
  -- `G` is generated by the reflections with eigenvalue `ω` and roots in `roots J G ω`
  suffices key : ∀ S, crd J a f '' roots J G ω = S → G = wGroup J a f S by
    rcases hS with e | e
    · exact Or.inl (key _ e)
    · exact Or.inr (key _ e)
  rintro S rfl
  apply le_antisymm
  · have hle : Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} ≤
        wGroup J a f (crd J a f '' roots J G ω) := by
      refine (Subgroup.closure_le _).mpr fun r hrr => ?_
      obtain ⟨hrG, hr⟩ := hrr
      obtain ⟨b, ζ, hq, hζ⟩ := hall r hrG hr
      have hq₀ := isQRoot_zreflIso (J := J) hq.1 norm_ω
      rcases eq_ω_or_conj hq hζ with rfl | rfl
      · exact Subgroup.subset_closure ⟨b, hq.1, ⟨b, ⟨r, hrG, hq⟩, rfl⟩,
          IsQRoot.eq_of_isQRoot hq hq₀⟩
      · have hbω : b ∈ roots J G ω := by rw [← roots_conj]; exact ⟨r, hrG, hq⟩
        have h2 := hq₀.pow 2
        rw [show ω ^ 2 = conj ω by rw [ω_sq, conj_ω]] at h2
        rw [IsQRoot.eq_of_isQRoot hq h2]
        have hgen : zreflIso J hq.1 norm_ω ∈ wGroup J a f (crd J a f '' roots J G ω) :=
          Subgroup.subset_closure ⟨b, hq.1, ⟨b, hbω, rfl⟩, rfl⟩
        exact Subgroup.pow_mem _ hgen 2
    rwa [hG.2.2] at hle
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨b, hb, ⟨b', ⟨q, hqG, hq⟩, hbb'⟩, rfl⟩
    rw [h.crd_injective hV hbb'] at hq
    rw [← IsQRoot.eq_of_isQRoot hq (isQRoot_zreflIso hb norm_ω)]
    exact hqG

end OrderThree

end SymplecticReflectionGroup
