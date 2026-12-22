/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrders

/-!
# The order of `W(H₄)`

We compute the order of the reflection groups of type `H₄` (the group `G₃₀` of Shephard and
Todd), as part of the computation of the orders of the primitive types. Lehrer and Taylor describe
the `60` lines of `H₄` [LT, §7.6.3]. They obtain `|W(H₄)| = 14400` from the quaternions: the roots
of `H₄` form the binary icosahedral group `I`, and `W(H₄)` is the central product `I ∘ I` extended
by an element of order `2` [LT, Theorem 8.35]. We use the order formula
`|W(L)| = |W(L) v| · |W(L_v)|` (`ComplexReflectionGroup.card_lineReflectionGroup`) instead, for a
root `v` orthogonal to a subsystem `H₃`. The count of the lines, the transitivity argument and the
identification of `L_v` are our own.

## The lines

Let `f₀, …, f₃` be an orthonormal basis. The lattice `H₄` (`ComplexReflectionGroup.h4Lattice`) is
the lattice `D₄` over `ℤ[τ]` glued with `½ (-1, 1, √5, -1)`. Its vectors are the vectors
`∑ ((aₗ + bₗ τ)/2) fₗ` with integers `aₗ, bₗ` such that the pairs `(aₗ, bₗ)` are congruent
modulo `2` and satisfy a congruence modulo `4` (`ComplexReflectionGroup.h4CoordVec_mem`,
`ComplexReflectionGroup.exists_h4Coords_of_mem`). For a root, both `∑ (aₗ + bₗ τ)²` and its Galois
conjugate are `8`, which bounds each pair. A finite check
(`ComplexReflectionGroup.H4Coords.classify`) shows that up to sign the roots are the `12` roots
`± fᵢ ± fₘ` of `D₄` and the vectors with coordinates `(√5, 1, 1, 1)/2`, `(τ⁻², τ, τ, τ)/2` and
`(τ², τ⁻¹, τ⁻¹, τ⁻¹)/2`, permuted and with signs; the number of signs `-` is even in the first of
these classes and odd in the other two. They span `12 + 3 · 16 = 60` distinct lines
(`ComplexReflectionGroup.ncard_h4`).

## The order

Two lines of `H₄` that are not orthogonal are at `60°`, `36°` or `72°`, so the product of their
reflections has order `3` or `5`. In a dihedral group of order `2k` with `k` odd the two
generating reflections are conjugate, and `H₄` is indecomposable; hence `W(H₄)` is transitive on
the lines (`ComplexReflectionGroup.isTransitive_h4`). Lehrer and Taylor derive the transitivity
from the quaternions [LT, proof of Theorem 8.35].

The model `h4Lines e₀ e₁ p₀ p₂` contains `H₃ = h3Lines e₀ e₁ p₀` as its lines in
`K = span(e₀, e₁, p₀)` (`ComplexReflectionGroup.h3Lines_eq_inter`). The roots `e₀ - e₁`, `z_A(0)`
and `z_B(0)` of `H₃` are pairwise orthogonal. Since `-1 ∈ W(H₄)`
(`ComplexReflectionGroup.exists_neg_mem_h4`), minus the product of their reflections is a
reflection of `W(H₄)` with root line `Kᗮ`, so `Kᗮ` is spanned by a root `v`
(`ComplexReflectionGroup.exists_root_orth_h3`). The lines orthogonal to `v` are the lines of `H₃`,
and `|W(H₃)| = 120` (`ComplexReflectionGroup.card_h3_of_frame`). As `H₄` is real, the scalars in
the orbit of `v` are `±1`. Hence `|W(H₄)| = 60 · 2 · 120 = 14400`
(`ComplexReflectionGroup.card_of_isPrimGroup_h4`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

section Transitive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- In a group, if `s² = t² = 1` and `(st)^(2j+1) = 1`, then `(st)^j` conjugates `s` to `t`. -/
theorem conj_eq_of_pow_odd {G : Type*} [Group G] {s t : G} (hs : s * s = 1) (ht : t * t = 1)
    {j : ℕ} (hj : (s * t) ^ (2 * j + 1) = 1) : (s * t) ^ j * s * ((s * t) ^ j)⁻¹ = t := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  -- Conjugation by `s` inverts `s t`.
  have hconj : ∀ n : ℕ, s * (s * t) ^ n * s⁻¹ = ((s * t) ^ n)⁻¹ := by
    intro n
    rw [← conj_pow, ← inv_pow]
    congr 1
    rw [mul_inv_rev, hs', ht', ← mul_assoc, hs, one_mul]
  have h1 : (s * t) ^ j * s = s * ((s * t) ^ j)⁻¹ := by
    rw [← hconj j, hs']
    simp only [← mul_assoc, hs, one_mul]
  have h2 : ((s * t) ^ j)⁻¹ * ((s * t) ^ j)⁻¹ = s * t := by
    rw [← mul_inv_rev, ← pow_add, ← two_mul]
    rw [pow_succ, mul_eq_one_iff_eq_inv] at hj
    rw [hj, inv_inv]
  rw [h1, mul_assoc, h2, ← mul_assoc, hs, one_mul]

/-- **Transitivity from odd orders.** If `L` is an indecomposable line system and `r_ℓ r_m` has odd
order for any two lines `ℓ, m` of `L` that are not orthogonal, then `W(L)` is transitive on `L`.
For `3`-systems this is [LT, Theorem 7.10]; there the order is `3`. -/
theorem isTransitive_of_odd {L : Set (Submodule ℂ V)} (hsys : IsLineSystem L)
    (hind : ¬ IsDecomposable L) (hodd : ∀ ℓ ∈ L, ∀ m ∈ L, ¬ ℓ ⟂ m →
      ∃ j : ℕ, (lineReflection ℓ * lineReflection m) ^ (2 * j + 1) = 1) : IsTransitive L := by
  have hstep : ∀ ℓ ∈ L, ∀ m ∈ L, ¬ ℓ ⟂ m → ∃ g ∈ lineReflectionGroup L, ℓ.map (linMap g) = m := by
    intro ℓ hℓ m hm hnortho
    obtain ⟨j, hj⟩ := hodd ℓ hℓ m hm hnortho
    have hs : lineReflection ℓ * lineReflection ℓ = 1 := by
      rw [mul_eq_one_iff_eq_inv, lineReflection_inv]
    have ht : lineReflection m * lineReflection m = 1 := by
      rw [mul_eq_one_iff_eq_inv, lineReflection_inv]
    set g := (lineReflection ℓ * lineReflection m) ^ j
    have hgW : g ∈ lineReflectionGroup L :=
      pow_mem (mul_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ hℓ))
        (Subgroup.subset_closure (Set.mem_image_of_mem _ hm))) j
    refine ⟨g, hgW, eq_of_lineReflection_eq ?_ (hsys m hm) ?_⟩
    · rw [show linMap g = (g.toLinearEquiv : V →ₗ[ℂ] V) from rfl,
        LinearEquiv.finrank_map_eq]
      exact hsys ℓ hℓ
    · rw [lineReflection_map]
      exact conj_eq_of_pow_odd hs ht hj
  intro ℓ hℓ
  by_contra! hnot
  obtain ⟨m₀, hm₀, hm₀'⟩ := hnot
  set O := {m ∈ L | ∃ g ∈ lineReflectionGroup L, ℓ.map (linMap g) = m}
  apply hind
  refine ⟨O, L \ O, ?_, Set.disjoint_sdiff_right, ⟨ℓ, hℓ, 1, Subgroup.one_mem _,
    Submodule.map_id ℓ⟩, ⟨m₀, hm₀, fun ⟨_, g, hg, hgm⟩ => hm₀' g hg hgm⟩, ?_⟩
  · exact Set.union_sdiff_cancel fun m hm => hm.1
  · rintro m ⟨hm, g, hg, hgm⟩ m' ⟨hm', hm'O⟩
    by_contra hnortho
    obtain ⟨g', hg', hg'm⟩ := hstep m hm m' hm' hnortho
    exact hm'O ⟨hm', g' * g, Subgroup.mul_mem _ hg' hg, by rw [map_linMap_mul, hgm, hg'm]⟩

end Transitive

section Coords

/-! ### Coordinates

A vector `∑ ((aₗ + bₗ τ)/2) fₗ` is given by the four pairs `(aₗ, bₗ)` of integers. -/

namespace H4Coords

/-- `a² + b²`, the rational part of `(a + b τ)²`. -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

/-- `2ab + b²`, the coefficient of `τ` in `(a + b τ)²`. -/
def trc (x : ℤ × ℤ) : ℤ := 2 * x.1 * x.2 + x.2 ^ 2

/-- `2a² + 2ab + 3b² = (a + b τ)² + (a + b τ')²`, where `τ' = 1 - τ` is the Galois conjugate. -/
def quad (x : ℤ × ℤ) : ℤ := 2 * x.1 ^ 2 + 2 * x.1 * x.2 + 3 * x.2 ^ 2

/-- The pairs `(a, b)` with `quad (a, b) ≤ 16`. -/
def box : List (ℤ × ℤ) :=
  ((List.range 7).flatMap fun i => (List.range 5).map fun j => ((i : ℤ) - 3, (j : ℤ) - 2)).filter
    fun x => quad x ≤ 16

/-- `x ≡ y` modulo `2`. -/
abbrev SamePar (x y : ℤ × ℤ) : Prop := 2 ∣ x.1 - y.1 ∧ 2 ∣ x.2 - y.2

/-- The congruence modulo `4` satisfied by the vectors of `H₄`. -/
abbrev Cong (x0 x1 x2 x3 : ℤ × ℤ) : Prop :=
  4 ∣ x0.1 + x1.1 + x2.1 + x3.1 - 2 * x0.2 + 2 * x0.1 ∧ 4 ∣ x0.2 + x1.2 + x2.2 + x3.2 - 2 * x0.1

/-- The vector has norm `2`. -/
abbrev RootNorm (x0 x1 x2 x3 : ℤ × ℤ) : Prop :=
  nrm x0 + nrm x1 + nrm x2 + nrm x3 = 8 ∧ trc x0 + trc x1 + trc x2 + trc x3 = 0

/-- The distinguished coordinate in the classes `1, 2, 3`: `√5`, `τ⁻²` and `τ²`. -/
def alpha : Fin 4 → ℤ × ℤ | 0 => (2, 0) | 1 => (-1, 2) | 2 => (2, -1) | 3 => (1, 1)

/-- The other coordinates in the classes `1, 2, 3`: `1`, `τ` and `τ⁻¹`. -/
def beta : Fin 4 → ℤ × ℤ | 0 => (2, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (-1, 1)

/-- The roots of `H₄`. Class `0` consists of `fᵢ + fₘ` for `i < m` and `fᵢ - fₘ` for `i > m`. In
class `k = 1, 2, 3` the coordinate `i` is `αₖ/2` and the others are `±βₖ/2`; for `k = 1` the
signs `-` are at the two coordinates other than `i` and `m` if `m ≠ i`, for `k = 2, 3` they are at
`m` if `m ≠ i` and at all coordinates other than `i` if `m = i`. -/
def coords (k i m l : Fin 4) : ℤ × ℤ :=
  if k = 0 then (if l = i then (2, 0) else if l = m then (if i < m then (2, 0) else (-2, 0))
    else (0, 0))
  else if l = i then alpha k else if (k = 1 ↔ (m ≠ i ∧ l ≠ m)) then -beta k else beta k

/-- The parameters of the roots up to sign. -/
abbrev Canon (k i m : Fin 4) : Prop := k ≠ 0 ∨ i ≠ m

/-- The coordinates are those of `± coords k i m`. -/
abbrev Matches (x0 x1 x2 x3 : ℤ × ℤ) (k i m : Fin 4) : Prop :=
  (x0 = coords k i m 0 ∧ x1 = coords k i m 1 ∧ x2 = coords k i m 2 ∧ x3 = coords k i m 3) ∨
  (x0 = -coords k i m 0 ∧ x1 = -coords k i m 1 ∧ x2 = -coords k i m 2 ∧ x3 = -coords k i m 3)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The roots in coordinates.** Every vector of norm `2` satisfying the congruences is
`± coords k i m`. -/
theorem classify : ∀ x0 ∈ box, ∀ x1 ∈ box, SamePar x1 x0 → ∀ x2 ∈ box, SamePar x2 x0 →
    ∀ x3 ∈ box, SamePar x3 x0 → Cong x0 x1 x2 x3 → RootNorm x0 x1 x2 x3 →
      ∃ k i m, Canon k i m ∧ Matches x0 x1 x2 x3 k i m := by
  decide +kernel

/-- The rational part of `4 (v, w)` for vectors `v, w` with coordinates `c, d`. -/
def dotA (c d : Fin 4 → ℤ × ℤ) : ℤ :=
  (c 0).1 * (d 0).1 + (c 0).2 * (d 0).2 + ((c 1).1 * (d 1).1 + (c 1).2 * (d 1).2) +
    ((c 2).1 * (d 2).1 + (c 2).2 * (d 2).2) + ((c 3).1 * (d 3).1 + (c 3).2 * (d 3).2)

/-- The coefficient of `τ` in `(a + b τ)(a' + b' τ)`. -/
def dotB1 (x y : ℤ × ℤ) : ℤ := x.1 * y.2 + y.1 * x.2 + x.2 * y.2

/-- The coefficient of `τ` in `4 (v, w)`. -/
def dotB (c d : Fin 4 → ℤ × ℤ) : ℤ :=
  dotB1 (c 0) (d 0) + dotB1 (c 1) (d 1) + dotB1 (c 2) (d 2) + dotB1 (c 3) (d 3)

/-- The roots `coords k i m` satisfy the congruences and have norm `2`. -/
theorem coords_spec : ∀ k i m : Fin 4, Canon k i m →
    SamePar (coords k i m 1) (coords k i m 0) ∧ SamePar (coords k i m 2) (coords k i m 0) ∧
    SamePar (coords k i m 3) (coords k i m 0) ∧
    Cong (coords k i m 0) (coords k i m 1) (coords k i m 2) (coords k i m 3) ∧
    RootNorm (coords k i m 0) (coords k i m 1) (coords k i m 2) (coords k i m 3) := by
  decide +kernel

/-- Distinct roots `coords k i m` span distinct lines: `4 (v, w)` is not `± 8`. -/
theorem eq_of_dot : ∀ k i m : Fin 4, Canon k i m → ∀ k' i' m' : Fin 4, Canon k' i' m' →
    dotA (coords k i m) (coords k' i' m') ^ 2 + dotB (coords k i m) (coords k' i' m') ^ 2 = 64 →
    2 * dotA (coords k i m) (coords k' i' m') * dotB (coords k i m) (coords k' i' m') +
      dotB (coords k i m) (coords k' i' m') ^ 2 = 0 → k = k' ∧ i = i' ∧ m = m' := by
  decide +kernel

/-- There are `60` parameters. -/
theorem card_canon :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 × Fin 4 => Canon p.1 p.2.1 p.2.2).card = 60 := by
  decide

theorem quad_nonneg (x : ℤ × ℤ) : 0 ≤ quad x := by
  unfold quad; nlinarith [sq_nonneg (2 * x.1 + x.2), sq_nonneg x.2]

theorem mem_box {x : ℤ × ℤ} (hx : quad x ≤ 16) : x ∈ box := by
  obtain ⟨a, b⟩ := x
  unfold quad at hx
  have hb : b ^ 2 ≤ 6 := by nlinarith [sq_nonneg (2 * a + b)]
  have hb1 : -2 ≤ b := by nlinarith
  have hb2 : b ≤ 2 := by nlinarith
  have ha1 : -3 ≤ a := by nlinarith
  have ha2 : a ≤ 3 := by nlinarith
  revert hx
  interval_cases a <;> interval_cases b <;> decide

end H4Coords

end Coords

section Lines

open H4Coords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {f : Fin 4 → V}

/-- The number `(a + b τ)/2`. -/
noncomputable def tauHalf (x : ℤ × ℤ) : ℂ := ((x.1 : ℂ) + x.2 * tau) / 2

/-- The vector `∑ ((aₗ + bₗ τ)/2) fₗ` with coordinates `c l = (aₗ, bₗ)`. -/
noncomputable def h4CoordVec (f : Fin 4 → V) (c : Fin 4 → ℤ × ℤ) : V := ∑ l, tauHalf (c l) • f l

omit [FiniteDimensional ℂ V] in
theorem h4CoordVec_neg (c : Fin 4 → ℤ × ℤ) : h4CoordVec f (-c) = -h4CoordVec f c := by
  simp only [h4CoordVec, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [tauHalf, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  push_cast; ring

variable (hf : Orthonormal ℂ f)
include hf

omit [FiniteDimensional ℂ V] in
theorem inner_h4CoordVec (c d : Fin 4 → ℤ × ℤ) :
    inner ℂ (h4CoordVec f c) (h4CoordVec f d) = ((dotA c d : ℂ) + dotB c d * tau) / 4 := by
  rw [h4CoordVec, h4CoordVec, hf.inner_sum, Fin.sum_univ_four]
  simp only [tauHalf, map_div₀, map_add, map_mul, map_intCast, conj_tau, map_ofNat, dotA, dotB,
    dotB1]
  push_cast
  linear_combination (((c 0).2 * (d 0).2 + (c 1).2 * (d 1).2 + (c 2).2 * (d 2).2 +
    (c 3).2 * (d 3).2 : ℂ) / 4) * tau_sq

omit [FiniteDimensional ℂ V] in
/-- A vector `h4CoordVec f c` has norm `2` if its coordinates satisfy `RootNorm`. -/
theorem inner_h4CoordVec_self {c : Fin 4 → ℤ × ℤ} (hc : RootNorm (c 0) (c 1) (c 2) (c 3)) :
    inner ℂ (h4CoordVec f c) (h4CoordVec f c) = (2 : ℂ) := by
  rw [inner_h4CoordVec hf]
  have hA : dotA c c = 8 := by rw [← hc.1]; simp only [dotA, nrm]; ring
  have hB : dotB c c = 0 := by rw [← hc.2]; simp only [dotB, dotB1, trc]; ring
  rw [hA, hB]; push_cast; ring

omit [FiniteDimensional ℂ V] hf in
/-- **Vectors of `H₄` in coordinates.** A vector whose coordinates are congruent modulo `2` and
satisfy `Cong` lies in the lattice `H₄`. -/
theorem h4CoordVec_mem {c : Fin 4 → ℤ × ℤ} (h1 : SamePar (c 1) (c 0)) (h2 : SamePar (c 2) (c 0))
    (h3 : SamePar (c 3) (c 0)) (hc : Cong (c 0) (c 1) (c 2) (c 3)) :
    h4CoordVec f c ∈ h4Lattice f := by
  obtain ⟨⟨k1, hk1⟩, ⟨j1, hj1⟩⟩ := h1
  obtain ⟨⟨k2, hk2⟩, ⟨j2, hj2⟩⟩ := h2
  obtain ⟨⟨k3, hk3⟩, ⟨j3, hj3⟩⟩ := h3
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := hc
  set a0 := (c 0).1
  set b0 := (c 0).2
  have ea1 : ((c 1).1 : ℂ) = a0 + 2 * k1 := by exact_mod_cast (by omega : (c 1).1 = a0 + 2 * k1)
  have eb1 : ((c 1).2 : ℂ) = b0 + 2 * j1 := by exact_mod_cast (by omega : (c 1).2 = b0 + 2 * j1)
  have ea2 : ((c 2).1 : ℂ) = a0 + 2 * k2 := by exact_mod_cast (by omega : (c 2).1 = a0 + 2 * k2)
  have eb2 : ((c 2).2 : ℂ) = b0 + 2 * j2 := by exact_mod_cast (by omega : (c 2).2 = b0 + 2 * j2)
  have ea3 : ((c 3).1 : ℂ) = a0 + 2 * k3 := by exact_mod_cast (by omega : (c 3).1 = a0 + 2 * k3)
  have eb3 : ((c 3).2 : ℂ) = b0 + 2 * j3 := by exact_mod_cast (by omega : (c 3).2 = b0 + 2 * j3)
  set x : Fin 4 → ℂ := ![a0 + b0 * tau, k1 + j1 * tau, (k2 + a0 - b0 : ℤ) + (j2 - a0 : ℤ) * tau,
    (k3 + a0 : ℤ) + (j3 + b0 : ℤ) * tau]
  have hx : ∀ l, x l ∈ tauRing := fun l => by
    fin_cases l
    · exact ⟨a0, b0, rfl⟩
    · exact ⟨k1, j1, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  have hX : k1 + (k2 + a0 - b0) + (k3 + a0) + a0 = 2 * t := by omega
  have hY : j1 + (j2 - a0) + (j3 + b0) + b0 = 2 * u := by omega
  refine ⟨∑ l, x l • f l, ⟨x, hx, ⟨t + u * tau, ⟨t, u, rfl⟩, ?_⟩, rfl⟩, a0 + b0 * tau,
    ⟨a0, b0, rfl⟩, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hX' : ((k1 + (k2 + a0 - b0) + (k3 + a0) + a0 : ℤ) : ℂ) = ((2 * t : ℤ) : ℂ) := by rw [hX]
    have hY' : ((j1 + (j2 - a0) + (j3 + b0) + b0 : ℤ) : ℂ) = ((2 * u : ℤ) : ℂ) := by rw [hY]
    push_cast at hX' hY' ⊢
    linear_combination hX' + tau * hY'
  · rw [h4CoordVec, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    fin_cases l <;> simp only [tauHalf, x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;> push_cast
    · ring
    · rw [ea1, eb1]; ring
    · rw [ea2, eb2]; linear_combination (-(b0 : ℂ)) * tau_sq
    · rw [ea3, eb3]; ring

omit [FiniteDimensional ℂ V] in
/-- **Roots of `H₄` in coordinates.** A root of the lattice `H₄` is a vector `h4CoordVec f c` whose
coordinates lie in `box`, are congruent modulo `2`, and satisfy `Cong` and `RootNorm`. -/
theorem exists_h4Coords_of_mem {r : V} (hr : r ∈ latticeRoots (h4Lattice f)) :
    ∃ x0 x1 x2 x3 : ℤ × ℤ, x0 ∈ box ∧ x1 ∈ box ∧ x2 ∈ box ∧ x3 ∈ box ∧ SamePar x1 x0 ∧
      SamePar x2 x0 ∧ SamePar x3 x0 ∧ Cong x0 x1 x2 x3 ∧ RootNorm x0 x1 x2 x3 ∧
      r = h4CoordVec f ![x0, x1, x2, x3] := by
  obtain ⟨⟨_, ⟨x, hx, ⟨d, ⟨D1, D2, rfl⟩, hxd⟩, rfl⟩, c, ⟨P, Q, rfl⟩, rfl⟩, hvv⟩ := hr
  choose X Y hXY using hx
  have hsum : X 0 + X 1 + X 2 + X 3 = 2 * D1 ∧ Y 0 + Y 1 + Y 2 + Y 3 = 2 * D2 := by
    rw [Fin.sum_univ_four, hXY 0, hXY 1, hXY 2, hXY 3] at hxd
    refine eq_of_add_mul_tau ?_
    push_cast
    linear_combination hxd
  set x0 : ℤ × ℤ := (2 * X 0 - P, 2 * Y 0 - Q)
  set x1 : ℤ × ℤ := (2 * X 1 + P, 2 * Y 1 + Q)
  set x2 : ℤ × ℤ := (2 * X 2 - P + 2 * Q, 2 * Y 2 + 2 * P + Q)
  set x3 : ℤ × ℤ := (2 * X 3 - P, 2 * Y 3 - Q)
  have hr : ∑ i, x i • f i +
      ((P : ℂ) + Q * tau) • ∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i • f i =
      h4CoordVec f ![x0, x1, x2, x3] := by
    rw [h4CoordVec, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    fin_cases l <;> simp only [tauHalf, hXY, x0, x1, x2, x3, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> push_cast
    · ring
    · ring
    · linear_combination (Q : ℂ) * tau_sq
    · ring
  rw [hr, inner_h4CoordVec hf] at hvv
  have hAB : dotA ![x0, x1, x2, x3] ![x0, x1, x2, x3] = 8 ∧
      dotB ![x0, x1, x2, x3] ![x0, x1, x2, x3] = 0 := by
    refine eq_of_add_mul_tau ?_
    push_cast
    linear_combination 4 * hvv
  have hN : RootNorm x0 x1 x2 x3 := by
    refine ⟨?_, ?_⟩
    · rw [← hAB.1]; simp only [dotA, nrm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [← hAB.2]; simp only [dotB, dotB1, trc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have hq : quad x0 + quad x1 + quad x2 + quad x3 = 16 := by
    have := hN; unfold RootNorm nrm trc at this; unfold quad; linarith
  have q0 := quad_nonneg x0
  have q1 := quad_nonneg x1
  have q2 := quad_nonneg x2
  have q3 := quad_nonneg x3
  refine ⟨x0, x1, x2, x3, mem_box (by linarith), mem_box (by linarith), mem_box (by linarith),
    mem_box (by linarith), ?_, ?_, ?_, ?_, hN, hr⟩
  · simp only [SamePar, x0, x1]; omega
  · simp only [SamePar, x0, x2]; omega
  · simp only [SamePar, x0, x3]; omega
  · simp only [Cong, x0, x1, x2, x3]; omega

omit [FiniteDimensional ℂ V] hf in
/-- The line of the root `coords k i m`. -/
noncomputable def h4CoordLine (f : Fin 4 → V) (p : Fin 4 × Fin 4 × Fin 4) : Submodule ℂ V :=
  ℂ ∙ h4CoordVec f (coords p.1 p.2.1 p.2.2)

omit [FiniteDimensional ℂ V] in
/-- **The lines of `H₄`** are the lines of the roots `coords k i m`. -/
theorem latticeLines_h4 :
    latticeLines (h4Lattice f) = h4CoordLine f '' {p | Canon p.1 p.2.1 p.2.2} := by
  apply le_antisymm
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, p1, p2, p3, hc, hn, rfl⟩ :=
      exists_h4Coords_of_mem hf hr
    obtain ⟨k, i, m, hkim, hm⟩ := classify x0 h0 x1 h1 p1 x2 h2 p2 x3 h3 p3 hc hn
    refine ⟨(k, i, m), hkim, ?_⟩
    rcases hm with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · have : ![x0, x1, x2, x3] = coords k i m := by
        funext l; fin_cases l <;> simp [e0, e1, e2, e3]
      simp only [h4CoordLine, this]
    · have : ![x0, x1, x2, x3] = -coords k i m := by
        funext l; fin_cases l <;> simp [e0, e1, e2, e3]
      simp only [h4CoordLine, this, h4CoordVec_neg]
      rw [← neg_one_smul ℂ (h4CoordVec f _), span_smul_of_ne_zero (by norm_num)]
  · rintro _ ⟨⟨k, i, m⟩, hp, rfl⟩
    obtain ⟨h1, h2, h3, hc, hn⟩ := coords_spec k i m hp
    exact ⟨_, ⟨h4CoordVec_mem h1 h2 h3 hc, inner_h4CoordVec_self hf hn⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- **`H₄` has `60` lines** [LT, Table D.2]. -/
theorem ncard_h4 : (latticeLines (h4Lattice f)).ncard = 60 := by
  have hinj : Set.InjOn (h4CoordLine f) {p | Canon p.1 p.2.1 p.2.2} := by
    rintro ⟨k, i, m⟩ hp ⟨k', i', m'⟩ hp' h
    have hn := norm_inner_sq_eq_four_of_span_eq
      (inner_h4CoordVec_self hf (coords_spec k i m hp).2.2.2.2)
      (inner_h4CoordVec_self hf (coords_spec k' i' m' hp').2.2.2.2) h
    rw [inner_h4CoordVec hf] at hn
    set A := dotA (coords k i m) (coords k' i' m')
    set B := dotB (coords k i m) (coords k' i' m')
    set z : ℂ := ((A : ℂ) + B * tau) / 4
    have hz : starRingEnd ℂ z = z := by simp [z, conj_tau, map_ofNat]
    have h2 : z * z = 4 := by
      calc z * z = starRingEnd ℂ z * z := by rw [hz]
        _ = 4 := by rw [Complex.conj_mul', ← Complex.ofReal_pow, hn]; norm_num
    have hAB : A ^ 2 + B ^ 2 = 64 ∧ 2 * A * B + B ^ 2 = 0 := by
      refine eq_of_add_mul_tau ?_
      push_cast
      linear_combination 16 * h2 - (B : ℂ) ^ 2 * tau_sq
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_dot k i m hp k' i' m' hp' hAB.1 hAB.2
    rfl
  rw [latticeLines_h4 hf, hinj.ncard_image, ← card_canon, ← Set.ncard_coe_finset]
  congr 1; ext p; simp

/-- **`W(H₄)` is transitive on the lines of `H₄`**: two distinct lines that are not orthogonal are
at `60°`, `36°` or `72°`, so the product of their reflections has order `3` or `5`. Lehrer and
Taylor obtain the transitivity from the quaternions [LT, proof of Theorem 8.35]. -/
theorem isTransitive_h4 : IsTransitive (latticeLines (h4Lattice f)) := by
  refine isTransitive_of_odd isLineSystem_latticeLines (not_isDecomposable_h4Lattice hf) ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hnortho
  beta_reduce at hnortho ⊢
  have hab : inner ℂ a b ≠ 0 := fun h => hnortho ((Submodule.isOrtho_span).mpr fun u hu v hv => by
    rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]; exact h)
  have key := lineReflection_mul_pow_of_inner_self_eq_two ha.2 hb.2
  rcases h4_inner_values hf ha hb with h | h | h | h | h
  · exact absurd (by simpa using h) hab
  · exact ⟨1, key.2.1 h⟩
  · refine ⟨0, ?_⟩
    rw [(norm_inner_sq_le_four ha.2 hb.2).2 h, mul_zero, zero_add, pow_one]
    exact mul_eq_one_iff_eq_inv.mpr (lineReflection_inv _).symm
  · exact ⟨2, key.2.2.2 (Or.inl h)⟩
  · exact ⟨2, key.2.2.2 (Or.inr h)⟩

end Lines

section H3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {e0 e1 u : V}

omit [FiniteDimensional ℂ V] in
/-- The line of `x ∈ K` in `V`, pulled back to `K`, is the line of `x` in `K`. -/
theorem comap_span_subtype {K : Submodule ℂ V} (x : K) : (ℂ ∙ (x : V)).comap K.subtype = ℂ ∙ x := by
  rw [← Submodule.comap_map_eq_of_injective K.injective_subtype (ℂ ∙ x), Submodule.map_span,
    Set.image_singleton]
  rfl

/-- **The order of `W(H₃)` on a frame.** The group generated by the reflections in the lines of
`H₃` on `e₀, e₁, u` has order `120` [LT, Theorem 8.36], also if `e₀, e₁, u` do not span `V`. -/
theorem card_h3_of_frame (hst : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u) :
    Nat.card (lineReflectionGroup (h3Lines e0 e1 u)) = 120 := by
  set K := span ℂ (Set.range ![e0, e1, u])
  set e0' : K := ⟨e0, subset_span ⟨0, rfl⟩⟩
  set e1' : K := ⟨e1, subset_span ⟨1, rfl⟩⟩
  set u' : K := ⟨u, subset_span ⟨2, rfl⟩⟩
  have hst' : IsStarFrame e0' e1' := ⟨by rw [Submodule.coe_inner]; exact hst.e00,
    by rw [Submodule.coe_inner]; exact hst.e11, by rw [Submodule.coe_inner]; exact hst.e01⟩
  have hu' : IsStarDir e0' e1' u' := ⟨by rw [Submodule.coe_inner]; exact hu.uu,
    by rw [Submodule.coe_inner]; exact hu.e0u, by rw [Submodule.coe_inner]; exact hu.e1u⟩
  have hK3 : finrank ℂ K = 3 := by
    rw [finrank_span_eq_card (h3_basis_orthonormal hst hu).linearIndependent, Fintype.card_fin]
  have hrange : Set.range ![e0', e1', u'] = ((↑) : K → V) ⁻¹' Set.range ![e0, e1, u] := by
    ext x
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by fin_cases i <;> rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext (by fin_cases i <;> exact hi)⟩
  have hspan : span ℂ (Set.range ![e0', e1', u']) = ⊤ := by
    rw [hrange]; exact Submodule.span_span_coe_preimage
  have hzA : ∀ s, zA e0 e1 u s = ((zA e0' e1' u' s : K) : V) := fun s => by
    simp [zA, vS, e0', e1', u']
  have hzB : ∀ s, zB e0 e1 u s = ((zB e0' e1' u' s : K) : V) := fun s => by
    simp [zB, vS, e0', e1', u']; abel
  have hsig : ∀ k, e0 - zeta5 ^ k • e1 = ((e0' - zeta5 ^ k • e1' : K) : V) := fun k => by
    simp [e0', e1']
  have hres : restrictLines K (h3Lines e0 e1 u) = h3Lines e0' e1' u' := by
    ext ℓ'
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      beta_reduce
      rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
      · rw [hsig, comap_span_subtype]; exact sig_mem_h3 k
      · rw [hzA, comap_span_subtype]; exact zA_mem_h3 s
      · rw [hzB, comap_span_subtype]; exact zB_mem_h3 s
    · intro hℓ'
      rcases h3_cases hℓ' with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
      · exact ⟨_, sig_mem_h3 k, by beta_reduce; rw [hsig, comap_span_subtype]⟩
      · exact ⟨_, zA_mem_h3 s, by beta_reduce; rw [hzA, comap_span_subtype]⟩
      · exact ⟨_, zB_mem_h3 s, by beta_reduce; rw [hzB, comap_span_subtype]⟩
  have hle : ∀ ℓ ∈ h3Lines e0 e1 u, ℓ ≤ K :=
    h3Lines_le_span (e0 := e0) (e1 := e1) (u := u) (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩)
      (subset_span ⟨2, rfl⟩)
  rw [← card_restrictLines hle, hres]
  exact card_h3 hst' hu' hK3 hspan

end H3

section Order

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **`-1 ∈ W(H₄)`**: it is the product of the reflections in `f₀ ∓ f₁` and `f₂ ∓ f₃`. -/
theorem exists_neg_mem_h4 {f : Fin 4 → V} (hf : Orthonormal ℂ f)
    (hspan : span ℂ (Set.range f) = ⊤) :
    ∃ P ∈ lineReflectionGroup (latticeLines (h4Lattice f)), ∀ v, P v = -v := by
  have ho := orthonormal_iff_ite.mp hf
  set x : Fin 4 → V := ![f 0 - (1 : ℂ) • f 1, f 0 - (-1 : ℂ) • f 1, f 2 - (1 : ℂ) • f 3,
    f 2 - (-1 : ℂ) • f 3]
  have hxL : ∀ i, ℂ ∙ x i ∈ latticeLines (h4Lattice f) := fun i => by
    refine dLines_two_subset_h4 hf ?_
    fin_cases i
    · exact ⟨0, 1, by decide, 1, by norm_num, rfl⟩
    · exact ⟨0, 1, by decide, -1, by norm_num, rfl⟩
    · exact ⟨2, 3, by decide, 1, by norm_num, rfl⟩
    · exact ⟨2, 3, by decide, -1, by norm_num, rfl⟩
  have hxx : ∀ i, inner ℂ (x i) (x i) = (2 : ℂ) := fun i => by
    fin_cases i
    · exact inner_self_sub_smul_eq_two hf (show (0 : Fin 4) ≠ 1 by decide) (by simp)
    · exact inner_self_sub_smul_eq_two hf (show (0 : Fin 4) ≠ 1 by decide) (by simp)
    · exact inner_self_sub_smul_eq_two hf (show (2 : Fin 4) ≠ 3 by decide) (by simp)
    · exact inner_self_sub_smul_eq_two hf (show (2 : Fin 4) ≠ 3 by decide) (by simp)
  set P := lineReflection (ℂ ∙ x 0) * lineReflection (ℂ ∙ x 1) * lineReflection (ℂ ∙ x 2) *
    lineReflection (ℂ ∙ x 3)
  refine ⟨P, ?_, fun v => ?_⟩
  · exact mul_mem (mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 0)))
      (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 1))))
      (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 2))))
      (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 3)))
  · have hv : v = ∑ l, inner ℂ (f l) v • f l := by
      have := (OrthonormalBasis.mk hf hspan.ge).sum_repr' v
      simpa using this.symm
    have hPf : ∀ l, P (f l) = -f l := fun l => by
      simp only [P, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        lineReflection_apply_of_inner_self_eq_two (hxx _)]
      fin_cases l <;> simp [x, inner_sub_left, inner_sub_right, inner_add_left, ho, hf.1] <;> module
    rw [hv, map_sum]
    simp only [map_smul, hPf, smul_neg, Finset.sum_neg_distrib]

variable {e0 e1 p0 p2 : V}

/-- **The line orthogonal to `H₃`.** Let `H₄ = h4Lines e₀ e₁ p₀ p₂` be the lines of the lattice
`H₄` on `f` and `K = span(e₀, e₁, p₀)`, so that the lines of `H₄` in `K` form `H₃`
(`ComplexReflectionGroup.h3Lines_eq_inter`). Then some root `r₀` of `H₄` spans `Kᗮ`. The roots
`σ₀ = e₀ - e₁`, `z_A(0)` and `z_B(0)` of `H₃` are pairwise orthogonal and span `K`, and
`-r_{σ₀} r_{z_A(0)} r_{z_B(0)} ∈ W(H₄)` is the identity on `K` and `-1` on `Kᗮ`; hence `Kᗮ` is a
root line of `W(H₄)`. -/
theorem exists_root_orth_h3 {f : Fin 4 → V} (hf : Orthonormal ℂ f)
    (hspan : span ℂ (Set.range f) = ⊤) (h4 : finrank ℂ V = 4) (hst : IsStarFrame e0 e1)
    (h0 : IsStarDir e0 e1 p0) (h2 : IsStarDir e0 e1 p2)
    (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ))
    (hL : h4Lines e0 e1 p0 p2 = latticeLines (h4Lattice f)) :
    ∃ r₀ ∈ latticeRoots (h4Lattice f), ∀ ℓ ∈ latticeLines (h4Lattice f),
      r₀ ∈ ℓᗮ ↔ ℓ ≤ span ℂ (Set.range ![e0, e1, p0]) := by
  set L := latticeLines (h4Lattice f)
  set K := span ℂ (Set.range ![e0, e1, p0])
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hfin := finite_lineReflectionGroup (finite_h4Lattice hf) isLineSystem_latticeLines
    (isStarClosed_latticeLines (isIntegralLattice_h4Lattice hf)) (not_isDecomposable_h4Lattice hf)
    (sSup_h4Lattice hf hspan)
  have hroot := rootLines_h4Lattice hf hspan
  have hH3 := h3Lines_eq_inter h4 hst h0 h2 hκ
  -- The orthogonal roots `x₀, x₁, x₂` of `H₃`.
  set x : Fin 3 → V := ![e0 - zeta5 ^ 0 • e1, zA e0 e1 p0 0, zB e0 e1 p0 0]
  have hxH3 : ∀ i, ℂ ∙ x i ∈ h3Lines e0 e1 p0 := fun i => by
    fin_cases i
    · exact sig_mem_h3 0
    · exact zA_mem_h3 0
    · exact zB_mem_h3 0
  have hxL : ∀ i, ℂ ∙ x i ∈ L := fun i => hL ▸ (hH3 ▸ hxH3 i).1
  have hxK : ∀ i, x i ∈ K := fun i =>
    (hH3 ▸ hxH3 i).2 (Submodule.mem_span_singleton_self _)
  have hxx : ∀ i, inner ℂ (x i) (x i) = (2 : ℂ) := fun i => by
    fin_cases i
    · exact inner_starRoot_self hst 0
    · exact inner_zA_self hst h0 0
    · exact inner_zB_self hst h0 0
  have hσA : inner ℂ (zA e0 e1 p0 0) (e0 - zeta5 ^ 0 • e1) = 0 := by
    have : ℂ ∙ zA e0 e1 p0 0 ∈ orthLines (h3Lines e0 e1 p0) (e0 - zeta5 ^ 0 • e1) := by
      rw [orthLines_h3Lines hst h0]; exact Or.inl rfl
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp this.2
  have hσB : inner ℂ (zB e0 e1 p0 0) (e0 - zeta5 ^ 0 • e1) = 0 := by
    have : ℂ ∙ zB e0 e1 p0 0 ∈ orthLines (h3Lines e0 e1 p0) (e0 - zeta5 ^ 0 • e1) := by
      rw [orthLines_h3Lines hst h0]; exact Or.inr rfl
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp this.2
  have hAB := inner_zA_zB_zero hst h0
  have horth : Pairwise fun i j => inner ℂ (x i) (x j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hij ⊢
    all_goals first
      | exact absurd rfl hij
      | assumption
      | exact inner_eq_zero_symm.mp hσA
      | exact inner_eq_zero_symm.mp hσB
      | exact inner_eq_zero_symm.mp hAB
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hxx i; rw [h, inner_zero_left] at this; norm_num at this
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hx0 horth
  -- `x₀, x₁, x₂` span `K`, which has dimension `3`.
  have hKx : span ℂ (Set.range x) = K := by
    refine Submodule.eq_of_le_of_finrank_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hxK i
    · rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact (finrank_range_le_card _).trans (by simp)
  have hK3 : finrank ℂ K = 3 := by rw [← hKx, finrank_span_eq_card hli, Fintype.card_fin]
  have hKo : finrank ℂ Kᗮ = 1 := by
    have := K.finrank_add_finrank_orthogonal; omega
  -- The element `g = -r_{x₀} r_{x₁} r_{x₂}` of `W(H₄)`.
  obtain ⟨P, hPW, hP⟩ := exists_neg_mem_h4 hf hspan
  set g := P * (lineReflection (ℂ ∙ x 0) * lineReflection (ℂ ∙ x 1) * lineReflection (ℂ ∙ x 2))
  have hgW : g ∈ lineReflectionGroup L :=
    mul_mem hPW (mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 0)))
      (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 1))))
      (Subgroup.subset_closure (Set.mem_image_of_mem _ (hxL 2))))
  have hrx : ∀ i j, lineReflection (ℂ ∙ x i) (x j) = if i = j then -x j else x j := by
    intro i j
    split_ifs with hij
    · subst hij; exact lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _)
    · rw [lineReflection_apply_of_inner_self_eq_two (hxx i), horth hij, zero_smul, sub_zero]
  have hgx : ∀ j, g (x j) = x j := fun j => by
    simp only [g, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    fin_cases j <;> simp (config := { decide := true }) [hrx, hP]
  have hgK : ∀ k ∈ K, g k = k := by
    intro k hk
    rw [← hKx] at hk
    exact LinearMap.eqOn_span' (f := linMap g) (g := LinearMap.id)
      (by rintro _ ⟨j, rfl⟩; exact hgx j) hk
  have hgKo : ∀ y ∈ Kᗮ, g y = -y := by
    intro y hy
    have hxy : ∀ i, lineReflection (ℂ ∙ x i) y = y := fun i => by
      rw [lineReflection_apply_of_inner_self_eq_two (hxx i),
        Submodule.inner_right_of_mem_orthogonal (hxK i) hy, zero_smul, sub_zero]
    simp only [g, LinearIsometryEquiv.coe_mul, Function.comp_apply, hxy, hP]
  -- `g` is a reflection with root line `Kᗮ`.
  have hrange : LinearMap.range (1 - linMap g) = Kᗮ := by
    have hle : LinearMap.range (1 - linMap g) ≤ Kᗮ := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro k hk
      simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, inner_sub_right]
      rw [← hgK k hk, LinearIsometryEquiv.inner_map_map, hgK k hk, sub_self]
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Kᗮ)
      (fun h => by rw [h, finrank_bot] at hKo; exact zero_ne_one hKo)
    have hmem : (2 : ℂ) • y ∈ LinearMap.range (1 - linMap g) := by
      refine ⟨y, ?_⟩
      simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hgKo y hy]
      module
    rw [hKo, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h0
    rw [h0, Submodule.mem_bot, smul_eq_zero] at hmem
    exact hmem.elim (by norm_num) hy0
  have hrefl : IsReflection (linMap g) := by
    refine ⟨?_, by rw [hrange, hKo]⟩
    have := isOfFinOrder_of_finite (⟨g, hgW⟩ : lineReflectionGroup L)
    exact (linMapHom.comp (lineReflectionGroup L).subtype).isOfFinOrder this
  have hKoL : Kᗮ ∈ L := by
    show Kᗮ ∈ latticeLines (h4Lattice f)
    rw [← hroot]
    exact ⟨g, hgW, hrefl, hrange⟩
  obtain ⟨r₀, hr₀, hr₀K⟩ := hKoL
  refine ⟨r₀, hr₀, fun ℓ _ => ?_⟩
  have hK : (ℂ ∙ r₀)ᗮ = K := by
    rw [show ℂ ∙ r₀ = Kᗮ from hr₀K, Submodule.orthogonal_orthogonal]
  rw [← hK, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    Submodule.span_singleton_le_iff_mem]

/-- **The order of `W(H₄)`** is `14400` [LT, Theorem 8.35]. -/
theorem card_h4Lines (h4 : finrank ℂ V = 4) (hst : IsStarFrame e0 e1) (h0 : IsStarDir e0 e1 p0)
    (h2 : IsStarDir e0 e1 p2) (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    Nat.card (lineReflectionGroup (h4Lines e0 e1 p0 p2)) = 14400 := by
  obtain ⟨f, hf, hspan, hL⟩ := exists_h4Lattice_eq h4 hst h0 h2 hκ
  obtain ⟨r₀, hr₀, hr₀K⟩ := exists_root_orth_h3 hf hspan h4 hst h0 h2 hκ hL
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hΛ := isIntegralLattice_h4Lattice hf
  have hstar := isStarClosed_latticeLines hΛ
  have := finite_lineReflectionGroup (finite_h4Lattice hf) isLineSystem_latticeLines hstar
    (not_isDecomposable_h4Lattice hf) (sSup_h4Lattice hf hspan)
  have hr₀0 : r₀ ≠ 0 := fun h => by
    have := hr₀.2; rw [h, inner_zero_left] at this; norm_num at this
  have hr₀L : ℂ ∙ r₀ ∈ latticeLines (h4Lattice f) := ⟨r₀, hr₀, rfl⟩
  have horbit : {m | ∃ g ∈ lineReflectionGroup (latticeLines (h4Lattice f)),
      (ℂ ∙ r₀).map (linMap g) = m} = latticeLines (h4Lattice f) := by
    ext m
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact map_mem_of_mem_lineReflectionGroup (finite_h4Lattice hf) hstar hg _ hr₀L
    · exact isTransitive_h4 hf _ hr₀L m
  have hscal := ncard_scalars_orbit_real (S := latticeRoots (h4Lattice f))
    (fun x hx y hy => tauRing_im _ (hΛ.inner_mem _ hx.1 _ hy.1))
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩) hr₀ hr₀0 hr₀L
  have horth : orthLines (latticeLines (h4Lattice f)) r₀ = h3Lines e0 e1 p0 := by
    rw [h3Lines_eq_inter h4 hst h0 h2 hκ, hL]
    ext ℓ
    exact ⟨fun ⟨hℓ, h⟩ => ⟨hℓ, (hr₀K ℓ hℓ).mp h⟩, fun ⟨hℓ, h⟩ => ⟨hℓ, (hr₀K ℓ hℓ).mpr h⟩⟩
  rw [hL, card_lineReflectionGroup isLineSystem_latticeLines (rootLines_h4Lattice hf hspan) r₀,
    ncard_orbit_eq_mul hr₀0, horbit, ncard_h4 hf, hscal, horth, card_h3_of_frame hst h0]

/-- **The groups of type `H₄`** have order `14400` [LT, Theorem 8.35]. -/
theorem card_of_isPrimGroup_h4 {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimGroup G .H4) : Nat.card G = 14400 := by
  obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
  exact card_h4Lines h4 hst h0 h2 hκ

end Order

end ComplexReflectionGroup
