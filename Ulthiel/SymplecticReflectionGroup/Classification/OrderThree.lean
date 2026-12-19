/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.OrderFive

/-!
# Symplectic reflections of order three: pairs of roots

Let `G` be a finite group of unitary maps commuting with `J` which acts primitively on `V` as a
complex space, with `dim_ℂ V > 4`, and let `p, q ∈ G` be symplectic reflections with roots `a, b`
and the same eigenvalue `ζ`, `Re ζ = -1/2`. We show that `x = |⟪a, b⟫|²` and `y = |⟪J a, b⟫|²`
form one of the pairs `(0, 0)`, `(1/3, 0)`, `(0, 1/3)`, `(1/3, 1/3)`, `(1, 0)`, `(0, 1)`
(`OrderThree.pair_mem`). This is the first step towards excluding reflections of order three for
`dim_ℂ V > 4`, which [Coh80, Proposition 4.1] takes from [Huffman 1975, Theorem 2]. The argument
parallels the one for order five (`false_of_isQRoot_pow_five`).

Used for `SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two` and for the groups `O₁`,
`O₂` in rank two (`SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2`). The arguments are our
own.

Iterated conjugation by `p` moves `(x, y)` by
`(x, y) ↦ ((1 - 3c/2)² + 3 (x - y)²/4, 3 x y)` with `c = x + y`, and `c ↦ 1 - 3 c (1 - c)`. In a
finite group these sequences are eventually periodic. With `e = 3c - 1` the angle map is
`e ↦ e (e - 1)`, whose only periodic points in the relevant range are `e = 0, 2`; so the angle
reaches `1/3` unless it is `0` or `1` (`OrderThree.angle_eq`), and then the pair is `(1/3, 0)` or
`(0, 1/3)` (`OrderThree.ycoord`). Going back, the preimages of admissible pairs are admissible
or one of three exceptional pairs (`OrderThree.pull_real`):

* the complex pairs `(2/3, 0)`, `(0, 2/3)`, excluded by Blichfeldt's theorem
  (`OrderThree.false_of_complexPair`);
* the pairs with `c = (3 + √5)/6` and `x y = 1/9`. For the commutator `g = q p q⁻¹ p⁻¹` the root
  `g b` has angle `1 - √5/3` to `a`, whose conjugate in `ℚ(√5)` escapes under the angle map, so it
  never reaches `1/3` (`OrderThree.false_of_qpoint`, `OrderThree.ne_third_of_conj`).

For `c = 1` the second coordinate follows `y ↦ 3 y (1 - y)`, which is the angle map for `1 - y`.
It reaches `y = 2/3` unless `y ∈ {0, 1}`; then `p q` acts on the quaternionic line of `a` as an
element of `SU(2)` with trace `1`, which Blichfeldt's theorem excludes (`OrderThree.false_of_line`).

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Huffman 1975] W. C. Huffman, *Linear groups containing an element with an eigenspace of
  codimension two*, J. Algebra 34 (1975), 260–287.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

/-! ### Real dynamics -/

/-- Backwards induction along a sequence: a property that pulls back along each step and holds at
index `m` holds at `0`. -/
theorem of_pull {P : ℕ → Prop} (hpull : ∀ n, P (n + 1) → P n) (m : ℕ) (hm : P m) : P 0 := by
  induction m with
  | zero => exact hm
  | succ m ih => exact ih (hpull m hm)

/-- **Angle dynamics for order three.** If `cₙ₊₁ = 1 - 3 cₙ (1 - cₙ)`, `cₙ ≤ 1`, the sequence
is eventually periodic and `c₀ ∉ {0, 1}`, then some `cₙ` equals `1/3`. With `e = 3c - 1` the map is
`e ↦ e (e - 1)`; after one step `e ≥ -1/4`, and on `[-1/4, 2]` two steps give
`e'' = e (e³ - 2e² + 1)` with `|e³ - 2e² + 1| ≤ 1`, with equality only at `e ∈ {0, 2}`. -/
theorem angle_eq (c : ℕ → ℝ) (h1 : ∀ n, c n ≤ 1)
    (hrec : ∀ n, c (n + 1) = 1 - 3 * c n * (1 - c n)) {N M : ℕ} (hNM : N < M)
    (hper : ∀ j, c (N + 1 + j) = c (M + 1 + j)) (hc0 : c 0 ≠ 0) (hc1 : c 0 ≠ 1) :
    ∃ n, c n = 1 / 3 := by
  set e : ℕ → ℝ := fun n => 3 * c n - 1 with he
  have herec : ∀ n, e (n + 1) = e n * (e n - 1) := fun n => by simp only [he, hrec]; ring
  have hlow : ∀ n, -1 / 4 ≤ e (n + 1) := fun n => by
    rw [herec]; nlinarith [sq_nonneg (e n - 1 / 2)]
  have hup : ∀ n, e n ≤ 2 := fun n => by simp only [he]; linarith [h1 n]
  have htwo : ∀ n, e (n + 2) = e n * (e n ^ 3 - 2 * e n ^ 2 + 1) := fun n => by
    rw [herec, herec]; ring
  have hphi : ∀ n, (e (n + 1) ^ 3 - 2 * e (n + 1) ^ 2 + 1) ^ 2 ≤ 1 := fun n => by
    have hl := hlow n
    have hu := hup (n + 1)
    have a1 : e (n + 1) ^ 3 - 2 * e (n + 1) ^ 2 + 1 ≤ 1 := by
      nlinarith [sq_nonneg (e (n + 1))]
    have a2 : -1 ≤ e (n + 1) ^ 3 - 2 * e (n + 1) ^ 2 + 1 := by
      nlinarith [sq_nonneg (e (n + 1) - 4 / 3), mul_nonneg (by linarith : 0 ≤ e (n + 1) + 1 / 4)
        (sq_nonneg (e (n + 1) - 4 / 3))]
    nlinarith
  have hstep : ∀ n, e (n + 3) ^ 2 ≤ e (n + 1) ^ 2 := fun n => by
    rw [show n + 3 = (n + 1) + 2 by omega, htwo, mul_pow]
    nlinarith [hphi n, sq_nonneg (e (n + 1))]
  set H : ℕ → ℝ := fun k => e (N + 1 + 2 * k) ^ 2 with hH
  have hHanti : Antitone H := antitone_nat_of_succ_le fun k => by
    have := hstep (N + 2 * k)
    simp only [hH]
    rw [show N + 1 + 2 * (k + 1) = N + 2 * k + 3 by ring, show N + 1 + 2 * k = N + 2 * k
        + 1 by ring]
    exact this
  -- periodicity
  have hperP : ∀ k j, c (N + 1 + j) = c (N + 1 + (M - N) * k + j) := fun k => by
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [ih j, show N + 1 + (M - N) * k + j = N + 1 + ((M - N) * k + j) by ring,
        hper ((M - N) * k + j)]
      congr 1
      rw [Nat.mul_succ]; omega
  have hH0 : H (M - N) = H 0 := by
    simp only [hH, he]
    rw [hperP 2 0]
    congr 3
    ring
  have hfix : e (N + 3) ^ 2 = e (N + 1) ^ 2 := by
    have h1 : H 1 ≤ H 0 := hHanti (by omega)
    have h2 : H (M - N) ≤ H 1 := hHanti (by omega)
    have : H 1 = H 0 := le_antisymm h1 (hH0 ▸ h2)
    simpa [hH] using this
  -- `e (N + 1) ∈ {0, 2}`
  have hN : c (N + 1) = 1 / 3 ∨ c (N + 1) = 1 := by
    have hz : e (N + 1) ^ 2 * ((e (N + 1) ^ 3 - 2 * e (N + 1) ^ 2 + 1) ^ 2 - 1) = 0 := by
      have := hfix
      rw [show N + 3 = (N + 1) + 2 by omega, htwo] at this
      linear_combination this
    have hl := hlow N
    have hu := hup (N + 1)
    have h' : (e (N + 1) ^ 2 * (e (N + 1) - 2)) * (e (N + 1) ^ 3 - 2 * e (N + 1) ^ 2 + 2) *
        e (N + 1) ^ 2 = 0 := by linear_combination hz
    have hpos : e (N + 1) ^ 3 - 2 * e (N + 1) ^ 2 + 2 ≠ 0 := by
      nlinarith [sq_nonneg (e (N + 1) - 4 / 3), mul_nonneg (by linarith : 0 ≤ e (N + 1) + 1 / 4)
        (sq_nonneg (e (N + 1) - 4 / 3))]
    rcases mul_eq_zero.mp h' with h'' | h''
    · rcases mul_eq_zero.mp ((mul_eq_zero.mp h'').resolve_right hpos) with h3 | h3
      · left
        have : e (N + 1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h3
        simp only [he] at this; linarith
      · right; simp only [he] at h3; linarith
    · left
      have : e (N + 1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h''
      simp only [he] at this; linarith
  rcases hN with h | h
  · exact ⟨_, h⟩
  · exfalso
    have hpull : ∀ n, (c (n + 1) = 1 ∨ c (n + 1) = 0) → (c n = 1 ∨ c n = 0) := by
      intro n hn
      rw [hrec] at hn
      rcases hn with hn | hn
      · have : c n * (1 - c n) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · exact Or.inr h'
        · exact Or.inl (by linarith)
      · exfalso; nlinarith [sq_nonneg (c n - 1 / 2)]
    rcases of_pull (P := fun n => c n = 1 ∨ c n = 0) hpull (N + 1) (Or.inl h) with h' | h'
    · exact hc1 h'
    · exact hc0 h'

/-- **Second coordinate for order three.** If `yₙ₊₁ = yₙ - 3 yₙ²` and the sequence is
eventually periodic, then `y₀ ∈ {0, 1/3}`: the sequence decreases strictly away from `0`, and the
preimages of `{0, 1/3}` lie in this set. -/
theorem ycoord (y : ℕ → ℝ) (hrec : ∀ n, y (n + 1) = y n - 3 * y n ^ 2)
    {N M : ℕ} (hNM : N < M) (hper : ∀ j, y (N + 1 + j) = y (M + 1 + j)) :
    y 0 = 0 ∨ y 0 = 1 / 3 := by
  have hanti : Antitone y := antitone_nat_of_succ_le fun n => by
    rw [hrec]; nlinarith [sq_nonneg (y n)]
  have hN : y (N + 1) = 0 := by
    have h1 : y (N + 2) ≤ y (N + 1) := hanti (by omega)
    have h2 : y (M + 1) ≤ y (N + 2) := hanti (by omega)
    have e : y (M + 1) = y (N + 1) := by simpa using (hper 0).symm
    have : y (N + 2) = y (N + 1) := le_antisymm h1 (e ▸ h2)
    rw [show N + 2 = (N + 1) + 1 by omega, hrec] at this
    nlinarith [sq_nonneg (y (N + 1))]
  have hpull : ∀ n, (y (n + 1) = 0 ∨ y (n + 1) = 1 / 3) → (y n = 0 ∨ y n = 1 / 3) := by
    intro n hn
    rw [hrec] at hn
    rcases hn with hn | hn
    · have : y n * (1 - 3 * y n) = 0 := by linear_combination hn
      rcases mul_eq_zero.mp this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · exfalso; nlinarith [sq_nonneg (y n - 1 / 6)]
  exact of_pull (P := fun n => y n = 0 ∨ y n = 1 / 3) hpull (N + 1) (Or.inl hN)

/-! ### Reflections with roots on one quaternionic line -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- A unitary map commuting with `J` which maps the quaternionic line of a unit vector `a` into
itself acts there as an element of `SU(2)`: `u + u⁻¹ = 2 Re ⟪a, u a⟫` on the line. -/
theorem add_symm_of_line {u : V ≃ₗᵢ[ℂ] V} (hu : ∀ x, J (u x) = u (J x)) {a : V} (ha : ‖a‖ = 1)
    (hline : qangle J a (u a) = 1) :
    ∀ v ∈ span ℂ ({a, J a} : Set V), u v + u.symm v = (2 * (⟪a, u a⟫_ℂ).re : ℂ) • v := by
  set α := ⟪a, u a⟫_ℂ
  set β := ⟪J a, u a⟫_ℂ
  have hw : u a = α • a + β • J a :=
    eq_of_qangle_eq_one ha (by rw [LinearIsometryEquiv.norm_map, ha]) hline
  have hn : α * conj α + β * conj β = 1 := by
    have h := hline
    rw [qangle, Complex.sq_norm, Complex.sq_norm] at h
    rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h
  have hn2 : 1 - (α * conj α + β * conj β) = 0 := by rw [hn]; ring
  have huJ : u (J a) = conj α • J a - conj β • a := by
    rw [← hu, hw, J.map_add, J.map_smul, J.map_smul, QuaternionicStructure.map_map]; module
  have hsa : u.symm a = conj α • a - β • J a := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_sub, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.map_smul, hw, huJ]
    linear_combination (norm := module) hn2 • a
  have hsJa : u.symm (J a) = conj β • a + α • J a := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_add, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.map_smul, hw, huJ]
    linear_combination (norm := module) hn2 • J a
  have hre : (2 * α.re : ℂ) = α + conj α := by rw [Complex.add_conj]; push_cast; ring
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [hw, hsa, hre]; module
    · rw [huJ, hsJa, hre]; module
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, smul_add, ← hx, ← hy]; abel
  | smul z x _ hx =>
    rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, ← smul_add, hx, smul_comm]

theorem symm_comm {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ x, J (r x) = r (J x)) (x : V) :
    J (r.symm x) = r.symm (J x) :=
  r.injective (by rw [← hr]; simp)

/-- **Two reflections with roots on one line.** Let `p, q` be reflections with the same eigenvalue
`ζ` and roots `a, b` on one quaternionic line, in a finite group acting primitively on `V` with
`dim_ℂ V > 2`. Then `p q` acts on the line as an element of `SU(2)` with trace
`τ = 2 ((2 (Re ζ)² - 1)(1 - y) + y)`, `y = |⟪J a, b⟫|²`, and fixes its orthogonal complement, so
`τ` is a root of `tracePoly` (`tracePoly_eq_zero_of_add_inv`). -/
theorem tracePoly_line [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G) (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b ζ) (hc : qangle J a b = 1) :
    ComplexReflectionGroup.tracePoly
      (2 * ((2 * ζ.re ^ 2 - 1) * (1 - ‖⟪J a, b⟫_ℂ‖ ^ 2) + ‖⟪J a, b⟫_ℂ‖ ^ 2)) = 0 := by
  have ha := hpa.1
  have hb := hqb.1
  set y := ‖⟪J a, b⟫_ℂ‖ ^ 2 with hydef
  set u := p * q
  have hu : ∀ v, u v = p (q v) := fun v => rfl
  have huJ : ∀ x, J (u x) = u (J x) := fun x => by rw [hu, hu, hpJ, hqJ]
  set U := span ℂ ({a, J a} : Set V)
  have haU : a ∈ U := subset_span (by simp)
  have hJaU : J a ∈ U := subset_span (by simp)
  have hbeq := eq_of_qangle_eq_one ha hb hc
  have hbU : b ∈ U := by rw [hbeq]; exact add_mem (smul_mem _ _ haU) (smul_mem _ _ hJaU)
  have hJbU : J b ∈ U := by
    rw [hbeq, J.map_add, J.map_smul, J.map_smul, QuaternionicStructure.map_map]
    exact add_mem (smul_mem _ _ hJaU) (smul_mem _ _ (neg_mem haU))
  -- the line is mapped into itself
  have hqc : qangle J b a = 1 := by
    rw [qangle, ← norm_inner_symm, inner_map_swap b a, norm_neg]
    simpa [qangle, add_comm] using hc
  have hline : qangle J a (u a) = 1 := by
    have h1 : qangle J a (q a) = 1 := by rw [qangle_apply_self hqb ha, hqc]; ring
    have h2 : qangle J a (u a) = qangle J a (q a) := by
      rw [hu, qangle, qangle, hpa.inner_root, hpa.inner_map_root, norm_mul, norm_mul,
        Complex.norm_conj, hpa.2.1, one_mul, one_mul]
    rw [h2, h1]
  have hkey := add_symm_of_line huJ ha hline
  -- the trace
  have hx : ‖⟪a, b⟫_ℂ‖ ^ 2 = 1 - y := by
    have : qangle J a b = ‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪J a, b⟫_ℂ‖ ^ 2 := rfl
    linarith
  have hτ : 2 * (⟪a, u a⟫_ℂ).re = 2 * ((2 * ζ.re ^ 2 - 1) * (1 - y) + y) := by
    have hζ' : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
    have e1 : ⟪a, q a⟫_ℂ = 1 + (ζ - 1) * (Complex.normSq ⟪b, a⟫_ℂ : ℂ) +
        (conj ζ - 1) * (Complex.normSq ⟪J b, a⟫_ℂ : ℂ) := by
      rw [hqb.2.2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_of_norm ha, ← Complex.mul_conj, ← Complex.mul_conj, ← inner_conj_symm a b,
        ← inner_conj_symm a (J b)]
      ring
    have nx : Complex.normSq ⟪b, a⟫_ℂ = 1 - y := by
      rw [← Complex.sq_norm, norm_inner_symm, hx]
    have ny : Complex.normSq ⟪J b, a⟫_ℂ = y := by
      rw [← Complex.sq_norm, inner_map_swap b a, norm_neg]
    rw [hu, hpa.inner_root, e1, nx, ny]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.conj_re, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
      Complex.conj_im, Complex.mul_im]
    linear_combination (4 * y - 2) * hζ'
  rw [show (2 * (⟪a, u a⟫_ℂ).re : ℂ) = ((2 * (⟪a, u a⟫_ℂ).re : ℝ) : ℂ) by push_cast; ring,
    hτ] at hkey
  have hfix : ∀ v ∈ Uᗮ, u v = v := fun v hv => by
    rw [hu, hqb.apply_eq_self (Submodule.inner_right_of_mem_orthogonal hbU hv)
        (Submodule.inner_right_of_mem_orthogonal hJbU hv),
      hpa.apply_eq_self (Submodule.inner_right_of_mem_orthogonal haU hv)
        (Submodule.inner_right_of_mem_orthogonal hJaU hv)]
  have hrange : ∀ v, u v - v ∈ U := fun v => by
    have : u v - v = (p (q v) - q v) + (q v - v) := by rw [hu]; abel
    rw [this]
    exact add_mem (hpa.apply_sub_mem _ haU hJaU) (hqb.apply_sub_mem _ hbU hJbU)
  have hU0 : U ≠ ⊥ := fun h => by
    have := haU
    rw [h, Submodule.mem_bot] at this
    rw [this, norm_zero] at ha; exact zero_ne_one ha
  have hUV : finrank ℂ U < finrank ℂ V := by
    classical
    have := finrank_span_finset_le_card (R := ℂ) ({a, J a} : Finset V)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton] at this
    have h3 : ({a, J a} : Finset V).card ≤ 2 := Finset.card_le_two
    change finrank ℂ (span ℂ ({a, J a} : Set V)) < _
    omega
  have h := tracePoly_eq_zero_of_add_inv hG (G.mul_mem hp hq) U hU0 hUV hfix hrange
    (fun v hv => hkey v hv)
  rw [← ComplexReflectionGroup.ofReal_tracePoly] at h
  exact_mod_cast h

/-- **Order three on one line.** Two reflections with eigenvalue `ζ`, `Re ζ = -1/2`, whose roots
`a, b` lie on one quaternionic line with `|⟪J a, b⟫|² = 2/3` cannot lie in a finite group acting
primitively on `V` with `dim_ℂ V > 2`: by `tracePoly_line`, `1` would be a root of `tracePoly`. -/
theorem false_of_line [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G) (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2) (hc : qangle J a b = 1)
    (hy : ‖⟪J a, b⟫_ℂ‖ ^ 2 = 2 / 3) : False := by
  have h := tracePoly_line hG hV hp hq hpJ hqJ hpa hqb hc
  rw [hy, hζ] at h
  norm_num [ComplexReflectionGroup.tracePoly] at h

/-- **Complex pairs of order three.** Two reflections with eigenvalue `ζ`, `Re ζ = -1/2`, and roots
`a, b` with `(|⟪a, b⟫|², |⟪J a, b⟫|²) ∈ {(2/3, 0), (0, 2/3)}` cannot lie in a finite group acting
primitively on `V` with `dim_ℂ V > 4`: by `tracePoly_of_complexPair`, `1` would be a root of
`tracePoly`. -/
theorem false_of_complexPair [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G) (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ)
    (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2)
    (h : (‖⟪a, b⟫_ℂ‖ ^ 2 = 2 / 3 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0) ∨
      (‖⟪a, b⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 2 / 3)) : False := by
  have hval : 2 * ζ.re + (2 - 2 * ζ.re) * (2 / 3) = 1 := by rw [hζ]; norm_num
  have h1 : ComplexReflectionGroup.tracePoly (1 : ℝ) ≠ 0 := by
    norm_num [ComplexReflectionGroup.tracePoly]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hab : ⟪J a, b⟫_ℂ = 0 := norm_eq_zero.mp (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hy)
    have := tracePoly_of_complexPair hG hV hp (show q.symm ∈ G from G.inv_mem hq) hpJ
      (symm_comm hqJ) hpa hqb.symm hab
    rw [hx, hval] at this
    exact h1 this
  · have hab : ⟪J a, J b⟫_ℂ = 0 := by
      rw [QuaternionicStructure.inner_map_map, ← inner_conj_symm,
        norm_eq_zero.mp (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hx), map_zero]
    have hn : ‖⟪a, J b⟫_ℂ‖ ^ 2 = 2 / 3 := by
      rw [← inner_conj_symm, Complex.norm_conj, inner_map_swap b a, norm_neg, hy]
    have := tracePoly_of_complexPair hG hV hp hq hpJ hqJ hpa hqb.map_root hab
    rw [hn, hval] at this
    exact h1 this

/-! ### The point `c = (3 + √5)/6` -/

theorem inner_apply_of_isQRoot {r : V → V} {e : V} {ξ : ℂ} (h : IsQRoot J r e ξ) (w v : V) :
    ⟪w, r v⟫_ℂ = ⟪w, v⟫_ℂ + (ξ - 1) * ⟪e, v⟫_ℂ * ⟪w, e⟫_ℂ +
      (conj ξ - 1) * ⟪J e, v⟫_ℂ * ⟪w, J e⟫_ℂ := by
  rw [h.2.2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]

/-- The rational points `(aₙ, bₙ)` with `cₙ = aₙ + bₙ √5` along `c ↦ 1 - 3 c (1 - c)`. -/
def qseq (a₀ b₀ : ℚ) : ℕ → ℚ × ℚ
  | 0 => (a₀, b₀)
  | n + 1 => (1 - 3 * (qseq a₀ b₀ n).1 + 3 * (qseq a₀ b₀ n).1 ^ 2 + 15 * (qseq a₀ b₀ n).2 ^ 2,
      -3 * (qseq a₀ b₀ n).2 + 6 * (qseq a₀ b₀ n).1 * (qseq a₀ b₀ n).2)

/-- **Escape under conjugation.** If `cₙ₊₁ = 1 - 3 cₙ (1 - cₙ)` and `c₀ = a₀ + b₀ √5` with
`3 (a₀ - b₀ √5) - 1 > 2`, then no `cₙ` equals `1/3`: the conjugates `aₙ - bₙ √5` follow the same
map, and `e = 3c - 1` satisfies `e ↦ e (e - 1) > e` for `e > 2`. -/
theorem ne_third_of_conj (c : ℕ → ℝ) (hrec : ∀ n, c (n + 1) = 1 - 3 * c n * (1 - c n))
    (a₀ b₀ : ℚ) (h0 : c 0 = a₀ + b₀ * OrderFive.s)
    (hconj : 2 < 3 * ((a₀ : ℝ) - b₀ * OrderFive.s) - 1) (n : ℕ) : c n ≠ 1 / 3 := by
  have hs := OrderFive.s_sq
  have hval : ∀ n, c n = (qseq a₀ b₀ n).1 + (qseq a₀ b₀ n).2 * OrderFive.s := by
    intro n
    induction n with
    | zero => simpa [qseq] using h0
    | succ n ih =>
      rw [hrec, ih]; simp only [qseq]; push_cast; linear_combination (3 *
          ((qseq a₀ b₀ n).2 : ℝ) ^ 2) * hs
  have hcon : ∀ n, 2 < 3 * (((qseq a₀ b₀ n).1 : ℝ) - (qseq a₀ b₀ n).2 * OrderFive.s) - 1 := by
    intro n
    induction n with
    | zero => simpa [qseq] using hconj
    | succ n ih =>
      set A : ℝ := ((qseq a₀ b₀ n).1 : ℝ)
      set B : ℝ := ((qseq a₀ b₀ n).2 : ℝ)
      have e : 3 * ((((qseq a₀ b₀ (n + 1)).1 : ℚ) : ℝ) - (((qseq a₀ b₀ (n + 1)).2 : ℚ) : ℝ) *
          OrderFive.s) - 1 = (3 * (A - B * OrderFive.s) - 1) * (3 * (A - B * OrderFive.s) - 2) := by
        simp only [qseq, A, B]; push_cast; linear_combination (-9 * ((qseq a₀ b₀ n).2 : ℝ) ^ 2) * hs
      rw [e]; nlinarith
  intro h
  rw [hval] at h
  have hirr : Irrational OrderFive.s := Nat.prime_five.irrational_sqrt
  by_cases hb : (qseq a₀ b₀ n).2 = 0
  · have := hcon n
    rw [hb] at h this
    push_cast at h this
    linarith
  · apply hirr
    refine ⟨(1 / 3 - (qseq a₀ b₀ n).1) / (qseq a₀ b₀ n).2, ?_⟩
    have hb' : ((qseq a₀ b₀ n).2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

set_option linter.unusedSimpArgs false in
/-- **The point `c = (3 + √5)/6`.** Two reflections with eigenvalue `ζ`, `Re ζ = -1/2`, and roots
`a, b` with `x + y = (3 + √5)/6` and `x y = 1/9` for `x = |⟪a, b⟫|²`, `y = |⟪J a, b⟫|²` cannot
lie in a finite group of unitary maps commuting with `J`. For the commutator `g = q p q⁻¹ p⁻¹` the
root `g b` of `g q g⁻¹` has `|⟪a, g b⟫_ℍ|² = 1 - √5/3`; along the iterated conjugation the angle
must reach `1/3` (`angle_eq`), which `ne_third_of_conj` excludes. -/
theorem false_of_qpoint {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2)
    (hsum : ‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪J a, b⟫_ℂ‖ ^ 2 = (3 + OrderFive.s) / 6)
    (hprod : ‖⟪a, b⟫_ℂ‖ ^ 2 * ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1 / 9) : False := by
  have hs := OrderFive.s_sq
  have ha := hpa.1
  have hb := hqb.1
  have him : ζ.im ^ 2 = 3 / 4 := by
    have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply, hζ] at this; nlinarith
  have hzc : conj ζ = -1 - ζ := by
    apply Complex.ext <;> simp [hζ]
    norm_num
  have hz : ζ ^ 2 + ζ + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, hζ]
      nlinarith [him]
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, hζ]; ring
  have hps := hpa.symm
  have hqs := hqb.symm
  set α := ⟪a, b⟫_ℂ with hα
  set β := ⟪J a, b⟫_ℂ with hβ
  -- the Gram matrix of `a, J a, b, J b`
  have g_aa : ⟪a, a⟫_ℂ = 1 := inner_self_of_norm ha
  have g_JaJa : ⟪J a, J a⟫_ℂ = 1 := inner_self_of_norm (norm_map_of_norm ha)
  have g_bb : ⟪b, b⟫_ℂ = 1 := inner_self_of_norm hb
  have g_JbJb : ⟪J b, J b⟫_ℂ = 1 := inner_self_of_norm (norm_map_of_norm hb)
  have g_aJa : ⟪a, J a⟫_ℂ = 0 := inner_self_map_eq_zero a
  have g_Jaa : ⟪J a, a⟫_ℂ = 0 := inner_map_self a
  have g_bJb : ⟪b, J b⟫_ℂ = 0 := inner_self_map_eq_zero b
  have g_Jbb : ⟪J b, b⟫_ℂ = 0 := inner_map_self b
  have g_ba : ⟪b, a⟫_ℂ = conj α := (inner_conj_symm _ _).symm
  have g_bJa : ⟪b, J a⟫_ℂ = conj β := (inner_conj_symm _ _).symm
  have g_Jba : ⟪J b, a⟫_ℂ = -β := by rw [inner_map_swap b a]
  have g_JbJa : ⟪J b, J a⟫_ℂ = α := by rw [QuaternionicStructure.inner_map_map]
  have g_aJb : ⟪a, J b⟫_ℂ = -conj β := by rw [QuaternionicStructure.inner_map_right]
  have g_JaJb : ⟪J a, J b⟫_ℂ = conj α := by
    rw [QuaternionicStructure.inner_map_map]; exact (inner_conj_symm _ _).symm
  set v1 := p.symm b with hv1
  set v2 := q.symm v1 with hv2
  set v3 := p v2 with hv3
  set v4 := q v3 with hv4
  have s10 : ⟪a, v1⟫_ℂ = (-1 : ℂ) * α * ζ + (-1 : ℂ) * α := by
    rw [inner_apply_of_isQRoot hps (a) b]
    simp only [g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba, g_bJa, g_Jba, g_JbJa,
        g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    ring
  have s11 : ⟪J a, v1⟫_ℂ = β * ζ := by
    rw [inner_apply_of_isQRoot hps (J a) b]
    simp only [g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba, g_bJa, g_Jba, g_JbJa,
        g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    ring
  have s12 : ⟪b, v1⟫_ℂ = (-1 : ℂ) * α * (conj α) * ζ + β * (conj β) * ζ + (-2 : ℂ) * α * (conj α)
      + (-1 : ℂ) * β * (conj β) + 1 := by
    rw [inner_apply_of_isQRoot hps (b) b]
    simp only [g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba, g_bJa, g_Jba, g_JbJa,
        g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    ring
  have s13 : ⟪J b, v1⟫_ℂ = 2 * α * β * ζ + α * β := by
    rw [inner_apply_of_isQRoot hps (J b) b]
    simp only [g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba, g_bJa, g_Jba, g_JbJa,
        g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    ring
  have s20 : ⟪a, v2⟫_ℂ = 3 * α ^ 2 * (conj α) * ζ + 3 * α * β * (conj β) * ζ + 3 * α ^ 2 *
      (conj α) + 6 * α * β * (conj β) + (-2 : ℂ) * α * ζ + (-3 : ℂ) * α := by
    rw [inner_apply_of_isQRoot hqs (a) v1]
    simp only [s10, s11, s12, s13, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (α ^ 2 * (conj α) + (-3 : ℂ) * α * β * (conj β)) * hz
  have s21 : ⟪J a, v2⟫_ℂ = 3 * β ^ 2 * (conj β) + (-2 : ℂ) * β := by
    rw [inner_apply_of_isQRoot hqs (J a) v1]
    simp only [s10, s11, s12, s13, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (3 * α * (conj α) * β + (-1 : ℂ) * β ^ 2 * (conj β)) * hz
  have s22 : ⟪b, v2⟫_ℂ = 2 * α * (conj α) * ζ + β * (conj β) * ζ + α * (conj α) + 2 * β *
      (conj β) + (-1 : ℂ) * ζ + (-1 : ℂ) := by
    rw [inner_apply_of_isQRoot hqs (b) v1]
    simp only [s10, s11, s12, s13, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (α * (conj α) + (-1 : ℂ) * β * (conj β)) * hz
  have s23 : ⟪J b, v2⟫_ℂ = (-1 : ℂ) * α * β * ζ + (-2 : ℂ) * α * β := by
    rw [inner_apply_of_isQRoot hqs (J b) v1]
    simp only [s10, s11, s12, s13, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (2 * α * β) * hz
  have s30 : ⟪a, v3⟫_ℂ = 3 * α * β * (conj β) * ζ + (-3 : ℂ) * α ^ 2 * (conj α) + (-3 : ℂ) * α *
      β * (conj β) + (-1 : ℂ) * α * ζ + 2 * α := by
    rw [inner_apply_of_isQRoot hpa (a) v2]
    simp only [s20, s21, s22, s23, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (3 * α ^ 2 * (conj α) + 3 * α * β * (conj β) + (-2 : ℂ) * α) * hz
  have s31 : ⟪J a, v3⟫_ℂ = (-3 : ℂ) * β ^ 2 * (conj β) * ζ + (-3 : ℂ) * β ^ 2 * (conj β) + 2 * β *
      ζ + 2 * β := by
    rw [inner_apply_of_isQRoot hpa (J a) v2]
    simp only [s20, s21, s22, s23, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    ring
  have s32 : ⟪b, v3⟫_ℂ = (-3 : ℂ) * α ^ 2 * (conj α) ^ 2 * ζ + (-3 : ℂ) * β ^ 2 * (conj β) ^ 2 *
      ζ + (-6 : ℂ) * α ^ 2 * (conj α) ^ 2 + (-9 : ℂ) * α * (conj α) * β * (conj β) + (-6 : ℂ) *
      β ^ 2 * (conj β) ^ 2 + 3 * α * (conj α) * ζ + 3 * β * (conj β) * ζ + 6 * α * (conj α) + 6 *
      β * (conj β) + (-1 : ℂ) * ζ + (-1 : ℂ) := by
    rw [inner_apply_of_isQRoot hpa (b) v2]
    simp only [s20, s21, s22, s23, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination (3 * α ^ 2 * (conj α) ^ 2 + 3 * α * (conj α) * β * (conj β) + (-2 : ℂ) * α *
        (conj α)) * hz
  have s33 : ⟪J b, v3⟫_ℂ = 3 * α ^ 2 * (conj α) * β * ζ + (-3 : ℂ) * α * β ^ 2 * (conj β) * ζ + 6 *
      α ^ 2 * (conj α) * β + 3 * α * β ^ 2 * (conj β) + (-3 : ℂ) * α * β := by
    rw [inner_apply_of_isQRoot hpa (J b) v2]
    simp only [s20, s21, s22, s23, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination ((-3 : ℂ) * α ^ 2 * (conj α) * β + (-3 : ℂ) * α * β ^ 2 * (conj β) + 2 * α *
        β) * hz
  have s40 : ⟪a, v4⟫_ℂ = 9 * α ^ 3 * (conj α) ^ 2 + 18 * α ^ 2 * (conj α) * β * (conj β) + 18 * α *
      β ^ 2 * (conj β) ^ 2 + (-12 : ℂ) * α ^ 2 * (conj α) + (-18 : ℂ) * α * β * (conj β) + 4 *
      α := by
    rw [inner_apply_of_isQRoot hqb (a) v3]
    simp only [s30, s31, s32, s33, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination ((-3 : ℂ) * α ^ 3 * (conj α) ^ 2 + 3 * α ^ 2 * (conj α) * β * (conj β)
        + (-6 : ℂ) * α * β ^ 2 * (conj β) ^ 2 + 3 * α ^ 2 * (conj α) + 3 * α * β * (conj β)
        + (-1 : ℂ) * α) * hz
  have s41 : ⟪J a, v4⟫_ℂ = (-9 : ℂ) * α ^ 2 * (conj α) ^ 2 * β * ζ + (-9 : ℂ) * α * (conj α) *
      β ^ 2 * (conj β) * ζ + 9 * β ^ 3 * (conj β) ^ 2 + 3 * α * (conj α) * β * ζ + (-3 : ℂ) *
      β ^ 2 * (conj β) * ζ + (-3 : ℂ) * α * (conj α) * β + (-12 : ℂ) * β ^ 2 * (conj β) + 3 * β *
      ζ + 4 * β := by
    rw [inner_apply_of_isQRoot hqb (J a) v3]
    simp only [s30, s31, s32, s33, g_aa, g_JaJa, g_bb, g_JbJb, g_aJa, g_Jaa, g_bJb, g_Jbb, g_ba,
        g_bJa, g_Jba, g_JbJa, g_aJb, g_JaJb, Complex.conj_conj, hzc, map_sub, map_neg, map_one]
    linear_combination ((-6 : ℂ) * α ^ 2 * (conj α) ^ 2 * β + 3 * α * (conj α) * β ^ 2 * (conj β)
        + (-3 : ℂ) * β ^ 3 * (conj β) ^ 2 + 3 * α * (conj α) * β + 3 * β ^ 2 * (conj β)
        + (-1 : ℂ) * β) * hz

  -- the angle of the commutator root
  set X := ‖α‖ ^ 2
  set Y := ‖β‖ ^ 2
  have hX : α * conj α = (X : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hY : β * conj β = (Y : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set f : ℝ := 9 * X ^ 2 + 18 * X * Y + 18 * Y ^ 2 - 12 * X - 18 * Y + 4
  set u : ℝ := 9 * Y ^ 2 - 3 * X - 12 * Y + 4
  set w : ℝ := -9 * X ^ 2 - 9 * X * Y + 3 * X - 3 * Y + 3
  have hA : ⟪a, v4⟫_ℂ = α * (f : ℂ) := by
    rw [s40]; simp only [f]; push_cast; rw [← hX, ← hY]; ring
  have hB : ⟪J a, v4⟫_ℂ = β * ((u : ℂ) + (w : ℂ) * ζ) := by
    rw [s41]; simp only [u, w]; push_cast; rw [← hX, ← hY]; ring
  have hnB : ‖(u : ℂ) + (w : ℂ) * ζ‖ ^ 2 = u ^ 2 - u * w + w ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hζ]
    nlinarith [him]
  have hc0 : qangle J a v4 = 1 - OrderFive.s / 3 := by
    rw [qangle, hA, hB, norm_mul, norm_mul, mul_pow, mul_pow, hnB, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have h1 : 6 * (X + Y) - (3 + OrderFive.s) = 0 := by linarith
    have h2 : 9 * (X * Y) - 1 = 0 := by linarith
    simp only [f, u, w]
    linear_combination
      (27/2*X^4 + 135*X^3*Y + 135*X*Y^3 + 27/2*Y^4 + 9/4*X^3*OrderFive.s +
        81/4*X^2*Y*OrderFive.s - 81/4*X*Y^2*OrderFive.s + 9/4*Y^3*OrderFive.s - 117/4*X^3 -
        171/4*X^2*Y - 639/4*X*Y^2 - 99/4*Y^3 - 15/4*X^2*OrderFive.s + 27/4*X*Y*OrderFive.s -
        3*Y^2*OrderFive.s + 57/4*X^2 + 315/4*X*Y + 15/2*Y^2 + 1/2*X*OrderFive.s +
        17/4*Y*OrderFive.s - 12*X + 15/4*Y - 7/4*OrderFive.s - 35/12) * h1 +
      (-54*X^3 - 54*Y^3 + 27*Y^2*OrderFive.s + 81*Y^2 - 27*Y*OrderFive.s - 63*Y +
        47/6*OrderFive.s + 37/2) * h2 +
      (9/4*X^3 + 81/4*X^2*Y - 81/4*X*Y^2 + 9/4*Y^3 - 15/4*X^2 + 27/4*X*Y - 3*Y^2 + 1/2*X +
        17/4*Y - 7/4) * hs
  -- iterated conjugation from the pair `(a, g b)`
  set g := q * p * q⁻¹ * p⁻¹
  have hg : g ∈ G := G.mul_mem (G.mul_mem (G.mul_mem hq hp) (G.inv_mem hq)) (G.inv_mem hp)
  have hgb : g b = v4 := rfl
  set r := g * q * g⁻¹
  have hr : r ∈ G := G.mul_mem (G.mul_mem hg hq) (G.inv_mem hg)
  have hrb : IsQRoot J r (g b) ζ := hqb.conj (hGJ g hg)
  obtain ⟨hrec, N, M, hNM, hper⟩ := angleSeq hp hr hpa hrb (hGJ p hp) (hGJ r hr)
  set c : ℕ → ℝ := fun n => qangle J a (conjRoot p r a (g b) n)
  have hcrec : ∀ n, c (n + 1) = 1 - 3 * c n * (1 - c n) := fun n => by
    have := hrec n
    simp only [ite_self, hζ] at this
    simp only [c]; rw [this]; ring
  have hc1 : ∀ n, c n ≤ 1 := fun n =>
    qangle_le_one ha (isQRoot_conjSeq hpa hrb (hGJ p hp) (hGJ r hr) n).1
  have hcc0 : c 0 = 1 - OrderFive.s / 3 := by simp only [c, conjRoot]; rw [hgb, hc0]
  have h23 := OrderFive.two_lt_s
  have h94 := OrderFive.s_lt
  obtain ⟨n, hn⟩ := angle_eq c hc1 hcrec hNM hper (by rw [hcc0]; linarith) (by rw [hcc0]; linarith)
  refine ne_third_of_conj c hcrec 1 (-1 / 3) (by rw [hcc0]; push_cast; ring) ?_ n hn
  push_cast; linarith

/-! ### Pairs of roots -/

/-- The admissible pairs `(x, y)`. -/
def OkR (x y : ℝ) : Prop := (x = 0 ∧ y = 0) ∨ (x = 1 / 3 ∧ y = 0) ∨ (x = 0 ∧ y = 1 / 3) ∨
  (x = 1 / 3 ∧ y = 1 / 3) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)

/-- **Preimages of admissible pairs** under `(x, y) ↦ ((1 - 3c/2)² + 3 (x - y)²/4, 3 x y)`,
`c = x + y`: admissible, `(2/3, 0)`, `(0, 2/3)`, or `c = (3 + √5)/6` with `x y = 1/9`. -/
theorem pull_real {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x' = (1 - 3 / 2 * (x + y)) ^ 2 + 3 / 4 * (x - y) ^ 2) (ey : y' = 3 * x * y)
    (h : OkR x' y') : OkR x y ∨ (x = 2 / 3 ∧ y = 0) ∨ (x = 0 ∧ y = 2 / 3) ∨
      (x + y = (3 + OrderFive.s) / 6 ∧ x * y = 1 / 9) := by
  have hs := OrderFive.s_sq
  have hs2 := OrderFive.two_lt_s
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    subst ex ey
  · exfalso; nlinarith [sq_nonneg (x - y), sq_nonneg (1 - 3 / 2 * (x + y))]
  · have hxy : x * y = 0 := by linarith
    rcases mul_eq_zero.mp hxy with h0 | h0 <;> subst h0
    · have : (y - 1 / 3) * (y - 2 / 3) = 0 := by linear_combination h1 / 3
      rcases mul_eq_zero.mp this with h3 | h3
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
    · have : (x - 1 / 3) * (x - 2 / 3) = 0 := by linear_combination h1 / 3
      rcases mul_eq_zero.mp this with h3 | h3
      · exact Or.inl (Or.inr (Or.inl ⟨by linarith, rfl⟩))
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
  · have e1 : 1 - 3 / 2 * (x + y) = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (1 - 3 / 2 * (x + y))]
    have e2 : x - y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (1 - 3 / 2 * (x + y))]
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
  · have hxy : x * y = 1 / 9 := by linarith
    have hq3 : (x + y - (3 + OrderFive.s) / 6) * (x + y - (3 - OrderFive.s) / 6) = 0 := by
      linear_combination h1 / 3 - 1 / 36 * hs + hxy
    rcases mul_eq_zero.mp hq3 with h3 | h3
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hxy⟩))
    · exfalso; nlinarith [sq_nonneg (x - y)]
  · have hxy : x * y = 0 := by linarith
    rcases mul_eq_zero.mp hxy with h0 | h0 <;> subst h0
    · have : y * (y - 1) = 0 := by linear_combination h1 / 3
      rcases mul_eq_zero.mp this with h3 | h3
      · exact Or.inl (Or.inl ⟨rfl, h3⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩)))))
    · have : x * (x - 1) = 0 := by linear_combination h1 / 3
      rcases mul_eq_zero.mp this with h3 | h3
      · exact Or.inl (Or.inl ⟨h3, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩)))))
  · exfalso
    have e1 : 1 - 3 / 2 * (x + y) = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (1 - 3 / 2 * (x + y))]
    have e2 : x - y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (1 - 3 / 2 * (x + y))]
    have : x = 1 / 3 := by linarith
    have : y = 1 / 3 := by linarith
    subst x y; norm_num at h2

/-- The common part of `pair_mem` and `pair_mem_weak`: for `dim_ℂ V > 2` the pair
`(|⟪a, b⟫|², |⟪J a, b⟫|²)` is admissible, or it is complex (`x y = 0`) and `dim_ℂ V ≤ 4`. -/
theorem pair_mem_aux [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2) :
    OkR (‖⟪a, b⟫_ℂ‖ ^ 2) (‖⟪J a, b⟫_ℂ‖ ^ 2) ∨
      (‖⟪a, b⟫_ℂ‖ ^ 2 * ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0 ∧ ¬ 4 < finrank ℂ V) := by
  have hs := OrderFive.s_sq
  have hs2 := OrderFive.two_lt_s
  have hs3 := OrderFive.s_lt
  have ha := hpa.1
  have hpJ := hGJ p hp
  have hqJ := hGJ q hq
  have him : ζ.im ^ 2 = 3 / 4 := by
    have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply, hζ] at this; nlinarith
  have hite : ∀ n, (if n = 0 then ζ else ζ) = ζ := fun n => by split_ifs <;> rfl
  set R := conjRoot p q a b with hRdef
  have hR : ∀ n, IsQRoot J (conjSeq p q n) (R n) ζ := fun n => by
    have := isQRoot_conjSeq hpa hqb hpJ hqJ n; rwa [hite] at this
  have hRG : ∀ n, conjSeq p q n ∈ G := conjSeq_mem hp hq
  have hRJ : ∀ n, ∀ x, J (conjSeq p q n x) = conjSeq p q n (J x) := conjSeq_comm hpJ hqJ
  set X : ℕ → ℝ := fun n => ‖⟪a, R n⟫_ℂ‖ ^ 2 with hXdef
  set Y : ℕ → ℝ := fun n => ‖⟪J a, R n⟫_ℂ‖ ^ 2 with hYdef
  have hX0 : ∀ n, 0 ≤ X n := fun n => by positivity
  have hY0 : ∀ n, 0 ≤ Y n := fun n => by positivity
  have hc1 : ∀ n, X n + Y n ≤ 1 := fun n => qangle_le_one ha (hR n).1
  have hXrec : ∀ n, X (n + 1) = (1 - 3 / 2 * (X n + Y n)) ^ 2 + 3 / 4 * (X n - Y n) ^ 2 :=
    fun n => by
      have h := (coordSeq hpa hqb hpJ hqJ n).1
      rw [hite, hζ, him] at h
      change X (n + 1) = _ at h; rw [h]; ring
  have hYrec : ∀ n, Y (n + 1) = 3 * X n * Y n := fun n => by
    have h := (coordSeq hpa hqb hpJ hqJ n).2
    rw [hite, him] at h
    change Y (n + 1) = _ at h; rw [h]; ring
  have hcrec : ∀ n, X (n + 1) + Y (n + 1) = 1 - 3 * (X n + Y n) * (1 - (X n + Y n)) :=
    fun n => by rw [hXrec, hYrec]; ring
  obtain ⟨N, M, hNM, hper⟩ := exists_conjRoot_periodic hp hq a b
  have hXper : ∀ j, X (N + 1 + j) = X (M + 1 + j) := fun j => by
    exact congrArg (fun v => ‖⟪a, v⟫_ℂ‖ ^ 2) (hper j)
  have hYper : ∀ j, Y (N + 1 + j) = Y (M + 1 + j) := fun j => by
    exact congrArg (fun v => ‖⟪J a, v⟫_ℂ‖ ^ 2) (hper j)
  set Ok : ℕ → Prop := fun n => OkR (X n) (Y n) ∨ (X n * Y n = 0 ∧ ¬ 4 < finrank ℂ V) with hOk
  -- going back
  have hpull : ∀ n, Ok (n + 1) → Ok n := by
    intro n h
    rcases h with h | ⟨h, hd⟩
    · rcases pull_real (hX0 n) (hY0 n) (hXrec n) (hYrec n) h with h' | h' | h' | h'
      · exact Or.inl h'
      · by_cases hd : 4 < finrank ℂ V
        · exact (false_of_complexPair hG hd hp (hRG n) hpJ (hRJ n) hpa (hR n) hζ
            (Or.inl h')).elim
        · exact Or.inr ⟨by rw [h'.2, mul_zero], hd⟩
      · by_cases hd : 4 < finrank ℂ V
        · exact (false_of_complexPair hG hd hp (hRG n) hpJ (hRJ n) hpa (hR n) hζ
            (Or.inr h')).elim
        · exact Or.inr ⟨by rw [h'.1, zero_mul], hd⟩
      · exact (false_of_qpoint hGJ hp (hRG n) hpa (hR n) hζ h'.1 h'.2).elim
    · rcases mul_eq_zero.mp h with h | h
      · -- `X (n + 1) = 0` forces `(X n, Y n) = (1/3, 1/3)`
        rw [hXrec] at h
        have e1 : 1 - 3 / 2 * (X n + Y n) = 0 := by
          nlinarith [sq_nonneg (X n - Y n), sq_nonneg (1 - 3 / 2 * (X n + Y n))]
        have e2 : X n - Y n = 0 := by
          nlinarith [sq_nonneg (X n - Y n), sq_nonneg (1 - 3 / 2 * (X n + Y n))]
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
      · rw [hYrec] at h
        exact Or.inr ⟨by linarith, hd⟩
  -- some pair is admissible
  have hex : ∃ n, OkR (X n) (Y n) := by
    by_cases h0 : X 0 + Y 0 = 0
    · exact ⟨0, Or.inl ⟨by linarith [hX0 0, hY0 0], by linarith [hX0 0, hY0 0]⟩⟩
    by_cases h1 : X 0 + Y 0 = 1
    · -- the angle stays `1`
      have hc : ∀ n, X n + Y n = 1 := fun n => by
        induction n with
        | zero => exact h1
        | succ n ih => rw [hcrec, ih]; ring
      set Z : ℕ → ℝ := fun n => 1 - Y n
      have hZrec : ∀ n, Z (n + 1) = 1 - 3 * Z n * (1 - Z n) := fun n => by
        simp only [Z]; rw [hYrec, show X n = 1 - Y n by linarith [hc n]]; ring
      by_cases hY01 : Y 0 = 0 ∨ Y 0 = 1
      · rcases hY01 with h | h
        · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith [hc 0], h⟩))))⟩
        · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith [hc 0], h⟩))))⟩
      push Not at hY01
      obtain ⟨n, hn⟩ := angle_eq Z (fun n => by simp only [Z]; linarith [hY0 n]) hZrec hNM
        (fun j => by simp only [Z, hYper]) (by simp only [Z]; intro h; apply hY01.2; linarith)
        (by simp only [Z]; intro h; apply hY01.1; linarith)
      exact (false_of_line hG (by omega) hp (hRG n) hpJ (hRJ n) hpa (hR n) hζ (hc n)
        (by change Y n = 2 / 3; simp only [Z] at hn; linarith)).elim
    · obtain ⟨m, hm⟩ := angle_eq (fun n => X n + Y n) hc1 hcrec hNM
        (fun j => by simp only [hXper, hYper]) h0 h1
      have hcm : ∀ k, X (m + k) + Y (m + k) = 1 / 3 := fun k => by
        induction k with
        | zero => exact hm
        | succ k ih => rw [← add_assoc, hcrec, ih]; ring
      set Z : ℕ → ℝ := fun k => Y (m + k)
      have hZrec : ∀ k, Z (k + 1) = Z k - 3 * Z k ^ 2 := fun k => by
        simp only [Z]
        rw [← add_assoc, hYrec, show X (m + k) = 1 / 3 - Y (m + k) by linarith [hcm k]]; ring
      have hZper : ∀ j, Z (N + 1 + j) = Z (M + 1 + j) := fun j => by
        simp only [Z]
        rw [show m + (N + 1 + j) = N + 1 + (m + j) by ring,
          show m + (M + 1 + j) = M + 1 + (m + j) by ring, hYper]
      rcases ycoord Z hZrec hNM hZper with h | h
      · refine ⟨m, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
        · have := hcm 0; simp only [Z, add_zero] at h this; linarith
        · simpa [Z] using h
      · refine ⟨m, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
        · have := hcm 0; simp only [Z, add_zero] at h this; linarith
        · simpa [Z] using h
  obtain ⟨n, hn⟩ := hex
  exact of_pull (P := Ok) hpull n (Or.inl hn)


/-- **Pairs of roots of order three.** Let `G` be a finite group of unitary maps commuting with
`J` which acts primitively on `V` with `dim_ℂ V > 4`, and let `p, q ∈ G` have roots `a, b` and the
same eigenvalue `ζ` with `Re ζ = -1/2`. Then `(|⟪a, b⟫|², |⟪J a, b⟫|²)` is one of `(0, 0)`,
`(1/3, 0)`, `(0, 1/3)`, `(1/3, 1/3)`, `(1, 0)`, `(0, 1)`.

Along the iterated conjugation the angle reaches `1/3` (`angle_eq`) unless it is `0` or `1`, and
then the pair becomes `(1/3, 0)` or `(0, 1/3)` (`ycoord`). Going back, every preimage of an
admissible pair is admissible or excluded by `false_of_complexPair`, `false_of_qpoint` or
`false_of_line`. -/
theorem pair_mem [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2) :
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0) ∨
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 1 / 3 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0) ∨
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1 / 3) ∨
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 1 / 3 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1 / 3) ∨
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 1 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0) ∨
    (‖⟪a, b⟫_ℂ‖ ^ 2 = 0 ∧ ‖⟪J a, b⟫_ℂ‖ ^ 2 = 1) := by
  rcases pair_mem_aux hG (by omega) hGJ hp hq hpa hqb hζ with h | ⟨-, h⟩
  · exact h
  · exact absurd hV h

/-- **Pairs of roots of order three in any dimension `> 2`.** Under the hypotheses of `pair_mem`
with `dim_ℂ V > 2` instead of `dim_ℂ V > 4`, the pair `(x, y) = (|⟪a, b⟫|², |⟪J a, b⟫|²)` is
admissible (`OkR`) or complex, `x y = 0`. -/
theorem pair_mem_weak [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2) :
    OkR (‖⟪a, b⟫_ℂ‖ ^ 2) (‖⟪J a, b⟫_ℂ‖ ^ 2) ∨ ‖⟪a, b⟫_ℂ‖ ^ 2 * ‖⟪J a, b⟫_ℂ‖ ^ 2 = 0 :=
  (pair_mem_aux hG hV hGJ hp hq hpa hqb hζ).imp_right And.left

end OrderThree

end SymplecticReflectionGroup
