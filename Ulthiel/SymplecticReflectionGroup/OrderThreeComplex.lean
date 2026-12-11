module

public import Ulthiel.SymplecticReflectionGroup.OrderFiveLines
public import Ulthiel.LinearAlgebra.FiniteOrderTrace

/-!
# Complex pairs of reflections of order three

Let `p, q` be symplectic reflections in a finite group `G` of unitary maps commuting with `J`,
with roots `a, b` and the same eigenvalue `ζ`, `Re ζ = -1/2`. Call the pair *complex* if
`⟪J a, b⟫ = 0`. We show that the angle `c = |⟪a, b⟫|²` of a complex pair lies in
`{0, 1/3, 2/3, 1, (3 ± √5)/6}` (`OrderThree.complexPair_mem`). No primitivity and no bound on the
dimension is needed.

Iterated conjugation by `p` (`conjSeq`) keeps the pair complex and moves `e = 3c - 1` by
`e ↦ e (e - 1)` (`coordSeq`). In a finite group this sequence is eventually periodic. On
`[-1, 2]` the map strictly decreases the function `potential` away from its fixed points `0` and
`2`, so the sequence reaches `0` or `2`. Going back, `e` lies in the preimage tree of `{0, 2}`.
From the second step on, `e ≥ -1/4`, which excludes the preimages `-1` of `2` and `(1 - √5)/2` of
`1`. The preimages of `(1 + √5)/2` are excluded by Galois theory: for a complex pair,
`p q⁻¹ + (p q⁻¹)⁻¹ = e` on the span of `a, J a, b, J b` (`add_symm_of_complexPair`), so
`e = μ + μ⁻¹` for a root of unity `μ`. If `e (e - 1) = (1 + √5)/2`, a Galois conjugate `μ^k`
satisfies `e' (e' - 1) = (1 - √5)/2 < -1/4` for the real number `e' = μ^k + μ^{-k}`
(`Module.End.exists_pow_aeval_eq_neg`), which is impossible.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate Polynomial
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- If `u v + u⁻¹ v = τ v` for some `v ≠ 0` and `u^m = 1`, then `τ = μ + μ⁻¹` for some `μ` with
`μ^m = 1`: `u` has an eigenvector in the span of `v, u v` whose eigenvalue is a root of
`X² - τ X + 1`. -/
theorem exists_pow_eq_one_add_inv {u : V ≃ₗᵢ[ℂ] V} {m : ℕ} (hum : u ^ m = 1) {v : V} (hv : v ≠ 0)
    {τ : ℂ} (h : u v + u.symm v = τ • v) : ∃ μ : ℂ, μ ^ m = 1 ∧ μ + μ⁻¹ = τ := by
  have h2 : u (u v) = τ • u v - v := by
    have := congrArg u h
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_smul] at this
    rw [← this]; abel
  have hpow : ∀ (μ : ℂ) (x : V), u x = μ • x → ∀ n : ℕ, (u ^ n) x = μ ^ n • x := by
    intro μ x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ u n, LinearIsometryEquiv.coe_mul, Function.comp_apply, hx,
        LinearIsometryEquiv.map_smul, ih, smul_smul, ← pow_succ']
  have heig : ∀ (μ : ℂ) (x : V), x ≠ 0 → u x = μ • x → μ ^ m = 1 := by
    intro μ x hx hux
    have := hpow μ x hux m
    rw [hum] at this
    change x = μ ^ m • x at this
    have h0 : (μ ^ m - 1) • x = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx)
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (τ ^ 2 - 4)
  set l := (τ + z) / 2
  have hl : l * (τ - l) = 1 := by simp only [l]; linear_combination (1 / 4 : ℂ) * hz
  by_cases hw : u v - l • v = 0
  · refine ⟨l, heig l v hv (sub_eq_zero.mp hw), ?_⟩
    rw [inv_eq_of_mul_eq_one_right hl]; ring
  · have huw : u (u v - l • v) = (τ - l) • (u v - l • v) := by
      rw [map_sub, LinearIsometryEquiv.map_smul, h2]
      linear_combination (norm := module) hl • v
    refine ⟨τ - l, heig _ _ hw huw, ?_⟩
    rw [inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hl)]; ring

/-- A function which `e ↦ e (e - 1)` strictly decreases on `[-1, 2]` away from `0` and `2`. -/
noncomputable def potential (t : ℝ) : ℝ := if 0 ≤ t then t else -t + t ^ 2 - t ^ 3

theorem potential_lt {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 2) (h0 : t ≠ 0) (h2' : t ≠ 2) :
    potential (t * (t - 1)) < potential t := by
  unfold potential
  rcases lt_or_gt_of_ne h0 with ht | ht
  · rw [ite_eq_left (by nlinarith), ite_eq_right (by linarith)]
    nlinarith [pow_pos (neg_pos.mpr ht) 3]
  · rw [ite_eq_left ht.le]
    by_cases ht1 : t < 1
    · rw [ite_eq_right (by nlinarith)]
      have e : t - (-(t * (t - 1)) + (t * (t - 1)) ^ 2 - (t * (t - 1)) ^ 3) =
          t ^ 3 * (2 - t - (1 - t) ^ 3) := by ring
      have h3 : (1 - t) ^ 3 < 1 := by
        have : 0 < 1 - t := by linarith
        nlinarith [pow_pos this 2, pow_pos this 3]
      nlinarith [pow_pos ht 3]
    · rw [ite_eq_left (by nlinarith)]
      have : t < 2 := lt_of_le_of_ne h2 h2'
      nlinarith

/-- `5` is not the square of a rational number. -/
theorem sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro hq
  have hirr : Irrational (Real.sqrt 5) := by
    have := Nat.prime_five.irrational_sqrt
    exact_mod_cast this
  apply hirr
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq

/-- **No conjugate of the golden ratio.** For a complex pair of reflections with eigenvalue `ζ`,
`Re ζ = -1/2`, in a finite group, `e = 3 |⟪a, b⟫|² - 1` does not satisfy
`e (e - 1) = (1 + √5)/2`. -/
theorem ne_golden {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2)
    (hab : ⟪J a, b⟫_ℂ = 0) :
    (3 * ‖⟪a, b⟫_ℂ‖ ^ 2 - 1) * (3 * ‖⟪a, b⟫_ℂ‖ ^ 2 - 1 - 1) ≠ (1 + OrderFive.s) / 2 := by
  intro he
  have hs := OrderFive.s_sq
  have hs2 := OrderFive.two_lt_s
  set e := 3 * ‖⟪a, b⟫_ℂ‖ ^ 2 - 1 with he_def
  -- `p q⁻¹ + (p q⁻¹)⁻¹ = e` at `a`
  have hqs := hqb.symm
  have hqsJ : ∀ x, J (q.symm x) = q.symm (J x) := fun x => q.injective (by rw [← hGJ q hq]; simp)
  have hkey := add_symm_of_complexPair (hGJ p hp) hqsJ hpa hqs hab a
    (subset_span (by simp))
  have hτ : 2 * ζ.re + (2 - 2 * ζ.re) * ‖⟪a, b⟫_ℂ‖ ^ 2 = e := by rw [hζ]; ring
  rw [hτ] at hkey
  set u := p * q.symm
  have hu : u ∈ G := G.mul_mem hp (show q.symm ∈ G from G.inv_mem hq)
  have hfin : IsOfFinOrder u := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : G))
  have ha0 : a ≠ 0 := fun h => by
    have := hpa.1; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨μ, hμm, hμ⟩ := exists_pow_eq_one_add_inv (pow_orderOf_eq_one u) ha0 hkey
  -- Galois conjugation
  set P : ℚ[X] := 2 * (X ^ 2 - X) - 1
  have hP : aeval (μ + μ⁻¹) P = ((OrderFive.s : ℝ) : ℂ) := by
    rw [hμ]
    simp only [P, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    have := congrArg (fun t : ℝ => (t : ℂ)) he
    push_cast at this
    linear_combination 2 * this
  obtain ⟨k, hk⟩ := Module.End.exists_pow_aeval_eq_neg hfin.orderOf_pos hμm P
    (d := 5) (s := ((OrderFive.s : ℝ) : ℂ)) (by push_cast; rw [← Complex.ofReal_pow, hs]; norm_num) sq_ne_five hP
  set ν := μ ^ k
  have hν : ‖ν‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one (n := orderOf u) ?_ hfin.orderOf_pos.ne'
    rw [← pow_mul, mul_comm, pow_mul, hμm, one_pow]
  have hνi : ν⁻¹ = conj ν := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hν]; simp
  rw [hνi, Complex.add_conj] at hk
  simp only [P, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat] at hk
  have hk' : 2 * ((2 * ν.re) ^ 2 - 2 * ν.re) - 1 = -OrderFive.s := by
    have := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq,
      Complex.one_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      Complex.sub_im] at this
    nlinarith [this]
  nlinarith [sq_nonneg (2 * ν.re - 1 / 2)]

/-- **Angles of complex pairs of order three.** Let `p, q` be reflections with eigenvalue `ζ`,
`Re ζ = -1/2`, in a finite group of unitary maps commuting with `J`, with roots `a, b` such that
`⟪J a, b⟫ = 0`. Then `|⟪a, b⟫|² ∈ {0, 1/3, 2/3, 1, (3 + √5)/6, (3 - √5)/6}`. -/
theorem complexPair_mem {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G)
    {a b : V} {ζ : ℂ} (hpa : IsQRoot J p a ζ) (hqb : IsQRoot J q b ζ) (hζ : ζ.re = -1 / 2)
    (hab : ⟪J a, b⟫_ℂ = 0) :
    ‖⟪a, b⟫_ℂ‖ ^ 2 = 0 ∨ ‖⟪a, b⟫_ℂ‖ ^ 2 = 1 / 3 ∨ ‖⟪a, b⟫_ℂ‖ ^ 2 = 2 / 3 ∨
      ‖⟪a, b⟫_ℂ‖ ^ 2 = 1 ∨ ‖⟪a, b⟫_ℂ‖ ^ 2 = (3 + OrderFive.s) / 6 ∨
      ‖⟪a, b⟫_ℂ‖ ^ 2 = (3 - OrderFive.s) / 6 := by
  have hs := OrderFive.s_sq
  have hs2 := OrderFive.two_lt_s
  have hpJ := hGJ p hp
  have hqJ := hGJ q hq
  have him : ζ.im ^ 2 = 3 / 4 := by
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
    rw [hζ] at h1; linarith
  have hite : ∀ n, (if n = 0 then ζ else ζ) = ζ := fun n => by split_ifs <;> rfl
  have hR : ∀ n, IsQRoot J (conjSeq p q n) (conjRoot p q a b n) ζ := fun n => by
    have := isQRoot_conjSeq hpa hqb hpJ hqJ n; rwa [hite] at this
  set X : ℕ → ℝ := fun n => ‖⟪a, conjRoot p q a b n⟫_ℂ‖ ^ 2 with hX
  set Y : ℕ → ℝ := fun n => ‖⟪J a, conjRoot p q a b n⟫_ℂ‖ ^ 2 with hY
  have hY0 : ∀ n, Y n = 0 := by
    intro n
    induction n with
    | zero => simp only [hY, conjRoot, hab, norm_zero]; ring
    | succ n ih =>
      have h := (coordSeq hpa hqb hpJ hqJ n).2
      rw [hite] at h
      simp only [hY] at ih ⊢
      rw [h, ih, mul_zero]
  have hrec : ∀ n, X (n + 1) = 1 - 3 * X n + 3 * X n ^ 2 := by
    intro n
    have h := (coordSeq hpa hqb hpJ hqJ n).1
    rw [hite] at h
    have h0 := hY0 n
    simp only [hY] at h0
    simp only [hX]
    rw [h, h0, hζ, him]; ring
  have hXq : ∀ n, X n = qangle J a (conjRoot p q a b n) := fun n => by
    have := hY0 n
    simp only [hY] at this
    simp only [hX, qangle, this, add_zero]
  have hX0 : ∀ n, 0 ≤ X n := fun n => by positivity
  have hX1 : ∀ n, X n ≤ 1 := fun n => by
    rw [hXq]; exact qangle_le_one hpa.1 (hR n).1
  set e : ℕ → ℝ := fun n => 3 * X n - 1 with he
  have hrec' : ∀ n, e (n + 1) = e n * (e n - 1) := fun n => by
    simp only [he, hrec]; ring
  have he1 : ∀ n, -1 ≤ e n := fun n => by simp only [he]; linarith [hX0 n]
  have he2 : ∀ n, e n ≤ 2 := fun n => by simp only [he]; linarith [hX1 n]
  have he4 : ∀ n, -1 / 4 ≤ e (n + 1) := fun n => by rw [hrec']; nlinarith [sq_nonneg (e n - 1 / 2)]
  -- the sequence reaches `0` or `2`
  have hreach : ∃ n, e n = 0 ∨ e n = 2 := by
    by_contra! hno
    obtain ⟨N, M, hNM, hper⟩ := (angleSeq hp hq hpa hqb hpJ hqJ).2
    have hanti : StrictAnti (fun n => potential (e n)) := by
      refine strictAnti_nat_of_succ_lt fun n => ?_
      simp only [hrec']
      exact potential_lt (he1 n) (he2 n) (hno n).1 (hno n).2
    have h1 := hanti (show N + 1 < M + 1 by omega)
    have h2 : e (N + 1) = e (M + 1) := by
      have := hper 0
      simp only [add_zero] at this
      simp only [he, hXq, this]
    simp only [h2] at h1
    exact lt_irrefl _ h1
  -- no golden ratio from the second step on
  have hng : ∀ n, e (n + 1) ≠ (1 + OrderFive.s) / 2 := by
    intro n h
    rw [hrec'] at h
    have hab' : ⟪J a, conjRoot p q a b n⟫_ℂ = 0 := by
      have := hY0 n; simp only [hY] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    exact ne_golden hGJ hp (conjSeq_mem hp hq n) hpa (hR n) hζ hab' h
  -- going back from the second step on
  have hback : ∀ n, (e (n + 2) = 0 ∨ e (n + 2) = 1 ∨ e (n + 2) = 2) →
      e (n + 1) = 0 ∨ e (n + 1) = 1 ∨ e (n + 1) = 2 := by
    intro n h
    have h4 := he4 n
    have hg := hng n
    rw [hrec'] at h
    rcases h with h | h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact h
      · right; left; linarith
    · have : (2 * e (n + 1) - 1 - OrderFive.s) * (2 * e (n + 1) - 1 + OrderFive.s) = 0 := by
        linear_combination 4 * h - hs
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by linarith) hg
      · exfalso; linarith
    · have : (e (n + 1) - 2) * (e (n + 1) + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · right; right; linarith
      · exfalso; linarith
  have hone : e 1 = 0 ∨ e 1 = 1 ∨ e 1 = 2 := by
    obtain ⟨n, hn⟩ := hreach
    rcases n with _ | n
    · rw [hrec' 0]
      rcases hn with h | h <;> rw [h] <;> norm_num
    · have : ∀ j, (e (1 + j) = 0 ∨ e (1 + j) = 1 ∨ e (1 + j) = 2) →
          e 1 = 0 ∨ e 1 = 1 ∨ e 1 = 2 := by
        intro j
        induction j with
        | zero => exact id
        | succ j ih =>
          intro h
          apply ih
          rw [show 1 + j = j + 1 by omega]
          exact hback j (by rwa [show j + 2 = 1 + (j + 1) by omega])
      refine this n ?_
      rw [show 1 + n = n + 1 by omega]
      rcases hn with h | h
      · left; exact h
      · right; right; exact h
  -- the first step
  rw [hrec' 0] at hone
  have hX0' : X 0 = ‖⟪a, b⟫_ℂ‖ ^ 2 := rfl
  rw [← hX0']
  have he0 : e 0 = 3 * X 0 - 1 := rfl
  rcases hone with h | h | h
  · rcases mul_eq_zero.mp h with h | h
    · right; left; linarith
    · right; right; left; linarith
  · have : (2 * e 0 - 1 - OrderFive.s) * (2 * e 0 - 1 + OrderFive.s) = 0 := by
      linear_combination 4 * h - hs
    rcases mul_eq_zero.mp this with h' | h'
    · right; right; right; right; left; linarith
    · right; right; right; right; right; linarith
  · have : (e 0 - 2) * (e 0 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · right; right; right; left; linarith
    · left; linarith

end OrderThree

end SymplecticReflectionGroup
