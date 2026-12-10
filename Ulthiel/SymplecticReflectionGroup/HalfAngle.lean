module

public import Ulthiel.SymplecticReflectionGroup.ThreeSystemsU
public import Ulthiel.SymplecticReflectionGroup.AngleArith

/-!
# Roots at angle `1/2`

Let `R` be a set of unit vectors of `V` that is closed under multiplication by unit quaternions
and under the reflections `r_a v = v - 2⟨a, v⟩a`, and whose angles `|⟨a, b⟩|²` lie in
`{0, 1/4, 1/2, 1, (3 ± √5)/8}` (`SymplecticReflectionGroup.IsRootSystem`). The roots of the
reflections of order two of a primitive symplectic reflection group with `dim_ℂ V > 4` form such
a set (`SymplecticReflectionGroup.isRootSystem_roots2`). This file contains the statements about
`R` alone that show: if two roots have angle `1/2`, then `R` contains a `B₃`-frame or the group
is imprimitive. The group-theoretic part is in `Ulthiel.SymplecticReflectionGroup.HalfAnglePrimitive`.

## Frames

A `B₂`-frame is a pair of orthogonal roots `g₁, g₂` such that `(g₁ + g₂)/√2` is a root; then
`(g₁ - g₂)/√2` is a root as well. A `B₃`-frame consists of three orthogonal roots, each two of
which form a `B₂`-frame. Two roots at angle `1/2` give a `B₂`-frame
(`SymplecticReflectionGroup.exists_isB2`).

## A root outside a `B₂`-plane

Let `x` be a root and let `m₁, m₂` be the squared norms of its coordinates with respect to a
`B₂`-frame, and `α, β` those with respect to the second frame `(g₁ ± g₂)/√2`. If
`0 < m₁ + m₂ < 1`, then these numbers and `(1 - 2(m₁ + m₂))²` are angles, and the
Cauchy–Schwarz inequality holds in both frames. This leaves few patterns
(`SymplecticReflectionGroup.pattern_cases`). All of them give a `B₃`-frame, except the pattern in
which all four numbers are `1/4` (`SymplecticReflectionGroup.hasB3_or_d`).

## `V`-frames

Fix a pure unit quaternion `v`. A `V`-frame is an orthonormal family `f₁, …, f_k` such that
`(fᵢ + u fⱼ)/√2` is a root for all `i ≠ j` and `u ∈ {±1, ±v}`. A root with the pattern
`(1/4, 1/4 | 1/4, 1/4)` gives a `V`-frame of size three
(`SymplecticReflectionGroup.exists_vFrame_three`). A root with exactly one nonzero coordinate,
of squared norm `1/2`, extends a `V`-frame (`SymplecticReflectionGroup.IsVFrame.extend`).
Without a `B₃`-frame, the coordinates of a root with respect to two vectors of a `V`-frame have
squared norms adding up to `0`, `1/2` or `1` (`SymplecticReflectionGroup.IsVFrame.pair`), and no
three of them are `1/4` (`SymplecticReflectionGroup.false_of_triple`).
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Root systems and `B₂`-frames -/

/-- `1/√2` as a quaternion. -/
noncomputable def isq : ℍ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem isq_mul_isq : isq * isq = (1 / 2 : ℝ) := by
  rw [isq, ← Quaternion.coe_mul]
  congr 1
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem star_isq : star isq = isq := Quaternion.star_coe _

theorem normSq_isq : normSq isq = 1 / 2 := by
  rw [isq, Quaternion.normSq_coe, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem isq_comm (q : ℍ) : isq * q = q * isq := Quaternion.coe_commutes _ _

theorem normSq_mul_isq (q : ℍ) : normSq (q * isq) = normSq q / 2 := by
  rw [normSq.map_mul, normSq_isq]; ring

theorem two_isq_isq : 2 * (isq * isq) = 1 := by
  rw [isq_mul_isq, show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num

theorem re_sq_le_normSq (q : ℍ) : q.re ^ 2 ≤ normSq q := by
  rw [normSq_def']; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- Cauchy–Schwarz for the two frames of a `B₂`-plane. -/
theorem sq_sub_le (a b : ℍ) :
    (normSq (a + b) / 2 - normSq (a - b) / 2) ^ 2 ≤ 4 * normSq a * normSq b := by
  have e : normSq (a + b) / 2 - normSq (a - b) / 2 = 2 * (a * star b).re := by
    simp only [normSq_def', Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add,
      Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [e]
  have := re_sq_le_normSq (a * star b)
  rw [normSq.map_mul, normSq_star] at this
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- A set of unit vectors closed under quaternion units and reflections, with all angles in
`IsAngle`. -/
structure IsRootSystem (J : QuaternionicStructure V) (R : Set V) : Prop where
  norm_eq : ∀ a ∈ R, ‖a‖ = 1
  qsmul_mem : ∀ a ∈ R, ∀ q : ℍ, normSq q = 1 → J.qsmul q a ∈ R
  qrefl_mem : ∀ a ∈ R, ∀ b ∈ R, qrefl J a b ∈ R
  angle : ∀ a ∈ R, ∀ b ∈ R, IsAngle (normSq (J.qinner a b))

/-- A `B₂`-frame: orthogonal roots `g₁, g₂` with `(g₁ + g₂)/√2` a root. -/
structure IsB2 (J : QuaternionicStructure V) (R : Set V) (g₁ g₂ : V) : Prop where
  mem₁ : g₁ ∈ R
  mem₂ : g₂ ∈ R
  orth : J.qinner g₁ g₂ = 0
  diag : J.qsmul isq (g₁ + g₂) ∈ R

/-- `R` contains a `B₃`-frame. -/
def HasB3 (J : QuaternionicStructure V) (R : Set V) : Prop :=
  ∃ g : Fin 3 → V, (∀ i, g i ∈ R) ∧ (∀ i j, i ≠ j → J.qinner (g i) (g j) = 0) ∧
    ∀ i j, i ≠ j → J.qsmul isq (g i + g j) ∈ R

variable {R : Set V}

theorem IsRootSystem.qinner_self (hR : IsRootSystem J R) {a : V} (ha : a ∈ R) :
    J.qinner a a = 1 :=
  qinner_self_of_norm (hR.norm_eq a ha)

theorem qinner_isq_left (a b v : V) :
    J.qinner (J.qsmul isq (a + b)) v = (J.qinner a v + J.qinner b v) * isq := by
  rw [qinner_qsmul_left, qinner_add_left, star_isq]

theorem qinner_isq_left_sub (a b v : V) :
    J.qinner (J.qsmul isq (a - b)) v = (J.qinner a v - J.qinner b v) * isq := by
  rw [qinner_qsmul_left, qinner_sub_left, star_isq]

theorem qinner_isq_right (a v w : V) :
    J.qinner a (J.qsmul isq (v + w)) = isq * (J.qinner a v + J.qinner a w) := by
  rw [qinner_qsmul_right, qinner_add_right]

theorem IsB2.symm {g₁ g₂ : V} (h : IsB2 J R g₁ g₂) : IsB2 J R g₂ g₁ :=
  ⟨h.mem₂, h.mem₁, by rw [J.qinner_comm, h.orth, star_zero], by rw [add_comm]; exact h.diag⟩

theorem qrefl_isq (g₁ g₂ : V) (h1 : J.qinner g₂ g₁ = 0) (h2 : J.qinner g₂ g₂ = 1) :
    qrefl J g₂ (J.qsmul isq (g₁ + g₂)) = J.qsmul isq (g₁ - g₂) := by
  rw [qrefl, qinner_isq_right, h1, h2, zero_add, mul_one, qsmul_add, qsmul_sub,
    show 2 * isq = isq + isq by noncomm_ring, add_qsmul]
  abel

theorem IsB2.diag_sub (hR : IsRootSystem J R) {g₁ g₂ : V} (h : IsB2 J R g₁ g₂) :
    J.qsmul isq (g₁ - g₂) ∈ R := by
  rw [← qrefl_isq g₁ g₂ (by rw [J.qinner_comm, h.orth, star_zero]) (hR.qinner_self h.mem₂)]
  exact hR.qrefl_mem _ h.mem₂ _ h.diag

theorem isq_isq_add (g₁ g₂ : V) :
    J.qsmul isq (J.qsmul isq (g₁ + g₂) + J.qsmul isq (g₁ - g₂)) = g₁ := by
  rw [← qsmul_add, ← mul_qsmul, show g₁ + g₂ + (g₁ - g₂) = g₁ + g₁ by abel,
    show g₁ + g₁ = J.qsmul 2 g₁ by rw [show (2 : ℍ) = 1 + 1 by norm_num, add_qsmul, one_qsmul],
    ← mul_qsmul, show isq * isq * 2 = 1 by rw [← two_isq_isq]; noncomm_ring, one_qsmul]

/-- The second frame `(g₁ + g₂)/√2, (g₁ - g₂)/√2` of a `B₂`-plane. -/
theorem IsB2.rot (hR : IsRootSystem J R) {g₁ g₂ : V} (h : IsB2 J R g₁ g₂) :
    IsB2 J R (J.qsmul isq (g₁ + g₂)) (J.qsmul isq (g₁ - g₂)) := by
  refine ⟨h.diag, h.diag_sub hR, ?_, by rw [isq_isq_add]; exact h.mem₁⟩
  rw [qinner_isq_left, qinner_qsmul_right, qinner_qsmul_right, qinner_sub_right,
    qinner_sub_right, hR.qinner_self h.mem₁, hR.qinner_self h.mem₂, J.qinner_comm g₁ g₂, h.orth]
  simp

/-! ### Coordinates of a root with respect to a `B₂`-frame -/

/-- The hypotheses of `pattern_cases` for a root `x` and a `B₂`-frame. -/
theorem IsB2.pattern (hR : IsRootSystem J R) {g₁ g₂ x : V} (h : IsB2 J R g₁ g₂) (hx : x ∈ R)
    (h0 : 0 < normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x))
    (h1 : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) < 1) :
    let m1 := normSq (J.qinner g₁ x)
    let m2 := normSq (J.qinner g₂ x)
    let α := normSq (J.qinner (J.qsmul isq (g₁ + g₂)) x)
    let β := normSq (J.qinner (J.qsmul isq (g₁ - g₂)) x)
    (m1 = 1 / 2 ∧ m2 = 0) ∨ (m1 = 0 ∧ m2 = 1 / 2) ∨ (α = 1 / 2 ∧ β = 0) ∨
    (α = 0 ∧ β = 1 / 2) ∨ (m1 = 1 / 4 ∧ m2 = 1 / 4 ∧ α = 1 / 4 ∧ β = 1 / 4) ∨
    (m1 + m2 = 3 / 4 ∧ (m1 = 1 / 2 ∨ m2 = 1 / 2 ∨ α = 1 / 2 ∨ β = 1 / 2)) ∨
    ((m1 + m2 = (5 - Real.sqrt 5) / 8 ∨ m1 + m2 = (5 + Real.sqrt 5) / 8) ∧
      (16 * m1 * (1 - (m1 + m2)) = 1 ∨ 16 * m2 * (1 - (m1 + m2)) = 1 ∨
        16 * α * (1 - (m1 + m2)) = 1 ∨ 16 * β * (1 - (m1 + m2)) = 1)) := by
  intro m1 m2 α β
  set x1 := J.qinner g₁ x
  set x2 := J.qinner g₂ x
  have hα : α = normSq (x1 + x2) / 2 := by
    simp only [α, qinner_isq_left, normSq_mul_isq]; rfl
  have hβ : β = normSq (x1 - x2) / 2 := by
    simp only [β, qinner_isq_left_sub, normSq_mul_isq]; rfl
  -- the double reflection
  have hs : J.qinner x (qrefl J g₁ (qrefl J g₂ x)) = (((1 - 2 * (m1 + m2)) : ℝ) : ℍ) := by
    rw [qinner_qrefl, qinner_qrefl, qinner_qrefl, hR.qinner_self hx, J.qinner_comm g₁ x,
      J.qinner_comm g₂ x, h.orth]
    simp only [mul_zero, sub_zero, mul_assoc, Quaternion.self_mul_star]
    simp only [m1, m2]
    push_cast
    rw [show (((2 : ℝ)) : ℍ) = 2 from by norm_cast]
    noncomm_ring
  have hsA : IsAngle ((1 - 2 * (m1 + m2)) ^ 2) := by
    have := hR.angle x hx _ (hR.qrefl_mem _ h.mem₁ _ (hR.qrefl_mem _ h.mem₂ _ hx))
    rwa [hs, Quaternion.normSq_coe] at this
  refine pattern_cases (hR.angle _ h.mem₁ _ hx) (hR.angle _ h.mem₂ _ hx)
    (hR.angle _ h.diag _ hx) (hR.angle _ (h.diag_sub hR) _ hx) h0 h1 hsA ?_ ?_ ?_
  · rw [hα, hβ]; linarith [normSq_add_add_normSq_sub x1 x2]
  · rw [hα, hβ]; exact sq_sub_le x1 x2
  · have hab : (x1 + x2) * isq + (x1 - x2) * isq = x1 * (2 * isq) := by noncomm_ring
    have hab' : (x1 + x2) * isq - (x1 - x2) * isq = x2 * (2 * isq) := by noncomm_ring
    have h2i : normSq (2 * isq) = 2 := by
      rw [normSq.map_mul, normSq_isq, show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast,
        Quaternion.normSq_coe]; norm_num
    have := sq_sub_le ((x1 + x2) * isq) ((x1 - x2) * isq)
    rw [hab, hab', normSq.map_mul x1, normSq.map_mul x2, h2i] at this
    have eα : α = normSq ((x1 + x2) * isq) := by simp only [α, qinner_isq_left]; rfl
    have eβ : β = normSq ((x1 - x2) * isq) := by simp only [β, qinner_isq_left_sub]; rfl
    rw [eα, eβ]
    convert this using 2
    simp only [m1, m2, x1, x2]; ring

/-! ### From a coordinate pattern to a `B₃`-frame -/

theorem mk_hasB3 {a b c : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hab : J.qinner a b = 0)
    (hac : J.qinner a c = 0) (hbc : J.qinner b c = 0) (dab : J.qsmul isq (a + b) ∈ R)
    (dac : J.qsmul isq (a + c) ∈ R) (dbc : J.qsmul isq (b + c) ∈ R) : HasB3 J R := by
  have hba : J.qinner b a = 0 := by rw [J.qinner_comm, hab, star_zero]
  have hca : J.qinner c a = 0 := by rw [J.qinner_comm, hac, star_zero]
  have hcb : J.qinner c b = 0 := by rw [J.qinner_comm, hbc, star_zero]
  refine ⟨![a, b, c], fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    exacts [ha, hb, hc]
  · fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hab
    | exact hac
    | exact hbc
    | exact hba
    | exact hca
    | exact hcb
  · fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact dab
    | exact dac
    | exact dbc
    | (rw [add_comm]; exact dab)
    | (rw [add_comm]; exact dac)
    | (rw [add_comm]; exact dbc)

theorem two_isq_mul_half : 2 * isq * ((1 / 2 : ℝ) : ℍ) = isq := by
  rw [isq, show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul, ← Quaternion.coe_mul]
  congr 1; ring

theorem isq_two_isq : isq * (2 * isq) = 1 := by rw [← two_isq_isq]; noncomm_ring

/-- **A `B₃`-frame from a pattern.** If a root `x` is orthogonal to `g₂` and
`|⟨g₁, x⟩|² = 1/2` for a `B₂`-frame `g₁, g₂`, then `R` contains a `B₃`-frame. -/
theorem hasB3_of_pattern (hR : IsRootSystem J R) {g₁ g₂ x : V} (hB : IsB2 J R g₁ g₂)
    (hx : x ∈ R) (h2 : J.qinner g₂ x = 0) (h1 : normSq (J.qinner g₁ x) = 1 / 2) :
    HasB3 J R := by
  set c := J.qinner g₁ x
  set q : ℍ := 2 * isq * star c
  have hq : normSq q = 1 := by
    simp only [q, normSq.map_mul, normSq_star, normSq_isq, h1,
      show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe]; norm_num
  set x' := J.qsmul q x
  have hx' : x' ∈ R := hR.qsmul_mem x hx q hq
  have c1 : J.qinner g₁ x' = isq := by
    rw [qinner_qsmul_right, mul_assoc, Quaternion.star_mul_self, h1, two_isq_mul_half]
  have c2 : J.qinner g₂ x' = 0 := by rw [qinner_qsmul_right, h2, mul_zero]
  have h11 := hR.qinner_self hB.mem₁
  have h22 := hR.qinner_self hB.mem₂
  have h21 : J.qinner g₂ g₁ = 0 := by rw [J.qinner_comm, hB.orth, star_zero]
  set y := J.qsmul (2 * isq) x' - g₁
  have hy : y ∈ R := by
    set z := qrefl J g₁ x' with hzdef
    have hz : J.qinner g₁ z = -isq := by
      rw [hzdef, qinner_qrefl, c1, h11]; noncomm_ring
    have e : qrefl J z g₁ = y := by
      rw [qrefl, J.qinner_comm, hz, star_neg, star_isq, hzdef, qrefl, c1]
      simp only [y, mul_neg, neg_qsmul, qsmul_sub, ← mul_qsmul]
      rw [show -(2 * isq) * (2 * isq) = -(1 + 1) by
        rw [neg_mul, show 2 * isq * (2 * isq) = 2 * (2 * (isq * isq)) by noncomm_ring,
          two_isq_isq]
        norm_num, neg_qsmul, add_qsmul, one_qsmul]
      abel
    rw [← e]
    exact hR.qrefl_mem _ (hR.qrefl_mem _ hB.mem₁ _ hx') _ hB.mem₁
  have d1 : J.qsmul isq (g₁ + y) = x' := by
    simp only [y, add_sub_cancel, ← mul_qsmul, isq_two_isq, one_qsmul]
  refine mk_hasB3 hB.mem₁ hB.mem₂ hy hB.orth ?_ ?_ hB.diag (d1 ▸ hx') ?_
  · simp only [y, qinner_sub_right, qinner_qsmul_right, c1, h11]
    rw [← two_isq_isq]; noncomm_ring
  · simp only [y, qinner_sub_right, qinner_qsmul_right, c2, h21, mul_zero, sub_zero]
  · -- `(g₂ + y)/√2 = r_{g₂} r_e x'` with `e = (g₁ + g₂)/√2`
    have he : J.qinner (J.qsmul isq (g₁ + g₂)) x' = ((1 / 2 : ℝ) : ℍ) := by
      rw [qinner_isq_left, c1, c2, add_zero, isq_mul_isq]
    have hw : J.qinner g₂ (qrefl J (J.qsmul isq (g₁ + g₂)) x') = -isq := by
      rw [qinner_qrefl, c2, he, qinner_isq_right, h21, h22, zero_add, mul_one, zero_sub,
        show (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 by
          rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num,
        one_mul]
    set w := qrefl J (J.qsmul isq (g₁ + g₂)) x' with hwdef
    have e : qrefl J g₂ w = J.qsmul isq (g₂ + y) := by
      rw [qrefl, hw, hwdef, qrefl, he, show (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 by
          rw [show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, ← Quaternion.coe_mul]; norm_num,
        one_qsmul]
      simp only [y, qsmul_add, qsmul_sub, ← mul_qsmul, isq_two_isq, one_qsmul, mul_neg,
        neg_qsmul, sub_neg_eq_add]
      rw [show 2 * isq = isq + isq by noncomm_ring, add_qsmul]
      abel
    rw [← e]
    exact hR.qrefl_mem _ hB.mem₂ _ (hR.qrefl_mem _ hB.diag _ hx')

/-- The coordinates of `r_x g₁`. -/
theorem qrefl_coords (hR : IsRootSystem J R) {g₁ g₂ x : V} (hg₁ : g₁ ∈ R)
    (h21 : J.qinner g₂ g₁ = 0) :
    normSq (J.qinner g₁ (qrefl J x g₁)) = (1 - 2 * normSq (J.qinner g₁ x)) ^ 2 ∧
    normSq (J.qinner g₂ (qrefl J x g₁)) =
      4 * normSq (J.qinner g₁ x) * normSq (J.qinner g₂ x) := by
  constructor
  · rw [qinner_qrefl, hR.qinner_self hg₁, J.qinner_comm g₁ x, mul_assoc,
      Quaternion.star_mul_self, show (1 : ℍ) - 2 * ((normSq (J.qinner g₁ x) : ℝ) : ℍ) =
        ((1 - 2 * normSq (J.qinner g₁ x) : ℝ) : ℍ) by push_cast; rfl, Quaternion.normSq_coe]
  · rw [qinner_qrefl, h21, zero_sub, normSq_neg, J.qinner_comm g₁ x, normSq.map_mul,
      normSq.map_mul, normSq_star, show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast,
      Quaternion.normSq_coe]; ring

/-- If `|⟨h₁, x⟩|² = 1/2` and `|⟨h₁, x⟩|² + |⟨h₂, x⟩|² = 3/4`, then `r_x h₁` has the pattern of
`hasB3_of_pattern`. -/
theorem hasB3_of_coord_half (hR : IsRootSystem J R) {h₁ h₂ x : V} (hB : IsB2 J R h₁ h₂) (hx : x ∈ R)
    (hc : normSq (J.qinner h₁ x) = 1 / 2)
    (hs : normSq (J.qinner h₁ x) + normSq (J.qinner h₂ x) = 3 / 4) : HasB3 J R := by
  have h21 : J.qinner h₂ h₁ = 0 := by rw [J.qinner_comm, hB.orth, star_zero]
  obtain ⟨e1, e2⟩ := qrefl_coords hR (x := x) hB.mem₁ h21
  refine hasB3_of_pattern hR hB.symm (hR.qrefl_mem _ hx _ hB.mem₁) ?_ ?_
  · rw [← normSq_eq_zero, e1, hc]; norm_num
  · rw [e2, hc]; linarith

/-- **Roots outside a `B₂`-plane, first reduction.** -/
theorem hasB3_or_d_or_golden (hR : IsRootSystem J R) {g₁ g₂ x : V} (hB : IsB2 J R g₁ g₂)
    (hx : x ∈ R) (h0 : 0 < normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x))
    (h1 : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) < 1) :
    HasB3 J R ∨
    (normSq (J.qinner g₁ x) = 1 / 4 ∧ normSq (J.qinner g₂ x) = 1 / 4 ∧
      normSq (J.qinner (J.qsmul isq (g₁ + g₂)) x) = 1 / 4 ∧
      normSq (J.qinner (J.qsmul isq (g₁ - g₂)) x) = 1 / 4) ∨
    ((normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = (5 - Real.sqrt 5) / 8 ∨
      normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = (5 + Real.sqrt 5) / 8) ∧
      ∃ h₁ h₂ : V, IsB2 J R h₁ h₂ ∧
        normSq (J.qinner h₁ x) + normSq (J.qinner h₂ x) =
          normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) ∧
        16 * normSq (J.qinner h₁ x) *
          (1 - (normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x))) = 1) := by
  have hrot := hB.rot hR
  have hsum : normSq (J.qinner (J.qsmul isq (g₁ + g₂)) x) +
      normSq (J.qinner (J.qsmul isq (g₁ - g₂)) x) =
      normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) := by
    rw [qinner_isq_left, qinner_isq_left_sub, normSq_mul_isq, normSq_mul_isq]
    linarith [normSq_add_add_normSq_sub (J.qinner g₁ x) (J.qinner g₂ x)]
  have z : ∀ {q : ℍ}, normSq q = 0 → q = 0 := fun h => normSq_eq_zero.mp h
  rcases hB.pattern hR hx h0 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | hd |
    ⟨hs, hc | hc | hc | hc⟩ | ⟨hs, hc | hc | hc | hc⟩
  · exact Or.inl (hasB3_of_pattern hR hB hx (z hb) ha)
  · exact Or.inl (hasB3_of_pattern hR hB.symm hx (z ha) hb)
  · exact Or.inl (hasB3_of_pattern hR hrot hx (z hb) ha)
  · exact Or.inl (hasB3_of_pattern hR hrot.symm hx (z ha) hb)
  · exact Or.inr (Or.inl hd)
  · exact Or.inl (hasB3_of_coord_half hR hB hx hc (by linarith))
  · exact Or.inl (hasB3_of_coord_half hR hB.symm hx hc (by linarith))
  · exact Or.inl (hasB3_of_coord_half hR hrot hx hc (by linarith))
  · exact Or.inl (hasB3_of_coord_half hR hrot.symm hx hc (by linarith))
  · exact Or.inr (Or.inr ⟨hs, g₁, g₂, hB, rfl, hc⟩)
  · exact Or.inr (Or.inr ⟨hs, g₂, g₁, hB.symm, add_comm _ _, hc⟩)
  · exact Or.inr (Or.inr ⟨hs, _, _, hrot, hsum, hc⟩)
  · exact Or.inr (Or.inr ⟨hs, _, _, hrot.symm, by rw [add_comm]; exact hsum, hc⟩)

/-- A root with `|⟨g₁, x⟩|² + |⟨g₂, x⟩|² = 3/4` gives a `B₃`-frame. -/
theorem hasB3_of_three_quarters (hR : IsRootSystem J R) {g₁ g₂ x : V} (hB : IsB2 J R g₁ g₂)
    (hx : x ∈ R) (hs : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = 3 / 4) :
    HasB3 J R := by
  have hl := sqrt5_lo
  have hh := sqrt5_hi
  rcases hasB3_or_d_or_golden hR hB hx (by linarith) (by linarith) with h | ⟨h1, h2, -⟩ |
    ⟨h | h, -⟩
  · exact h
  · linarith
  · linarith
  · linarith

/-- **Roots outside a `B₂`-plane.** A root `x` neither in the plane of a `B₂`-frame `g₁, g₂` nor
orthogonal to it gives a `B₃`-frame, unless all four squared coordinates of `x` are `1/4`. -/
theorem hasB3_or_d (hR : IsRootSystem J R) {g₁ g₂ x : V} (hB : IsB2 J R g₁ g₂)
    (hx : x ∈ R) (h0 : 0 < normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x))
    (h1 : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) < 1) :
    HasB3 J R ∨
    (normSq (J.qinner g₁ x) = 1 / 4 ∧ normSq (J.qinner g₂ x) = 1 / 4 ∧
      normSq (J.qinner (J.qsmul isq (g₁ + g₂)) x) = 1 / 4 ∧
      normSq (J.qinner (J.qsmul isq (g₁ - g₂)) x) = 1 / 4) := by
  rcases hasB3_or_d_or_golden hR hB hx h0 h1 with h | h | ⟨-, h₁, h₂, hB', hs, hc⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    have h21 : J.qinner h₂ h₁ = 0 := by rw [J.qinner_comm, hB'.orth, star_zero]
    obtain ⟨e1, e2⟩ := qrefl_coords hR (x := x) hB'.mem₁ h21
    refine hasB3_of_three_quarters hR hB' (hR.qrefl_mem _ hx _ hB'.mem₁) ?_
    rw [e1, e2]
    rw [← hs] at hc
    linear_combination (-1 / 4 : ℝ) * hc

/-! ### Reflections exchanging two orthonormal vectors -/

theorem qrefl_add' (a v w : V) : qrefl J a (v + w) = qrefl J a v + qrefl J a w := by
  simp only [qrefl, qinner_add_right, mul_add, add_qsmul]; abel

theorem qrefl_qsmul' (a : V) (q : ℍ) (v : V) :
    qrefl J a (J.qsmul q v) = J.qsmul q (qrefl J a v) := by
  simp only [qrefl, qinner_qsmul_right, qsmul_sub, ← mul_qsmul, ← mul_assoc,
    (Commute.ofNat_left 2 q).eq]

theorem qrefl_isq' (a v w : V) :
    qrefl J a (J.qsmul isq (v + w)) = J.qsmul isq (qrefl J a v + qrefl J a w) := by
  rw [qrefl_qsmul', qrefl_add']

theorem qrefl_of_orth {a v : V} (h : J.qinner a v = 0) : qrefl J a v = v := by
  rw [qrefl, h, mul_zero, zero_qsmul, sub_zero]

theorem two_isq_isq' : 2 * isq * isq = 1 := by rw [mul_assoc, two_isq_isq]

theorem qinner_isq_sub_right (a v w : V) :
    J.qinner a (J.qsmul isq (v - w)) = isq * (J.qinner a v - J.qinner a w) := by
  rw [qinner_qsmul_right, qinner_sub_right]

theorem qinner_ba {a b : V} (hab : J.qinner a b = 0) : J.qinner b a = 0 := by
  rw [J.qinner_comm, hab, star_zero]

/-- `r_{(a - b)/√2}` maps `a` to `b`. -/
theorem qrefl_swap_left {a b : V} (haa : J.qinner a a = 1) (hab : J.qinner a b = 0) :
    qrefl J (J.qsmul isq (a - b)) a = b := by
  rw [qrefl, qinner_isq_left_sub, haa, qinner_ba hab, sub_zero, one_mul, ← mul_qsmul,
    two_isq_isq', one_qsmul, sub_sub_cancel]

/-- `r_{(a - b)/√2}` maps `b` to `a`. -/
theorem qrefl_swap_right {a b : V} (hbb : J.qinner b b = 1) (hab : J.qinner a b = 0) :
    qrefl J (J.qsmul isq (a - b)) b = a := by
  rw [qrefl, qinner_isq_left_sub, hab, hbb, zero_sub, neg_one_mul, mul_neg, neg_qsmul, ← mul_qsmul,
    two_isq_isq', one_qsmul, sub_neg_eq_add, add_sub_cancel]

/-- `r_{(a + b)/√2}` maps `a` to `-b`. -/
theorem qrefl_plus_left {a b : V} (haa : J.qinner a a = 1) (hab : J.qinner a b = 0) :
    qrefl J (J.qsmul isq (a + b)) a = -b := by
  rw [qrefl, qinner_isq_left, haa, qinner_ba hab, add_zero, one_mul, ← mul_qsmul,
    two_isq_isq', one_qsmul, sub_add_cancel_left]

/-- `r_{(a + b)/√2}` maps `b` to `-a`. -/
theorem qrefl_plus_right {a b : V} (hbb : J.qinner b b = 1) (hab : J.qinner a b = 0) :
    qrefl J (J.qsmul isq (a + b)) b = -a := by
  rw [qrefl, qinner_isq_left, hab, hbb, zero_add, one_mul, ← mul_qsmul, two_isq_isq', one_qsmul,
    sub_add_cancel_right]

/-! ### Normalizing a coordinate -/

/-- A root with `|⟨g, x⟩|² = 1/2` has a unit multiple with `⟨g, x'⟩ = 1/√2`. -/
theorem exists_isq_coord (hR : IsRootSystem J R) {g x : V} (hx : x ∈ R)
    (h1 : normSq (J.qinner g x) = 1 / 2) :
    ∃ x' ∈ R, J.qinner g x' = isq ∧ ∀ h : V, J.qinner h x = 0 → J.qinner h x' = 0 := by
  set c := J.qinner g x
  set q : ℍ := 2 * isq * star c
  have hq : normSq q = 1 := by
    simp only [q, normSq.map_mul, normSq_star, normSq_isq, h1,
      show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe]; norm_num
  refine ⟨J.qsmul q x, hR.qsmul_mem x hx q hq, ?_, fun h hh => by
    rw [qinner_qsmul_right, hh, mul_zero]⟩
  rw [qinner_qsmul_right, mul_assoc, Quaternion.star_mul_self, h1, two_isq_mul_half]

/-- **`B₂`-frames from the angle `1/2`.** -/
theorem exists_isB2 (hR : IsRootSystem J R) {a b : V} (ha : a ∈ R) (hb : b ∈ R)
    (hab : normSq (J.qinner a b) = 1 / 2) : ∃ g₁ g₂, IsB2 J R g₁ g₂ := by
  obtain ⟨b', hb', c1, -⟩ := exists_isq_coord hR hb hab
  have haa := hR.qinner_self ha
  have hc : J.qinner b' a = isq := by rw [J.qinner_comm, c1, star_isq]
  refine ⟨a, J.qsmul (2 * isq) b' - a, ⟨ha, ?_, ?_, ?_⟩⟩
  · have e : J.qsmul (-1) (qrefl J b' a) = J.qsmul (2 * isq) b' - a := by
      rw [qrefl, hc, neg_qsmul, one_qsmul]; abel
    rw [← e]
    exact hR.qsmul_mem _ (hR.qrefl_mem _ hb' _ ha) _ (by simp)
  · rw [qinner_sub_right, qinner_qsmul_right, c1, haa, two_isq_isq', sub_self]
  · rw [add_sub_cancel, ← mul_qsmul, isq_two_isq, one_qsmul]; exact hb'

/-! ### `V`-frames -/

/-- The units `±1, ±v`. -/
def IsU4 (v u : ℍ) : Prop := u = 1 ∨ u = -1 ∨ u = v ∨ u = -v

/-- A pure unit quaternion. -/
structure IsPureUnit (v : ℍ) : Prop where
  re_eq : v.re = 0
  normSq_eq : normSq v = 1

theorem IsPureUnit.star_eq {v : ℍ} (hv : IsPureUnit v) : star v = -v := by
  ext <;> simp [hv.re_eq]

theorem IsPureUnit.mul_self {v : ℍ} (hv : IsPureUnit v) : v * v = -1 := by
  have h := Quaternion.self_mul_star v
  rw [hv.star_eq, mul_neg, hv.normSq_eq] at h
  rw [← neg_neg (v * v), h]; simp

theorem IsU4.star {v u : ℍ} (hv : IsPureUnit v) (h : IsU4 v u) : IsU4 v (star u) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (star_one ℍ)
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (Or.inr hv.star_eq))
  · exact Or.inr (Or.inr (Or.inl (by rw [star_neg, hv.star_eq, neg_neg])))

theorem IsU4.normSq {v u : ℍ} (hv : IsPureUnit v) (h : IsU4 v u) : normSq u = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [hv.normSq_eq]

/-- A `V`-frame: orthonormal vectors `fᵢ` with `(fᵢ + u fⱼ)/√2` a root for `u = ±1, ±v`. -/
structure IsVFrame (J : QuaternionicStructure V) (R : Set V) (v : ℍ) {k : ℕ} (f : Fin k → V) :
    Prop where
  orth : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0
  diag : ∀ i j, i ≠ j → ∀ u, IsU4 v u → J.qsmul isq (f i + J.qsmul u (f j)) ∈ R

/-- The roots `(b + u a)/√2` from the roots `(a + u b)/√2`. -/
theorem diag_symm (hR : IsRootSystem J R) {v : ℍ} (hv : IsPureUnit v) {a b : V}
    (h : ∀ u, IsU4 v u → J.qsmul isq (a + J.qsmul u b) ∈ R) :
    ∀ u, IsU4 v u → J.qsmul isq (b + J.qsmul u a) ∈ R := by
  intro u hu
  have hu1 := hu.normSq hv
  have e : J.qsmul u (J.qsmul isq (a + J.qsmul (star u) b)) = J.qsmul isq (b + J.qsmul u a) := by
    rw [← J.mul_qsmul, ← isq_comm u, J.mul_qsmul, qsmul_add, ← J.mul_qsmul u (star u),
      Quaternion.self_mul_star, hu1, Quaternion.coe_one, one_qsmul, add_comm]
  rw [← e]
  exact hR.qsmul_mem _ (h _ (hu.star hv)) _ hu1

theorem IsVFrame.qinner_self {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsVFrame J R v f) (l : Fin k) :
    J.qinner (f l) (f l) = 1 := by rw [hf.orth]; simp

theorem IsVFrame.qinner_ne {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsVFrame J R v f) {l m : Fin k}
    (h : l ≠ m) : J.qinner (f l) (f m) = 0 := by rw [hf.orth]; simp [h]

theorem IsVFrame.plus {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsVFrame J R v f) {l m : Fin k}
    (h : l ≠ m) : J.qsmul isq (f l + f m) ∈ R := by
  simpa using hf.diag l m h 1 (Or.inl rfl)

theorem IsVFrame.minus {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsVFrame J R v f) {l m : Fin k}
    (h : l ≠ m) : J.qsmul isq (f l - f m) ∈ R := by
  simpa [sub_eq_add_neg] using hf.diag l m h (-1) (Or.inr (Or.inl rfl))

theorem exists_ne_of_two_le {k : ℕ} (hk : 2 ≤ k) (l : Fin k) : ∃ m : Fin k, m ≠ l := by
  by_cases h : l.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

/-- A `B`-frame: orthonormal vectors `fᵢ` with `(fᵢ ± fⱼ)/√2` roots. -/
structure IsBFrame (J : QuaternionicStructure V) (R : Set V) {k : ℕ} (f : Fin k → V) : Prop where
  orth : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0
  plus' : ∀ i j, i ≠ j → J.qsmul isq (f i + f j) ∈ R
  minus' : ∀ i j, i ≠ j → J.qsmul isq (f i - f j) ∈ R

theorem IsBFrame.qinner_self {k : ℕ} {f : Fin k → V} (hf : IsBFrame J R f) (l : Fin k) :
    J.qinner (f l) (f l) = 1 := by rw [hf.orth]; simp

theorem IsBFrame.qinner_ne {k : ℕ} {f : Fin k → V} (hf : IsBFrame J R f) {l m : Fin k}
    (h : l ≠ m) : J.qinner (f l) (f m) = 0 := by rw [hf.orth]; simp [h]

theorem IsBFrame.plus {k : ℕ} {f : Fin k → V} (hf : IsBFrame J R f) {l m : Fin k}
    (h : l ≠ m) : J.qsmul isq (f l + f m) ∈ R := hf.plus' l m h

theorem IsBFrame.minus {k : ℕ} {f : Fin k → V} (hf : IsBFrame J R f) {l m : Fin k}
    (h : l ≠ m) : J.qsmul isq (f l - f m) ∈ R := hf.minus' l m h

theorem IsVFrame.toBFrame {v : ℍ} {k : ℕ} {f : Fin k → V} (hf : IsVFrame J R v f) :
    IsBFrame J R f := ⟨hf.orth, fun _ _ h => hf.plus h, fun _ _ h => hf.minus h⟩

/-- **A new vector for a `B`-frame.** A root with `|⟨fᵢ, x⟩|² = 1/2` and orthogonal to the other
`fₗ` gives a unit vector `y` orthogonal to all `fₗ` with `(fₗ ± y)/√2` roots. -/
theorem IsBFrame.exists_extend (hR : IsRootSystem J R) {k : ℕ}
    {f : Fin k → V} (hf : IsBFrame J R f) (hk : 2 ≤ k) {x : V} (hx : x ∈ R) (i : Fin k)
    (hxi : normSq (J.qinner (f i) x) = 1 / 2) (hxl : ∀ l, l ≠ i → J.qinner (f l) x = 0) :
    ∃ y, (∀ l, J.qinner (f l) y = 0) ∧ J.qinner y y = 1 ∧
      ∀ l, J.qsmul isq (f l + y) ∈ R ∧ J.qsmul isq (f l - y) ∈ R := by
  obtain ⟨x', hx', c1, c0⟩ := exists_isq_coord hR hx hxi
  have c0' : ∀ l, l ≠ i → J.qinner (f l) x' = 0 := fun l hl => c0 _ (hxl l hl)
  set y := J.qsmul (2 * isq) x' - f i with hydef
  have hy : ∀ l, J.qinner (f l) y = 0 := by
    intro l
    by_cases hl : l = i
    · subst hl; rw [qinner_sub_right, qinner_qsmul_right, c1, hf.qinner_self, two_isq_isq',
        sub_self]
    · rw [qinner_sub_right, qinner_qsmul_right, c0' l hl, hf.qinner_ne hl, mul_zero, sub_zero]
  have hy' : ∀ l, J.qinner y (f l) = 0 := fun l => qinner_ba (hy l)
  have hyy : J.qinner y y = 1 := by
    have h1 : J.qinner y x' = isq := by
      rw [qinner_sub_left, qinner_qsmul_left, hR.qinner_self hx', c1, star_mul, star_isq,
        show star (2 : ℍ) = 2 from by simp, one_mul, isq_comm]; noncomm_ring
    conv_lhs => rw [hydef]
    rw [qinner_sub_right, qinner_qsmul_right, h1, hy' i, two_isq_isq', sub_zero]
  have hxy : J.qsmul isq (f i + y) = x' := by
    rw [hydef, add_sub_cancel, ← mul_qsmul, isq_two_isq, one_qsmul]
  -- the roots `(fₗ ± y)/√2`
  have hpm : ∀ l, J.qsmul isq (f l + y) ∈ R ∧ J.qsmul isq (f l - y) ∈ R := by
    -- first `l = i`
    obtain ⟨m, hm⟩ := exists_ne_of_two_le hk i
    have hmi : J.qinner (f i) (f m) = 0 := hf.qinner_ne hm.symm
    have hfix : ∀ (r : V), (r = J.qsmul isq (f i - f m) ∨ r = J.qsmul isq (f i + f m)) →
        qrefl J r y = y := by
      rintro r (rfl | rfl)
      · exact qrefl_of_orth (by rw [qinner_isq_left_sub, hy, hy, sub_self, zero_mul])
      · exact qrefl_of_orth (by rw [qinner_isq_left, hy, hy, add_zero, zero_mul])
    have hmy : J.qsmul isq (f m + y) ∈ R := by
      have e := qrefl_isq' (J := J) (J.qsmul isq (f i - f m)) (f i) y
      rw [hxy, qrefl_swap_left (hf.qinner_self i) hmi, hfix _ (Or.inl rfl)] at e
      rw [← e]; exact hR.qrefl_mem _ (hf.minus hm.symm) _ hx'
    have hiy : J.qsmul isq (f i - y) ∈ R := by
      have e := qrefl_isq' (J := J) (J.qsmul isq (f i + f m)) (f m) y
      rw [qrefl_plus_right (hf.qinner_self m) hmi, hfix _ (Or.inr rfl)] at e
      have e' : J.qsmul (-1) (J.qsmul isq (-f i + y)) = J.qsmul isq (f i - y) := by
        rw [← mul_qsmul, neg_one_mul, neg_qsmul, ← qsmul_neg]; congr 1; abel
      rw [← e', ← e]
      exact hR.qsmul_mem _ (hR.qrefl_mem _ (hf.plus hm.symm) _ hmy) _ (by simp)
    intro l
    by_cases hl : l = i
    · subst hl; exact ⟨hxy ▸ hx', hiy⟩
    · have hil : J.qinner (f i) (f l) = 0 := hf.qinner_ne (Ne.symm hl)
      have hfix' : qrefl J (J.qsmul isq (f i - f l)) y = y :=
        qrefl_of_orth (by rw [qinner_isq_left_sub, hy, hy, sub_self, zero_mul])
      have hneg : qrefl J (J.qsmul isq (f i - f l)) (-y) = -y := by
        rw [qrefl_of_orth (by rw [qinner_neg_right, qinner_isq_left_sub, hy, hy, sub_self,
          zero_mul, neg_zero])]
      constructor
      · have e := qrefl_isq' (J := J) (J.qsmul isq (f i - f l)) (f i) y
        rw [hxy, qrefl_swap_left (hf.qinner_self i) hil, hfix'] at e
        rw [← e]; exact hR.qrefl_mem _ (hf.minus (Ne.symm hl)) _ hx'
      · have e := qrefl_isq' (J := J) (J.qsmul isq (f i - f l)) (f i) (-y)
        rw [qrefl_swap_left (hf.qinner_self i) hil, hneg, ← sub_eq_add_neg,
          ← sub_eq_add_neg] at e
        rw [← e]; exact hR.qrefl_mem _ (hf.minus (Ne.symm hl)) _ hiy
  exact ⟨y, hy, hyy, hpm⟩

/-- **Extending a `B`-frame.** -/
theorem IsBFrame.extend (hR : IsRootSystem J R) {k : ℕ}
    {f : Fin k → V} (hf : IsBFrame J R f) (hk : 2 ≤ k) {x : V} (hx : x ∈ R) (i : Fin k)
    (hxi : normSq (J.qinner (f i) x) = 1 / 2) (hxl : ∀ l, l ≠ i → J.qinner (f l) x = 0) :
    ∃ y, (∀ l, J.qsmul isq (f l + y) ∈ R) ∧ IsBFrame J R (Fin.snoc (α := fun _ => V) f y) := by
  obtain ⟨y, hy, hyy, hpm⟩ := hf.exists_extend hR hk hx i hxi hxl
  have hy' : ∀ l, J.qinner y (f l) = 0 := fun l => qinner_ba (hy l)
  refine ⟨y, fun l => (hpm l).1, ?_⟩
  have hneg : ∀ a b : V, J.qsmul isq (a - b) ∈ R → J.qsmul isq (b - a) ∈ R := fun a b h => by
    have := hR.qsmul_mem _ h (-1) (by simp)
    rwa [← mul_qsmul, neg_one_mul, neg_qsmul, ← qsmul_neg, neg_sub] at this
  refine ⟨fun a b => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · simp only [Fin.snoc_last]; simp [hyy]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, hy' b]
      simp [(Fin.castSucc_lt_last b).ne']
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, hy a]
      simp [(Fin.castSucc_lt_last a).ne]
    · simp only [Fin.snoc_castSucc, hf.orth, Fin.castSucc_inj]
  · revert hab
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
      intro hab
    · exact absurd rfl hab
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [add_comm]; exact (hpm b).1
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact (hpm a).1
    · simp only [Fin.snoc_castSucc]
      exact hf.plus fun h => hab (h ▸ rfl)
  · revert hab
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
      intro hab
    · exact absurd rfl hab
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hneg _ _ (hpm b).2
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact (hpm a).2
    · simp only [Fin.snoc_castSucc]
      exact hf.minus fun h => hab (h ▸ rfl)

/-- **Extending a `V`-frame.** A root with `|⟨fᵢ, x⟩|² = 1/2` and orthogonal to the other `fₗ`
extends a `V`-frame with at least two vectors. -/
theorem IsVFrame.extend (hR : IsRootSystem J R) {v : ℍ} (hv : IsPureUnit v) {k : ℕ}
    {f : Fin k → V} (hf : IsVFrame J R v f) (hk : 2 ≤ k) {x : V} (hx : x ∈ R) (i : Fin k)
    (hxi : normSq (J.qinner (f i) x) = 1 / 2) (hxl : ∀ l, l ≠ i → J.qinner (f l) x = 0) :
    ∃ f' : Fin (k + 1) → V, IsVFrame J R v f' := by
  obtain ⟨y, hy, hyy, hpm⟩ := hf.toBFrame.exists_extend hR hk hx i hxi hxl
  have hy' : ∀ l, J.qinner y (f l) = 0 := fun l => qinner_ba (hy l)
  -- the roots `(fₗ ± v y)/√2`
  have hvv : ∀ l, ∀ u, (u = v ∨ u = -v) → J.qsmul isq (f l + J.qsmul u y) ∈ R := by
    intro l u hu
    obtain ⟨m, hm⟩ := exists_ne_of_two_le hk l
    have hu4 : IsU4 v u := by rcases hu with rfl | rfl <;> simp [IsU4]
    have e := qrefl_isq' (J := J) (J.qsmul isq (f m - y)) (f l) (J.qsmul u (f m))
    rw [qrefl_of_orth (v := f l)
        (by rw [qinner_isq_left_sub, hf.qinner_ne hm, hy' l, sub_self, zero_mul]),
      qrefl_qsmul' (q := u) (v := f m), qrefl_swap_left (hf.qinner_self m) (hy m)] at e
    rw [← e]
    exact hR.qrefl_mem _ (hpm m).2 _ (hf.diag l m hm.symm u hu4)
  have hlast : ∀ l, ∀ u, IsU4 v u → J.qsmul isq (f l + J.qsmul u y) ∈ R := by
    intro l u hu
    rcases hu with h | h | h | h <;> rw [h]
    · simpa using (hpm l).1
    · simpa [sub_eq_add_neg] using (hpm l).2
    · exact hvv l v (Or.inl rfl)
    · exact hvv l (-v) (Or.inr rfl)
  refine ⟨Fin.snoc (α := fun _ => V) f y, ⟨fun a b => ?_, fun a b hab u hu => ?_⟩⟩
  · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · simp only [Fin.snoc_last]; simp [hyy]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, hy' b]
      simp [(Fin.castSucc_lt_last b).ne']
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, hy a]
      simp [(Fin.castSucc_lt_last a).ne]
    · simp only [Fin.snoc_castSucc, hf.orth, Fin.castSucc_inj]
  · revert hab
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
      intro hab
    · exact absurd rfl hab
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact diag_symm hR hv (hlast b) u hu
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hlast a u hu
    · simp only [Fin.snoc_castSucc]
      exact hf.diag a b (fun e => hab (by rw [e])) u hu

/-! ### From the pattern `(1/4, 1/4)` to a `V`-frame of three vectors -/

section Comb2

variable {g₁ g₂ : V}

/-- `a g₁ + b g₂`. -/
noncomputable def comb2 (J : QuaternionicStructure V) (g₁ g₂ : V) (a b : ℍ) : V :=
  J.qsmul a g₁ + J.qsmul b g₂

theorem comb2_add (a b c d : ℍ) :
    comb2 J g₁ g₂ a b + comb2 J g₁ g₂ c d = comb2 J g₁ g₂ (a + c) (b + d) := by
  simp only [comb2, add_qsmul]; abel

theorem qsmul_comb2 (q a b : ℍ) :
    J.qsmul q (comb2 J g₁ g₂ a b) = comb2 J g₁ g₂ (q * a) (q * b) := by
  simp only [comb2, qsmul_add, mul_qsmul]

theorem qinner_comb2_left (a b : ℍ) (x : V) :
    J.qinner (comb2 J g₁ g₂ a b) x = J.qinner g₁ x * star a + J.qinner g₂ x * star b := by
  simp only [comb2, qinner_add_left, qinner_qsmul_left]

end Comb2

theorem two_eq_coe : (2 : ℍ) = ((2 : ℝ) : ℍ) := by norm_cast

theorem sqrt2_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem IsPureUnit.norm_eq {v : ℍ} (hv : IsPureUnit v) : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
  have h := hv.normSq_eq
  rw [normSq_def', hv.re_eq] at h; linarith

theorem sqrt2_sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sqrt2_sq']

/-- Identities between quaternions built from `1/√2` and a pure unit `v`, checked in
coordinates. -/
macro "qring" h0:term:max h1:term:max : tactic => `(tactic|
  (ext <;> simp only [isq, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, $h0:term] <;> (try ring_nf) <;>
    (try simp only [sqrt2_sq', sqrt2_cube, sqrt2_inv_sq]) <;> (try ring_nf) <;>
    linarith [$h1:term, congrArg ((Real.sqrt 2)⁻¹ * ·) $h1:term]))

theorem normSq_isq_one_add {v : ℍ} (hv : IsPureUnit v) : normSq (isq * (1 + v)) = 1 := by
  rw [normSq.map_mul, normSq_isq, Quaternion.normSq_add, hv.normSq_eq, one_mul,
    Quaternion.re_star, hv.re_eq, map_one]
  norm_num

theorem normSq_isq_one_sub {v : ℍ} (hv : IsPureUnit v) : normSq (isq * (1 - v)) = 1 := by
  have hv' : IsPureUnit (-v) := ⟨by simp [hv.re_eq], by rw [normSq_neg, hv.normSq_eq]⟩
  rw [sub_eq_add_neg]; exact normSq_isq_one_add hv'

theorem comb2_one_one {g₁ g₂ : V} : comb2 J g₁ g₂ 1 1 = g₁ + g₂ := by simp [comb2]

theorem comb2_one_neg {g₁ g₂ : V} : comb2 J g₁ g₂ 1 (-1) = g₁ - g₂ := by
  simp [comb2, sub_eq_add_neg]

theorem comb2_congr {g₁ g₂ : V} {a b a' b' : ℍ} (ha : a = a') (hb : b = b') :
    comb2 J g₁ g₂ a b = comb2 J g₁ g₂ a' b' := by rw [ha, hb]

/-- **A `V`-frame from the pattern `(1/4, 1/4)`.** -/
theorem exists_vFrame_three (hR : IsRootSystem J R) {g₁ g₂ x : V} (hB : IsB2 J R g₁ g₂)
    (hx : x ∈ R) (h1 : normSq (J.qinner g₁ x) = 1 / 4) (h2 : normSq (J.qinner g₂ x) = 1 / 4)
    (hα : normSq (J.qinner (J.qsmul isq (g₁ + g₂)) x) = 1 / 4) :
    ∃ v, IsPureUnit v ∧ ∃ f : Fin 3 → V, IsVFrame J R v f := by
  set x1 := J.qinner g₁ x
  set x2 := J.qinner g₂ x
  have h11 := hR.qinner_self hB.mem₁
  have h22 := hR.qinner_self hB.mem₂
  have h21 : J.qinner g₂ g₁ = 0 := qinner_ba hB.orth
  -- the normalized root `x' = 2 x̄₁ x`
  have hre : (star x1 * x2).re = 0 := by
    rw [qinner_isq_left, normSq_mul_isq, Quaternion.normSq_add] at hα
    rw [re_mul_comm, ← Quaternion.re_star, star_mul, star_star]
    linarith
  set v : ℍ := 4 * (star x1 * x2)
  have hv : IsPureUnit v := by
    refine ⟨?_, ?_⟩
    · simp only [v, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, Quaternion.re_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, hre]
      simp
    · simp only [v, normSq.map_mul, normSq_star, h1, h2,
        show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe]; norm_num
  have hv0 := hv.re_eq
  have hv1 := hv.norm_eq
  set q : ℍ := 2 * star x1
  have hq : normSq q = 1 := by
    simp only [q, normSq.map_mul, normSq_star, h1, two_eq_coe, Quaternion.normSq_coe]; norm_num
  set x' := J.qsmul q x
  have hx' : x' ∈ R := hR.qsmul_mem x hx q hq
  have c1 : J.qinner g₁ x' = ((1 / 2 : ℝ) : ℍ) := by
    rw [qinner_qsmul_right, mul_assoc, Quaternion.star_mul_self, h1, two_eq_coe,
      ← Quaternion.coe_mul]; norm_num
  have c2 : J.qinner g₂ x' = ((1 / 2 : ℝ) : ℍ) * v := by
    rw [qinner_qsmul_right]
    simp only [v, q, ← mul_assoc]
    congr 1
    rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, two_eq_coe, ← Quaternion.coe_mul]; norm_num
  -- the frame `d₁ = (g₁ + v g₂)/√2`, `d₂ = (g₁ - v g₂)/√2`
  set d : Fin 2 → V := ![comb2 J g₁ g₂ isq (isq * v), comb2 J g₁ g₂ isq (-(isq * v))] with hddef
  have hcomb : ∀ a b c e : ℍ, J.qinner (comb2 J g₁ g₂ a b) (comb2 J g₁ g₂ c e) =
      c * star a + e * star b := by
    intro a b c e
    rw [qinner_comb2_left]
    simp only [comb2, qinner_add_right, qinner_qsmul_right, h11, h22, hB.orth, h21, mul_zero,
      add_zero, zero_add, mul_one]
  have hunit : ∀ {w : ℍ} {y : V}, normSq w = 1 → y ∈ R → J.qsmul w y ∈ R :=
    fun hw hy => hR.qsmul_mem _ hy _ hw
  have hd01 : ∀ u, IsU4 v u → J.qsmul isq (d 0 + J.qsmul u (d 1)) ∈ R := by
    intro u hu
    rw [hddef]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, qsmul_comb2, comb2_add]
    rcases hu with rfl | rfl | h | h
    · convert hB.mem₁ using 1
      rw [comb2_congr (a' := 1) (b' := 0) (by qring hv0 hv1) (by qring hv0 hv1)]
      simp [comb2]
    · convert hunit hv.normSq_eq hB.mem₂ using 1
      rw [comb2_congr (a' := 0) (b' := v) (by qring hv0 hv1) (by qring hv0 hv1)]
      simp [comb2]
    · subst h
      convert hunit (normSq_isq_one_add hv) hB.diag using 1
      rw [← comb2_one_one (J := J) (g₁ := g₁) (g₂ := g₂), qsmul_comb2, qsmul_comb2]
      exact comb2_congr (by qring hv0 hv1) (by qring hv0 hv1)
    · subst h
      convert hunit (normSq_isq_one_sub hv) (hB.diag_sub hR) using 1
      rw [← comb2_one_neg (J := J) (g₁ := g₁) (g₂ := g₂), qsmul_comb2, qsmul_comb2]
      exact comb2_congr (by qring hv0 hv1) (by qring hv0 hv1)
  have hd : IsVFrame J R v d := by
    refine ⟨fun i j => ?_, fun i j hij u hu => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hddef, hcomb] <;> qring hv0 hv1
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd01 u hu
      · exact diag_symm hR hv hd01 u hu
      · exact absurd rfl hij
  -- `x'` has the pattern of `IsVFrame.extend`
  refine ⟨v, hv, ?_⟩
  refine hd.extend hR hv le_rfl hx' 0 ?_ ?_
  · rw [hddef]
    simp only [Matrix.cons_val_zero, qinner_comb2_left, c1, c2]
    rw [show ((1 / 2 : ℝ) : ℍ) * star isq + ((1 / 2 : ℝ) : ℍ) * v * star (isq * v) = isq by
      qring hv0 hv1, normSq_isq]
  · intro l hl
    fin_cases l
    · exact absurd rfl hl
    · show J.qinner (d 1) x' = 0
      rw [hddef]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, qinner_comb2_left, c1, c2]
      qring hv0 hv1

/-! ### Roots and a `V`-frame -/

/-- The real-number version of `qring`. -/
macro "rring" h0:term:max : tactic => `(tactic|
  (simp only [isq, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, normSq_def', $h0:term] <;> (try ring_nf) <;>
    (try simp only [sqrt2_sq', sqrt2_cube, sqrt2_inv_sq]) <;> (try ring_nf)))

/-- **A root and two vectors of a `V`-frame.** Without a `B₃`-frame, a root `x` with
`0 < |xₗ|² + |xₘ|² < 1` has `|xₗ|² + |xₘ|² = 1/2`, `Re(xₗ x̄ₘ) = 0` and `Re(xₗ v x̄ₘ) = 0`. -/
theorem IsVFrame.pair (hR : IsRootSystem J R) {v : ℍ} (hv : IsPureUnit v) {k : ℕ}
    {f : Fin k → V} (hf : IsVFrame J R v f) {l m : Fin k} (hlm : l ≠ m) {x : V} (hx : x ∈ R)
    (hno : ¬ HasB3 J R) (h0 : 0 < normSq (J.qinner (f l) x) + normSq (J.qinner (f m) x))
    (h1 : normSq (J.qinner (f l) x) + normSq (J.qinner (f m) x) < 1) :
    normSq (J.qinner (f l) x) + normSq (J.qinner (f m) x) = 1 / 2 ∧
      (J.qinner (f l) x * star (J.qinner (f m) x)).re = 0 ∧
      (J.qinner (f l) x * v * star (J.qinner (f m) x)).re = 0 := by
  have hv0 := hv.re_eq
  have hv1 := hv.norm_eq
  set a := f l
  set b := f m
  have hcomb : ∀ c d e g : ℍ, J.qinner (comb2 J a b c d) (comb2 J a b e g) =
      e * star c + g * star d := by
    intro c d e g
    rw [qinner_comb2_left]
    simp only [comb2, qinner_add_right, qinner_qsmul_right, hf.qinner_self, hf.qinner_ne hlm,
      hf.qinner_ne hlm.symm, a, b, mul_zero, add_zero, zero_add, mul_one]
  set g₁ := comb2 J a b isq isq
  set g₂ := comb2 J a b (v * isq) (-(v * isq))
  have hg₁ : g₁ = J.qsmul isq (a + b) := by simp [g₁, comb2]
  have hg₂ : g₂ = J.qsmul v (J.qsmul isq (a - b)) := by
    simp only [g₂, comb2, ← mul_qsmul, neg_qsmul, sub_eq_add_neg, qsmul_add, qsmul_neg]
  have hB : IsB2 J R g₁ g₂ := by
    refine ⟨hg₁ ▸ hf.plus hlm, hg₂ ▸ hR.qsmul_mem _ (hf.minus hlm) _ hv.normSq_eq, ?_, ?_⟩
    · rw [hcomb]; qring hv0 hv1
    · have e : J.qsmul isq (g₁ + g₂) =
          J.qsmul (isq * (1 + v)) (J.qsmul isq (a + J.qsmul (-v) b)) := by
        rw [show a + J.qsmul (-v) b = comb2 J a b 1 (-v) by simp [comb2], qsmul_comb2,
          qsmul_comb2, comb2_add, qsmul_comb2]
        exact comb2_congr (by qring hv0 hv1) (by qring hv0 hv1)
      rw [e]
      exact hR.qsmul_mem _ (hf.diag l m hlm (-v) (Or.inr (Or.inr (Or.inr rfl)))) _
        (normSq_isq_one_add hv)
  set xl := J.qinner a x
  set xm := J.qinner b x
  have c1 : J.qinner g₁ x = (xl + xm) * isq := by
    rw [qinner_comb2_left, star_isq]; noncomm_ring
  have c2 : J.qinner g₂ x = (xl - xm) * star (v * isq) := by
    rw [qinner_comb2_left, star_neg]; noncomm_ring
  have hnv : normSq (star (v * isq)) = 1 / 2 := by
    rw [normSq_star, normSq.map_mul, hv.normSq_eq, normSq_isq, one_mul]
  have n1 : normSq (J.qinner g₁ x) = normSq (xl + xm) / 2 := by rw [c1, normSq_mul_isq]
  have n2 : normSq (J.qinner g₂ x) = normSq (xl - xm) / 2 := by
    rw [c2, normSq.map_mul, hnv]; ring
  have hsum : normSq (J.qinner g₁ x) + normSq (J.qinner g₂ x) = normSq xl + normSq xm := by
    rw [n1, n2]; linarith [normSq_add_add_normSq_sub xl xm]
  rcases hasB3_or_d hR hB hx (hsum ▸ h0) (hsum ▸ h1) with h | ⟨e1, e2, eα, eβ⟩
  · exact absurd h hno
  have hs : normSq xl + normSq xm = 1 / 2 := by rw [← hsum, e1, e2]; norm_num
  refine ⟨hs, ?_, ?_⟩
  · have := Quaternion.normSq_add xl xm
    rw [n1] at e1
    linarith
  · -- `α = β` gives `Re(⟨g₁, x⟩ ⟨g₂, x⟩‾) = 0`
    have hαβ := sq_sub_le (J.qinner g₁ x) (J.qinner g₂ x)
    have key : normSq (J.qinner g₁ x + J.qinner g₂ x) / 2 -
        normSq (J.qinner g₁ x - J.qinner g₂ x) / 2 =
        2 * (J.qinner g₁ x * star (J.qinner g₂ x)).re := by
      simp only [normSq_def', Quaternion.re_add, Quaternion.re_sub, Quaternion.imI_add,
        Quaternion.imI_sub, Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imK_add,
        Quaternion.imK_sub, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
      ring
    have hα' : normSq (J.qinner g₁ x + J.qinner g₂ x) / 2 = 1 / 4 := by
      rw [← eα, qinner_isq_left, normSq_mul_isq]
    have hβ' : normSq (J.qinner g₁ x - J.qinner g₂ x) / 2 = 1 / 4 := by
      rw [← eβ, qinner_isq_left_sub, normSq_mul_isq]
    have h0' : (J.qinner g₁ x * star (J.qinner g₂ x)).re = 0 := by linarith
    rw [c1, c2] at h0'
    have e : ((xl + xm) * isq * star ((xl - xm) * star (v * isq))).re =
        -(xl * v * star xm).re := by
      rring hv0
    linarith

/-! ### Three coordinates `1/4` -/

/-- Three pairwise orthogonal unit vectors of `ℝ³` have determinant `±1`. -/
theorem det_sq_of_orthonormal {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ}
    (hn1 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hn2 : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1)
    (hn3 : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hp12 : a1 * b1 + a2 * b2 + a3 * b3 = 0)
    (hp13 : a1 * c1 + a2 * c2 + a3 * c3 = 0) (hp23 : b1 * c1 + b2 * c2 + b3 * c3 = 0) :
    (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) ^ 2 =
      1 := by
  have key : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) ^ 2 =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) +
        2 * (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * c1 + a2 * c2 + a3 * c3) *
          (b1 * c1 + b2 * c2 + b3 * c3) -
        (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 * c1 + b2 * c2 + b3 * c3) ^ 2 -
        (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * (a1 * c1 + a2 * c2 + a3 * c3) ^ 2 -
        (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) * (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 := by ring
  rw [key, hn1, hn2, hn3, hp12, hp13, hp23]; norm_num

/-- Three pure unit quaternions `P, w, Q` with `Re(P w) = Re(Q w) = Re(P Q̄) = Re(P w Q̄) = 0` do
not exist. -/
theorem false_of_pure_triple {P w Q : ℍ} (hP : IsPureUnit P) (hw : IsPureUnit w)
    (hQ : IsPureUnit Q) (h1 : (P * w).re = 0) (h2 : (Q * w).re = 0) (h3 : (P * star Q).re = 0)
    (h4 : (P * w * star Q).re = 0) : False := by
  have n1 := hP.norm_eq
  have n2 := hw.norm_eq
  have n3 := hQ.norm_eq
  have r1 := hP.re_eq
  have r2 := hw.re_eq
  have r3 := hQ.re_eq
  obtain ⟨p0, a1, a2, a3⟩ := P
  obtain ⟨w0, b1, b2, b3⟩ := w
  obtain ⟨q0, c1, c2, c3⟩ := Q
  simp only at r1 r2 r3 n1 n2 n3
  subst r1 r2 r3
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h1 h2 h3 h4
  have hp12 : a1 * b1 + a2 * b2 + a3 * b3 = 0 := by linarith
  have hp23 : b1 * c1 + b2 * c2 + b3 * c3 = 0 := by linarith
  have hp13 : a1 * c1 + a2 * c2 + a3 * c3 = 0 := by linarith
  have hD : a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1) = 0 := by
    linear_combination h4
  have hG := det_sq_of_orthonormal n1 n2 n3 hp12 hp13 hp23
  rw [hD] at hG
  norm_num at hG

theorem re_four_mul (q : ℍ) : ((4 : ℍ) * q).re = 4 * q.re := by
  rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast]; simp

theorem normSq_four : normSq (4 : ℍ) = 16 := by
  rw [show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe]; norm_num

/-- **Three coordinates `1/4`.** Three quaternions of squared norm `1/4` with
`Re(xₐ x̄_b) = Re(xₐ v x̄_b) = 0` for the pairs below do not exist. -/
theorem false_of_triple {v xi xj xl : ℍ} (hv : IsPureUnit v) (hi : normSq xi = 1 / 4)
    (hj : normSq xj = 1 / 4) (hl : normSq xl = 1 / 4)
    (h1 : (xj * star xi).re = 0) (h2 : (xj * v * star xi).re = 0)
    (h3 : (xl * star xi).re = 0) (h4 : (xl * v * star xi).re = 0)
    (h5 : (xj * star xl).re = 0) (h6 : (xj * v * star xl).re = 0) : False := by
  have h4i : (4 : ℍ) * (star xi * xi) = 1 := by
    rw [Quaternion.star_mul_self, hi, show (4 : ℍ) = ((4 : ℝ) : ℍ) by norm_cast,
      ← Quaternion.coe_mul]; norm_num
  have hmul : ∀ y z : ℍ, (4 * (y * star xi)) * (4 * (xi * z)) = 4 * (y * z) := by
    intro y z
    rw [show (4 * (y * star xi)) * (4 * (xi * z)) = 4 * (y * (4 * (star xi * xi)) * z) by
      noncomm_ring, h4i, mul_one]
  have hstar : star (4 * (xl * star xi)) = 4 * (xi * star xl) := by
    rw [star_mul, star_mul, star_star, show star (4 : ℍ) = 4 by simp]; noncomm_ring
  have hxx : (xi * (v * star xi)).re = 0 := by
    rw [re_mul_comm, mul_assoc, Quaternion.star_mul_self, hi, ← Quaternion.coe_commutes]
    simp only [Quaternion.re_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, hv.re_eq]; ring
  have hw : (4 * (xi * (v * star xi))) * (4 * (xi * star xl)) = 4 * (xi * v * star xl) := by
    rw [← mul_assoc xi v]; exact hmul _ _
  refine false_of_pure_triple (P := 4 * (xj * star xi)) (w := 4 * (xi * (v * star xi)))
    (Q := 4 * (xl * star xi)) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
  · rw [re_four_mul, h1, mul_zero]
  · rw [normSq.map_mul, normSq.map_mul, normSq_star, normSq_four, hj, hi]; norm_num
  · rw [re_four_mul, hxx, mul_zero]
  · rw [normSq.map_mul, normSq.map_mul, normSq.map_mul, normSq_star, normSq_four, hi,
      hv.normSq_eq]; norm_num
  · rw [re_four_mul, h3, mul_zero]
  · rw [normSq.map_mul, normSq.map_mul, normSq_star, normSq_four, hl, hi]; norm_num
  · rw [hmul, re_four_mul, ← mul_assoc, h2, mul_zero]
  · rw [hmul, re_four_mul, ← mul_assoc, h4, mul_zero]
  · rw [hstar, hmul, re_four_mul, h5, mul_zero]
  · rw [hstar, mul_assoc (4 * (xj * star xi)), hw, mul_assoc xi v, hmul, re_four_mul,
      ← mul_assoc, h6, mul_zero]

end SymplecticReflectionGroup
