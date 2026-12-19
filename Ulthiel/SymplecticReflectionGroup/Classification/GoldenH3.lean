/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenPrimitive
public import Ulthiel.SymplecticReflectionGroup.Classification.FrameRoots
public import Ulthiel.SymplecticReflectionGroup.Classification.FrameCoords

/-!
# Roots and a real `H₃`

Let `R` be a root system as in `Ulthiel.SymplecticReflectionGroup.Classification.HalfAngle` in which no two roots
have the squared angle `1/2`, and let `e₁, e₂, e₃` be orthonormal roots such that the vectors
`(1/2)(e_i ± τ e_j ± τ⁻¹ e_k)` (`(i, j, k)` a cyclic permutation of `(1, 2, 3)`,
`τ = (1 + √5)/2`) are roots as well. These fifteen lines form a root system of type `H₃`.

For a root `z` with coordinates `z_i = ⟨e_i, z⟩`, the squared angle of `z` with the real
combination `∑ c_i e_i` is `cᵀ M c`, where `M_ij = Re(z_i z̄_j)`. Three facts about squared angles
restrict `M`: the values at the fifteen roots, the products and partial sums over orthonormal
triples (by reflecting in `z` and in the frame roots), and the five-value lemma on the three
pentagons of `H₃` through `e₁, e₂, e₃`. We show that the trace `t = M₁₁ + M₂₂ + M₃₃` is `0`, `3/4`,
`(5 ± √5)/8` or `1`, and that `z` lies on one of the fifteen lines if `t = 1`.

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Squared angles of a frame -/

/-- The values `64 t = p + r√5` of the squared angles `t` other than `1/2`. -/
def GOK (p r : ℤ) : Prop :=
  (p = 0 ∧ r = 0) ∨ (p = 16 ∧ r = 0) ∨ (p = 24 ∧ r = -8) ∨ (p = 24 ∧ r = 8) ∨ (p = 64 ∧ r = 0)

theorem IsGAngle.gok {t : ℝ} (h : IsGAngle t) {p r : ℤ} (ht : 64 * t = p + r * Real.sqrt 5) :
    GOK p r := by
  obtain ⟨A, B, d, rfl⟩ := h.exists_int
  obtain ⟨e1, e2⟩ := int_add_mul_sqrt5_eq_zero (p := 8 * A - p) (r := 8 * B - r)
    (by push_cast; linear_combination ht)
  rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [GOK] <;> omega

/-- `gtriple` in integer coordinates `8x = A₁ + B₁√5`, … -/
theorem gtriple_int {A1 B1 A2 B2 A3 B3 : ℤ} (d1 : GDom A1 B1) (d2 : GDom A2 B2) (d3 : GDom A3 B3)
    (pxy : GOK (4 * (A1 * A2 + 5 * B1 * B2)) (4 * (A1 * B2 + A2 * B1)))
    (pxz : GOK (4 * (A1 * A3 + 5 * B1 * B3)) (4 * (A1 * B3 + A3 * B1)))
    (pyz : GOK (4 * (A2 * A3 + 5 * B2 * B3)) (4 * (A2 * B3 + A3 * B2)))
    (qxy : GOK (4 * ((4 - A1 - A2) ^ 2 + 5 * (B1 + B2) ^ 2)) (-8 * (4 - A1 - A2) * (B1 + B2)))
    (qxz : GOK (4 * ((4 - A1 - A3) ^ 2 + 5 * (B1 + B3) ^ 2)) (-8 * (4 - A1 - A3) * (B1 + B3)))
    (qyz : GOK (4 * ((4 - A2 - A3) ^ 2 + 5 * (B2 + B3) ^ 2)) (-8 * (4 - A2 - A3) * (B2 + B3)))
    (qxyz : GOK (4 * ((4 - A1 - A2 - A3) ^ 2 + 5 * (B1 + B2 + B3) ^ 2))
      (-8 * (4 - A1 - A2 - A3) * (B1 + B2 + B3))) :
    ((A1 = 0 ∧ B1 = 0) ∧ (A2 = 0 ∧ B2 = 0) ∧ (A3 = 0 ∧ B3 = 0)) ∨
    (A1 + A2 + A3 = 8 ∧ B1 + B2 + B3 = 0 ∧
      ((A1 = 8 ∧ B1 = 0) ∨ (A2 = 8 ∧ B2 = 0) ∨ (A3 = 8 ∧ B3 = 0))) ∨
    (A1 + A2 + A3 = 8 ∧ B1 + B2 + B3 = 0 ∧ A1 ≠ 0 ∧ A2 ≠ 0 ∧ A3 ≠ 0 ∧
      ((A1 = 3 ∧ B1 = 1) ∨ (A2 = 3 ∧ B2 = 1) ∨ (A3 = 3 ∧ B3 = 1))) ∨
    (A1 + A2 + A3 = 6 ∧ B1 + B2 + B3 = 0 ∧
      ((A1 ≠ 0 ∧ A2 ≠ 0) ∨ (A1 ≠ 0 ∧ A3 ≠ 0) ∨ (A2 ≠ 0 ∧ A3 ≠ 0))) ∨
    (A1 + A2 + A3 = 5 ∧ B1 + B2 + B3 = 1 ∧
      ((A1 = 3 ∧ B1 = 1) ∨ (A2 = 3 ∧ B2 = 1) ∨ (A3 = 3 ∧ B3 = 1))) ∨
    (A1 + A2 + A3 = 5 ∧ B1 + B2 + B3 = -1 ∧
      ((A1 = 3 ∧ B1 = -1) ∨ (A2 = 3 ∧ B2 = -1) ∨ (A3 = 3 ∧ B3 = -1))) ∨
    (A1 + A2 + A3 = 4 ∧ B1 + B2 + B3 = 0 ∧ ((A1 = 0 ∧ B1 = 0) ∨ (A1 = 2 ∧ B1 = 0)) ∧
      ((A2 = 0 ∧ B2 = 0) ∨ (A2 = 2 ∧ B2 = 0)) ∧ ((A3 = 0 ∧ B3 = 0) ∨ (A3 = 2 ∧ B3 = 0))) ∨
    (((A1 + A2 + A3 = 2 ∧ B1 + B2 + B3 = 0) ∨ (A1 + A2 + A3 = 3 ∧ B1 + B2 + B3 = 1) ∨
        (A1 + A2 + A3 = 3 ∧ B1 + B2 + B3 = -1)) ∧
      ((A1 = 0 ∧ B1 = 0) ∨ (A1 = A1 + A2 + A3 ∧ B1 = B1 + B2 + B3)) ∧
      ((A2 = 0 ∧ B2 = 0) ∨ (A2 = A1 + A2 + A3 ∧ B2 = B1 + B2 + B3)) ∧
      ((A3 = 0 ∧ B3 = 0) ∨ (A3 = A1 + A2 + A3 ∧ B3 = B1 + B2 + B3))) := by
  rcases d1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases d2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (try (exfalso; simp only [GOK] at pxy qxy; omega)) <;>
  rcases d3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (try (exfalso; simp only [GOK] at pxz qxz pyz qyz qxyz; omega)) <;>
  norm_num

/-- `(A + B√5)/8`. -/
noncomputable def gq (A B : ℤ) : ℝ := (A + B * Real.sqrt 5) / 8

theorem gq_eq_gq {A B a b : ℤ} : gq A B = gq a b ↔ A = a ∧ B = b := by
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := int_add_mul_sqrt5_eq_zero (p := A - a) (r := B - b)
      (by simp only [gq] at h; push_cast; linear_combination 8 * h)
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem gq_add3 (A1 B1 A2 B2 A3 B3 : ℤ) :
    gq A1 B1 + gq A2 B2 + gq A3 B3 = gq (A1 + A2 + A3) (B1 + B2 + B3) := by
  simp only [gq]; push_cast; ring

theorem gq_zero : gq 0 0 = 0 := by simp [gq]
theorem gq_one : gq 8 0 = 1 := by simp [gq]
theorem gq_quarter : gq 2 0 = 1 / 4 := by norm_num [gq]
theorem gq_half : gq 4 0 = 1 / 2 := by norm_num [gq]
theorem gq_threeq : gq 6 0 = 3 / 4 := by norm_num [gq]
theorem gq_gp : gq 3 1 = (3 + Real.sqrt 5) / 8 := by simp [gq]
theorem gq_gm : gq 3 (-1) = (3 - Real.sqrt 5) / 8 := by simp [gq]; ring
theorem gq_sp : gq 5 1 = (5 + Real.sqrt 5) / 8 := by simp [gq]
theorem gq_sm : gq 5 (-1) = (5 - Real.sqrt 5) / 8 := by simp [gq]; ring

/-- Three coordinates of a root with respect to orthonormal roots. Here `s` is their sum, and
`g± = (3 ± √5)/8`. Either all vanish; or `s = 1` and one of them is `1`, or none vanishes and one
is `g₊`; or `s = 3/4` and two do not vanish; or `s = (5 ± √5)/8` and one is `g±`; or `s = 1/2`
and all lie in `{0, 1/4}`; or `s ∈ {1/4, g±}` and all lie in `{0, s}`. -/
theorem gtriple {x y z : ℝ} (hx : IsGAngle x) (hy : IsGAngle y) (hz : IsGAngle z)
    (hxy : IsGAngle (4 * x * y)) (hxz : IsGAngle (4 * x * z)) (hyz : IsGAngle (4 * y * z))
    (sxy : IsGAngle ((1 - 2 * (x + y)) ^ 2)) (sxz : IsGAngle ((1 - 2 * (x + z)) ^ 2))
    (syz : IsGAngle ((1 - 2 * (y + z)) ^ 2)) (sxyz : IsGAngle ((1 - 2 * (x + y + z)) ^ 2)) :
    (x = 0 ∧ y = 0 ∧ z = 0) ∨
    (x + y + z = 1 ∧ (x = 1 ∨ y = 1 ∨ z = 1)) ∨
    (x + y + z = 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      (x = (3 + Real.sqrt 5) / 8 ∨ y = (3 + Real.sqrt 5) / 8 ∨ z = (3 + Real.sqrt 5) / 8)) ∨
    (x + y + z = 3 / 4 ∧ ((x ≠ 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0))) ∨
    (x + y + z = (5 + Real.sqrt 5) / 8 ∧
      (x = (3 + Real.sqrt 5) / 8 ∨ y = (3 + Real.sqrt 5) / 8 ∨ z = (3 + Real.sqrt 5) / 8)) ∨
    (x + y + z = (5 - Real.sqrt 5) / 8 ∧
      (x = (3 - Real.sqrt 5) / 8 ∨ y = (3 - Real.sqrt 5) / 8 ∨ z = (3 - Real.sqrt 5) / 8)) ∨
    (x + y + z = 1 / 2 ∧ (x = 0 ∨ x = 1 / 4) ∧ (y = 0 ∨ y = 1 / 4) ∧ (z = 0 ∨ z = 1 / 4)) ∨
    ((x + y + z = 1 / 4 ∨ x + y + z = (3 + Real.sqrt 5) / 8 ∨
        x + y + z = (3 - Real.sqrt 5) / 8) ∧
      (x = 0 ∨ x = x + y + z) ∧ (y = 0 ∨ y = x + y + z) ∧ (z = 0 ∨ z = x + y + z)) := by
  have h5 := sqrt5_sq
  obtain ⟨A1, B1, d1, rfl⟩ := hx.exists_int
  obtain ⟨A2, B2, d2, rfl⟩ := hy.exists_int
  obtain ⟨A3, B3, d3, rfl⟩ := hz.exists_int
  have pxy := hxy.gok (p := 4 * (A1 * A2 + 5 * B1 * B2)) (r := 4 * (A1 * B2 + A2 * B1))
    (by push_cast; linear_combination (B1 * B2 * 4 : ℝ) * h5)
  have pxz := hxz.gok (p := 4 * (A1 * A3 + 5 * B1 * B3)) (r := 4 * (A1 * B3 + A3 * B1))
    (by push_cast; linear_combination (B1 * B3 * 4 : ℝ) * h5)
  have pyz := hyz.gok (p := 4 * (A2 * A3 + 5 * B2 * B3)) (r := 4 * (A2 * B3 + A3 * B2))
    (by push_cast; linear_combination (B2 * B3 * 4 : ℝ) * h5)
  have qxy := sxy.gok (p := 4 * ((4 - A1 - A2) ^ 2 + 5 * (B1 + B2) ^ 2))
    (r := -8 * (4 - A1 - A2) * (B1 + B2))
    (by push_cast; linear_combination ((B1 + B2) ^ 2 * 4 : ℝ) * h5)
  have qxz := sxz.gok (p := 4 * ((4 - A1 - A3) ^ 2 + 5 * (B1 + B3) ^ 2))
    (r := -8 * (4 - A1 - A3) * (B1 + B3))
    (by push_cast; linear_combination ((B1 + B3) ^ 2 * 4 : ℝ) * h5)
  have qyz := syz.gok (p := 4 * ((4 - A2 - A3) ^ 2 + 5 * (B2 + B3) ^ 2))
    (r := -8 * (4 - A2 - A3) * (B2 + B3))
    (by push_cast; linear_combination ((B2 + B3) ^ 2 * 4 : ℝ) * h5)
  have qxyz := sxyz.gok (p := 4 * ((4 - A1 - A2 - A3) ^ 2 + 5 * (B1 + B2 + B3) ^ 2))
    (r := -8 * (4 - A1 - A2 - A3) * (B1 + B2 + B3))
    (by push_cast; linear_combination ((B1 + B2 + B3) ^ 2 * 4 : ℝ) * h5)
  have key := gtriple_int d1 d2 d3 pxy pxz pyz qxy qxz qyz qxyz
  clear hxy hxz hyz sxy sxz syz sxyz hx hy hz pxy pxz pyz qxy qxz qyz qxyz d1 d2 d3
  change gq A1 B1 = 0 ∧ _ ∨ _ at ⊢
  simp only [show ∀ A B : ℤ, ((A : ℝ) + B * Real.sqrt 5) / 8 = gq A B from fun _ _ => rfl]
  rw [gq_add3, ← gq_quarter, ← gq_half, ← gq_threeq, ← gq_gp, ← gq_gm, ← gq_sp, ← gq_sm,
    ← gq_one, ← gq_zero]
  simp only [gq_eq_gq, Ne]
  rcases key with h | h | h | h | h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

/-! ### The quadratic form of a root on `H₃` -/

theorem sqrt5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  rw [pow_succ, sqrt5_sq]

theorem sqrt5_four : Real.sqrt 5 ^ 4 = 25 := by
  nlinarith [sqrt5_sq]

/-- Proves identities in `ℚ(√5)[a, b, …]`. -/
macro "ring5" : tactic =>
  `(tactic| (ring_nf; simp only [sqrt5_sq, sqrt5_cube, sqrt5_four]; ring_nf))

/-- `τ/2 = (1 + √5)/4`. -/
noncomputable def gh : ℝ := (1 + Real.sqrt 5) / 4

/-- `τ⁻¹/2 = (√5 - 1)/4`. -/
noncomputable def gl : ℝ := (Real.sqrt 5 - 1) / 4

/-- A symmetric `3 × 3` matrix: diagonal `a, b, c`, entries `d, e, f` at `(1,2), (1,3), (2,3)`. -/
structure Sym3 where
  /-- The entry `(1,1)`. -/
  a : ℝ
  /-- The entry `(2,2)`. -/
  b : ℝ
  /-- The entry `(3,3)`. -/
  c : ℝ
  /-- The entry `(1,2)`. -/
  d : ℝ
  /-- The entry `(1,3)`. -/
  e : ℝ
  /-- The entry `(2,3)`. -/
  f : ℝ

namespace Sym3

/-- The quadratic form `vᵀ M v`. -/
def q (M : Sym3) (x y z : ℝ) : ℝ :=
  M.a * x ^ 2 + M.b * y ^ 2 + M.c * z ^ 2 + 2 * M.d * x * y + 2 * M.e * x * z + 2 * M.f * y * z

/-- The trace. -/
def tr (M : Sym3) : ℝ := M.a + M.b + M.c

theorem q_e1 (M : Sym3) : M.q 1 0 0 = M.a := by simp [q]
theorem q_e2 (M : Sym3) : M.q 0 1 0 = M.b := by simp [q]
theorem q_e3 (M : Sym3) : M.q 0 0 1 = M.c := by simp [q]

end Sym3

/-- The conditions on three coordinates of a root with respect to orthonormal roots used in
`gtriple`. -/
structure FrameOK (x y z : ℝ) : Prop where
  hx : IsGAngle x
  hy : IsGAngle y
  hz : IsGAngle z
  hxy : IsGAngle (4 * x * y)
  hxz : IsGAngle (4 * x * z)
  hyz : IsGAngle (4 * y * z)
  sxy : IsGAngle ((1 - 2 * (x + y)) ^ 2)
  sxz : IsGAngle ((1 - 2 * (x + z)) ^ 2)
  syz : IsGAngle ((1 - 2 * (y + z)) ^ 2)
  sxyz : IsGAngle ((1 - 2 * (x + y + z)) ^ 2)

theorem FrameOK.one {x y z : ℝ} (h : FrameOK x y z) (hs : x + y + z = 1) :
    x = 1 ∨ y = 1 ∨ z = 1 ∨ (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  rcases gtriple h.hx h.hy h.hz h.hxy h.hxz h.hyz h.sxy h.sxz h.syz h.sxyz with
    ⟨rfl, rfl, rfl⟩ | ⟨-, h1⟩ | ⟨-, h1, h2, h3, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
    ⟨h1 | h1 | h1, -⟩
  all_goals first
    | (norm_num at hs; done)
    | tauto
    | (exfalso; linarith)

theorem FrameOK.half {x y z : ℝ} (h : FrameOK x y z) (hs : x + y + z = 1 / 2) :
    (x = 0 ∨ x = 1 / 4) ∧ (y = 0 ∨ y = 1 / 4) ∧ (z = 0 ∨ z = 1 / 4) := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  rcases gtriple h.hx h.hy h.hz h.hxy h.hxz h.hyz h.sxy h.sxz h.syz h.sxyz with
    ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ |
    ⟨h1 | h1 | h1, -⟩
  all_goals first
    | (norm_num at hs; done)
    | exact h1
    | (exfalso; linarith)

theorem FrameOK.single {x y z : ℝ} (h : FrameOK x y z)
    (hs : x + y + z = 1 / 4 ∨ x + y + z = (3 + Real.sqrt 5) / 8 ∨
      x + y + z = (3 - Real.sqrt 5) / 8) :
    (x = 0 ∨ x = x + y + z) ∧ (y = 0 ∨ y = x + y + z) ∧ (z = 0 ∨ z = x + y + z) := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  rcases gtriple h.hx h.hy h.hz h.hxy h.hxz h.hyz h.sxy h.sxz h.syz h.sxyz with
    ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  all_goals first
    | (simp; done)
    | exact h1
    | (exfalso; rcases hs with hs | hs | hs <;> linarith)

/-- The fifteen squared angles of a root with the roots of `H₃`, through its quadratic form `M`:
the conditions on the five orthonormal triples, and positivity. The triples are `e₁, e₂, e₃` and
four triples of the vectors `(1/2)(e_i ± τ e_j ± τ⁻¹ e_k)`. -/
structure IsH3Form (M : Sym3) : Prop where
  f0 : FrameOK M.a M.b M.c
  f1 : FrameOK (M.q (1 / 2) gh gl) (M.q (-gl) (1 / 2) (-gh)) (M.q (-gh) gl (1 / 2))
  f2 : FrameOK (M.q (1 / 2) (-gh) gl) (M.q gl (1 / 2) gh) (M.q (-gh) (-gl) (1 / 2))
  f3 : FrameOK (M.q (1 / 2) (-gh) (-gl)) (M.q gl (1 / 2) (-gh)) (M.q gh gl (1 / 2))
  f4 : FrameOK (M.q (1 / 2) gh (-gl)) (M.q (-gl) (1 / 2) gh) (M.q gh (-gl) (1 / 2))
  psd : ∀ x y z, 0 ≤ M.q x y z

namespace Sym3

variable (M : Sym3)

theorem tr_f1 : M.q (1 / 2) gh gl + M.q (-gl) (1 / 2) (-gh) + M.q (-gh) gl (1 / 2) = M.tr := by
  simp only [q, tr, gh, gl]; ring5
theorem tr_f2 : M.q (1 / 2) (-gh) gl + M.q gl (1 / 2) gh + M.q (-gh) (-gl) (1 / 2) = M.tr := by
  simp only [q, tr, gh, gl]; ring5
theorem tr_f3 : M.q (1 / 2) (-gh) (-gl) + M.q gl (1 / 2) (-gh) + M.q gh gl (1 / 2) = M.tr := by
  simp only [q, tr, gh, gl]; ring5
theorem tr_f4 : M.q (1 / 2) gh (-gl) + M.q (-gl) (1 / 2) gh + M.q gh (-gl) (1 / 2) = M.tr := by
  simp only [q, tr, gh, gl]; ring5

/-- The hypotheses of `five_cases` on the pentagon of `H₃` through `e₁`. -/
theorem pent1 (hM : ∀ x y z, 0 ≤ M.q x y z) :
    M.q gl (1 / 2) gh - M.q (-gl) (1 / 2) gh =
      (Real.sqrt 5 - 1) / 2 * (M.q gh gl (1 / 2) - M.q (-gh) gl (1 / 2)) ∧
    M.a - (1 + Real.sqrt 5) / 4 * (M.q gh gl (1 / 2) + M.q (-gh) gl (1 / 2)) +
      (Real.sqrt 5 - 1) / 4 * (M.q gl (1 / 2) gh + M.q (-gl) (1 / 2) gh) = 0 ∧
    M.a + M.q gh gl (1 / 2) + M.q (-gh) gl (1 / 2) + M.q gl (1 / 2) gh +
      M.q (-gl) (1 / 2) gh ≤ 5 / 2 * M.tr := by
  have hn := hM 0 (-(1 + Real.sqrt 5) / 2) 1
  have hid : (5 + Real.sqrt 5) * (M.a + M.q gh gl (1 / 2) + M.q (-gh) gl (1 / 2) +
      M.q gl (1 / 2) gh + M.q (-gl) (1 / 2) gh - 5 / 2 * M.tr) =
      -5 * M.q 0 (-(1 + Real.sqrt 5) / 2) 1 := by
    simp only [q, tr, gh, gl]; ring5
  refine ⟨by simp only [q, gh, gl]; ring5, by simp only [q, gh, gl]; ring5, ?_⟩
  nlinarith [sqrt5_lo]

/-- The hypotheses of `five_cases` on the pentagon of `H₃` through `e₂`. -/
theorem pent2 (hM : ∀ x y z, 0 ≤ M.q x y z) :
    M.q gh gl (1 / 2) - M.q gh (-gl) (1 / 2) =
      (Real.sqrt 5 - 1) / 2 * (M.q (1 / 2) gh gl - M.q (1 / 2) (-gh) gl) ∧
    M.b - (1 + Real.sqrt 5) / 4 * (M.q (1 / 2) gh gl + M.q (1 / 2) (-gh) gl) +
      (Real.sqrt 5 - 1) / 4 * (M.q gh gl (1 / 2) + M.q gh (-gl) (1 / 2)) = 0 ∧
    M.b + M.q (1 / 2) gh gl + M.q (1 / 2) (-gh) gl + M.q gh gl (1 / 2) +
      M.q gh (-gl) (1 / 2) ≤ 5 / 2 * M.tr := by
  have hn := hM 1 0 (-(1 + Real.sqrt 5) / 2)
  have hid : (5 + Real.sqrt 5) * (M.b + M.q (1 / 2) gh gl + M.q (1 / 2) (-gh) gl +
      M.q gh gl (1 / 2) + M.q gh (-gl) (1 / 2) - 5 / 2 * M.tr) =
      -5 * M.q 1 0 (-(1 + Real.sqrt 5) / 2) := by
    simp only [q, tr, gh, gl]; ring5
  refine ⟨by simp only [q, gh, gl]; ring5, by simp only [q, gh, gl]; ring5, ?_⟩
  nlinarith [sqrt5_lo]

/-- The hypotheses of `five_cases` on the pentagon of `H₃` through `e₃`. -/
theorem pent3 (hM : ∀ x y z, 0 ≤ M.q x y z) :
    M.q (1 / 2) gh gl - M.q (1 / 2) gh (-gl) =
      (Real.sqrt 5 - 1) / 2 * (M.q gl (1 / 2) gh - M.q gl (1 / 2) (-gh)) ∧
    M.c - (1 + Real.sqrt 5) / 4 * (M.q gl (1 / 2) gh + M.q gl (1 / 2) (-gh)) +
      (Real.sqrt 5 - 1) / 4 * (M.q (1 / 2) gh gl + M.q (1 / 2) gh (-gl)) = 0 ∧
    M.c + M.q gl (1 / 2) gh + M.q gl (1 / 2) (-gh) + M.q (1 / 2) gh gl +
      M.q (1 / 2) gh (-gl) ≤ 5 / 2 * M.tr := by
  have hn := hM (-(1 + Real.sqrt 5) / 2) 1 0
  have hid : (5 + Real.sqrt 5) * (M.c + M.q gl (1 / 2) gh + M.q gl (1 / 2) (-gh) +
      M.q (1 / 2) gh gl + M.q (1 / 2) gh (-gl) - 5 / 2 * M.tr) =
      -5 * M.q (-(1 + Real.sqrt 5) / 2) 1 0 := by
    simp only [q, tr, gh, gl]; ring5
  refine ⟨by simp only [q, gh, gl]; ring5, by simp only [q, gh, gl]; ring5, ?_⟩
  nlinarith [sqrt5_lo]

end Sym3

/-! ### Pentagons -/

section Pentagon

variable {Q0 Q1 Q2 Q3 Q4 : ℝ} (h0 : IsGAngle Q0) (h1 : IsGAngle Q1) (h2 : IsGAngle Q2)
  (h3 : IsGAngle Q3) (h4 : IsGAngle Q4)
  (hsin : Q3 - Q4 = (Real.sqrt 5 - 1) / 2 * (Q1 - Q2))
  (hcos : Q0 - (1 + Real.sqrt 5) / 4 * (Q1 + Q2) + (Real.sqrt 5 - 1) / 4 * (Q3 + Q4) = 0)

include h0 h1 h2 h3 h4 hsin hcos

/-- If the centre of a pentagon has the value `g₊` and the trace is at most `1`, then some value
is `1` or some value other than the centre vanishes. -/
theorem pent_gp (hsum : Q0 + Q1 + Q2 + Q3 + Q4 ≤ 5 / 2) (hQ0 : Q0 = (3 + Real.sqrt 5) / 8) :
    Q1 = 1 ∨ Q2 = 1 ∨ Q3 = 1 ∨ Q4 = 1 ∨ Q1 = 0 ∨ Q2 = 0 ∨ Q3 = 0 ∨ Q4 = 0 := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  rcases five_cases h0 h1 h2 h3 h4 hsin hcos hsum with
    ⟨h, -⟩ | ⟨-, -, -, -, h | h⟩ | ⟨-, h | h | h | h | h⟩ | ⟨-, h | h | h | h | h⟩
  all_goals first
    | tauto
    | (exfalso; rw [hQ0] at h; linarith)

/-- If all values lie in `{0, 1/4}`, they are equal. -/
theorem pent_const (hsum : Q0 + Q1 + Q2 + Q3 + Q4 ≤ 5 / 2) (v0 : Q0 = 0 ∨ Q0 = 1 / 4)
    (v1 : Q1 = 0 ∨ Q1 = 1 / 4) (v2 : Q2 = 0 ∨ Q2 = 1 / 4) (v3 : Q3 = 0 ∨ Q3 = 1 / 4)
    (v4 : Q4 = 0 ∨ Q4 = 1 / 4) : Q1 = Q0 ∧ Q2 = Q0 ∧ Q3 = Q0 ∧ Q4 = Q0 := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  rcases five_cases h0 h1 h2 h3 h4 hsin hcos hsum with
    ⟨e0, e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4, -⟩ | ⟨hs, -⟩ | ⟨hs | hs, -⟩
  · exact ⟨by rw [e0, e1], by rw [e0, e2], by rw [e0, e3], by rw [e0, e4]⟩
  · exact ⟨e1, e2, e3, e4⟩
  all_goals exfalso
  all_goals rcases v0 with rfl | rfl <;> rcases v1 with rfl | rfl <;> rcases v2 with rfl | rfl <;>
    rcases v3 with rfl | rfl <;> rcases v4 with rfl | rfl <;> linarith

/-- The centre of a pentagon cannot be the only nonzero value `t ∈ {1/4, g±}`, if the sum of
the values is at most `5t/2`. -/
theorem pent_single {t : ℝ}
    (ht : t = 1 / 4 ∨ t = (3 + Real.sqrt 5) / 8 ∨ t = (3 - Real.sqrt 5) / 8)
    (hsum : Q0 + Q1 + Q2 + Q3 + Q4 ≤ 5 / 2 * t) (hQ0 : Q0 = t) (v1 : Q1 = 0 ∨ Q1 = t)
    (v2 : Q2 = 0 ∨ Q2 = t) (v3 : Q3 = 0 ∨ Q3 = t) (v4 : Q4 = 0 ∨ Q4 = t) : False := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  have ht1 : t < 1 := by rcases ht with rfl | rfl | rfl <;> linarith
  have ht0 : 0 < t := by rcases ht with rfl | rfl | rfl <;> linarith
  rcases five_cases h0 h1 h2 h3 h4 hsin hcos (by linarith) with
    ⟨e0, -⟩ | ⟨e1, e2, e3, e4, -⟩ | ⟨hs, -⟩ | ⟨hs | hs, -⟩
  · linarith
  · rw [e1, e2, e3, e4] at hsum; linarith
  · linarith
  all_goals subst hQ0
  all_goals rcases v1 with rfl | rfl <;> rcases v2 with rfl | rfl <;> rcases v3 with rfl | rfl <;>
    rcases v4 with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> linarith

end Pentagon

/-! ### The trace of the quadratic form -/

/-- The fifteen vectors of `H₃` (up to sign) in the coordinates `e₁, e₂, e₃`. -/
def IsH3Vec (x y z : ℝ) : Prop :=
  (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) ∨
  (x = 1 / 2 ∧ y = gh ∧ z = gl) ∨ (x = -gl ∧ y = 1 / 2 ∧ z = -gh) ∨ (x = -gh ∧ y = gl ∧ z = 1 / 2) ∨
  (x = 1 / 2 ∧ y = -gh ∧ z = gl) ∨ (x = gl ∧ y = 1 / 2 ∧ z = gh) ∨ (x = -gh ∧ y = -gl ∧ z = 1 / 2) ∨
  (x = 1 / 2 ∧ y = -gh ∧ z = -gl) ∨ (x = gl ∧ y = 1 / 2 ∧ z = -gh) ∨ (x = gh ∧ y = gl ∧ z = 1 / 2) ∨
  (x = 1 / 2 ∧ y = gh ∧ z = -gl) ∨ (x = -gl ∧ y = 1 / 2 ∧ z = gh) ∨ (x = gh ∧ y = -gl ∧ z = 1 / 2)

/-- Some line of `H₃` has the value `1`. -/
def HasOne (M : Sym3) : Prop := ∃ x y z, IsH3Vec x y z ∧ M.q x y z = 1

theorem hasOne_of_frame {M : Sym3} {x y z : ℝ} (hF : FrameOK x y z) (hs : x + y + z = 1)
    (hx : x = 0 ∨ y = 0 ∨ z = 0) (hxyz : x = 1 ∨ y = 1 ∨ z = 1 → HasOne M) : HasOne M := by
  rcases hF.one hs with h | h | h | ⟨h1, h2, h3⟩
  · exact hxyz (Or.inl h)
  · exact hxyz (Or.inr (Or.inl h))
  · exact hxyz (Or.inr (Or.inr h))
  · exact absurd hx (by tauto)

namespace IsH3Form

variable {M : Sym3} (hM : IsH3Form M)
include hM

/-- Proves `HasOne M` from `M.q x y z = 1` at a vector of `H₃`. -/
macro "hasone" h:term : tactic => `(tactic| exact ⟨_, _, _, by simp [IsH3Vec], $h⟩)

theorem hasOne_f1 (ht : M.tr = 1)
    (hz : M.q (1 / 2) gh gl = 0 ∨ M.q (-gl) (1 / 2) (-gh) = 0 ∨ M.q (-gh) gl (1 / 2) = 0) :
    HasOne M :=
  hasOne_of_frame hM.f1 (by rw [M.tr_f1, ht]) hz fun h => by
    rcases h with h | h | h
    · hasone h
    · hasone h
    · hasone h

theorem hasOne_f2 (ht : M.tr = 1)
    (hz : M.q (1 / 2) (-gh) gl = 0 ∨ M.q gl (1 / 2) gh = 0 ∨ M.q (-gh) (-gl) (1 / 2) = 0) :
    HasOne M :=
  hasOne_of_frame hM.f2 (by rw [M.tr_f2, ht]) hz fun h => by
    rcases h with h | h | h
    · hasone h
    · hasone h
    · hasone h

theorem hasOne_f3 (ht : M.tr = 1)
    (hz : M.q (1 / 2) (-gh) (-gl) = 0 ∨ M.q gl (1 / 2) (-gh) = 0 ∨ M.q gh gl (1 / 2) = 0) :
    HasOne M :=
  hasOne_of_frame hM.f3 (by rw [M.tr_f3, ht]) hz fun h => by
    rcases h with h | h | h
    · hasone h
    · hasone h
    · hasone h

theorem hasOne_f4 (ht : M.tr = 1)
    (hz : M.q (1 / 2) gh (-gl) = 0 ∨ M.q (-gl) (1 / 2) gh = 0 ∨ M.q gh (-gl) (1 / 2) = 0) :
    HasOne M :=
  hasOne_of_frame hM.f4 (by rw [M.tr_f4, ht]) hz fun h => by
    rcases h with h | h | h
    · hasone h
    · hasone h
    · hasone h

/-- **The trace of a root on `H₃`.** The coordinates vanish; or some line of `H₃` has the value
`1`; or the trace is `3/4` and two diagonal entries do not vanish; or the trace is `(5 ± √5)/8`
and a diagonal entry is `g± = (3 ± √5)/8`. -/
theorem cases :
    (M.a = 0 ∧ M.b = 0 ∧ M.c = 0) ∨ HasOne M ∨
    (M.tr = 3 / 4 ∧ ((M.a ≠ 0 ∧ M.b ≠ 0) ∨ (M.a ≠ 0 ∧ M.c ≠ 0) ∨ (M.b ≠ 0 ∧ M.c ≠ 0))) ∨
    (M.tr = (5 + Real.sqrt 5) / 8 ∧
      (M.a = (3 + Real.sqrt 5) / 8 ∨ M.b = (3 + Real.sqrt 5) / 8 ∨ M.c = (3 + Real.sqrt 5) / 8)) ∨
    (M.tr = (5 - Real.sqrt 5) / 8 ∧
      (M.a = (3 - Real.sqrt 5) / 8 ∨ M.b = (3 - Real.sqrt 5) / 8 ∨
        M.c = (3 - Real.sqrt 5) / 8)) := by
  have h5 := sqrt5_lo
  have h6 := sqrt5_hi
  have f0 := hM.f0
  obtain ⟨s1, n1, p1⟩ := M.pent1 hM.psd
  obtain ⟨s2, n2, p2⟩ := M.pent2 hM.psd
  obtain ⟨s3, n3, p3⟩ := M.pent3 hM.psd
  have t1 := M.tr_f1
  have t2 := M.tr_f2
  have t3 := M.tr_f3
  have t4 := M.tr_f4
  have F1 := hM.f1
  have F2 := hM.f2
  have F3 := hM.f3
  have F4 := hM.f4
  rcases gtriple f0.hx f0.hy f0.hz f0.hxy f0.hxz f0.hyz f0.sxy f0.sxz f0.syz f0.sxyz with
    h | ⟨ht, h⟩ | ⟨ht, -, -, -, h⟩ | h | h | h | ⟨ht, va, vb, vc⟩ | ⟨ht, va, vb, vc⟩
  · exact Or.inl h
  · -- a diagonal entry is `1`
    right; left
    rcases h with h | h | h
    · exact ⟨1, 0, 0, Or.inl ⟨rfl, rfl, rfl⟩, by rw [M.q_e1, h]⟩
    · exact ⟨0, 1, 0, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by rw [M.q_e2, h]⟩
    · exact ⟨0, 0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by rw [M.q_e3, h]⟩
  · -- trace `1`, no zero, a diagonal entry `g₊`: a pentagon gives a value `1` or a zero
    right; left
    change M.tr = 1 at ht
    rcases h with h | h | h
    · rcases pent_gp f0.hx F3.hz F1.hz F2.hy F4.hy s1 n1 (by linarith) h with
        h | h | h | h | h | h | h | h
      · hasone h
      · hasone h
      · hasone h
      · hasone h
      · exact hM.hasOne_f3 ht (Or.inr (Or.inr h))
      · exact hM.hasOne_f1 ht (Or.inr (Or.inr h))
      · exact hM.hasOne_f2 ht (Or.inr (Or.inl h))
      · exact hM.hasOne_f4 ht (Or.inr (Or.inl h))
    · rcases pent_gp f0.hy F1.hx F2.hx F3.hz F4.hz s2 n2 (by linarith) h with
        h | h | h | h | h | h | h | h
      · hasone h
      · hasone h
      · hasone h
      · hasone h
      · exact hM.hasOne_f1 ht (Or.inl h)
      · exact hM.hasOne_f2 ht (Or.inl h)
      · exact hM.hasOne_f3 ht (Or.inr (Or.inr h))
      · exact hM.hasOne_f4 ht (Or.inr (Or.inr h))
    · rcases pent_gp f0.hz F2.hy F3.hy F1.hx F4.hx s3 n3 (by linarith) h with
        h | h | h | h | h | h | h | h
      · hasone h
      · hasone h
      · hasone h
      · hasone h
      · exact hM.hasOne_f2 ht (Or.inr (Or.inl h))
      · exact hM.hasOne_f3 ht (Or.inr (Or.inl h))
      · exact hM.hasOne_f1 ht (Or.inl h)
      · exact hM.hasOne_f4 ht (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · -- trace `1/2`: two pentagons through a `1/4` and a `0` share a line
    exfalso
    change M.tr = 1 / 2 at ht
    obtain ⟨u1, v1, w1⟩ := F1.half (by rw [t1, ht])
    obtain ⟨u2, v2, w2⟩ := F2.half (by rw [t2, ht])
    obtain ⟨u3, v3, w3⟩ := F3.half (by rw [t3, ht])
    obtain ⟨u4, v4, w4⟩ := F4.half (by rw [t4, ht])
    have c1 := pent_const f0.hx F3.hz F1.hz F2.hy F4.hy s1 n1 (by linarith) va w3 w1 v2 v4
    have c2 := pent_const f0.hy F1.hx F2.hx F3.hz F4.hz s2 n2 (by linarith) vb u1 u2 w3 w4
    have c3 := pent_const f0.hz F2.hy F3.hy F1.hx F4.hx s3 n3 (by linarith) vc v2 v3 u1 u4
    have hab := c1.1.symm.trans c2.2.2.1
    have hac := c1.2.2.1.symm.trans c3.1
    simp only [Sym3.tr] at ht
    rcases va with ha | ha <;> linarith
  · -- trace `1/4` or `g±`: the pentagon through the nonzero entry
    exfalso
    change M.tr = 1 / 4 ∨ M.tr = (3 + Real.sqrt 5) / 8 ∨ M.tr = (3 - Real.sqrt 5) / 8 at ht
    have hs : ∀ {x y z : ℝ}, FrameOK x y z → x + y + z = M.tr →
        (x = 0 ∨ x = M.tr) ∧ (y = 0 ∨ y = M.tr) ∧ (z = 0 ∨ z = M.tr) := fun hF e => by
      rw [← e]; exact hF.single (e ▸ ht)
    obtain ⟨u1, v1, w1⟩ := hs F1 t1
    obtain ⟨u2, v2, w2⟩ := hs F2 t2
    obtain ⟨u3, v3, w3⟩ := hs F3 t3
    obtain ⟨u4, v4, w4⟩ := hs F4 t4
    change M.a = 0 ∨ M.a = M.tr at va
    change M.b = 0 ∨ M.b = M.tr at vb
    change M.c = 0 ∨ M.c = M.tr at vc
    have h0 : M.tr ≠ 0 := by rcases ht with h | h | h <;> rw [h] <;> linarith
    rcases va with ha | ha
    · rcases vb with hb | hb
      · rcases vc with hc | hc
        · exact h0 (by simp only [Sym3.tr, ha, hb, hc]; norm_num)
        · exact pent_single f0.hz F2.hy F3.hy F1.hx F4.hx s3 n3 ht p3 hc v2 v3 u1 u4
      · exact pent_single f0.hy F1.hx F2.hx F3.hz F4.hz s2 n2 ht p2 hb u1 u2 w3 w4
    · exact pent_single f0.hx F3.hz F1.hz F2.hy F4.hy s1 n1 ht p1 ha w3 w1 v2 v4

end IsH3Form

/-! ### Roots and a real `H₃` -/

section Roots

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V}

/-- Partial sums over orthonormal roots, without the value `1/2`. -/
theorem isGAngle_partial (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {ι : Type*} [DecidableEq ι]
    {f : ι → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hfR : ∀ i, f i ∈ R)
    (S : Finset ι) {x : V} (hx : x ∈ R) :
    IsGAngle ((1 - 2 * ∑ i ∈ S, normSq (J.qinner (f i) x)) ^ 2) := by
  refine isGAngle_of_isAngle (isAngle_partial hf hR hfR S hx) ?_
  have h := hno x hx _ (signFlip_mem hf hR hfR S hx)
  rwa [qinner_signFlip (f := f) hR S hx, Quaternion.normSq_coe] at h

/-- The coordinates of a root with respect to three orthonormal roots satisfy `FrameOK`. -/
theorem frameOK_of (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {c : Fin 3 → V}
    (hc : ∀ i j, J.qinner (c i) (c j) = if i = j then 1 else 0) (hcR : ∀ i, c i ∈ R) {x : V}
    (hx : x ∈ R) :
    FrameOK (normSq (J.qinner (c 0) x)) (normSq (J.qinner (c 1) x))
      (normSq (J.qinner (c 2) x)) := by
  have hg : ∀ i, IsGAngle (normSq (J.qinner (c i) x)) := fun i =>
    isGAngle_of_isAngle (hR.angle _ (hcR i) _ hx) (hno _ (hcR i) _ hx)
  have hp : ∀ i j, i ≠ j →
      IsGAngle (4 * normSq (J.qinner (c i) x) * normSq (J.qinner (c j) x)) := fun i j hij => by
    have h21 : J.qinner (c j) (c i) = 0 := by rw [hc]; simp [Ne.symm hij]
    have hy := hR.qrefl_mem _ hx _ (hcR i)
    rw [← (qrefl_coords hR (hcR i) h21).2]
    exact isGAngle_of_isAngle (hR.angle _ (hcR j) _ hy) (hno _ (hcR j) _ hy)
  have hs := fun S => isGAngle_partial hR hno hc hcR S hx
  refine ⟨hg 0, hg 1, hg 2, hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide), ?_, ?_,
    ?_, ?_⟩
  · simpa using hs {0, 1}
  · simpa using hs {0, 2}
  · simpa using hs {1, 2}
  · simpa [Fin.sum_univ_three, add_assoc] using hs Finset.univ

/-- The real combination `x e₁ + y e₂ + z e₃`. -/
noncomputable def h3v (J : QuaternionicStructure V) (e : Fin 3 → V) (x y z : ℝ) : V :=
  fcomb J e ![(x : ℍ), (y : ℍ), (z : ℍ)]

/-- Orthonormal vectors `e₁, e₂, e₃` such that the fifteen lines of `H₃` are spanned by roots. -/
structure IsH3 (J : QuaternionicStructure V) (R : Set V) (e : Fin 3 → V) : Prop where
  orth : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0
  mem : ∀ x y z, IsH3Vec x y z → h3v J e x y z ∈ R

/-- The quadratic form `M_ij = Re(w_i w̄_j)` of the coordinates `w_i = ⟨e_i, w⟩`. -/
noncomputable def formOf (J : QuaternionicStructure V) (e : Fin 3 → V) (w : V) : Sym3 where
  a := normSq (J.qinner (e 0) w)
  b := normSq (J.qinner (e 1) w)
  c := normSq (J.qinner (e 2) w)
  d := (J.qinner (e 0) w * star (J.qinner (e 1) w)).re
  e := (J.qinner (e 0) w * star (J.qinner (e 2) w)).re
  f := (J.qinner (e 1) w * star (J.qinner (e 2) w)).re

theorem normSq_real_comb (p0 p1 p2 : ℍ) (x y z : ℝ) :
    normSq (p0 * (x : ℍ) + p1 * (y : ℍ) + p2 * (z : ℍ)) =
      normSq p0 * x ^ 2 + normSq p1 * y ^ 2 + normSq p2 * z ^ 2 +
        2 * (p0 * star p1).re * x * y + 2 * (p0 * star p2).re * x * z +
        2 * (p1 * star p2).re * y * z := by
  simp only [normSq_def', Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe]
  ring

theorem normSq_qinner_h3v (e : Fin 3 → V) (w : V) (x y z : ℝ) :
    normSq (J.qinner (h3v J e x y z) w) = (formOf J e w).q x y z := by
  rw [h3v, qinner_fcomb_left, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Quaternion.star_coe]
  rw [normSq_real_comb]
  simp only [formOf, Sym3.q]

theorem qinner_h3v_h3v {e : Fin 3 → V} (he : ∀ i j, J.qinner (e i) (e j) = if i = j then 1 else 0)
    (x y z x' y' z' : ℝ) :
    J.qinner (h3v J e x y z) (h3v J e x' y' z') = ((x * x' + y * y' + z * z' : ℝ) : ℍ) := by
  rw [h3v, h3v, qinner_fcomb_fcomb he, cinner, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Quaternion.star_coe]
  rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_add,
    ← Quaternion.coe_add]
  congr 1; ring

variable {e : Fin 3 → V}

/-- Three orthonormal vectors of `H₃` give a `FrameOK` triple of values of `formOf`. -/
theorem IsH3.frame (hH : IsH3 J R e) (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {w : V} (hw : w ∈ R)
    {x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℝ} (v1 : IsH3Vec x1 y1 z1) (v2 : IsH3Vec x2 y2 z2)
    (v3 : IsH3Vec x3 y3 z3) (n1 : x1 * x1 + y1 * y1 + z1 * z1 = 1)
    (n2 : x2 * x2 + y2 * y2 + z2 * z2 = 1) (n3 : x3 * x3 + y3 * y3 + z3 * z3 = 1)
    (o12 : x1 * x2 + y1 * y2 + z1 * z2 = 0) (o13 : x1 * x3 + y1 * y3 + z1 * z3 = 0)
    (o23 : x2 * x3 + y2 * y3 + z2 * z3 = 0) :
    FrameOK ((formOf J e w).q x1 y1 z1) ((formOf J e w).q x2 y2 z2)
      ((formOf J e w).q x3 y3 z3) := by
  have h := frameOK_of (c := ![h3v J e x1 y1 z1, h3v J e x2 y2 z2, h3v J e x3 y3 z3]) hR hno
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [qinner_h3v_h3v hH.orth, n1, n2, n3, o12, o13, o23, mul_comm])
    (fun i => by fin_cases i <;> simp [hH.mem _ _ _ v1, hH.mem _ _ _ v2, hH.mem _ _ _ v3]) hw
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, normSq_qinner_h3v] using h

/-- **The quadratic form of a root on `H₃`.** -/
theorem IsH3.form (hH : IsH3 J R e) (hR : IsRootSystem J R)
    (hno : ∀ a ∈ R, ∀ b ∈ R, normSq (J.qinner a b) ≠ 1 / 2) {w : V} (hw : w ∈ R) :
    IsH3Form (formOf J e w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x y z => by rw [← normSq_qinner_h3v]; exact Quaternion.normSq_nonneg⟩
  · have := hH.frame hR hno hw (x1 := 1) (y1 := 0) (z1 := 0) (x2 := 0) (y2 := 1) (z2 := 0) (x3 := 0) (y3 := 0)
      (z3 := 1) (by simp [IsH3Vec]) (by simp [IsH3Vec]) (by simp [IsH3Vec]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Sym3.q_e1, Sym3.q_e2, Sym3.q_e3] using this
  all_goals refine hH.frame hR hno hw (by simp [IsH3Vec]) (by simp [IsH3Vec]) (by simp [IsH3Vec]) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [gh, gl]; ring5

end Roots

end SymplecticReflectionGroup
