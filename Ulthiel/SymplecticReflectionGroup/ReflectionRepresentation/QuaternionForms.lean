/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.QuaternionAlgebraCriterion
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenList

/-!
# Quaternion algebras containing the finite groups of quaternions

The entries of the matrices of a symplectic reflection group are mostly elements of finite groups of
unit quaternions. This file provides, for a field `K` of real numbers, quaternion algebras over `K`
which contain these groups, as `K + K u + K v + K u v` for quaternions `u` and `v` as in
`QuaternionAlgebraCriterion.lean`:

* `(-1, -1)`, spanned by `1, i, j, k`, contains the binary tetrahedral group; if `√2 ∈ K`, it
  contains the binary octahedral group, and if `√5 ∈ K`, the binary icosahedral group
  (`mem_ring_of_mem_cohenT`, `mem_ring_of_mem_cohenO`, `mem_ring_of_mem_cohenI`);
* `(4 cos²(π/m) - 4, -1)` contains the dicyclic group of order `4m`, if `2 cos(π/m) ∈ K`
  (`mem_ring_of_mem_dicyclicQ`).
-/

@[expose] public section

open Module End UnitaryGroup Quaternion
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {K : Subfield ℂ}

/-! ### Real fields -/

theorem im_eq_zero_of_mem_closure {S : Set ℂ} (hS : ∀ x ∈ S, x.im = 0) :
    ∀ x ∈ Subfield.closure S, x.im = 0 := by
  intro x hx
  have hle : Subfield.closure S ≤ Complex.ofRealHom.fieldRange := by
    refine Subfield.closure_le.mpr fun y hy => ⟨y.re, ?_⟩
    exact Complex.ext (by simp) (by simp [hS y hy])
  obtain ⟨r, rfl⟩ := hle hx
  exact Complex.ofReal_im r

theorem im_eq_zero_of_mem_bot : ∀ x ∈ (⊥ : Subfield ℂ), x.im = 0 := fun x hx => by
  rw [← Subfield.closure_empty] at hx
  exact im_eq_zero_of_mem_closure (by simp) x hx

theorem ratCast_mem_field (K : Subfield ℂ) (r : ℚ) : ((r : ℝ) : ℂ) ∈ K := by
  rw [Complex.ofReal_ratCast]; exact SubfieldClass.ratCast_mem K r

/-- The real numbers in a subfield of `ℂ`. -/
noncomputable def realField (K : Subfield ℂ) : Subfield ℝ := K.comap Complex.ofRealHom

theorem mem_realField {r : ℝ} : r ∈ realField K ↔ (r : ℂ) ∈ K := Iff.rfl

/-! ### The quaternions with coordinates in a field -/

/-- The quaternions `i` and `j` anticommute and have square `-1`. -/
theorem isQuatPair_I_J : IsQuatPair (K := K) (-1) (-1) qI qJ where
  mul_self_left := by ext <;> simp [qI, toQuat]
  mul_self_right := by ext <;> simp [qJ, toQuat]
  anticomm := by ext <;> simp [qI, qJ]
  star_left := by ext <;> simp [qI]
  star_right := by ext <;> simp [qJ]

/-- The quaternions with all coordinates in `K` form the quaternion algebra `(-1, -1)`. -/
theorem mem_ring_I_J_iff (hK : ∀ x ∈ K, x.im = 0) {q : ℍ} :
    q ∈ (isQuatPair_I_J (K := K)).ring hK ↔
      q.re ∈ realField K ∧ q.imI ∈ realField K ∧ q.imJ ∈ realField K ∧ q.imK ∈ realField K := by
  have hre : ∀ x : K, (((x : ℂ).re : ℝ) : ℂ) = x := fun x => Complex.ext (by simp)
    (by simp [hK x x.2])
  rw [IsQuatPair.mem_ring]
  simp only [mem_realField]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [toQuat, qI, qJ, hre]
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, by ext <;> simp [toQuat, qI, qJ]⟩

theorem forall_mem_ring_of_closure {α β : K} {u v : ℍ} (h : IsQuatPair α β u v)
    (hK : ∀ x ∈ K, x.im = 0) {S : Set ℍˣ} (hS : ∀ x ∈ S, (x : ℍ) ∈ h.ring hK)
    (hn : ∀ x ∈ Subgroup.closure S, normSq (x : ℍ) = 1) :
    ∀ x ∈ Subgroup.closure S, (x : ℍ) ∈ h.ring hK := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact (h.ring hK).one_mem
  | mul x y _ _ hx hy => rw [Units.val_mul]; exact (h.ring hK).mul_mem hx hy
  | inv x hx h1 => rw [Units.val_inv_eq_inv_val]; exact h.inv_mem hK h1 (hn x hx)

theorem normSq_eq_one_of_mem {A : Subgroup ℍˣ} [Finite A] {x : ℍˣ} (hx : x ∈ A) :
    normSq (x : ℍ) = 1 := by
  rw [normSq_eq_norm_mul_self, norm_eq_one_of_mem (⟨x, hx⟩ : A), one_mul]

theorem mem_ring_of_mem_dicyclicQ_two (hK : ∀ x ∈ K, x.im = 0) {x : ℍˣ} (hx : x ∈ dicyclicQ 2) :
    (x : ℍ) ∈ (isQuatPair_I_J (K := K)).ring hK := by
  rw [mem_ring_I_J_iff]
  have h0 := (realField K).zero_mem
  have h1 := (realField K).one_mem
  have h2 := (realField K).neg_mem h1
  obtain ⟨c, hc, hx | hx⟩ := hx <;>
    rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl <;> rw [hx] <;> simp [qk, h0, h1, h2]

/-- The elements of the binary tetrahedral group have their coordinates in every field `K` of real
numbers. -/
theorem mem_ring_of_mem_cohenT (hK : ∀ x ∈ K, x.im = 0) {x : ℍˣ} (hx : x ∈ cohenT) :
    (x : ℍ) ∈ (isQuatPair_I_J (K := K)).ring hK := by
  refine forall_mem_ring_of_closure _ hK ?_ (fun y hy => normSq_eq_one_of_mem (A := cohenT) hy) x hx
  rintro y (hy | rfl)
  · exact mem_ring_of_mem_dicyclicQ_two hK hy
  · rw [mem_ring_I_J_iff]
    have h1 : (1 / 2 : ℝ) ∈ realField K := div_mem (one_mem _) (ofNat_mem _ 2)
    have h2 : (-1 / 2 : ℝ) ∈ realField K := div_mem (neg_mem (one_mem _)) (ofNat_mem _ 2)
    exact ⟨h2, h1, h1, h1⟩

/-- The elements of the binary octahedral group have their coordinates in every field `K` of real
numbers which contains `√2`. -/
theorem mem_ring_of_mem_cohenO (hK : ∀ x ∈ K, x.im = 0) (h2 : √2 ∈ realField K) {x : ℍˣ}
    (hx : x ∈ cohenO) : (x : ℍ) ∈ (isQuatPair_I_J (K := K)).ring hK := by
  refine forall_mem_ring_of_closure _ hK ?_ (fun y hy => normSq_eq_one_of_mem (A := cohenO) hy) x hx
  rintro y (hy | rfl)
  · exact mem_ring_of_mem_cohenT hK hy
  · rw [mem_ring_I_J_iff]
    have h1 : s2 ∈ realField K := inv_mem h2
    exact ⟨neg_mem h1, h1, zero_mem _, zero_mem _⟩

theorem gr_mem_realField (h5 : √5 ∈ realField K) : gr ∈ realField K :=
  div_mem (add_mem (one_mem _) h5) (ofNat_mem _ 2)

/-- The elements of the binary icosahedral group have their coordinates in every field `K` of real
numbers which contains `√5`. -/
theorem mem_ring_of_mem_cohenI (hK : ∀ x ∈ K, x.im = 0) (h5 : √5 ∈ realField K) {x : ℍˣ}
    (hx : x ∈ cohenI) : (x : ℍ) ∈ (isQuatPair_I_J (K := K)).ring hK := by
  refine forall_mem_ring_of_closure _ hK ?_ (fun y hy => normSq_eq_one_of_mem (A := cohenI) hy) x hx
  rintro y (hy | rfl)
  · exact mem_ring_of_mem_dicyclicQ_two hK hy
  · rw [mem_ring_I_J_iff]
    have h1 := gr_mem_realField h5
    exact ⟨div_mem h1 (ofNat_mem _ 2), div_mem (sub_mem (one_mem _) h1) (ofNat_mem _ 2),
      div_mem (neg_mem (one_mem _)) (ofNat_mem _ 2), zero_mem _⟩

/-! ### The dicyclic groups -/

/-- The sine `2 sin(a π/m)` as the quaternion `ω^a - ω^{-a}`, `ω = exp(π i/m)`. -/
noncomputable def sinQ (m : ℕ) (a : ℤ) : ℍ := ⟨0, 2 * Real.sin (a * (Real.pi / m)), 0, 0⟩

/-- The real number `2 cos(a π/m) = ω^a + ω^{-a}`, `ω = exp(π i/m)`. -/
noncomputable def cosR (m : ℕ) (a : ℤ) : ℝ := 2 * Real.cos (a * (Real.pi / m))

theorem sinQ_mul_sinQ (m : ℕ) (a : ℤ) : sinQ m a * sinQ m a = ((cosR m a ^ 2 - 4 : ℝ) : ℍ) := by
  have h1 : cosR m a ^ 2 - 4 = -(2 * Real.sin (a * (Real.pi / m))) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (a * (Real.pi / m))
    rw [cosR]; linear_combination 4 * this
  rw [h1]
  generalize hr : -(2 * Real.sin (a * (Real.pi / m))) ^ 2 = r
  ext <;> simp [sinQ]
  rw [← hr]; ring

/-- For `ω = exp(π i/m)`, the quaternions `ω^a - ω^{-a}` and `k` anticommute and have the squares
`4 cos²(a π/m) - 4` and `-1`. -/
theorem isQuatPair_sin_K {α : K} {m : ℕ} {a : ℤ} (hα : (α : ℂ) = ((cosR m a ^ 2 - 4 : ℝ) : ℂ)) :
    IsQuatPair (K := K) α (-1) (sinQ m a) qk where
  mul_self_left := by rw [sinQ_mul_sinQ, toQuat, hα, Complex.ofReal_re]
  mul_self_right := by ext <;> simp [qk, toQuat]
  anticomm := by ext <;> simp [sinQ, qk]
  star_left := by ext <;> simp [sinQ]
  star_right := by ext <;> simp [qk]

theorem val_ωD_zpow (m : ℕ) (a : ℤ) : ((ωD m ^ a : ℍˣ) : ℍ) =
    ⟨Real.cos (a * (Real.pi / m)), Real.sin (a * (Real.pi / m)), 0, 0⟩ := by
  have h1 : ∀ z : ℤ, ((ωD m ^ z : ℍˣ) : ℍ) = ((ωc m ^ z : ℂ) : ℍ) := fun z => by
    rw [Units.val_zpow_eq_zpow_val, val_ωD]
    exact (map_zpow₀ (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ) _ _).symm
  have h2 : ωc m ^ a = Complex.exp ((a * (Real.pi / m) : ℝ) * Complex.I) := by
    rw [ωc, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  have h3 : ωc m ^ a = ⟨Real.cos (a * (Real.pi / m)), Real.sin (a * (Real.pi / m))⟩ := by
    rw [h2]; apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  rw [h1, h3]
  ext <;> simp

/-- `ω^a = (2 cos(a π/m) + (ω^a - ω^{-a}))/2`. -/
theorem val_ωD_zpow_eq (m : ℕ) (a : ℤ) :
    ((ωD m ^ a : ℍˣ) : ℍ) = ((1 / 2 : ℝ) : ℍ) * ((cosR m a : ℍ) + sinQ m a) := by
  generalize hr : (1 / 2 : ℝ) = r
  rw [val_ωD_zpow]; ext <;> simp [cosR, sinQ] <;> rw [← hr] <;> ring

theorem cosR_zero (m : ℕ) : cosR m 0 = 2 := by simp [cosR]

theorem cosR_neg (m : ℕ) (a : ℤ) : cosR m (-a) = cosR m a := by
  rw [cosR, cosR]; push_cast; rw [neg_mul, Real.cos_neg]

/-- The product formula `2 cos x · 2 cos y = 2 cos (x + y) + 2 cos (x - y)`. -/
theorem cosR_mul_cosR (m : ℕ) (a b : ℤ) :
    cosR m a * cosR m b = cosR m (a + b) + cosR m (a - b) := by
  simp only [cosR]; push_cast
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring

theorem cosR_mem {F : Subfield ℝ} {m : ℕ} {a : ℤ} (ha : cosR m a ∈ F) (k : ℤ) :
    cosR m (k * a) ∈ F := by
  have key : ∀ n : ℕ, cosR m (n * a) ∈ F ∧ cosR m ((n + 1 : ℕ) * a) ∈ F := fun n => by
    induction n with
    | zero => exact ⟨by simp [cosR_zero], by simpa using ha⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := cosR_mul_cosR m ((n + 1 : ℕ) * a) a
      have h2 : cosR m (((n + 1 : ℕ) + 1 : ℕ) * a) =
          cosR m ((n + 1 : ℕ) * a) * cosR m a - cosR m (n * a) := by
        rw [h1]; push_cast; ring_nf
      rw [h2]; exact sub_mem (mul_mem ih.2 ha) ih.1
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (key n).1
  · rw [neg_mul, cosR_neg]; exact (key n).1

/-- `ω^(k a) - ω^(-k a)` is the product of `ω^a - ω^(-a)` and a polynomial in `2 cos (a π/m)`. -/
theorem exists_sinQ_mul {F : Subfield ℝ} {m : ℕ} {a : ℤ} (ha : cosR m a ∈ F) (k : ℤ) :
    ∃ r ∈ F, sinQ m (k * a) = (r : ℍ) * sinQ m a := by
  have hrec : ∀ n : ℤ, Real.sin (((n + 2) * a : ℤ) * (Real.pi / m)) =
      cosR m a * Real.sin (((n + 1) * a : ℤ) * (Real.pi / m)) -
        Real.sin ((n * a : ℤ) * (Real.pi / m)) := fun n => by
    have h1 : ((((n + 2) * a : ℤ) : ℝ) * (Real.pi / m)) =
        ((((n + 1) * a : ℤ) : ℝ) * (Real.pi / m)) + a * (Real.pi / m) := by push_cast; ring
    have h2 : (((n * a : ℤ) : ℝ) * (Real.pi / m)) =
        ((((n + 1) * a : ℤ) : ℝ) * (Real.pi / m)) - a * (Real.pi / m) := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, cosR]; ring
  have key : ∀ n : ℕ, (∃ r ∈ F, Real.sin (((n : ℤ) * a : ℤ) * (Real.pi / m)) =
      r * Real.sin (a * (Real.pi / m))) ∧ ∃ r ∈ F, Real.sin ((((n : ℤ) + 1) * a : ℤ) *
        (Real.pi / m)) = r * Real.sin (a * (Real.pi / m)) := fun n => by
    induction n with
    | zero => exact ⟨⟨0, zero_mem _, by simp⟩, 1, one_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨⟨r, hr, h1⟩, r', hr', h2⟩ := ih
      refine ⟨⟨r', hr', by rw [← h2]; push_cast; rfl⟩, cosR m a * r' - r,
        sub_mem (mul_mem ha hr') hr, ?_⟩
      have h3 := hrec n
      rw [h1, h2] at h3
      have h4 : (((n + 1 : ℕ) : ℤ) + 1) * a = ((n : ℤ) + 2) * a := by push_cast; ring
      rw [h4, h3]; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · obtain ⟨r, hr, h1⟩ := (key n).1
    exact ⟨r, hr, by ext <;> simp [sinQ]; push_cast at h1; rw [h1]; ring⟩
  · obtain ⟨r, hr, h1⟩ := (key n).1
    refine ⟨-r, neg_mem hr, by ext <;> simp [sinQ]; push_cast at h1; rw [h1]; ring⟩

/-- Every element of the dicyclic group lies in the quaternion algebra spanned by `1`, `ω - ω⁻¹`,
`k` and `(ω - ω⁻¹) k`. -/
theorem mem_ring_of_mem_dicyclicQ (hK : ∀ x ∈ K, x.im = 0) {m : ℕ} (hm : 0 < m) {α : K}
    (hα : (α : ℂ) = ((cosR m 1 ^ 2 - 4 : ℝ) : ℂ)) (h1 : cosR m 1 ∈ realField K) {x : ℍˣ}
    (hx : x ∈ dicyclicQ m) : (x : ℍ) ∈ (isQuatPair_sin_K hα).ring hK := by
  have := finite_dicyclicQ hm
  have hle : dicyclicQ m ≤ Subgroup.closure {ωD m, kD} :=
    dicyclicQ_le_of_mem hm (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hle' : Subgroup.closure {ωD m, kD} ≤ dicyclicQ m := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    exacts [ωD_mem hm, kD_mem m]
  refine forall_mem_ring_of_closure _ hK ?_
    (fun y hy => normSq_eq_one_of_mem (A := dicyclicQ m) (hle' hy)) x (hle hx)
  rintro y (rfl | rfl)
  · have h2 := val_ωD_zpow_eq m 1
    rw [zpow_one] at h2
    rw [h2]
    refine mul_mem ?_ (add_mem (IsQuatPair.ofReal_mem _ hK h1) (IsQuatPair.left_mem _ hK))
    exact IsQuatPair.ofReal_mem _ hK (div_mem (one_mem (realField K)) (ofNat_mem _ 2))
  · exact IsQuatPair.right_mem _ hK

end SymplecticReflectionGroup
