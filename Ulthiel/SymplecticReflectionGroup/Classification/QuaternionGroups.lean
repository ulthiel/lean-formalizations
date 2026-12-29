/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankOne

/-!
# Cohen's groups `T`, `O`, `I`

Cohen's list of the finite subgroups of `ℍˣ` [Coh80, Example 1.1] consists of `C_m`, `D_m` and

* `T = ⟨D₂, ω⟩`, `ω = (-1 + i + j + k)/2`, of order `24`,
* `O = ⟨T, (i - 1)/√2⟩` of order `48`,
* `I = ⟨D₂, (ρ + σ i - j)/2⟩` of order `120`, `ρ = 2 cos(π/5)`, `σ = 2 cos(3π/5)`.

By `SymplecticReflectionGroup.finite_subgroup_quaternion` and
`SymplecticReflectionGroup.conj_of_card_eq`, a finite subgroup of `ℍˣ` not conjugate to some `C_m`
or `D_m` has order `24`, `48` or `120` and is determined up to conjugacy by its order. So it
suffices to show that `T`, `O`, `I` are finite of these orders and not conjugate to some `C_m` or
`D_m`.

* *Not conjugate to `C_m` or `D_m`.* All squares of elements of `C_m` and `D_m` are complex
  numbers, so they commute. Each of `T`, `O`, `I` contains two elements whose squares do not
  commute.
* *`T`.* Its generators are Hurwitz quaternions: their coordinates are all in `ℤ` or all in
  `ℤ + 1/2`. These form a ring, and only `24` of them have norm `1`. So `|T| ≤ 24`.
* *`O`.* Conjugation by `η = (i - 1)/√2` maps `T` to itself and `η² ∈ T`, so `O = T ∪ T η` and
  `|O| ≤ 48`. Since `η` is not a Hurwitz quaternion, `T ≠ O`, so `|O| > 24`.
* *`I`.* Conjugation by the generators permutes the twelve vertices of an icosahedron among the
  pure quaternions; only `±1` commute with all of them, so `I` is finite. The generator
  `(ρ + σ i - j)/2` has order `10`, so `5` divides `|I|`.

Used for the classification of the finite subgroups of `ℍˣ`
(`SymplecticReflectionGroup.cohen_finite_subgroup`), which gives the groups of rank one and the
parameters `K` of the imprimitive groups. The verification is our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Quaternion

namespace SymplecticReflectionGroup

/-! ### Squares in `C_m` and `D_m` -/

section Squares

theorem exists_sq_eq_coe {m : ℕ} {z : ℍˣ} (hz : z ∈ cyclicQ m ∨ z ∈ dicyclicQ m) :
    ∃ w : ℂ, ((z ^ 2 : ℍˣ) : ℍ) = w := by
  rw [Units.val_pow_eq_pow_val, pow_two]
  rcases hz with ⟨c, -, hc⟩ | ⟨c, -, hc | hc⟩
  · exact ⟨c * c, by rw [hc, coeComplex_mul]⟩
  · exact ⟨c * c, by rw [hc, coeComplex_mul]⟩
  · refine ⟨-(c * starRingEnd ℂ c), ?_⟩
    rw [hc, show (c : ℍ) * qk * ((c : ℍ) * qk) = c * (qk * c) * qk by noncomm_ring, qk_mul_coe,
      show (c : ℍ) * ((starRingEnd ℂ c : ℂ) * qk) * qk = c * (starRingEnd ℂ c : ℂ) * (qk * qk) by
        noncomm_ring, qk_mul_qk, ← coeComplex_mul]
    ext <;> simp

/-- In a group conjugate to some `C_m` or `D_m`, all squares commute. -/
theorem sq_comm_of_conj {K : Subgroup ℍˣ} {r : ℍˣ} {m : ℕ}
    (h : K.map (MulAut.conj r).toMonoidHom = cyclicQ m ∨
      K.map (MulAut.conj r).toMonoidHom = dicyclicQ m)
    {x y : ℍˣ} (hx : x ∈ K) (hy : y ∈ K) : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by
  have hmem : ∀ z ∈ K, r * z * r⁻¹ ∈ cyclicQ m ∨ r * z * r⁻¹ ∈ dicyclicQ m := by
    intro z hz
    have hz' : r * z * r⁻¹ ∈ K.map (MulAut.conj r).toMonoidHom :=
      ⟨z, hz, by simp [MulAut.conj_apply]⟩
    rcases h with h | h <;> rw [h] at hz'
    · exact Or.inl hz'
    · exact Or.inr hz'
  obtain ⟨a, ha⟩ := exists_sq_eq_coe (hmem x hx)
  obtain ⟨b, hb⟩ := exists_sq_eq_coe (hmem y hy)
  have hc : (r * x * r⁻¹) ^ 2 * (r * y * r⁻¹) ^ 2 = (r * y * r⁻¹) ^ 2 * (r * x * r⁻¹) ^ 2 :=
    Units.ext (by rw [Units.val_mul, Units.val_mul, ha, hb, coe_mul_comm])
  have hconj : ∀ z : ℍˣ, (r * z * r⁻¹) ^ 2 = r * z ^ 2 * r⁻¹ := fun z => by
    simp [pow_two, mul_assoc]
  rw [hconj, hconj] at hc
  have := congrArg (fun w => r⁻¹ * w * r) hc
  simpa [mul_assoc] using this

end Squares

/-! ### Roots of unity of order `4` -/

theorem eq_of_pow_four {c : ℂ} (h : c ^ (2 * 2) = 1) :
    c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h0 : (c - 1) * (c + 1) * (c - Complex.I) * (c + Complex.I) = 0 := by
    linear_combination h + (1 - c ^ 2) * Complex.I_sq
  rcases mul_eq_zero.mp h0 with h0 | h0
  · rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h0))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h0)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h0)))

/-! ### Hurwitz quaternions -/

section Hurwitz

/-- A *Hurwitz quaternion*: its coordinates are all in `ℤ` or all in `ℤ + 1/2`. -/
def IsHurwitz (q : ℍ) : Prop :=
  ∃ e a b c d : ℤ, q = ⟨((2 * a + e : ℤ) : ℝ) / 2, ((2 * b + e : ℤ) : ℝ) / 2,
    ((2 * c + e : ℤ) : ℝ) / 2, ((2 * d + e : ℤ) : ℝ) / 2⟩

theorem IsHurwitz.mul {p q : ℍ} (hp : IsHurwitz p) (hq : IsHurwitz q) : IsHurwitz (p * q) := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hp
  obtain ⟨e', a', b', c', d', rfl⟩ := hq
  refine ⟨e' * (a + b + c + d) + e * (a' + b' + c' + d') + e * e',
    (a * a' - b * b' - c * c' - d * d') - e' * (b + c + d) - e * (b' + c' + d') - e * e',
    (a * b' + b * a' + c * d' - d * c') - e' * d - e * c',
    (a * c' - b * d' + c * a' + d * b') - e' * b - e * d',
    (a * d' + b * c' - c * b' + d * a') - e' * c - e * b', ?_⟩
  ext <;> simp <;> ring

theorem IsHurwitz.star {q : ℍ} (hq : IsHurwitz q) : IsHurwitz (star q) := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hq
  refine ⟨e, a, -b - e, -c - e, -d - e, ?_⟩
  ext <;> simp <;> ring

theorem isHurwitz_one : IsHurwitz 1 := ⟨0, 1, 0, 0, 0, by ext <;> simp⟩

/-- The Hurwitz quaternions of norm `1`. -/
def hurwitzUnits : Subgroup ℍˣ where
  carrier := {q | IsHurwitz q ∧ ‖(q : ℍ)‖ = 1}
  mul_mem' := by
    rintro p q ⟨hp, hp1⟩ ⟨hq, hq1⟩
    exact ⟨by rw [Units.val_mul]; exact hp.mul hq, by rw [Units.val_mul, norm_mul, hp1, hq1, one_mul]⟩
  one_mem' := ⟨isHurwitz_one, by simp⟩
  inv_mem' := by
    rintro q ⟨hq, hq1⟩
    have hinv : ((q⁻¹ : ℍˣ) : ℍ) = star (q : ℍ) := by
      rw [Units.val_inv_eq_inv_val, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq1]
      simp
    refine ⟨by rw [hinv]; exact hq.star, by rw [hinv, Quaternion.norm_star, hq1]⟩

/-- The twice coordinates of the Hurwitz units. -/
def hurwitzList : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1), (1, -1, 1, -1),
    (1, -1, -1, 1), (1, -1, -1, -1), (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1),
    (-1, 1, -1, -1), (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1),
    (2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
    (0, 0, 0, 2), (0, 0, 0, -2)}

theorem card_hurwitzList : hurwitzList.card = 24 := by decide

private theorem sq_le_one {A : ℤ} (h : A * A ≤ 1) : A = -1 ∨ A = 0 ∨ A = 1 := by
  have h1 : A ≤ 1 := by nlinarith
  have h2 : -1 ≤ A := by nlinarith
  omega

theorem mem_hurwitzList {A B C D e : ℤ} (hA : A % 2 = e % 2) (hB : B % 2 = e % 2)
    (hC : C % 2 = e % 2) (hD : D % 2 = e % 2) (h : A * A + B * B + C * C + D * D = 4) :
    (A, B, C, D) ∈ hurwitzList := by
  rcases Int.emod_two_eq_zero_or_one e with he | he <;> rw [he] at hA hB hC hD
  · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, C = 2 * c := ⟨C / 2, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, D = 2 * d := ⟨D / 2, by omega⟩
    have h' : a * a + b * b + c * c + d * d = 1 := by linarith
    have nn := mul_self_nonneg a; have nb := mul_self_nonneg b
    have nc := mul_self_nonneg c; have nd := mul_self_nonneg d
    have ha := sq_le_one (A := a) (by linarith)
    have hb := sq_le_one (A := b) (by linarith)
    have hc := sq_le_one (A := c) (by linarith)
    have hd := sq_le_one (A := d) (by linarith)
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      first | decide | (norm_num at h')
  · have one_le : ∀ X : ℤ, X % 2 = 1 → 1 ≤ X * X := fun X hX => by
      rcases (show 1 ≤ X ∨ X ≤ -1 by omega) with h0 | h0 <;> nlinarith
    have hA1 := one_le A hA; have hB1 := one_le B hB
    have hC1 := one_le C hC; have hD1 := one_le D hD
    have pm : ∀ X : ℤ, X % 2 = 1 → X * X ≤ 1 → X = -1 ∨ X = 1 := fun X hX h => by
      rcases sq_le_one h with h | h | h <;> omega
    rcases pm A hA (by linarith) with rfl | rfl <;> rcases pm B hB (by linarith) with rfl | rfl <;>
      rcases pm C hC (by linarith) with rfl | rfl <;> rcases pm D hD (by linarith) with rfl | rfl <;>
      decide

/-- The twice coordinates of a Hurwitz unit. -/
noncomputable def twice (q : ℍ) : ℤ × ℤ × ℤ × ℤ := (⌊2 * q.re⌋, ⌊2 * q.imI⌋, ⌊2 * q.imJ⌋, ⌊2 * q.imK⌋)

theorem twice_mem {q : ℍ} (hq : IsHurwitz q) (hq1 : ‖q‖ = 1) : twice q ∈ hurwitzList := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hq
  have hn : Quaternion.normSq (⟨((2 * a + e : ℤ) : ℝ) / 2, ((2 * b + e : ℤ) : ℝ) / 2,
      ((2 * c + e : ℤ) : ℝ) / 2, ((2 * d + e : ℤ) : ℝ) / 2⟩ : ℍ) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
  rw [Quaternion.normSq_def'] at hn
  simp only at hn
  have h4 : (2 * a + e) * (2 * a + e) + (2 * b + e) * (2 * b + e) + (2 * c + e) * (2 * c + e) +
      (2 * d + e) * (2 * d + e) = 4 := by
    have : (((2 * a + e) * (2 * a + e) + (2 * b + e) * (2 * b + e) + (2 * c + e) * (2 * c + e) +
      (2 * d + e) * (2 * d + e) : ℤ) : ℝ) = 4 := by push_cast at hn ⊢; linarith
    exact_mod_cast this
  have hf : ∀ x : ℤ, ⌊2 * ((x : ℝ) / 2)⌋ = x := fun x => by
    rw [mul_div_cancel₀ _ two_ne_zero, Int.floor_intCast]
  simp only [twice, hf]
  exact mem_hurwitzList (e := e) (by omega) (by omega) (by omega) (by omega) h4

theorem twice_injective {p q : ℍ} (hp : IsHurwitz p) (hq : IsHurwitz q)
    (h : twice p = twice q) : p = q := by
  obtain ⟨e, a, b, c, d, rfl⟩ := hp
  obtain ⟨e', a', b', c', d', rfl⟩ := hq
  have hf : ∀ x : ℤ, ⌊2 * ((x : ℝ) / 2)⌋ = x := fun x => by
    rw [mul_div_cancel₀ _ two_ne_zero, Int.floor_intCast]
  simp only [twice, hf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext <;> simp [h1, h2, h3, h4]

/-- There are at most `24` Hurwitz units. -/
theorem card_hurwitzUnits_le : Nat.card hurwitzUnits ≤ 24 := by
  let φ : hurwitzUnits → hurwitzList := fun q => ⟨twice (q : ℍˣ), twice_mem q.2.1 q.2.2⟩
  have hinj : Function.Injective φ := fun p q h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (Units.ext (twice_injective p.2.1 q.2.1 this))
  calc Nat.card hurwitzUnits ≤ Nat.card hurwitzList := Nat.card_le_card_of_injective φ hinj
    _ = 24 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_hurwitzList]

theorem finite_hurwitzUnits : Finite hurwitzUnits :=
  Finite.of_injective (fun q : hurwitzUnits => (⟨twice (q : ℍˣ), twice_mem q.2.1 q.2.2⟩ :
    hurwitzList)) (fun p q h => Subtype.ext (Units.ext
      (twice_injective p.2.1 q.2.1 (congrArg Subtype.val h))))

end Hurwitz

/-! ### Cohen's group `T` -/

section GroupT

theorem ne_zero_of_norm {q : ℍ} (hq : ‖q‖ = 1) : q ≠ 0 := fun h => by
  rw [h, norm_zero] at hq; exact zero_ne_one hq

theorem norm_eq_one_of_normSq {q : ℍ} (hq : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg q]

theorem isHurwitz_int {q : ℍ} (h : ∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) : IsHurwitz q := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  exact ⟨0, a, b, c, d, by ext <;> simp⟩

/-- The quaternion `ω = (-1 + i + j + k)/2`. -/
noncomputable def qω : ℍ := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

theorem norm_qω : ‖qω‖ = 1 :=
  norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; simp [qω]; norm_num)

/-- `ω` as a unit. -/
noncomputable def ωu : ℍˣ := Units.mk0 qω (ne_zero_of_norm norm_qω)

/-- Cohen's group `T = ⟨D₂, ω⟩` [Coh80, Example 1.1]. -/
noncomputable def cohenT : Subgroup ℍˣ := Subgroup.closure ((dicyclicQ 2 : Set ℍˣ) ∪ {ωu})

theorem dicyclicQ_two_le_hurwitzUnits : dicyclicQ 2 ≤ hurwitzUnits := by
  rintro x ⟨c, hc, hx | hx⟩ <;> rw [show ((x : ℍˣ) : ℍ) = (x : ℍ) from rfl] at hx
  all_goals
    refine ⟨?_, ?_⟩
  · rw [hx]
    rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · exact isHurwitz_int ⟨1, 0, 0, 0, by ext <;> simp⟩
    · exact isHurwitz_int ⟨-1, 0, 0, 0, by ext <;> simp⟩
    · exact isHurwitz_int ⟨0, 1, 0, 0, by ext <;> simp⟩
    · exact isHurwitz_int ⟨0, -1, 0, 0, by ext <;> simp⟩
  · rw [hx, norm_coeC]
    exact ComplexReflectionGroup.norm_eq_one_of_pow (by norm_num) hc
  · rw [hx]
    rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · exact isHurwitz_int ⟨0, 0, 0, 1, by ext <;> simp [qk]⟩
    · exact isHurwitz_int ⟨0, 0, 0, -1, by ext <;> simp [qk]⟩
    · exact isHurwitz_int ⟨0, 0, -1, 0, by ext <;> simp [qk]⟩
    · exact isHurwitz_int ⟨0, 0, 1, 0, by ext <;> simp [qk]⟩
  · rw [hx, norm_mul, norm_coeC, ComplexReflectionGroup.norm_eq_one_of_pow (by norm_num) hc,
      one_mul]
    exact norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; simp [qk])

theorem ωu_mem_hurwitzUnits : ωu ∈ hurwitzUnits :=
  ⟨⟨1, -1, 0, 0, 0, by ext <;> simp [ωu, qω]⟩, norm_qω⟩

theorem cohenT_le_hurwitzUnits : cohenT ≤ hurwitzUnits := by
  rw [cohenT, Subgroup.closure_le]
  rintro x (hx | hx)
  · exact dicyclicQ_two_le_hurwitzUnits hx
  · rw [Set.mem_singleton_iff.mp hx]; exact ωu_mem_hurwitzUnits

instance finite_cohenT : Finite cohenT := by
  have := finite_hurwitzUnits
  exact Finite.of_injective _ (Subgroup.inclusion_injective cohenT_le_hurwitzUnits)

theorem card_cohenT_le : Nat.card cohenT ≤ 24 := by
  have := finite_hurwitzUnits
  exact (Subgroup.card_le_of_le cohenT_le_hurwitzUnits).trans card_hurwitzUnits_le

/-- The unit `i`. -/
noncomputable def iu : ℍˣ := Units.mk0 ((Complex.I : ℂ) : ℍ) (by
  intro h; have := congrArg (fun q : ℍ => q.imI) h; simp at this)

theorem iu_mem_dicyclicQ : iu ∈ dicyclicQ 2 :=
  ⟨Complex.I, by norm_num [pow_mul, Complex.I_sq], Or.inl rfl⟩

theorem ωu_mem_cohenT : ωu ∈ cohenT := Subgroup.subset_closure (Or.inr rfl)

theorem iu_mem_cohenT : iu ∈ cohenT := Subgroup.subset_closure (Or.inl iu_mem_dicyclicQ)

/-- Two elements of `T` whose squares do not commute. -/
theorem cohenT_sq_ne : ωu ^ 2 * (iu * ωu * iu⁻¹) ^ 2 ≠ (iu * ωu * iu⁻¹) ^ 2 * ωu ^ 2 := by
  intro h
  have := congrArg (fun z : ℍˣ => (z : ℍ).imJ) h
  simp [ωu, iu, qω, pow_two, Units.val_inv_eq_inv_val, ← coe_inv] at this
  norm_num at this

/-- A finite group containing two elements whose squares do not commute is not conjugate to some
`C_m` or `D_m`. -/
theorem not_conj_of_sq_ne {K : Subgroup ℍˣ} {x y : ℍˣ} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ^ 2 * y ^ 2 ≠ y ^ 2 * x ^ 2) (r : ℍˣ) (m : ℕ) :
    K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m :=
  ⟨fun h => hxy (sq_comm_of_conj (Or.inl h) hx hy),
    fun h => hxy (sq_comm_of_conj (Or.inr h) hx hy)⟩

theorem cohenT_not_conj (r : ℍˣ) (m : ℕ) :
    cohenT.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      cohenT.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m :=
  not_conj_of_sq_ne ωu_mem_cohenT (cohenT.mul_mem (cohenT.mul_mem iu_mem_cohenT ωu_mem_cohenT)
    (cohenT.inv_mem iu_mem_cohenT)) cohenT_sq_ne r m

/-- The order of a finite subgroup of `ℍˣ` not conjugate to some `C_m` or `D_m`. -/
theorem card_of_not_conj {K : Subgroup ℍˣ} [Finite K]
    (hK : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m) :
    Nat.card K = 24 ∨ Nat.card K = 48 ∨ Nat.card K = 120 := by
  rcases finite_subgroup_quaternion K with ⟨r, h⟩ | ⟨r, m, -, h⟩ | h
  · exact absurd h (hK r _).1
  · exact absurd h (hK r m).2
  · exact h

/-- **`|T| = 24`** [Coh80, Example 1.1]. -/
theorem card_cohenT : Nat.card cohenT = 24 := by
  have := card_cohenT_le
  rcases card_of_not_conj cohenT_not_conj with h | h | h <;> omega

end GroupT

/-! ### Cohen's group `O` -/

section GroupO

/-- The real number `1/√2`. -/
noncomputable def s2 : ℝ := (√2)⁻¹

theorem s2_sq : s2 * s2 = 1 / 2 := by
  rw [s2, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The complex number `η = (i - 1)/√2`. -/
noncomputable def ηc : ℂ := ⟨-s2, s2⟩

theorem ηc_mul_conj : ηc * starRingEnd ℂ ηc = 1 := by
  apply Complex.ext <;> simp [ηc]; nlinarith [s2_sq]

theorem ηc_sq : ηc * ηc = -Complex.I := by
  apply Complex.ext <;> simp [ηc]; nlinarith [s2_sq]

theorem ηc_ne_zero : ηc ≠ 0 := fun h => by
  have := ηc_mul_conj; rw [h, zero_mul] at this; exact zero_ne_one this

theorem coe_ηc_ne_zero : (ηc : ℍ) ≠ 0 := by
  intro h; apply ηc_ne_zero
  have h1 := congrArg (fun q : ℍ => q.re) h; have h2 := congrArg (fun q : ℍ => q.imI) h
  simp at h1 h2; exact Complex.ext h1 h2

theorem negI_pow : (-Complex.I) ^ (2 * 2) = 1 := by
  rw [show (-Complex.I) ^ (2 * 2) = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num

instance finite_coe_cohenT : Finite (cohenT : Set ℍˣ) := finite_cohenT

/-- `η = (i - 1)/√2` as a unit. -/
noncomputable def ηu : ℍˣ := Units.mk0 (ηc : ℍ) coe_ηc_ne_zero

theorem ηc_inv : ηc⁻¹ = starRingEnd ℂ ηc := by
  rw [inv_eq_of_mul_eq_one_right ηc_mul_conj]

theorem val_ηu_inv : ((ηu⁻¹ : ℍˣ) : ℍ) = (starRingEnd ℂ ηc : ℍ) := by
  rw [Units.val_inv_eq_inv_val]; simp only [ηu, Units.val_mk0]; rw [← coe_inv, ηc_inv]

/-- Cohen's group `O = ⟨T, (i - 1)/√2⟩` [Coh80, Example 1.1]. -/
noncomputable def cohenO : Subgroup ℍˣ := Subgroup.closure ((cohenT : Set ℍˣ) ∪ {ηu})

theorem conj_ηu_val (x : ℍˣ) :
    ((ηu * x * ηu⁻¹ : ℍˣ) : ℍ) = (ηc : ℍ) * x * (starRingEnd ℂ ηc : ℍ) := by
  rw [Units.val_mul, Units.val_mul, val_ηu_inv]; rfl

theorem dicyclicQ_two_le_cohenT : dicyclicQ 2 ≤ cohenT := fun _ hx =>
  Subgroup.subset_closure (Or.inl hx)

/-- `η ω η⁻¹ = ω² i⁻¹`. -/
theorem ηu_conj_ωu : ηu * ωu * ηu⁻¹ = ωu ^ 2 * iu⁻¹ := by
  apply Units.ext
  rw [conj_ηu_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  simp only [ωu, iu, Units.val_mk0, ← coe_inv, Complex.inv_I]
  ext <;> simp [qω, ηc, pow_two] <;> nlinarith [s2_sq]

/-- Conjugation by `η` maps the generators of `T` into `T`. -/
theorem conj_ηu_mem_cohenT {x : ℍˣ} (hx : x ∈ cohenT) : ηu * x * ηu⁻¹ ∈ cohenT := by
  have hle : cohenT ≤ cohenT.comap (MulAut.conj ηu).toMonoidHom := by
    rw [cohenT, Subgroup.closure_le]
    rintro y (⟨c, hc, hy | hy⟩ | hy)
    · -- `η c η⁻¹ = c`
      apply dicyclicQ_two_le_cohenT
      refine ⟨c, hc, Or.inl ?_⟩
      change ((ηu * y * ηu⁻¹ : ℍˣ) : ℍ) = c
      rw [conj_ηu_val, hy, coe_mul_comm, mul_assoc, ← coeComplex_mul, ηc_mul_conj,
        coeComplex_one, mul_one]
    · -- `η (c k) η⁻¹ = (-c i) k`
      apply dicyclicQ_two_le_cohenT
      refine ⟨c * -Complex.I, by rw [mul_pow, hc, one_mul, negI_pow],
        Or.inr ?_⟩
      change ((ηu * y * ηu⁻¹ : ℍˣ) : ℍ) = _
      rw [conj_ηu_val, hy, show (ηc : ℍ) * ((c : ℍ) * qk) * (starRingEnd ℂ ηc : ℍ) =
          (ηc : ℍ) * c * (qk * (starRingEnd ℂ ηc : ℍ)) by noncomm_ring, qk_mul_coe,
        Complex.conj_conj, ← mul_assoc, ← coeComplex_mul, ← coeComplex_mul,
        show ηc * c * ηc = c * (ηc * ηc) by ring, ηc_sq]
    · -- `η ω η⁻¹ = ω² i⁻¹`
      rw [Set.mem_singleton_iff.mp hy]
      change ηu * ωu * ηu⁻¹ ∈ cohenT
      rw [ηu_conj_ωu]
      exact cohenT.mul_mem (cohenT.pow_mem ωu_mem_cohenT 2) (cohenT.inv_mem iu_mem_cohenT)
  exact hle hx

theorem conj_ηu_inv_mem_cohenT {x : ℍˣ} (hx : x ∈ cohenT) : ηu⁻¹ * x * ηu ∈ cohenT := by
  let f : cohenT → cohenT := fun y => ⟨ηu * y * ηu⁻¹, conj_ηu_mem_cohenT y.2⟩
  have hf : Function.Injective f := fun y z h => by
    have := congrArg Subtype.val h
    simp only [f] at this
    exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hf) ⟨x, hx⟩
  have : ηu⁻¹ * x * ηu = y := by
    have := congrArg Subtype.val hy
    simp only [f] at this
    rw [← this]; group
  rw [this]; exact y.2

theorem ηu_sq_mem_cohenT : ηu ^ 2 ∈ cohenT := by
  apply dicyclicQ_two_le_cohenT
  refine ⟨-Complex.I, negI_pow, Or.inl ?_⟩
  rw [Units.val_pow_eq_pow_val, pow_two]
  simp only [ηu, Units.val_mk0]
  rw [← coeComplex_mul, ηc_sq]

/-- `T ∪ T η`, a subgroup since `η` normalizes `T` and `η² ∈ T`. -/
noncomputable def cohenO' : Subgroup ℍˣ where
  carrier := {q | q ∈ cohenT ∨ q * ηu⁻¹ ∈ cohenT}
  mul_mem' := by
    have hη2 : ηu * ηu ∈ cohenT := by rw [← pow_two]; exact ηu_sq_mem_cohenT
    rintro p q (hp | hp) (hq | hq)
    · exact Or.inl (cohenT.mul_mem hp hq)
    · exact Or.inr (by rw [mul_assoc]; exact cohenT.mul_mem hp hq)
    · refine Or.inr ?_
      have := cohenT.mul_mem hp (conj_ηu_mem_cohenT hq)
      convert this using 1; group
    · refine Or.inl ?_
      have := cohenT.mul_mem (cohenT.mul_mem hp (conj_ηu_mem_cohenT hq)) hη2
      convert this using 1; group
  one_mem' := Or.inl cohenT.one_mem
  inv_mem' := by
    rintro q (hq | hq)
    · exact Or.inl (cohenT.inv_mem hq)
    · refine Or.inr ?_
      have h2 : (ηu * ηu)⁻¹ ∈ cohenT := cohenT.inv_mem (by rw [← pow_two]; exact ηu_sq_mem_cohenT)
      have := cohenT.mul_mem (conj_ηu_inv_mem_cohenT (cohenT.inv_mem hq)) h2
      convert this using 1; group

theorem cohenO_le : cohenO ≤ cohenO' := by
  rw [cohenO, Subgroup.closure_le]
  rintro x (hx | hx)
  · exact Or.inl hx
  · rw [Set.mem_singleton_iff.mp hx]
    exact Or.inr (by rw [mul_inv_cancel]; exact cohenT.one_mem)

theorem coe_cohenO' : (cohenO' : Set ℍˣ) = (cohenT : Set ℍˣ) ∪ (· * ηu) '' (cohenT : Set ℍˣ) := by
  ext q
  constructor
  · rintro (hq | hq)
    · exact Or.inl hq
    · exact Or.inr ⟨q * ηu⁻¹, hq, by group⟩
  · rintro (hq | ⟨t, ht, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr (by rw [mul_inv_cancel_right]; exact ht)

instance finite_cohenO' : Finite cohenO' := by
  have h : ((cohenO' : Set ℍˣ)).Finite := by
    rw [coe_cohenO']
    exact (Set.toFinite _).union ((Set.toFinite _).image _)
  exact h.to_subtype

instance finite_cohenO : Finite cohenO :=
  Finite.of_injective _ (Subgroup.inclusion_injective cohenO_le)

theorem card_cohenO_le : Nat.card cohenO ≤ 48 := by
  refine (Subgroup.card_le_of_le cohenO_le).trans ?_
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, coe_cohenO']
  calc ((cohenT : Set ℍˣ) ∪ (· * ηu) '' (cohenT : Set ℍˣ)).ncard
      ≤ (cohenT : Set ℍˣ).ncard + ((· * ηu) '' (cohenT : Set ℍˣ)).ncard := Set.ncard_union_le _ _
    _ ≤ (cohenT : Set ℍˣ).ncard + (cohenT : Set ℍˣ).ncard :=
        Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
    _ ≤ 48 := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, card_cohenT]

theorem ηu_not_mem_cohenT : ηu ∉ cohenT := by
  intro h
  obtain ⟨e, a, b, c, d, hq⟩ := (cohenT_le_hurwitzUnits h).1
  have h1 := congrArg (fun q : ℍ => q.re) hq
  simp [ηu, ηc] at h1
  have hirr : Irrational s2 := irrational_sqrt_two.inv
  apply hirr.ne_rat (-(2 * a + e : ℤ) / 2 : ℚ)
  push_cast
  linarith

theorem cohenT_lt_cohenO : cohenT < cohenO := by
  refine lt_of_le_of_ne (fun x hx => Subgroup.subset_closure (Or.inl hx)) fun h => ?_
  apply ηu_not_mem_cohenT
  rw [h]
  exact Subgroup.subset_closure (Or.inr rfl)

/-- **`|O| = 48`** [Coh80, Example 1.1]. -/
theorem card_cohenO : Nat.card cohenO = 48 := by
  have h1 := card_cohenO_le
  have h2 := Subgroup.card_lt_of_lt cohenT_lt_cohenO
  rw [card_cohenT] at h2
  have hnc : ∀ (r : ℍˣ) (m : ℕ), cohenO.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      cohenO.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m := fun r m => by
    have hle := cohenT_lt_cohenO.le
    exact not_conj_of_sq_ne (hle ωu_mem_cohenT) (hle (cohenT.mul_mem (cohenT.mul_mem
      iu_mem_cohenT ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT))) cohenT_sq_ne r m
  rcases card_of_not_conj hnc with h | h | h <;> omega

end GroupO

/-! ### Finiteness from a permuted set of pure quaternions -/

section ConjStab

/-- The unit quaternions whose conjugation maps `X` into itself. -/
def conjStab (X : Set ℍ) [Finite X] : Subgroup ℍˣ where
  carrier := {g | ‖(g : ℍ)‖ = 1 ∧ ∀ x ∈ X, (g : ℍ) * x * (g : ℍ)⁻¹ ∈ X}
  mul_mem' := by
    rintro g h ⟨hg1, hg⟩ ⟨hh1, hh⟩
    refine ⟨by rw [Units.val_mul, norm_mul, hg1, hh1, one_mul], fun x hx => ?_⟩
    have := hg _ (hh x hx)
    rw [Units.val_mul, mul_inv_rev]
    convert this using 1; noncomm_ring
  one_mem' := ⟨by simp, fun x hx => by simpa using hx⟩
  inv_mem' := by
    rintro g ⟨hg1, hg⟩
    refine ⟨by rw [Units.val_inv_eq_inv_val, norm_inv, hg1, inv_one], fun x hx => ?_⟩
    have hg0 : (g : ℍ) ≠ 0 := g.ne_zero
    let f : X → X := fun y => ⟨(g : ℍ) * y * (g : ℍ)⁻¹, hg y y.2⟩
    have hf : Function.Injective f := fun y z h => by
      have := congrArg Subtype.val h
      simp only [f] at this
      exact Subtype.ext (mul_left_cancel₀ hg0 (mul_right_cancel₀ (inv_ne_zero hg0) this))
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hf) ⟨x, hx⟩
    have hyx : (g : ℍ) * y * (g : ℍ)⁻¹ = x := congrArg Subtype.val hy
    rw [Units.val_inv_eq_inv_val, inv_inv, ← hyx,
      show (g : ℍ)⁻¹ * ((g : ℍ) * y * (g : ℍ)⁻¹) * g = ((g : ℍ)⁻¹ * g) * y * ((g : ℍ)⁻¹ * g) by
        noncomm_ring, inv_mul_cancel₀ hg0, one_mul, mul_one]
    exact y.2

/-- If only real quaternions commute with all elements of `X`, then `conjStab X` is finite. -/
theorem finite_conjStab (X : Set ℍ) [Finite X]
    (hX : ∀ q : ℍ, (∀ x ∈ X, q * x = x * q) → ∃ r : ℝ, q = r) : Finite (conjStab X) := by
  suffices h : (conjStab X : Set ℍˣ).Finite from h.to_subtype
  let piece : (X → X) → Set ℍˣ := fun f =>
    {g | g ∈ conjStab X ∧ ∀ x : X, (g : ℍ) * x * (g : ℍ)⁻¹ = f x}
  have hcover : (conjStab X : Set ℍˣ) ⊆ ⋃ f, piece f := by
    intro g hg
    exact Set.mem_iUnion.mpr ⟨fun x => ⟨(g : ℍ) * x * (g : ℍ)⁻¹, hg.2 x x.2⟩, hg, fun x => rfl⟩
  refine Set.Finite.subset (Set.finite_iUnion fun f => ?_) hcover
  by_cases hne : (piece f).Nonempty
  · obtain ⟨g₀, hg₀, hg₀f⟩ := hne
    refine Set.Finite.subset (Set.toFinite {g₀, -g₀}) fun g ⟨hg, hgf⟩ => ?_
    have h0 : (g₀ : ℍ) ≠ 0 := g₀.ne_zero
    have hc : ∀ x ∈ X, ((g₀ : ℍ)⁻¹ * g) * x = x * ((g₀ : ℍ)⁻¹ * g) := fun x hx => by
      have h := (hgf ⟨x, hx⟩).trans (hg₀f ⟨x, hx⟩).symm
      have h' := congrArg (fun y => (g₀ : ℍ)⁻¹ * y * (g : ℍ)) h
      simp only at h'
      rw [show (g₀ : ℍ)⁻¹ * ((g : ℍ) * x * (g : ℍ)⁻¹) * g =
          (g₀ : ℍ)⁻¹ * g * x * ((g : ℍ)⁻¹ * g) by noncomm_ring, inv_mul_cancel₀ g.ne_zero,
        mul_one, show (g₀ : ℍ)⁻¹ * ((g₀ : ℍ) * x * (g₀ : ℍ)⁻¹) * g =
          ((g₀ : ℍ)⁻¹ * g₀) * x * ((g₀ : ℍ)⁻¹ * g) by noncomm_ring, inv_mul_cancel₀ h0,
        one_mul] at h'
      exact h'
    obtain ⟨r, hr⟩ := hX _ hc
    have hr1 : ‖(r : ℍ)‖ = 1 := by
      rw [← hr, norm_mul, norm_inv, hg₀.1, hg.1, inv_one, one_mul]
    rw [Quaternion.norm_coe, Real.norm_eq_abs] at hr1
    have hg : (g : ℍ) = g₀ * r := by rw [← hr, mul_inv_cancel_left₀ h0]
    rcases abs_eq (zero_le_one) |>.mp hr1 with h1 | h1
    · exact Or.inl (Units.ext (by rw [hg, h1]; simp))
    · exact Or.inr (Set.mem_singleton_iff.mpr (Units.ext (by rw [hg, h1]; simp)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

end ConjStab

/-! ### Cohen's group `I` -/

section GroupI

/-- The golden ratio `ρ = 2 cos(π/5) = (1 + √5)/2`. -/
noncomputable def gr : ℝ := (1 + √5) / 2

theorem gr_sq : gr ^ 2 = gr + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [gr]; nlinarith

theorem gr_pos : 0 < gr := by rw [gr]; positivity

/-- The twelve vertices `(0, ±1, ±ρ)` (cyclically permuted) of an icosahedron, as pure
quaternions. -/
noncomputable def vtx : Fin 12 → ℍ :=
  ![⟨0, 1, gr, 0⟩, ⟨0, 0, 1, gr⟩, ⟨0, gr, 0, 1⟩, ⟨0, 1, -gr, 0⟩, ⟨0, 0, 1, -gr⟩, ⟨0, -gr, 0, 1⟩,
    ⟨0, -1, gr, 0⟩, ⟨0, 0, -1, gr⟩, ⟨0, gr, 0, -1⟩, ⟨0, -1, -gr, 0⟩, ⟨0, 0, -1, -gr⟩,
    ⟨0, -gr, 0, -1⟩]

instance finite_range_vtx : Finite (Set.range vtx) := Set.finite_range vtx

/-- Only real quaternions commute with all vertices. -/
theorem real_of_comm_vtx (q : ℍ) (h : ∀ x ∈ Set.range vtx, q * x = x * q) :
    ∃ r : ℝ, q = r := by
  have h0 := h _ ⟨0, rfl⟩
  have h6 := h _ ⟨6, rfl⟩
  have h1 := h _ ⟨1, rfl⟩
  simp only [vtx, Matrix.cons_val] at h0 h6 h1
  have e0 := congrArg (fun q : ℍ => q.imK) h0
  have e6 := congrArg (fun q : ℍ => q.imK) h6
  have f0 := congrArg (fun q : ℍ => q.imI) h0
  have g1 := congrArg (fun q : ℍ => q.imI) h1
  simp at e0 e6 f0 g1
  have hb : q.imI = 0 := by
    have : q.imI * gr = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h gr_pos.ne'
  have hc : q.imJ = 0 := by linarith
  have hd : q.imK = 0 := by
    have : q.imK * gr = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h gr_pos.ne'
  exact ⟨q.re, by ext <;> simp [hb, hc, hd]⟩

/-- The generator `(ρ + σ i - j)/2` of Cohen's `I`, with `σ = 2 cos(3π/5) = 1 - ρ`. -/
noncomputable def qσ : ℍ := ⟨gr / 2, (1 - gr) / 2, -1 / 2, 0⟩

theorem normSq_qσ : Quaternion.normSq qσ = 1 := by
  rw [Quaternion.normSq_def']; simp [qσ]; nlinarith [gr_sq]

/-- `(ρ + σ i - j)/2` as a unit. -/
noncomputable def σu : ℍˣ := Units.mk0 qσ (ne_zero_of_norm (norm_eq_one_of_normSq normSq_qσ))

/-- Cohen's group `I = ⟨D₂, (ρ + σ i - j)/2⟩` [Coh80, Example 1.1]. -/
noncomputable def cohenI : Subgroup ℍˣ := Subgroup.closure ((dicyclicQ 2 : Set ℍˣ) ∪ {σu})

theorem inv_eq_star_of_normSq {q : ℍ} (hq : Quaternion.normSq q = 1) : q⁻¹ = star q := by
  rw [Quaternion.inv_def, hq]; simp

/-- Conjugation of a vertex by a unit quaternion `g` with `g vtx n g⁻¹ = vtx (π n)`. -/
theorem conj_mem_range {g : ℍ} (hg : Quaternion.normSq g = 1) (π : Fin 12 → Fin 12)
    (h : ∀ n, g * vtx n * star g = vtx (π n)) : ∀ x ∈ Set.range vtx, g * x * g⁻¹ ∈ Set.range vtx := by
  rintro _ ⟨n, rfl⟩
  exact ⟨π n, by rw [inv_eq_star_of_normSq hg, h]⟩

theorem gr_cube : gr ^ 3 = 2 * gr + 1 := by
  have := gr_sq; nlinarith

theorem gr_four : gr ^ 4 = 3 * gr + 2 := by
  have := gr_sq; nlinarith

theorem σ_conj_vtx (n : Fin 12) :
    qσ * vtx n * star qσ = vtx (![0, 6, 1, 7, 8, 11, 4, 5, 2, 9, 3, 10] n) := by
  have h2 := gr_sq; have h3 := gr_cube
  fin_cases n <;>
    ext <;> simp [qσ, vtx] <;> ring_nf <;> nlinarith [h2, h3]

theorem i_conj_vtx (n : Fin 12) :
    (⟨0, 1, 0, 0⟩ : ℍ) * vtx n * star (⟨0, 1, 0, 0⟩ : ℍ) =
      vtx (![3, 10, 8, 0, 7, 11, 9, 4, 2, 6, 1, 5] n) := by
  fin_cases n <;> ext <;> simp [vtx]

theorem j_conj_vtx (n : Fin 12) :
    (⟨0, 0, 1, 0⟩ : ℍ) * vtx n * star (⟨0, 0, 1, 0⟩ : ℍ) =
      vtx (![6, 4, 11, 9, 1, 8, 0, 10, 5, 3, 7, 2] n) := by
  fin_cases n <;> ext <;> simp [vtx]

theorem k_conj_vtx (n : Fin 12) :
    (⟨0, 0, 0, 1⟩ : ℍ) * vtx n * star (⟨0, 0, 0, 1⟩ : ℍ) =
      vtx (![9, 7, 5, 6, 10, 2, 3, 1, 11, 0, 4, 8] n) := by
  fin_cases n <;> ext <;> simp [vtx]

theorem mem_conjStab_of {g : ℍˣ} {e : ℍ} (he : Quaternion.normSq e = 1) (π : Fin 12 → Fin 12)
    (h : ∀ n, e * vtx n * star e = vtx (π n)) (hg : (g : ℍ) = e ∨ (g : ℍ) = -e) :
    g ∈ conjStab (Set.range vtx) := by
  have he1 := norm_eq_one_of_normSq he
  have hc := conj_mem_range he π h
  rcases hg with hg | hg
  · exact ⟨by rw [hg, he1], fun x hx => by rw [hg]; exact hc x hx⟩
  · refine ⟨by rw [hg, norm_neg, he1], fun x hx => ?_⟩
    rw [hg, inv_neg, neg_mul, mul_neg, neg_mul, neg_neg]
    exact hc x hx

theorem cohenI_le_conjStab : cohenI ≤ conjStab (Set.range vtx) := by
  have h1 : Quaternion.normSq (1 : ℍ) = 1 := by simp
  have hi : Quaternion.normSq (⟨0, 1, 0, 0⟩ : ℍ) = 1 := by rw [Quaternion.normSq_def']; simp
  have hj : Quaternion.normSq (⟨0, 0, 1, 0⟩ : ℍ) = 1 := by rw [Quaternion.normSq_def']; simp
  have hk : Quaternion.normSq (⟨0, 0, 0, 1⟩ : ℍ) = 1 := by rw [Quaternion.normSq_def']; simp
  have hid : ∀ n, (1 : ℍ) * vtx n * star 1 = vtx (id n) := fun n => by simp
  rw [cohenI, Subgroup.closure_le]
  rintro x (⟨c, hc, hx | hx⟩ | hx)
  · rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · exact mem_conjStab_of h1 id hid (Or.inl (by simp [hx]))
    · exact mem_conjStab_of h1 id hid (Or.inr (by rw [hx]; ext <;> simp))
    · exact mem_conjStab_of hi _ i_conj_vtx (Or.inl (by rw [hx]; ext <;> simp))
    · exact mem_conjStab_of hi _ i_conj_vtx (Or.inr (by rw [hx]; ext <;> simp))
  · rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
    · exact mem_conjStab_of hk _ k_conj_vtx (Or.inl (by rw [hx]; ext <;> simp [qk]))
    · exact mem_conjStab_of hk _ k_conj_vtx (Or.inr (by rw [hx]; ext <;> simp [qk]))
    · exact mem_conjStab_of hj _ j_conj_vtx (Or.inr (by rw [hx]; ext <;> simp [qk]))
    · exact mem_conjStab_of hj _ j_conj_vtx (Or.inl (by rw [hx]; ext <;> simp [qk]))
  · rw [Set.mem_singleton_iff.mp hx]
    exact mem_conjStab_of normSq_qσ _ σ_conj_vtx (Or.inl rfl)

instance finite_cohenI : Finite cohenI := by
  have := finite_conjStab (Set.range vtx) real_of_comm_vtx
  exact Finite.of_injective _ (Subgroup.inclusion_injective cohenI_le_conjStab)

theorem gr_five : gr ^ 5 = 5 * gr + 3 := by
  have := gr_sq; nlinarith [gr_four]

theorem qσ_pow_five : qσ ^ 5 = -1 := by
  have h2 := gr_sq; have h3 := gr_cube; have h4 := gr_four; have h5 := gr_five
  ext <;> simp [qσ, pow_succ] <;> ring_nf <;> nlinarith

theorem qσ_sq_ne_one : qσ ^ 2 ≠ 1 := by
  intro h
  have := congrArg (fun q : ℍ => q.imJ) h
  simp [qσ, pow_two] at this
  nlinarith [gr_pos]

theorem five_dvd_orderOf_σu : 5 ∣ orderOf σu := by
  have h10 : σu ^ 10 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show (10 : ℕ) = 5 * 2 by norm_num, pow_mul]
    simp [σu, qσ_pow_five])
  have hd := orderOf_dvd_of_pow_eq_one h10
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h2 : ¬ orderOf σu ∣ 2 := fun h => by
    apply qσ_sq_ne_one
    have := orderOf_dvd_iff_pow_eq_one.mp h
    have := congrArg Units.val this
    simpa [σu] using this
  interval_cases h : orderOf σu <;> simp_all

theorem σu_mem_cohenI : σu ∈ cohenI := Subgroup.subset_closure (Or.inr rfl)

theorem iu_mem_cohenI : iu ∈ cohenI := Subgroup.subset_closure (Or.inl iu_mem_dicyclicQ)

theorem cohenI_sq_ne : σu ^ 2 * (iu * σu * iu⁻¹) ^ 2 ≠ (iu * σu * iu⁻¹) ^ 2 * σu ^ 2 := by
  intro h
  have := congrArg (fun z : ℍˣ => (z : ℍ).imK) h
  simp [σu, iu, qσ, pow_two, Units.val_inv_eq_inv_val, ← coe_inv] at this
  nlinarith [gr_pos, gr_sq, gr_cube]

/-- **`|I| = 120`** [Coh80, Example 1.1]. -/
theorem card_cohenI : Nat.card cohenI = 120 := by
  have hnc : ∀ (r : ℍˣ) (m : ℕ), cohenI.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      cohenI.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m :=
    not_conj_of_sq_ne σu_mem_cohenI (cohenI.mul_mem (cohenI.mul_mem iu_mem_cohenI σu_mem_cohenI)
      (cohenI.inv_mem iu_mem_cohenI)) cohenI_sq_ne
  have h5 : 5 ∣ Nat.card cohenI :=
    five_dvd_orderOf_σu.trans (Subgroup.orderOf_dvd_natCard _ σu_mem_cohenI)
  rcases card_of_not_conj hnc with h | h | h <;> rw [h] at h5 ⊢ <;> omega

end GroupI

/-! ### The classification -/

theorem cohenO_not_conj (r : ℍˣ) (m : ℕ) :
    cohenO.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      cohenO.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m := by
  have hle := cohenT_lt_cohenO.le
  exact not_conj_of_sq_ne (hle ωu_mem_cohenT) (hle (cohenT.mul_mem (cohenT.mul_mem
    iu_mem_cohenT ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT))) cohenT_sq_ne r m

theorem cohenI_not_conj (r : ℍˣ) (m : ℕ) :
    cohenI.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
      cohenI.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m :=
  not_conj_of_sq_ne σu_mem_cohenI (cohenI.mul_mem (cohenI.mul_mem iu_mem_cohenI σu_mem_cohenI)
    (cohenI.inv_mem iu_mem_cohenI)) cohenI_sq_ne r m

/-- **Finite subgroups of the quaternions** [Coh80, Example 1.1], [LT, Theorem 5.12]. Every
finite subgroup of `ℍˣ` is conjugate to one of Cohen's groups `C_m`, `D_m`, `T`, `O`, `I`; [LT]
write `D_{2m}` for `D_m`. The groups `T`, `O`, `I` have
orders `24`, `48`, `120` (`card_cohenT`, `card_cohenO`, `card_cohenI`) and are not conjugate to
some `C_m` or `D_m`. -/
theorem cohen_finite_subgroup (K : Subgroup ℍˣ) [Finite K] :
    (∃ r : ℍˣ, ∃ m, K.map (MulAut.conj r).toMonoidHom = cyclicQ m) ∨
    (∃ r : ℍˣ, ∃ m, K.map (MulAut.conj r).toMonoidHom = dicyclicQ m) ∨
    (∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = cohenT) ∨
    (∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = cohenO) ∨
    (∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = cohenI) := by
  by_cases hc : ∃ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom = cyclicQ m ∨
      K.map (MulAut.conj r).toMonoidHom = dicyclicQ m
  · obtain ⟨r, m, h | h⟩ := hc
    · exact Or.inl ⟨r, m, h⟩
    · exact Or.inr (Or.inl ⟨r, m, h⟩)
  · have hK : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
        K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m := fun r m =>
      ⟨fun h => hc ⟨r, m, Or.inl h⟩, fun h => hc ⟨r, m, Or.inr h⟩⟩
    right; right
    rcases card_of_not_conj hK with h | h | h
    · exact Or.inl (conj_of_card_eq K cohenT hK cohenT_not_conj (by rw [h, card_cohenT]))
    · exact Or.inr (Or.inl (conj_of_card_eq K cohenO hK cohenO_not_conj
        (by rw [h, card_cohenO])))
    · exact Or.inr (Or.inr (conj_of_card_eq K cohenI hK cohenI_not_conj
        (by rw [h, card_cohenI])))

end SymplecticReflectionGroup
