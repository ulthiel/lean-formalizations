/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.HalfAngle
public import Ulthiel.SymplecticReflectionGroup.Classification.Monomial

/-!
# Primitive groups with roots at angle `1/2`

Let `G` be a symplectic reflection group acting primitively on `V` with `dim_ℂ V > 4`. The roots
of its reflections of order two form a root system in the sense of
`SymplecticReflectionGroup.IsRootSystem` (`SymplecticReflectionGroup.isRootSystem_roots2`). This
file shows that if two of these roots have angle `1/2`, then they contain a `B₃`-frame
(`SymplecticReflectionGroup.hasB3_of_half`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.

## Proof

Primitivity enters only through `SymplecticReflectionGroup.forall_eq_of_roots`. For an
orthonormal family `f`, it shows that the `fᵢ` span `V` over `ℍ`, or some root `x` satisfies
`0 < ∑ |⟨fᵢ, x⟩|² < 1` (`SymplecticReflectionGroup.fproj_eq_or_mixed`).

Suppose that there is no `B₃`-frame. Two roots at angle `1/2` give a `B₂`-frame. Since
`dim_ℂ V > 4`, there is a root `x` with `0 < m₁ + m₂ < 1`. It has the pattern
`(1/4, 1/4 | 1/4, 1/4)` and so gives a `V`-frame of size three. Take a `V`-frame `f` of maximal
size `k ≥ 3`. By the results of `Ulthiel.SymplecticReflectionGroup.Classification.HalfAngle`, every root is
orthogonal to all `fᵢ`, or a multiple of some `fₗ`, or of the form `a fₗ + b fₘ` with
`|a|² = |b|² = 1/2` (`SymplecticReflectionGroup.root_cases`). Hence the `fᵢ` span `V`, and the
reflection in every root permutes the lines `ℍ fᵢ`. So `G` lies in the monomial group of the
frame `f`, and the lines `ℍ fᵢ` form a system of imprimitivity. This is a contradiction.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Orthonormal families -/

section FrameK

variable {ι : Type*}

theorem qinner_sum_right (a : V) (s : Finset ι) (g : ι → V) :
    J.qinner a (∑ i ∈ s, g i) = ∑ i ∈ s, J.qinner a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, qinner_add_right, ih]

theorem qinner_sum_left (y : V) (s : Finset ι) (g : ι → V) :
    J.qinner (∑ i ∈ s, g i) y = ∑ i ∈ s, J.qinner (g i) y := by
  rw [← star_star (J.qinner _ y), ← J.qinner_comm, qinner_sum_right, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [J.qinner_comm, star_star]

theorem qsmul_sum (q : ℍ) (s : Finset ι) (g : ι → V) :
    J.qsmul q (∑ i ∈ s, g i) = ∑ i ∈ s, J.qsmul q (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, qsmul_add, ih]

theorem re_sum' (s : Finset ι) (g : ι → ℍ) : (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Quaternion.re_add, ih]

variable [Fintype ι]

/-- The vector `∑ wᵢ fᵢ`. -/
noncomputable def fcomb (J : QuaternionicStructure V) (f : ι → V) (w : ι → ℍ) : V :=
  ∑ i, J.qsmul (w i) (f i)

/-- The projection `∑ ⟨fᵢ, y⟩ fᵢ`. -/
noncomputable def fproj (J : QuaternionicStructure V) (f : ι → V) (y : V) : V :=
  fcomb J f fun i => J.qinner (f i) y

theorem qinner_fcomb_left (f : ι → V) (w : ι → ℍ) (y : V) :
    J.qinner (fcomb J f w) y = ∑ i, J.qinner (f i) y * star (w i) := by
  simp only [fcomb, qinner_sum_left, qinner_qsmul_left]

theorem qinner_fcomb_right (a : V) (f : ι → V) (w : ι → ℍ) :
    J.qinner a (fcomb J f w) = ∑ i, w i * J.qinner a (f i) := by
  simp only [fcomb, qinner_sum_right, qinner_qsmul_right]

theorem qsmul_fcomb (q : ℍ) (f : ι → V) (w : ι → ℍ) :
    J.qsmul q (fcomb J f w) = fcomb J f fun i => q * w i := by
  simp only [fcomb, qsmul_sum, mul_qsmul]

theorem top_le_span_of_fproj {f : ι → V} (h : ∀ v, fproj J f v = v) :
    (⊤ : Submodule ℂ V) ≤ span ℂ (Set.range (J.frameVec f)) := by
  intro v _
  rw [← h v, fproj, fcomb]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.span_mono ?_ (qsmul_mem_span_pair (J := J) _ (f i))
  rintro _ (rfl | rfl)
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr i, rfl⟩

theorem finrank_le_of_fproj [FiniteDimensional ℂ V] {f : ι → V} (h : ∀ v, fproj J f v = v) :
    finrank ℂ V ≤ 2 * Fintype.card ι := by
  have h1 := Submodule.finrank_mono (top_le_span_of_fproj h)
  rw [finrank_top] at h1
  have h2 : finrank ℂ (span ℂ (Set.range (J.frameVec f))) ≤ Fintype.card (ι ⊕ ι) :=
    finrank_range_le_card _
  rw [Fintype.card_sum] at h2
  omega

variable [DecidableEq ι] {f : ι → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem qinner_fcomb (w : ι → ℍ) (j : ι) : J.qinner (f j) (fcomb J f w) = w j := by
  rw [qinner_fcomb_right]; simp [hf]

theorem qinner_fproj (y : V) (j : ι) : J.qinner (f j) (fproj J f y) = J.qinner (f j) y :=
  qinner_fcomb hf _ j

theorem fproj_frame (j : ι) : fproj J f (f j) = f j := by
  simp only [fproj, fcomb, hf]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [ite_eq_right hij, zero_qsmul]) (by simp)]
  simp

omit [Fintype ι] in
theorem frame_ne_zero (j : ι) : f j ≠ 0 := fun h => by
  have := hf j j; rw [h, qinner_zero_right'] at this; simp at this

/-- Bessel's identity. -/
theorem norm_sub_fproj_sq (y : V) :
    ‖y - fproj J f y‖ ^ 2 = ‖y‖ ^ 2 - ∑ i, normSq (J.qinner (f i) y) := by
  have hperp : ∀ w, J.qinner (fcomb J f w) (y - fproj J f y) = 0 := fun w => by
    rw [qinner_fcomb_left]
    simp [qinner_sub_right, qinner_fproj hf]
  have hperp' : J.qinner (fproj J f y) (y - fproj J f y) = 0 := hperp _
  have e : J.qinner (y - fproj J f y) (y - fproj J f y) =
      J.qinner y y - J.qinner (fproj J f y) y := by
    conv_lhs => rw [qinner_sub_right]
    rw [J.qinner_comm (fproj J f y), hperp', star_zero, sub_zero, qinner_sub_left]
  rw [qinner_self, qinner_self, fproj, qinner_fcomb_left] at e
  have := congrArg (·.re) e
  simp only [Quaternion.re_coe, Quaternion.re_sub, re_sum', Quaternion.self_mul_star]
    at this
  exact this

theorem sum_normSq_le (y : V) : ∑ i, normSq (J.qinner (f i) y) ≤ ‖y‖ ^ 2 := by
  have := norm_sub_fproj_sq hf y
  nlinarith [sq_nonneg ‖y - fproj J f y‖]

omit [Fintype ι] in
/-- The vectors `fᵢ, J fᵢ` are orthonormal. -/
theorem orthonormal_frameVec : Orthonormal ℂ (J.frameVec f) := by
  rw [orthonormal_iff_ite]
  rintro (i | i) (j | j)
  · simp only [frameVec, Sum.elim_inl, Sum.inl.injEq]
    rw [← fst_qinner, hf]; split_ifs <;> simp
  · simp only [frameVec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    rw [← inner_conj_symm, ← snd_qinner, hf]; split_ifs <;> simp
  · simp only [frameVec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    rw [← snd_qinner, hf]; split_ifs <;> simp
  · simp only [frameVec, Sum.elim_inr, Sum.inr.injEq, inner_map_map]
    rw [← fst_qinner, hf]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem card_le_finrank [FiniteDimensional ℂ V] : 2 * Fintype.card ι ≤ finrank ℂ V := by
  have := (orthonormal_frameVec hf).linearIndependent.fintype_card_le_finrank
  simpa [two_mul] using this

end FrameK

/-! ### A root across an orthonormal family -/

section Group

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- **A root across an orthonormal family.** For a primitive symplectic reflection group with
`dim V > 4` and an orthonormal family `f`, either the `f i` span `V` over `ℍ`, or some root `x`
has `0 < ∑ |⟨fᵢ, x⟩|² < 1`. -/
theorem fproj_eq_or_mixed (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {f : ι → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) :
    (∀ v, fproj J f v = v) ∨ ∃ x ∈ roots2 J G,
      0 < ∑ i, normSq (J.qinner (f i) x) ∧ ∑ i, normSq (J.qinner (f i) x) < 1 := by
  refine or_iff_not_imp_right.mpr fun hcon => ?_
  push Not at hcon
  have hmix := hcon
  set P : V →ₗ[ℂ] V := ∑ i, qproj J (f i)
  have hP : ∀ v, P v = fproj J f v := fun v => by
    simp only [P, LinearMap.sum_apply, qproj_eq_qsmul, fproj, fcomb]
  have hPJ : ∀ v, P (J v) = J (P v) := fun v => by
    rw [hP, hP, map_eq_qsmul, map_eq_qsmul (fproj J f v), fproj, fproj, qsmul_fcomb]
    simp only [qinner_qsmul_right]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro v
  rw [← hP]
  refine forall_eq_of_roots hG hprim hV P hPJ (v₀ := f i₀) (by rw [hP, fproj_frame hf])
    (frame_ne_zero hf i₀) (fun b hb => ?_) v
  have hb1 : ‖b‖ = 1 := hb.1
  have hbes := norm_sub_fproj_sq hf b
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ normSq (J.qinner (f i) b) := fun i _ => normSq_nonneg
  rcases (Finset.sum_nonneg hnn).lt_or_eq with hpos | hzero
  · left
    have h1 := hmix b hb hpos
    rw [hb1, one_pow] at hbes
    have : ‖b - fproj J f b‖ = 0 := by nlinarith [norm_nonneg (b - fproj J f b)]
    rw [hP]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  · right
    intro y hy
    have hzero' := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero.symm
    rw [← hy, hP, fproj, qinner_fcomb_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← star_star (J.qinner b (f i)), ← J.qinner_comm,
      normSq_eq_zero.mp (hzero' i (Finset.mem_univ _)), star_zero, mul_zero]

/-- **A `V`-frame of size three.** If two roots have angle `1/2` and the roots contain no
`B₃`-frame, they contain a `V`-frame of size three. -/
theorem exists_vFrame_of_half (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hR : IsRootSystem J (roots2 J G)) (hno : ¬ HasB3 J (roots2 J G)) {a b : V}
    (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G) (hab : normSq (J.qinner a b) = 1 / 2) :
    ∃ v, IsPureUnit v ∧ ∃ f : Fin 3 → V, IsVFrame J (roots2 J G) v f := by
  obtain ⟨g₁, g₂, hB⟩ := exists_isB2 hR ha hb hab
  have hf : ∀ i j, J.qinner (![g₁, g₂] i) (![g₁, g₂] j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hR.qinner_self hB.mem₁, hR.qinner_self hB.mem₂, hB.orth, qinner_ba hB.orth]
  rcases fproj_eq_or_mixed hG hprim hV hf with h | ⟨x, hx, h0, h1⟩
  · have := finrank_le_of_fproj h
    simp only [Fintype.card_fin] at this
    omega
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases hasB3_or_d hR hB hx h0 h1 with h | ⟨e1, e2, eα, -⟩
    · exact absurd h hno
    · exact exists_vFrame_three hR hB hx e1 e2 eα

end Group

/-! ### Roots and a maximal `V`-frame -/

section Maximal

variable {R : Set V}

theorem sum_two_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a b : ι} (hab : a ≠ b) : m a + m b ≤ ∑ i, m i := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hm i

theorem sum_three_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : m a + m b + m c ≤ ∑ i, m i := by
  have e : ∑ i ∈ {a, b, c}, m i = m a + m b + m c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hm i

theorem exists_third {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin k)) ⊆ {a, b} := fun c _ => by
    by_cases hca : c = a
    · simp [hca]
    · simp [h c hca]
  have := Finset.card_le_card this
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

/-- **Roots and an orthonormal family.** Let `f` be an orthonormal family of size `k ≥ 3` and
`x` a root. Suppose that two coordinates of `x` whose squared norms add up to a value strictly
between `0` and `1` have squared norms adding up to `1/2`, with `Re(xₐ x̄_b) = Re(xₐ v x̄_b) = 0`,
and that `x` does not have exactly one nonzero coordinate of squared norm `1/2`. Then `x` is
orthogonal to all `f i`, or it is a multiple of some `f l`, or it lies in the span of `f l, f m`
with both coordinates of squared norm `1/2`. -/
theorem root_cases_of (hR : IsRootSystem J R) {v : ℍ} (hv : IsPureUnit v) {k : ℕ}
    {f : Fin k → V} (horth : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hk : 3 ≤ k)
    {x : V} (hx : x ∈ R)
    (hpair₀ : ∀ {a b : Fin k}, a ≠ b →
      0 < normSq (J.qinner (f a) x) + normSq (J.qinner (f b) x) →
      normSq (J.qinner (f a) x) + normSq (J.qinner (f b) x) < 1 →
      normSq (J.qinner (f a) x) + normSq (J.qinner (f b) x) = 1 / 2 ∧
        (J.qinner (f a) x * star (J.qinner (f b) x)).re = 0 ∧
        (J.qinner (f a) x * v * star (J.qinner (f b) x)).re = 0)
    (hext : ∀ l, normSq (J.qinner (f l) x) = 1 / 2 → (∀ i, i ≠ l → J.qinner (f i) x = 0) →
      False) :
    (∀ i, J.qinner (f i) x = 0) ∨ (fproj J f x = x ∧
      ((∃ l, normSq (J.qinner (f l) x) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) x = 0) ∨
        ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) x) = 1 / 2 ∧ normSq (J.qinner (f m) x) = 1 / 2 ∧
          ∀ i, i ≠ l → i ≠ m → J.qinner (f i) x = 0)) := by
  set m : Fin k → ℝ := fun i => normSq (J.qinner (f i) x) with hmdef
  have hm0 : ∀ i, 0 ≤ m i := fun i => normSq_nonneg
  have hsum : ∑ i, m i ≤ 1 := by
    have := sum_normSq_le horth x
    rwa [hR.norm_eq x hx, one_pow] at this
  have hfix : ∑ i, m i = 1 → fproj J f x = x := fun h => by
    have := norm_sub_fproj_sq horth x
    rw [hR.norm_eq x hx, one_pow, h, sub_self] at this
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))).symm
  have hzero : ∀ i, m i = 0 → J.qinner (f i) x = 0 := fun i h => normSq_eq_zero.mp h
  have hpair : ∀ {a b : Fin k}, a ≠ b → 0 < m a + m b → m a + m b < 1 →
      m a + m b = 1 / 2 ∧ (J.qinner (f a) x * star (J.qinner (f b) x)).re = 0 ∧
        (J.qinner (f a) x * v * star (J.qinner (f b) x)).re = 0 := hpair₀
  by_cases hall : ∀ i, m i = 0
  · exact Or.inl fun i => hzero i (hall i)
  right
  push Not at hall
  obtain ⟨l, hl⟩ := hall
  have hl0 : 0 < m l := lt_of_le_of_ne (hm0 l) (Ne.symm hl)
  have hle1 : ∀ j, j ≠ l → m l + m j ≤ 1 := fun j hj => (sum_two_le hm0 hj.symm).trans hsum
  obtain ⟨j₀, hj₀l, -⟩ := exists_third hk l l
  have hl1' : m l ≤ 1 := by linarith [hle1 j₀ hj₀l, hm0 j₀]
  rcases hl1'.lt_or_eq with hl1 | hl1
  · by_cases hB1 : ∃ j, j ≠ l ∧ m l + m j = 1
    · obtain ⟨j, hjl, hj⟩ := hB1
      have hrest : ∀ i, i ≠ l → i ≠ j → m i = 0 := fun i hil hij => by
        have := (sum_three_le hm0 hjl.symm hil.symm hij.symm).trans hsum
        linarith [hm0 i]
      obtain ⟨c, hcl, hcj⟩ := exists_third hk l j
      have hc := hrest c hcl hcj
      have h2 := (hpair hcl.symm (by rw [hc]; linarith) (by rw [hc]; linarith)).1
      rw [hc, add_zero] at h2
      have hs : ∑ i, m i = 1 := by
        rw [← hj, ← Finset.sum_pair hjl.symm]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hrest i hi.1 hi.2
      refine ⟨hfix (hs ▸ rfl), Or.inr ⟨l, j, hjl.symm, h2, by linarith, fun i hil hij =>
        hzero i (hrest i hil hij)⟩⟩
    · push Not at hB1
      have hhalf : ∀ j, j ≠ l → m l + m j = 1 / 2 := fun j hj =>
        (hpair hj.symm (by linarith [hm0 j]) (lt_of_le_of_ne (hle1 j hj) (hB1 j hj))).1
      obtain ⟨j, hjl, -⟩ := exists_third hk l l
      obtain ⟨i, hil, hij⟩ := exists_third hk l j
      rcases (hm0 j).lt_or_eq with hj0 | hj0
      · -- all coordinates `1/4`: impossible
        have hji := hpair hij.symm (by linarith [hhalf j hjl, hhalf i hil])
          (by linarith [hhalf j hjl, hhalf i hil])
        have hml : m l = 1 / 4 := by linarith [hhalf j hjl, hhalf i hil, hji.1]
        have hlj := hpair hjl (by linarith [hhalf j hjl]) (by linarith [hhalf j hjl])
        have hli := hpair hil (by linarith [hhalf i hil]) (by linarith [hhalf i hil])
        exact (false_of_triple hv (xi := J.qinner (f l) x) hml (by linarith [hhalf j hjl])
          (by linarith [hhalf i hil]) hlj.2.1 hlj.2.2 hli.2.1 hli.2.2 hji.2.1 hji.2.2).elim
      · -- one coordinate `1/2`: the frame extends
        exact (hext l (by linarith [hhalf j hjl])
          fun i hi => hzero i (by linarith [hhalf i hi, hhalf j hjl])).elim
  · have hrest : ∀ i, i ≠ l → m i = 0 := fun i hi => by linarith [hle1 i hi, hm0 i]
    have hs : ∑ i, m i = 1 := by
      rw [Finset.sum_eq_single l (fun i _ hi => hrest i hi) (by simp), hl1]
    exact ⟨hfix hs, Or.inl ⟨l, hl1, fun i hi => hzero i (hrest i hi)⟩⟩

/-- **Roots and a maximal `V`-frame.** Let `f` be a `V`-frame of size `k ≥ 3` which cannot be
extended, and suppose that the roots contain no `B₃`-frame. Then every root is orthogonal to all
`f i`, or it is a multiple of some `f l`, or it lies in the span of `f l, f m` with both
coordinates of squared norm `1/2`. -/
theorem root_cases (hR : IsRootSystem J R) {v : ℍ} (hv : IsPureUnit v) {k : ℕ}
    {f : Fin k → V} (hf : IsVFrame J R v f) (hk : 3 ≤ k)
    (hmax : ¬ ∃ f' : Fin (k + 1) → V, IsVFrame J R v f') (hno : ¬ HasB3 J R) {x : V}
    (hx : x ∈ R) :
    (∀ i, J.qinner (f i) x = 0) ∨ (fproj J f x = x ∧
      ((∃ l, normSq (J.qinner (f l) x) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) x = 0) ∨
        ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) x) = 1 / 2 ∧ normSq (J.qinner (f m) x) = 1 / 2 ∧
          ∀ i, i ≠ l → i ≠ m → J.qinner (f i) x = 0)) :=
  root_cases_of hR hv hf.orth hk hx (fun h h0 h1 => hf.pair hR hv h hx hno h0 h1)
    fun l hl h0 => hmax (hf.extend hR hv (by omega) hx l hl h0)

end Maximal

/-! ### Monomial reflections -/

section Monomial

variable {ι : Type*} [Fintype ι]

theorem mem_abelImage_top (z : Group.Abelianization (⊤ : Subgroup ℍˣ)) :
    z ∈ abelImage ⊤ ⊤ := by
  obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of _ z
  exact ⟨w, by simp, rfl⟩

theorem mem_monomialGroup_top {f : ι → V} {r : V ≃ₗᵢ[ℂ] V} (hrJ : ∀ x, J (r x) = r (J x))
    (π : Equiv.Perm ι) (d : ι → ℍ) (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i, r (f i) = J.qsmul (d i) (f (π i))) : r ∈ monomialGroup J f ⊤ ⊤ :=
  ⟨hrJ, π, fun i => ⟨Units.mk0 (d i) (hd i), Subgroup.mem_top _⟩, mem_abelImage_top _,
    fun i => hr i⟩

variable [DecidableEq ι]

theorem qsmul_one_sub (p : ℍ) (w : V) : w - J.qsmul p w = J.qsmul (1 - p) w := by
  rw [sub_qsmul, one_qsmul]

/-- **Monomial reflections.** The reflection in a unit vector `a` of the `ℍ`-span of an
orthonormal family `f`, which is a multiple of some `f l` or has two coordinates of squared norm
`1/2` and all others zero, permutes the lines `ℍ fᵢ`. -/
theorem mem_monomialGroup_of_root {f : ι → V} {r : V ≃ₗᵢ[ℂ] V}
    (hrJ : ∀ x, J (r x) = r (J x)) {a : V} (hra : ∀ v, r v = v - (2 : ℂ) • qproj J a v)
    (hfix : fproj J f a = a)
    (hcases : (∃ l, normSq (J.qinner (f l) a) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) a = 0) ∨
      ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) a) = 1 / 2 ∧ normSq (J.qinner (f m) a) = 1 / 2 ∧
        ∀ i, i ≠ l → i ≠ m → J.qinner (f i) a = 0) :
    r ∈ monomialGroup J f ⊤ ⊤ := by
  set x : ι → ℍ := fun i => J.qinner (f i) a with hxdef
  have hr : ∀ i, r (f i) = f i - J.qsmul (2 * star (x i)) a := fun i => by
    rw [hra, qproj_eq_qsmul, two_smul, ← add_qsmul, J.qinner_comm (f i) a, two_mul]
  have ha : a = ∑ i, J.qsmul (x i) (f i) := hfix.symm
  have hnorm : ∀ i, star (x i) * x i = ((normSq (x i) : ℝ) : ℍ) := fun i =>
    Quaternion.star_mul_self _
  rcases hcases with ⟨l, hl, h0⟩ | ⟨l, m, hlm, hl, hm, h0⟩
  · have ha' : a = J.qsmul (x l) (f l) := by
      rw [ha, Finset.sum_eq_single l (fun i _ hi => by simp [x, h0 i hi]) (by simp)]
    refine mem_monomialGroup_top hrJ (Equiv.refl ι) (fun i => if i = l then -1 else 1)
      (fun i => by split_ifs <;> norm_num) fun i => ?_
    rw [hr, Equiv.refl_apply]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left rfl, ha', ← mul_qsmul, mul_assoc, hnorm, hl, qsmul_one_sub]
      norm_num
    · rw [ite_eq_right hil, show x i = 0 from h0 i hil, star_zero, mul_zero, zero_qsmul, sub_zero,
        one_qsmul]
  · have ha' : a = J.qsmul (x l) (f l) + J.qsmul (x m) (f m) := by
      rw [ha, Fintype.sum_eq_add l m hlm fun i hi => by simp [x, h0 i hi.1 hi.2]]
    have h2 : ∀ p q : ℍ, normSq p = 1 / 2 → normSq q = 1 / 2 → 2 * star p * q ≠ 0 := by
      intro p q hp hq h
      have := congrArg Quaternion.normSq h
      rw [normSq.map_mul, normSq.map_mul, normSq_star, hp, hq, _root_.map_zero,
        show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast, Quaternion.normSq_coe] at this
      norm_num at this
    have hhalf : ∀ p : ℍ, normSq p = 1 / 2 → 2 * (star p * p) = 1 := fun p hp => by
      rw [Quaternion.star_mul_self, hp, show (2 : ℍ) = ((2 : ℝ) : ℍ) by norm_cast,
        ← Quaternion.coe_mul]; norm_num
    refine mem_monomialGroup_top hrJ (Equiv.swap l m)
      (fun i => if i = l then -(2 * star (x l) * x m) else
        if i = m then -(2 * star (x m) * x l) else 1)
      (fun i => by
        split_ifs
        · exact neg_ne_zero.mpr (h2 _ _ hl hm)
        · exact neg_ne_zero.mpr (h2 _ _ hm hl)
        · exact one_ne_zero) fun i => ?_
    rw [hr, ha', qsmul_add, ← mul_qsmul, ← mul_qsmul]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left rfl, Equiv.swap_apply_left, mul_assoc, hhalf _ hl, one_qsmul, neg_qsmul]
      abel
    · by_cases him : i = m
      · subst him
        rw [ite_eq_right hil, ite_eq_left rfl, Equiv.swap_apply_right, mul_assoc 2 (star (x i)) (x i),
          hhalf _ hm, one_qsmul, neg_qsmul]
        abel
      · rw [ite_eq_right hil, ite_eq_right him, Equiv.swap_apply_of_ne_of_ne hil him,
          show x i = 0 from h0 i hil him, star_zero, mul_zero, zero_mul, zero_mul, zero_qsmul,
          zero_qsmul, add_zero, sub_zero, one_qsmul]

end Monomial

/-! ### Primitive groups -/

/-- **The roots form a root system.** For a symplectic reflection group acting primitively with
`dim_ℂ V > 4`, the roots of the reflections of order two are closed under unit quaternions and
reflections, and their angles lie in `{0, 1/4, 1/2, 1, (3 ± √5)/8}`. -/
theorem isRootSystem_roots2 [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V) :
    IsRootSystem J (roots2 J G) := by
  obtain ⟨hfin, hGJ, -⟩ := hG
  have hrefl : ∀ {a : V} {r : V ≃ₗᵢ[ℂ] V}, (∀ v, r v = v - (2 : ℂ) • qproj J a v) →
      ∀ v, r v = qrefl J a v := fun hr v => by
    rw [hr, qproj_eq_qsmul, two_smul, ← add_qsmul, qrefl, two_mul]
  refine ⟨fun a ha => ha.1, ?_, ?_, ?_⟩
  · rintro a ⟨ha1, r, hrG, hr⟩ q hq
    have hq1 : ‖q‖ = 1 := by
      rw [normSq_eq_norm_mul_self] at hq
      nlinarith [norm_nonneg q]
    refine ⟨by rw [norm_qsmul, hq1, ha1, one_mul], r, hrG, fun v => ?_⟩
    rw [hr, qproj_eq_qsmul, qproj_eq_qsmul, qinner_qsmul_left, ← mul_qsmul, mul_assoc,
      Quaternion.star_mul_self, hq, Quaternion.coe_one, mul_one]
  · rintro a ⟨ha1, p, hpG, hp⟩ b ⟨hb1, q, hqG, hq⟩
    rw [← hrefl hp b]
    refine ⟨by rw [LinearIsometryEquiv.norm_map, hb1], p * q * p⁻¹,
      G.mul_mem (G.mul_mem hpG hqG) (G.inv_mem hpG), fun v => ?_⟩
    rw [qproj_apply_map (hGJ p hpG), LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
      LinearIsometryEquiv.coe_inv]
    simp only [Function.comp_apply]
    rw [hq, _root_.map_sub, _root_.map_smul, LinearIsometryEquiv.apply_symm_apply]
  · rintro a ⟨ha1, p, hpG, hp⟩ b ⟨hb1, q, hqG, hq⟩
    have := qangle_mem (G := G) hprim hV hpG hqG ha1 hb1 hp hq
    rw [IsAngle, normSq_qinner]
    exact this

/-- **Monomial roots.** Let `G` act primitively with `dim_ℂ V > 4`, and let `f` be an orthonormal
family of at least two vectors. It is impossible that every root is orthogonal to all `fᵢ`, or a
multiple of some `fₗ`, or of the form `a fₗ + b fₘ` with `|a|² = |b|² = 1/2`: then the lines
`ℍ fᵢ` would form a system of imprimitivity. -/
theorem false_of_monomial_roots [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V) {K : ℕ}
    (hK : 2 ≤ K) {f : Fin K → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
    (hcases : ∀ x ∈ roots2 J G, (∀ i, J.qinner (f i) x = 0) ∨ (fproj J f x = x ∧
      ((∃ l, normSq (J.qinner (f l) x) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) x = 0) ∨
        ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) x) = 1 / 2 ∧ normSq (J.qinner (f m) x) = 1 / 2 ∧
          ∀ i, i ≠ l → i ≠ m → J.qinner (f i) x = 0))) : False := by
  set R := roots2 J G
  have hR := isRootSystem_roots2 hG hprim hV
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hW : ∀ w, fproj J f w = w := by
    rcases fproj_eq_or_mixed hG hprim hV hf with h | ⟨x, hx, h0, h1⟩
    · exact h
    · exfalso
      rcases hcases x hx with h | ⟨hfix, -⟩
      · simp [h] at h0
      · have := norm_sub_fproj_sq hf x
        rw [hfix, sub_self, norm_zero, hR.norm_eq x hx] at this
        linarith
  have hframe : J.IsFrame f := ⟨orthonormal_frameVec hf, top_le_span_of_fproj hW⟩
  have hle : G ≤ monomialGroup J f ⊤ ⊤ := by
    obtain ⟨hfin, hGJ, hgen⟩ := hG
    rw [← hgen, Subgroup.closure_le]
    rintro r ⟨hrG, hr⟩
    have h2 := orderOf_isSymplecticReflection_eq_two hprim hV hGJ hrG hr
    obtain ⟨a, ha1, hra⟩ := exists_qproj_of_orderOf_eq_two (hGJ r hrG) hr h2
    have haR : a ∈ R := ⟨ha1, r, hrG, hra⟩
    rcases hcases a haR with h | ⟨hfix, hc⟩
    · exfalso
      have : a = 0 := by rw [← hW a, fproj, fcomb]; simp [h]
      rw [this, norm_zero] at ha1
      exact zero_ne_one ha1
    · exact mem_monomialGroup_of_root (hGJ r hrG) hra hfix hc
  apply hprim
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    isSystemOfImprimitivity_monomialGroup (K := ⊤) (H := ⊤) hframe (by simp; omega)
  exact isImprimitive_iff.mpr ⟨_, h1, h2, h3, h4, fun g hg => h5 g (Set.image_mono hle hg)⟩

/-- **Roots at angle `1/2` give a `B₃`-frame.** Let `G` be a symplectic reflection group acting
primitively on `V` with `dim_ℂ V > 4`. If two roots of reflections of order two have angle
`1/2`, then the roots contain a `B₃`-frame. -/
theorem hasB3_of_half [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) : HasB3 J (roots2 J G) := by
  classical
  have hR := isRootSystem_roots2 hG hprim hV
  by_contra hno
  obtain ⟨v, hv, f₃, hf₃⟩ := exists_vFrame_of_half hG hprim hV hR hno ha hb hab
  set R := roots2 J G
  -- a maximal `V`-frame
  let p : ℕ → Prop := fun k => ∃ f : Fin k → V, IsVFrame J R v f
  have hbound : ∀ k, p k → 2 * k ≤ finrank ℂ V := fun k ⟨f, hf⟩ => by
    simpa using card_le_finrank hf.orth
  have h3N : 3 ≤ finrank ℂ V := by have := hbound 3 ⟨f₃, hf₃⟩; omega
  set K := Nat.findGreatest p (finrank ℂ V)
  have hK : 3 ≤ K := Nat.le_findGreatest h3N ⟨f₃, hf₃⟩
  obtain ⟨f, hf⟩ : p K := Nat.findGreatest_spec (P := p) h3N ⟨f₃, hf₃⟩
  have hmax : ¬ p (K + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self K) (by have := hbound _ h; omega) h
  have hcases := fun x (hx : x ∈ R) => root_cases hR hv hf hK hmax hno hx
  exact false_of_monomial_roots hG hprim hV (by omega) hf.orth hcases

end SymplecticReflectionGroup
