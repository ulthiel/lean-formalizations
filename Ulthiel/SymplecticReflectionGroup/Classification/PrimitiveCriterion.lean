/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Classification
public import Ulthiel.SymplecticReflectionGroup.Classification.TSystemGroup

/-!
# A criterion for primitivity

Let `G` be a symplectically irreducible symplectic reflection group with `dim_ℂ V > 4`. By the
classification (`SymplecticReflectionGroup.classification`), `G` acts primitively on `V` unless
it is of complex type or imprimitive with a system of quaternionic lines. Both alternatives can be
excluded by finitely many roots.

* **Complex type.** Suppose that `G` leaves invariant a complex subspace `W` with `V = W ⊕ J W`.
  The reflection in a root `b` maps `q a ∈ W` to `2 q ⟨b, a⟩ b ∈ W`. Going around a triangle of
  roots `p, b, c` multiplies `q` by `8 ⟨b, p⟩ ⟨c, b⟩ ⟨p, c⟩`. Since `W` meets the quaternionic
  line of `p` in at most a complex line, the products along two triangles at `p` commute
  (`SymplecticReflectionGroup.not_isComplex`).
* **Quaternionic lines.** Suppose that `G` permutes orthogonal quaternionic lines with unit
  vectors `e_U`. A reflection maps `e_U` into a line which is equal or orthogonal to the line of
  `e_U`. Hence `|⟨a, e_U⟩|² ∈ {0, 1/2, 1}` for every root `a`
  (`SymplecticReflectionGroup.normSq_qinner_mem`). If the coordinate vectors `fᵢ` are roots, then
  `e_U` has one coordinate of norm `1`, or two coordinates `x, y` of norm `1/2`. In the second
  case a root `w` with `|w_l|² = |w_m|² = 1/4` at these coordinates has
  `|⟨w, e_U⟩|² = 1/4 + 2 Re(w̄_l w_m ȳ x) ∈ {0, 1/2, 1}`, which forces `w̄_l w_m ȳ x = ±1/8`. Two
  such roots with `w̄_l w_m ≠ ± w̄'_l w'_m` exclude this case
  (`SymplecticReflectionGroup.not_forall_normSq_mem`).

Together these give `SymplecticReflectionGroup.isPrimitive_reflClosure`.

Used for the converse part of `SymplecticReflectionGroup.classification_high`: the groups of the
seven systems act primitively. The arguments are our own.
-/

@[expose] public section

open Module Submodule Quaternion QuaternionicStructure UnitaryGroup Module.End
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

/-! ### Complex type -/

section Complex

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- The product of the inner products around the triangle `p, b, c`. -/
noncomputable def cycleProd (J : QuaternionicStructure V) (p b c : V) : ℍ :=
  J.qinner b p * J.qinner c b * J.qinner p c

theorem commute_of_snd_eq_zero {x y : ℍ} (hx : snd x = 0) (hy : snd y = 0) : x * y = y * x := by
  refine ext_fst_snd ?_ ?_
  · rw [fst_mul, fst_mul, hx, hy]; ring
  · rw [snd_mul, snd_mul, hx, hy]; ring

omit [FiniteDimensional ℂ V] in
theorem qsmul_two_mul_mem {W : Submodule ℂ V} {x : ℍ} {v : V} (h : J.qsmul (2 * x) v ∈ W) :
    J.qsmul x v ∈ W := by
  have e : J.qsmul (2 * x) v = (2 : ℂ) • J.qsmul x v := by
    rw [mul_qsmul, two_eq_coe, qsmul_def, fst_ofReal, snd_ofReal, zero_smul, add_zero]
    norm_num
  rw [e] at h
  have := W.smul_mem (1 / 2 : ℂ) h
  rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this

/-- **Groups of complex type.** Let `R` be a set of unit vectors whose reflections lie in `G`,
containing an orthonormal frame `f` spanning `V` and vectors `p, p'` with `⟨p, p'⟩ ≠ 0` such that
every `fᵢ` is not orthogonal to `p` or to `p'`.
If the products along two triangles `p, b, c` and `p, b', c'` of vectors of `R` do not commute,
then `G` is not of complex type. -/
theorem not_isComplex {R : Set V} (hnorm : ∀ a ∈ R, ‖a‖ = 1)
    (hRG : ∀ a (ha : a ∈ R), qreflIso J (hnorm a ha) ∈ G) {k : ℕ} {f : Fin k → V}
    (hspan : ∀ v, fproj J f v = v) (hfR : ∀ i, f i ∈ R) {p p' : V} (hpR : p ∈ R) (hp'R : p' ∈ R)
    (hpp : J.qinner p p' ≠ 0) (hpf : ∀ i, J.qinner (f i) p ≠ 0 ∨ J.qinner (f i) p' ≠ 0)
    {b c b' c' : V} (hb : b ∈ R) (hc : c ∈ R) (hb' : b' ∈ R) (hc' : c' ∈ R)
    (hnc : cycleProd J p b c * cycleProd J p b' c' ≠ cycleProd J p b' c' * cycleProd J p b c) :
    ¬ IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  rintro ⟨W, hWG, hWJ, hWtop⟩
  have refl : ∀ a ∈ R, ∀ w ∈ W, J.qsmul (2 * J.qinner a w) a ∈ W := by
    intro a ha w hw
    have h1 : qrefl J a w ∈ W := by
      rw [← qreflIso_apply (hnorm a ha)]
      exact hWG _ ⟨_, hRG a ha, rfl⟩ (Submodule.mem_map_of_mem hw)
    have e : J.qsmul (2 * J.qinner a w) a = w - qrefl J a w := by rw [qrefl]; abel
    rw [e]; exact W.sub_mem hw h1
  have tr : ∀ a b, b ∈ R → ∀ q, J.qsmul q a ∈ W → J.qsmul (2 * (q * J.qinner b a)) b ∈ W := by
    intro a b hb q h
    have := refl b hb _ h
    rwa [qinner_qsmul_right] at this
  have hp0 : p ≠ 0 := by
    intro h; have := hnorm p hpR; rw [h, norm_zero] at this; exact zero_ne_one this
  have hW : W ≠ ⊥ := by
    intro h
    have hp : p ∈ W ⊔ J.mapSubmodule W := hWtop ▸ Submodule.mem_top
    rw [h, mapSubmodule, Submodule.map_bot, bot_sup_eq, Submodule.mem_bot] at hp
    exact hp0 hp
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨i, hi⟩ : ∃ i, J.qinner (f i) w ≠ 0 := by
    by_contra h
    push Not at h
    apply hw0
    rw [← hspan w, fproj, fcomb]
    simp [h]
  have h20 : (2 : ℍ) ≠ 0 := by
    rw [two_eq_coe]; exact fun h => absurd (Quaternion.coe_injective h) (by norm_num)
  have reach : ∀ a b, b ∈ R → J.qinner a b ≠ 0 → ∀ q ≠ 0, J.qsmul q a ∈ W →
      ∃ q' ≠ 0, J.qsmul q' b ∈ W := fun a b hb hab q hq0 hq =>
    ⟨_, mul_ne_zero h20 (mul_ne_zero hq0 (qinner_ne_zero_comm hab)), tr _ _ hb _ hq⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q ≠ 0, J.qsmul q p ∈ W := by
    have h1 := refl _ (hfR i) w hwW
    rcases hpf i with h | h
    · exact reach _ _ hpR h _ (mul_ne_zero h20 hi) h1
    · obtain ⟨q', hq'0, hq'⟩ := reach _ _ hp'R h _ (mul_ne_zero h20 hi) h1
      exact reach _ _ hpR (qinner_ne_zero_comm hpp) _ hq'0 hq'
  have cyc : ∀ b c, b ∈ R → c ∈ R → J.qsmul (q * cycleProd J p b c) p ∈ W := by
    intro b c hb hc
    have h3 := tr _ _ hpR _ (tr _ _ hc _ (tr _ _ hb _ hq))
    have e : 2 * ((2 * ((2 * (q * J.qinner b p)) * J.qinner c b)) * J.qinner p c) =
        2 * (2 * (2 * (q * cycleProd J p b c))) := by
      simp only [cycleProd]; noncomm_ring
    rw [e] at h3
    exact qsmul_two_mul_mem (qsmul_two_mul_mem (qsmul_two_mul_mem h3))
  have key : ∀ t : ℍ, J.qsmul (t * q) p ∈ W → snd t = 0 := by
    intro t ht
    by_contra hs
    set v := J.qsmul q p
    have hv : J.qsmul t v ∈ W := by rwa [← mul_qsmul]
    rw [qsmul_def] at hv
    have hJv : J v ∈ W := by
      have h1 : snd t • J v ∈ W := by
        have := W.sub_mem hv (W.smul_mem (fst t) hq)
        rwa [add_sub_cancel_left] at this
      have := W.smul_mem (snd t)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this
    have hmem : J v ∈ W ⊓ J.mapSubmodule W := ⟨hJv, J.map_mem_mapSubmodule hq⟩
    rw [hWJ, Submodule.mem_bot] at hmem
    have hv0 : ‖v‖ = 0 := by rw [← J.norm_map, hmem, norm_zero]
    rw [norm_qsmul] at hv0
    rcases mul_eq_zero.mp hv0 with h | h
    · exact hq0 (norm_eq_zero.mp h)
    · exact hp0 (norm_eq_zero.mp h)
  set m := cycleProd J p b c
  set m' := cycleProd J p b' c'
  have hs1 := key (q * m * q⁻¹)
    (by rw [mul_assoc _ q⁻¹, inv_mul_cancel₀ hq0, mul_one]; exact cyc b c hb hc)
  have hs2 := key (q * m' * q⁻¹)
    (by rw [mul_assoc _ q⁻¹, inv_mul_cancel₀ hq0, mul_one]; exact cyc b' c' hb' hc')
  have hcomm := commute_of_snd_eq_zero hs1 hs2
  apply hnc
  have h1 : q * m * q⁻¹ * (q * m' * q⁻¹) = q * (m * m') * q⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left₀ hq0]
  have h2 : q * m' * q⁻¹ * (q * m * q⁻¹) = q * (m' * m) * q⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left₀ hq0]
  have h3 := h1.symm.trans (hcomm.trans h2)
  exact mul_left_cancel₀ hq0 (mul_right_cancel₀ (inv_ne_zero hq0) h3)

end Complex

/-! ### Systems of quaternionic lines -/

section Lines

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}

omit [FiniteDimensional ℂ V] in
theorem qinner_frame {ι : Type*} {e : ι → V} (he : J.IsFrame e) [DecidableEq ι] (i j : ι) :
    J.qinner (e i) (e j) = if i = j then 1 else 0 := by
  rw [← frameCoeff_eq]; exact he.coeff_frame i j

/-- **Roots and a system of quaternionic lines.** If `G` permutes the quaternionic lines through
the vectors of a frame `e`, then `|⟨a, e_U⟩|² ∈ {0, 1/2, 1}` for every unit vector `a` whose
reflection lies in `G`. -/
theorem normSq_qinner_mem (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {e : 𝒲 → V} (he : J.IsFrame e) (hline : ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)})
    {a : V} (ha : ‖a‖ = 1) (haG : qreflIso J ha ∈ G) (U : 𝒲) :
    normSq (J.qinner a (e U)) = 0 ∨ normSq (J.qinner a (e U)) = 1 / 2 ∨
      normSq (J.qinner a (e U)) = 1 := by
  classical
  set g := qreflIso J ha
  have hU' : (U : Submodule ℂ V).map (linMap g) ∈ 𝒲 := h𝒲.map_mem _ ⟨g, haG, rfl⟩ U U.2
  set U' : 𝒲 := ⟨_, hU'⟩
  have hgU : g (e U) ∈ (U' : Submodule ℂ V) := by
    refine Submodule.mem_map_of_mem (f := linMap g) ?_
    rw [hline U]; exact Submodule.subset_span (Set.mem_insert _ _)
  rw [hline U'] at hgU
  obtain ⟨d, hd⟩ := exists_qsmul_of_mem_span hgU
  have hdn : normSq d = 1 := by
    have h1 : ‖g (e U)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he.norm_eq]
    rw [hd, norm_qsmul, he.norm_eq, mul_one] at h1
    rw [normSq_eq_norm_mul_self, h1, mul_one]
  set c := J.qinner a (e U)
  have hl : J.qinner (e U) (g (e U)) = ((1 - 2 * normSq c : ℝ) : ℍ) := by
    rw [show g (e U) = qrefl J a (e U) from qreflIso_apply ha _, qrefl, qinner_sub_right,
      qinner_qsmul_right, qinner_frame he, ite_eq_left rfl, J.qinner_comm a (e U), mul_assoc,
      self_mul_star]
    push_cast; rfl
  have hr : J.qinner (e U) (g (e U)) = d * (if U = U' then 1 else 0) := by
    rw [hd, qinner_qsmul_right, qinner_frame he]
  have hc0 : 0 ≤ normSq c := normSq_nonneg
  rw [hl] at hr
  by_cases hUU : U = U'
  · rw [ite_eq_left hUU, mul_one] at hr
    have := congrArg normSq hr
    rw [hdn, normSq_coe] at this
    have h' : (normSq c) * (normSq c - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h | h
    · left; exact h
    · right; right; linarith
  · rw [ite_eq_right hUU, mul_zero] at hr
    have := Quaternion.coe_injective (hr.trans Quaternion.coe_zero.symm)
    right; left; linarith

end Lines

/-! ### Lines through two coordinates -/

section Pairs

omit [FiniteDimensional ℂ V] in
theorem qinner_fcomb_eq_sum {k : ℕ} {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    (w : Fin k → ℍ) (v : V) : J.qinner (fcomb J f w) v = ∑ i, J.qinner (f i) v * star (w i) := by
  conv_lhs => rw [← hspan v]
  rw [fproj, qinner_fcomb_fcomb hf, cinner]

omit [FiniteDimensional ℂ V] in
theorem eq_coe_re {q : ℍ} (h : normSq q = q.re ^ 2) : q = (q.re : ℍ) := by
  rw [normSq_def'] at h
  have h1 : q.imI ^ 2 = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h2 : q.imJ ^ 2 = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have h3 : q.imK ^ 2 = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  ext <;> simp [pow_eq_zero_iff two_ne_zero |>.mp h1, pow_eq_zero_iff two_ne_zero |>.mp h2,
    pow_eq_zero_iff two_ne_zero |>.mp h3]

omit [FiniteDimensional ℂ V] in
theorem re_mul_star_mul (x y a b : ℍ) :
    (x * star a * star (y * star b)).re = (star a * b * (star y * x)).re := by
  simp only [star_mul, star_star, re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star,
    imK_star]
  ring

omit [FiniteDimensional ℂ V] in
/-- If `|x|² = |y|² = 1/2` and `|a|² = |b|² = 1/4`, and `|x ā + y b̄|² ∈ {0, 1/2, 1}`, then
`ā b ȳ x = ±1/8`. -/
theorem cycle_eq {x y a b : ℍ} (hx : normSq x = 1 / 2) (hy : normSq y = 1 / 2)
    (ha : normSq a = 1 / 4) (hb : normSq b = 1 / 4)
    (h : normSq (x * star a + y * star b) = 0 ∨ normSq (x * star a + y * star b) = 1 / 2 ∨
      normSq (x * star a + y * star b) = 1) :
    star a * b * (star y * x) = ((1 / 8 : ℝ) : ℍ) ∨
      star a * b * (star y * x) = ((-1 / 8 : ℝ) : ℍ) := by
  set q := star a * b * (star y * x)
  have hn : normSq (x * star a + y * star b) = 1 / 4 + 2 * q.re := by
    rw [normSq_add, re_mul_star_mul, _root_.map_mul, _root_.map_mul, normSq_star, normSq_star, hx,
      hy, ha, hb]
    ring
  have hq : normSq q = 1 / 64 := by
    simp only [q, _root_.map_mul, normSq_star, ha, hb, hx, hy]; norm_num
  have hle : q.re ^ 2 ≤ normSq q := by
    rw [normSq_def']; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  rw [hn] at h
  have hr : q.re = 1 / 8 ∨ q.re = -1 / 8 := by
    rcases h with h | h | h
    · right; linarith
    · left; linarith
    · exfalso
      have : q.re = 3 / 8 := by linarith
      rw [this, hq] at hle; norm_num at hle
  rcases hr with hr | hr
  · left; exact (eq_coe_re (by rw [hq, hr]; norm_num)).trans (by rw [hr])
  · right; exact (eq_coe_re (by rw [hq, hr]; norm_num)).trans (by rw [hr])

/-- **No line through two coordinates.** Let `f₁, …, f_k` (`k ≥ 2`) be an orthonormal frame
spanning `V`, and `X` a set of coordinate vectors containing the `eᵢ`, such that for all `l ≠ m`
there are `w, w' ∈ X` with `|w_l|² = |w_m|² = |w'_l|² = |w'_m|² = 1/4` and
`w̄_l w_m ≠ ± w̄'_l w'_m`. Then no unit vector `e` satisfies `|⟨fcomb w, e⟩|² ∈ {0, 1/2, 1}` for all
`w ∈ X`. -/
theorem not_forall_normSq_mem {k : ℕ} (hk : 2 ≤ k) {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    {X : Set (Fin k → ℍ)} (hcb : ∀ i, cbasis i ∈ X)
    (hpair : ∀ l m, l ≠ m → ∃ w ∈ X, ∃ w' ∈ X, normSq (w l) = 1 / 4 ∧ normSq (w m) = 1 / 4 ∧
      normSq (w' l) = 1 / 4 ∧ normSq (w' m) = 1 / 4 ∧ star (w l) * w m ≠ star (w' l) * w' m ∧
      star (w l) * w m ≠ -(star (w' l) * w' m))
    {e : V} (he : ‖e‖ = 1)
    (hN : ∀ w ∈ X, normSq (J.qinner (fcomb J f w) e) = 0 ∨
      normSq (J.qinner (fcomb J f w) e) = 1 / 2 ∨ normSq (J.qinner (fcomb J f w) e) = 1) :
    False := by
  classical
  set d : Fin k → ℍ := fun i => J.qinner (f i) e
  have hval : ∀ w, J.qinner (fcomb J f w) e = ∑ i, d i * star (w i) := fun w =>
    qinner_fcomb_eq_sum hf hspan w e
  have hNi : ∀ i, normSq (d i) = 0 ∨ normSq (d i) = 1 / 2 ∨ normSq (d i) = 1 := fun i => by
    have := hN _ (hcb i); rwa [fcomb_cbasis] at this
  have hsum : ∑ i, normSq (d i) = 1 := by
    have h := norm_fcomb_sq hf d
    rw [show fcomb J f d = fproj J f e from rfl, hspan, he, one_pow] at h
    exact h.symm
  have hd0 : ∀ i, normSq (d i) = 0 → d i = 0 := fun i h => normSq_eq_zero.mp h
  by_cases hA : ∃ l, normSq (d l) = 1
  · obtain ⟨l, hl⟩ := hA
    have hzero : ∀ i ≠ l, d i = 0 := by
      intro i hi
      have := Finset.add_sum_erase _ (fun i => normSq (d i)) (Finset.mem_univ l)
      rw [hsum, hl] at this
      have h0 : ∑ x ∈ Finset.univ.erase l, normSq (d x) = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg)] at h0
      exact hd0 i (h0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))
    obtain ⟨m, hm⟩ : ∃ m : Fin k, m ≠ l :=
      if h : l = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      else ⟨⟨0, by omega⟩, Ne.symm h⟩
    obtain ⟨w, hw, -, -, hwl, -, -, -, -, -⟩ := hpair l m hm.symm
    have h1 := hN w hw
    rw [hval, Finset.sum_eq_single l (fun i _ hi => by rw [hzero i hi, zero_mul]) (by simp),
      _root_.map_mul, normSq_star, hl, hwl] at h1
    norm_num at h1
  push Not at hA
  have hhalf : ∀ i, normSq (d i) = 0 ∨ normSq (d i) = 1 / 2 := fun i => by
    rcases hNi i with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hA i)
  set T := Finset.univ.filter (fun i => normSq (d i) ≠ 0)
  have hT : (T.card : ℝ) = 2 := by
    have : ∀ i, normSq (d i) = if i ∈ T then 1 / 2 else 0 := fun i => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hhalf i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  obtain ⟨l, m, hlm, hTlm⟩ := Finset.card_eq_two.mp (by exact_mod_cast hT)
  have hl : normSq (d l) = 1 / 2 := by
    have : l ∈ T := by rw [hTlm]; simp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (hhalf l).resolve_left this
  have hm : normSq (d m) = 1 / 2 := by
    have : m ∈ T := by rw [hTlm]; simp
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (hhalf m).resolve_left this
  have hval2 : ∀ w, J.qinner (fcomb J f w) e = d l * star (w l) + d m * star (w m) := by
    intro w
    rw [hval, Fintype.sum_eq_add l m hlm]
    intro i ⟨hil, him⟩
    have : i ∉ T := by rw [hTlm]; simp [hil, him]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
    rw [hd0 i this, zero_mul]
  obtain ⟨w, hw, w', hw', h1, h2, h3, h4, hne, hne'⟩ := hpair l m hlm
  have c1 := cycle_eq hl hm h1 h2 (by rw [← hval2]; exact hN w hw)
  have c2 := cycle_eq hl hm h3 h4 (by rw [← hval2]; exact hN w' hw')
  have hz : star (d m) * d l ≠ 0 := by
    refine mul_ne_zero (star_ne_zero.mpr fun h => ?_) fun h => ?_
    · rw [h, _root_.map_zero] at hm; norm_num at hm
    · rw [h, _root_.map_zero] at hl; norm_num at hl
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact hne (mul_right_cancel₀ hz (c1.trans c2.symm))
  · refine hne' (mul_right_cancel₀ hz ?_)
    rw [neg_mul, c1, c2, ← Quaternion.coe_neg]; congr 1; ring
  · refine hne' (mul_right_cancel₀ hz ?_)
    rw [neg_mul, c1, c2, ← Quaternion.coe_neg]; congr 1; ring
  · exact hne (mul_right_cancel₀ hz (c1.trans c2.symm))

end Pairs

/-! ### The criterion -/

/-- The product of the inner products around the triangle `p, b, c` of coordinate vectors. -/
noncomputable def ccycle {k : ℕ} (p b c : Fin k → ℍ) : ℍ := cinner b p * cinner c b * cinner p c

omit [FiniteDimensional ℂ V] in
theorem cinner_self_ne_zero {k : ℕ} {p : Fin k → ℍ} {i : Fin k} (hi : p i ≠ 0) :
    cinner p p ≠ 0 := by
  intro h
  simp only [cinner, self_mul_star, ← coe_finset_sum] at h
  have h0 := Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg)] at h0
  exact hi (normSq_eq_zero.mp (h0 i (Finset.mem_univ i)))

/-- **Primitivity of groups of coordinate systems.** Let `f` be an orthonormal frame of `k ≥ 3`
vectors spanning `V`, and `X` a set of coordinate vectors whose images `fcomb f w` are roots of
the symplectic reflection group `G` they generate. Suppose that `X` contains

* the coordinate vectors `eᵢ`,
* vectors `p, p'` with `⟨p, p'⟩ ≠ 0` such that `pᵢ ≠ 0` or `p'ᵢ ≠ 0` for every `i`, and vectors
  `b, c, b', c'` such that the products along the triangles `p, b, c` and `p, b', c'` do not
  commute, and
* for all `l < m` two vectors `w, w'` with `|w_l|² = |w_m|² = |w'_l|² = |w'_m|² = 1/4` and
  `w̄_l w_m ≠ ± w̄'_l w'_m`.

Then `G` acts primitively on `V`. -/
theorem isPrimitive_reflClosure {k : ℕ} (hk3 : 3 ≤ k) {f : Fin k → V}
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    {X : Set (Fin k → ℍ)} (hG : IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' X)))
    (hroots : fcomb J f '' X ⊆ roots2 J (reflClosure J (fcomb J f '' X)))
    (hcb : ∀ i, cbasis i ∈ X) {p p' : Fin k → ℍ} (hp : p ∈ X) (hp' : p' ∈ X)
    (hpp : cinner p p' ≠ 0) (hp0 : ∀ i, p i ≠ 0 ∨ p' i ≠ 0)
    {b c b' c' : Fin k → ℍ} (hb : b ∈ X) (hc : c ∈ X) (hb' : b' ∈ X) (hc' : c' ∈ X)
    (hnc : ccycle p b c * ccycle p b' c' ≠ ccycle p b' c' * ccycle p b c)
    (hpair : ∀ l m, l < m → ∃ w ∈ X, ∃ w' ∈ X, normSq (w l) = 1 / 4 ∧ normSq (w m) = 1 / 4 ∧
      normSq (w' l) = 1 / 4 ∧ normSq (w' m) = 1 / 4 ∧ star (w l) * w m ≠ star (w' l) * w' m ∧
      star (w l) * w m ≠ -(star (w' l) * w' m)) :
    IsPrimitive (linMaps (reflClosure J (fcomb J f '' X) : Set (V ≃ₗᵢ[ℂ] V))) := by
  classical
  have hpair' : ∀ l m, l ≠ m → ∃ w ∈ X, ∃ w' ∈ X, normSq (w l) = 1 / 4 ∧
      normSq (w m) = 1 / 4 ∧ normSq (w' l) = 1 / 4 ∧ normSq (w' m) = 1 / 4 ∧
      star (w l) * w m ≠ star (w' l) * w' m ∧ star (w l) * w m ≠ -(star (w' l) * w' m) := by
    intro l m hlm
    rcases lt_or_gt_of_ne hlm with h | h
    · exact hpair l m h
    · obtain ⟨w, hw, w', hw', h1, h2, h3, h4, hne, hne'⟩ := hpair m l h
      refine ⟨w, hw, w', hw', h2, h1, h4, h3, fun e => hne ?_, fun e => hne' ?_⟩
      · simpa [star_mul] using congrArg star e
      · simpa [star_mul] using congrArg star e
  set R := fcomb J f '' X
  have hnorm : ∀ a ∈ R, ‖a‖ = 1 := fun a ha => (hroots ha).1
  have hRG : ∀ a (ha : a ∈ R), qreflIso J (hnorm a ha) ∈ reflClosure J R := fun a ha =>
    Subgroup.subset_closure ⟨a, ha, qreflIso_apply _⟩
  have hfR : ∀ i, f i ∈ R := fun i => ⟨cbasis i, hcb i, fcomb_cbasis i⟩
  have hpf : ∀ i, J.qinner (f i) (fcomb J f p) ≠ 0 ∨ J.qinner (f i) (fcomb J f p') ≠ 0 :=
    fun i => by rw [qinner_fcomb hf, qinner_fcomb hf]; exact hp0 i
  have hpp' : J.qinner (fcomb J f p) (fcomb J f p') ≠ 0 := by rwa [qinner_fcomb_fcomb hf]
  have hframe : J.IsFrame f := ⟨orthonormal_frameVec hf, top_le_span_of_fproj hspan⟩
  have hdim : finrank ℂ V = 2 * k := by
    rw [finrank_eq_card_basis hframe.basis.toBasis, Fintype.card_sum, Fintype.card_fin]; omega
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ V)
  have hirr := isSymplecticallyIrreducible_reflClosure_of_two hnorm hspan hfR ⟨p, hp, rfl⟩
    ⟨p', hp', rfl⟩ hpp' hpf
  rcases classification hG hirr with hcx | h2 | ⟨𝒲, _, h𝒲, -, h3, e, -, -, he, hline, -⟩ |
      ⟨e₁, e₂, he, -⟩ | ⟨h4, -⟩ | hprim
  · exfalso
    refine not_isComplex hnorm hRG hspan hfR ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ hpp' hpf ⟨b, hb, rfl⟩
      ⟨c, hc, rfl⟩ ⟨b', hb', rfl⟩ ⟨c', hc', rfl⟩ ?_ hcx
    simpa only [cycleProd, ccycle, qinner_fcomb_fcomb hf] using hnc
  · omega
  · exfalso
    obtain ⟨U⟩ : Nonempty 𝒲 := Fintype.card_pos_iff.mp (by omega)
    exact not_forall_normSq_mem (by omega) hf hspan hcb hpair' (he.norm_eq U) fun w hw =>
      normSq_qinner_mem h𝒲 he hline (hnorm _ ⟨w, hw, rfl⟩) (hRG _ ⟨w, hw, rfl⟩) U
  · exfalso
    have : finrank ℂ V = 4 := by
      rw [finrank_eq_card_basis he.basis.toBasis, Fintype.card_sum, Fintype.card_fin]
    omega
  · omega
  · exact hprim

end SymplecticReflectionGroup
