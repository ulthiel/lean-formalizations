/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisTransfer

/-!
# Reflections of higher order and the axes

Let `r` be a reflection with root `b` and eigenvalue `ζ`, and let `z` be the axis of `b`. Then
`ρ(r)` fixes `z` and rotates `z^⊥` isoclinically by the angle of `ζ`:
`(ρ(r) y, y) = (z, y)² + Re ζ ((y, y) - (z, y)²)` (`IsQFrame.dot_rho_isQRoot`). This restricts
the orders of the reflections that can occur together with each system of axes of the reflections
of order two (`IsQFrame.axes_and_orders`). The file also shows that in dimension four every
symplectic reflection of a primitive group has order two, three or four
(`exists_isQRoot_of_dim_four`).

Both serve the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Submodule ComplexReflectionGroup UnitaryGroup QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

theorem _root_.SymplecticReflectionGroup.dot_sub_left (y y' z : Fin 5 → ℝ) :
    dot (y - y') z = dot y z - dot y' z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The inner products of `u = (0, v₁, …, v₅)`. -/
theorem _root_.SymplecticReflectionGroup.dot_cons {v : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) (i j : Fin 6) :
    dot ((Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) i) ((Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) j) =
      if i = 0 ∨ j = 0 then 0 else if i = j then 1 else 1 / 2 := by
  cases i using Fin.cases with
  | zero => simp [dot]
  | succ k =>
    cases j using Fin.cases with
    | zero => simp [dot]
    | succ l => simp [hv, Fin.succ_ne_zero]

theorem _root_.SymplecticReflectionGroup.zeta_sq_of_re_zero {ζ : ℂ} (hζ1 : ‖ζ‖ = 1)
    (hζ : ζ.re = 0) : ζ ^ 2 = -1 := by
  have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζ1, Complex.normSq_apply] at this; nlinarith
  (apply Complex.ext <;> simp [sq, hζ]); nlinarith

theorem _root_.SymplecticReflectionGroup.zeta_cube_of_re {ζ : ℂ} (hζ1 : ‖ζ‖ = 1)
    (hζ : ζ.re = -1 / 2) : ζ ^ 3 = 1 := by
  have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζ1, Complex.normSq_apply] at this; nlinarith
  have hy2 : ζ.im ^ 2 = 3 / 4 := by rw [hζ] at h1; linarith
  apply Complex.ext <;> simp [pow_succ, hζ]
  · linear_combination (3 / 2) * hy2
  · linear_combination (-ζ.im) * hy2

theorem _root_.SymplecticReflectionGroup.exists_ne_ne5 (i j : Fin 5) : ∃ l, l ≠ i ∧ l ≠ j := by
  obtain ⟨k, m, hkm, hki, hkj, hmi, hmj⟩ := exists_two_ne (Fin.castSucc i) (Fin.castSucc j)
  by_cases hk : k = Fin.last 5
  · subst hk
    refine ⟨m.castPred (fun h => hkm h.symm), fun h => hmi ?_, fun h => hmj ?_⟩ <;>
      rw [← h, Fin.castSucc_castPred]
  · refine ⟨k.castPred hk, fun h => hki ?_, fun h => hkj ?_⟩ <;> rw [← h, Fin.castSucc_castPred]

theorem _root_.SymplecticReflectionGroup.dot_e5_left (k : Fin 5) (y : Fin 5 → ℝ) :
    dot (e5 k) y = y k := by
  simp [dot, e5, Pi.single_apply]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {J : QuaternionicStructure V} {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

theorem IsQFrame.dot_axis_self {b : V} (hb : ‖b‖ = 1) :
    dot (axis (qcrd J a f b)) (axis (qcrd J a f b)) = 1 := by
  rw [h.dot_axis_unit hV hb hb]
  have : qangle J b b = 1 := by
    rw [qangle, inner_self_of_norm hb, inner_map_self]; simp
  rw [this]; norm_num

/-- **`ρ` of a reflection is an isoclinic rotation about the axis of its root.** -/
theorem IsQFrame.dot_rho_isQRoot {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ x, J (r x) = r (J x)) {b : V} {ζ : ℂ}
    (hq : IsQRoot J r b ζ) (y : Fin 5 → ℝ) :
    dot (rho (qmat J a f r) y) y = dot (axis (qcrd J a f b)) y ^ 2 +
      ζ.re * (dot y y - dot (axis (qcrd J a f b)) y ^ 2) := by
  set z := axis (qcrd J a f b)
  -- the unit case
  have unit : ∀ u, dot u u = 1 → dot (rho (qmat J a f r) u) u = dot z u ^ 2 +
      ζ.re * (1 - dot z u ^ 2) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := h.exists_unit_axis hV hu
    have hrx : ‖r x‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx]
    rw [← h.axis_map hV hr, h.dot_axis_unit hV hrx hx, h.dot_axis_unit hV hq.1 hx, qangle_comm,
      qangle_apply_self hq hx]
    ring
  by_cases hy : dot y y = 0
  · rw [eq_zero_of_dot_self hy]; simp [dot]
  have hpos : 0 < dot y y := by
    have h0 : 0 ≤ dot y y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd h1.symm hy
  have hl : √(dot y y) ^ 2 = dot y y := Real.sq_sqrt hpos.le
  have hl0 : √(dot y y) ≠ 0 := by positivity
  obtain ⟨u, lam, hu, rfl⟩ : ∃ u lam, dot u u = 1 ∧ y = lam • u := by
    refine ⟨(√(dot y y))⁻¹ • y, √(dot y y), ?_, by rw [smul_smul, mul_inv_cancel₀ hl0, one_smul]⟩
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, hl, inv_mul_cancel₀ hy]
  rw [_root_.map_smul, dot_smul_left, dot_smul_right, dot_smul_right, dot_smul_left,
    dot_smul_right, hu, unit u hu]
  ring

/-- **The trace of `ρ` of a reflection** in the standard basis: `1 + 4 Re ζ`. -/
theorem IsQFrame.sum_dot_rho {r : V ≃ₗᵢ[ℂ] V} (hr : ∀ x, J (r x) = r (J x)) {b : V} {ζ : ℂ}
    (hq : IsQRoot J r b ζ) : ∑ k, dot (rho (qmat J a f r) (e5 k)) (e5 k) = 1 + 4 * ζ.re := by
  simp only [h.dot_rho_isQRoot hV hr hq, dot_e5, ite_true]
  have hz := h.dot_axis_self hV hq.1
  set z := axis (qcrd J a f b)
  have hzk : ∀ k, dot z (e5 k) = z k := fun k => by simp [dot, e5, Pi.single_apply]
  simp only [hzk]
  simp only [dot, Fin.sum_univ_five] at hz ⊢
  linear_combination (1 - ζ.re) * hz

section Group

variable [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
  (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
  (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
include hprim hGJ

omit [FiniteDimensional ℂ V] [Finite G] hprim in
/-- `ρ(g)` maps the axes onto themselves. -/
theorem IsQFrame.exists_rho_eq_of_mem {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {y : Fin 5 → ℝ}
    (hy : y ∈ axisSet J a f G) : ∃ y' ∈ axisSet J a f G, rho (qmat J a f g) y' = y := by
  refine ⟨rho (qmat J a f ⇑(g⁻¹)) y, h.rho_mem_axisSet hV (G.inv_mem hg) hGJ hy, ?_⟩
  have c : (⇑g ∘ ⇑(g⁻¹) : V → V) = ⇑(LinearIsometryEquiv.refl ℂ V) := by
    funext x; simp
  rw [← h.rho_comp hV (hGJ g hg) (hGJ _ (G.inv_mem hg)), c, h.rho_refl hV]; rfl

omit [FiniteDimensional ℂ V] in
/-- **No reflections of order four with the axes `A₅`.** -/
theorem IsQFrame.false_of_a5Set {v₀ : Fin 5 → Fin 5 → ℝ}
    (hv₀ : ∀ k l, dot (v₀ k) (v₀ l) = if k = l then 1 else 1 / 2)
    (hY : axisSet J a f G = a5Set v₀) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) {b : V} {ζ : ℂ}
    (hq : IsQRoot J r b ζ) (hζ : ζ.re = 0) : False := by
  have hAx := (h.isAxisSystem hV hprim hGJ).angle
  -- `r²` is a reflection of order two with root `b`
  have hq2 := hq.pow 2
  rw [zeta_sq_of_re_zero hq.2.1 hζ] at hq2
  have hz : axis (qcrd J a f b) ∈ a5Set v₀ :=
    hY ▸ ⟨b, ⟨r ^ 2, G.pow_mem hrG 2, hq2⟩, rfl⟩
  obtain ⟨i, j, hij, hzij⟩ := hz
  obtain ⟨k, -, -, hki, hkj, -, -⟩ := exists_two_ne i j
  set u : Fin 6 → Fin 5 → ℝ := Fin.cons 0 v₀
  have hyY : u i - u k ∈ axisSet J a f G := hY ▸ ⟨i, k, Ne.symm hki, rfl⟩
  have hd : dot (axis (qcrd J a f b)) (u i - u k) = 1 / 2 := by
    rw [hzij, dot_sub_left, dot_sub_right, dot_sub_right, dot_cons hv₀, dot_cons hv₀,
      dot_cons hv₀, dot_cons hv₀]
    by_cases hi : i = 0
    · subst hi; simp [Ne.symm hij, hki, Ne.symm hkj]
    by_cases hj : j = 0
    · subst hj; simp [hi, Ne.symm hki, hkj]; norm_num
    by_cases hk : k = 0
    · subst hk; simp [hi, hj, Ne.symm hij]; norm_num
    simp [hi, hj, hk, Ne.symm hij, Ne.symm hki, Ne.symm hkj]; norm_num
  have hyy : dot (u i - u k) (u i - u k) = 1 := by
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_cons hv₀, dot_cons hv₀, dot_cons hv₀,
      dot_cons hv₀]
    by_cases hi : i = 0
    · subst hi; simp [hki]
    by_cases hk : k = 0
    · subst hk; simp [hi]
    simp [hi, hk, Ne.symm hki, hki]; norm_num
  have e := h.dot_rho_isQRoot hV (hGJ r hrG) hq (u i - u k)
  rw [hd, hyy, hζ] at e
  have hok := hAx _ (h.rho_mem_axisSet hV hrG hGJ hyY) _ hyY
  rw [e] at hok
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have s5p := Real.sqrt_nonneg 5
  rcases hok with h1 | h1 | h1 | h1 | h1 | h1 <;> norm_num at h1 <;> nlinarith

omit [FiniteDimensional ℂ V] [Finite G] hprim in
/-- An isometry of `ℝ⁵` preserving `B₅` preserves the vectors `±eₖ`. -/
theorem IsQFrame.rho_e5_mem {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5) (k : Fin 5) :
    rho (qmat J a f g) (e5 k) ∈ a1Set e5 := by
  have hek : e5 k ∈ axisSet J a f G := by
    rcases hY with e | e <;> rw [e]
    · exact ⟨k, 1, by norm_num, by rw [one_smul]⟩
    · exact Or.inl ⟨k, 1, by norm_num, by rw [one_smul]⟩
  have hm := h.rho_mem_axisSet hV hg hGJ hek
  rcases hY with e | e
  · rwa [e] at hm
  rw [e] at hm
  rcases hm with hm | ⟨i, j, hij, s, t, hs, ht, hm⟩
  · exact hm
  exfalso
  obtain ⟨l, hli, hlj⟩ := exists_ne_ne5 i j
  have hy' : s • e5 i + s • e5 l ∈ axisSet J a f G :=
    e ▸ Or.inr ⟨i, l, Ne.symm hli, s, s, hs, hs, rfl⟩
  obtain ⟨y, hy, hyy⟩ := h.exists_rho_eq_of_mem hV hGJ hg hy'
  have hd : dot (e5 k) y = 1 / 2 := by
    rw [← h.dot_rho hV (hGJ g hg), hyy, hm]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_e5,
      ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hli),
      ite_eq_right hlj.symm, ite_true]
    linear_combination hs
  rw [dot_e5_left] at hd
  rw [e] at hy
  rcases hy with ⟨m, s', hs', rfl⟩ | ⟨i', j', hij', s', t', hs', ht', rfl⟩
  · simp only [Pi.smul_apply, e5, Pi.single_apply, smul_eq_mul] at hd
    split_ifs at hd <;> nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, e5, Pi.single_apply, smul_eq_mul] at hd
    split_ifs at hd with h1 h2 h2
    · exact hij' (h1.symm.trans h2)
    all_goals nlinarith

omit [FiniteDimensional ℂ V] [Finite G] hprim in
/-- **No reflections of order three with the axes `A₁⁵` or `B₅`.** -/
theorem IsQFrame.false_of_e5 (hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) {b : V} {ζ : ℂ} (hq : IsQRoot J r b ζ)
    (hζ : ζ.re = -1 / 2) : False := by
  have hr := hGJ r hrG
  have hrr := hGJ (r * r) (G.mul_mem hrG hrG)
  have r3 : r ^ 3 = 1 := by
    have := hq.pow 3; rw [zeta_cube_of_re hq.2.1 hζ] at this; exact this.eq_one
  -- `ρ(r)³ = 1`
  have hρ3 : ∀ y, rho (qmat J a f r) (rho (qmat J a f r) (rho (qmat J a f r) y)) = y := by
    intro y
    have c1 : (⇑(r * r) : V → V) = ⇑r ∘ ⇑r := rfl
    have c2 : (⇑r ∘ ⇑(r * r) : V → V) = ⇑(LinearIsometryEquiv.refl ℂ V) := by
      funext x
      have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g x) r3
      simpa [pow_succ] using this
    have e1 := h.rho_comp hV hr hrr y
    have e2 := h.rho_comp hV hr hr y
    rw [c2, h.rho_refl hV, c1, e2] at e1
    exact e1.symm
  have hsum := h.sum_dot_rho hV hr hq
  rw [hζ] at hsum
  have hnn : ∀ k, 0 ≤ dot (rho (qmat J a f r) (e5 k)) (e5 k) := by
    intro k
    obtain ⟨l, s, hs, he⟩ := h.rho_e5_mem hV hGJ hrG hY k
    rw [he, dot_smul_left, dot_e5]
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h1 | h1
    · rw [show s = 1 by linarith]; split_ifs <;> norm_num
    · rw [show s = -1 by linarith]
      split_ifs with hlk
      · exfalso
        subst hlk
        have e3 := hρ3 (e5 l)
        rw [he, show s = -1 by linarith, neg_one_smul, _root_.map_neg, he,
          show s = -1 by linarith, neg_one_smul, neg_neg, he, show s = -1 by linarith,
          neg_one_smul] at e3
        have := congrArg (fun y => y l) e3
        simp [e5] at this
        linarith
      · norm_num
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hnn k
  linarith

end Group

end OrderThree

section Eigen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

/-- **Eigenvalues of symplectic reflections in dimension four.** Let `G` be a finite group of
unitary maps commuting with `J`, primitive on `V`, `dim_ℂ V = 4`. Every symplectic reflection in
`G` has a root `b` with eigenvalue `ζ = -1`, `Re ζ = -1/2` (order three) or `Re ζ = 0`
(order four). -/
theorem exists_isQRoot_of_dim_four {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : finrank ℂ V = 4)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) :
    ∃ b : V, ∃ ζ : ℂ, IsQRoot J r b ζ ∧ (ζ = -1 ∨ ζ.re = -1 / 2 ∨ ζ.re = 0) := by
  obtain ⟨h2, h5⟩ := orderOf_isSymplecticReflection_le_five hG (by omega) hrG (hGJ r hrG) hr
  obtain ⟨b, hb, ζ, hζ1, hζn, hrb, hrJb, hfix⟩ :=
    exists_root_of_isSymplecticReflection (hGJ r hrG) hr
  have hq : IsQRoot J r b ζ := isQRoot_of_root hb hζn hrb hrJb hfix
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; exact zero_ne_one hb
  have hpow : ∀ k, ζ ^ k = 1 ↔ r ^ k = 1 := fun k => by
    constructor
    · intro h; have := hq.pow k; rw [h] at this; exact this.eq_one
    · intro h
      have e := (hq.pow k).apply_root
      rw [h] at e
      have : (ζ ^ k - 1) • b = 0 := by rw [sub_smul, ← e, one_smul]; simp
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hb0)
  have hm : ζ ^ orderOf r = 1 := (hpow _).mpr (pow_orderOf_eq_one r)
  have hn : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζn, Complex.normSq_apply] at this; nlinarith
  refine ⟨b, ζ, hq, ?_⟩
  interval_cases hk : orderOf r
  · left
    have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hm
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1))
  · right; left
    have hP : ζ ^ 2 + ζ + 1 = 0 := by
      have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hm
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)
    have h1 := congrArg Complex.re hP
    have h2 := congrArg Complex.im hP
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.add_im,
      Complex.mul_im, Complex.one_im, Complex.zero_re, Complex.zero_im] at h1 h2
    by_contra hne
    have hx : 2 * ζ.re + 1 ≠ 0 := fun h => hne (by linarith)
    have hy : ζ.im = 0 := by
      have : ζ.im * (2 * ζ.re + 1) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_right hx
    have hx0 : ζ.re = 0 := by
      have : ζ.re * (2 * ζ.re + 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_right hx
    rw [hx0, hy] at hn; norm_num at hn
  · right; right
    have hζ2 : ζ ^ 2 ≠ 1 := fun h => by
      have := orderOf_dvd_of_pow_eq_one ((hpow 2).mp h)
      rw [hk] at this; norm_num at this
    have hsq : ζ ^ 2 = -1 := by
      have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hm
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ2))
    have h1 := congrArg Complex.re hsq
    have h2 := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re,
      Complex.neg_im, Complex.one_im] at h1 h2
    nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
  · exact (false_of_isQRoot_pow_five hG (by omega) hGJ hrG hq hm hζ1).elim

end Eigen

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- **Axes and reflection orders in dimension four.** For a finite group `G` of unitary maps
commuting with `J`, primitive on `V`, `dim_ℂ V = 4`, and any `v₀` with
`(v₀ᵢ, v₀ⱼ) = (1 + δᵢⱼ)/2`, there is a frame in which one of the following holds:
* there are no reflections of order two, and every symplectic reflection has order three;
* the axes are `A₁⁵` or `B₅` in the standard basis, and every symplectic reflection has
  order two or four;
* the axes are `A₅` in `v₀`, and every symplectic reflection has order two or three. -/
theorem IsQFrame.axes_and_orders {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {v₀ : Fin 5 → Fin 5 → ℝ}
    (hv₀ : ∀ k l, dot (v₀ k) (v₀ l) = if k = l then 1 else 1 / 2) :
    ∃ a' f' : V, IsQFrame J a' f' ∧
      ((axisSet J a' f' G = ∅ ∧ ∀ r ∈ G, IsSymplecticReflection (linMap r) →
          ∃ b ζ, IsQRoot J r b ζ ∧ ζ.re = -1 / 2) ∨
        ((axisSet J a' f' G = a1Set e5 ∨ axisSet J a' f' G = b5Set e5) ∧
          ∀ r ∈ G, IsSymplecticReflection (linMap r) →
            ∃ b ζ, IsQRoot J r b ζ ∧ (ζ = -1 ∨ ζ.re = 0)) ∨
        (axisSet J a' f' G = a5Set v₀ ∧ ∀ r ∈ G, IsSymplecticReflection (linMap r) →
          ∃ b ζ, IsQRoot J r b ζ ∧ (ζ = -1 ∨ ζ.re = -1 / 2))) := by
  obtain ⟨a', f', h', e⟩ := h.exists_frame_axisSet hV hprim hGJ hv₀
  refine ⟨a', f', h', ?_⟩
  have cases := fun {r} (hrG : r ∈ G) (hr : IsSymplecticReflection (linMap r)) =>
    exists_isQRoot_of_dim_four hprim hV hGJ hrG hr
  rcases e with e | e | e | e
  · refine Or.inl ⟨e, fun r hrG hr => ?_⟩
    obtain ⟨b, ζ, hq, hζ | hζ | hζ⟩ := cases hrG hr
    · exfalso
      subst hζ
      have : axis (qcrd J a' f' b) ∈ axisSet J a' f' G := ⟨b, ⟨r, hrG, hq⟩, rfl⟩
      rw [e] at this; exact this
    · exact ⟨b, ζ, hq, hζ⟩
    · exfalso
      have hq2 := hq.pow 2
      rw [zeta_sq_of_re_zero hq.2.1 hζ] at hq2
      have : axis (qcrd J a' f' b) ∈ axisSet J a' f' G := ⟨b, ⟨r ^ 2, G.pow_mem hrG 2, hq2⟩, rfl⟩
      rw [e] at this; exact this
  · refine Or.inr (Or.inl ⟨Or.inl e, fun r hrG hr => ?_⟩)
    obtain ⟨b, ζ, hq, hζ | hζ | hζ⟩ := cases hrG hr
    · exact ⟨b, ζ, hq, Or.inl hζ⟩
    · exact (h'.false_of_e5 hV hGJ (Or.inl e) hrG hq hζ).elim
    · exact ⟨b, ζ, hq, Or.inr hζ⟩
  · refine Or.inr (Or.inr ⟨e, fun r hrG hr => ?_⟩)
    obtain ⟨b, ζ, hq, hζ | hζ | hζ⟩ := cases hrG hr
    · exact ⟨b, ζ, hq, Or.inl hζ⟩
    · exact ⟨b, ζ, hq, Or.inr hζ⟩
    · exact (h'.false_of_a5Set hV hprim hGJ hv₀ e hrG hq hζ).elim
  · refine Or.inr (Or.inl ⟨Or.inr e, fun r hrG hr => ?_⟩)
    obtain ⟨b, ζ, hq, hζ | hζ | hζ⟩ := cases hrG hr
    · exact ⟨b, ζ, hq, Or.inl hζ⟩
    · exact (h'.false_of_e5 hV hGJ (Or.inr e) hrG hq hζ).elim
    · exact ⟨b, ζ, hq, Or.inr hζ⟩

end OrderThree

end SymplecticReflectionGroup
