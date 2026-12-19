/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoKP

/-!
# The row `O₃` of Cohen's Table II: the group `K`

Cohen [Coh80, Table II] lists `K = T` for the root system `O₃`. Its reflections generate
`o3Model` for the simplex `o3v`, and the axes of the roots are the differences `uᵢ - uⱼ` of the
vertices.

* A second simplex `o3w` has `u₁ - u₀ = e₀`, and the quaternion parts `tq r` of `u₂, …, u₅` are
  `-√6/4 + √2/4 (±i ± j ± k)` with an even number of minus signs. In `o3Model` for `o3w` an
  element with `g a = λ a` has `ρ(g) = ρ(diag(λ, μ)) = ±P_π`, and `π` fixes or swaps `0, 1`; the
  sum of the vertices gives `μ = ±λ`, so `q ↦ λ̄ q λ` permutes the `tq r`.
* Upper bound: `λ` is determined up to sign by the images of `tq 0`, `tq 1`, which are two
  distinct elements of a set of four; so `|K_a| ≤ 24`.
* Lower bound: `q ↦ t̄ q t` permutes the `tq r` for `t = i, j, ω`, so `T ≤ K_a`.
* All roots: an isometry maps `o3w` to `o3v`; its lift `u` has `K_{ua} = K_a = T`, and the axis
  of `ua` is `±(u₁ - u₀)`, which the group moves to every axis `±(uᵢ - uⱼ)`.

This checks an entry of the column `K` of Cohen's table (`CohenTableTwoK`). The computation is our
own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure Matrix Equiv

namespace SymplecticReflectionGroup

open OrderThree

/-! ### The adapted simplex -/

/-- The quaternion parts of the vertices `u₂, …, u₅` of `o3w`. -/
noncomputable def tq : Fin 4 → ℍ :=
  ![⟨-(Real.sqrt 2 * Real.sqrt 3) / 4, Real.sqrt 2 / 4, Real.sqrt 2 / 4, Real.sqrt 2 / 4⟩,
    ⟨-(Real.sqrt 2 * Real.sqrt 3) / 4, Real.sqrt 2 / 4, -Real.sqrt 2 / 4, -Real.sqrt 2 / 4⟩,
    ⟨-(Real.sqrt 2 * Real.sqrt 3) / 4, -Real.sqrt 2 / 4, Real.sqrt 2 / 4, -Real.sqrt 2 / 4⟩,
    ⟨-(Real.sqrt 2 * Real.sqrt 3) / 4, -Real.sqrt 2 / 4, -Real.sqrt 2 / 4, Real.sqrt 2 / 4⟩]

/-- The vertices `u₁, …, u₅` of a simplex with `u₁ - u₀ = e₀`. -/
noncomputable def o3w : Fin 5 → Fin 5 → ℝ :=
  ![mk5 1 0, mk5 (1 / 2) (tq 0), mk5 (1 / 2) (tq 1), mk5 (1 / 2) (tq 2), mk5 (1 / 2) (tq 3)]

theorem o3w_gram (k l : Fin 5) : dot (o3w k) (o3w l) = if k = l then 1 else 1 / 2 := by
  fin_cases k <;> fin_cases l <;> simp [dot, Fin.sum_univ_five, o3w, mk5, tq] <;> sqrt23

theorem uvec_o3w_one : uvec o3w 1 = mk5 1 0 := rfl

theorem uvec_o3w_ss (s : Fin 4) : uvec o3w s.succ.succ = mk5 (1 / 2) (tq s) := by
  fin_cases s <;> rfl

theorem exists_ss {m : Fin 6} (h0 : m ≠ 0) (h1 : m ≠ 1) : ∃ s : Fin 4, m = s.succ.succ := by
  fin_cases m
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem sum_uvec_o3w :
    ∑ k, uvec o3w k = mk5 3 ((-(Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℍ) := by
  rw [Fin.sum_univ_succ, uvec_zero, zero_add]
  simp only [uvec_succ]
  funext l
  fin_cases l <;> simp [Fin.sum_univ_five, o3w, mk5, tq] <;> ring

/-! ### Conjugations permuting the `tq r` -/

theorem tq_injective : Function.Injective tq := by
  have hs : 0 < Real.sqrt 2 := by positivity
  intro r s e
  have e1 := congrArg QuaternionAlgebra.imI e
  have e2 := congrArg QuaternionAlgebra.imJ e
  have e3 := congrArg QuaternionAlgebra.imK e
  fin_cases r <;> fin_cases s <;> simp [tq] at e1 e2 e3 ⊢ <;> linarith

/-- A quaternion commuting with `tq 0` and `tq 1` is real. -/
theorem real_of_comm_tq {z : ℍ} (h0 : z * tq 0 = tq 0 * z) (h1 : z * tq 1 = tq 1 * z) :
    z = (z.re : ℍ) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have a1 := congrArg QuaternionAlgebra.imI h0
  have a2 := congrArg QuaternionAlgebra.imJ h0
  have a3 := congrArg QuaternionAlgebra.imK h0
  have b1 := congrArg QuaternionAlgebra.imI h1
  have b2 := congrArg QuaternionAlgebra.imJ h1
  have b3 := congrArg QuaternionAlgebra.imK h1
  simp [tq] at a1 a2 a3 b1 b2 b3
  have e1 : Real.sqrt 2 * (z.imJ - z.imK) = 0 := by linarith
  have e2 : Real.sqrt 2 * (z.imI - z.imK) = 0 := by linarith
  have e3 : Real.sqrt 2 * (z.imJ + z.imK) = 0 := by linarith
  have f1 := (mul_eq_zero.mp e1).resolve_left hs
  have f2 := (mul_eq_zero.mp e2).resolve_left hs
  have f3 := (mul_eq_zero.mp e3).resolve_left hs
  ext <;> simp <;> linarith

theorem conj_iu_tq (r : Fin 4) : star (iu : ℍ) * tq r * iu = tq (![1, 0, 3, 2] r) := by
  fin_cases r <;> ext <;> simp [tq, val_iu', qI] <;> ring

theorem conj_ju_tq (r : Fin 4) : star (ju : ℍ) * tq r * ju = tq (![2, 3, 0, 1] r) := by
  fin_cases r <;> ext <;> simp [tq, val_ju] <;> ring

theorem conj_ωu_tq (r : Fin 4) : star (ωu : ℍ) * tq r * ωu = tq (![0, 2, 3, 1] r) := by
  fin_cases r <;> ext <;> simp [tq, val_ωu] <;> ring

theorem eq_of_conj_eq {u x y : ℍ} (hu : normSq u = 1) (e : star u * x * u = star u * y * u) :
    x = y := by
  have hu' : u * star u = 1 := by rw [Quaternion.self_mul_star, hu]; rfl
  calc x = (u * star u) * x * (u * star u) := by rw [hu']; simp
    _ = u * (star u * x * u) * star u := by noncomm_ring
    _ = u * (star u * y * u) * star u := by rw [e]
    _ = (u * star u) * y * (u * star u) := by noncomm_ring
    _ = y := by rw [hu']; simp

/-- A unit quaternion is determined up to sign by its conjugates of `tq 0` and `tq 1`. -/
theorem eq_or_eq_neg_of_conj_tq {x y : ℍ} (hx : normSq x = 1) (hy : normSq y = 1)
    (h0 : star x * tq 0 * x = star y * tq 0 * y) (h1 : star x * tq 1 * x = star y * tq 1 * y) :
    x = y ∨ x = -y := by
  have hx' : x * star x = 1 := by rw [Quaternion.self_mul_star, hx]; rfl
  have hy' : star y * y = 1 := by rw [Quaternion.star_mul_self, hy]; rfl
  have comm : ∀ w, star x * w * x = star y * w * y → x * star y * w = w * (x * star y) := by
    intro w e
    calc x * star y * w = x * star y * w * (y * star y) := by
          rw [Quaternion.self_mul_star, hy]; simp
      _ = x * (star y * w * y) * star y := by noncomm_ring
      _ = x * (star x * w * x) * star y := by rw [e]
      _ = (x * star x) * w * (x * star y) := by noncomm_ring
      _ = w * (x * star y) := by rw [hx', one_mul]
  have hz := real_of_comm_tq (comm _ h0) (comm _ h1)
  set r := (x * star y).re
  have hxy : x = (r : ℍ) * y := by
    rw [← hz, mul_assoc, hy', mul_one]
  have hr : r * r = 1 := by
    have := congrArg normSq hxy
    rw [map_mul, hx, hy, mul_one, normSq_coe] at this
    linarith [this]
  rcases mul_self_eq_one_iff.mp hr with e | e
  · left; rw [hxy, e]; simp
  · right; rw [hxy, e]; simp

/-- **`|K| ≤ 24`** if every element of `K` permutes the `tq r` by conjugation. -/
theorem card_le_of_conj_tq {K : Subgroup ℍˣ} [Finite K]
    (hK : ∀ u ∈ K, normSq (u : ℍ) = 1 ∧ ∀ r, ∃ s, star (u : ℍ) * tq r * u = tq s) :
    Nat.card K ≤ 24 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  set W : Finset ℍ := Finset.univ.image tq
  have hW : W.card = 4 := by rw [Finset.card_image_of_injective _ tq_injective]; rfl
  set F : K → ℍ × ℍ := fun u =>
    (star ((u : ℍˣ) : ℍ) * tq 0 * (u : ℍˣ), star ((u : ℍˣ) : ℍ) * tq 1 * (u : ℍˣ))
  have hmaps : ∀ u ∈ (Finset.univ : Finset K), F u ∈ W.offDiag := by
    intro u _
    obtain ⟨hn, hc⟩ := hK u u.2
    obtain ⟨s0, e0⟩ := hc 0
    obtain ⟨s1, e1⟩ := hc 1
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_image.mpr ⟨s0, Finset.mem_univ _, e0.symm⟩,
      Finset.mem_image.mpr ⟨s1, Finset.mem_univ _, e1.symm⟩, fun e => ?_⟩
    exact absurd (tq_injective (eq_of_conj_eq hn e)) (by decide)
  have hfib : ∀ b ∈ W.offDiag, (Finset.univ.filter (fun u => F u = b)).card ≤ 2 := by
    intro b _
    rcases (Finset.univ.filter (fun u => F u = b)).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
    · rw [h0]; simp
    refine (Finset.card_le_card_of_injOn (fun u : K => (u : ℍˣ))
      (t := {(u₀ : ℍˣ), -(u₀ : ℍˣ)}) ?_ (fun _ _ _ _ e => Subtype.ext e)).trans
      (Finset.card_le_two)
    intro u hu
    have e := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu₀).2.symm
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    simp only [F, Prod.mk.injEq] at e
    rcases eq_or_eq_neg_of_conj_tq (hK u u.2).1 (hK u₀ u₀.2).1 e.1 e.2 with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by rw [h]; rfl)
  have := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [Finset.offDiag_card, hW, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

/-! ### `K_a` in the adapted model -/

theorem mk5_sub_mk5 (c c' : ℝ) (q q' : ℍ) : mk5 c q - mk5 c' q' = mk5 (c - c') (q - q') := by
  funext l; fin_cases l <;> simp [mk5]

theorem pmat_sum_uvec {v : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) (π : Perm (Fin 6)) :
    pmat hv π (∑ k, uvec v k) = ∑ k, uvec v k - (6 : ℝ) • uvec v (π 0) := by
  rw [map_sum]
  simp only [pmat_uvec]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp π (fun k => uvec v k), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- If `μ` and `λ` are unit quaternions and `λ̄ c μ = ±c` for a real `c ≠ 0`, then `μ = ±λ`. -/
theorem eq_of_conj_real {l m : ℍ} (hl : normSq l = 1) {c : ℝ} (hc : c ≠ 0) {d : ℝ}
    (e : star l * (c : ℍ) * m = (d * c : ℝ)) : m = (d : ℍ) * l := by
  have hl' : l * star l = 1 := by rw [Quaternion.self_mul_star, hl]; rfl
  have e' : (c : ℍ) * (star l * m) = (c : ℍ) * (d : ℍ) := by
    rw [← mul_assoc, Quaternion.coe_commutes, e]; push_cast; exact Quaternion.coe_commutes d _
  have hc' : (c : ℍ) ≠ 0 := fun h0 => hc (by simpa using congrArg QuaternionAlgebra.re h0)
  have e'' := mul_left_cancel₀ hc' e'
  calc m = (l * star l) * m := by rw [hl', one_mul]
    _ = l * (star l * m) := by rw [mul_assoc]
    _ = (d : ℍ) * l := by rw [e'', Quaternion.coe_commutes]

/-- If `π` fixes `0, 1` and maps the vertex `u_{r+2}` to `ρ(diag(t, t)) u_{r+2}`, then
`ρ(diag(t, t)) = P_π`. -/
theorem rho_diag_mem_a5Group {t : ℍ} (ht : normSq t = 1) {π : Perm (Fin 6)}
    (hs : Perm.sign π = 1) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (hr : ∀ r : Fin 4, uvec o3w (π r.succ.succ) = mk5 (1 / 2) (star t * tq r * t)) :
    rho (diagQ t t) ∈ a5Group o3w_gram := by
  refine ⟨π, ?_⟩
  rw [hs, Units.val_one, Int.cast_one, one_smul]
  refine pmat_ext o3w_gram fun k => ?_
  rw [← uvec_succ (v := o3w) k, pmat_uvec, h0, uvec_zero, sub_zero]
  cases k using Fin.cases with
  | zero =>
    rw [show (0 : Fin 5).succ = 1 from rfl, h1, uvec_o3w_one, rho_dmat ht ht, mul_zero, zero_mul]
  | succ r => rw [uvec_o3w_ss, rho_dmat ht ht, hr]

/-- A permutation with `0 ↦ j`, `1 ↦ i` and prescribed sign. -/
theorem exists_perm_pair_sign {i j : Fin 6} (hij : i ≠ j) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ π : Perm (Fin 6), π 0 = j ∧ π 1 = i ∧ ((Perm.sign π : ℤ) : ℝ) * c = 1 := by
  set r := swap 0 j i
  have hr : r ≠ 0 := fun e => hij (by
    have := congrArg (swap 0 j) e
    rwa [swap_apply_self, swap_apply_left] at this)
  set σ := swap 0 j * swap 1 r
  have h0 : σ 0 = j := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by decide) hr.symm, swap_apply_left]
  have h1 : σ 1 = i := by rw [Perm.mul_apply, swap_apply_left, swap_apply_self]
  have h23 : ∀ k : Fin 6, k = 0 ∨ k = 1 → (σ * swap 2 3 : Perm (Fin 6)) k = σ k := by
    rintro k (rfl | rfl) <;> exact congrArg σ (swap_apply_of_ne_of_ne (by decide) (by decide))
  have hsw : Perm.sign (swap (2 : Fin 6) 3) = -1 := Perm.sign_swap (by decide)
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> rcases hc with rfl | rfl
  · exact ⟨σ, h0, h1, by rw [hs]; norm_num⟩
  · exact ⟨σ * swap 2 3, (h23 0 (Or.inl rfl)).trans h0, (h23 1 (Or.inr rfl)).trans h1,
      by rw [Perm.sign_mul, hs, hsw]; norm_num⟩
  · exact ⟨σ * swap 2 3, (h23 0 (Or.inl rfl)).trans h0, (h23 1 (Or.inr rfl)).trans h1,
      by rw [Perm.sign_mul, hs, hsw]; norm_num⟩
  · exact ⟨σ, h0, h1, by rw [hs]; norm_num⟩

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

section Simplex

variable {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.finite_o3Model : Finite (o3Model h hV hv) :=
  finite_rhoPre h hV ((Set.finite_range fun π : Perm (Fin 6) =>
    ((Perm.sign π : ℤ) : ℝ) • pmat hv π).subset fun _ ⟨π, e⟩ => ⟨π, e.symm⟩)

/-- `λ ∈ K_a(o3Model)` if `ρ(diag(λ, μ))` is a map `sign(π) P_π`. -/
theorem IsQFrame.mem_unitStab_o3Model {u : ℍˣ} {m : ℍ} (hl : normSq (u : ℍ) = 1)
    (hm : normSq m = 1) (hT : rho (diagQ u m) ∈ a5Group hv) : u ∈ unitStab J (o3Model h hV hv) a :=
  ⟨ofMat h hV _ (dmat_unitary hl hm), ⟨h.ofMat_comm hV _, by rw [h.qmat_ofMat hV]; exact hT⟩,
    h.ofMat_comm hV _, h.ofMat_dmat_a hV hl hm⟩

/-- Every map `sign(π) P_π` is `ρ` of an element of `o3Model`. -/
theorem IsQFrame.exists_mem_o3Model (π : Perm (Fin 6)) :
    ∃ g ∈ o3Model h hV hv, rho (qmat J a f g) = ((Perm.sign π : ℤ) : ℝ) • pmat hv π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, Subgroup.one_mem _, by rw [h.rho_one hV, pmat_one]; simp⟩
  | swap_mul τ i j hij ih =>
    obtain ⟨k, hk, ek⟩ := ih
    obtain ⟨c, hc1, hcz⟩ := h.exists_unit_axis hV (dot_uvec_sub_self hv hij)
    have e : rho (qmat J a f (qreflIso J hc1)) = negRefl (uvec v i - uvec v j) := by
      rw [h.rho_qreflIso hV hc1, hcz]
    have hr : qreflIso J hc1 ∈ o3Model h hV hv :=
      ⟨qreflIso_comm hc1, by show rho _ ∈ a5Group hv; rw [e]; exact negRefl_mem_a5Group hv hij⟩
    refine ⟨_ * k, Subgroup.mul_mem _ hr hk, ?_⟩
    rw [h.rho_mul hV hr.1 hk.1, ek, e, ← sign_smul_pmat_mul, pmat_swap hv hij, Perm.sign_swap hij]
    simp

end Simplex

omit [FiniteDimensional ℂ V] in
/-- **Upper bound.** For `λ ∈ K_a(o3Model o3w)` the map `q ↦ λ̄ q λ` permutes the `tq r`. -/
theorem IsQFrame.conj_tq_of_mem_unitStab {u : ℍˣ}
    (hu : u ∈ unitStab J (o3Model h hV o3w_gram) a) :
    normSq (u : ℍ) = 1 ∧ ∀ r, ∃ s, star (u : ℍ) * tq r * u = tq s := by
  obtain ⟨g, hg, hgJ, hga⟩ := hu
  obtain ⟨e, hl, hm⟩ := h.qmat_eq_dmat hV hgJ hga
  obtain ⟨π, hπ⟩ := (mem_o3Model h hV o3w_gram hgJ).mp hg
  rw [e] at hπ
  set μ := qmat J a f g 1 1
  refine ⟨hl, fun r => ?_⟩
  have hC : ∀ y, rho (diagQ u μ) y = ((Perm.sign π : ℤ) : ℝ) • pmat o3w_gram π y := fun y => by
    rw [hπ]; rfl
  set c₀ : ℝ := -(Real.sqrt 2 * Real.sqrt 3)
  have hc₀ : c₀ ≠ 0 := by
    have : 0 < Real.sqrt 2 * Real.sqrt 3 := by positivity
    simp only [c₀]; linarith
  have he0 : uvec o3w 1 - uvec o3w 0 =
      ((Perm.sign π : ℤ) : ℝ) • (uvec o3w (π 1) - uvec o3w (π 0)) := by
    rw [← pmat_sub o3w_gram, ← hC, uvec_zero, sub_zero, uvec_o3w_one, rho_dmat hl hm, mul_zero, zero_mul]
  have hS : mk5 3 (star (u : ℍ) * (c₀ : ℍ) * μ) =
      ((Perm.sign π : ℤ) : ℝ) • (mk5 3 (c₀ : ℍ) - (6 : ℝ) • uvec o3w (π 0)) := by
    rw [← rho_dmat hl hm, ← sum_uvec_o3w, hC, pmat_sum_uvec o3w_gram]
  have hr : mk5 (1 / 2) (star (u : ℍ) * tq r * μ) =
      ((Perm.sign π : ℤ) : ℝ) • (uvec o3w (π r.succ.succ) - uvec o3w (π 0)) := by
    rw [← rho_dmat hl hm, ← uvec_o3w_ss, hC, pmat_uvec o3w_gram]
  have hr0 : r.succ.succ ≠ (0 : Fin 6) := Fin.succ_ne_zero _
  have hr1 : r.succ.succ ≠ (1 : Fin 6) := fun e => Fin.succ_ne_zero r (Fin.succ_injective _ e)
  have h10 : (1 : Fin 6) ≠ 0 := by decide
  rcases Int.units_eq_one_or (Perm.sign π) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_smul] at he0 hS hr
    obtain ⟨h1, h0⟩ := eq_of_uvec_sub_eq o3w_gram h10 (fun e => h10 (π.injective e)) he0
    rw [← h0, uvec_zero] at hS hr
    simp only [smul_zero, sub_zero] at hS hr
    have hμ : μ = ((1 : ℝ) : ℍ) * u :=
      eq_of_conj_real hl hc₀ (by rw [one_mul]; exact (mk5_inj hS).2)
    obtain ⟨t, ht⟩ := exists_ss (m := π r.succ.succ) (fun e => hr0 (π.injective (e.trans h0)))
      (fun e => hr1 (π.injective (e.trans h1)))
    rw [ht, uvec_o3w_ss] at hr
    refine ⟨t, ?_⟩
    rw [← (mk5_inj hr).2, hμ]; simp
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]
      at he0 hS hr
    obtain ⟨h1, h0⟩ := eq_of_uvec_sub_eq o3w_gram h10 (fun e => h10 (π.injective e.symm)) he0
    rw [← h1, uvec_o3w_one] at hS hr
    have e6 : (6 : ℝ) • mk5 1 0 - mk5 3 (c₀ : ℍ) = mk5 3 (((-1) * c₀ : ℝ) : ℍ) := by
      funext l; fin_cases l <;> simp [mk5]; norm_num
    rw [e6] at hS
    have hμ : μ = ((-1 : ℝ) : ℍ) * u := eq_of_conj_real hl hc₀ (mk5_inj hS).2
    obtain ⟨t, ht⟩ := exists_ss (m := π r.succ.succ) (fun e => hr1 (π.injective (e.trans h0)))
      (fun e => hr0 (π.injective (e.trans h1)))
    rw [ht, uvec_o3w_ss, mk5_sub_mk5] at hr
    refine ⟨t, ?_⟩
    have e2 := (mk5_inj hr).2
    rw [hμ] at e2
    have : star (u : ℍ) * tq r * u = -(star (u : ℍ) * tq r * (((-1 : ℝ) : ℍ) * u)) := by
      push_cast; noncomm_ring
    rw [this, e2]; simp

/-- **`K_a = T` in the adapted model.** -/
theorem IsQFrame.unitStab_o3w : unitStab J (o3Model h hV o3w_gram) a = cohenT := by
  have := h.finite_o3Model hV o3w_gram
  have : Finite (unitStab J (o3Model h hV o3w_gram) a) := finite_unitStab fun h0 => by
    have := h.norm_a; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hge : cohenT ≤ unitStab J (o3Model h hV o3w_gram) a := cohenT_le
    (h.mem_unitStab_o3Model hV o3w_gram normSq_iu normSq_iu (rho_diag_mem_a5Group normSq_iu
      (π := swap 2 3 * swap 4 5)
      (by rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl)
      (by decide) (by decide) fun r => by
        rw [show (swap 2 3 * swap 4 5 : Perm (Fin 6)) r.succ.succ = ((![1, 0, 3, 2] : Fin 4 → Fin 4) r).succ.succ by
          revert r; decide, uvec_o3w_ss, conj_iu_tq]))
    (h.mem_unitStab_o3Model hV o3w_gram normSq_ju normSq_ju (rho_diag_mem_a5Group normSq_ju
      (π := swap 2 4 * swap 3 5)
      (by rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl)
      (by decide) (by decide) fun r => by
        rw [show (swap 2 4 * swap 3 5 : Perm (Fin 6)) r.succ.succ = ((![2, 3, 0, 1] : Fin 4 → Fin 4) r).succ.succ by
          revert r; decide, uvec_o3w_ss, conj_ju_tq]))
    (h.mem_unitStab_o3Model hV o3w_gram normSq_ωu normSq_ωu (rho_diag_mem_a5Group normSq_ωu
      (π := swap 3 4 * swap 4 5)
      (by rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl)
      (by decide) (by decide) fun r => by
        rw [show (swap 3 4 * swap 4 5 : Perm (Fin 6)) r.succ.succ = ((![0, 2, 3, 1] : Fin 4 → Fin 4) r).succ.succ by
          revert r; decide, uvec_o3w_ss, conj_ωu_tq]))
  exact (Subgroup.eq_of_le_of_card_ge hge (by
    rw [card_cohenT]; exact card_le_of_conj_tq fun u hu => h.conj_tq_of_mem_unitStab hV hu)).symm

omit [FiniteDimensional ℂ V] h hV in
/-- Conjugation by `u` carries `K_a(G')` to `K_{ua}(G)` if it maps `G'` onto `G`. -/
theorem unitStab_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {u : V ≃ₗᵢ[ℂ] V}
    (huJ : ∀ x, J (u x) = u (J x)) (h1 : ∀ g ∈ G, u⁻¹ * g * u ∈ G')
    (h2 : ∀ g ∈ G', u * g * u⁻¹ ∈ G) (a : V) : unitStab J G (u a) = unitStab J G' a := by
  have huJ' := commJ_inv huJ
  have hmul : ∀ x, u⁻¹ (u x) = x := fun x => by
    show (u⁻¹ * u) x = x; rw [inv_mul_cancel]; rfl
  ext t
  constructor
  · rintro ⟨g, hg, hgJ, hga⟩
    refine ⟨u⁻¹ * g * u, h1 g hg, commJ_mul (commJ_mul huJ' hgJ) huJ, ?_⟩
    show u⁻¹ (g (u a)) = J.qsmul t a
    rw [hga, map_qsmul J _ huJ', hmul]
  · rintro ⟨g, hg, hgJ, hga⟩
    refine ⟨u * g * u⁻¹, h2 g hg, commJ_mul (commJ_mul huJ hgJ) huJ', ?_⟩
    show u (g (u⁻¹ (u a))) = J.qsmul t (u a)
    rw [hmul, hga, map_qsmul J _ huJ]

/-- **Change of simplex.** If `w₀ = e₀`, an isometry maps the simplex `w` to `v`; its lift `u`
has `ua` with axis `±v₀`, and conjugation by `u` maps `o3Model w` onto `o3Model v`. -/
theorem IsQFrame.exists_conj_o3Model {v w : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
    (hw : ∀ k l, dot (w k) (w l) = if k = l then 1 else 1 / 2) (hw0 : w 0 = e5 0) :
    ∃ u : V ≃ₗᵢ[ℂ] V, (∀ x, J (u x) = u (J x)) ∧
      (∃ c : ℝ, (c = 1 ∨ c = -1) ∧ axis (qcrd J a f (u a)) = c • v 0) ∧
      (∀ g ∈ o3Model h hV hv, u⁻¹ * g * u ∈ o3Model h hV hw) ∧
      (∀ g ∈ o3Model h hV hw, u * g * u⁻¹ ∈ o3Model h hV hv) := by
  obtain ⟨T, hT, hTw⟩ := exists_isometry_of_gram (linearIndependent_of_gramA hw)
    (fun k l => by rw [hv, hw])
  have hTu : ∀ n, T (uvec w n) = uvec v n := fun n => by
    cases n using Fin.cases with
    | zero => rw [uvec_zero, uvec_zero, _root_.map_zero]
    | succ k => rw [uvec_succ, uvec_succ, hTw]
  have hTP : ∀ π y, T (pmat hw π y) = pmat hv π (T y) := fun π y => by
    have : T ∘ₗ pmat hw π = pmat hv π ∘ₗ T := pmat_ext hw fun k => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← uvec_succ (v := w) k, pmat_uvec, map_sub,
        hTu, hTu, hTu, pmat_uvec]
    exact LinearMap.congr_fun this y
  obtain ⟨u, huJ, -, c, hc, e⟩ := h.exists_rho_eq hV T hT
  have hc' : c = 1 ∨ c = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact hc)
  have hu : ∀ y, rho (qmat J a f u) y = c • T y := fun y => by
    rw [e, smul_smul, ← sq, hc, one_smul]
  have hρ : ∀ g k : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) → (∀ x, J (k x) = k (J x)) →
      ∀ y, rho (qmat J a f ⇑(g * k)) y = rho (qmat J a f g) (rho (qmat J a f k) y) :=
    fun g k hg hk y => h.rho_comp hV hg hk y
  have huJ' := commJ_inv huJ
  have hid : ∀ y, rho (qmat J a f ⇑(1 : V ≃ₗᵢ[ℂ] V)) y = y := fun y => by rw [h.rho_one hV]; rfl
  have hinv1 : ∀ y, rho (qmat J a f u) (rho (qmat J a f ⇑u⁻¹) y) = y := fun y => by
    rw [← hρ u u⁻¹ huJ huJ', mul_inv_cancel, hid]
  have hinv2 : ∀ y, rho (qmat J a f ⇑u⁻¹) (rho (qmat J a f u) y) = y := fun y => by
    rw [← hρ u⁻¹ u huJ' huJ, inv_mul_cancel, hid]
  have hmul : ∀ x, u⁻¹ (u x) = x := fun x => by
    show (u⁻¹ * u) x = x; rw [inv_mul_cancel]; rfl
  have hcomm : ∀ (s : ℝ) (π : Perm (Fin 6)) y,
      (s • pmat hv π) (rho (qmat J a f u) y) = rho (qmat J a f u) ((s • pmat hw π) y) := by
    intro s π y
    rw [hu, hu, LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_smul, _root_.map_smul, hTP]
    exact smul_comm _ _ _
  refine ⟨u, huJ, ⟨c, hc', ?_⟩, fun g hg => ?_, fun g hg => ?_⟩
  · rw [h.axis_map hV huJ, h.qcrd_a,
      show axis ![(1 : ℍ), 0] = e5 0 by
        funext l; fin_cases l <;> norm_num [axis, e5, Pi.single_apply, normSq_def'],
      hu, ← hw0, hTw]
  · have hgJ := hg.1
    obtain ⟨π, hπ⟩ := (mem_o3Model h hV hv hgJ).mp hg
    have hJ : ∀ x, J ((u⁻¹ * g * u) x) = (u⁻¹ * g * u) (J x) :=
      commJ_mul (commJ_mul huJ' hgJ) huJ
    refine (mem_o3Model h hV hw hJ).mpr ⟨π, LinearMap.ext fun y => ?_⟩
    rw [hρ _ _ (commJ_mul huJ' hgJ) huJ, hρ _ _ huJ' hgJ, hπ, hcomm, hinv2]
  · have hgJ := hg.1
    obtain ⟨π, hπ⟩ := (mem_o3Model h hV hw hgJ).mp hg
    have hJ : ∀ x, J ((u * g * u⁻¹) x) = (u * g * u⁻¹) (J x) :=
      commJ_mul (commJ_mul huJ hgJ) huJ'
    refine (mem_o3Model h hV hv hJ).mpr ⟨π, LinearMap.ext fun y => ?_⟩
    rw [hρ _ _ (commJ_mul huJ hgJ) huJ', hρ _ _ huJ hgJ, hπ, ← hcomm, hinv1]

/-- If `w₀ = e₀`, there is a unit vector `b` with axis `±v₀` and
`K_b(o3Model v) = K_a(o3Model w)`. -/
theorem IsQFrame.exists_unitStab_o3Model_eq {v w : Fin 5 → Fin 5 → ℝ}
    (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
    (hw : ∀ k l, dot (w k) (w l) = if k = l then 1 else 1 / 2) (hw0 : w 0 = e5 0) :
    ∃ b : V, ‖b‖ = 1 ∧ (∃ c : ℝ, (c = 1 ∨ c = -1) ∧ axis (qcrd J a f b) = c • v 0) ∧
      unitStab J (o3Model h hV hv) b = unitStab J (o3Model h hV hw) a := by
  obtain ⟨u, huJ, hax, h1, h2⟩ := h.exists_conj_o3Model hV hv hw hw0
  exact ⟨u a, by rw [LinearIsometryEquiv.norm_map, h.norm_a], hax, unitStab_conj huJ h1 h2 a⟩

/-- The roots of `O₃` lie in the line orbit of every unit vector with axis `±o3v 0`. -/
theorem lineOrbit_cohenO3 {b : V} (hb : ‖b‖ = 1) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hbax : axis (qcrd J a f b) = c • o3v 0) {x : Fin 2 → ℍ} (hx : x ∈ cohenO3) {v : V}
    (hv : qcrd J a f v = cconj x) : LineOrbit J (o3Model h hV o3v_gram) b v ∧ v ≠ 0 := by
  obtain ⟨i, j, hij, hz⟩ := exists_zax_o3 hx
  have hN := nsq_ne_zero_of_o3 hx
  obtain ⟨π, hπ0, hπ1, hs⟩ := exists_perm_pair_sign hij hc
  obtain ⟨g, hg, hr⟩ := h.exists_mem_o3Model hV o3v_gram π
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hv0 : v ≠ 0 := fun e => hN (by rw [← hn, e, norm_zero]; norm_num)
  have hax : axis (cconj x) = nsq (cconj x) • zax (cconj x) := by
    rw [zax, smul_smul, mul_inv_cancel₀ hN, one_smul]
  refine ⟨h.lineOrbit_of_rho hV hb hg hg.1 (by
    rw [hv, hr, hbax, hn, hax, hz, LinearMap.smul_apply, _root_.map_smul,
      show o3v 0 = uvec o3v 1 - uvec o3v 0 by rw [uvec_zero, sub_zero]; rfl, pmat_sub, hπ0, hπ1,
      smul_smul ((Perm.sign π : ℤ) : ℝ) c, hs, one_smul]), hv0⟩

/-- **`K` for the roots of `O₃`** [Coh80, Table II]: for every root `x` of `O₃` and every
`v` with coordinates `x̄`, the group `K_v` is conjugate to `T`. -/
theorem unitStab_cohenO3 {x : Fin 2 → ℍ} (hx : x ∈ cohenO3) {v : V}
    (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (unitStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenO3 cohenT (cyclicQ 2)))) v).map
        (MulAut.conj s).toMonoidHom = cohenT := by
  rw [reflClosure_cohenO3 h hV]
  obtain ⟨b, hb, ⟨c, hc, hbax⟩, hK⟩ := h.exists_unitStab_o3Model_eq hV o3v_gram o3w_gram
    (by funext l; fin_cases l <;> simp [o3w, mk5, e5])
  rw [h.unitStab_o3w hV] at hK
  obtain ⟨hO, hv0⟩ := lineOrbit_cohenO3 h hV hb hc hbax hx hv
  obtain ⟨n, hn'⟩ := hO.unitStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [hK]; ext; simp)

end OrderThree

end SymplecticReflectionGroup
