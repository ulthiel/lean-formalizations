/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoKT
public import Ulthiel.SymplecticReflectionGroup.Classification.MonomialUniqueness

/-!
# The row `Q` of Cohen's Table II: `K = D₃`

For the system `Q` the group `K_a` of a root `a` [Coh80, Notation 1.7] is Cohen's dicyclic group
`D₃` of order `12` [Coh80, Table II].

* Upper bound: `λ e₀` is integral over the order `qOrder` of `Q`; the vector `(1/2, 1/2, y)` of the
  base then gives `λ ∈ qOrder`, and `qOrder` has exactly `12` units.
* Lower bound: `i` and an element `y` of order `3` with `iy ≠ yi` lie in `K`. By the classification
  of finite subgroups of `ℍˣ` the group `K` is then conjugate to `D_m` with `3 ∣ m` and `4m ≤ 12`.
* All roots: pairs of roots with `|⟨a, b⟩|² = 1/4` connect every root line to the line of `e₀`.

This checks an entry of the column `K` of Cohen's table (`CohenTableTwoK`). The computation is our
own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### The units of `qOrder` -/

/-- The integer coordinates of the twelve units of `qOrder`. -/
def qUnitCoords : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, -1, 1, 0),
    (0, 1, -1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 0, -1), (-1, 0, 0, -1)}

theorem qint_coords_of_normSq {a b c d : ℤ} (h : normSq (qint a b c d) = 1) :
    (a, b, c, d) ∈ qUnitCoords := by
  have hz : (2 * a - d) ^ 2 + (2 * b + c) ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 = 4 := by
    rw [normSq_def'] at h
    simp only [qint] at h
    have h6 := sqrt6_sq
    have : (((2 * a - d) ^ 2 + (2 * b + c) ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 : ℤ) : ℝ) = 4 := by
      push_cast; nlinarith
    exact_mod_cast this
  have hc : c ^ 2 ≤ 1 := by nlinarith
  have hd : d ^ 2 ≤ 1 := by nlinarith
  have hc' : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hd' : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have ha : (2 * a - d) ^ 2 ≤ 4 := by nlinarith
  have hb : (2 * b + c) ^ 2 ≤ 4 := by nlinarith
  have ha' : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb' : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a0, a1⟩ := ha'; obtain ⟨b0, b1⟩ := hb'; obtain ⟨c0, c1⟩ := hc'; obtain ⟨d0, d1⟩ := hd'
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first | decide | (exfalso; norm_num at hz)

open Classical in
/-- The twelve units of `qOrder`. -/
noncomputable def qUnits : Finset ℍ :=
  qUnitCoords.image fun t => qint t.1 t.2.1 t.2.2.1 t.2.2.2

open Classical in
theorem mem_qUnits {x : ℍ} (hx : x ∈ qOrder) (hn : normSq x = 1) : x ∈ qUnits := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact Finset.mem_image.2 ⟨(a, b, c, d), qint_coords_of_normSq hn, rfl⟩

open Classical in
theorem card_qUnits_le : qUnits.card ≤ 12 :=
  Finset.card_image_le.trans (by decide)

/-! ### Two elements of `K` -/

theorem star_qy_mul_qy : star qy * qy = ((1 / 2 : ℝ) : ℍ) := by
  rw [Quaternion.star_mul_self, normSq_qy]

theorem phC4_normSq {u : ℍ} (hu : u ∈ phC4) : normSq u = 1 := isPhaseGroup_phC4.normSq_eq u hu

theorem rYv_mem_qSet {w : ℍ} (hw : w ∈ phC4) : rYv (w * qy) ∈ qSet := by
  refine ⟨1, normSq.map_one, Or.inr (Or.inr ⟨(finRotate 3).symm, 1, Or.inl rfl, w, hw, ?_⟩)⟩
  funext j
  fin_cases j <;> simp [rYv]

theorem sum_normSq_rYv_qy {w : ℍ} (hw : normSq w = 1) : ∑ i, normSq (rYv (w * qy) i) = 1 := by
  simp [Fin.sum_univ_three, rYv, hw, normSq_qy, normSq_coe]; norm_num

/-- `2 q̄ (-i) q` for the entry `q = y` of `Q`. -/
noncomputable def xQ : ℍ := ⟨0, 1 / 2, -(Real.sqrt 6 / 4), -(Real.sqrt 6 / 4)⟩
/-- `i · 2 q̄ (-i) q`, an element of order `3`. -/
noncomputable def yQ : ℍ := ⟨-1 / 2, 0, Real.sqrt 6 / 4, -(Real.sqrt 6 / 4)⟩

theorem sqrt6_cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by
  rw [pow_succ, sqrt6_sq]

theorem two_star_qy_mul : 2 * star qy * (-qI * qy) = xQ := by
  have h6 := sqrt6_sq
  rw [two_coe]
  ext <;> simp [qy, xQ, qI] <;> ring_nf; rw [h6]; norm_num

theorem qI_mul_xQ : qI * xQ = yQ := by
  ext <;> simp [xQ, yQ, qI]; norm_num

theorem normSq_yQ : normSq yQ = 1 := by
  have h6 := sqrt6_sq
  rw [normSq_def']; simp only [yQ]; nlinarith

theorem normSq_xQ : normSq xQ = 1 := by
  have h6 := sqrt6_sq
  rw [normSq_def']; simp only [xQ]; nlinarith

noncomputable def xU : ℍˣ := Units.mk0 xQ (ne_zero_of_normSq normSq_xQ)
noncomputable def yU : ℍˣ := Units.mk0 yQ (ne_zero_of_normSq normSq_yQ)

theorem yU_eq : yU = iu * xU := Units.ext (by
  rw [Units.val_mul, val_iu', yU, xU, Units.val_mk0, Units.val_mk0, qI_mul_xQ])

theorem yU_pow_three : yU ^ 3 = 1 := by
  have h6 := sqrt6_sq
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, yU, Units.val_mk0, Units.val_one, pow_succ, pow_two]
  have h63 := sqrt6_cube
  ext <;> simp [yQ] <;> ring_nf <;> (try rw [h6]) <;> (try rw [h63]) <;> ring_nf

theorem yU_ne_one : yU ≠ 1 := fun h => by
  have := congrArg (fun u : ℍˣ => (u : ℍ).re) h
  simp [yU, yQ] at this; norm_num at this

theorem iu_mul_yU_ne : iu * yU ≠ yU * iu := fun h => by
  have := congrArg (fun u : ℍˣ => (u : ℍ).imJ) h
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  simp [yU, yQ, val_iu', qI] at this
  exact h6 (by linarith)

section ElementsQ

variable [FiniteDimensional ℂ V] {f : Fin 3 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem iu_mem_unitStab_qSet :
    iu ∈ unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0)) := by
  have hv : -qI ∈ phC4 := by simp [phC4]
  have hn : normSq (-qI) = 1 := phC4_normSq hv
  refine mem_unitStab_of_chain hf (pv_mem_coordSet3 (by decide) (Or.inl rfl : (1 : ℍ) ∈ phC4))
    (pv_mem_coordSet3 (by decide) hv) (sum_normSq_pv01 normSq.map_one) (sum_normSq_pv01 hn) ?_
  rw [crefl_pv_chain hn, val_iu', star_neg, show star qI = -qI by ext <;> simp [qI], neg_neg]

theorem xU_mem_unitStab_qSet :
    xU ∈ unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0)) := by
  have hv : -qI ∈ phC4 := by simp [phC4]
  have h1 := rYv_mem_qSet (Or.inl rfl : (1 : ℍ) ∈ phC4)
  rw [one_mul] at h1
  have n1 := sum_normSq_rYv_qy (w := 1) normSq.map_one
  rw [one_mul] at n1
  refine mem_unitStab_of_chain hf h1 (rYv_mem_qSet hv) n1 (sum_normSq_rYv_qy (phC4_normSq hv)) ?_
  rw [crefl_rYv_chain star_qy_mul_qy, xU, Units.val_mk0, two_star_qy_mul]

theorem yU_mem_unitStab_qSet :
    yU ∈ unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0)) := by
  rw [yU_eq]; exact mul_mem (iu_mem_unitStab_qSet hf) (xU_mem_unitStab_qSet hf)

end ElementsQ

/-! ### `K = D₃` -/

theorem re_coe_mul_qk_pow_three (c : ℂ) : ((((c : ℍ) * qk) ^ 3 : ℍ)).re = 0 := by
  simp [pow_succ, qk]

theorem mem_map_conj {K : Subgroup ℍˣ} {r x : ℍˣ} (hx : x ∈ K) :
    r * x * r⁻¹ ∈ K.map (MulAut.conj r).toMonoidHom :=
  ⟨x, hx, by simp [MulAut.conj_apply]⟩

/-- A finite group of unit quaternions with at most `12` elements, containing elements `z` and
`y` with `y` of order `3` and `zy ≠ yz`, is conjugate to `D₃`. -/
theorem conj_dicyclicQ_three (K : Subgroup ℍˣ) [Finite K] (hcard : Nat.card K ≤ 12)
    {y z : ℍˣ} (hi : z ∈ K) (hy : y ∈ K) (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1) (hiy : z * y ≠ y * z) :
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = dicyclicQ 3 := by
  have hinj : ∀ r : ℍˣ, Function.Injective (MulAut.conj r).toMonoidHom := fun r _ _ h =>
    (MulAut.conj r).injective h
  rcases finite_subgroup_quaternion K with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | h
  · exfalso
    obtain ⟨c, -, hc⟩ : r * z * r⁻¹ ∈ cyclicQ (Nat.card K) := h ▸ mem_map_conj hi
    obtain ⟨d, -, hd⟩ : r * y * r⁻¹ ∈ cyclicQ (Nat.card K) := h ▸ mem_map_conj hy
    have e : (r * z * r⁻¹) * (r * y * r⁻¹) = (r * y * r⁻¹) * (r * z * r⁻¹) := by
      refine Units.ext ?_
      rw [Units.val_mul (r * z * r⁻¹), Units.val_mul (r * y * r⁻¹), hc, hd, ← coeComplex_mul,
        ← coeComplex_mul, mul_comm]
    have e' : r * (z * y) * r⁻¹ = r * (y * z) * r⁻¹ := by
      calc r * (z * y) * r⁻¹ = (r * z * r⁻¹) * (r * y * r⁻¹) := by group
        _ = (r * y * r⁻¹) * (r * z * r⁻¹) := e
        _ = r * (y * z) * r⁻¹ := by group
    exact hiy (mul_left_cancel (mul_right_cancel e'))
  · have hfin : Finite (dicyclicQ m) := by
      rw [← h]
      exact Finite.of_surjective (fun x : K => (⟨_, ⟨x, x.2, rfl⟩⟩ :
        K.map (MulAut.conj r).toMonoidHom)) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    have hcm : Nat.card (dicyclicQ m) ≤ 12 := by
      rw [← h, Subgroup.card_map_of_injective (hinj r)]; exact hcard
    have : NeZero (2 * m) := ⟨by omega⟩
    have h2m : 2 * m ≤ 12 := by
      have := Subgroup.card_le_of_le (cyclicQ_le_dicyclicQ m)
      rw [card_cyclicQ] at this; omega
    have h3 : 3 ∣ m := by
      have hy' : r * y * r⁻¹ ∈ dicyclicQ m := h ▸ mem_map_conj hy
      have hy'3 : (r * y * r⁻¹) ^ 3 = 1 := by rw [conj_pow, hy3]; group
      have hy'1 : r * y * r⁻¹ ≠ 1 := fun e => hy1 (by
        have : y = r⁻¹ * (r * y * r⁻¹) * r := by group
        rw [this, e]; group)
      obtain ⟨c, hc, h1 | h2⟩ := hy'
      · have hc3 : c ^ 3 = 1 := coeComplex_inj (by
          rw [coe_complex_pow, ← h1, ← Units.val_pow_eq_pow_val, hy'3, Units.val_one]; simp)
        have hc1 : c ≠ 1 := fun e => hy'1 (Units.ext (by rw [h1, e]; simp))
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have ho := orderOf_eq_prime hc3 hc1
        have hd : 3 ∣ 2 * m := ho ▸ orderOf_dvd_of_pow_eq_one hc
        exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) hd)
      · exfalso
        have := congrArg QuaternionAlgebra.re
          (show (((r * y * r⁻¹) ^ 3 : ℍˣ) : ℍ) = 1 by rw [hy'3, Units.val_one])
        rw [Units.val_pow_eq_pow_val, h2, re_coe_mul_qk_pow_three] at this
        simp at this
    obtain rfl | rfl : m = 3 ∨ m = 6 := by omega
    · exact ⟨r, h⟩
    · exfalso
      have hle := cyclicQ_le_dicyclicQ 6
      have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [card_cyclicQ]; exact hcm)
      obtain ⟨c, -, hc⟩ : kD ∈ cyclicQ (2 * 6) := heq ▸ kD_mem 6
      have := congrArg QuaternionAlgebra.imK hc
      simp [val_kD, qk] at this
  · omega

section ClassQ

variable [FiniteDimensional ℂ V] {f : Fin 3 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

omit [FiniteDimensional ℂ V] in
theorem mem_qUnits_of_unitStab {u : ℍˣ}
    (hu : u ∈ unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0))) :
    (u : ℍ) ∈ qUnits := by
  have hX := fun w (hw : w ∈ qSet) => reflGen_of_mem_coordSet3 isPhaseGroup_phC4 hw
  have hB := fun b (hb : b ∈ qBase) => sum_normSq_qBase hb
  have hO := fun a (ha : a ∈ qBase) c (hc : c ∈ qBase) => two_cinner_qBase ha hc
  refine mem_qUnits ?_ (normSq_of_unitStab hf hB hO hX (cbasis_mem_cBase 0) hu)
  have h := (mem_intUnits_of_unitStab hf hB hO hX (cbasis_mem_cBase 0) hu).2 _
    (Or.inr (Or.inr rfl) : ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ), qy] ∈ qBase)
  convert h using 1
  simp [cinner, cbasis]
  rw [two_coe, ← mul_assoc, (Quaternion.coe_commute _ _).eq, mul_assoc,
    mul_inv_cancel₀ (fun h => two_ne_zero (Quaternion.coe_injective h)), mul_one]

/-- **The group `K` of `Q`** [Coh80, Table II]: `K_{e₀}` is conjugate to `D₃`. -/
theorem unitStab_qSet : ∃ r : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0))).map
      (MulAut.conj r).toMonoidHom = dicyclicQ 3 := by
  set K := unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0))
  classical
  let g : K → (qUnits : Set ℍ) := fun u => ⟨u.1, mem_qUnits_of_unitStab hf u.2⟩
  have hg : Function.Injective g := fun a b e =>
    Subtype.ext (Units.ext (congrArg Subtype.val e))
  have : Finite K := Finite.of_injective g hg
  have hcard : Nat.card K ≤ 12 := by
    refine (Nat.card_le_card_of_injective g hg).trans ?_
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_qUnits_le
  exact conj_dicyclicQ_three K hcard (iu_mem_unitStab_qSet hf) (yU_mem_unitStab_qSet hf)
    yU_pow_three yU_ne_one iu_mul_yU_ne

end ClassQ

/-! ### All roots of `Q` -/

/-- The vector `(1/2, u/2, v y ū)` of `Q` with its coordinates permuted by `σ`. -/
noncomputable def qTv (σ : Equiv.Perm (Fin 3)) (u v : ℍ) : Fin 3 → ℍ :=
  fun j => ![((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ) * u, v * qy * star u] (σ j)

theorem qTv_mem_qSet (σ : Equiv.Perm (Fin 3)) {u v : ℍ} (hu : u ∈ phC4) (hv : v ∈ phC4) :
    qTv σ u v ∈ qSet :=
  ⟨1, normSq.map_one, Or.inr (Or.inr ⟨σ, u, hu, v, hv, funext fun j => by simp only [qTv, one_mul]⟩)⟩

theorem qI_mul_mem_phC4 {u : ℍ} (hu : u ∈ phC4) : qI * u ∈ phC4 := by
  rcases hu with rfl | rfl | rfl | rfl
  · simp [phC4]
  · simp [phC4]
  · right; left; ext <;> simp [qI]
  · left; ext <;> simp [qI]

section OrbitQ

variable [FiniteDimensional ℂ V] {f : Fin 3 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem lineOrbit_qSet {w : Fin 3 → ℍ} (hw : w ∈ qSet) :
    LineOrbit J (reflClosure J (fcomb J f '' qSet)) (fcomb J f (cbasis 0)) (fcomb J f w) := by
  set G := reflClosure J (fcomb J f '' qSet)
  set e := fcomb J f (cbasis 0)
  have hn : ∀ w ∈ qSet, ∑ i, normSq (w i) = 1 := fun w hw =>
    ((reflGen_of_mem_coordSet3 isPhaseGroup_phC4 hw).mapsTo (O := qOrder)
      (fun _ hb => sum_normSq_qBase hb) (fun _ ha _ hc => two_cinner_qBase ha hc)).1
  have adj : ∀ {a b}, a ∈ qSet → b ∈ qSet → normSq (cinner a b) = 1 / 4 →
      LineOrbit J G e (fcomb J f b) → LineOrbit J G e (fcomb J f a) := fun ha hb ht h =>
    lineOrbit_adj hf ha hb (hn _ ha) (hn _ hb) ht h
  have one4 : (1 : ℍ) ∈ phC4 := Or.inl rfl
  have hC : ∀ i, LineOrbit J G e (fcomb J f (cbasis i)) := fun i => by
    have hT := qTv_mem_qSet (Equiv.swap 1 i) one4 one4
    have h0 : LineOrbit J G e (fcomb J f (qTv (Equiv.swap 1 i) 1 1)) :=
      adj hT (cbasis_mem_coordSet3 0) (by
        rw [normSq_cinner_cbasis']
        fin_cases i <;> simp [qTv, Equiv.swap_apply_def, normSq_coe] <;> norm_num) (LineOrbit.self _)
    exact adj (cbasis_mem_coordSet3 i) hT (by
      rw [normSq_cinner_cbasis]
      fin_cases i <;> simp [qTv, normSq_coe] <;> norm_num) h0
  have hT : ∀ σ u v, u ∈ phC4 → v ∈ phC4 → LineOrbit J G e (fcomb J f (qTv σ u v)) :=
    fun σ u v hu hv => adj (qTv_mem_qSet σ hu hv) (cbasis_mem_coordSet3 (σ.symm 0)) (by
      rw [normSq_cinner_cbasis']; simp [qTv, normSq_coe]; norm_num) (hC _)
  have hP : ∀ l m u, l ≠ m → u ∈ phC4 → LineOrbit J G e (fcomb J f (pv l m u)) :=
    fun l m u hlm hu => by
      obtain ⟨σ, hl, hm⟩ := exists_perm_fin_three hlm
      have huu : u * star u = 1 := mul_star_self_eq_one (phC4_normSq hu)
      refine adj (pv_mem_coordSet3 hlm hu) (qTv_mem_qSet σ (qI_mul_mem_phC4 hu) one4) ?_
        (hT σ _ 1 (qI_mul_mem_phC4 hu) one4)
      rw [cinner_pv l m hlm, map_mul, normSq_isq]
      simp only [qTv, hl, hm, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_assoc, mul_assoc, huu, mul_one, ← mul_one_add, map_mul, normSq_half]
      simp [normSq_def', qI]; norm_num
  obtain ⟨q, -, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨σ, u, hu, v, hv, rfl⟩⟩ := hw
  · exact lineOrbit_lsmul (hC i) q
  · exact lineOrbit_lsmul (hP l m u hlm hu) q
  · exact lineOrbit_lsmul (hT σ u v hu hv) q

/-- **Table II, row `Q`.** For every root `a` of `Q`, `K_a` is conjugate to `D₃`. -/
theorem unitStab_qSet_conj {w : Fin 3 → ℍ} (hw : w ∈ qSet) : ∃ s : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' qSet)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = dicyclicQ 3 := by
  have h0 : fcomb J f w ≠ 0 := fun h => by
    have := norm_fcomb_of_sum hf ((reflGen_of_mem_coordSet3 isPhaseGroup_phC4 hw).mapsTo
      (O := qOrder) (fun _ hb => sum_normSq_qBase hb) (fun _ ha _ hc => two_cinner_qBase ha hc)).1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨m, hm⟩ := (lineOrbit_qSet hf hw).unitStab h0
  obtain ⟨r, hr⟩ := unitStab_qSet hf
  exact exists_map_conj_eq hm hr

end OrbitQ

end SymplecticReflectionGroup
