/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.RootLinesT
import Mathlib.Tactic.NormNum.Prime

/-!
# The number of root lines and the stabilizers of roots of the system `T`

The system `T` [Coh80, Table II] has `180` root lines
(`SymplecticReflectionGroup.IsRootFrame.ncard_coordLines_tSet`), and neither `7` nor `11` divides
the order of the stabilizer of a root of its group
(`SymplecticReflectionGroup.IsRootFrame.not_dvd_of_tSet`).

The proofs are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem rv_cycQ (p : Fin 3) : rv (cycQ p 1 0 0) = cbasis p.succ := by
  fin_cases p <;> funext l <;> fin_cases l <;> simp [rv, qcomp, cycQ, cbasis]

/-- The root lines of `T` orthogonal to two frame vectors are the other two frame lines. -/
theorem isRepSystem_tSet_two (a : Fin 3) :
    IsRepSystem (fun x : {x : Fin 3 // x ≠ a} => (cbasis (x : Fin 3).succ : Fin 4 → ℍ))
      {w ∈ tSet | ∀ x ∈ ({cbasis 0, cbasis a.succ} : Set (Fin 4 → ℍ)), cinner x w = 0} := by
  have h := isRepSystem_pureRep.orthogonal {cbasis a.succ}
    (fun x : {x : Fin 3 // x ≠ a} => (Sum.inl (x : Fin 3) : Fin 3 ⊕ (Fin 3 × Bool × Bool)))
    (Sum.inl_injective.comp Subtype.val_injective) (by
      rintro ⟨x, hx⟩ _ rfl
      rw [cinner_cbasis_left]
      change rv (cycQ x 1 0 0) a.succ = 0
      rw [rv_cycQ]
      exact cbasis_of_ne fun h => hx (Fin.succ_injective _ h).symm) (by
      intro i hi
      have h0 := hi _ rfl
      rw [cinner_cbasis_left] at h0
      rcases i with p | ⟨p, b, c⟩
      · refine ⟨⟨p, fun h => ?_⟩, rfl⟩
        subst h
        change rv (cycQ p 1 0 0) p.succ = 0 at h0
        rw [rv_cycQ, cbasis_self] at h0
        exact one_ne_zero h0
      · exfalso
        have h1 : qcomp (pureRep (.inr (p, b, c))) a.succ = 0 :=
          Quaternion.coe_injective (by rw [Quaternion.coe_zero]; exact h0)
        have hgg := gh_mul_gl
        have hgh0 : gh ≠ 0 := fun h => by rw [h] at hgg; norm_num at hgg
        have hgl0 : gl ≠ 0 := fun h => by rw [h] at hgg; norm_num at hgg
        fin_cases p <;> fin_cases a <;>
          simp [qcomp, pureRep, cycQ, sgn_ne_zero, hgh0, hgl0] at h1)
  have e : {w ∈ {w ∈ tSet | ∀ a ∈ ({cbasis 0} : Set (Fin 4 → ℍ)), cinner a w = 0} |
      ∀ x ∈ ({cbasis a.succ} : Set (Fin 4 → ℍ)), cinner x w = 0} =
      {w ∈ tSet | ∀ x ∈ ({cbasis 0, cbasis a.succ} : Set (Fin 4 → ℍ)), cinner x w = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff,
      forall_eq_or_imp, and_assoc]
  rw [e] at h
  convert h using 1
  funext x; exact (rv_cycQ x).symm

/-- `7` and `11` do not divide the order of the stabilizer of a root of `T`. -/
theorem IsRootFrame.not_dvd_of_tSet [Finite G] {f : Fin 4 → V}
    (h : IsRootFrame J G f tSet 120) {p : ℕ} (hp : p = 7 ∨ p = 11) :
    ¬ p ∣ Nat.card (fixVec G (fcomb J f (cbasis 0))) := by
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hκ : ¬ p ∣ 120 := by rcases hp with rfl | rfl <;> norm_num
  refine not_dvd_card_fixVec hpp fun g hg hgp h0 => ?_
  have key : ∀ a : Fin 3, ∀ g ∈ G, g ^ p = 1 →
      g (fcomb J f (cbasis 0)) = fcomb J f (cbasis 0) →
      g (fcomb J f (cbasis a.succ)) = fcomb J f (cbasis a.succ) → g = 1 := by
    intro a g hg hgp h0 h1
    obtain ⟨⟨i, hi'⟩, ⟨j, hj'⟩, hij, hi, hj⟩ := h.exists_two_fixed_rep hpp hκ hg hgp
      (A := {cbasis 0, cbasis a.succ})
      (by rintro _ (rfl | rfl); exacts [h0, h1]) (isRepSystem_tSet_two a) (by
        have : Nat.card {x : Fin 3 // x ≠ a} = 2 := by
          rw [Nat.card_eq_fintype_card]; clear h1; revert a; decide
        rw [this]; rcases hp with rfl | rfl <;> norm_num)
    have hij' : i ≠ j := fun e => hij (Subtype.ext e)
    refine h.eq_one_of_frame hpp hκ hg hgp j.succ (cbasis_mem_tSet _) fun x hx => ?_
    have hx' : x = 0 ∨ x = a.succ ∨ x = i.succ := by
      clear hi hj h0 h1 hij
      revert a i j x; decide
    rcases hx' with rfl | rfl | rfl
    exacts [h0, h1, hi]
  obtain ⟨i, hi⟩ := h.exists_fixed_rep hpp hκ hg hgp (A := {cbasis 0})
    (by rintro _ rfl; exact h0) isRepSystem_pureRep (by
      have : Nat.card (Fin 3 ⊕ (Fin 3 × Bool × Bool)) = 15 := by simp
      rw [this]; rcases hp with rfl | rfl <;> norm_num)
  rcases i with a | ⟨a, b, c⟩
  · refine key a g hg hgp h0 ?_
    rw [← rv_cycQ]; exact hi
  · -- the reflection in the difference of the two roots interchanges them
    obtain ⟨v, hv, hve⟩ := isIco_cycQ_golden a (!b) (!c)
    obtain ⟨-, r, hr, hrv⟩ := (h.mem_iff _).mpr (rv_mem_tSet hv)
    have hr' : ∀ w, r (fcomb J f w) =
        fcomb J f (fun l => w l - 2 * cinner (rv v) w * rv v l) := by
      intro w
      rw [hrv, ← qrefl_eq_sub_qproj, qrefl, qinner_fcomb_fcomb h.frame.1, qsmul_fcomb, ← fcomb_sub]
    have hre : ∀ x : Fin 4, rv v x = (qcomp (cycQ a (1 / 2) (sgn (!b) * gh) (sgn (!c) * gl)) x
        : ℍ) :=
      fun x => by rw [hve]; rfl
    refine h.eq_one_of_conj hg hgp hr (a := fcomb J f (cbasis 0))
      (b := fcomb J f (cbasis a.succ)) ?_ one_ne_zero ?_ (key a) h0 hi
    · rw [hr']
      congr 1
      have : cinner (rv v) (cbasis 0 : Fin 4 → ℍ) = 0 := by
        rw [cinner, Finset.sum_eq_single 0 (fun j _ hj => by rw [cbasis_of_ne hj, zero_mul])
          (by simp), hre]
        fin_cases a <;> simp [qcomp, cycQ]
      rw [this]; simp
    · rw [hr', one_qsmul]
      congr 1
      have h2 : 2 * cinner (rv v) (cbasis a.succ : Fin 4 → ℍ) = 1 := by
        rw [cinner, Finset.sum_eq_single a.succ (fun j _ hj => by rw [cbasis_of_ne hj, zero_mul])
          (by simp), hre, cbasis_self, one_mul, Quaternion.star_coe]
        have : qcomp (cycQ a (1 / 2) (sgn (!b) * gh) (sgn (!c) * gl)) a.succ = 1 / 2 := by
          fin_cases a <;> rfl
        rw [this, two_mul, ← Quaternion.coe_add]; norm_num
      rw [h2]
      funext x
      rw [one_mul, hre, ← rv_cycQ]
      change ((qcomp (cycQ a (1 / 2) (sgn b * gh) (sgn c * gl)) x : ℝ) : ℍ) =
        ((qcomp (cycQ a 1 0 0) x : ℝ) : ℍ) - _
      rw [← Quaternion.coe_sub]
      congr 1
      have hn : ∀ b, sgn (!b) = -sgn b := fun b => by cases b <;> simp [sgn]
      rw [hn, hn]
      fin_cases a <;> fin_cases x <;> simp [qcomp, cycQ] <;> norm_num

/-! ### The number of root lines -/

section Lines

variable {f : Fin 4 → V}

/-- The unit quaternions in a class of vectors of `T` are determined up to sign by the lines. -/
theorem IsRootFrame.ncard_lines_icoT (h : IsRootFrame J G f tSet 120) (F : ℍ → Fin 4 → ℍ)
    (hneg : ∀ x, F (-x) = fun l => -1 * F x l)
    (hF : ∀ x y q : ℍ, IsIco x → IsIco y → (F x = fun l => q * F y l) → x = y ∨ x = -y) :
    ((fun u : ℍˣ => jline J (fcomb J f (F u))) '' (icoT : Set ℍˣ)).ncard = 60 := by
  have hc : (icoT : Set ℍˣ).ncard = 120 := by rw [← Nat.card_coe_set_eq]; exact card_icoT
  have := two_mul_ncard_image (S := (icoT : Set ℍˣ))
    (Set.finite_coe_iff.mp (inferInstanceAs (Finite icoT)))
    (fun u : ℍˣ => jline J (fcomb J f (F u))) (fun u => -u)
    (fun u hu => by
      obtain ⟨v, hv, e⟩ := IsIco.neg ⟨u, hu, rfl⟩
      have : v = -u := Units.ext (by rw [e, Units.val_neg])
      rw [← this]; exact hv)
    (fun u _ e => by
      have h1 := congrArg (fun x : ℍˣ => (x : ℍ).re) e
      have h2 := congrArg (fun x : ℍˣ => (x : ℍ).imI) e
      have h3 := congrArg (fun x : ℍˣ => (x : ℍ).imJ) e
      have h4 := congrArg (fun x : ℍˣ => (x : ℍ).imK) e
      simp only [Units.val_neg, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
        Quaternion.imK_neg] at h1 h2 h3 h4
      refine u.ne_zero ?_
      ext <;> simp <;> linarith)
    (fun u _ => by
      rw [Units.val_neg, hneg, ← qsmul_fcomb, jline_qsmul (neg_ne_zero.mpr one_ne_zero)])
    (fun u hu v hv e => by
      obtain ⟨q, hq⟩ := exists_eq_qsmul_of_jline_eq e
      rw [qsmul_fcomb] at hq
      rcases hF _ _ q ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (fcomb_injective h.frame.1 hq) with e | e
      · exact Or.inl (Units.ext e.symm)
      · refine Or.inr (Units.ext ?_)
        rw [Units.val_neg, e, neg_neg])
  omega

/-- A quaternion commuting with `i` and `j` is real. -/
theorem eq_real_of_commute {q : ℍ} (h1 : qI * q = q * qI) (h2 : qJ * q = q * qJ) :
    q = (q.re : ℍ) := by
  have a1 := congrArg QuaternionAlgebra.imJ h1
  have a2 := congrArg QuaternionAlgebra.imK h1
  have a3 := congrArg QuaternionAlgebra.imK h2
  simp [qI, qJ] at a1 a2 a3
  ext <;> simp <;> linarith

theorem eq_or_eq_neg_of_real_mul {x y : ℍ} {r : ℝ} (hx : normSq x = 1) (hy : normSq y = 1)
    (e : x = (r : ℍ) * y) : x = y ∨ x = -y := by
  have hr2 : r * r = 1 := by
    have := congrArg (normSq : ℍ → ℝ) e
    rwa [normSq.map_mul, hx, hy, Quaternion.normSq_coe, mul_one, eq_comm, pow_two] at this
  rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
  · left; rw [e]; simp
  · right; rw [e]; simp

/-- If the proper vectors of `x` and `y` span the same line, then `x = q y` with a quaternion `q`
commuting with `i` and `j`. -/
theorem pvec_smul {x y q : ℍ} (hy : y ≠ 0) (h : pvec x = fun l => q * pvec y l) :
    x = q * y ∧ qI * q = q * qI ∧ qJ * q = q * qJ := by
  have hl : ∀ μ, qbasis μ * x = q * (qbasis μ * y) := fun μ => by
    have := congrFun h μ
    simp only [pvec] at this
    rw [← mul_assoc q, ← Quaternion.coe_commutes, mul_assoc] at this
    exact mul_left_cancel₀ (coe_ne_zero' (by norm_num)) this
  have h0 : x = q * y := by simpa [qbasis] using hl 0
  refine ⟨h0, mul_right_cancel₀ hy ?_, mul_right_cancel₀ hy ?_⟩
  · have := hl 1; rw [h0] at this; simpa [qbasis, mul_assoc] using this
  · have := hl 2; rw [h0] at this; simpa [qbasis, mul_assoc] using this

/-- If the improper vectors of `x` and `y` span the same line, then `x = q y` with a quaternion `q`
commuting with `i` and `j`. -/
theorem ivec_smul {x y q : ℍ} (hy : y ≠ 0) (h : ivec x = fun l => q * ivec y l) :
    x = q * y ∧ qI * q = q * qI ∧ qJ * q = q * qJ := by
  have hl : ∀ μ, star (qbasis μ) * x = q * (star (qbasis μ) * y) := fun μ => by
    have := congrFun h μ
    simp only [ivec] at this
    rw [← mul_assoc q, ← Quaternion.coe_commutes, mul_assoc] at this
    exact mul_left_cancel₀ (coe_ne_zero' (by norm_num)) this
  have h0 : x = q * y := by simpa [qbasis] using hl 0
  have sI : star qI = -qI := by ext <;> simp [qI]
  have sJ : star qJ = -qJ := by ext <;> simp [qJ]
  refine ⟨h0, mul_right_cancel₀ hy ?_, mul_right_cancel₀ hy ?_⟩
  · have := hl 1; rw [h0] at this; simpa [qbasis, mul_assoc, sI] using this
  · have := hl 2; rw [h0] at this; simpa [qbasis, mul_assoc, sJ] using this

/-- A proper and an improper vector span different lines. -/
theorem pvec_ne_smul_ivec {x y q : ℍ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pvec x ≠ fun l => q * ivec y l := fun h => by
  have hl : ∀ μ, qbasis μ * x = q * (star (qbasis μ) * y) := fun μ => by
    have := congrFun h μ
    simp only [pvec, ivec] at this
    rw [← mul_assoc q, ← Quaternion.coe_commutes, mul_assoc] at this
    exact mul_left_cancel₀ (coe_ne_zero' (by norm_num)) this
  have h0 : x = q * y := by simpa [qbasis] using hl 0
  have h1 : qI * q = q * star qI := mul_right_cancel₀ hy (by
    have := hl 1; rw [h0] at this; simpa [qbasis, mul_assoc] using this)
  have h2 : qJ * q = q * star qJ := mul_right_cancel₀ hy (by
    have := hl 2; rw [h0] at this; simpa [qbasis, mul_assoc] using this)
  have h3 : qK * q = q * star qK := mul_right_cancel₀ hy (by
    have := hl 3; rw [h0] at this; simpa [qbasis, mul_assoc] using this)
  have hq : q = 0 := by
    have a1 := congrArg QuaternionAlgebra.re h1
    have a2 := congrArg QuaternionAlgebra.imI h1
    have a3 := congrArg QuaternionAlgebra.re h2
    have a4 := congrArg QuaternionAlgebra.re h3
    have a5 := congrArg QuaternionAlgebra.imI h2
    have a6 := congrArg QuaternionAlgebra.imJ h1
    have a7 := congrArg QuaternionAlgebra.imJ h3
    simp [qI, qJ, qK] at a1 a2 a3 a4 a5 a6 a7
    ext <;> simp <;> linarith
  exact hx (by rw [h0, hq, zero_mul])

/-- A vector with real coordinates is no multiple of a vector `(eμ y / 2)_μ` with `e₀ = 1` and
`e₁ = ±i`. -/
theorem rv_ne_smul {x y q : ℍ} {e : Fin 4 → ℍ} (e0 : e 0 = 1) (e1 : (e 1).imI ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) : rv x ≠ fun l => q * (((1 / 2 : ℝ) : ℍ) * (e l * y)) := fun h => by
  have hl : ∀ μ, ((2 * qcomp x μ : ℝ) : ℍ) = q * (e μ * y) := fun μ => by
    have := congrFun h μ
    simp only [rv] at this
    rw [Quaternion.coe_mul, this, ← mul_assoc q, ← Quaternion.coe_commutes, mul_assoc _ q,
      ← mul_assoc, ← Quaternion.coe_mul]
    norm_num
  have h0 := hl 0
  rw [e0, one_mul] at h0
  have h0' : y * q = ((2 * qcomp x 0 : ℝ) : ℍ) := mul_right_cancel₀ hy (by
    rw [mul_assoc, ← h0, Quaternion.coe_commutes])
  have h1 : ((2 * qcomp x 1 : ℝ) : ℍ) = ((2 * qcomp x 0 : ℝ) : ℍ) * e 1 :=
    mul_right_cancel₀ hy (by
      rw [Quaternion.coe_commutes, hl 1, ← mul_assoc, h0', mul_assoc])
  have h2 : 2 * qcomp x 0 = 0 := by
    have := congrArg QuaternionAlgebra.imI h1
    simp only [Quaternion.imI_coe, Quaternion.coe_mul_eq_smul, Quaternion.imI_smul,
      smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_right e1
  rw [h2, Quaternion.coe_zero] at h0
  have hq : q = 0 := (mul_eq_zero.mp h0.symm).resolve_right hy
  refine hx ?_
  have hz : ∀ μ, qcomp x μ = 0 := fun μ => by
    have := hl μ
    rw [hq, zero_mul] at this
    have := Quaternion.coe_injective (this.trans Quaternion.coe_zero.symm)
    linarith
  ext
  exacts [hz 0, hz 1, hz 2, hz 3]

theorem rv_ne_smul_pvec {x y q : ℍ} (hx : x ≠ 0) (hy : y ≠ 0) :
    rv x ≠ fun l => q * pvec y l :=
  rv_ne_smul (e := qbasis) rfl (by simp [qbasis, qI]) hx hy

theorem rv_ne_smul_ivec {x y q : ℍ} (hx : x ≠ 0) (hy : y ≠ 0) :
    rv x ≠ fun l => q * ivec y l :=
  rv_ne_smul (e := fun l => star (qbasis l)) (by simp [qbasis]) (by simp [qbasis, qI]) hx hy

/-- The system `T` has `180` root lines. -/
theorem IsRootFrame.ncard_coordLines_tSet (h : IsRootFrame J G f tSet 120) :
    (coordLines J f tSet).ncard = 180 := by
  set L : (ℍ → Fin 4 → ℍ) → Set (Submodule ℂ V) := fun F =>
    (fun u : ℍˣ => jline J (fcomb J f (F u))) '' (icoT : Set ℍˣ)
  have hfin : ∀ F, (L F).Finite := fun F =>
    (Set.finite_coe_iff.mp (inferInstanceAs (Finite icoT))).image _
  have h0 : ∀ {u : ℍˣ}, (u : ℍ) ≠ 0 := fun {u} => u.ne_zero
  have hdis : ∀ F F' : ℍ → Fin 4 → ℍ,
      (∀ x y q : ℍ, x ≠ 0 → y ≠ 0 → F x ≠ fun l => q * F' y l) → Disjoint (L F) (L F') := by
    intro F F' hne
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    obtain ⟨q, hq⟩ := exists_eq_qsmul_of_jline_eq e.symm
    rw [qsmul_fcomb] at hq
    exact hne _ _ q h0 h0 (fcomb_injective h.frame.1 hq)
  have h1 : (L rv).ncard = 60 := h.ncard_lines_icoT rv
    (fun x => by funext l; fin_cases l <;> simp [rv, qcomp])
    fun x y q hx hy e => eq_or_eq_neg_of_rv hx.normSq hy.normSq e
  have ne0 : ∀ {x : ℍ}, IsIco x → x ≠ 0 := fun {x} ⟨u, _, e⟩ => e ▸ u.ne_zero
  have h2 : (L pvec).ncard = 60 := h.ncard_lines_icoT pvec
    (fun x => by funext l; simp [pvec])
    fun x y q hx hy e => by
      obtain ⟨e0, e1, e2⟩ := pvec_smul (ne0 hy) e
      exact eq_or_eq_neg_of_real_mul hx.normSq hy.normSq (by rwa [← eq_real_of_commute e1 e2])
  have h3 : (L ivec).ncard = 60 := h.ncard_lines_icoT ivec
    (fun x => by funext l; simp [ivec])
    fun x y q hx hy e => by
      obtain ⟨e0, e1, e2⟩ := ivec_smul (ne0 hy) e
      exact eq_or_eq_neg_of_real_mul hx.normSq hy.normSq (by rwa [← eq_real_of_commute e1 e2])
  have e : coordLines J f tSet = (L rv ∪ L pvec) ∪ L ivec := by
    ext ℓ
    constructor
    · rintro ⟨_, ⟨q, hq, u, hu, hw⟩, rfl⟩
      have hq0 : q ≠ 0 := fun h => by rw [h, _root_.map_zero] at hq; exact zero_ne_one hq
      have hl : ∀ w, jline J (fcomb J f (lsmul q w)) = jline J (fcomb J f w) := fun w => by
        rw [show lsmul q w = fun l => q * w l from rfl, ← qsmul_fcomb, jline_qsmul hq0]
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨u, hu, (hl _).symm⟩)
      · exact Or.inl (Or.inr ⟨u, hu, (hl _).symm⟩)
      · exact Or.inr ⟨u, hu, (hl _).symm⟩
    · have hm : ∀ {w : Fin 4 → ℍ} {u : ℍˣ}, u ∈ icoT →
          (w = rv (u : ℍ) ∨ w = pvec (u : ℍ) ∨ w = ivec (u : ℍ)) → w ∈ tSet := fun {w u} hu hw =>
        ⟨1, normSq.map_one, u, hu, by simpa only [lsmul_one] using hw⟩
      rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · exact ⟨_, hm hu (Or.inl rfl), rfl⟩
      · exact ⟨_, hm hu (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨_, hm hu (Or.inr (Or.inr rfl)), rfl⟩
  rw [e, Set.ncard_union_eq ?_ ((hfin _).union (hfin _)) (hfin _),
    Set.ncard_union_eq ?_ (hfin _) (hfin _), h1, h2, h3]
  · exact hdis _ _ fun _ _ _ => rv_ne_smul_pvec
  · exact Set.disjoint_union_left.mpr ⟨hdis _ _ fun _ _ _ => rv_ne_smul_ivec,
      hdis _ _ fun _ _ _ => pvec_ne_smul_ivec⟩

end Lines

end SymplecticReflectionGroup
