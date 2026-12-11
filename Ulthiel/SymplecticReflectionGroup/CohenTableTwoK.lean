module

public import Ulthiel.SymplecticReflectionGroup.CohenTableTwoT
public import Ulthiel.SymplecticReflectionGroup.TSystemGroup
public import Ulthiel.SymplecticReflectionGroup.RGroup
public import Ulthiel.SymplecticReflectionGroup.CohenTableTwoP2

/-!
# The groups `K` of Cohen's Table II

For a root `a` of a quaternionic reflection group `G`, Cohen's group `K_a` consists of the unit
quaternions `λ` with `aλ ∈ Ga` [Coh80, 1.7]; Table II lists `K = K_a` for each root system. In
our coordinates, where quaternions act from the left, this is the group of units `λ` with
`λ a ∈ G a`; conjugating the coordinates maps Cohen's group to this one, since `K_a` is stable
under `λ ↦ λ̄ = λ⁻¹`.

For `T` the group is the binary icosahedral group `I'`: the reflections in `ivec 1`, `ivec (-x²)`
and `rv x` map `rv 1 = e₀` to `-x² e₀`, so `K` contains the negatives of all squares of elements of
`I'`, and a finite group with these elements is `I'`.

For `R` and the root `e₀`, pairs of reflections multiply `e₀` by `±i, ±j, ±k` and by `2 r̄ w r`
(`w ∈ Q₈`). The products `s = i · 2 r̄ j r` and `t = j · 2 r̄ i r` have order `5` and do not
commute, so `K` is neither cyclic nor dicyclic and has order divisible by `5`; it is therefore a
binary icosahedral group.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- Cohen's group `K_a` [Coh80, 1.7] in our convention: the units `λ` with `λ a = g a` for an
element `g ∈ G` commuting with `J`. -/
noncomputable def unitStab (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a : V) :
    Subgroup ℍˣ where
  carrier := {u | ∃ g ∈ G, (∀ x, J (g x) = g (J x)) ∧ g a = J.qsmul (u : ℍ) a}
  one_mem' := ⟨1, G.one_mem, fun _ => rfl, by simp⟩
  mul_mem' := by
    rintro u v ⟨g, hg, hgJ, hga⟩ ⟨h, hh, hhJ, hha⟩
    refine ⟨h * g, G.mul_mem hh hg, fun x => ?_, ?_⟩
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hhJ, hgJ]
    · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, Units.val_mul, mul_qsmul]
      rw [hga, J.map_qsmul h hhJ, hha]
  inv_mem' := by
    rintro u ⟨g, hg, hgJ, hga⟩
    have h1 : ∀ y, g (g⁻¹ y) = y := fun y => by
      show (g * g⁻¹) y = y; rw [mul_inv_cancel]; rfl
    have h2 : ∀ y, g⁻¹ (g y) = y := fun y => by
      show (g⁻¹ * g) y = y; rw [inv_mul_cancel]; rfl
    have hJ : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
      apply g.injective
      rw [← hgJ, h1, h1]
    refine ⟨g⁻¹, G.inv_mem hg, hJ, ?_⟩
    calc g⁻¹ a = g⁻¹ (J.qsmul ((u⁻¹ : ℍˣ) : ℍ) (J.qsmul (u : ℍ) a)) := by
          rw [← mul_qsmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_qsmul]
      _ = J.qsmul ((u⁻¹ : ℍˣ) : ℍ) a := by
          rw [← hga, J.map_qsmul _ hJ, h2]

theorem qsmul_right_injective {a : V} (ha : a ≠ 0) {p q : ℍ} (h : J.qsmul p a = J.qsmul q a) :
    p = q := by
  have h0 : J.qsmul (p - q) a = 0 := by rw [sub_qsmul, h, sub_self]
  have := norm_qsmul (J := J) (p - q) a
  rw [h0, norm_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
  · exact absurd (norm_eq_zero.mp h1) ha

/-- `K_a` is finite for a finite group and `a ≠ 0` [Coh80, 1.8]. -/
theorem finite_unitStab {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] {a : V} (ha : a ≠ 0) :
    Finite (unitStab J G a) := by
  classical
  have key : ∀ u : unitStab J G a, ∃ g : G, (g : V ≃ₗᵢ[ℂ] V) a = J.qsmul ((u : ℍˣ) : ℍ) a := fun u => by
    obtain ⟨g, hg, -, e⟩ := u.2
    exact ⟨⟨g, hg⟩, e⟩
  choose f hf using key
  refine Finite.of_injective f fun u v huv => ?_
  have e := congrArg (fun g : G => (g : V ≃ₗᵢ[ℂ] V) a) huv
  simp only [hf] at e
  exact Subtype.ext (Units.ext (qsmul_right_injective ha e))

/-! ### A criterion for `I'` -/

/-- A finite group of units containing `-x²` for every `x ∈ I'` is `I'`. -/
theorem eq_icoT_of {K : Subgroup ℍˣ} [Finite K] (h : ∀ x ∈ icoT, -(x ^ 2) ∈ K) : K = icoT := by
  set φ := (MulAut.conj sju).toMonoidHom
  have hφ : Function.Injective φ := (MulAut.conj sju).injective
  set s := φ σu
  set t := φ (iu * σu * iu⁻¹)
  have hs : s ∈ icoT := Subgroup.mem_map_of_mem _ σu_mem_cohenI
  have ht : t ∈ icoT := Subgroup.mem_map_of_mem _ (cohenI.mul_mem
    (cohenI.mul_mem iu_mem_cohenI σu_mem_cohenI) (cohenI.inv_mem iu_mem_cohenI))
  have h5 : ∀ y : ℍˣ, y ^ 5 = -1 → -((y ^ 3) ^ 2) = y := fun y hy => by
    rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_succ, hy, neg_one_mul, neg_neg]
  have hs5 : s ^ 5 = -1 := by
    simp only [s, ← map_pow, σu_pow_five]
    simp [φ, MulAut.conj_apply]
  have ht5 : t ^ 5 = -1 := by
    have : (iu * σu * iu⁻¹) ^ 5 = -1 := by
      rw [conj_pow, σu_pow_five]; simp
    simp only [t, ← map_pow, this]
    simp [φ, MulAut.conj_apply]
  have hsK : s ∈ K := h5 s hs5 ▸ h _ (icoT.pow_mem hs 3)
  have htK : t ∈ K := h5 t ht5 ▸ h _ (icoT.pow_mem ht 3)
  have hne : s ^ 2 * t ^ 2 ≠ t ^ 2 * s ^ 2 := by
    simp only [s, t, ← map_pow, ← map_mul]
    exact fun e => cohenI_sq_ne (hφ e)
  have h5d : ∀ M : Subgroup ℍˣ, [Finite M] → s ∈ M → 5 ∣ Nat.card M := fun M _ hM =>
    (by rw [orderOf_injective φ hφ]; exact five_dvd_orderOf_σu :
      5 ∣ orderOf s).trans (Subgroup.orderOf_dvd_natCard M hM)
  have hc : ∀ M : Subgroup ℍˣ, [Finite M] → s ∈ M → t ∈ M → Nat.card M = 120 := fun M _ hsM htM => by
    have := h5d M hsM
    rcases card_of_not_conj (not_conj_of_sq_ne hsM htM hne) with e | e | e <;> rw [e] at this ⊢ <;>
      omega
  have : Finite (K ⊓ icoT : Subgroup ℍˣ) :=
    Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
  have hinf := hc (K ⊓ icoT) (Subgroup.mem_inf.mpr ⟨hsK, hs⟩) (Subgroup.mem_inf.mpr ⟨htK, ht⟩)
  have hM : K ⊓ icoT = icoT := Subgroup.eq_of_le_of_card_ge inf_le_right
    (by rw [hinf, card_icoT])
  have hM' : K ⊓ icoT = K := Subgroup.eq_of_le_of_card_ge inf_le_left
    (by rw [hinf, hc K hsK htK])
  rw [← hM', hM]

/-! ### The system `T` -/

theorem lsmul_one' (w : Fin 4 → ℍ) : lsmul 1 w = w := by funext; simp [lsmul]

theorem rv_mem_tSet {h : ℍˣ} (hh : h ∈ icoT) : rv h ∈ tSet :=
  ⟨1, by simp, h, hh, Or.inl (lsmul_one' _).symm⟩

theorem ivec_mem_tSet {h : ℍˣ} (hh : h ∈ icoT) : ivec h ∈ tSet :=
  ⟨1, by simp, h, hh, Or.inr (Or.inr (lsmul_one' _).symm)⟩

/-- The three reflections that multiply `rv 1` by `A = -x²`. -/
theorem crefl_chain {x : ℍ} (hx : normSq x = 1) :
    crefl (rv x) (crefl (ivec (-(x ^ 2))) (crefl (ivec 1) (rv 1))) = lsmul (-(x ^ 2)) (rv 1) := by
  have hA : normSq (-(x ^ 2)) = 1 := by rw [normSq_neg, map_pow, hx, one_pow]
  have h1 : crefl (ivec 1) (rv 1) = pvec 1 := by
    have e := crefl_ivec_pvec_one (a := (1 : ℍ)) (by simp)
    rw [lsmul_one'] at e
    rw [← e, crefl_crefl (by rw [cinner_ivec_ivec]; simp [qdot])]
  rw [h1, crefl_ivec_pvec_one hA, crefl_lsmul_right, refl_rv_rv hx]
  have e : x * star (-(x ^ 2)) * x = -1 := by
    rw [star_neg, star_pow, pow_two, show x * -(star x * star x) * x =
      -((x * star x) * (star x * x)) by noncomm_ring, mul_star_self_eq_one hx,
      star_mul_self_eq_one hx, one_mul]
  rw [e]
  funext μ
  fin_cases μ <;> simp [lsmul, rv, qcomp]

section GroupT

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
include hf

theorem qreflIso_mem_tSet {w : Fin 4 → ℍ} (hw : w ∈ tSet) :
    qreflIso J (norm_fcomb_of_mem_tSet hf hw) ∈ reflClosure J (fcomb J f '' tSet) :=
  Subgroup.subset_closure ⟨_, ⟨w, hw, rfl⟩, qreflIso_apply _⟩

theorem neg_sq_mem_unitStab_tSet {x : ℍˣ} (hx : x ∈ icoT) :
    -(x ^ 2) ∈ unitStab J (reflClosure J (fcomb J f '' tSet)) (fcomb J f (rv 1)) := by
  have hn : normSq (x : ℍ) = 1 := IsIco.normSq ⟨x, hx, rfl⟩
  have hm1 : (-1 : ℍˣ) ∈ icoT := by
    have e : (MulAut.conj sju).toMonoidHom (-1) = -1 := by simp [MulAut.conj_apply]
    rw [← e]
    exact Subgroup.mem_map_of_mem _ (neg_one_mem_of iu_mem_cohenI)
  have hA : -(x ^ 2) ∈ icoT := by
    have := icoT.mul_mem hm1 (icoT.pow_mem hx 2)
    rwa [neg_one_mul] at this
  have h1 := ivec_mem_tSet (icoT.one_mem)
  have h2 := ivec_mem_tSet hA
  have h3 := rv_mem_tSet hx
  refine ⟨qreflIso J (norm_fcomb_of_mem_tSet hf h3) * qreflIso J (norm_fcomb_of_mem_tSet hf h2) *
    qreflIso J (norm_fcomb_of_mem_tSet hf h1), mul_mem (mul_mem (qreflIso_mem_tSet hf h3)
    (qreflIso_mem_tSet hf h2)) (qreflIso_mem_tSet hf h1), fun v => ?_, ?_⟩
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_map]
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_fcomb hf,
      Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
    rw [crefl_chain hn, qsmul_fcomb]
    rfl

include hspan in
/-- **The group `K` of `T`** [Coh80, Table II]. In the system `T`, the units `λ` with
`λ rv 1 = g (rv 1)` for an element `g` of the group form the binary icosahedral group `I'`. -/
theorem unitStab_tSet :
    unitStab J (reflClosure J (fcomb J f '' tSet)) (fcomb J f (rv 1)) = icoT := by
  have hG := (isSymplecticReflectionGroup_tSet hf hspan).1.1
  have h0 : fcomb J f (rv 1) ≠ 0 := fun h => by
    have := norm_fcomb_of_mem_tSet hf (rv_mem_tSet (icoT.one_mem))
    rw [Units.val_one, h, norm_zero] at this
    exact zero_ne_one this
  have := finite_unitStab (J := J) (G := reflClosure J (fcomb J f '' tSet)) h0
  exact eq_icoT_of fun x hx => neg_sq_mem_unitStab_tSet hf hx

end GroupT

/-! ### The system `R` -/

/-- The reflections in `(e₀ + e₁)/√2` and `(e₀ + v e₁)/√2` multiply `e₀` by `v̄`. -/
theorem crefl_pv_chain {v : ℍ} (hv : normSq v = 1) :
    crefl (pv (0 : Fin 3) 1 v) (crefl (pv 0 1 1) (cbasis 0)) = fun j => star v * cbasis 0 j := by
  have hi : isq * isq = ((1 / 2 : ℝ) : ℍ) := isq_mul_isq
  have hsi : star isq = isq := by simp [isq]
  have hvv : star v * v = 1 := star_mul_self_eq_one hv
  have hii : ∀ x : ℍ, isq * (isq * x) = ((1 / 2 : ℝ) : ℍ) * x := fun x => by rw [← mul_assoc, hi]
  funext j
  fin_cases j <;>
    simp [crefl, cinner, pv, cbasis, Fin.sum_univ_three, hsi, star_mul, mul_add, add_mul,
      mul_assoc, hii] <;>
    simp only [hi, two_coe] <;>
    simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_sub, sub_mul, one_mul] <;>
    simp only [← Quaternion.coe_inv] <;>
    simp only [Quaternion.coe_mul_eq_smul, mul_smul_comm, hvv, smul_smul, mul_one] <;>
    simp only [coe_eq_smul_one (2 : ℝ), coe_eq_smul_one (2⁻¹ : ℝ), smul_smul] <;> module

/-- The vector `(r, ½, ½)`. -/
noncomputable def rYv (r : ℍ) : Fin 3 → ℍ := ![r, ((1 / 2 : ℝ) : ℍ), ((1 / 2 : ℝ) : ℍ)]

/-- The reflections in `(r, ½, ½)` and `(w r, ½, ½)` multiply `e₀` by `2 r̄ w r`. -/
theorem crefl_rYv_chain {r : ℍ} (hr : star r * r = ((1 / 2 : ℝ) : ℍ)) (w : ℍ) :
    crefl (rYv (w * r)) (crefl (rYv r) (cbasis 0)) =
      fun j => (2 * star r * (w * r)) * cbasis 0 j := by
  have hr' : ∀ X : ℍ, star r * (r * X) = (1 / 2 : ℝ) • X := fun X => by
    rw [← mul_assoc, hr, Quaternion.coe_mul_eq_smul]
  funext j
  fin_cases j <;>
    simp [crefl, cinner, rYv, cbasis, Fin.sum_univ_three, mul_add, add_mul, mul_sub, sub_mul,
      mul_assoc, hr] <;>
    simp only [two_coe, ← Quaternion.coe_inv] <;>
    simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, mul_smul_comm, smul_smul] <;>
    (try simp only [coe_eq_smul_one (2 : ℝ), smul_smul]) <;> simp only [hr', smul_smul] <;> module

/-- A unit quaternion whose real part `c/2` satisfies `c² + c = 1` is a fifth root of unity. -/
theorem pow_five_of_re {x : ℍ} (hx : normSq x = 1) (hc : (2 * x.re) ^ 2 + 2 * x.re - 1 = 0) :
    x ^ 5 = 1 := by
  set c := 2 * x.re
  have h2 : x * x = c • x - 1 := by
    have e1 : x + star x = ((c : ℝ) : ℍ) := by ext <;> simp [c]; ring
    have e2 : star x * x = 1 := by rw [Quaternion.star_mul_self, hx, Quaternion.coe_one]
    calc x * x = (x + star x) * x - star x * x := by noncomm_ring
      _ = c • x - 1 := by rw [e1, e2, Quaternion.coe_mul_eq_smul]
  have step : ∀ a b : ℝ, (a • x + b • (1 : ℍ)) * x = (a * c + b) • x + (-a) • (1 : ℍ) := by
    intro a b
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h2]
    module
  have h1 : x ^ 1 = (1 : ℝ) • x + (0 : ℝ) • (1 : ℍ) := by simp
  rw [show 5 = 1 + 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_succ, h1, step, step,
    step, step]
  have e1 : ((((1 * c + 0) * c + -1) * c + -(1 * c + 0)) * c + -((1 * c + 0) * c + -1)) = 0 := by
    linear_combination (c ^ 2 - c - 1) * hc
  have e2 : -(((1 * c + 0) * c + -1) * c + -(1 * c + 0)) = 1 := by
    linear_combination (1 - c) * hc
  rw [e1, e2]; simp

/-- If `x⁵ = 1`, then `x` is a power of `x²`, so `x` commutes with everything `x²` commutes
with. -/
theorem commute_of_sq {G : Type*} [Monoid G] {x y : G} (hx : x ^ 5 = 1) (hy : y ^ 5 = 1)
    (h : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2) : x * y = y * x := by
  have e : ∀ z : G, z ^ 5 = 1 → (z ^ 2) ^ 3 = z := fun z hz => by
    rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, hz, one_mul]
  have := ((Commute.pow_pow (a := x ^ 2) (b := y ^ 2) h 3 3))
  rw [e x hx, e y hy] at this
  exact this

theorem two_star_ry_mul_ry : star ry * ry = ((1 / 2 : ℝ) : ℍ) := by
  rw [Quaternion.star_mul_self, normSq_ry]

/-- `2 r̄ w r` for the entry `r` of `R`. -/
noncomputable def rConj (w : ℍ) : ℍ := ((2 : ℝ) : ℍ) * star ry * (w * ry)

theorem normSq_rConj {w : ℍ} (hw : normSq w = 1) : normSq (rConj w) = 1 := by
  simp only [rConj, map_mul, normSq_star, hw, normSq_ry, normSq_coe]; norm_num

theorem rConj_ne_zero {w : ℍ} (hw : normSq w = 1) : rConj w ≠ 0 := fun h => by
  have := normSq_rConj hw; rw [h, normSq.map_zero] at this; exact zero_ne_one this

/-- The unit `2 r̄ w r`. -/
noncomputable def rConjU (w : ℍ) (hw : normSq w = 1) : ℍˣ := Units.mk0 _ (rConj_ne_zero hw)

theorem rConj_qI : rConj qI = ⟨0, 1 / 2, -(Real.sqrt 5 - 1) / 4, (1 + Real.sqrt 5) / 4⟩ := by
  have h5 := sqrt5_sq
  ext <;> simp [rConj, ry, qI] <;> linarith [h5]

theorem rConj_qJ : rConj qJ = ⟨0, (1 + Real.sqrt 5) / 4, 1 / 2, -(Real.sqrt 5 - 1) / 4⟩ := by
  have h5 := sqrt5_sq
  ext <;> simp [rConj, ry, qJ] <;> linarith [h5]

theorem normSq_qI : normSq qI = 1 := by simp [qI, normSq_def']
theorem normSq_qJ : normSq qJ = 1 := by simp [qJ, normSq_def']

/-- `s = i · 2 r̄ j r`, of order `5`. -/
noncomputable def rS : ℍˣ := iu * rConjU qJ normSq_qJ
/-- `t = j · 2 r̄ i r`, of order `5`. -/
noncomputable def rT : ℍˣ := ju * rConjU qI normSq_qI

theorem rS_pow_five : rS ^ 5 = 1 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, rS, Units.val_mul, val_iu', rConjU, Units.val_mk0, Units.val_one]
  have h5 := sqrt5_sq
  refine pow_five_of_re (by rw [map_mul, normSq_qI, normSq_rConj normSq_qJ, one_mul]) ?_
  simp [rConj_qJ, qI]
  nlinarith

theorem rT_pow_five : rT ^ 5 = 1 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, rT, Units.val_mul, val_ju', rConjU, Units.val_mk0, Units.val_one]
  have h5 := sqrt5_sq
  refine pow_five_of_re (by rw [map_mul, normSq_qJ, normSq_rConj normSq_qI, one_mul]) ?_
  simp [rConj_qI, qJ]
  nlinarith

theorem rS_ne_one : rS ≠ 1 := fun h => by
  have e := congrArg (fun u : ℍˣ => (u : ℍ).re) h
  simp only [rS, Units.val_mul, val_iu', rConjU, Units.val_mk0, Units.val_one] at e
  have h5 := sqrt5_sq
  have h5' := Real.sqrt_nonneg 5
  simp [rConj_qJ, qI] at e
  nlinarith

theorem rS_rT_ne : rS * rT ≠ rT * rS := fun h => by
  have e := congrArg (fun u : ℍˣ => (u : ℍ).imK) h
  simp only [rS, rT, Units.val_mul, val_iu', val_ju', rConjU, Units.val_mk0, rConj_qI,
    rConj_qJ] at e
  have h5 := sqrt5_sq
  simp [qI, qJ] at e
  nlinarith

section Chain

variable [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → V} (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

/-- Two reflections in roots of `X` that multiply `b` by `u` put `u` into `K_b`. -/
theorem mem_unitStab_of_chain {X : Set (Fin k → ℍ)} {w₁ w₂ b : Fin k → ℍ} (h₁ : w₁ ∈ X)
    (h₂ : w₂ ∈ X) (n₁ : ∑ i, normSq (w₁ i) = 1) (n₂ : ∑ i, normSq (w₂ i) = 1) {u : ℍˣ}
    (h : crefl w₂ (crefl w₁ b) = fun j => (u : ℍ) * b j) :
    u ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f b) := by
  have m : ∀ {w} (hw : w ∈ X) (n : ∑ i, normSq (w i) = 1),
      qreflIso J (norm_fcomb_of_sum hf n) ∈ reflClosure J (fcomb J f '' X) := fun hw _ =>
    Subgroup.subset_closure ⟨_, ⟨_, hw, rfl⟩, qreflIso_apply _⟩
  refine ⟨qreflIso J (norm_fcomb_of_sum hf n₂) * qreflIso J (norm_fcomb_of_sum hf n₁),
    mul_mem (m h₂ n₂) (m h₁ n₁), fun v => ?_, ?_⟩
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_map]
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_fcomb hf,
      h, qsmul_fcomb]

end Chain

theorem sum_normSq_pv01 {v : ℍ} (hv : normSq v = 1) : ∑ i, normSq (pv (0 : Fin 3) 1 v i) = 1 := by
  have hi : normSq isq = 1 / 2 := by
    rw [isq, normSq_coe, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp [Fin.sum_univ_three, pv, cbasis, hi, hv]; norm_num

theorem sum_normSq_rYv {w : ℍ} (hw : normSq w = 1) : ∑ i, normSq (rYv (w * ry) i) = 1 := by
  simp [Fin.sum_univ_three, rYv, hw, normSq_ry, normSq_coe]; norm_num

theorem pv01_mem_rSet {v : ℍ} (hv : v ∈ phQ8) : pv (0 : Fin 3) 1 v ∈ rSet :=
  Or.inl (pv_mem_coordSet3 (by decide) hv)

theorem rYv_mem_rSet {w : ℍ} (hw : w ∈ phQ8) : rYv (w * ry) ∈ rSet := by
  refine Or.inl ⟨1, normSq.map_one, Or.inr (Or.inr ⟨(finRotate 3).symm, 1, Or.inl rfl, w, hw, ?_⟩)⟩
  funext j
  fin_cases j <;> simp [rYv]

theorem one_mem_phQ8 : (1 : ℍ) ∈ phQ8 := Or.inl rfl

section GroupR

variable [FiniteDimensional ℂ V] {f : Fin 3 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
include hf

theorem iu_mem_unitStab_rSet :
    iu ∈ unitStab J (reflClosure J (fcomb J f '' rSet)) (fcomb J f (cbasis 0)) := by
  have hv : -qI ∈ phQ8 := by simp [phQ8]
  have hn : normSq (-qI) = 1 := by rw [normSq_neg, normSq_qI]
  refine mem_unitStab_of_chain hf (pv01_mem_rSet one_mem_phQ8) (pv01_mem_rSet hv)
    (sum_normSq_pv01 normSq.map_one) (sum_normSq_pv01 hn) ?_
  rw [crefl_pv_chain hn, val_iu', star_neg, show star qI = -qI by ext <;> simp [qI], neg_neg]

theorem ju_mem_unitStab_rSet :
    ju ∈ unitStab J (reflClosure J (fcomb J f '' rSet)) (fcomb J f (cbasis 0)) := by
  have hv : -qJ ∈ phQ8 := by simp [phQ8]
  have hn : normSq (-qJ) = 1 := by rw [normSq_neg, normSq_qJ]
  refine mem_unitStab_of_chain hf (pv01_mem_rSet one_mem_phQ8) (pv01_mem_rSet hv)
    (sum_normSq_pv01 normSq.map_one) (sum_normSq_pv01 hn) ?_
  rw [crefl_pv_chain hn, val_ju', star_neg, show star qJ = -qJ by ext <;> simp [qJ], neg_neg]

theorem rConjU_mem_unitStab_rSet {w : ℍ} (hw : w ∈ phQ8) (hn : normSq w = 1) :
    rConjU w hn ∈ unitStab J (reflClosure J (fcomb J f '' rSet)) (fcomb J f (cbasis 0)) := by
  have h1 := rYv_mem_rSet one_mem_phQ8
  rw [one_mul] at h1
  have n1 := sum_normSq_rYv (w := 1) normSq.map_one
  rw [one_mul] at n1
  refine mem_unitStab_of_chain hf h1 (rYv_mem_rSet hw) n1 (sum_normSq_rYv hn) ?_
  rw [crefl_rYv_chain two_star_ry_mul_ry, rConjU, Units.val_mk0, rConj, two_coe]

include hspan in
/-- **The group `K` of `R`** [Coh80, Table II]. In the system `R`, the units `λ` with
`λ e₀ = g e₀` for an element `g` of the group form a binary icosahedral group. -/
theorem unitStab_rSet : ∃ r : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' rSet)) (fcomb J f (cbasis 0))).map
      (MulAut.conj r).toMonoidHom = cohenI := by
  set K := unitStab J (reflClosure J (fcomb J f '' rSet)) (fcomb J f (cbasis 0))
  have hG := (isSymplecticReflectionGroup_rSet hf hspan).1.1
  have h0 : fcomb J f (cbasis 0) ≠ 0 := fun h => by
    have := norm_fcomb_of_sum hf (w := cbasis (0 : Fin 3)) (by simp [cbasis])
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have : Finite K := finite_unitStab (G := reflClosure J (fcomb J f '' rSet)) h0
  have hqJ : qJ ∈ phQ8 := by simp [phQ8]
  have hqI : qI ∈ phQ8 := by simp [phQ8]
  have hs : rS ∈ K := K.mul_mem (iu_mem_unitStab_rSet hf) (rConjU_mem_unitStab_rSet hf hqJ _)
  have ht : rT ∈ K := K.mul_mem (ju_mem_unitStab_rSet hf) (rConjU_mem_unitStab_rSet hf hqI _)
  have hnc := not_conj_of_sq_ne hs ht fun e =>
    rS_rT_ne (commute_of_sq rS_pow_five rT_pow_five e)
  have h5 : 5 ∣ Nat.card K := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [← orderOf_eq_prime rS_pow_five rS_ne_one]
    exact Subgroup.orderOf_dvd_natCard K hs
  have hc : Nat.card K = Nat.card cohenI := by
    rw [card_cohenI]
    rcases card_of_not_conj hnc with e | e | e <;> rw [e] at h5 ⊢ <;> omega
  exact conj_of_card_eq K cohenI hnc cohenI_not_conj hc

end GroupR

end SymplecticReflectionGroup
