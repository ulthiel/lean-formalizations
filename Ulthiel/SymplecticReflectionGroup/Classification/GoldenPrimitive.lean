/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.GoldenFrame

/-!
# Golden planes and primitivity

Let `R` be a root system as in `Ulthiel.SymplecticReflectionGroup.Classification.HalfAngle`, and suppose that no
two roots have the squared angle `1/2`. Call `R` *pure* if for every `μ₅`-frame `f`, every pair
`i ≠ j` and every root `x`, the value `|⟨fᵢ, x⟩|² + |⟨fⱼ, x⟩|²` is not `(5 ± √5)/10`.

By `SymplecticReflectionGroup.IsFFrame.pair`, in a pure root system the coordinates `p, q` of a
root on two vectors of a `μ₅`-frame satisfy `|p|² + |q|² ∈ {0, 1/2, 1}`. A root with a single
nonzero coordinate, of squared norm `1/2`, extends the frame
(`SymplecticReflectionGroup.IsFFrame.extend`). In a frame of size two, a root with
`|p|² + |q|² = 1/2` becomes such a root after a change of the frame of the plane
(`SymplecticReflectionGroup.IsFFrame.exists_three`). For a maximal frame of size at least three,
the argument of `SymplecticReflectionGroup.root_cases_of` shows that all roots permute the lines
`ℍ fᵢ`. Hence a primitive group cannot have a pure root system containing a golden pair
(`SymplecticReflectionGroup.not_isPure`).

Used for the case of a golden angle `(3 ± √5)/8` without the angle `1/2` in the classification of
the primitive groups with `dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`), which
leads to the system `T`. The arguments are our own.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {R : Set V} {v : ℍ}

/-! ### Extending a `μ₅`-frame -/

theorem qrefl_add_of_orth {a w z : V} (h : J.qinner a z = 0) :
    qrefl J a (w + z) = qrefl J a w + z := by
  simp only [qrefl, qinner_add_right, h, add_zero]; abel

/-- The reflection in `(g₁ - u g₂)/√2` maps `α g₁ + β g₂ + z` with `z ⊥ g₁, g₂` to
`β ū g₁ + α u g₂ + z`. -/
theorem qrefl_fw_comb_add {g₁ g₂ z : V} (h11 : J.qinner g₁ g₁ = 1) (h22 : J.qinner g₂ g₂ = 1)
    (h12 : J.qinner g₁ g₂ = 0) (hz1 : J.qinner g₁ z = 0) (hz2 : J.qinner g₂ z = 0) {u : ℍ}
    (hu : normSq u = 1) (α β : ℍ) :
    qrefl J (fw J g₁ g₂ u) (J.qsmul α g₁ + J.qsmul β g₂ + z) =
      J.qsmul (β * star u) g₁ + J.qsmul (α * u) g₂ + z := by
  rw [qrefl_add_of_orth (by rw [qinner_fw_left, hz1, hz2]; simp), qrefl_fw_comb h11 h22 h12 hu]

/-- **Extending a `μ₅`-frame.** A root with exactly one nonzero coordinate, of squared norm
`1/2`, with respect to a `μ₅`-frame of size at least two extends the frame. -/
theorem IsFFrame.extend (hR : IsRootSystem J R) (hv : IsPureUnit v) {k : ℕ} {f : Fin k → V}
    (hf : IsFFrame J R v f) (hk : 2 ≤ k) {x : V} (hx : x ∈ R) (i : Fin k)
    (hxi : normSq (J.qinner (f i) x) = 1 / 2) (hxl : ∀ l, l ≠ i → J.qinner (f l) x = 0) :
    ∃ f' : Fin (k + 1) → V, IsFFrame J R v f' := by
  set p := J.qinner (f i) x
  have hp0 : p ≠ 0 := fun h => by rw [h, _root_.map_zero] at hxi; norm_num at hxi
  set y := x - J.qsmul p (f i)
  have hfy : ∀ l, J.qinner (f l) y = 0 := by
    intro l
    rw [qinner_sub_right, qinner_qsmul_right]
    by_cases hl : l = i
    · subst hl; rw [hf.qinner_self, mul_one, sub_self]
    · rw [hxl l hl, hf.qinner_ne hl, mul_zero, sub_zero]
  have hyy : J.qinner y y = ((1 / 2 : ℝ) : ℍ) := by
    rw [qinner_sub_left, qinner_qsmul_left, hfy, zero_mul, sub_zero, qinner_sub_right,
      qinner_qsmul_right, hR.qinner_self hx, J.qinner_comm (f i) x, Quaternion.self_mul_star,
      hxi, ← Quaternion.coe_one, ← Quaternion.coe_sub]
    norm_num
  set g := J.qsmul (-p⁻¹) y
  have hfg : ∀ l, J.qinner (f l) g = 0 := fun l => by rw [qinner_qsmul_right, hfy, mul_zero]
  have hfz : ∀ l c, J.qinner (f l) (J.qsmul c g) = 0 := fun l c => by
    rw [qinner_qsmul_right, hfg, mul_zero]
  have hgf : ∀ l, J.qinner g (f l) = 0 := fun l => qinner_ba (hfg l)
  have hgg : J.qinner g g = 1 := by
    rw [qinner_qsmul_left, qinner_qsmul_right, hyy, mul_assoc, Quaternion.coe_commutes,
      ← mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul, normSq_neg, map_inv₀, hxi]
    norm_num
  -- the root `(fᵢ - g)/√2`
  have hgi0 : fw J (f i) g 1 ∈ R := by
    have e : fw J (f i) g 1 = J.qsmul (isq * p⁻¹) x := by
      rw [fw, one_qsmul, mul_qsmul, show x = J.qsmul p (f i) + y by simp [y]]
      simp only [g, qsmul_add, ← mul_qsmul, inv_mul_cancel₀ hp0, one_qsmul, neg_qsmul,
        sub_neg_eq_add]
    rw [e]
    refine hR.qsmul_mem _ hx _ ?_
    rw [normSq.map_mul, normSq_isq, map_inv₀, hxi]; norm_num
  -- moving the root to the other frame vectors
  have hmove : ∀ a, a ≠ i → ∀ n : ℕ, fw J (f a) g (star (zeta v ^ n)) ∈ R := by
    intro a ha n
    have hu := normSq_zeta_pow hv n
    have e := qrefl_fw_comb_add (hf.qinner_self i) (hf.qinner_self a) (hf.qinner_ne ha.symm)
      (hfz i _) (hfz a _) hu isq 0 (z := J.qsmul (-(isq * 1)) g)
    simp only [zero_mul, zero_qsmul, add_zero, zero_add] at e
    rw [← fw_eq_comb] at e
    have hR' := hR.qrefl_mem _ (hf.diag i a ha.symm n) _ hgi0
    rw [e] at hR'
    refine hR.mem_of_qsmul_mem hu (c := zeta v ^ n) ?_
    rw [fw_eq_comb, qsmul_add, ← mul_qsmul, ← mul_qsmul]
    convert hR' using 2
    · rw [isq_comm]
    · rw [mul_neg, mul_one, ← mul_assoc, ← isq_comm, mul_assoc, mul_star_self_of_normSq hu,
        mul_one]
  obtain ⟨a, hai⟩ := exists_ne_of_two_le hk i
  have hstar1 : star (zeta v ^ 4) = zeta v := by
    rw [star_zeta_pow hv, zeta_pow_mod hv, pow_one]
  have hstar0 : star (zeta v ^ 0) = 1 := by rw [pow_zero, star_one]
  have hall : ∀ b, ∀ n : ℕ, fw J (f b) g (zeta v ^ n) ∈ R ∧ fw J g (f b) (zeta v ^ n) ∈ R := by
    intro b
    have hb : ∀ c, c ≠ i → fw J (f c) g 1 ∈ R ∧ fw J (f c) g (zeta v) ∈ R := fun c hc =>
      ⟨by simpa [hstar0] using hmove c hc 0, by simpa [hstar1] using hmove c hc 4⟩
    by_cases hbi : b = i
    · subst hbi
      refine fw_all hR hv (hf.qinner_self _) hgg (hfg _) hgi0 ?_
      have hY := (fw_all hR hv (hf.qinner_self a) hgg (hfg a) (hb a hai).1 (hb a hai).2 1).1
      have e := qrefl_fw_comb_add (hf.qinner_self b) (hf.qinner_self a) (hf.qinner_ne hai.symm)
        (hfz b _) (hfz a _) (u := 1) (by simp) 0 isq (z := J.qsmul (-(isq * zeta v ^ 1)) g)
      simp only [zero_qsmul, add_zero, zero_add, star_one, mul_one, pow_one] at e
      rw [← fw_eq_comb, ← fw_eq_comb] at e
      rw [← e]
      exact hR.qrefl_mem _ (by simpa using hf.diag b a hai.symm 0) _ (by simpa using hY)
    · exact fw_all hR hv (hf.qinner_self _) hgg (hfg _) (hb b hbi).1 (hb b hbi).2
  refine ⟨Fin.snoc (α := fun _ => V) f g, fun l m => ?_, fun l m hlm n => ?_⟩
  · induction l using Fin.lastCases with
    | last =>
      induction m using Fin.lastCases with
      | last => simp [hgg]
      | cast m => simp [hgf, (Fin.castSucc_ne_last m).symm]
    | cast l =>
      induction m using Fin.lastCases with
      | last => simp [hfg, Fin.castSucc_ne_last l]
      | cast m => simp [hf.orth, Fin.castSucc_inj]
  · induction l using Fin.lastCases with
    | last =>
      induction m using Fin.lastCases with
      | last => exact absurd rfl hlm
      | cast m => simpa using (hall m n).2
    | cast l =>
      induction m using Fin.lastCases with
      | last => simpa using (hall l n).1
      | cast m => simpa using hf.diag l m (fun e => hlm (by rw [e])) n

/-! ### Changing the frame of a plane -/

theorem mul_anti_of_re {r : ℍ} (hv : IsPureUnit v) (hr : r.re = 0) (hvr : (v * r).re = 0) :
    v * r = -(r * v) := by
  have h0 := hv.re_eq
  simp only [Quaternion.re_mul, h0, hr] at hvr
  ext <;> simp [h0, hr] <;> linarith

theorem cv_mul_of_anti {r : ℍ} (hanti : v * r = -(r * v)) (c s : ℝ) :
    cv v c s * r = r * cv v c (-s) := by
  simp only [cv, add_mul, mul_add, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    smul_mul_assoc, mul_smul_comm, hanti, Quaternion.coe_neg, smul_neg, neg_mul, mul_neg]

/-- **Changing the frame of a plane.** Let `f₀, f₁` be a `μ₅`-frame and `x` a root with
coordinates `p, q` such that `|p|² + |q|² = 1/2` and `Re(p q̄) = Re(p v q̄) = 0`. Then the roots
contain a `μ₅`-frame of size three. If `p ≠ 0`, then `r = p⁻¹ q` is a pure quaternion orthogonal to
`v`, and with `N = (1 + |r|²)^(-1/2)` the vectors `N (f₀ + r f₁)`, `N (r f₀ + f₁)` form a
`μ₅`-frame of the same plane in which `x` has the coordinates `p/N` and `0`. -/
theorem IsFFrame.exists_three (hR : IsRootSystem J R) (hv : IsPureUnit v) {f : Fin 2 → V}
    (hf : IsFFrame J R v f) {x : V} (hx : x ∈ R)
    (hm : normSq (J.qinner (f 0) x) + normSq (J.qinner (f 1) x) = 1 / 2)
    (hα : (J.qinner (f 0) x * star (J.qinner (f 1) x)).re = 0)
    (hβ : (J.qinner (f 0) x * v * star (J.qinner (f 1) x)).re = 0) :
    ∃ f' : Fin 3 → V, IsFFrame J R v f' := by
  set p := J.qinner (f 0) x
  set q := J.qinner (f 1) x
  by_cases hp : p = 0
  · rw [hp, _root_.map_zero, zero_add] at hm
    refine hf.extend hR hv le_rfl hx 1 hm fun l hl => ?_
    fin_cases l
    · exact hp
    · exact absurd rfl hl
  set r := p⁻¹ * q
  have hq : q = p * r := by rw [mul_inv_cancel_left₀ hp]
  have hnp : normSq p ≠ 0 := by rwa [Ne, normSq_eq_zero]
  have hr0 : r.re = 0 := by
    have e : (p * star q).re = normSq p * r.re := by rw [hq]; simp [normSq_def']; ring
    rw [e] at hα
    exact (mul_eq_zero.mp hα).resolve_left hnp
  have hvr : (v * r).re = 0 := by
    have e : (p * v * star q).re = -(normSq p * (v * r).re) := by
      rw [hq]; simp [normSq_def', hv.re_eq, hr0]; ring
    rw [e, neg_eq_zero] at hβ
    exact (mul_eq_zero.mp hβ).resolve_left hnp
  have hrs : star r = -r := star_eq_neg_of_re_eq_zero hr0
  have hanti := mul_anti_of_re hv hr0 hvr
  have hur : ∀ n : ℕ, zeta v ^ n * r = r * star (zeta v ^ n) := by
    intro n
    rcases zeta_pow_cases hv n with e | e | e | e | e <;> rw [e, star_cv hv, cv_mul_of_anti hanti]
  have hure : ∀ n : ℕ, (zeta v ^ n * r).re = 0 := by
    intro n
    rcases zeta_pow_cases hv n with e | e | e | e | e <;> rw [e, re_cv_mul, hr0, hvr] <;> ring
  set N : ℝ := (Real.sqrt (1 + normSq r))⁻¹
  have hN : N ^ 2 * (1 + normSq r) = 1 := by
    have h1 : 0 < 1 + normSq r := add_pos_of_pos_of_nonneg one_pos normSq_nonneg
    rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  set g₁ := comb2 J (f 0) (f 1) (N : ℍ) ((N : ℍ) * r)
  set g₂ := comb2 J (f 0) (f 1) ((N : ℍ) * r) (N : ℍ)
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have hcomb : ∀ a b c e : ℍ, J.qinner (comb2 J (f 0) (f 1) a b) (comb2 J (f 0) (f 1) c e) =
      c * star a + e * star b := by
    intro a b c e
    rw [qinner_comb2_left]
    simp only [comb2, qinner_add_right, qinner_qsmul_right, hf.qinner_self, hf.qinner_ne h01,
      hf.qinner_ne h01.symm, mul_zero, add_zero, zero_add, mul_one]
  have hnorm : ∀ a b : ℍ, a * star a + b * star b = ((normSq a + normSq b : ℝ) : ℍ) := by
    intro a b; rw [Quaternion.self_mul_star, Quaternion.self_mul_star, Quaternion.coe_add]
  have hNN : normSq (N : ℍ) + normSq ((N : ℍ) * r) = 1 := by
    rw [normSq.map_mul, Quaternion.normSq_coe]; linear_combination hN
  have h11 : J.qinner g₁ g₁ = 1 := by rw [hcomb, hnorm, hNN, Quaternion.coe_one]
  have h22 : J.qinner g₂ g₂ = 1 := by rw [hcomb, add_comm, hnorm, hNN, Quaternion.coe_one]
  have h12 : J.qinner g₁ g₂ = 0 := by
    rw [hcomb, star_mul, Quaternion.star_coe, hrs]
    simp only [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
      mul_smul_comm, neg_mul, mul_neg]
    abel
  have hc1 : ∀ t : ℝ, (t : ℍ) = t • (1 : ℍ) := fun t => by
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  have hfw : ∀ n : ℕ, fw J g₁ g₂ (zeta v ^ n) =
      J.qsmul ((N : ℍ) * (1 - zeta v ^ n * r)) (fw J (f 0) (f 1) (zeta v ^ n)) := by
    intro n
    set u := zeta v ^ n
    have hu := normSq_zeta_pow hv n
    have hrur : u * r * u = r := by rw [hur n, mul_assoc, star_mul_self_of_normSq hu, mul_one]
    have eL : fw J g₁ g₂ u = comb2 J (f 0) (f 1) (isq * ((N : ℍ) - u * ((N : ℍ) * r)))
        (isq * ((N : ℍ) * r - u * (N : ℍ))) := by
      simp only [fw, g₁, g₂, comb2, qsmul_add, qsmul_sub, ← mul_qsmul, mul_sub, sub_qsmul]; abel
    rw [eL, fw_eq_comb, show J.qsmul isq (f 0) + J.qsmul (-(isq * u)) (f 1) =
      comb2 J (f 0) (f 1) isq (-(isq * u)) from rfl, qsmul_comb2]
    congr 1
    · simp only [isq, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
        mul_smul_comm, mul_sub, sub_mul, mul_one]
      simp only [hc1]
      module
    · simp only [isq, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
        mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_one, mul_neg, hrur]
      module
  have hunit : ∀ n : ℕ, normSq ((N : ℍ) * (1 - zeta v ^ n * r)) = 1 := by
    intro n
    rw [normSq.map_mul, Quaternion.normSq_coe, normSq_sub_eq, star_one, one_mul, hure,
      normSq.map_mul, normSq_zeta_pow hv, map_one]
    linear_combination hN
  have hmem : ∀ n : ℕ, fw J g₁ g₂ (zeta v ^ n) ∈ R := fun n => by
    rw [hfw]; exact hR.qsmul_mem _ (hf.diag 0 1 h01 n) _ (hunit n)
  have hall := fw_all hR hv h11 h22 h12 (by simpa using hmem 0) (by simpa using hmem 1)
  have hf' : IsFFrame J R v ![g₁, g₂] := by
    refine ⟨fun i j => ?_, fun i j hij n => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [h11, h12, h22, qinner_ba h12]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (hall n).1
      · exact (hall n).2
      · exact absurd rfl hij
  have hx1 : J.qinner g₁ x = p * ((N * (1 + normSq r) : ℝ) : ℍ) := by
    rw [qinner_comb2_left, star_mul, Quaternion.star_coe]
    change p * _ + q * _ = _
    rw [hq, mul_assoc p r,
      ← mul_assoc r, Quaternion.self_mul_star, ← mul_add]
    congr 1
    simp only [← Quaternion.coe_mul, ← Quaternion.coe_add]
    congr 1; ring
  have hx2 : J.qinner g₂ x = 0 := by
    rw [qinner_comb2_left, star_mul, Quaternion.star_coe, hrs]
    change p * _ + q * _ = _
    rw [hq]
    noncomm_ring
  refine hf'.extend hR hv le_rfl hx 0 ?_ fun l hl => ?_
  · simp only [Matrix.cons_val_zero]
    have hqn : normSq q = normSq p * normSq r := by rw [hq, normSq.map_mul]
    rw [hx1, normSq.map_mul, Quaternion.normSq_coe, ← hm, hqn]
    linear_combination normSq p * (1 + normSq r) * hN
  · fin_cases l
    · exact absurd rfl hl
    · simpa using hx2

/-! ### Primitive groups -/

/-- The root system `R` is *pure* with respect to `v` if no root has the value `(5 ± √5)/10`
for `|⟨fᵢ, x⟩|² + |⟨fⱼ, x⟩|²` with respect to two vectors of a `μ₅`-frame. -/
def IsPure (J : QuaternionicStructure V) (R : Set V) (v : ℍ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → V), IsFFrame J R v f → ∀ i j, i ≠ j → ∀ x ∈ R,
    normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) ≠ (5 - Real.sqrt 5) / 10 ∧
    normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) ≠ (5 + Real.sqrt 5) / 10

open End UnitaryGroup in
/-- **Pure golden root systems are imprimitive.** Let `G` be a symplectic reflection group acting
primitively on `V` with `dim_ℂ V > 4`, such that no two roots of reflections of order two have
the squared angle `1/2`. If two roots have the golden angle `(3 + √5)/8`, then the roots are not
pure. -/
theorem not_isPure [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hno : ∀ a ∈ roots2 J G, ∀ b ∈ roots2 J G, normSq (J.qinner a b) ≠ 1 / 2)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = (3 + Real.sqrt 5) / 8) : ¬ IsPure J (roots2 J G) qI := by
  classical
  intro hpure
  set R := roots2 J G
  have hR := isRootSystem_roots2 hG hprim hV
  have hv := isPureUnit_qI
  have hpair : ∀ {k : ℕ} {f : Fin k → V}, IsFFrame J R qI f → ∀ {i j : Fin k}, i ≠ j →
      ∀ {x : V}, x ∈ R → 0 < normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) →
      normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) < 1 →
      normSq (J.qinner (f i) x) + normSq (J.qinner (f j) x) = 1 / 2 ∧
        (J.qinner (f i) x * star (J.qinner (f j) x)).re = 0 ∧
        (J.qinner (f i) x * qI * star (J.qinner (f j) x)).re = 0 := by
    intro k f hf i j hij x hx h0 h1
    rcases hf.pair hR hv hno hij hx with h | h | ⟨h, -⟩ | h | h
    · linarith
    · exact h
    · linarith
    · exact absurd h (hpure k f hf i j hij x hx).1
    · exact absurd h (hpure k f hf i j hij x hx).2
  obtain ⟨f₂, hf₂⟩ := exists_fFrame_two hR ha hb hab
  -- a `μ₅`-frame of size three
  have h3 : ∃ f : Fin 3 → V, IsFFrame J R qI f := by
    rcases fproj_eq_or_mixed hG hprim hV hf₂.orth with h | ⟨x, hx, h0, h1⟩
    · have := finrank_le_of_fproj h; simp at this; omega
    · rw [Fin.sum_univ_two] at h0 h1
      obtain ⟨hm, hα, hβ⟩ := hpair hf₂ Fin.zero_ne_one hx h0 h1
      exact hf₂.exists_three hR hv hx hm hα hβ
  -- a maximal `μ₅`-frame
  let P : ℕ → Prop := fun k => ∃ f : Fin k → V, IsFFrame J R qI f
  have hbound : ∀ k, P k → 2 * k ≤ finrank ℂ V := fun k ⟨f, hf⟩ => by
    simpa using card_le_finrank hf.orth
  have h3N : 3 ≤ finrank ℂ V := by have := hbound 3 h3; omega
  set K := Nat.findGreatest P (finrank ℂ V)
  have hK : 3 ≤ K := Nat.le_findGreatest h3N h3
  obtain ⟨f, hf⟩ : P K := Nat.findGreatest_spec (P := P) h3N h3
  have hmax : ¬ P (K + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self K) (by have := hbound _ h; omega) h
  have hcases := fun x (hx : x ∈ R) => root_cases_of hR hv hf.orth hK hx
    (fun h h0 h1 => hpair hf h hx h0 h1) fun l hl h0 => hmax (hf.extend hR hv (by omega) hx l hl h0)
  exact false_of_monomial_roots hG hprim hV (by omega) hf.orth hcases

end SymplecticReflectionGroup
