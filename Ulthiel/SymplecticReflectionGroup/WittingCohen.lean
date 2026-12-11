module

public import Ulthiel.SymplecticReflectionGroup.WittingModel
public import Mathlib.Algebra.Quaternion

/-!
# Comparison with Cohen's root systems `O₁` and `O₂`

Cohen [Coh80] works in `ℍ²` with scalars acting on the right, the inner product
`(x | y) = x̄₁ y₁ + x̄₂ y₂`, and the reflections `s_{a,ξ}(x) = x - a (1 - ξ) (a | x)` for
`(a | a) = 1` [Coh80, 1.5]. Writing a quaternion as `x + j w` with `x, w ∈ ℂ = ℝ + ℝ i` identifies
`ℍ²` with `ℂ⁴` (`Witting.hvec`). Under this identification right multiplication by `j` is `J`
(`Witting.hvec_mul_j`), right multiplication by a complex number is scalar multiplication
(`Witting.hvec_mul_complex`), and `s_{a,ξ}` for complex `ξ` is the reflection `crefl ξ` of the
coordinate model (`Witting.hvec_cohenRefl`).

In these coordinates we compare Cohen's root lines of `O₁` and `O₂` [Coh80, Table II] with the
model `Witting.o1Set`, `Witting.o2Set`: an explicit quaternionic orthonormal frame carries the
unit multiples of Cohen's roots and their images under `J` onto these sets
(`Witting.ccrd_image_o1`, `Witting.ccrd_image_o2`). For `O₁` the last family of root lines in
Table II has to be corrected (see `Witting.cohenO1`).
-/

@[expose] public section

open ComplexConjugate Quaternion

namespace SymplecticReflectionGroup

namespace Witting

/-! ### Quaternions as pairs of complex numbers -/

/-- The complex number `x` in `q = x + j w`. -/
noncomputable def qx (q : ℍ[ℝ]) : ℂ := (q.re : ℂ) + q.imI * Complex.I

/-- The complex number `w` in `q = x + j w`; note `j (a + b i) = a j - b k`. -/
noncomputable def qw (q : ℍ[ℝ]) : ℂ := (q.imJ : ℂ) - q.imK * Complex.I

/-- The vector of `ℂ⁴` attached to a vector of `ℍ²`. -/
noncomputable def hvec (v : ℍ[ℝ] × ℍ[ℝ]) : Fin 4 → ℂ := ![qx v.1, qw v.1, qx v.2, qw v.2]

/-- The quaternion attached to a complex number. -/
def ofC (c : ℂ) : ℍ[ℝ] := ⟨c.re, c.im, 0, 0⟩

/-- The quaternion `j`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Right multiplication of a vector of `ℍ²` by a quaternion. -/
def rmul (v : ℍ[ℝ] × ℍ[ℝ]) (q : ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (v.1 * q, v.2 * q)

/-- Cohen's inner product `(x | y) = x̄₁ y₁ + x̄₂ y₂`. -/
def cohenInner (x y : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] := star x.1 * y.1 + star x.2 * y.2

/-- Cohen's reflection `s_{a,ξ}(x) = x - a (1 - ξ) (a | x)` [Coh80, 1.5], for `(a | a) = 1`. -/
def cohenRefl (a : ℍ[ℝ] × ℍ[ℝ]) (ξ : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (x.1 - a.1 * ((1 - ξ) * cohenInner a x), x.2 - a.2 * ((1 - ξ) * cohenInner a x))

theorem hvec_mul_j (v : ℍ[ℝ] × ℍ[ℝ]) : hvec (rmul v qj) = cJ (hvec v) := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [hvec, rmul, qj, qx, qw, cJ]

theorem hvec_mul_complex (v : ℍ[ℝ] × ℍ[ℝ]) (c : ℂ) : hvec (rmul v (ofC c)) = c • hvec v := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [hvec, rmul, ofC, qx, qw] <;> ring

theorem qx_cohenInner (x y : ℍ[ℝ] × ℍ[ℝ]) : qx (cohenInner x y) = cinner (hvec x) (hvec y) := by
  apply Complex.ext <;> simp [qx, qw, hvec, cohenInner, cinner, Fin.sum_univ_four] <;> ring

theorem qw_cohenInner (x y : ℍ[ℝ] × ℍ[ℝ]) :
    qw (cohenInner x y) = cinner (cJ (hvec x)) (hvec y) := by
  apply Complex.ext <;> simp [qx, qw, hvec, cohenInner, cinner, cJ, Fin.sum_univ_four] <;> ring

/-- Cohen's reflection with a complex eigenvalue is the reflection `crefl` of the model. -/
theorem hvec_cohenRefl (a x : ℍ[ℝ] × ℍ[ℝ]) (ξ : ℂ) :
    hvec (cohenRefl a (ofC ξ) x) = crefl ξ (hvec a) (hvec x) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [hvec, cohenRefl, cohenInner, ofC, qx, qw, crefl, cinner, cJ, Fin.sum_univ_four] <;> ring


/-! ### Cohen's root lines -/

/-- Cohen's `γ = (-1 + i√3)/2`. -/
noncomputable def γq : ℍ[ℝ] := ⟨-1 / 2, Real.sqrt 3 / 2, 0, 0⟩

/-- Cohen's `δ = (-1 + j√3)/2`. -/
noncomputable def δq : ℍ[ℝ] := ⟨-1 / 2, 0, Real.sqrt 3 / 2, 0⟩

/-- The quaternion `k`. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- `√2` and `1/√2 = √2/2` as quaternions. -/
noncomputable def r2 : ℍ[ℝ] := ⟨Real.sqrt 2, 0, 0, 0⟩
noncomputable def r2h : ℍ[ℝ] := ⟨Real.sqrt 2 / 2, 0, 0, 0⟩

/-- The root line `(0, γ - 1)`. -/
noncomputable def cohenC : ℍ[ℝ] × ℍ[ℝ] := (0, γq - 1)

/-- The root line `((1 - k) √3/√2, 0)` of `O₂`. -/
noncomputable def cohenD : ℍ[ℝ] × ℍ[ℝ] := ((1 - qk) * ⟨Real.sqrt 3 * Real.sqrt 2 / 2, 0, 0, 0⟩, 0)

/-- The root lines `(δˡ j √2, γᵐ)`. -/
noncomputable def cohenA (l m : ℕ) : ℍ[ℝ] × ℍ[ℝ] := (δq ^ l * qj * r2, γq ^ m)

/-- The root lines `(-δˡ j/√2, γᵐ)(1 - k)`. -/
noncomputable def cohenB (l m : ℕ) : ℍ[ℝ] × ℍ[ℝ] := rmul (-(δq ^ l * qj * r2h), γq ^ m) (1 - qk)

/-- The root lines `(δ j/√2, γˡ)(1 - k)` printed in the row `O₁` of [Coh80, Table II]. -/
noncomputable def cohenPrinted (l : ℕ) : ℍ[ℝ] × ℍ[ℝ] := rmul (δq * qj * r2h, γq ^ l) (1 - qk)

/-- The ten root lines of `O₁`, [Coh80, Table II] with the last family corrected:
`(0, γ - 1)`, `(j√2, γˡ)`, `(δ j√2, γˡ)`, `(-δ² j/√2, γˡ)(1 - k)`. -/
noncomputable def cohenO1 : Fin 10 → ℍ[ℝ] × ℍ[ℝ] :=
  ![cohenC, cohenA 0 0, cohenA 0 1, cohenA 0 2, cohenA 1 0, cohenA 1 1, cohenA 1 2,
    cohenB 2 0, cohenB 2 1, cohenB 2 2]

/-- The twenty root lines of `O₂` [Coh80, Table II]: `((1 - k)√3/√2, 0)`, `(0, γ - 1)`,
`(δˡ j√2, γᵐ)`, `(-δˡ j/√2, γᵐ)(1 - k)`. -/
noncomputable def cohenO2 : Fin 20 → ℍ[ℝ] × ℍ[ℝ] :=
  ![cohenD, cohenC, cohenA 0 0, cohenA 0 1, cohenA 0 2, cohenA 1 0, cohenA 1 1, cohenA 1 2,
    cohenA 2 0, cohenA 2 1, cohenA 2 2, cohenB 0 0, cohenB 0 1, cohenB 0 2, cohenB 1 0,
    cohenB 1 1, cohenB 1 2, cohenB 2 0, cohenB 2 1, cohenB 2 2]

/-! ### The frame -/

/-- The primitive eighth root of unity `ε = (1 + i)/√2`. -/
noncomputable def ε : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem ε_sq : ε ^ 2 = Complex.I := by
  apply Complex.ext <;> simp [ε, sq]
  nlinarith [sqrt2_sq]

theorem ε_pow_four : ε ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, ε_sq, Complex.I_sq]

theorem ε_pow_reduce (n : ℕ) (h : 4 ≤ n) : ε ^ n = -ε ^ (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ε_pow_four, neg_one_mul]

theorem ω_pow_reduce (n : ℕ) (h : 3 ≤ n) : ω ^ n = ω ^ (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ω_cube, one_mul]

theorem conj_ε : conj ε = -ε ^ 3 := by
  rw [pow_succ, ε_sq]; apply Complex.ext <;> simp [ε]

theorem I_eq : Complex.I = ε ^ 2 := ε_sq.symm

theorem sqrt2_eq : ((Real.sqrt 2 : ℝ) : ℂ) = ε - ε ^ 3 := by
  rw [pow_succ, ε_sq]; apply Complex.ext <;> simp [ε]

theorem sqrt3_eq : ((Real.sqrt 3 : ℝ) : ℂ) = -ε ^ 2 * (1 + 2 * ω) := by
  rw [ε_sq]; apply Complex.ext <;> simp [ω] <;> ring

/-- Simplification of polynomials in `ε` and `ω`. -/
macro "εω_ring" : tactic =>
  `(tactic| ((try ring_nf) <;>
    (try simp only [ε_pow_reduce, ω_pow_reduce, Nat.reduceLeDiff, Nat.reduceSub, pow_zero, neg_neg]) <;>
    (try simp only [ω_sq]) <;> (try ring_nf) <;>
    (try simp only [ε_pow_reduce, ω_pow_reduce, Nat.reduceLeDiff, Nat.reduceSub, pow_zero, neg_neg]) <;>
    (try simp only [ω_sq]) <;> (try ring_nf)))

/-- The frame vectors `a = (0, 0, -ε³, 0)` and `f = (ω (1 + i)/2, ω (i - 1)/2, 0, 0)`. -/
noncomputable def fa : Fin 4 → ℂ := ![0, 0, -ε ^ 3, 0]
noncomputable def ff : Fin 4 → ℂ := ![ω * (1 + ε ^ 2) / 2, ω * (ε ^ 2 - 1) / 2, 0, 0]

/-- The coordinates in the frame `a, J a, f, J f`. -/
noncomputable def ccrd (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![cinner fa z, cinner (cJ fa) z, cinner ff z, cinner (cJ ff) z]

/-- The simplification of a coordinate computation. -/
macro "ccrd_simp" : tactic =>
  `(tactic| (simp [ccrd, cinner, cJ, fa, ff, hvec, qx, qw, cohenO1, cohenO2, cohenA, cohenB,
    cohenC, cohenD, cohenPrinted, rmul, γq, δq, qj, qk, r2, r2h, line, eline, Fin.sum_univ_four, conj_ε, conj_ω,
    pow_two, map_div₀, map_ofNat, θ] <;> push_cast <;> (try simp only [sqrt2_eq, sqrt3_eq, I_eq]) <;> εω_ring))

/-- The images of Cohen's root lines of `O₂`: `ccrd (hvec P) = (-ε μ) • L`. -/
noncomputable def μ2 : Fin 20 → ℂ :=
  ![1 + ω, -(1 + ω), 1, ω, -(1 + ω), 1, ω, -(1 + ω), 1, 1, 1, ω, ω, ω, 1 + ω, 1 + ω, 1 + ω, -1,
    -ω, 1 + ω]

/-- `L`, `J L`, `E`, `J E` for a line `L = T` or `E = E_T`. -/
noncomputable def tvec (e j : Bool) (T : Fin 10) : Fin 4 → ℂ :=
  if j then cJ (if e then eline T else line T) else (if e then eline T else line T)

/-- Whether the image of a root line of `O₂` is a further line `E_T`, whether `J` is applied,
and the index `T`. -/
def isE2 : Fin 20 → Bool :=
  ![true, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, false, false, false]
def isJ2 : Fin 20 → Bool :=
  ![false, false, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false]
def perm2 : Fin 20 → Fin 10 := ![0, 0, 1, 3, 4, 2, 5, 6, 9, 8, 7, 1, 3, 4, 2, 5, 6, 9, 8, 7]

noncomputable def tgt2 (i : Fin 20) : Fin 4 → ℂ := tvec (isE2 i) (isJ2 i) (perm2 i)

set_option maxHeartbeats 4000000 in
theorem ccrd_cohenO2 (i : Fin 20) : ccrd (hvec (cohenO2 i)) = (-ε * μ2 i) • tgt2 i := by
  fin_cases i <;> funext k <;> fin_cases k <;> simp only [μ2, tgt2, tvec, isE2, isJ2, perm2] <;> ccrd_simp

/-- The images of Cohen's root lines of `O₁`. -/
noncomputable def μ1 : Fin 10 → ℂ := ![-(1 + ω), 1, ω, -(1 + ω), 1, ω, -(1 + ω), -1, -ω, 1 + ω]

/-- Whether `J` is applied to the image of a root line of `O₁`, and its index. -/
def isJ1 : Fin 10 → Bool :=
  ![false, true, true, true, true, true, true, false, false, false]
def perm1 : Fin 10 → Fin 10 := ![0, 1, 3, 4, 2, 5, 6, 9, 8, 7]

noncomputable def tgt1 (i : Fin 10) : Fin 4 → ℂ := tvec false (isJ1 i) (perm1 i)

set_option maxHeartbeats 4000000 in
theorem ccrd_cohenO1 (i : Fin 10) : ccrd (hvec (cohenO1 i)) = (-ε * μ1 i) • tgt1 i := by
  fin_cases i <;> funext k <;> fin_cases k <;> simp only [μ1, tgt1, tvec, isJ1, perm1] <;> ccrd_simp


/-! ### The comparison -/

theorem cJ_cJ (z : Fin 4 → ℂ) : cJ (cJ z) = -z := by
  funext i; fin_cases i <;> simp [cJ]

theorem cinner_cJ_right (x z : Fin 4 → ℂ) : cinner x (cJ z) = -conj (cinner (cJ x) z) := by
  simp [cinner, cJ, Fin.sum_univ_four]; ring

theorem cinner_cJ_cJ (x z : Fin 4 → ℂ) : cinner (cJ x) (cJ z) = conj (cinner x z) := by
  simp [cinner, cJ, Fin.sum_univ_four]; ring

theorem cinner_smul_right (c : ℂ) (x z : Fin 4 → ℂ) : cinner x (c • z) = c * cinner x z := by
  simp [cinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem ccrd_smul (c : ℂ) (z : Fin 4 → ℂ) : ccrd (c • z) = c • ccrd z := by
  funext i; fin_cases i <;> simp [ccrd, cinner_smul_right]

theorem ccrd_cJ (z : Fin 4 → ℂ) : ccrd (cJ z) = cJ (ccrd z) := by
  funext i
  fin_cases i <;> simp [ccrd, cJ, cinner, Fin.sum_univ_four] <;> ring

theorem norm_ε : ‖ε‖ = 1 := by
  have h : ‖ε‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [ε]; nlinarith [sqrt2_sq]
  nlinarith [norm_nonneg ε]

theorem θ_eq : θ = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [θ, ω] <;> ring

/-- The unit multiples of `v/√3` and `J v/√3`, for a root line `v` of Cohen with `(v | v) = 3`. -/
noncomputable def Rset (v : ℍ[ℝ] × ℍ[ℝ]) : Set (Fin 4 → ℂ) :=
  {z | ∃ u : ℂ, ‖u‖ = 1 ∧ (z = (u / (Real.sqrt 3 : ℂ)) • hvec v ∨
    z = (u / (Real.sqrt 3 : ℂ)) • cJ (hvec v))}

/-- The unit multiples of `(θ/3) L` and `(θ/3) J L`. -/
noncomputable def Lset (L : Fin 4 → ℂ) : Set (Fin 4 → ℂ) :=
  {w | ∃ u : ℂ, ‖u‖ = 1 ∧ (w = (u * (θ / 3)) • L ∨ w = (u * (θ / 3)) • cJ L)}

/-- The roots attached to a family of root lines of Cohen: the unit multiples of `v/√3` and
`J v/√3`. -/
noncomputable def cohenRoots {ι : Type*} (P : ι → ℍ[ℝ] × ℍ[ℝ]) : Set (Fin 4 → ℂ) :=
  {z | ∃ i, z ∈ Rset (P i)}

theorem Lset_cJ (L : Fin 4 → ℂ) : Lset (cJ L) = Lset L := by
  ext w
  constructor <;> rintro ⟨u, hu, e | e⟩
  · exact ⟨u, hu, Or.inr e⟩
  · refine ⟨-u, by rw [norm_neg, hu], Or.inl ?_⟩; rw [e, cJ_cJ, neg_mul, neg_smul, smul_neg]
  · refine ⟨-u, by rw [norm_neg, hu], Or.inr ?_⟩; rw [e, cJ_cJ, neg_mul, neg_smul, smul_neg, neg_neg]
  · exact ⟨u, hu, Or.inl e⟩

theorem image_Rset {v : ℍ[ℝ] × ℍ[ℝ]} {c : ℂ} {L : Fin 4 → ℂ} (hc : ‖c‖ = 1)
    (hv : ccrd (hvec v) = c • L) : ccrd '' Rset v = Lset L := by
  set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hsdef
  have hs : s ^ 2 = 3 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hθ : θ / 3 = Complex.I / s := by
    rw [θ_eq, ← hsdef]; field_simp; linear_combination hs
  have hcc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  have hcc' : c * conj c = 1 := by rw [mul_comm]; exact hcc
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have nI : ‖Complex.I‖ = 1 := Complex.norm_I
  ext w
  constructor
  · rintro ⟨z, ⟨u, hu, e | e⟩, rfl⟩
    · refine ⟨-Complex.I * u * c, by simp [hu, hc], Or.inl ?_⟩
      rw [e, ccrd_smul, hv, smul_smul, hθ]
      congr 1; linear_combination (u * c / s) * hI
    · refine ⟨-Complex.I * u * conj c, by simp [hu, hc], Or.inr ?_⟩
      rw [e, ccrd_smul, ccrd_cJ, hv, cJ_smul, smul_smul, hθ]
      congr 1; linear_combination (u * conj c / s) * hI
  · rintro ⟨u, hu, e | e⟩
    · refine ⟨((u * Complex.I * conj c) / s) • hvec v,
        ⟨u * Complex.I * conj c, by simp [hu, hc], Or.inl rfl⟩, ?_⟩
      rw [ccrd_smul, hv, smul_smul, e, hθ]
      congr 1; linear_combination (u * Complex.I / s) * hcc
    · refine ⟨((u * Complex.I * c) / s) • cJ (hvec v),
        ⟨u * Complex.I * c, by simp [hu, hc], Or.inr rfl⟩, ?_⟩
      rw [ccrd_smul, ccrd_cJ, hv, cJ_smul, smul_smul, e, hθ]
      congr 1; linear_combination (u * Complex.I / s) * hcc'

theorem image_cohenRoots {ι : Type*} {P : ι → ℍ[ℝ] × ℍ[ℝ]} {c : ι → ℂ}
    {L : ι → Fin 4 → ℂ} (hc : ∀ i, ‖c i‖ = 1) (hv : ∀ i, ccrd (hvec (P i)) = c i • L i) :
    ccrd '' cohenRoots P = {w | ∃ i, w ∈ Lset (L i)} := by
  ext w
  constructor
  · rintro ⟨z, ⟨i, hz⟩, rfl⟩
    exact ⟨i, image_Rset (hc i) (hv i) ▸ ⟨z, hz, rfl⟩⟩
  · rintro ⟨i, hw⟩
    rw [← image_Rset (hc i) (hv i)] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, ⟨i, hz⟩, rfl⟩

theorem norm_neg_ω_add : ‖-ω + -1‖ = 1 := by
  rw [show -ω + -1 = -(1 + ω) by ring, norm_neg, norm_one_add_ω]

theorem norm_μ1 (i : Fin 10) : ‖-ε * μ1 i‖ = 1 := by
  fin_cases i <;> simp [μ1, norm_ε, norm_ω, norm_one_add_ω, norm_neg_ω_add]

theorem norm_μ2 (i : Fin 20) : ‖-ε * μ2 i‖ = 1 := by
  fin_cases i <;> simp [μ2, norm_ε, norm_ω, norm_one_add_ω, norm_neg_ω_add]

theorem Lset_tvec (e j : Bool) (T : Fin 10) :
    Lset (tvec e j T) = Lset (if e then eline T else line T) := by
  unfold tvec; split
  · exact Lset_cJ _
  · rfl

/-- Inverses of the index maps. -/
def inv1 : Fin 10 → Fin 10 := ![0, 1, 4, 2, 3, 5, 6, 9, 8, 7]
def invL2 : Fin 10 → Fin 20 := ![1, 2, 5, 3, 4, 6, 7, 19, 18, 17]
def invE2 : Fin 10 → Fin 20 := ![0, 11, 14, 12, 13, 15, 16, 10, 9, 8]

theorem Lset_tgt1 (i : Fin 10) : Lset (tgt1 i) = Lset (line (perm1 i)) := by
  rw [tgt1, Lset_tvec]; rfl

theorem perm1_inv1 (T : Fin 10) : perm1 (inv1 T) = T := by
  fin_cases T <;> rfl

theorem Lset_tgt2 (i : Fin 20) :
    Lset (tgt2 i) = Lset (if isE2 i then eline (perm2 i) else line (perm2 i)) := by
  rw [tgt2, Lset_tvec]

theorem invL2_spec (T : Fin 10) : isE2 (invL2 T) = false ∧ perm2 (invL2 T) = T := by
  fin_cases T <;> exact ⟨rfl, rfl⟩

theorem invE2_spec (T : Fin 10) : isE2 (invE2 T) = true ∧ perm2 (invE2 T) = T := by
  fin_cases T <;> exact ⟨rfl, rfl⟩

/-- **Comparison with Cohen's `O₁`.** In the frame `a, f`, the roots of Cohen's `O₁` (Table II of
[Coh80] with the last family corrected) and their unit multiples are the set `o1Set`. -/
theorem ccrd_image_o1 : ccrd '' cohenRoots cohenO1 = o1Set := by
  rw [image_cohenRoots norm_μ1 ccrd_cohenO1]
  ext w
  constructor
  · rintro ⟨i, hw⟩
    rw [Lset_tgt1] at hw
    exact ⟨_, hw⟩
  · rintro ⟨T, hT⟩
    refine ⟨inv1 T, ?_⟩
    rw [Lset_tgt1, perm1_inv1]
    exact hT

/-- **Comparison with Cohen's `O₂`.** In the same frame, the roots of Cohen's `O₂` [Coh80,
Table II] and their unit multiples are the set `o2Set`. -/
theorem ccrd_image_o2 : ccrd '' cohenRoots cohenO2 = o2Set := by
  rw [image_cohenRoots norm_μ2 ccrd_cohenO2]
  ext w
  constructor
  · rintro ⟨i, hw⟩
    rw [Lset_tgt2] at hw
    cases h : isE2 i <;> rw [h] at hw
    · exact Or.inl ⟨_, hw⟩
    · exact Or.inr ⟨_, hw⟩
  · rintro (⟨T, hT⟩ | ⟨T, hT⟩)
    · refine ⟨invL2 T, ?_⟩
      rw [Lset_tgt2, (invL2_spec T).1, (invL2_spec T).2]
      exact hT
    · refine ⟨invE2 T, ?_⟩
      rw [Lset_tgt2, (invE2_spec T).1, (invE2_spec T).2]
      exact hT


/-! ### The printed row `O₁` -/

theorem cinner_printed :
    cinner (hvec (cohenA 0 0)) (hvec (cohenPrinted 0)) = -ω ∧
      cinner (cJ (hvec (cohenA 0 0))) (hvec (cohenPrinted 0)) = -ω * ε ^ 2 := by
  constructor <;> ccrd_simp

theorem cinner_self_cohenA : cinner (hvec (cohenA 0 0)) (hvec (cohenA 0 0)) = 3 := by
  ccrd_simp

theorem cinner_self_printed : cinner (hvec (cohenPrinted 0)) (hvec (cohenPrinted 0)) = 3 := by
  ccrd_simp

/-- The root lines `(j√2, 1)` and `(δ j/√2, 1)(1 - k)` printed in the row `O₁` of [Coh80,
Table II] have squared norm `3` and squared quaternionic angle `cang/9 = 2/9`. This value is
impossible for roots of reflections of order three (`OrderThree.qangle_mem`). -/
theorem cang_printed : cang (hvec (cohenA 0 0)) (hvec (cohenPrinted 0)) = 2 := by
  rw [cang, cinner_printed.1, cinner_printed.2, norm_neg, norm_mul, norm_neg, norm_ω, norm_pow,
    norm_ε]
  norm_num

end Witting

end SymplecticReflectionGroup
