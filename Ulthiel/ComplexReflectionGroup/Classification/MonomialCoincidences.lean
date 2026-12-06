module

public import Ulthiel.ComplexReflectionGroup.Classification.Distinctness

/-!
# Conjugacy among the groups `G(m, p, n)`

For `m, m' ≥ 2`, `n ≥ 2` and `(m, p, n), (m', p', n) ≠ (2, 2, 2)`, the groups `G(m, p, n)` and
`G(m', p', n)` are conjugate in `U(V)` only if `(m, p) = (m', p')` or the groups are `G(2, 1, 2)`
and `G(4, 4, 2)` (`monomialGroup_eq_of_conj`); these two are conjugate
(`monomialGroup_two_one_conj`). Write `q = m/p`. The invariants are:

* the reflections have order `2` or an order dividing `q`, and one of order `q` exists if
  `q ≥ 2`; this determines `q` if `q ≥ 3`;
* the root lines are `D_n^{(m)}`, together with the coordinate lines if `q ≥ 2`; the largest angle
  value `|(x, y)|²/(‖x‖²‖y‖²) < 1` between them is `cos²(π/m)` if `m ≥ 5` and at most `1/2`
  otherwise, which determines `m ≥ 5`;
* the angle value `1/2`, three lines pairwise at `45°`, and realness, which separate the remaining
  cases.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Reflections

variable [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι ℂ V) {m p : ℕ}

omit [FiniteDimensional ℂ V] in
/-- The reflections of `G(m, p, n)` have order `2` or an order dividing `m/p`. -/
theorem orderOf_isReflection_monomialGroup (hm : 0 < m) {r : V ≃ₗᵢ[ℂ] V}
    (hrM : r ∈ monomialGroup b m p) (hr : IsReflection (linMap r)) :
    orderOf r = 2 ∨ orderOf r ∣ m / p := by
  rcases (isReflection_iff_of_mem_monomialGroup b hm hrM).mp hr with
    ⟨i, θ, hθ1, hθ, hri, hrk⟩ | ⟨i, j, θ, hij, -, hri, hrj, hrk⟩
  · right
    refine orderOf_dvd_of_pow_eq_one (ext_basis b fun k => ?_)
    have hpow : ∀ n : ℕ, (r ^ n) (b k) = (if k = i then θ ^ n else 1) • b k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul]
        by_cases hk : k = i
        · subst hk; rw [hri, smul_smul]; simp [pow_succ, mul_comm]
        · rw [hrk k hk]; simp [hk]
    rw [hpow, LinearIsometryEquiv.coe_one, id]
    split_ifs <;> simp [hθ]
  · left
    have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
    have hr2 : r ^ 2 = 1 := ext_basis b fun k => by
      rw [pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_one,
        id]
      by_cases hki : k = i
      · subst hki; rw [hri, map_smul, hrj, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
      by_cases hkj : k = j
      · subst hkj; rw [hrj, map_smul, hri, smul_smul, inv_mul_cancel₀ hθ0, one_smul]
      · rw [hrk k hki hkj, hrk k hki hkj]
    have hr1 : r ≠ 1 := by
      rintro rfl
      exact hij (eq_of_apply_basis_eq b (σ := 1) (k := j) (l := i) (c := 1) hθ0
        (by simpa using hri.symm)).1.symm
    exact orderOf_eq_prime hr2 hr1

/-- For `q = m/p ≥ 2`, the diagonal reflection with eigenvalue `e^{2πi/q}` on `b i` lies in
`G(m, p, n)`; it has order `q` and line `ℂ b i`. -/
theorem exists_diag_reflection (hpm : p ∣ m) (hq : 2 ≤ m / p) (i : ι) :
    ∃ r ∈ monomialGroup b m p, IsReflection (linMap r) ∧ orderOf r = m / p ∧
      LinearMap.range (1 - linMap r) = ℂ ∙ b i := by
  set q := m / p
  have hq0 : q ≠ 0 := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq0
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow (by omega) hζ.pow_eq_one
  have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
  have hr := reflIso_mem (b i) ζ hbi hζn
  set r := reflIso (b i) ζ hbi hζn
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  have hrb : ∀ k, r (b k) = (if k = i then ζ else 1) • b k := fun k => by
    rw [hr (b k), hbb]
    by_cases hk : k = i
    · subst hk; simp; module
    · simp [Ne.symm hk, hk]
  refine ⟨r, ⟨1, fun k => if k = i then ζ else 1, fun k => ?_, ?_, fun k => ?_⟩,
    isReflection_of_mem_reflSet hbi hζ1 (by omega) hζ.pow_eq_one hr,
    (orderOf_eq_of_mem_reflSet hbi hr).trans hζ.eq_orderOf.symm,
    range_one_sub_eq_span hbi hζ1 hr⟩
  · have hm' : m = p * q := (Nat.mul_div_cancel' hpm).symm
    by_cases hk : k = i
    · simp only [hk, ite_true]; rw [hm', mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · simp [hk]
  · rw [Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), hζ.pow_eq_one]
  · rw [hrb]; rfl

/-- The root lines of `G(m, p, n)`: `D_n^{(m)}` and, if `m/p ≥ 2`, the coordinate lines. -/
theorem rootLines_monomialGroup' (hm : 0 < m) (hpm : p ∣ m) :
    rootLines (monomialGroup b m p) =
      dLines b m ∪ {ℓ | 2 ≤ m / p ∧ ∃ i, ℓ = ℂ ∙ b i} := by
  have hq1 : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) (Nat.pos_of_dvd_of_pos hpm hm)
  ext ℓ; constructor
  · rintro ⟨r, hrM, hr, rfl⟩
    rcases (isReflection_iff_of_mem_monomialGroup b hm hrM).mp hr with
      ⟨i, θ, hθ1, hθ, hri, hrk⟩ | ⟨i, j, θ, hij, hθ, hri, hrj, hrk⟩
    · right
      refine ⟨?_, i, range_eq_span_of_le b (fun k => ?_) ⟨i, ?_⟩⟩
      · by_contra h
        have : m / p = 1 := by omega
        rw [this, pow_one] at hθ; exact hθ1 hθ
      · by_cases hki : k = i
        · subst hki
          simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
          exact Submodule.mem_span_singleton.mpr ⟨1 - θ, by module⟩
        · simp [hrk k hki]
      · simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, hri]
        rw [← one_smul ℂ (b i), smul_smul, mul_one, ← sub_smul]
        exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) (b.orthonormal.ne_zero i)
    · have hθ0 : θ ≠ 0 := ne_zero_of_apply_basis_eq b hri
      exact Or.inl ⟨i, j, hij, θ, hθ, range_one_sub_of_swap b hij hθ0 hri hrj hrk⟩
  · rintro (hℓ | ⟨hq, i, rfl⟩)
    · rw [← rootLines_monomialGroup b hm] at hℓ
      obtain ⟨r, ⟨σ, θ, hθ, hp, hb⟩, hr, rfl⟩ := hℓ
      refine ⟨r, ⟨σ, θ, hθ, ?_, hb⟩, hr, rfl⟩
      rw [Nat.div_self hm, pow_one] at hp
      rw [hp, one_pow]
    · obtain ⟨r, hrM, hr, -, hrl⟩ := exists_diag_reflection b hpm hq i
      exact ⟨r, hrM, hr, hrl⟩

end Reflections

section Angles

/-! ### Angle invariants -/

/-- Every angle value `|(x, y)|² / (‖x‖² ‖y‖²) < 1` between lines of `L` is at most `c`. -/
def BoundedBy (L : Set (Submodule ℂ V)) (c : ℝ) : Prop :=
  ∀ x y : V, ℂ ∙ x ∈ L → ℂ ∙ y ∈ L → ‖inner ℂ x y‖ ^ 2 < ‖x‖ ^ 2 * ‖y‖ ^ 2 →
    ‖inner ℂ x y‖ ^ 2 ≤ c * (‖x‖ ^ 2 * ‖y‖ ^ 2)

/-- The angle value `c` occurs between lines of `L`. -/
def Attains (L : Set (Submodule ℂ V)) (c : ℝ) : Prop :=
  ∃ x y : V, ℂ ∙ x ∈ L ∧ ℂ ∙ y ∈ L ∧ x ≠ 0 ∧ y ≠ 0 ∧
    ‖inner ℂ x y‖ ^ 2 = c * (‖x‖ ^ 2 * ‖y‖ ^ 2)

theorem le_of_attains_of_boundedBy {L : Set (Submodule ℂ V)} {c c' : ℝ} (h : Attains L c)
    (h' : BoundedBy L c') (hc : c < 1) : c ≤ c' := by
  obtain ⟨x, y, hx, hy, hx0, hy0, hxy⟩ := h
  have hpos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
  have := h' x y hx hy (by rw [hxy]; nlinarith)
  rw [hxy] at this
  exact le_of_mul_le_mul_right this hpos

variable [FiniteDimensional ℂ V]

theorem boundedBy_mapLines (U : V ≃ₗᵢ[ℂ] V) {L : Set (Submodule ℂ V)} {c : ℝ}
    (h : BoundedBy L c) : BoundedBy (mapLines U L) c := by
  intro x y hx hy hxy
  have back : ∀ z : V, ℂ ∙ z ∈ mapLines U L → ℂ ∙ U.symm z ∈ L := by
    rintro z ⟨ℓ, hℓ, he⟩
    have : ℓ = ℂ ∙ U.symm z := by
      rw [← map_map_symm U ℓ]; dsimp only at he; rw [he, map_span_singleton]
    rwa [this] at hℓ
  have hx' := back x hx
  have hy' := back y hy
  have := h _ _ hx' hy'
  simp only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map] at this
  exact this hxy

theorem attains_mapLines (U : V ≃ₗᵢ[ℂ] V) {L : Set (Submodule ℂ V)} {c : ℝ}
    (h : Attains L c) : Attains (mapLines U L) c := by
  obtain ⟨x, y, hx, hy, hx0, hy0, hxy⟩ := h
  refine ⟨U x, U y, ⟨_, hx, map_span_singleton U x⟩, ⟨_, hy, map_span_singleton U y⟩, by simpa,
    by simpa, ?_⟩
  simpa only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map] using hxy

omit [FiniteDimensional ℂ V] in
/-- Nontrivial `m`-th roots of unity have real part at most `cos (2π/m)`. -/
theorem re_le_cos {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ξ ≠ 1) :
    ξ.re ≤ Real.cos (2 * Real.pi / m) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨k, hk, rfl⟩ := (Complex.isPrimitiveRoot_exp m hm.ne').eq_pow_of_pow_eq_one hξ
  have hk0 : k ≠ 0 := by rintro rfl; exact hξ1 (pow_zero _)
  rw [← Complex.exp_nat_mul, Complex.exp_re]
  have him : (↑k * (2 * ↑Real.pi * Complex.I / ↑m) : ℂ) = ((2 * Real.pi * k / m : ℝ) : ℂ) *
      Complex.I := by push_cast; ring
  rw [him]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hkm : (k : ℝ) ≤ m - 1 := by
    have : k + 1 ≤ m := hk
    have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this; linarith
  have hπ := Real.pi_pos
  have h1 : 2 * Real.pi / m ≤ 2 * Real.pi * k / m := by
    rw [div_le_div_iff_of_pos_right hm']; nlinarith
  by_cases hhalf : 2 * Real.pi * k / m ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhalf h1
  · rw [← Real.cos_two_pi_sub]
    push Not at hhalf
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    rw [show 2 * Real.pi - 2 * Real.pi * k / m = 2 * Real.pi * (m - k) / m by field_simp]
    rw [div_le_div_iff_of_pos_right hm']; nlinarith

/-- `A(m) = cos²(π/m) = (2 + 2 cos(2π/m))/4`, the largest angle value `< 1` in `D_2^{(m)}`. -/
noncomputable def angleA (m : ℕ) : ℝ := (2 + 2 * Real.cos (2 * Real.pi / m)) / 4

omit [FiniteDimensional ℂ V] in
theorem angleA_lt {m m' : ℕ} (hm : 2 ≤ m) (hmm : m < m') : angleA m < angleA m' := by
  unfold angleA
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (m : ℝ) < m' := by exact_mod_cast hmm
  have h3 : Real.cos (2 * Real.pi / m) < Real.cos (2 * Real.pi / m') := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ h1]; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    · exact div_lt_div_of_pos_left (by positivity) h1 h2
  linarith

omit [FiniteDimensional ℂ V] in
theorem half_lt_angleA {m : ℕ} (hm : 5 ≤ m) : 1 / 2 < angleA m := by
  unfold angleA
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : 0 < Real.cos (2 * Real.pi / m) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [show 0 < 2 * Real.pi / m by positivity], ?_⟩
    rw [div_lt_iff₀ h1]; have : (5 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  linarith

omit [FiniteDimensional ℂ V] in
theorem cos_nonpos_of_le_four {m : ℕ} (hm : 2 ≤ m) (hm4 : m ≤ 4) :
    Real.cos (2 * Real.pi / m) ≤ 0 := by
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
  · rw [le_div_iff₀ h1]; have : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    nlinarith
  · rw [div_le_iff₀ h1]; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

omit [FiniteDimensional ℂ V] in
theorem cos_le_neg_half {m : ℕ} (hm : 2 ≤ m) (hm3 : m ≤ 3) :
    Real.cos (2 * Real.pi / m) ≤ -1 / 2 := by
  rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
  · norm_num
  · rw [show 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

omit [FiniteDimensional ℂ V] in
theorem normSq_one_add {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ‖1 + ξ‖ ^ 2 = 2 + 2 * ξ.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have := Complex.sq_norm ξ
  rw [hξ, Complex.normSq_apply] at this
  simp; nlinarith

end Angles


section BD

/-! ### The root lines `B_n^{(m)}` and `D_n^{(m)}` of `G(m, p, n)` -/

variable [FiniteDimensional ℂ V] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V) {m q : ℕ}

/-- `D_n^{(m)}`, together with the coordinate lines if `q ≥ 2`. -/
noncomputable def bdLines (m q : ℕ) : Set (Submodule ℂ V) :=
  dLines b m ∪ {ℓ | 2 ≤ q ∧ ∃ i, ℓ = ℂ ∙ b i}

/-- The canonical vectors `b i - ζ b j` with `i < j`, and `b i` if `q ≥ 2`. -/
def IsBDVec (m q : ℕ) (w : V) : Prop :=
  (∃ i j : Fin n, ∃ ζ : ℂ, i < j ∧ ζ ^ m = 1 ∧ w = b i - ζ • b j) ∨ (2 ≤ q ∧ ∃ i, w = b i)

omit [FiniteDimensional ℂ V] in
theorem exists_isBDVec (hm : 0 < m) {x : V} (hx : ℂ ∙ x ∈ bdLines b m q) (hx0 : x ≠ 0) :
    ∃ (w : V) (k : ℂ), IsBDVec b m q w ∧ k ≠ 0 ∧ x = k • w := by
  have key : ∃ w, IsBDVec b m q w ∧ ℂ ∙ x = ℂ ∙ w := by
    rcases hx with ⟨h, j, hhj, ζ, hζ, hl⟩ | ⟨hq, i, hl⟩
    · rcases lt_or_gt_of_ne hhj with hlt | hgt
      · exact ⟨_, Or.inl ⟨h, j, ζ, hlt, hζ, rfl⟩, hl⟩
      · have hc : starRingEnd ℂ ζ * ζ = 1 := by
          rw [Complex.conj_mul', norm_eq_one_of_pow hm hζ]; simp
        refine ⟨_, Or.inl ⟨j, h, starRingEnd ℂ ζ, hgt, by rw [← map_pow, hζ, map_one], rfl⟩, ?_⟩
        have hζ0 : -ζ ≠ 0 := neg_ne_zero.mpr fun h0 => by rw [h0] at hc; simp at hc
        rw [hl, ← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hζ0) (b j - _ • b h),
          smul_sub, smul_smul, show -ζ * starRingEnd ℂ ζ = -1 by linear_combination -hc]
        congr 2; module
    · exact ⟨_, Or.inr ⟨hq, i, rfl⟩, hl⟩
  obtain ⟨w, hw, hl⟩ := key
  obtain ⟨k, rfl⟩ := exists_smul_of_span_eq hl
  exact ⟨w, k, hw, fun h => hx0 (by rw [h, zero_smul]), rfl⟩

omit [FiniteDimensional ℂ V] in
theorem normSq_inner_smul_smul (k l : ℂ) (x y : V) :
    ‖inner ℂ (k • x) (l • y)‖ ^ 2 = ‖k‖ ^ 2 * ‖l‖ ^ 2 * ‖inner ℂ x y‖ ^ 2 ∧
      ‖k • x‖ ^ 2 * ‖l • y‖ ^ 2 = ‖k‖ ^ 2 * ‖l‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  constructor
  · rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]; ring
  · rw [norm_smul, norm_smul]; ring

omit [FiniteDimensional ℂ V] in
theorem normSq_b (i : Fin n) : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num

omit [FiniteDimensional ℂ V] in
theorem normSq_dvec_b {i j : Fin n} (hij : i ≠ j) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖b i - ζ • b j‖ ^ 2 = 2 :=
  normSq_of_inner (inner_dvec_self b.orthonormal hij hζ)

omit [FiniteDimensional ℂ V] in
/-- The inner products of two canonical `D`-vectors: at most `1` in absolute value, unless the
pairs agree. -/
theorem dd_value {i j k l : Fin n} (hij : i < j) (hkl : k < l) {ζ ζ' : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : ‖ζ'‖ = 1) :
    ‖inner ℂ (b i - ζ • b j) (b k - ζ' • b l)‖ ^ 2 ≤ 1 ∨
      (i = k ∧ j = l ∧ ‖inner ℂ (b i - ζ • b j) (b k - ζ' • b l)‖ ^ 2 =
        ‖1 + starRingEnd ℂ ζ * ζ'‖ ^ 2) := by
  rw [inner_dvec b.orthonormal]
  by_cases e1 : i = k
  · by_cases e2 : j = l
    · subst e1 e2
      right; refine ⟨rfl, rfl, ?_⟩
      rw [ite_eq_left rfl, ite_eq_right hij.ne, ite_eq_right hij.ne', ite_eq_left rfl]; ring_nf
    · left
      have e3 : i ≠ l := fun h => by subst e1; omega
      have e4 : j ≠ k := fun h => by subst e1; omega
      rw [ite_eq_left e1, ite_eq_right e3, ite_eq_right e4, ite_eq_right e2]; simp
  · left
    by_cases e3 : i = l <;> by_cases e4 : j = k <;> by_cases e2 : j = l <;>
      simp_all; omega

omit [FiniteDimensional ℂ V] in
theorem dc_value {i j : Fin n} (k : Fin n) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hij : i ≠ j) :
    ‖inner ℂ (b i - ζ • b j) (b k)‖ ^ 2 ≤ 1 := by
  rw [inner_dvec_coord b.orthonormal]
  by_cases e1 : i = k <;> by_cases e2 : j = k <;> simp_all

/-- The bound `max (A m) (max (1/4) (1/2 if q ≥ 2))`. -/
noncomputable def bdBound (m q : ℕ) : ℝ := max (angleA m) (max (1 / 4) (if 2 ≤ q then 1 / 2 else 0))

omit [FiniteDimensional ℂ V] in
theorem boundedBy_bdLines (hm : 0 < m) : BoundedBy (bdLines b m q) (bdBound m q) := by
  have hA : angleA m ≤ bdBound m q := le_max_left _ _
  have h4 : 1 / 4 ≤ bdBound m q := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2 ≤ q → 1 / 2 ≤ bdBound m q := fun hq => by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _)); rw [ite_eq_left hq]
  intro x y hx hy hxy
  by_cases hx0 : x = 0
  · subst hx0; simp at hxy
  by_cases hy0 : y = 0
  · subst hy0; simp at hxy
  obtain ⟨w, k, hw, hk, rfl⟩ := exists_isBDVec b hm hx hx0
  obtain ⟨w', l, hw', hl, rfl⟩ := exists_isBDVec b hm hy hy0
  obtain ⟨e1, e2⟩ := normSq_inner_smul_smul k l w w'
  rw [e1, e2] at hxy ⊢
  have hkl : 0 < ‖k‖ ^ 2 * ‖l‖ ^ 2 := by positivity
  have hxy' := lt_of_mul_lt_mul_left hxy hkl.le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hkl.le
  rcases hw with ⟨i, j, ζ, hij, hζ, rfl⟩ | ⟨hq, i, rfl⟩ <;>
    rcases hw' with ⟨i', j', ζ', hij', hζ', rfl⟩ | ⟨hq', i', rfl⟩
  · have n1 := norm_eq_one_of_pow hm hζ
    have n2 := norm_eq_one_of_pow hm hζ'
    rw [normSq_dvec_b b hij.ne n1, normSq_dvec_b b hij'.ne n2] at hxy' ⊢
    rcases dd_value b hij hij' n1 n2 with h | ⟨-, -, h⟩
    · nlinarith
    · rw [h] at hxy' ⊢
      have hξ : (starRingEnd ℂ ζ * ζ') ^ m = 1 := by
        rw [mul_pow, ← map_pow, hζ, hζ', map_one, one_mul]
      have hξn : ‖starRingEnd ℂ ζ * ζ'‖ = 1 := by rw [norm_mul, Complex.norm_conj, n1, n2, one_mul]
      have hξ1 : starRingEnd ℂ ζ * ζ' ≠ 1 := fun h1 => by rw [h1] at hxy'; norm_num at hxy'
      rw [normSq_one_add hξn]
      have := re_le_cos hm hξ hξ1
      unfold angleA at hA; nlinarith
  · have n1 := norm_eq_one_of_pow hm hζ
    rw [normSq_dvec_b b hij.ne n1, normSq_b]
    have := dc_value b i' ζ n1 hij.ne
    nlinarith [h2 hq']
  · have n2 := norm_eq_one_of_pow hm hζ'
    rw [normSq_dvec_b b hij'.ne n2, normSq_b, ← inner_conj_symm, Complex.norm_conj]
    have := dc_value b i ζ' n2 hij'.ne
    nlinarith [h2 hq]
  · rw [normSq_b, normSq_b] at hxy' ⊢
    rw [orthonormal_iff_ite.mp b.orthonormal] at hxy' ⊢
    split_ifs at hxy' ⊢ <;> simp at hxy' ⊢; positivity

omit [FiniteDimensional ℂ V] in
theorem re_exp_two_pi :
    (Complex.exp (2 * Real.pi * Complex.I / m)).re = Real.cos (2 * Real.pi / m) := by
  rw [show (2 * Real.pi * Complex.I / m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

omit [FiniteDimensional ℂ V] in
theorem attains_angleA (hn : 2 ≤ n) (hm : 0 < m) : Attains (bdLines b m q) (angleA m) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : ζ ^ m = 1 := (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one
  have n1 := norm_eq_one_of_pow hm hζ
  refine ⟨b i0 - (1 : ℂ) • b i1, b i0 - ζ • b i1, Or.inl ⟨i0, i1, h01, 1, one_pow m, rfl⟩,
    Or.inl ⟨i0, i1, h01, ζ, hζ, rfl⟩, ?_, ?_, ?_⟩
  · intro h; have := normSq_dvec_b b h01 (show ‖(1 : ℂ)‖ = 1 by simp); rw [h] at this; simp at this
  · intro h; have := normSq_dvec_b b h01 n1; rw [h] at this; simp at this
  · rw [normSq_dvec_b b h01 (by simp), normSq_dvec_b b h01 n1, inner_dvec b.orthonormal,
      ite_eq_left rfl, ite_eq_right h01, ite_eq_right h01.symm, ite_eq_left rfl]
    simp only [map_one, one_mul, mul_one, mul_zero, sub_zero]
    rw [show (1 : ℂ) + ζ = 1 + ζ from rfl, normSq_one_add n1, re_exp_two_pi]
    unfold angleA; ring

omit [FiniteDimensional ℂ V] in
theorem attains_half_coord (hn : 2 ≤ n) (hq : 2 ≤ q) : Attains (bdLines b m q) (1 / 2) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  refine ⟨b i0, b i0 - (1 : ℂ) • b i1, Or.inr ⟨hq, i0, rfl⟩,
    Or.inl ⟨i0, i1, h01, 1, one_pow m, rfl⟩, b.orthonormal.ne_zero i0, ?_, ?_⟩
  · intro h; have := normSq_dvec_b b h01 (show ‖(1 : ℂ)‖ = 1 by simp); rw [h] at this; simp at this
  · rw [normSq_b, normSq_dvec_b b h01 (by simp), ← inner_conj_symm, Complex.norm_conj,
      inner_dvec_coord b.orthonormal, ite_eq_left rfl, ite_eq_right h01.symm]
    norm_num

theorem I_pow_eq_one_of_dvd {m : ℕ} (h : 4 ∣ m) : Complex.I ^ m = 1 := by
  obtain ⟨k, rfl⟩ := h; rw [pow_mul, Complex.isPrimitiveRoot_I.pow_eq_one, one_pow]

omit [FiniteDimensional ℂ V] in
theorem attains_half_four (hn : 2 ≤ n) (h4 : 4 ∣ m) : Attains (bdLines b m q) (1 / 2) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  have hI := I_pow_eq_one_of_dvd h4
  refine ⟨b i0 - (1 : ℂ) • b i1, b i0 - Complex.I • b i1, Or.inl ⟨i0, i1, h01, 1, one_pow m, rfl⟩,
    Or.inl ⟨i0, i1, h01, Complex.I, hI, rfl⟩, ?_, ?_, ?_⟩
  · intro h; have := normSq_dvec_b b h01 (show ‖(1 : ℂ)‖ = 1 by simp); rw [h] at this; simp at this
  · intro h; have := normSq_dvec_b b h01 (show ‖Complex.I‖ = 1 by simp); rw [h] at this
    simp at this
  · rw [normSq_dvec_b b h01 (by simp), normSq_dvec_b b h01 (by simp), inner_dvec b.orthonormal,
      ite_eq_left rfl, ite_eq_right h01, ite_eq_right h01.symm, ite_eq_left rfl]
    norm_num [Complex.sq_norm, Complex.normSq_apply]

/-- A unit `ξ` with `|1 + ξ|² = 2` is `± i`. -/
theorem eq_I_of_normSq_one_add {ξ : ℂ} (hξ : ‖ξ‖ = 1) (h : ‖1 + ξ‖ ^ 2 = 2) :
    ξ = Complex.I ∨ ξ = -Complex.I := by
  rw [normSq_one_add hξ] at h
  have hre : ξ.re = 0 := by linarith
  have := Complex.sq_norm ξ
  rw [hξ, Complex.normSq_apply, hre] at this
  have him : ξ.im = 1 ∨ ξ.im = -1 := by
    have : (ξ.im - 1) * (ξ.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases him with h1 | h1
  · left; apply Complex.ext <;> simp [hre, h1]
  · right; apply Complex.ext <;> simp [hre, h1]

theorem dvd_of_I {m : ℕ} {ξ : ℂ} (hξ : ξ ^ m = 1) (h : ξ = Complex.I ∨ ξ = -Complex.I) :
    4 ∣ m := by
  rcases h with rfl | rfl
  · exact Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one m hξ
  · have : Complex.I ^ m = 1 := by
      have := congrArg (starRingEnd ℂ) hξ
      rwa [map_pow, map_neg, Complex.conj_I, neg_neg, map_one] at this
    exact Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one m this

omit [FiniteDimensional ℂ V] in
/-- Without coordinate lines and for `4 ∤ m`, the angle value `1/2` does not occur. -/
theorem not_attains_half (hm : 0 < m) (hq : q < 2) (h4 : ¬ 4 ∣ m) :
    ¬ Attains (bdLines b m q) (1 / 2) := by
  rintro ⟨x, y, hx, hy, hx0, hy0, hxy⟩
  obtain ⟨w, k, hw, hk, rfl⟩ := exists_isBDVec b hm hx hx0
  obtain ⟨w', l, hw', hl, rfl⟩ := exists_isBDVec b hm hy hy0
  obtain ⟨e1, e2⟩ := normSq_inner_smul_smul k l w w'
  rw [e1, e2] at hxy
  have hkl : 0 < ‖k‖ ^ 2 * ‖l‖ ^ 2 := by positivity
  have hxy' : ‖inner ℂ w w'‖ ^ 2 = 1 / 2 * (‖w‖ ^ 2 * ‖w'‖ ^ 2) := by
    have := hxy; rw [mul_left_comm] at this; exact mul_left_cancel₀ hkl.ne' this
  rcases hw with ⟨i, j, ζ, hij, hζ, rfl⟩ | ⟨hq', -⟩
  · rcases hw' with ⟨i', j', ζ', hij', hζ', rfl⟩ | ⟨hq', -⟩
    · have n1 := norm_eq_one_of_pow hm hζ
      have n2 := norm_eq_one_of_pow hm hζ'
      rw [normSq_dvec_b b hij.ne n1, normSq_dvec_b b hij'.ne n2] at hxy'
      rcases dd_value b hij hij' n1 n2 with h | ⟨-, -, h⟩
      · linarith
      · rw [h] at hxy'
        have hξn : ‖starRingEnd ℂ ζ * ζ'‖ = 1 := by
          rw [norm_mul, Complex.norm_conj, n1, n2, one_mul]
        exact h4 (dvd_of_I (by rw [mul_pow, ← map_pow, hζ, hζ', map_one, one_mul])
          (eq_I_of_normSq_one_add hξn (by linarith)))
    · omega
  · omega

omit [FiniteDimensional ℂ V] in
/-- Two canonical `D`-vectors at `45°` belong to one pair, with ratio `± i`. -/
theorem is45_dd (hm : 0 < m) {i j k l : Fin n} (hij : i < j) (hkl : k < l) {ζ ζ' : ℂ}
    (hζ : ζ ^ m = 1) (hζ' : ζ' ^ m = 1) (h : Is45 (b i - ζ • b j) (b k - ζ' • b l)) :
    i = k ∧ j = l ∧ (starRingEnd ℂ ζ * ζ' = Complex.I ∨ starRingEnd ℂ ζ * ζ' = -Complex.I) := by
  have n1 := norm_eq_one_of_pow hm hζ
  have n2 := norm_eq_one_of_pow hm hζ'
  rw [Is45, normSq_dvec_b b hij.ne n1, normSq_dvec_b b hkl.ne n2] at h
  rcases dd_value b hij hkl n1 n2 with h' | ⟨rfl, rfl, h'⟩
  · exfalso; linarith
  · rw [h'] at h
    have hξn : ‖starRingEnd ℂ ζ * ζ'‖ = 1 := by rw [norm_mul, Complex.norm_conj, n1, n2, one_mul]
    exact ⟨rfl, rfl, eq_I_of_normSq_one_add hξn (by linarith)⟩

omit [FiniteDimensional ℂ V] in
theorem not_is45_coord (i k : Fin n) : ¬ Is45 (b i) (b k) := by
  rw [Is45, normSq_b, normSq_b, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs <;> norm_num

omit [FiniteDimensional ℂ V] in
/-- `D_n^{(m)}`, and `B_n^{(m)}` for `4 ∤ m`, contain no three lines pairwise at `45°`. -/
theorem not_has45Triple_bd (hm : 0 < m) (h : q < 2 ∨ ¬ 4 ∣ m) :
    ¬ Has45Triple (bdLines b m q) := by
  rintro ⟨x, y, z, hx, hy, hz, hx0, hy0, hz0, hxy, hxz, hyz⟩
  obtain ⟨u, k, hu, hk, rfl⟩ := exists_isBDVec b hm hx hx0
  obtain ⟨v, l, hv, hl, rfl⟩ := exists_isBDVec b hm hy hy0
  obtain ⟨w, k', hw, hk', rfl⟩ := exists_isBDVec b hm hz hz0
  rw [is45_smul hk hl] at hxy
  rw [is45_smul hk hk'] at hxz
  rw [is45_smul hl hk'] at hyz
  have dvd : ∀ {ζ ζ' : ℂ}, ζ ^ m = 1 → ζ' ^ m = 1 →
      (starRingEnd ℂ ζ * ζ' = Complex.I ∨ starRingEnd ℂ ζ * ζ' = -Complex.I) → 4 ∣ m :=
    fun hζ hζ' hr => dvd_of_I (by rw [mul_pow, ← map_pow, hζ, hζ', map_one, one_mul]) hr
  rcases hu with ⟨i, j, ζ, hij, hζ, rfl⟩ | ⟨hq, i, rfl⟩ <;>
    rcases hv with ⟨i', j', ζ', hij', hζ', rfl⟩ | ⟨hq', i', rfl⟩ <;>
    rcases hw with ⟨i'', j'', ζ'', hij'', hζ'', rfl⟩ | ⟨hq'', i'', rfl⟩
  · obtain ⟨rfl, rfl, r1⟩ := is45_dd b hm hij hij' hζ hζ' hxy
    obtain ⟨rfl, rfl, r2⟩ := is45_dd b hm hij hij'' hζ hζ'' hxz
    obtain ⟨-, -, r3⟩ := is45_dd b hm hij hij'' hζ' hζ'' hyz
    rcases h with h | h
    · exact conj_ratio (by rw [Complex.conj_mul', norm_eq_one_of_pow hm hζ]; simp) r1 r2 r3
    · exact h (dvd hζ hζ' r1)
  · obtain ⟨-, -, r1⟩ := is45_dd b hm hij hij' hζ hζ' hxy
    exact (h.resolve_left (by omega)) (dvd hζ hζ' r1)
  · obtain ⟨-, -, r1⟩ := is45_dd b hm hij hij'' hζ hζ'' hxz
    exact (h.resolve_left (by omega)) (dvd hζ hζ'' r1)
  · exact not_is45_coord b i' i'' hyz
  · obtain ⟨-, -, r1⟩ := is45_dd b hm hij' hij'' hζ' hζ'' hyz
    exact (h.resolve_left (by omega)) (dvd hζ' hζ'' r1)
  · exact not_is45_coord b i i'' hxz
  · exact not_is45_coord b i i' hxy
  · exact not_is45_coord b i i' hxy

omit [FiniteDimensional ℂ V] in
/-- `B_n^{(m)}` with `4 ∣ m` contains `ℂ b₀`, `ℂ (b₀ - b₁)`, `ℂ (b₀ - i b₁)`, pairwise at `45°`. -/
theorem has45Triple_bd (hn : 2 ≤ n) (hq : 2 ≤ q) (h4 : 4 ∣ m) :
    Has45Triple (bdLines b m q) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  have hI := I_pow_eq_one_of_dvd h4
  have n1 : ‖(1 : ℂ)‖ = 1 := by simp
  have nI : ‖Complex.I‖ = 1 := by simp
  refine ⟨b i0, b i0 - (1 : ℂ) • b i1, b i0 - Complex.I • b i1, Or.inr ⟨hq, i0, rfl⟩,
    Or.inl ⟨i0, i1, h01, 1, one_pow m, rfl⟩, Or.inl ⟨i0, i1, h01, Complex.I, hI, rfl⟩,
    b.orthonormal.ne_zero i0, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := normSq_dvec_b b h01 n1; rw [h] at this; simp at this
  · intro h; have := normSq_dvec_b b h01 nI; rw [h] at this; simp at this
  · rw [Is45, normSq_b, normSq_dvec_b b h01 n1, ← inner_conj_symm, Complex.norm_conj,
      inner_dvec_coord b.orthonormal, ite_eq_left rfl, ite_eq_right h01.symm]; norm_num
  · rw [Is45, normSq_b, normSq_dvec_b b h01 nI, ← inner_conj_symm, Complex.norm_conj,
      inner_dvec_coord b.orthonormal, ite_eq_left rfl, ite_eq_right h01.symm]; norm_num
  · rw [Is45, normSq_dvec_b b h01 n1, normSq_dvec_b b h01 nI, inner_dvec b.orthonormal,
      ite_eq_left rfl, ite_eq_right h01, ite_eq_right h01.symm, ite_eq_left rfl]
    norm_num [Complex.sq_norm, Complex.normSq_apply]

/-- `B_n^{(2)}` and `D_n^{(2)}` are real. -/
theorem isRealSet_bd_two : IsRealSet (bdLines b 2 q) := by
  refine (isRealSet_realLines b.orthonormal).mono ?_
  rintro _ (⟨i, j, hij, ζ, hζ, rfl⟩ | ⟨-, i, rfl⟩)
  · have h2 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ζ = r := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact ⟨1, Or.inl rfl, by push_cast; linear_combination h⟩
      · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h⟩
    refine ⟨fun k => if k = i then 1 else if k = j then -r else 0, ?_⟩
    congr 1
    rw [Finset.sum_eq_add i j hij (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [Ne.symm hij, sub_eq_add_neg]
  · exact ⟨fun k => if k = i then 1 else 0, by simp⟩

omit [FiniteDimensional ℂ V] in
/-- For `m ≥ 3` and `n ≥ 3`, `D_n^{(m)}` is not real. -/
theorem not_isRealSet_bd (hm : 3 ≤ m) (hn : 3 ≤ n) : ¬ IsRealSet (bdLines b m q) := by
  have him : (Complex.exp (2 * Real.pi * Complex.I / m)).im ≠ 0 := by
    rw [show (2 * Real.pi * Complex.I / m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
    have hπ := Real.pi_pos
    have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ h1]; have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : ζ ^ m = 1 := (Complex.isPrimitiveRoot_exp m (by omega)).pow_eq_one
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  have h12 : i1 ≠ i2 := fun h => by simp [i1, i2, Fin.ext_iff] at h
  have h02 : i0 ≠ i2 := fun h => by simp [i0, i2, Fin.ext_iff] at h
  exact not_isRealSet_of_dvecs b.orthonormal h01 h12 h02 him
    (Or.inl ⟨i0, i1, h01, 1, one_pow m, rfl⟩) (Or.inl ⟨i1, i2, h12, ζ, hζ, rfl⟩)
    (Or.inl ⟨i2, i0, h02.symm, 1, one_pow m, rfl⟩)

end BD


section Conjugacy

variable [FiniteDimensional ℂ V]

theorem angleA_lt_one {m : ℕ} (hm : 2 ≤ m) : angleA m < 1 := by
  unfold angleA
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : Real.cos (2 * Real.pi / m) < 1 := by
    rw [← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ h1]; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  linarith

omit [FiniteDimensional ℂ V] in
/-- If the angle value `A(m) > 1/2` occurs in `bdLines b' m' q'`, then `m ≤ m'`. -/
theorem le_of_attains_angleA {n : ℕ} (b' : OrthonormalBasis (Fin n) ℂ V) {m m' q' : ℕ}
    (hm : 5 ≤ m) (hm' : 2 ≤ m') (h : Attains (bdLines b' m' q') (angleA m)) : m ≤ m' := by
  have hle := le_of_attains_of_boundedBy h (boundedBy_bdLines b' (by omega))
    (angleA_lt_one (by omega))
  have hhalf := half_lt_angleA hm
  have hA' : angleA m ≤ angleA m' := by
    unfold bdBound at hle
    rcases le_max_iff.mp hle with h1 | h1
    · exact h1
    · exfalso
      rcases le_max_iff.mp h1 with h2 | h2
      · linarith
      · split_ifs at h2 <;> linarith
  by_contra hlt
  push Not at hlt
  exact absurd (angleA_lt hm' hlt) (not_lt.mpr hA')

/-- **Conjugacy among the groups `G(m, p, n)`** [LT, §2.2]. For `m, m' ≥ 2`, `n ≥ 2` and
`(m, p, n), (m', p', n) ≠ (2, 2, 2)`: if `G(m, p, n)` and `G(m', p', n)` are conjugate in `U(V)`,
then `(m, p) = (m', p')`, or `n = 2` and the groups are `G(2, 1, 2)` and `G(4, 4, 2)`. -/
theorem monomialGroup_eq_of_conj {n : ℕ} (hn : 2 ≤ n) (b b' : OrthonormalBasis (Fin n) ℂ V)
    {m p m' p' : ℕ} (hm : 2 ≤ m) (hp : p ∣ m) (hm' : 2 ≤ m') (hp' : p' ∣ m')
    (h222 : ¬ (n = 2 ∧ m = 2 ∧ p = 2)) (h222' : ¬ (n = 2 ∧ m' = 2 ∧ p' = 2)) (u : V ≃ₗᵢ[ℂ] V)
    (h : (monomialGroup b m p).map (MulAut.conj u).toMonoidHom = monomialGroup b' m' p') :
    (m = m' ∧ p = p') ∨
      (n = 2 ∧ ((m = 2 ∧ p = 1 ∧ m' = 4 ∧ p' = 4) ∨ (m = 4 ∧ p = 4 ∧ m' = 2 ∧ p' = 1))) := by
  set q := m / p with hqdef
  set q' := m' / p' with hqdef'
  have hm0 : 0 < m := by omega
  have hm0' : 0 < m' := by omega
  have hpq : m = p * q := (Nat.mul_div_cancel' hp).symm
  have hpq' : m' = p' * q' := (Nat.mul_div_cancel' hp').symm
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hm0 hp) (Nat.pos_of_dvd_of_pos hp hm0)
  have hq1' : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hm0' hp') (Nat.pos_of_dvd_of_pos hp' hm0')
  have hqm : q ∣ m := ⟨p, by rw [hpq]; ring⟩
  have hqm' : q' ∣ m' := ⟨p', by rw [hpq']; ring⟩
  -- The root lines and their transport.
  set L := bdLines b m q
  set L' := bdLines b' m' q'
  have hL : rootLines (monomialGroup b m p) = L := rootLines_monomialGroup' b hm0 hp
  have hL' : rootLines (monomialGroup b' m' p') = L' := rootLines_monomialGroup' b' hm0' hp'
  have hmap : L' = mapLines u L := by rw [← hL', ← h, rootLines_map_conj, hL]
  have hback : L = mapLines u.symm L' := by rw [hmap, mapLines_symm]
  have tA : ∀ c, Attains L c ↔ Attains L' c := fun c =>
    ⟨fun h => hmap ▸ attains_mapLines u h, fun h => hback ▸ attains_mapLines u.symm h⟩
  have tT : Has45Triple L ↔ Has45Triple L' :=
    ⟨fun h => hmap ▸ has45Triple_mapLines u h, fun h => hback ▸ has45Triple_mapLines u.symm h⟩
  have tR : IsRealSet L ↔ IsRealSet L' :=
    ⟨fun h => hmap ▸ isRealSet_mapLines u h, fun h => hback ▸ isRealSet_mapLines u.symm h⟩
  have tQ : ∀ k, HasReflOfOrder (monomialGroup b m p) k ↔
      HasReflOfOrder (monomialGroup b' m' p') k :=
    fun k => ⟨fun h' => h ▸ hasReflOfOrder_map_conj u h', fun h' => by
      have := hasReflOfOrder_map_conj u⁻¹ h'
      rwa [← h, map_conj_symm] at this⟩
  -- The value of `m`.
  have hmm : 5 ≤ m ∨ 5 ≤ m' → m = m' := by
    intro h5
    rcases h5 with h5 | h5
    · have h1 := le_of_attains_angleA b' h5 hm' ((tA _).mp (attains_angleA b hn hm0))
      have h2 := le_of_attains_angleA b (by omega) hm ((tA _).mpr (attains_angleA b' hn hm0'))
      omega
    · have h2 := le_of_attains_angleA b h5 hm ((tA _).mpr (attains_angleA b' hn hm0'))
      have h1 := le_of_attains_angleA b' (by omega) hm' ((tA _).mp (attains_angleA b hn hm0))
      omega
  -- The value of `q` if it is at least `3`.
  have hqq : 3 ≤ q ∨ 3 ≤ q' → q = q' := by
    have step : ∀ {k : ℕ}, 3 ≤ k → HasReflOfOrder (monomialGroup b m p) k →
        HasReflOfOrder (monomialGroup b' m' p') k → k ∣ q ∧ k ∣ q' := by
      intro k hk h1 h2
      obtain ⟨r, hrM, hr, hrk⟩ := h1
      obtain ⟨r', hrM', hr', hrk'⟩ := h2
      refine ⟨?_, ?_⟩
      · rcases orderOf_isReflection_monomialGroup b hm0 hrM hr with h0 | h0 <;> rw [hrk] at h0
        · omega
        · exact h0
      · rcases orderOf_isReflection_monomialGroup b' hm0' hrM' hr' with h0 | h0 <;> rw [hrk'] at h0
        · omega
        · exact h0
    intro h3
    rcases h3 with h3 | h3
    · obtain ⟨r, hrM, hr, hrq, -⟩ := exists_diag_reflection b hp (by omega) ⟨0, by omega⟩
      have h1 : HasReflOfOrder (monomialGroup b m p) q := ⟨r, hrM, hr, hrq⟩
      obtain ⟨-, d1⟩ := step h3 h1 ((tQ q).mp h1)
      have h3' : 3 ≤ q' := le_trans h3 (Nat.le_of_dvd (by omega) d1)
      obtain ⟨r', hrM', hr', hrq', -⟩ := exists_diag_reflection b' hp' (by omega) ⟨0, by omega⟩
      have h1' : HasReflOfOrder (monomialGroup b' m' p') q' := ⟨r', hrM', hr', hrq'⟩
      obtain ⟨d2, -⟩ := step h3' ((tQ q').mpr h1') h1'
      exact Nat.dvd_antisymm d1 d2
    · obtain ⟨r', hrM', hr', hrq', -⟩ := exists_diag_reflection b' hp' (by omega) ⟨0, by omega⟩
      have h1' : HasReflOfOrder (monomialGroup b' m' p') q' := ⟨r', hrM', hr', hrq'⟩
      obtain ⟨d1, -⟩ := step h3 ((tQ q').mpr h1') h1'
      have h3' : 3 ≤ q := le_trans h3 (Nat.le_of_dvd (by omega) d1)
      obtain ⟨r, hrM, hr, hrq, -⟩ := exists_diag_reflection b hp (by omega) ⟨0, by omega⟩
      have h1 : HasReflOfOrder (monomialGroup b m p) q := ⟨r, hrM, hr, hrq⟩
      obtain ⟨-, d2⟩ := step h3' h1 ((tQ q).mp h1)
      exact Nat.dvd_antisymm d2 d1
  -- Closed forms of the remaining invariants.
  have aL : ∀ {n' : ℕ} (c : OrthonormalBasis (Fin n') ℂ V) {k r : ℕ}, 2 ≤ n' → 0 < k →
      (Attains (bdLines c k r) (1 / 2) ↔ (2 ≤ r ∨ 4 ∣ k)) := by
    intro n' c k r hn' hk
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · by_contra hc; push Not at hc; exact not_attains_half c hk (by omega) hc.2 h'
    · rcases h' with h' | h'
      · exact attains_half_coord c hn' h'
      · exact attains_half_four c hn' h'
  have tL : ∀ {n' : ℕ} (c : OrthonormalBasis (Fin n') ℂ V) {k r : ℕ}, 2 ≤ n' → 0 < k →
      (Has45Triple (bdLines c k r) ↔ (2 ≤ r ∧ 4 ∣ k)) := by
    intro n' c k r hn' hk
    refine ⟨fun h' => ?_, fun h' => has45Triple_bd c hn' h'.1 h'.2⟩
    by_contra hc
    exact not_has45Triple_bd c hk (by
      by_cases h2 : 2 ≤ r
      · exact Or.inr fun h4 => hc ⟨h2, h4⟩
      · exact Or.inl (by omega)) h'
  have rL : ∀ {n' : ℕ} (c : OrthonormalBasis (Fin n') ℂ V) {k r : ℕ}, 3 ≤ n' → 2 ≤ k →
      (IsRealSet (bdLines c k r) ↔ k = 2) := by
    intro n' c k r hn' hk
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · by_contra hc; exact not_isRealSet_bd c (by omega) hn' h'
    · subst h'; exact isRealSet_bd_two c
  have hA : (2 ≤ q ∨ 4 ∣ m) ↔ (2 ≤ q' ∨ 4 ∣ m') := by
    rw [← aL b hn hm0, ← aL b' hn hm0']; exact tA _
  have hT : (2 ≤ q ∧ 4 ∣ m) ↔ (2 ≤ q' ∧ 4 ∣ m') := by
    rw [← tL b hn hm0, ← tL b' hn hm0']; exact tT
  have hR : 3 ≤ n → (m = 2 ↔ m' = 2) := fun hn3 => by
    rw [← rL b hn3 hm, ← rL b' hn3 hm']; exact tR
  have hpp : m = m' → q = q' → p = p' := by
    intro e1 e2
    rw [e1, e2] at hpq
    exact Nat.eq_of_mul_eq_mul_right (by omega) (hpq.symm.trans hpq')
  by_cases hbig : 5 ≤ m ∨ 5 ≤ m'
  · have e1 := hmm hbig
    by_cases hq3 : 3 ≤ q ∨ 3 ≤ q'
    · exact Or.inl ⟨e1, hpp e1 (hqq hq3)⟩
    · push Not at hq3
      by_cases e2 : q = q'
      · exact Or.inl ⟨e1, hpp e1 e2⟩
      · exfalso
        subst e1
        by_cases h4 : 4 ∣ m
        · have := hT; simp only [h4, and_true] at this; omega
        · have := hA; simp only [h4, or_false] at this; omega
  · push Not at hbig
    obtain ⟨hm5, hm5'⟩ := hbig
    by_cases hq3 : 3 ≤ q ∨ 3 ≤ q'
    · have e2 := hqq hq3
      have hqle : q ≤ m := Nat.le_of_dvd hm0 hqm
      have hqle' : q' ≤ m' := Nat.le_of_dvd hm0' hqm'
      have e1 : m = m' := by
        rcases hq3 with h3 | h3 <;> interval_cases m <;> interval_cases m' <;> omega
      exact Or.inl ⟨e1, hpp e1 e2⟩
    · push Not at hq3
      obtain ⟨hq2, hq2'⟩ := hq3
      rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
      · interval_cases m <;> interval_cases m' <;> interval_cases q <;> interval_cases q' <;>
          norm_num at hA <;> norm_num at hT <;> norm_num at hqm <;> norm_num at hqm' <;> omega
      · have hR' := hR hn3
        interval_cases m <;> interval_cases m' <;> interval_cases q <;> interval_cases q' <;>
          norm_num at hA <;> norm_num at hT <;> norm_num at hR' <;> norm_num at hqm <;>
          norm_num at hqm' <;> omega

end Conjugacy


section Exceptional

/-! ### `G(2, 1, 2)` and `G(4, 4, 2)` are conjugate -/

variable [FiniteDimensional ℂ V] (b : OrthonormalBasis (Fin 2) ℂ V)

/-- The scalar `1/√2`. -/
noncomputable def sq2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem sq2_ne_zero : sq2 ≠ 0 := by
  simp only [sq2, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]; positivity

theorem conj_sq2 : starRingEnd ℂ sq2 = sq2 := Complex.conj_ofReal _

theorem sq2_mul : sq2 * sq2 = 1 / 2 := by
  simp only [sq2]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- The basis `c₀ = (b₀ + i b₁)/√2`, `c₁ = (-b₀ + i b₁)/√2`. -/
noncomputable def cvec : Fin 2 → V :=
  ![sq2 • (b 0 + Complex.I • b 1), sq2 • (-b 0 + Complex.I • b 1)]

omit [FiniteDimensional ℂ V] in
theorem orthonormal_cvec : Orthonormal ℂ (cvec b) := by
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  have hs := sq2_mul
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cvec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_left,
      inner_neg_right, hbb, conj_sq2, -inner_self_eq_norm_sq_to_K] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> first | ring1 | linear_combination (2 : ℂ) * hs

/-- `cvec b` as an orthonormal basis. -/
noncomputable def cBasis : OrthonormalBasis (Fin 2) ℂ V :=
  OrthonormalBasis.mk (orthonormal_cvec b)
    ((orthonormal_cvec b).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_eq_card_basis b.toBasis, Fintype.card_fin])).ge

theorem cBasis_apply (i : Fin 2) : cBasis b i = cvec b i := by simp [cBasis]

omit [FiniteDimensional ℂ V] in
theorem span_eq_of_eq_smul {v w : V} {k : ℂ} (hk : k ≠ 0) (h : w = k • v) : ℂ ∙ w = ℂ ∙ v := by
  rw [h]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hk) v

/-- `B_2^{(2)}(b) = D_2^{(4)}(c)`. -/
theorem bdLines_two_eq_dLines_four : bdLines b 2 2 = dLines (cBasis b) 4 := by
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  have fin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  have hs := sq2_ne_zero
  have hI : Complex.I ^ 4 = 1 := I_pow_four
  -- The four lines `c₀ - ζ c₁`.
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  have coords : ∀ x y : V, (∀ i, inner ℂ (b i) x = inner ℂ (b i) y) → x = y := fun x y h =>
    InnerProductSpace.ext_inner_left_basis b.toBasis fun i => by simpa using h i
  have e1 : cvec b 0 - (1 : ℂ) • cvec b 1 = (2 * sq2) • b 0 := by
    refine coords _ _ fun i => ?_
    fin_cases i <;> simp [cvec, inner_add_right, inner_smul_right, hbb]
    ring
  have e2 : cvec b 0 - (-1 : ℂ) • cvec b 1 = (2 * sq2 * Complex.I) • b 1 := by
    refine coords _ _ fun i => ?_
    fin_cases i <;> simp [cvec, inner_add_right, inner_smul_right, hbb]
    ring
  have e3 : cvec b 0 - Complex.I • cvec b 1 =
      (sq2 * (1 + Complex.I)) • (b 0 - (-1 : ℂ) • b 1) := by
    refine coords _ _ fun i => ?_
    fin_cases i <;> simp [cvec, inner_add_right, inner_sub_right, inner_smul_right,
      inner_neg_right, hbb]
    all_goals first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  have e4 : cvec b 0 - (-Complex.I) • cvec b 1 =
      (sq2 * (1 - Complex.I)) • (b 0 - (1 : ℂ) • b 1) := by
    refine coords _ _ fun i => ?_
    fin_cases i <;> simp [cvec, inner_add_right, inner_sub_right, inner_smul_right,
      inner_neg_right, hbb]
    all_goals first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  have k1 : (2 : ℂ) * sq2 ≠ 0 := mul_ne_zero two_ne_zero hs
  have k2 : (2 : ℂ) * sq2 * Complex.I ≠ 0 := mul_ne_zero k1 Complex.I_ne_zero
  have k3 : sq2 * (1 + Complex.I) ≠ 0 := mul_ne_zero hs (by
    intro h; have := congrArg Complex.re h; simp at this)
  have k4 : sq2 * (1 - Complex.I) ≠ 0 := mul_ne_zero hs (by
    intro h; have := congrArg Complex.re h; simp at this)
  -- Reversing a line `c₁ - ζ c₀`.
  have rev : ∀ ζ : ℂ, ζ ^ 4 = 1 → ℂ ∙ (cvec b 1 - ζ • cvec b 0) =
      ℂ ∙ (cvec b 0 - starRingEnd ℂ ζ • cvec b 1) := fun ζ hζ => by
    have hc := conj_mul_of_pow_four hζ
    have hc' : ζ * starRingEnd ℂ ζ = 1 := by rw [mul_comm]; exact hc
    refine span_eq_of_eq_smul (k := -ζ) (neg_ne_zero.mpr fun h => by rw [h] at hc; simp at hc) ?_
    rw [smul_sub, smul_smul, show -ζ * starRingEnd ℂ ζ = -1 by linear_combination -hc']
    module
  -- The lines of `D_2^{(4)}(c)` in terms of `b`.
  have mem0 : ∀ ζ : ℂ, ζ ^ 4 = 1 → ℂ ∙ (cvec b 0 - ζ • cvec b 1) ∈ bdLines b 2 2 := by
    intro ζ hζ
    rcases eq_of_pow_four hζ with rfl | rfl | rfl | rfl
    · rw [span_eq_of_eq_smul k1 e1]; exact Or.inr ⟨le_rfl, 0, rfl⟩
    · rw [span_eq_of_eq_smul k2 e2]; exact Or.inr ⟨le_rfl, 1, rfl⟩
    · rw [span_eq_of_eq_smul k3 e3]; exact Or.inl ⟨0, 1, h01, -1, by norm_num, rfl⟩
    · rw [span_eq_of_eq_smul k4 e4]; exact Or.inl ⟨0, 1, h01, 1, one_pow 2, rfl⟩
  ext ℓ; constructor
  · rintro (⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨-, i, rfl⟩)
    · have hζ' : ζ = 1 ∨ ζ = -1 := by
        have : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (by linear_combination h)
        · exact Or.inr (by linear_combination h)
      have hrev : ∀ v w : V, ℂ ∙ (v - (-1 : ℂ) • w) = ℂ ∙ (w - (-1 : ℂ) • v) := fun v w => by
        congr 2; module
      have hrev' : ∀ v w : V, ℂ ∙ (v - (1 : ℂ) • w) = ℂ ∙ (w - (1 : ℂ) • v) := fun v w =>
        span_eq_of_eq_smul (k := -1) (by norm_num) (by module)
      rcases fin2 h with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp at hhj <;>
        rcases hζ' with rfl | rfl
      · rw [← span_eq_of_eq_smul k4 e4]
        exact ⟨0, 1, h01, -Complex.I, by rw [neg_pow, hI]; norm_num, by
          rw [cBasis_apply, cBasis_apply]⟩
      · rw [← span_eq_of_eq_smul k3 e3]; exact ⟨0, 1, h01, Complex.I, hI, by
          rw [cBasis_apply, cBasis_apply]⟩
      · rw [hrev', ← span_eq_of_eq_smul k4 e4]
        exact ⟨0, 1, h01, -Complex.I, by rw [neg_pow, hI]; norm_num, by
          rw [cBasis_apply, cBasis_apply]⟩
      · rw [hrev, ← span_eq_of_eq_smul k3 e3]; exact ⟨0, 1, h01, Complex.I, hI, by
          rw [cBasis_apply, cBasis_apply]⟩
    · rcases fin2 i with rfl | rfl
      · rw [← span_eq_of_eq_smul k1 e1]; exact ⟨0, 1, h01, 1, one_pow 4, by
          rw [cBasis_apply, cBasis_apply]⟩
      · rw [← span_eq_of_eq_smul k2 e2]; exact ⟨0, 1, h01, -1, by norm_num, by
          rw [cBasis_apply, cBasis_apply]⟩
  · rintro ⟨h, j, hhj, ζ, hζ, rfl⟩
    rw [cBasis_apply, cBasis_apply]
    rcases fin2 h with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp at hhj
    · exact mem0 ζ hζ
    · rw [rev ζ hζ]; exact mem0 _ (by rw [← map_pow, hζ, map_one])

/-- **`G(2, 1, 2) = G(4, 4, 2)`** with respect to the bases `b` and `c` [LT, Example 2.11 (vii)]:
both are generated by the reflections in the lines `ℂ b₀`, `ℂ b₁`, `ℂ (b₀ ± b₁)`. -/
theorem monomialGroup_two_one_eq : monomialGroup b 2 1 = monomialGroup (cBasis b) 4 4 := by
  have h2 : ∀ r ∈ monomialGroup b 2 1, IsReflection (linMap r) → orderOf r = 2 := by
    intro r hr hrr
    rcases orderOf_isReflection_monomialGroup b (by norm_num) hr hrr with h | h
    · exact h
    · have hpos : 0 < orderOf r := (isOfFinOrder_linMap_iff r).mp hrr.1 |>.orderOf_pos
      have : orderOf r ≤ 2 := Nat.le_of_dvd (by norm_num) h
      interval_cases hk : orderOf r
      · exfalso
        rw [orderOf_eq_one_iff] at hk
        subst hk
        have := hrr.2
        have h0 : (1 : End ℂ V) - linMap (1 : V ≃ₗᵢ[ℂ] V) = 0 := sub_eq_zero.mpr rfl
        rw [h0, LinearMap.range_zero, finrank_bot] at this
        exact zero_ne_one this
      · rfl
  rw [← lineReflectionGroup_rootLines (isUnitaryReflectionGroup_monomialGroup b (by norm_num)
    (one_dvd 2)) h2, rootLines_monomialGroup' b (by norm_num) (one_dvd 2)]
  rw [show (2 : ℕ) / 1 = 2 from rfl]
  change lineReflectionGroup (bdLines b 2 2) = _
  rw [bdLines_two_eq_dLines_four, (dLines_spec (cBasis b) (by norm_num)).2.2]

/-- `G(2, 1, 2)` and `G(4, 4, 2)` are conjugate, with respect to any orthonormal bases. -/
theorem monomialGroup_two_one_conj (b b' : OrthonormalBasis (Fin 2) ℂ V) :
    ∃ u : V ≃ₗᵢ[ℂ] V, (monomialGroup b 2 1).map (MulAut.conj u).toMonoidHom =
      monomialGroup b' 4 4 := by
  refine ⟨(cBasis b).repr.trans b'.repr.symm, ?_⟩
  rw [monomialGroup_two_one_eq, map_conj_monomialGroup]
  ext g
  simp only [mem_monomialGroup, OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
    OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]

end Exceptional

end ComplexReflectionGroup
