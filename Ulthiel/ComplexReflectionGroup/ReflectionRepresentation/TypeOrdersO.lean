/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersN
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.MonomialStructure

/-!
# The order of the groups of type `O₄`

The line system `O₄` is that of [LT, §7.6.2]. Lehrer and Taylor compute the order of its group
from the action on special frames [LT, Corollary 8.47 (i)]; our computation via the order formula
is our own.

Let `e₀, …, e₃` be orthonormal. The lines of `O₄` are the `24` lines of the vectors `eₐ - ζ e_b`
with `ζ⁴ = 1`, the `4` coordinate lines and the `32` lines of the vectors `∑ τᵢ eᵢ` with `τᵢ⁴ = 1`
and `(∏ τᵢ)² = 1` (`ComplexReflectionGroup.ncard_o4`); the model with `(∏ τᵢ)² = -1` arises from
this one by replacing `e₀` by `i e₀`. We take `v = (1 + i) e₀`. The roots `(1 + i) eₐ` and
`½ (1 + i) ∑ τᵢ eᵢ` have inner product `τ̄ₐ`, and every root `eₐ - ζ e_b` has inner product `1`
with a suitable pattern root; hence `W(O₄)` is transitive on its lines
(`ComplexReflectionGroup.orbit_o4`). As for `N₄`, the scalars `c` with `c v` in the orbit of `v`
are the units `±1, ±i` of `ℤ[i]`. The lines orthogonal to `v` form `B₃^{(4)}` on `e₁, e₂, e₃`.
Since its reflections have order `2`, it generates `G(4, 2, 3)`
(`ComplexReflectionGroup.lineReflectionGroup_bLines_four`), of order `3! · 4³ / 2 = 192`. Hence
`|W(O₄)| = 60 · 4 · 192 = 46080` (`ComplexReflectionGroup.card_of_isPrimGroup_o4`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section GFourTwo

omit [FiniteDimensional ℂ V] in
/-- The reflections of `G(4, 2, n)` have order `2`. -/
theorem orderOf_eq_two_of_mem_monomialGroup_four_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) {r : V ≃ₗᵢ[ℂ] V} (hrM : r ∈ monomialGroup b 4 2)
    (hr : IsReflection (linMap r)) : orderOf r = 2 := by
  have hbb := orthonormal_iff_ite.mp b.orthonormal
  rcases (isReflection_iff_of_mem_monomialGroup b (by norm_num) hrM).mp hr with
    ⟨i, θ, hθ1, hθ, hri, hrk⟩ | ⟨i, j, θ, hij, -, hri, hrj, hrk⟩
  · have hθ' : θ = -1 := by
      norm_num at hθ
      exact hθ.resolve_left hθ1
    have hr2 : r ^ 2 = 1 := ext_basis b fun k => by
      rw [pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_one,
        id]
      by_cases hki : k = i
      · subst hki; rw [hri, map_smul, hri, smul_smul, hθ']; norm_num
      · rw [hrk k hki, hrk k hki]
    have hr1 : r ≠ 1 := by
      rintro rfl
      have := congrArg (inner ℂ (b i)) hri
      rw [LinearIsometryEquiv.coe_one, id, inner_smul_right, hbb] at this
      simp only [↓reduceIte, mul_one] at this
      exact hθ1 this.symm
    exact orderOf_eq_prime hr2 hr1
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

/-- `W(B_n^{(4)}) = G(4, 2, n)`. -/
theorem lineReflectionGroup_bLines_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) : lineReflectionGroup (bLines b 4) = monomialGroup b 4 2 := by
  have hB : rootLines (monomialGroup b 4 2) = bLines b 4 := by
    rw [rootLines_monomialGroup' b (by norm_num) (by norm_num), bLines]
    congr 1
    ext ℓ
    simp [eq_comm]
  rw [← hB]
  exact lineReflectionGroup_rootLines
    (isUnitaryReflectionGroup_monomialGroup b (by norm_num) (by norm_num))
    fun r hr hrr => orderOf_eq_two_of_mem_monomialGroup_four_two b hr hrr

/-- **The order of `W(B_n^{(4)})`** on an orthonormal family is `n! · 4ⁿ / 2`, the order of
`G(4, 2, n)` [LT, §2.2]. -/
theorem card_bLines_four {n : ℕ} [NeZero n] {f : Fin n → V} (hf : Orthonormal ℂ f) :
    Nat.card (lineReflectionGroup (bLines f 4)) = n.factorial * (4 ^ n / 2) := by
  set K := span ℂ (Set.range f)
  set f' : Fin n → K := fun i => ⟨f i, subset_span ⟨i, rfl⟩⟩
  have hf' : Orthonormal ℂ f' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    exact orthonormal_iff_ite.mp hf i j
  have hspan : span ℂ (Set.range f') = ⊤ := by
    have : Set.range f' = ((↑) : K → V) ⁻¹' Set.range f := by
      ext x
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
    rw [this]
    exact Submodule.span_span_coe_preimage
  have hcomap : ∀ x : K, (ℂ ∙ (x : V)).comap K.subtype = ℂ ∙ x := by
    intro x
    rw [← Submodule.comap_map_eq_of_injective K.injective_subtype (ℂ ∙ x), Submodule.map_span,
      Set.image_singleton]
    rfl
  have hres : restrictLines K (bLines f 4) = bLines f' 4 := by
    ext ℓ'
    constructor
    · rintro ⟨_, (⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, b, hab, ζ, hζ, hcomap (f' a - ζ • f' b)⟩
      · exact Or.inr ⟨i, (hcomap (f' i)).symm⟩
    · rintro (⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, Or.inl ⟨a, b, hab, ζ, hζ, rfl⟩, hcomap (f' a - ζ • f' b)⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, hcomap (f' i)⟩
  rw [← card_restrictLines fun ℓ hℓ => bLines_le_span hℓ, hres]
  have hB : ⇑(OrthonormalBasis.mk hf' hspan.ge) = f' := OrthonormalBasis.coe_mk _ _
  rw [← hB, lineReflectionGroup_bLines_four,
    card_monomialGroup (OrthonormalBasis.mk hf' hspan.ge) (by norm_num) (by norm_num),
    Fintype.card_fin]

end GFourTwo

section O4Patterns

theorem unit4_eq_pow (k : Fin 4) : unit4 k = Complex.I ^ (k : ℕ) := by
  fin_cases k <;> simp [unit4, pow_succ]

/-- The normalized patterns `(1, ζ₁, ζ₂, ζ₃)`. -/
noncomputable def o4Pattern (k : Fin 4 × Fin 4 × Fin 4) : Fin 4 → ℂ :=
  ![1, unit4 k.1, unit4 k.2.1, unit4 k.2.2]

theorem o4Pattern_pow (k : Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : o4Pattern k i ^ 4 = 1 := by
  fin_cases i <;> simp [o4Pattern, unit4_pow]

theorem sq_prod_o4Pattern_eq_one_iff (k : Fin 4 × Fin 4 × Fin 4) :
    (∏ i, o4Pattern k i) ^ 2 = 1 ↔ ((k.1 : ℕ) + k.2.1 + k.2.2) % 2 = 0 := by
  rw [Fin.prod_univ_four]
  simp only [o4Pattern, Matrix.cons_val, one_mul, unit4_eq_pow, ← pow_add]
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq, neg_one_pow_eq_one_iff_even (by norm_num),
    Nat.even_iff]

end O4Patterns

section O4

variable {e : Fin 4 → V} (he : Orthonormal ℂ e)
include he

omit [FiniteDimensional ℂ V] he in
theorem coord_mem_o4Model (a : Fin 4) : ℂ ∙ ((1 + Complex.I) • e a) ∈ o4Model e 1 := by
  rw [span_smul_of_ne_zero (by intro h; have := congrArg Complex.re h; simp at this)]
  exact Or.inl (Or.inr ⟨a, rfl⟩)

omit [FiniteDimensional ℂ V] he in
theorem dLine_mem_o4Model {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ℂ ∙ (e a - ζ • e b) ∈ o4Model e 1 :=
  Or.inl (Or.inl ⟨a, b, hab, ζ, hζ, rfl⟩)

omit [FiniteDimensional ℂ V] he in
theorem pattern_mem_o4Model {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : (∏ i, τ i) ^ 2 = 1) :
    ℂ ∙ (((1 + Complex.I) / 2) • patternVec e τ) ∈ o4Model e 1 := by
  rw [span_smul_of_ne_zero (by intro h; have := congrArg Complex.re h; simp at this)]
  exact Or.inr ⟨τ, hτ, hp, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem inner_coord_self (a : Fin 4) :
    inner ℂ ((1 + Complex.I) • e a) ((1 + Complex.I) • e a) = (2 : ℂ) := by
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he a a]
  simp only [↓reduceIte, mul_one, map_add, map_one, Complex.conj_I]
  linear_combination (-1 : ℂ) * Complex.I_sq

omit [FiniteDimensional ℂ V] in
theorem inner_pattern_self {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) :
    inner ℂ (((1 + Complex.I) / 2) • patternVec e τ) (((1 + Complex.I) / 2) • patternVec e τ) =
      (2 : ℂ) := by
  rw [inner_smul_left, inner_smul_right, inner_patternVec_self he hτ, ← mul_assoc,
    conj_alpha_mul_alpha]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem inner_pattern_coord (τ : Fin 4 → ℂ) (a : Fin 4) :
    inner ℂ (((1 + Complex.I) / 2) • patternVec e τ) ((1 + Complex.I) • e a) =
      starRingEnd ℂ (τ a) := by
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm, inner_f_patternVec he]
  simp only [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
  linear_combination (-starRingEnd ℂ (τ a) / 2) * Complex.I_sq

omit [FiniteDimensional ℂ V] in
theorem coord_ne_zero : (1 + Complex.I) • e 0 ≠ 0 := by
  intro h; have := inner_coord_self he 0; rw [h, inner_zero_left] at this; norm_num at this

/-- **`W(O₄)` reaches every pattern line** from the line of `e₀`. -/
theorem reach_pattern_o4 {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : (∏ i, τ i) ^ 2 = 1) :
    ∃ g ∈ lineReflectionGroup (o4Model e 1), (ℂ ∙ ((1 + Complex.I) • e 0)).map (linMap g) =
      ℂ ∙ (((1 + Complex.I) / 2) • patternVec e τ) := by
  refine exists_map_eq_of_inner (coord_ne_zero he) (pattern_mem_o4Model hτ hp)
    (coord_mem_o4Model 0) (inner_pattern_self he hτ) (inner_coord_self he 0) ?_
    ⟨1, one_mem _, by rw [map_span_eq]; rfl⟩
  rw [← inner_conj_symm, inner_pattern_coord he, Complex.conj_conj, mul_comm]
  exact conj_mul_of_pow_four (hτ 0)

/-- **`W(O₄)` reaches every coordinate line.** -/
theorem reach_coord_o4 (a : Fin 4) :
    ∃ g ∈ lineReflectionGroup (o4Model e 1), (ℂ ∙ ((1 + Complex.I) • e 0)).map (linMap g) =
      ℂ ∙ ((1 + Complex.I) • e a) := by
  refine exists_map_eq_of_inner (coord_ne_zero he) (coord_mem_o4Model a)
    (pattern_mem_o4Model (fun _ => one_pow 4) (by simp)) (inner_coord_self he a)
    (inner_pattern_self he fun _ => one_pow 4) ?_
    (reach_pattern_o4 he (fun _ => one_pow 4) (by simp))
  rw [inner_pattern_coord he]; simp

/-- **`W(O₄)` reaches every line of `D₄^{(4)}`.** -/
theorem reach_dLine_o4 {a b : Fin 4} (hab : a ≠ b) {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ∃ g ∈ lineReflectionGroup (o4Model e 1), (ℂ ∙ ((1 + Complex.I) • e 0)).map (linMap g) =
      ℂ ∙ (e a - ζ • e b) := by
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    have : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
    exact this a b
  have hIζ : (Complex.I * ζ) ^ 4 = 1 := by rw [mul_pow, I_pow_four, hζ, one_mul]
  have hIζ0 : Complex.I * ζ ≠ 0 := by intro h; rw [h] at hIζ; norm_num at hIζ
  set τ := twoPt b c (Complex.I * ζ)
  have hτ : ∀ i, τ i ^ 4 = 1 := twoPt_pow hIζ b c
  have hp : (∏ i, τ i) ^ 2 = 1 := by rw [prod_twoPt hIζ0, one_pow]
  have hτa : τ a = 1 := twoPt_apply_of_ne hab (Ne.symm hca) _
  have hτb : τ b = Complex.I * ζ := twoPt_apply_left (Ne.symm hcb) _
  refine exists_map_eq_of_inner (coord_ne_zero he) (dLine_mem_o4Model hab hζ)
    (pattern_mem_o4Model hτ hp) (inner_sub_smul_self he hab hζ) (inner_pattern_self he hτ) ?_
    (reach_pattern_o4 he hτ hp)
  have hζc := conj_mul_of_pow_four hζ
  have : inner ℂ (e a - ζ • e b) (((1 + Complex.I) / 2) • patternVec e τ) = 1 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_f_patternVec he,
      inner_f_patternVec he, hτa, hτb]
    linear_combination (-(1 + Complex.I) / 2 * Complex.I) * hζc - (1 / 2 : ℂ) * Complex.I_sq
  rw [← inner_conj_symm, this]; simp

/-- **`W(O₄)` is transitive on its lines.** -/
theorem orbit_o4 : {m | ∃ g ∈ lineReflectionGroup (o4Model e 1),
    (ℂ ∙ ((1 + Complex.I) • e 0)).map (linMap g) = m} = o4Model e 1 := by
  have hL := o4Model_eq_latticeLines he
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup (by rw [hL]; exact finite_o4 he)
      (by rw [hL]; exact isStarClosed_latticeLines (isIntegralLattice_o4Lattice he)) hg _
      (coord_mem_o4Model 0)
  rintro ℓ ((⟨a, b, hab, ζ, hζ, rfl⟩ | ⟨a, rfl⟩) | ⟨τ, hτ, hp, rfl⟩)
  · exact reach_dLine_o4 he hab hζ
  · show _ ∈ {m | _}
    dsimp only
    rw [← span_smul_of_ne_zero (c := 1 + Complex.I)
      (by intro h; have := congrArg Complex.re h; simp at this) (e a)]
    exact reach_coord_o4 he a
  · rw [← span_smul_of_ne_zero (c := (1 + Complex.I) / 2)
      (by intro h; have := congrArg Complex.re h; simp at this) (patternVec e τ)]
    exact reach_pattern_o4 he hτ hp

/-! ### The number of lines -/

omit [FiniteDimensional ℂ V] he in
/-- Every pattern line with `(∏ τᵢ)² = 1` is the line of a normalized pattern. -/
theorem exists_o4Pattern {τ : Fin 4 → ℂ} (hτ : ∀ i, τ i ^ 4 = 1) (hp : (∏ i, τ i) ^ 2 = 1) :
    ∃ k : Fin 4 × Fin 4 × Fin 4, ((k.1 : ℕ) + k.2.1 + k.2.2) % 2 = 0 ∧
      ℂ ∙ patternVec e τ = ℂ ∙ patternVec e (o4Pattern k) := by
  set σ : Fin 4 → ℂ := fun i => starRingEnd ℂ (τ 0) * τ i
  have hσ : ∀ i, σ i ^ 4 = 1 := fun i => by
    simp only [σ]; rw [mul_pow, ← map_pow, hτ, hτ, map_one, one_mul]
  obtain ⟨k₁, hk₁⟩ := exists_unit4 (hσ 1)
  obtain ⟨k₂, hk₂⟩ := exists_unit4 (hσ 2)
  obtain ⟨k₃, hk₃⟩ := exists_unit4 (hσ 3)
  have h0 := conj_mul_of_pow_four (hτ 0)
  have hσp : ∏ i, σ i = ∏ i, τ i := by
    have : ∏ i, σ i = starRingEnd ℂ (τ 0) ^ 4 * ∏ i, τ i := by
      simp only [σ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this, ← map_pow, hτ, map_one, one_mul]
  have hσk : o4Pattern (k₁, k₂, k₃) = σ := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact hk₁
    · exact hk₂
    · exact hk₃
  have hτ0 : τ 0 ≠ 0 := by
    intro h; have := hτ 0; rw [h] at this; norm_num at this
  refine ⟨(k₁, k₂, k₃), (sq_prod_o4Pattern_eq_one_iff _).mp (by rw [hσk, hσp]; exact hp),
    span_eq_of_eq_smul hτ0 ?_⟩
  rw [hσk]
  simp only [patternVec, σ, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by congr 1; linear_combination (-τ i) * h0

omit [FiniteDimensional ℂ V] in
/-- **`O₄` has `60` lines** [LT, Table D.2]. -/
theorem ncard_o4 : (o4Model e 1).ncard = 60 := by
  classical
  have ho := orthonormal_iff_ite.mp he
  set P := Finset.univ.filter fun k : Fin 4 × Fin 4 × Fin 4 => ((k.1 : ℕ) + k.2.1 + k.2.2) % 2 = 0
  have hP : patternLines e (fun p => p ^ 2 = 1) =
      (fun k => ℂ ∙ patternVec e (o4Pattern k)) '' ↑P := by
    apply le_antisymm
    · rintro _ ⟨τ, hτ, hp, rfl⟩
      obtain ⟨k, hk, hkτ⟩ := exists_o4Pattern (e := e) hτ hp
      exact ⟨k, by simpa [P] using hk, hkτ.symm⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨o4Pattern k, o4Pattern_pow k,
        (sq_prod_o4Pattern_eq_one_iff k).mpr (by simpa [P] using hk), rfl⟩
  have hinj : Function.Injective fun k => ℂ ∙ patternVec e (o4Pattern k) := by
    intro k k' h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ patternVec e (o4Pattern k) = ℂ ∙ patternVec e (o4Pattern k') from h) ▸
        Submodule.mem_span_singleton_self (patternVec e (o4Pattern k)))
    have h0 := congrArg (inner ℂ (e 0)) ht
    rw [inner_smul_right, inner_f_patternVec he, inner_f_patternVec he] at h0
    simp only [o4Pattern, Matrix.cons_val_zero, mul_one] at h0
    rw [h0, one_smul] at ht
    have h1 := congrArg (inner ℂ (e 1)) ht
    have h2 := congrArg (inner ℂ (e 2)) ht
    have h3 := congrArg (inner ℂ (e 3)) ht
    rw [inner_f_patternVec he, inner_f_patternVec he] at h1 h2 h3
    exact Prod.ext (unit4_injective h1.symm)
      (Prod.ext (unit4_injective h2.symm) (unit4_injective h3.symm))
  have hcinj : Function.Injective fun i : Fin 4 => ℂ ∙ e i := by
    intro i j h
    by_contra hij
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ e i = ℂ ∙ e j from h) ▸ Submodule.mem_span_singleton_self (e i))
    have := congrArg (inner ℂ (e i)) ht
    rw [inner_smul_right, ho, ho] at this
    simp [hij] at this
  have hzero : ∀ (x : V) (c : Fin 4), inner ℂ (e c) x = 0 → ∀ τ : Fin 4 → ℂ,
      (∀ i, τ i ^ 4 = 1) → ℂ ∙ x ≠ ℂ ∙ patternVec e τ := by
    intro x c hx τ hτ hℓ
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hℓ.symm ▸ Submodule.mem_span_singleton_self (patternVec e τ))
    have := congrArg (inner ℂ (e c)) ht
    rw [inner_smul_right, hx, mul_zero, inner_f_patternVec he] at this
    have hτc := hτ c
    rw [← this] at hτc
    norm_num at hτc
  have hdisj1 : Disjoint (dLines e 4) (Set.range fun i => ℂ ∙ e i) := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨a, b, hab, η, hη, rfl⟩ ⟨i, hi⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((show ℂ ∙ e i = ℂ ∙ (e a - η • e b) from hi).symm ▸
        Submodule.mem_span_singleton_self (e a - η • e b))
    have ha := congrArg (inner ℂ (e a)) ht
    have hb := congrArg (inner ℂ (e b)) ht
    rw [inner_smul_right, inner_sub_right, inner_smul_right, ho, ho, ho] at ha hb
    by_cases hia : a = i
    · subst hia
      simp [Ne.symm hab] at hb
      simp [hb] at hη
    · simp [hia, hab] at ha
  have hdisj2 : Disjoint (dLines e 4 ∪ Set.range fun i => ℂ ∙ e i)
      (patternLines e (fun p => p ^ 2 = 1)) := by
    rw [Set.disjoint_left]
    rintro ℓ (⟨a, b, -, η, -, rfl⟩ | ⟨i, rfl⟩) ⟨τ, hτ, -, hℓ⟩
    · obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
        have : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
        exact this a b
      refine hzero _ c ?_ τ hτ hℓ
      rw [inner_sub_right, inner_smul_right, ho, ho]
      simp [hca, hcb]
    · obtain ⟨c, hci⟩ : ∃ c, c ≠ i := by
        have : ∀ i : Fin 4, ∃ c, c ≠ i := by decide
        exact this i
      exact hzero _ c (by rw [ho]; simp [hci]) τ hτ hℓ
  have hcard : P.card = 32 := by decide
  have hfin : (dLines e 4).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_dLines he (by norm_num)]; decide)
  rw [o4Model, bLines, Set.ncard_union_eq hdisj2 (hfin.union (Set.finite_range _))
      (by rw [hP]; exact (Set.toFinite _).image _),
    Set.ncard_union_eq hdisj1 hfin (Set.finite_range _), ncard_dLines he (by norm_num),
    Set.ncard_range_of_injective hcinj, hP, hinj.injOn.ncard_image, Set.ncard_coe_finset, hcard]
  simp [Nat.card_eq_fintype_card]
  decide

/-! ### The scalars -/

/-- The scalars `c` with `c v` in the orbit of `v = (1 + i) e₀` are `±1, ±i`. -/
theorem scalars_o4 : {c : ℂ | ∃ g ∈ lineReflectionGroup (o4Model e 1),
    g ((1 + Complex.I) • e 0) = c • ((1 + Complex.I) • e 0)} =
      {1, -1, Complex.I, -Complex.I} := by
  have ho := orthonormal_iff_ite.mp he
  have hΛ := isIntegralLattice_o4Lattice he
  have hL := o4Model_eq_latticeLines he
  set w := (1 + Complex.I) • e 0
  have hw2 := inner_coord_self he 0
  have hw0 := coord_ne_zero he
  ext c
  constructor
  · rintro ⟨g, hg, hgc⟩
    have hwΛ : w ∈ o4Lattice e := by
      refine ⟨w, ⟨Pi.single 0 (1 + Complex.I), fun k => ?_, ⟨1, gaussian.one_mem, ?_⟩, ?_⟩, 0,
        gaussian.zero_mem, by simp⟩
      · simp only [Pi.single_apply]
        split_ifs
        · exact gaussian.add_mem gaussian.one_mem self_mem_quadraticInt
        · exact gaussian.zero_mem
      · simp [Finset.sum_pi_single']
      · simp [Pi.single_apply, ite_smul, w]
    have hhw : inner ℂ (n4Vec e) w = 1 := by
      rw [inner_smul_right, ← inner_conj_symm, inner_e_n4Vec he]
      simp only [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    rw [hL] at hg
    have hcO := mem_of_apply_eq_smul hΛ hwΛ n4Vec_mem_o4Lattice hhw hg hgc
    have hnorm : ‖c‖ = 1 := by
      have := congrArg norm hgc
      rw [LinearIsometryEquiv.norm_map, norm_smul c w] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hw0)).mp this.symm
    exact mem_units_of_mem_gaussian hcO hnorm
  · set σ : Fin 4 → ℂ := ![Complex.I, -Complex.I, 1, 1]
    have hI : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num
    have hσ : ∀ i, σ i ^ 4 = 1 := fun i => by
      fin_cases i
      · exact I_pow_four
      · exact hI
      · exact one_pow 4
      · exact one_pow 4
    have hσp : (∏ i, σ i) ^ 2 = 1 := by
      simp only [σ, Fin.prod_univ_four, Matrix.cons_val]
      linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
    set α : ℂ := (1 + Complex.I) / 2
    set u₁ := α • patternVec e fun _ => 1
    set u₂ := α • patternVec e σ
    have hu₁ := inner_pattern_self he (τ := fun _ => 1) fun _ => one_pow 4
    have hu₂ := inner_pattern_self he hσ
    have h1w : inner ℂ u₁ w = 1 := by rw [inner_pattern_coord he]; simp
    have h21 : inner ℂ u₂ u₁ = 1 := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, conj_alpha_mul_alpha, patternVec,
        patternVec, he.inner_sum]
      simp [σ, Fin.sum_univ_four]
      norm_num
    have hw2' : inner ℂ w u₂ = Complex.I := by
      rw [← inner_conj_symm, inner_pattern_coord he, Complex.conj_conj]; rfl
    have hm1 := pattern_mem_o4Model (e := e) (τ := fun _ => 1) (fun _ => one_pow 4) (by simp)
    have hm2 := pattern_mem_o4Model (e := e) hσ hσp
    obtain ⟨g1, hg1, e1⟩ := exists_apply_eq_neg_inner_smul (coord_mem_o4Model 0) hm1 hw2 hu₁
      (by rw [h1w]; simp)
    obtain ⟨g2, hg2, e2⟩ := exists_apply_eq_neg_inner_smul hm1 hm2 hu₁ hu₂ (by rw [h21]; simp)
    obtain ⟨g3, hg3, e3⟩ := exists_apply_eq_neg_inner_smul hm2 (coord_mem_o4Model 0) hu₂ hw2
      (by rw [hw2']; simp)
    set G := g3 * g2 * g1
    have hG : G ∈ lineReflectionGroup (o4Model e 1) := mul_mem (mul_mem hg3 hg2) hg1
    have eG : G w = (-Complex.I) • w := by
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, e1, map_smul, e2, map_smul, map_smul, e3, h1w, h21, hw2', smul_smul,
        smul_smul]
      congr 1; ring
    set R := lineReflection (ℂ ∙ w)
    have hR : R ∈ lineReflectionGroup (o4Model e 1) :=
      Subgroup.subset_closure ⟨_, coord_mem_o4Model 0, rfl⟩
    have eR : R w = (-1 : ℂ) • w := by
      rw [lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _), neg_one_smul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨R, hR, eR⟩
    · refine ⟨R * G, mul_mem hR hG, ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, eG, map_smul, eR, smul_smul]
      congr 1; ring
    · exact ⟨G, hG, eG⟩

theorem ncard_scalars_o4 : {c : ℂ | ∃ g ∈ lineReflectionGroup (o4Model e 1),
    g ((1 + Complex.I) • e 0) = c • ((1 + Complex.I) • e 0)}.ncard = 4 := by
  rw [scalars_o4 he, ncard_units_gaussian]

/-! ### The lines orthogonal to `v` -/

omit [FiniteDimensional ℂ V] in
/-- The lines of `O₄` orthogonal to `e₀` form `B₃^{(4)}` on `e₁, e₂, e₃`. -/
theorem orthLines_o4 : orthLines (o4Model e 1) ((1 + Complex.I) • e 0) =
    bLines (fun i : Fin 3 => e i.succ) 4 := by
  have ho := orthonormal_iff_ite.mp he
  have hπ : (1 + Complex.I) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hv : ∀ x : V, (1 + Complex.I) • e 0 ∈ (ℂ ∙ x)ᗮ ↔ inner ℂ x (e 0) = 0 := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, mul_eq_zero,
      or_iff_right hπ]
  apply le_antisymm
  · rintro ℓ ⟨hℓ, hvℓ⟩
    rcases hℓ with ((⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩) | ⟨τ, hτ, -, rfl⟩)
    · rw [hv, inner_sub_left, inner_smul_left, ho, ho] at hvℓ
      rcases Fin.eq_zero_or_eq_succ h with rfl | ⟨h', rfl⟩
      · simp [Ne.symm hhj] at hvℓ
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.succ_ne_zero, ↓reduceIte] at hvℓ
        have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
        simp [hζ0] at hvℓ
      · exact Or.inl ⟨h', j', fun h => hhj (by rw [h]), ζ, hζ, rfl⟩
    · rw [hv, ho] at hvℓ
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp at hvℓ
      · exact Or.inr ⟨i', rfl⟩
    · rw [hv, ← inner_conj_symm, inner_f_patternVec he, map_eq_zero] at hvℓ
      have := hτ 0
      rw [hvℓ] at this; norm_num at this
  · rintro _ (⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨dLine_mem_o4Model ((Fin.succ_injective 3).ne hhj) hζ, ?_⟩
      rw [hv]
      simp [inner_sub_left, inner_smul_left, ho, Fin.succ_ne_zero]
    · refine ⟨Or.inl (Or.inr ⟨i.succ, rfl⟩), ?_⟩
      rw [hv]
      simp [ho, Fin.succ_ne_zero]

/-- **The order of `W(O₄)`** is `46080` [LT, Corollary 8.47 (i)]. -/
theorem card_o4 (hspan : Submodule.span ℂ (Set.range e) = ⊤) :
    Nat.card (lineReflectionGroup (o4Model e 1)) = 46080 := by
  have hL := o4Model_eq_latticeLines he
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [finrank_eq_four he hspan]; norm_num)
  have hLS : IsLineSystem (o4Model e 1) := by rw [hL]; exact isLineSystem_latticeLines
  have := finite_lineReflectionGroup (by rw [hL]; exact finite_o4 he) hLS
    (by rw [hL]; exact isStarClosed_latticeLines (isIntegralLattice_o4Lattice he))
    (by rw [hL]; exact not_isDecomposable_o4 he) (by rw [hL]; exact sSup_o4 he hspan)
  rw [card_lineReflectionGroup hLS (by rw [hL]; exact rootLines_o4 he hspan)
      ((1 + Complex.I) • e 0),
    ncard_orbit_eq_mul (coord_ne_zero he), orbit_o4 he, ncard_o4 he, ncard_scalars_o4 he,
    orthLines_o4 he, card_bLines_four (f := fun i : Fin 3 => e i.succ) (he.comp _ (Fin.succ_injective 3))]
  rfl

omit he in
/-- **The groups of type `O₄`** have order `46080` [LT, Corollary 8.47 (i)]. -/
theorem card_of_isPrimGroup_o4 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .O4) :
    Nat.card G = 46080 := by
  obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
  rcases eq_one_or_neg_one_of_sq hε with rfl | rfl
  · exact card_o4 hg hspan
  have hd : ∀ i : Fin 4, starRingEnd ℂ (if i = 0 then Complex.I else 1) *
      (if i = 0 then Complex.I else 1) = 1 := fun i => by
    split_ifs
    · exact conj_mul_of_pow_four I_pow_four
    · simp
  rw [← o4Model_normalize]
  refine card_o4 (orthonormal_smul_units hg hd) ?_
  rw [span_smul_eq fun i => by split_ifs <;> simp]
  exact hspan

end O4

end ComplexReflectionGroup
