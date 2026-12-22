/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Monomial
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.AbelianNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The diagonal subgroup of `G(m, p, n)`

An element of `G(m, p, n)` maps each basis vector `b i` to a multiple of `b (σ i)`; the
permutation `σ` is unique, and `g ↦ σ` is a surjective homomorphism onto the symmetric group
(`ComplexReflectionGroup.permHom`). Its kernel `A`, the diagonal elements, is an abelian normal
subgroup (`ComplexReflectionGroup.diagonalPart`). We determine its order `mⁿ / p`, the order
`n! · mⁿ / p` of `G(m, p, n)` and the exponent `m` of `A` (for `n ≥ 2`), and we show that `A`
is its own centralizer in `G(m, p, n)` for the parameters of the list
(`ComplexReflectionGroup.mem_diagonalPart_of_commute`).

These facts are used to show that groups `G(m, p, n)` with different parameters are not
isomorphic as abstract groups. The order of `G(m, p, n)` is [LT, Lemma 2.8]; the rest is
standard, and the proofs are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ}

/-- Nonzero multiples of two basis vectors agree only for the same basis vector. -/
theorem eq_of_smul_basis_eq {x y : ι} {c d : ℂ} (hc : c ≠ 0) (h : c • b x = d • b y) :
    x = y := by
  by_contra hxy
  have := congrArg (inner ℂ (b x)) h
  rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal x x,
    orthonormal_iff_ite.mp b.orthonormal x y] at this
  simp [hxy, hc] at this

omit [DecidableEq ι] in
/-- A monomial map with `m`-th roots of unity as entries, whose product is an `(m/p)`-th root of
unity, lies in `G(m, p, n)`. -/
theorem monomial_mem_monomialGroup {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (σ : Equiv.Perm ι)
    (htm : ∀ i, t i ^ m = 1) (hprod : (∏ i, t i) ^ (m / p) = 1) :
    monomial b t ht σ ∈ monomialGroup b m p :=
  ⟨σ, t, htm, hprod, monomial_apply_basis b t ht σ⟩

/-! ### The permutation of an element -/

/-- The permutation `σ` of an element `g` of `G(m, p, n)`: `g (b i) ∈ ℂ b (σ i)`. -/
noncomputable def permOf (g : monomialGroup b m p) : Equiv.Perm ι := Classical.choose g.2

omit [DecidableEq ι] in
theorem permOf_spec (g : monomialGroup b m p) : ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧
    (∏ i, θ i) ^ (m / p) = 1 ∧ ∀ i, (g : V ≃ₗᵢ[ℂ] V) (b i) = θ i • b (permOf b g i) :=
  Classical.choose_spec g.2

theorem permOf_eq {g : monomialGroup b m p} {σ : Equiv.Perm ι} {θ : ι → ℂ}
    (h : ∀ i, (g : V ≃ₗᵢ[ℂ] V) (b i) = θ i • b (σ i)) : permOf b g = σ := by
  obtain ⟨θ', -, -, h'⟩ := permOf_spec b g
  ext i
  exact eq_of_smul_basis_eq b (ne_zero_of_apply_basis_eq b (h' i)) ((h' i).symm.trans (h i))

/-- The homomorphism `G(m, p, n) → Sₙ`. -/
noncomputable def permHom : monomialGroup b m p →* Equiv.Perm ι where
  toFun := permOf b
  map_one' := permOf_eq b (θ := fun _ => 1) fun i => by simp
  map_mul' g h := by
    obtain ⟨θ, -, -, hg⟩ := permOf_spec b g
    obtain ⟨φ, -, -, hh⟩ := permOf_spec b h
    refine permOf_eq b (θ := fun i => φ i * θ (permOf b h i)) fun i => ?_
    rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, map_smul, hg,
      smul_smul]
    rfl

theorem permHom_apply (g : monomialGroup b m p) : permHom b g = permOf b g := rfl

/-- The permutation map `b i ↦ b (σ i)`. -/
noncomputable def permIsometry (σ : Equiv.Perm ι) : V ≃ₗᵢ[ℂ] V :=
  monomial b (fun _ => 1) (fun _ => by simp) σ

omit [DecidableEq ι] in
theorem permIsometry_apply (σ : Equiv.Perm ι) (i : ι) : permIsometry b σ (b i) = b (σ i) := by
  simp [permIsometry]

omit [DecidableEq ι] in
theorem permIsometry_mem (σ : Equiv.Perm ι) : permIsometry b σ ∈ monomialGroup b m p :=
  monomial_mem_monomialGroup b _ σ (fun _ => one_pow _) (by simp)

theorem permOf_permIsometry (σ : Equiv.Perm ι) :
    permOf b (⟨permIsometry b σ, permIsometry_mem b σ⟩ : monomialGroup b m p) = σ :=
  permOf_eq b (θ := fun _ => 1) fun i => by simp [permIsometry_apply]

theorem permHom_surjective : Function.Surjective (permHom b (m := m) (p := p)) :=
  fun σ => ⟨_, permOf_permIsometry b σ⟩

/-! ### The diagonal subgroup -/

/-- The diagonal elements of `G(m, p, n)`, the kernel of `G(m, p, n) → Sₙ`. -/
noncomputable def diagonalPart (m p : ℕ) : Subgroup (monomialGroup b m p) := (permHom b).ker

theorem mem_diagonalPart_iff {g : monomialGroup b m p} :
    g ∈ diagonalPart b m p ↔ permOf b g = 1 := MonoidHom.mem_ker

theorem exists_of_mem_diagonalPart {g : monomialGroup b m p} (hg : g ∈ diagonalPart b m p) :
    ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧ (∏ i, θ i) ^ (m / p) = 1 ∧
      ∀ i, (g : V ≃ₗᵢ[ℂ] V) (b i) = θ i • b i := by
  obtain ⟨θ, h1, h2, h3⟩ := permOf_spec b g
  rw [mem_diagonalPart_iff] at hg
  exact ⟨θ, h1, h2, fun i => by rw [h3, hg, Equiv.Perm.one_apply]⟩

theorem mem_diagonalPart_of_apply {g : monomialGroup b m p} {θ : ι → ℂ}
    (h : ∀ i, (g : V ≃ₗᵢ[ℂ] V) (b i) = θ i • b i) : g ∈ diagonalPart b m p :=
  (mem_diagonalPart_iff b).mpr (permOf_eq b (σ := 1) h)

/-- The diagonal element with entries `t`. -/
noncomputable def diagElem {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (htm : ∀ i, t i ^ m = 1)
    (hprod : (∏ i, t i) ^ (m / p) = 1) : monomialGroup b m p :=
  ⟨monomial b t ht 1, monomial_mem_monomialGroup b ht 1 htm hprod⟩

omit [DecidableEq ι] in
@[simp] theorem diagElem_apply {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (htm : ∀ i, t i ^ m = 1)
    (hprod : (∏ i, t i) ^ (m / p) = 1) (i : ι) :
    (diagElem b ht htm hprod : V ≃ₗᵢ[ℂ] V) (b i) = t i • b i := by
  simp [diagElem]

theorem diagElem_mem {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (htm : ∀ i, t i ^ m = 1)
    (hprod : (∏ i, t i) ^ (m / p) = 1) : diagElem b ht htm hprod ∈ diagonalPart b m p :=
  mem_diagonalPart_of_apply b (diagElem_apply b ht htm hprod)

/-- Diagonal elements commute. -/
theorem commute_of_mem_diagonalPart {g h : monomialGroup b m p} (hg : g ∈ diagonalPart b m p)
    (hh : h ∈ diagonalPart b m p) : Commute g h := by
  obtain ⟨θ, -, -, hθ⟩ := exists_of_mem_diagonalPart b hg
  obtain ⟨φ, -, -, hφ⟩ := exists_of_mem_diagonalPart b hh
  refine Subtype.ext (ext_basis b fun i => ?_)
  simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hθ, hφ,
    map_smul, smul_smul, mul_comm]

theorem isAbelianNormal_diagonalPart : (diagonalPart b m p).IsAbelianNormal :=
  ⟨(permHom b).normal_ker, fun _ hg _ hh => commute_of_mem_diagonalPart b hg hh⟩

/-- In dimension one, `G(m, p, 1)` is abelian. -/
theorem commute_of_card_eq_one (hι : Fintype.card ι = 1) (g h : monomialGroup b m p) :
    Commute g h := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hι.le
  refine commute_of_mem_diagonalPart b ?_ ?_ <;>
    exact (mem_diagonalPart_iff b).mpr (Subsingleton.elim _ _)

/-! ### Orders -/

/-- The roots of unity as complex numbers. -/
theorem rootsOfUnity_coe_pow (x : rootsOfUnity m ℂ) : ((x : ℂˣ) : ℂ) ^ m = 1 := by
  have := x.2
  rw [mem_rootsOfUnity] at this
  rw [← Units.val_pow_eq_pow_val, this, Units.val_one]

/-- The product of the entries, `(ι → μₘ) → μₘ`. -/
noncomputable def prodHom (m : ℕ) : (ι → rootsOfUnity m ℂ) →* rootsOfUnity m ℂ where
  toFun t := ∏ i, t i
  map_one' := by simp
  map_mul' s t := by simp [Finset.prod_mul_distrib]

theorem prodHom_surjective [Nonempty ι] : Function.Surjective (prodHom (ι := ι) m) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro x
  refine ⟨Pi.mulSingle i₀ x, ?_⟩
  simp [prodHom]

/-- The entries of the diagonal elements of `G(m, p, n)`. -/
noncomputable def diagEntries (m p : ℕ) : Subgroup (ι → rootsOfUnity m ℂ) :=
  ((powMonoidHom (m / p) : rootsOfUnity m ℂ →* rootsOfUnity m ℂ).ker).comap (prodHom m)

omit [DecidableEq ι] in
theorem coe_prod_rootsOfUnity (t : ι → rootsOfUnity m ℂ) :
    (((∏ i, t i : rootsOfUnity m ℂ) : ℂˣ) : ℂ) = ∏ i, ((t i : ℂˣ) : ℂ) := by
  push_cast
  rfl

omit [DecidableEq ι] in
theorem mem_diagEntries_iff {t : ι → rootsOfUnity m ℂ} :
    t ∈ diagEntries (ι := ι) m p ↔ (∏ i, ((t i : ℂˣ) : ℂ)) ^ (m / p) = 1 := by
  rw [diagEntries, Subgroup.mem_comap, MonoidHom.mem_ker, powMonoidHom_apply]
  change (∏ i, t i) ^ (m / p) = 1 ↔ _
  rw [← coe_prod_rootsOfUnity]
  constructor
  · intro h; rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, h]; rfl
  · intro h
    apply Subtype.ext; apply Units.ext
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, h]; rfl

theorem card_diagEntries [Nonempty ι] (hm : 0 < m) (hpm : p ∣ m) :
    Nat.card (diagEntries (ι := ι) m p) = m ^ Fintype.card ι / p := by
  have : NeZero m := ⟨hm.ne'⟩
  have hcard : Nat.card (rootsOfUnity m ℂ) = m := Complex.card_rootsOfUnity m
  have hindex : (diagEntries (ι := ι) m p).index = p := by
    rw [diagEntries, Subgroup.index_comap_of_surjective _ prodHom_surjective,
      IsCyclic.index_powMonoidHom_ker, hcard, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpm),
      Nat.div_div_self hpm hm.ne']
  have h := Subgroup.card_mul_index (diagEntries (ι := ι) m p)
  rw [hindex, Nat.card_fun, hcard, Nat.card_eq_fintype_card (α := ι)] at h
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hpm hm
  rw [← h, Nat.mul_div_cancel _ hp]

/-- The diagonal element with entries `t ∈ μₘⁿ`. -/
noncomputable def diagOfEntries (hm : 0 < m) (t : diagEntries (ι := ι) m p) :
    diagonalPart b m p :=
  ⟨diagElem b (t := fun i => ((t.1 i : ℂˣ) : ℂ))
      (fun _ => Complex.norm_eq_one_of_pow_eq_one (rootsOfUnity_coe_pow _) hm.ne')
      (fun _ => rootsOfUnity_coe_pow _) ((mem_diagEntries_iff).mp t.2),
    diagElem_mem b _ _ _⟩

theorem diagOfEntries_bijective (hm : 0 < m) :
    Function.Bijective (diagOfEntries b (p := p) (ι := ι) hm) := by
  constructor
  · intro s t hst
    have h := congrArg (fun g : diagonalPart b m p => ((g : monomialGroup b m p) :
      V ≃ₗᵢ[ℂ] V)) hst
    refine Subtype.ext (funext fun i => Subtype.ext (Units.ext ?_))
    have hi := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f (b i)) h
    simp only [diagOfEntries, diagElem_apply] at hi
    exact smul_left_injective ℂ (b.orthonormal.ne_zero i) hi
  · rintro ⟨g, hg⟩
    obtain ⟨θ, hθm, hprod, hθ⟩ := exists_of_mem_diagonalPart b hg
    have hθ0 : ∀ i, θ i ≠ 0 := fun i => ne_zero_of_apply_basis_eq b (hθ i)
    let t : ι → rootsOfUnity m ℂ := fun i =>
      ⟨Units.mk0 (θ i) (hθ0 i), by rw [mem_rootsOfUnity]; ext; simp [hθm i]⟩
    have ht : t ∈ diagEntries (ι := ι) m p := (mem_diagEntries_iff).mpr (by simpa [t] using hprod)
    refine ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext (ext_basis b fun i => ?_))⟩
    simp [diagOfEntries, hθ, t]

/-- **The order of the diagonal subgroup** of `G(m, p, n)` is `mⁿ / p`. -/
theorem card_diagonalPart [Nonempty ι] (hm : 0 < m) (hpm : p ∣ m) :
    Nat.card (diagonalPart b m p) = m ^ Fintype.card ι / p := by
  rw [← card_diagEntries hm hpm]
  exact (Nat.card_congr (Equiv.ofBijective _ (diagOfEntries_bijective b hm))).symm

/-- **The order of `G(m, p, n)`** is `n! · mⁿ / p` [LT, Lemma 2.8]. -/
theorem card_monomialGroup [Nonempty ι] (hm : 0 < m) (hpm : p ∣ m) :
    Nat.card (monomialGroup b m p) = (Fintype.card ι).factorial * (m ^ Fintype.card ι / p) := by
  rw [← Subgroup.card_mul_index (diagonalPart b m p), card_diagonalPart b hm hpm, mul_comm,
    diagonalPart, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _
      (permHom_surjective b), Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card]

/-! ### Special diagonal elements -/

/-- The primitive `m`-th root of unity `exp(2πi/m)`. -/
noncomputable def zeta (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

theorem isPrimitiveRoot_zeta (hm : 0 < m) : IsPrimitiveRoot (zeta m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

theorem norm_zeta (hm : 0 < m) : ‖zeta m‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (isPrimitiveRoot_zeta hm).pow_eq_one hm.ne'

/-- The entries `a` at `i`, `a⁻¹` at `j` and `1` elsewhere. -/
noncomputable def twoPt (i j : ι) (a : ℂ) : ι → ℂ := Pi.mulSingle i a * Pi.mulSingle j a⁻¹

variable {b}

omit [Fintype ι] in
theorem twoPt_apply_left {i j : ι} (hij : i ≠ j) (a : ℂ) : twoPt i j a i = a := by
  simp [twoPt, Pi.mulSingle_eq_of_ne hij]

omit [Fintype ι] in
theorem twoPt_apply_right {i j : ι} (hij : i ≠ j) (a : ℂ) : twoPt i j a j = a⁻¹ := by
  simp [twoPt, Pi.mulSingle_eq_of_ne (Ne.symm hij)]

omit [Fintype ι] in
theorem twoPt_apply_of_ne {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) (a : ℂ) :
    twoPt i j a k = 1 := by
  simp [twoPt, Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]

omit [Fintype ι] in
theorem norm_twoPt {a : ℂ} (ha : ‖a‖ = 1) (i j k : ι) : ‖twoPt i j a k‖ = 1 := by
  simp only [twoPt, Pi.mul_apply, Pi.mulSingle_apply]
  split_ifs <;> simp [ha]

omit [Fintype ι] in
theorem twoPt_pow {a : ℂ} (ha : a ^ m = 1) (i j k : ι) : twoPt i j a k ^ m = 1 := by
  simp only [twoPt, Pi.mul_apply, Pi.mulSingle_apply]
  split_ifs <;> simp [ha, inv_pow, mul_pow]

theorem prod_twoPt {a : ℂ} (ha : a ≠ 0) (i j : ι) : ∏ k, twoPt i j a k = 1 := by
  simp [twoPt, Finset.prod_mul_distrib, ha]

omit [Fintype ι] in
theorem norm_mulSingle {a : ℂ} (ha : ‖a‖ = 1) (i k : ι) : ‖(Pi.mulSingle i a : ι → ℂ) k‖ = 1 := by
  simp only [Pi.mulSingle_apply]
  split_ifs <;> simp [ha]

omit [Fintype ι] in
theorem mulSingle_pow {a : ℂ} (ha : a ^ m = 1) (i k : ι) : (Pi.mulSingle i a : ι → ℂ) k ^ m = 1 := by
  simp only [Pi.mulSingle_apply]
  split_ifs <;> simp [ha]

theorem prod_mulSingle (i : ι) (a : ℂ) : ∏ k, (Pi.mulSingle i a : ι → ℂ) k = a := by
  simp

variable (b)

omit [DecidableEq ι] in
/-- Powers of a diagonal map. -/
theorem pow_apply_of_diag {g : V ≃ₗᵢ[ℂ] V} {θ : ι → ℂ} (h : ∀ i, g (b i) = θ i • b i) (k : ℕ)
    (i : ι) : (g ^ k) (b i) = θ i ^ k • b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, h, map_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- **The exponent of the diagonal subgroup** of `G(m, p, n)`, `n ≥ 2`, is `m`. -/
theorem exponent_diagonalPart (hm : 0 < m) {i j : ι} (hij : i ≠ j) :
    Monoid.exponent (diagonalPart b m p) = m := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    rintro ⟨g, hg⟩
    obtain ⟨θ, hθm, -, hθ⟩ := exists_of_mem_diagonalPart b hg
    refine Subtype.ext (Subtype.ext (ext_basis b fun k => ?_))
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [pow_apply_of_diag b hθ, hθm, one_smul]
    rfl
  · have hζ := isPrimitiveRoot_zeta hm
    have hζ0 : zeta m ≠ 0 := hζ.ne_zero hm.ne'
    let d : diagonalPart b m p :=
      ⟨diagElem b (norm_twoPt (norm_zeta hm) i j) (twoPt_pow hζ.pow_eq_one i j)
        (by rw [prod_twoPt hζ0, one_pow]), diagElem_mem b _ _ _⟩
    have h := congrArg (fun x : diagonalPart b m p =>
      ((x : monomialGroup b m p) : V ≃ₗᵢ[ℂ] V) (b i)) (Monoid.pow_exponent_eq_one d)
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one, d] at h
    rw [pow_apply_of_diag b (diagElem_apply b _ _ _), twoPt_apply_left hij] at h
    have h1 : zeta m ^ Monoid.exponent (diagonalPart b m p) = 1 :=
      smul_left_injective ℂ (b.orthonormal.ne_zero i) (h.trans (one_smul ℂ _).symm)
    exact hζ.dvd_of_pow_eq_one _ h1

theorem exists_ne_ne (h : 3 ≤ Fintype.card ι) (i j : ι) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra hk
  push Not at hk
  have : (Finset.univ : Finset ι) ⊆ {i, j} := fun k _ => by
    by_cases hki : k = i
    · simp [hki]
    · simp [hk k hki]
  have := Finset.card_le_card this
  rw [Finset.card_univ] at this
  have := Finset.card_le_two (a := i) (b := j)
  omega

theorem exists_ne_ne_ne (h : 4 ≤ Fintype.card ι) (i j l : ι) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ k ≠ l := by
  by_contra hk
  push Not at hk
  have : (Finset.univ : Finset ι) ⊆ {i, j, l} := fun k _ => by
    by_cases hki : k = i
    · simp [hki]
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hk k hki hkj]
  have := Finset.card_le_card this
  rw [Finset.card_univ] at this
  have := Finset.card_le_three (a := i) (b := j) (c := l)
  omega

/-- For the parameters of the list, diagonal elements separate any two indices. -/
theorem exists_diag_ne (hm : 2 ≤ m) (hpm : p ∣ m)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) {i j : ι} (hij : i ≠ j) :
    ∃ (t : ι → ℂ) (_ : ∀ k, ‖t k‖ = 1) (_ : ∀ k, t k ^ m = 1) (_ : (∏ k, t k) ^ (m / p) = 1),
      t i ≠ t j := by
  by_cases h3 : 3 ≤ m
  · have hζ := isPrimitiveRoot_zeta (m := m) (by omega)
    have hζ0 : zeta m ≠ 0 := hζ.ne_zero (by omega)
    refine ⟨twoPt i j (zeta m), norm_twoPt (norm_zeta (by omega)) i j,
      twoPt_pow hζ.pow_eq_one i j, by rw [prod_twoPt hζ0, one_pow], ?_⟩
    rw [twoPt_apply_left hij, twoPt_apply_right hij]
    intro h
    have h2 : zeta m ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ hζ0
    have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 2 h2)
    omega
  obtain rfl : m = 2 := by omega
  have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  by_cases hc : 3 ≤ Fintype.card ι
  · obtain ⟨k, hki, hkj⟩ := exists_ne_ne hc i j
    refine ⟨twoPt i k (-1), norm_twoPt (by simp) i k, twoPt_pow (by norm_num) i k,
      by rw [prod_twoPt (by norm_num), one_pow], ?_⟩
    rw [twoPt_apply_left (Ne.symm hki), twoPt_apply_of_ne (Ne.symm hij) (Ne.symm hkj)]
    norm_num
  · have hp : p = 1 := by
      have := Nat.le_of_dvd (by norm_num) hpm
      interval_cases p <;> omega
    subst hp
    refine ⟨Pi.mulSingle i (-1), norm_mulSingle (by simp) i, mulSingle_pow (by norm_num) i,
      by rw [prod_mulSingle]; norm_num, ?_⟩
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hij)]
    norm_num

/-- **The diagonal subgroup is its own centralizer** in `G(m, p, n)`, for the parameters of the
list. -/
theorem mem_diagonalPart_of_commute (hm : 2 ≤ m) (hpm : p ∣ m)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) {g : monomialGroup b m p}
    (hg : ∀ d ∈ diagonalPart b m p, Commute g d) : g ∈ diagonalPart b m p := by
  rw [mem_diagonalPart_iff]
  by_contra hσ
  obtain ⟨i, hi⟩ : ∃ i, permOf b g i ≠ i := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  obtain ⟨θ, -, -, hθ⟩ := permOf_spec b g
  have hθ0 : θ i ≠ 0 := ne_zero_of_apply_basis_eq b (hθ i)
  obtain ⟨t, ht, htm, hprod, hne⟩ := exists_diag_ne hm hpm h222 (Ne.symm hi)
  have hc := congrArg (fun x : monomialGroup b m p => (x : V ≃ₗᵢ[ℂ] V) (b i))
    (hg _ (diagElem_mem b ht htm hprod)).eq
  simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    diagElem_apply, map_smul, hθ, smul_smul] at hc
  have := smul_left_injective ℂ (b.orthonormal.ne_zero _) hc
  have h2 : t (permOf b g i) = t i ∨ θ i = 0 := by simpa [mul_comm] using this.symm
  rcases h2 with h2 | h2
  · exact hne h2.symm
  · exact hθ0 h2

/-- **The diagonal subgroup is not central** in `G(m, p, n)`, `n ≥ 2`, for the parameters of the
list. -/
theorem not_diagonalPart_le_center (hm : 2 ≤ m) (hpm : p ∣ m) (hn : 2 ≤ Fintype.card ι)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) :
    ¬ diagonalPart b m p ≤ Subgroup.center (monomialGroup b m p) := by
  intro h
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  let P : monomialGroup b m p := ⟨permIsometry b (Equiv.swap i j), permIsometry_mem b _⟩
  have hP : P ∈ diagonalPart b m p := mem_diagonalPart_of_commute b hm hpm h222 fun d hd =>
    Subgroup.mem_center_iff.mp (h hd) P
  rw [mem_diagonalPart_iff, permOf_permIsometry] at hP
  have := congrArg (fun σ : Equiv.Perm ι => σ i) hP
  simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
  exact hij this.symm

end ComplexReflectionGroup
