/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Basic
public import Ulthiel.LinearAlgebra.Irreducible
public import Ulthiel.LinearAlgebra.Primitive
public import Ulthiel.LinearAlgebra.UnitaryGroup.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The groups `G(m, p, n)`

Let `V` be a complex inner product space with orthonormal basis `b = (bᵢ)_{i ∈ ι}`, and let
`p ∣ m`. The group `G(m, p, n)`, `n = |ι|`, consists of the unitary transformations `g` with
`g bᵢ = θᵢ b_{σ i}` for a permutation `σ` of `ι` and `m`-th roots of unity `θᵢ` with
`(∏ θᵢ)^{m/p} = 1` [LT, Definition 2.6]. It is the semidirect product of the group
`A(m, p, n)` of diagonal matrices with these entries by the symmetric group `Sym(n)`, in its
standard monomial representation with respect to `b`.

These are the imprimitive groups of the classification of Shephard and Todd. For `m ≥ 2`, `n ≥ 2`
and `(m, p, n) ≠ (2, 2, 2)` they are irreducible imprimitive unitary reflection groups
[LT, Proposition 2.10] (`monomialGroup_spec`), and every irreducible imprimitive unitary
reflection group is one of them (`ComplexReflectionGroup.exists_eq_monomialGroup`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι]

/-- If a unitary transformation maps `b i` to `θ • w`, then `θ ≠ 0`. -/
theorem ne_zero_of_apply_basis_eq (b : OrthonormalBasis ι ℂ V) {g : V ≃ₗᵢ[ℂ] V} {i : ι}
    {θ : ℂ} {w : V} (h : g (b i) = θ • w) : θ ≠ 0 := by
  rintro rfl
  rw [zero_smul, LinearIsometryEquiv.map_eq_zero_iff] at h
  exact b.orthonormal.ne_zero i h

/-- The group `G(m, p, n)` with respect to the orthonormal basis `b` [LT, Definition 2.6]: the
unitary transformations `g` such that `g (b i) = θ i • b (σ i)` for a permutation `σ` and
`m`-th roots of unity `θ i` with `(∏ θ i) ^ (m / p) = 1`. -/
def monomialGroup (b : OrthonormalBasis ι ℂ V) (m p : ℕ) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | ∃ σ : Equiv.Perm ι, ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧
    (∏ i, θ i) ^ (m / p) = 1 ∧ ∀ i, g (b i) = θ i • b (σ i)}
  one_mem' := ⟨1, fun _ => 1, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro g h ⟨σ, θ, hθ, hprod, hg⟩ ⟨τ, φ, hφ, hprod', hh⟩
    refine ⟨σ * τ, fun i => φ i * θ (τ i), fun i => by rw [mul_pow, hφ, hθ, one_mul], ?_,
      fun i => ?_⟩
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp τ θ, mul_pow, hprod, hprod', one_mul]
    · rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, map_smul, hg, smul_smul]
      rfl
  inv_mem' := by
    rintro g ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨σ⁻¹, fun i => (θ (σ⁻¹ i))⁻¹, fun i => by rw [inv_pow, hθ, inv_one], ?_, fun i => ?_⟩
    · rw [Finset.prod_inv_distrib, Equiv.prod_comp σ⁻¹ θ, inv_pow, hprod, inv_one]
    · have h := hg (σ⁻¹ i)
      have h0 := ne_zero_of_apply_basis_eq b h
      rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
      have := congrArg g.symm h
      rw [LinearIsometryEquiv.symm_apply_apply, map_smul] at this
      rw [LinearIsometryEquiv.coe_inv, this, smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem mem_monomialGroup {b : OrthonormalBasis ι ℂ V} {m p : ℕ} {g : V ≃ₗᵢ[ℂ] V} :
    g ∈ monomialGroup b m p ↔ ∃ σ : Equiv.Perm ι, ∃ θ : ι → ℂ, (∀ i, θ i ^ m = 1) ∧
      (∏ i, θ i) ^ (m / p) = 1 ∧ ∀ i, g (b i) = θ i • b (σ i) :=
  Iff.rfl

/-- `G(m, p, n)` does not depend on the indexing of the basis. -/
theorem monomialGroup_reindex {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι ℂ V)
    (e : ι ≃ ι') (m p : ℕ) : monomialGroup (b.reindex e) m p = monomialGroup b m p := by
  ext g
  simp only [mem_monomialGroup, OrthonormalBasis.reindex_apply]
  constructor
  · rintro ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨e.permCongr.symm σ, θ ∘ e, fun i => hθ _, ?_, fun i => ?_⟩
    · rwa [Function.comp_def, Equiv.prod_comp e θ]
    · have := hg (e i)
      simp only [Equiv.symm_apply_apply] at this
      rw [this]
      simp
  · rintro ⟨σ, θ, hθ, hprod, hg⟩
    refine ⟨e.permCongr σ, θ ∘ e.symm, fun i => hθ _, ?_, fun i => ?_⟩
    · rwa [Function.comp_def, Equiv.prod_comp e.symm θ]
    · rw [hg]
      simp [Equiv.permCongr_apply]

/-- Two unitary transformations agreeing on an orthonormal basis are equal. -/
theorem ext_basis (b : OrthonormalBasis ι ℂ V) {g h : V ≃ₗᵢ[ℂ] V} (hgh : ∀ i, g (b i) = h (b i)) :
    g = h :=
  b.toBasis.ext_linearIsometryEquiv fun i => by simpa using hgh i

theorem orthonormal_smul (b : OrthonormalBasis ι ℂ V) {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) :
    Orthonormal ℂ fun i => t i • b i := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
  split_ifs with h
  · subst h; rw [mul_one, RCLike.conj_mul, ht]; simp
  · simp

theorem top_le_span_smul (b : OrthonormalBasis ι ℂ V) {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun i => t i • b i) := by
  rw [← b.toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have ht0 : t i ≠ 0 := fun h => by have := ht i; rw [h, norm_zero] at this; exact zero_ne_one this
  have : b.toBasis i = (t i)⁻¹ • (t i • b i) := by
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul, OrthonormalBasis.coe_toBasis]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The monomial unitary transformation `b i ↦ t i • b (σ i)` for scalars `t i` of absolute
value `1`. -/
noncomputable def monomial (b : OrthonormalBasis ι ℂ V) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (σ : Equiv.Perm ι) : V ≃ₗᵢ[ℂ] V :=
  b.equiv (OrthonormalBasis.mk (orthonormal_smul b (t := fun j => t (σ.symm j)) fun _ => ht _)
    (top_le_span_smul b (t := fun j => t (σ.symm j)) fun _ => ht _)) σ

@[simp] theorem monomial_apply_basis (b : OrthonormalBasis ι ℂ V) (t : ι → ℂ)
    (ht : ∀ i, ‖t i‖ = 1) (σ : Equiv.Perm ι) (i : ι) :
    monomial b t ht σ (b i) = t i • b (σ i) := by
  simp [monomial, OrthonormalBasis.coe_mk]

/-- `G(m, p, n)` is finite for `m > 0`. -/
theorem finite_monomialGroup (b : OrthonormalBasis ι ℂ V) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    Finite (monomialGroup b m p) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hnorm : ∀ (u : ι → rootsOfUnity m ℂ) i, ‖((u i : ℂˣ) : ℂ)‖ = 1 := fun u i =>
    Complex.norm_eq_one_of_pow_eq_one (by
      have := (mem_rootsOfUnity' m (u i : ℂˣ)).mp (u i).2; exact this) hm.ne'
  let F : Equiv.Perm ι × (ι → rootsOfUnity m ℂ) → V ≃ₗᵢ[ℂ] V := fun x =>
    monomial b (fun i => ((x.2 i : ℂˣ) : ℂ)) (hnorm x.2) x.1
  have hsub : (monomialGroup b m p : Set (V ≃ₗᵢ[ℂ] V)) ⊆ Set.range F := by
    rintro g ⟨σ, θ, hθ, -, hg⟩
    have hθ0 : ∀ i, θ i ≠ 0 := fun i => ne_zero_of_apply_basis_eq b (hg i)
    let u : ι → rootsOfUnity m ℂ := fun i =>
      ⟨Units.mk0 (θ i) (hθ0 i), (mem_rootsOfUnity' m _).mpr (by simpa using hθ i)⟩
    exact ⟨(σ, u), ext_basis b fun i => by simp [F, u, hg]⟩
  exact ((Set.finite_range F).subset hsub).to_subtype

/-- The diagonal entries of the diagonal elements of a group `K` of unitary transformations, with
respect to the orthonormal basis `b`. -/
def diagSubgroup (b : OrthonormalBasis ι ℂ V) (K : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Subgroup (ι → ℂˣ) where
  carrier := {t | ∃ g ∈ K, ∀ i, g (b i) = (t i : ℂ) • b i}
  one_mem' := ⟨1, K.one_mem, fun i => by simp⟩
  mul_mem' := by
    rintro t t' ⟨g, hg, hgt⟩ ⟨g', hg', hgt'⟩
    refine ⟨g * g', K.mul_mem hg hg', fun i => ?_⟩
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hgt', map_smul, hgt, smul_smul,
      Pi.mul_apply, Units.val_mul, mul_comm]
  inv_mem' := by
    rintro t ⟨g, hg, hgt⟩
    refine ⟨g⁻¹, K.inv_mem hg, fun i => ?_⟩
    have := congrArg g.symm (hgt i)
    rw [LinearIsometryEquiv.symm_apply_apply, map_smul] at this
    rw [LinearIsometryEquiv.coe_inv]
    conv_rhs => rw [this]
    rw [smul_smul, Pi.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem mem_diagSubgroup {b : OrthonormalBasis ι ℂ V} {K : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {t : ι → ℂˣ} : t ∈ diagSubgroup b K ↔ ∃ g ∈ K, ∀ i, g (b i) = (t i : ℂ) • b i :=
  Iff.rfl

/-- For a diagonal map `d`, `d x - λ x = ∑ (b i, x) (t i - λ) b i`. -/
theorem apply_sub_smul_of_diag (b : OrthonormalBasis ι ℂ V) {d : V ≃ₗᵢ[ℂ] V} {t : ι → ℂ}
    (hd : ∀ i, d (b i) = t i • b i) (c : ℂ) (x : V) :
    d x - c • x = ∑ i, (inner ℂ (b i) x * (t i - c)) • b i := by
  conv_lhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, hd, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]; congr 1; ring

omit [Fintype ι] in
theorem norm_eq_one_of_pow {θ : ℂ} {m : ℕ} (hm : 0 < m) (h : θ ^ m = 1) : ‖θ‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one h hm.ne'

/-- A unitary transformation of finite order with `b i - g (b i) ∈ ℂ v` for all `i`, not the
identity, is a reflection. -/
theorem isReflection_of_sub_mem (b : OrthonormalBasis ι ℂ V) {g : V ≃ₗᵢ[ℂ] V}
    (hfin : IsOfFinOrder g) {v : V} (hv : ∀ i, b i - g (b i) ∈ ℂ ∙ v) (hne : ∃ i, g (b i) ≠ b i) :
    IsReflection (linMap g) := by
  have : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  refine ⟨(isOfFinOrder_linMap_iff g).mpr hfin, ?_⟩
  have hle : LinearMap.range (1 - linMap g) ≤ ℂ ∙ v := by
    rw [LinearMap.range_eq_map, ← b.toBasis.span_eq, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    simpa using hv i
  have hne' : LinearMap.range (1 - linMap g) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hne
    intro h
    have : (1 - linMap g) (b i) ∈ LinearMap.range (1 - linMap g) := ⟨b i, rfl⟩
    rw [h, Submodule.mem_bot] at this
    simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, sub_eq_zero] at this
    exact hi this.symm
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_le_card (R := ℂ) ({v} : Set V)
  rw [Set.toFinset_singleton, Finset.card_singleton] at h2
  have h3 : 0 < finrank ℂ (LinearMap.range (1 - linMap g)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr (by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
      exact ⟨⟨y, hy⟩, by simpa using hy0⟩)
  omega

/-- The permutations of the basis vectors realized by elements of a group `K`. -/
def permSubgroup (b : OrthonormalBasis ι ℂ V) (K : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∃ P ∈ K, ∀ i, P (b i) = b (σ i)}
  one_mem' := ⟨1, K.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨P, hP, hPσ⟩ ⟨Q, hQ, hQτ⟩
    exact ⟨P * Q, K.mul_mem hP hQ, fun i => by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hQτ, hPσ]; rfl⟩
  inv_mem' := by
    rintro σ ⟨P, hP, hPσ⟩
    refine ⟨P⁻¹, K.inv_mem hP, fun i => ?_⟩
    have := hPσ (σ⁻¹ i)
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
    rw [← this, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]

theorem mem_permSubgroup {b : OrthonormalBasis ι ℂ V} {K : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {σ : Equiv.Perm ι} : σ ∈ permSubgroup b K ↔ ∃ P ∈ K, ∀ i, P (b i) = b (σ i) :=
  Iff.rfl

/-- If `K` realizes every transposition of the basis vectors, it realizes every permutation. -/
theorem permSubgroup_eq_top [DecidableEq ι] {b : OrthonormalBasis ι ℂ V}
    {K : Subgroup (V ≃ₗᵢ[ℂ] V)} (h : ∀ i j, i ≠ j → Equiv.swap i j ∈ permSubgroup b K) :
    permSubgroup b K = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, rfl⟩
  exact h i j hij

/-- The decomposition `t = diag(∏ t, 1, …, 1) · ∏_U diag((t U)⁻¹, …, t U, …)`, with the
first factor of each pair at position `i₀`. -/
theorem mulSingle_prod_mul_prod [DecidableEq ι] (i₀ : ι) (t : ι → ℂˣ) :
    Pi.mulSingle i₀ (∏ U, t U) * ∏ U, (Pi.mulSingle i₀ (t U)⁻¹ * Pi.mulSingle U (t U)) = t := by
  have hsingle : (∏ U, (Pi.mulSingle i₀ (t U)⁻¹ : ι → ℂˣ)) =
      (Pi.mulSingle i₀ (∏ U, (t U)⁻¹) : ι → ℂˣ) :=
    (map_prod (MonoidHom.mulSingle (fun _ : ι => ℂˣ) i₀) (fun U => (t U)⁻¹) Finset.univ).symm
  rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle, hsingle, ← mul_assoc,
    ← Pi.mulSingle_mul, Finset.prod_inv_distrib, mul_inv_cancel, Pi.mulSingle_one, one_mul]

/-- **A criterion for containing `G(m, p, n)`.** A group `K` containing, for all `i ≠ j` and all
`m`-th roots of unity `θ`, a map `b i ↦ θ b j`, `b j ↦ θ⁻¹ b i` fixing the other `b k`, and for
all `i` and `(m/p)`-th roots of unity `η` the map `b i ↦ η b i` fixing the other `b k`, contains
`G(m, p, n)`. -/
theorem monomialGroup_le_of [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ}
    {K : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hswap : ∀ i j, i ≠ j → ∀ θ : ℂ, θ ^ m = 1 → ∃ s ∈ K, s (b i) = θ • b j ∧
      s (b j) = θ⁻¹ • b i ∧ ∀ k, k ≠ i → k ≠ j → s (b k) = b k)
    (hdiag : ∀ i (η : ℂ), η ^ (m / p) = 1 → ∃ d ∈ K, d (b i) = η • b i ∧
      ∀ k, k ≠ i → d (b k) = b k) :
    monomialGroup b m p ≤ K := by
  -- Every permutation of the basis vectors lies in `K`.
  have hperm : permSubgroup b K = ⊤ := permSubgroup_eq_top fun i j hij => by
    obtain ⟨s, hs, hsi, hsj, hsk⟩ := hswap i j hij 1 (one_pow m)
    refine ⟨s, hs, fun k => ?_⟩
    by_cases hki : k = i
    · subst hki; rw [hsi, one_smul, Equiv.swap_apply_left]
    by_cases hkj : k = j
    · subst hkj; rw [hsj, inv_one, one_smul, Equiv.swap_apply_right]
    · rw [hsk k hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  intro g hg
  obtain ⟨σ, θ, hθ, hprod, hgb⟩ := hg
  obtain ⟨P, hP, hPσ⟩ := (mem_permSubgroup.mp (hperm ▸ Subgroup.mem_top σ))
  -- `g P⁻¹` is diagonal.
  have hθ0 : ∀ k, θ k ≠ 0 := fun k => ne_zero_of_apply_basis_eq b (hgb k)
  let t : ι → ℂˣ := fun k => Units.mk0 (θ (σ.symm k)) (hθ0 _)
  have hPinv : ∀ k, P⁻¹ (b k) = b (σ.symm k) := fun k => by
    have := hPσ (σ.symm k)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
  have hh : ∀ k, (g * P⁻¹) (b k) = (t k : ℂ) • b k := fun k => by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hPinv, hgb, Equiv.apply_symm_apply]
    rfl
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : g = 1 := ext_basis b fun k => isEmptyElim k
    rw [this]; exact K.one_mem
  have ht : t ∈ diagSubgroup b K := by
    rw [← mulSingle_prod_mul_prod i₀ t]
    refine (diagSubgroup b K).mul_mem ?_ ((diagSubgroup b K).prod_mem fun U _ => ?_)
    · have hprodt : ((∏ U, t U : ℂˣ) : ℂ) = ∏ U, θ U := by
        rw [Units.coe_prod]
        exact Equiv.prod_comp σ.symm θ
      obtain ⟨d, hd, hdi, hdk⟩ := hdiag i₀ _ (by rw [← hprodt] at hprod; exact hprod)
      refine ⟨d, hd, fun k => ?_⟩
      by_cases hk : k = i₀
      · subst hk; rw [Pi.mulSingle_eq_same, hdi]
      · rw [Pi.mulSingle_eq_of_ne hk, Units.val_one, one_smul, hdk k hk]
    · by_cases hU : U = i₀
      · subst hU
        rw [← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one]
        exact (diagSubgroup b K).one_mem
      have htU : ((t U : ℂˣ) : ℂ) ^ m = 1 := hθ _
      obtain ⟨s, hs, hsi, hsj, hsk⟩ := hswap i₀ U (Ne.symm hU) (t U) htU
      obtain ⟨τ, hτ, hτi, hτj, hτk⟩ := hswap i₀ U (Ne.symm hU) 1 (one_pow m)
      refine ⟨s * τ, K.mul_mem hs hτ, fun k => ?_⟩
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, Pi.mul_apply]
      by_cases hk : k = i₀
      · subst hk
        rw [hτi, one_smul, hsj, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hU),
          mul_one, Units.val_inv_eq_inv_val]
      by_cases hkU : k = U
      · subst hkU
        rw [hτj, inv_one, one_smul, hsi, Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_same,
          one_mul]
      · rw [hτk k hk hkU, hsk k hk hkU, Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hkU,
          mul_one, Units.val_one, one_smul]
  obtain ⟨h, hhK, hht⟩ := ht
  have : g * P⁻¹ = h := ext_basis b fun k => by rw [hh, hht]
  have hg : g = h * P := by rw [← this, inv_mul_cancel_right]
  rw [hg]
  exact K.mul_mem hhK hP

/-- [LT, proof of Proposition 2.10] `G(m, p, n)` is generated by its reflections. -/
theorem closure_isReflection_monomialGroup [DecidableEq ι] (b : OrthonormalBasis ι ℂ V)
    {m p : ℕ} (hm : 0 < m) (hpm : p ∣ m) :
    Subgroup.closure {g | g ∈ monomialGroup b m p ∧ IsReflection (linMap g)} =
      monomialGroup b m p := by
  set M := monomialGroup b m p
  have : Finite M := finite_monomialGroup b hm p
  set K := Subgroup.closure {g | g ∈ M ∧ IsReflection (linMap g)}
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
  have hfin : ∀ g ∈ M, IsOfFinOrder g := fun g hg =>
    M.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : M))
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hmp : m / p ∣ m := Nat.div_dvd_of_dvd hpm
  -- Reflections interchanging two basis lines.
  have hswap : ∀ i j, i ≠ j → ∀ θ : ℂ, θ ^ m = 1 → ∃ s ∈ K, s (b i) = θ • b j ∧
      s (b j) = θ⁻¹ • b i ∧ ∀ k, k ≠ i → k ≠ j → s (b k) = b k := by
    intro i j hij θ hθ
    have hθn : ‖θ‖ = 1 := norm_eq_one_of_pow hm hθ
    have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθn; exact zero_ne_one hθn
    let t : ι → ℂ := fun k => if k = i then θ else if k = j then θ⁻¹ else 1
    have ht : ∀ k, ‖t k‖ = 1 := fun k => by
      simp only [t]; split_ifs <;> simp [hθn]
    set s := monomial b t ht (Equiv.swap i j)
    have hsi : s (b i) = θ • b j := by simp [s, t]
    have hsj : s (b j) = θ⁻¹ • b i := by simp [s, t, hij.symm]
    have hsk : ∀ k, k ≠ i → k ≠ j → s (b k) = b k := fun k hki hkj => by
      simp [s, t, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hsM : s ∈ M := by
      refine ⟨Equiv.swap i j, t, fun k => ?_, ?_, fun k => monomial_apply_basis _ _ _ _ _⟩
      · simp only [t]; split_ifs <;> simp [hθ]
      · rw [Finset.prod_eq_mul i j hij (fun c _ hc => by simp [t, hc.1, hc.2]) (by simp)
          (by simp)]
        simp [t, hij.symm, hθ0]
    refine ⟨s, Subgroup.subset_closure ⟨hsM, isReflection_of_sub_mem b (hfin s hsM)
      (v := b i - θ • b j) (fun k => ?_) ⟨i, ?_⟩⟩, hsi, hsj, hsk⟩
    · by_cases hki : k = i
      · subst hki; rw [hsi]; exact Submodule.mem_span_singleton_self _
      by_cases hkj : k = j
      · subst hkj; rw [hsj]
        exact Submodule.mem_span_singleton.mpr ⟨-θ⁻¹, by
          rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hθ0]; module⟩
      · rw [hsk k hki hkj, sub_self]; exact Submodule.zero_mem _
    · intro h
      have := congrArg (inner ℂ (b j)) (hsi.symm.trans h)
      simp [inner_smul_right, hbb, hij.symm, hθ0] at this
  -- Diagonal reflections.
  have hdiag : ∀ i (η : ℂ), η ^ (m / p) = 1 → ∃ d ∈ K, d (b i) = η • b i ∧
      ∀ k, k ≠ i → d (b k) = b k := by
    intro i η hη
    by_cases hη1 : η = 1
    · exact ⟨1, K.one_mem, by simp [hη1], fun k _ => rfl⟩
    have hηm : η ^ m = 1 := by obtain ⟨c, hc⟩ := hmp; rw [hc, pow_mul, hη, one_pow]
    have hηn : ‖η‖ = 1 := norm_eq_one_of_pow hm hηm
    let t : ι → ℂ := fun k => if k = i then η else 1
    have ht : ∀ k, ‖t k‖ = 1 := fun k => by simp only [t]; split_ifs <;> simp [hηn]
    set d := monomial b t ht 1
    have hdi : d (b i) = η • b i := by simp [d, t]
    have hdk : ∀ k, k ≠ i → d (b k) = b k := fun k hk => by simp [d, t, hk]
    have hdM : d ∈ M := by
      refine ⟨1, t, fun k => ?_, ?_, fun k => monomial_apply_basis _ _ _ _ _⟩
      · simp only [t]; split_ifs <;> simp [hηm]
      · simp only [t]; rw [Finset.prod_ite_eq']; simpa using hη
    refine ⟨d, Subgroup.subset_closure ⟨hdM, isReflection_of_sub_mem b (hfin d hdM)
      (v := b i) (fun k => ?_) ⟨i, ?_⟩⟩, hdi, hdk⟩
    · by_cases hk : k = i
      · subst hk; rw [hdi]
        exact Submodule.mem_span_singleton.mpr ⟨1 - η, by rw [sub_smul, one_smul]⟩
      · rw [hdk k hk, sub_self]; exact Submodule.zero_mem _
    · rw [hdi]; intro h
      exact hη1 (smul_left_injective ℂ (b.orthonormal.ne_zero i) (by simpa using h))
  exact monomialGroup_le_of b hswap hdiag

/-- For `m > 0`, `G(m, p, n)` is a unitary reflection group. Generalizes part of
[LT, Proposition 2.10], which assumes `m > 1`. -/
theorem isUnitaryReflectionGroup_monomialGroup [DecidableEq ι] (b : OrthonormalBasis ι ℂ V)
    {m p : ℕ} (hm : 0 < m) (hpm : p ∣ m) : IsUnitaryReflectionGroup (monomialGroup b m p) :=
  ⟨finite_monomialGroup b hm p, closure_isReflection_monomialGroup b hm hpm⟩

/-- For a diagonal map `d`, `d (∑ c i • b i) - ∑ c i • b i = ∑ (c i * (t i - 1)) • b i`. -/
theorem apply_sum_sub_of_diag (b : OrthonormalBasis ι ℂ V) {d : V ≃ₗᵢ[ℂ] V} {t : ι → ℂ}
    (hd : ∀ i, d (b i) = t i • b i) (c : ι → ℂ) :
    d (∑ i, c i • b i) - ∑ i, c i • b i = ∑ i, (c i * (t i - 1)) • b i := by
  simp only [map_sum, map_smul, hd, smul_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]; congr 1; ring

/-- [LT, Proposition 2.10] For `m ≥ 2`, `G(m, p, n)` acts irreducibly, except for
`(m, p, n) = (2, 2, 2)`. -/
theorem isIrreducible_monomialGroup [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ}
    (hm : 2 ≤ m) (hpm : p ∣ m) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) :
    IsIrreducible (linMaps (monomialGroup b m p : Set (V ≃ₗᵢ[ℂ] V))) := by
  set M := monomialGroup b m p
  intro E hE
  have hEM : ∀ g ∈ M, ∀ x ∈ E, g x ∈ E := fun g hg x hx =>
    hE (linMap g) ⟨g, hg, rfl⟩ ⟨x, hx, rfl⟩
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  right
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hm0 : 0 < m := by omega
  -- Elements `diag(x, x⁻¹)` at positions `i ≠ j` lie in `M`.
  have hdd : ∀ i j, i ≠ j → ∀ x : ℂ, x ^ m = 1 → ∃ d ∈ M, ∀ l,
      d (b l) = (if l = i then x else if l = j then x⁻¹ else 1) • b l := by
    intro i j hij x hx
    have hxn : ‖x‖ = 1 := norm_eq_one_of_pow hm0 hx
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxn; exact zero_ne_one hxn
    let t : ι → ℂ := fun l => if l = i then x else if l = j then x⁻¹ else 1
    have ht : ∀ l, ‖t l‖ = 1 := fun l => by simp only [t]; split_ifs <;> simp [hxn]
    refine ⟨monomial b t ht 1, ⟨1, t, fun l => ?_, ?_, fun l => monomial_apply_basis _ _ _ _ _⟩,
      fun l => by simp [t]⟩
    · simp only [t]; split_ifs <;> simp [hx]
    · rw [Finset.prod_eq_mul i j hij (fun c _ hc => by simp [t, hc.1, hc.2]) (by simp)
        (by simp)]
      simp [t, hij.symm, hx0]
  -- A nonzero vector of `E` has a nonzero coordinate `i`; we show `b i ∈ E`.
  obtain ⟨w, hwE, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨i, hi⟩ : ∃ i, inner ℂ (b i) w ≠ 0 := by
    by_contra! h
    exact hw0 (by rw [← b.sum_repr' w]; simp [h])
  have hwsum : w = ∑ l, inner ℂ (b l) w • b l := (b.sum_repr' w).symm
  have hsmul : ∀ c : ℂ, c ≠ 0 → c • b i ∈ E → b i ∈ E := fun c hc h => by
    have := E.smul_mem c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hbi : b i ∈ E := by
    by_cases h3 : 3 ≤ Fintype.card ι
    · -- Two further indices `j ≠ k`.
      have hcard : 1 < (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      obtain ⟨d₁, hd₁, hd₁b⟩ := hdd i j hji.symm ζ hζ.pow_eq_one
      obtain ⟨d₂, hd₂, hd₂b⟩ := hdd i k hki.symm ζ hζ.pow_eq_one
      set u := d₁ w - w
      have huE : u ∈ E := E.sub_mem (hEM d₁ hd₁ w hwE) hwE
      have hu : u = ∑ l, (inner ℂ (b l) w *
          ((if l = i then ζ else if l = j then ζ⁻¹ else 1) - 1)) • b l := by
        simp only [u]; conv_lhs => rw [hwsum]
        exact apply_sum_sub_of_diag b hd₁b _
      have hyE : d₂ u - u ∈ E := E.sub_mem (hEM d₂ hd₂ u huE) huE
      rw [hu, apply_sum_sub_of_diag b hd₂b] at hyE
      rw [Fintype.sum_eq_single i fun l hl => ?_] at hyE
      · refine hsmul _ ?_ hyE
        simp only [↓reduceIte]
        exact mul_ne_zero (mul_ne_zero hi (sub_ne_zero.mpr hζ1)) (sub_ne_zero.mpr hζ1)
      · by_cases hlj : l = j
        · subst hlj; simp [hl, hjk]
        · by_cases hlk : l = k
          · subst hlk; simp [hl, hlj]
          · simp [hl, hlj, hlk]
    by_cases h2 : Fintype.card ι = 2
    · obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
        by_contra! h
        have := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
        omega
      have hall : ∀ l, l = i ∨ l = j := by
        intro l
        by_contra! hl
        have : 3 ≤ Fintype.card ι := by
          have := Finset.card_le_univ ({i, j, l} : Finset ι)
          rw [Finset.card_insert_of_notMem (by simp [hj.symm, hl.1.symm]),
            Finset.card_pair (Ne.symm hl.2)] at this
          omega
        omega
      by_cases hm3 : 3 ≤ m
      · have hζ2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
        have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
        obtain ⟨d, hd, hdb⟩ := hdd i j hj.symm ζ hζ.pow_eq_one
        have hyE : d w - ζ⁻¹ • w ∈ E := E.sub_mem (hEM d hd w hwE) (E.smul_mem _ hwE)
        rw [apply_sub_smul_of_diag b hdb, Fintype.sum_eq_single i fun l hl => ?_] at hyE
        · refine hsmul _ ?_ hyE
          simp only [↓reduceIte]
          refine mul_ne_zero hi fun h => hζ2 ?_
          have : ζ = ζ⁻¹ := sub_eq_zero.mp h
          rw [pow_two]; nth_rw 2 [this]; exact mul_inv_cancel₀ hζ0
        · rcases hall l with rfl | rfl
          · exact absurd rfl hl
          · simp [hj]
      · -- `m = 2`, hence `p = 1`, and `diag(-1, 1) ∈ M`.
        have hm2 : m = 2 := by omega
        have hp1 : p = 1 := by
          subst hm2
          have hp0 : p ≠ 0 := by rintro rfl; simp at hpm
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpm
          have : p ≠ 2 := fun h => h222 ⟨h2, rfl, h⟩
          omega
        let t : ι → ℂ := fun l => if l = i then -1 else 1
        have ht : ∀ l, ‖t l‖ = 1 := fun l => by simp only [t]; split_ifs <;> simp
        have hdM : monomial b t ht 1 ∈ M := by
          refine ⟨1, t, fun l => ?_, ?_, fun l => monomial_apply_basis _ _ _ _ _⟩
          · simp only [t, hm2]; split_ifs <;> norm_num
          · simp only [t]; rw [Finset.prod_ite_eq']; simp [hm2, hp1]
        have hyE : monomial b t ht 1 w - (1 : ℂ) • w ∈ E :=
          E.sub_mem (hEM _ hdM w hwE) (E.smul_mem _ hwE)
        rw [apply_sub_smul_of_diag b (t := t) (fun l => by rw [monomial_apply_basis]; rfl),
          Fintype.sum_eq_single i fun l hl => ?_] at hyE
        · refine hsmul _ ?_ hyE
          simp only [t, ↓reduceIte]
          exact mul_ne_zero hi (by norm_num)
        · simp [t, hl]
    · -- `n ≤ 1`: `w` is a multiple of `b i`.
      have hone : ∀ l, l = i := fun l =>
        Fintype.card_le_one_iff.mp (by omega) l i
      rw [hwsum, Fintype.sum_eq_single i fun l hl => absurd (hone l) hl] at hwE
      exact hsmul _ hi hwE
  -- The permutation matrices move `b i` to every `b j`.
  have hall : ∀ j, b j ∈ E := by
    intro j
    have hPM : monomial b (fun _ => 1) (fun _ => norm_one) (Equiv.swap i j) ∈ M :=
      ⟨Equiv.swap i j, fun _ => 1, fun _ => one_pow m, by simp,
        fun l => monomial_apply_basis _ _ _ _ _⟩
    have := hEM _ hPM _ hbi
    rwa [monomial_apply_basis, one_smul, Equiv.swap_apply_left] at this
  rw [eq_top_iff, ← b.toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  simpa using hall j

/-- The lines spanned by the basis vectors form a system of imprimitivity for `G(m, p, n)` if
`n ≥ 2`. -/
theorem isSystemOfImprimitivity_monomialGroup (b : OrthonormalBasis ι ℂ V) (m p : ℕ)
    (hn : 1 < Fintype.card ι) :
    IsSystemOfImprimitivity (linMaps (monomialGroup b m p : Set (V ≃ₗᵢ[ℂ] V)))
      (Set.range fun i => ℂ ∙ b i) := by
  classical
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hinj : ∀ i j, (ℂ ∙ b i) = ℂ ∙ b j → i = j := by
    intro i j h
    by_contra hij
    have : b i ∈ ℂ ∙ b j := h ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have := congrArg (inner ℂ (b j)) hc
    simp only [inner_smul_right, hbb, Ne.symm hij, ↓reduceIte, mul_one] at this
    rw [this, zero_smul] at hc
    exact b.orthonormal.ne_zero i hc.symm
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff_nontrivial.mp hn
  refine ⟨⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, fun h => hij (hinj i j h)⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact b.orthonormal.ne_zero k (Submodule.span_singleton_eq_bot.mp hk)
  · simpa using b.toBasis.linearIndependent.iSupIndep_span_singleton.sSupIndep_range
  · rw [sSup_range, ← Submodule.span_range_eq_iSup]
    simpa using b.toBasis.span_eq
  · rintro _ ⟨g, ⟨σ, θ, -, -, hg⟩, rfl⟩ _ ⟨k, rfl⟩
    refine ⟨σ k, ?_⟩
    rw [Submodule.map_span, Set.image_singleton, linMap_apply, hg,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (ne_zero_of_apply_basis_eq b (hg k)))]

/-- [LT, Proposition 2.10] For `m ≥ 2`, `n ≥ 2` and `(m, p, n) ≠ (2, 2, 2)`, `G(m, p, n)` is an
irreducible imprimitive unitary reflection group. -/
theorem monomialGroup_spec [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ}
    (hm : 2 ≤ m) (hpm : p ∣ m) (hn : 1 < Fintype.card ι)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) :
    IsUnitaryReflectionGroup (monomialGroup b m p) ∧
      IsIrreducible (linMaps (monomialGroup b m p : Set (V ≃ₗᵢ[ℂ] V))) ∧
      IsImprimitive (linMaps (monomialGroup b m p : Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨isUnitaryReflectionGroup_monomialGroup b (by omega) hpm,
    isIrreducible_monomialGroup b hm hpm h222,
    isImprimitive_iff.mpr ⟨_, isSystemOfImprimitivity_monomialGroup b m p hn⟩⟩

end ComplexReflectionGroup
