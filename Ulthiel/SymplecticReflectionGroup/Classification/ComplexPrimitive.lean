/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Basic
public import Ulthiel.ComplexReflectionGroup.Classification.Consequences

/-!
# Symplectic reflection groups with primitive complexification

A symplectic reflection `r` commuting with `J` acts on its root plane `range (1 - r)` with the
eigenvalues `ζ` and `ζ̄` for some root of unity `ζ ≠ 1`, and the root plane is spanned by an
eigenvector `a` for `ζ` and by `J a`. If the group `G` acts primitively on `V` as a complex
space and `dim V > 2`, Blichfeldt's theorem [LT, Theorem 8.1] shows that `ζ` has order at most
`5`, as for complex reflections [LT, Theorem 8.3].

A reflection of order `2` is `1 - 2 P_a`, where `P_a v = ⟪a, v⟫ a + ⟪J a, v⟫ J a` is the
orthogonal projection onto the quaternionic line of the unit vector `a`. For two such reflections
`p = 1 - 2 P_a` and `q = 1 - 2 P_b`, the sum `p q + q p` is the scalar `2 (2 |⟪a, b⟫_ℍ|² - 1)` on
the span of `a, J a, b, J b`, where `|⟪a, b⟫_ℍ|² = |⟪a, b⟫|² + |⟪J a, b⟫|²`. So `p q` has only one
pair of eigenvalues `μ, μ⁻¹` besides `1`, as for complex reflections. If `G` is primitive and
`dim V > 4`, Blichfeldt's theorem bounds the order of `p q` by `5`, which leaves six values for
`|⟪a, b⟫_ℍ|²`. This is the quaternionic analogue of [LT, Corollary 8.6]. In any dimension, if
`a, J a, b, J b` span `V`, then `p q` has only the eigenvalues `μ, μ⁻¹`; Blichfeldt's theorem,
applied to the powers of `p q`, leaves the orders `≤ 6`, `8` and `10` for `μ`
(`qangle_mem_weak`).

Used for the groups that are primitive over `ℂ`: the bounds lead to
`SymplecticReflectionGroup.orderOf_isSymplecticReflection_eq_two` (compare [Coh80, Proposition 4.1])
and to the classification in rank two. The quaternionic arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

section Orders

variable [FiniteDimensional ℂ V]

/-- **Normal form of a symplectic reflection.** A symplectic reflection `r` commuting with `J`
has a unit eigenvector `a` for an eigenvalue `ζ ≠ 1` of norm `1` such that `J a` is an
eigenvector for `ζ̄`, and `r` fixes every vector orthogonal to `a` and `J a`. -/
theorem exists_root_of_isSymplecticReflection {r : V ≃ₗᵢ[ℂ] V} (hrJ : ∀ x, J (r x) = r (J x))
    (hr : IsSymplecticReflection (linMap r)) :
    ∃ a : V, ‖a‖ = 1 ∧ ∃ ζ : ℂ, ζ ≠ 1 ∧ ‖ζ‖ = 1 ∧ r a = ζ • a ∧ r (J a) = conj ζ • J a ∧
      ∀ v, ⟪a, v⟫_ℂ = 0 → ⟪J a, v⟫_ℂ = 0 → r v = v := by
  set L := LinearMap.range (1 - linMap r) with hL
  have hmemL : ∀ w, w - r w ∈ L := fun w => ⟨w, by simp⟩
  have hLr : ∀ x ∈ L, linMap r x ∈ L := by
    rintro _ ⟨w, rfl⟩
    have : linMap r ((1 - linMap r) w) = r w - r (r w) := by simp
    rw [this]; exact hmemL _
  have hLJ : ∀ x ∈ L, J x ∈ L := by
    rintro _ ⟨w, rfl⟩
    have : J ((1 - linMap r) w) = J w - r (J w) := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply]
      rw [sub_eq_add_neg, J.map_add, J.map_neg, hrJ, ← sub_eq_add_neg]
    rw [this]; exact hmemL _
  -- An eigenvector of `r` in `L`.
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [hr.2]; norm_num)
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue ((linMap r).restrict hLr)
  obtain ⟨⟨a₀, ha₀L⟩, hv⟩ := hζ.exists_hasEigenvector
  have ha₀ : a₀ ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hra₀ : r a₀ = ζ • a₀ := by
    have := congrArg Subtype.val (mem_eigenspace_iff.mp hv.1)
    simpa using this
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖r a₀‖ = ‖a₀‖ := r.norm_map a₀
    rw [hra₀, norm_smul] at h1
    have : ‖a₀‖ ≠ 0 := norm_ne_zero_iff.mpr ha₀
    field_simp at h1
    exact h1
  -- `ζ ≠ 1`, since the fixed space of `r` is orthogonal to `L`.
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    rw [one_smul] at hra₀
    obtain ⟨w, hw⟩ := ha₀L
    have hw' : a₀ = w - r w := by rw [← hw]; simp
    have : ⟪a₀, a₀⟫_ℂ = 0 := by
      calc ⟪a₀, a₀⟫_ℂ = ⟪a₀, w - r w⟫_ℂ := by rw [← hw']
        _ = ⟪a₀, w⟫_ℂ - ⟪r a₀, r w⟫_ℂ := by rw [inner_sub_right, hra₀]
        _ = 0 := by rw [LinearIsometryEquiv.inner_map_map, sub_self]
    exact ha₀ (inner_self_eq_zero.mp this)
  set a := (‖a₀‖⁻¹ : ℂ) • a₀ with ha
  have hna : ‖a‖ = 1 := by
    rw [ha, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha₀)]
  have hra : r a = ζ • a := by
    rw [ha, LinearIsometryEquiv.map_smul, hra₀, smul_comm]
  have hrJa : r (J a) = conj ζ • J a := by rw [← hrJ, hra, J.map_smul]
  have haL : a ∈ L := L.smul_mem _ ha₀L
  have hJaL : J a ∈ L := hLJ a haL
  -- `a` and `J a` are orthonormal and span `L`.
  have halt : ⟪J a, a⟫_ℂ = 0 := J.symplecticForm_isAlt a
  have haJa : ⟪a, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, halt, map_zero]
  have hnJa : ‖J a‖ = 1 := by
    have h := J.inner_map_map a a
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖J a‖ ^ 2 = ‖a‖ ^ 2 := by exact_mod_cast h
    rw [hna, one_pow] at h2
    have := norm_nonneg (J a)
    nlinarith
  have hon : Orthonormal ℂ ![a, J a] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, hna, hnJa, haJa, halt]
  have hspan : span ℂ (Set.range ![a, J a]) = L := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [haL, hJaL]
    · rw [finrank_span_eq_card hon.linearIndependent, hr.2]
      simp
  refine ⟨a, hna, ζ, hζ1, hζn, hra, hrJa, fun v hav hJav => ?_⟩
  have hvL : ∀ y ∈ L, ⟪y, v⟫_ℂ = 0 := by
    rw [← hspan]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      exacts [hav, hJav]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  set d := v - r v with hd
  have hdL : d ∈ L := hmemL v
  have hd' : r.symm d ∈ L := by
    have : r.symm d = r.symm v - r (r.symm v) := by simp [hd]
    rw [this]; exact hmemL _
  have h0 : ⟪d, d⟫_ℂ = 0 := by
    calc ⟪d, d⟫_ℂ = ⟪d, v⟫_ℂ - ⟪d, r v⟫_ℂ := inner_sub_right _ _ _
      _ = 0 - ⟪r.symm d, v⟫_ℂ := by
          rw [hvL d hdL, ← LinearIsometryEquiv.inner_map_map r (r.symm d),
            LinearIsometryEquiv.apply_symm_apply]
      _ = 0 := by rw [hvL _ hd', sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm

omit [FiniteDimensional ℂ V] in
/-- The eigenvalues of a symplectic reflection `r` with the normal form of
`exists_root_of_isSymplecticReflection` are `1`, `ζ` and `ζ⁻¹ = ζ̄`. -/
theorem hasEigenvalue_of_root {r : V ≃ₗᵢ[ℂ] V} {a : V} {ζ : ℂ} (hζn : ‖ζ‖ = 1)
    (hra : r a = ζ • a) (hrJa : r (J a) = conj ζ • J a)
    (hfix : ∀ v, ⟪a, v⟫_ℂ = 0 → ⟪J a, v⟫_ℂ = 0 → r v = v) {ρ : ℂ}
    (hρ : (linMap r).HasEigenvalue ρ) : ρ = 1 ∨ ρ = ζ ∨ ρ = ζ⁻¹ := by
  obtain ⟨x, hx⟩ := hρ.exists_hasEigenvector
  have hrx : r x = ρ • x := by simpa using mem_eigenspace_iff.mp hx.1
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  have hconj : conj ζ = ζ⁻¹ := by
    rw [Complex.inv_def, ← Complex.sq_norm, hζn]; simp
  -- `⟪b, r x⟫ = conj (λ⁻¹) ⟪b, x⟫` for an eigenvector `b` of `r` with eigenvalue `λ`.
  have key : ∀ b : V, ∀ l : ℂ, l ≠ 0 → r b = l • b → ⟪b, r x⟫_ℂ = conj l⁻¹ * ⟪b, x⟫_ℂ := by
    intro b l hl hb
    have : r.symm b = l⁻¹ • b := by
      rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.map_smul, hb, smul_smul,
        inv_mul_cancel₀ hl, one_smul]
    rw [← LinearIsometryEquiv.inner_map_map r.symm, LinearIsometryEquiv.symm_apply_apply, this,
      inner_smul_left]
  have h1 := key a ζ hζ0 hra
  have h2 := key (J a) (conj ζ) (by simpa using hζ0) hrJa
  rw [hrx, inner_smul_right] at h1 h2
  rw [map_inv₀, hconj, inv_inv] at h1
  rw [map_inv₀, Complex.conj_conj] at h2
  by_cases hax : ⟪a, x⟫_ℂ = 0
  · by_cases hJax : ⟪J a, x⟫_ℂ = 0
    · left
      have := hfix x hax hJax
      rw [hrx] at this
      have h' : (ρ - 1) • x = 0 := by rw [sub_smul, one_smul, this, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hx.2)
    · exact Or.inr (Or.inr (mul_right_cancel₀ hJax h2))
  · exact Or.inr (Or.inl (mul_right_cancel₀ hax h1))

/-- **Orders of symplectic reflections** (compare [Coh80, Proposition 4.1] and [LT, Theorem 8.3]).
Let `G` be a finite group of unitary transformations commuting with `J` which acts primitively on
`V` as a complex space, with `dim_ℂ V > 2`. Then every symplectic reflection in `G` has order at
most `5`. -/
theorem orderOf_isSymplecticReflection_le_five {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 2 < finrank ℂ V)
    {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G) (hrJ : ∀ x, J (r x) = r (J x))
    (hr : IsSymplecticReflection (linMap r)) : 2 ≤ orderOf r ∧ orderOf r ≤ 5 := by
  obtain ⟨a, ha, ζ, hζ1, hζn, hra, hrJa, hfix⟩ := exists_root_of_isSymplecticReflection hrJ hr
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hfin : IsOfFinOrder r := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨r, hrG⟩ : G))
  refine ⟨?_, ?_⟩
  · have h0 := hfin.orderOf_pos
    have h1 : orderOf r ≠ 1 := fun h => by
      rw [orderOf_eq_one_iff] at h
      rw [h, LinearIsometryEquiv.coe_one, id_eq] at hra
      exact hζ1 (smul_left_injective ℂ ha0 (show ζ • a = (1 : ℂ) • a by rw [← hra, one_smul]))
    omega
  -- `r` has the eigenvalue `1` on the orthogonal complement of `a` and `J a`.
  have h1 : (linMap r).HasEigenvalue 1 := by
    set P := span ℂ (Set.range ![a, J a])
    have hne : Pᗮ ≠ ⊥ := by
      intro h
      have := Submodule.finrank_add_finrank_orthogonal P
      rw [h, finrank_bot, add_zero] at this
      have hle : finrank ℂ P ≤ 2 := by
        have := finrank_range_le_card (R := ℂ) ![a, J a]
        rwa [Fintype.card_fin] at this
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hav : ⟪a, v⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
      (subset_span (⟨0, rfl⟩ : a ∈ Set.range ![a, J a])) hv
    have hJav : ⟪J a, v⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
      (subset_span (⟨1, rfl⟩ : J a ∈ Set.range ![a, J a])) hv
    refine hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [mem_eigenspace_iff, linMap_apply, hfix v hav hJav, one_smul]
  have hζ : (linMap r).HasEigenvalue ζ :=
    hasEigenvalue_of_hasEigenvector (x := a) ⟨by rw [mem_eigenspace_iff, linMap_apply, hra], ha0⟩
  exact orderOf_le_five hG hrG h1 hζ fun ρ hρ => hasEigenvalue_of_root hζn hra hrJa hfix hρ

end Orders

/-! ### Reflections of order two -/

/-- The orthogonal projection `v ↦ ⟪c, v⟫ c + ⟪J c, v⟫ J c` onto the quaternionic line of a unit
vector `c`. -/
noncomputable def qproj (J : QuaternionicStructure V) (c : V) : V →ₗ[ℂ] V where
  toFun v := ⟪c, v⟫_ℂ • c + ⟪J c, v⟫_ℂ • J c
  map_add' u v := by rw [inner_add_right, inner_add_right, add_smul, add_smul]; abel
  map_smul' z v := by simp [inner_smul_right, smul_add, smul_smul]

theorem qproj_apply (c v : V) : qproj J c v = ⟪c, v⟫_ℂ • c + ⟪J c, v⟫_ℂ • J c := rfl

/-- The *quaternionic angle* `|⟪a, b⟫_ℍ|² = |⟪a, b⟫|² + |⟪J a, b⟫|²` of two vectors. -/
noncomputable def qangle (J : QuaternionicStructure V) (a b : V) : ℝ :=
  ‖⟪a, b⟫_ℂ‖ ^ 2 + ‖⟪J a, b⟫_ℂ‖ ^ 2

theorem inner_map_self (x : V) : ⟪J x, x⟫_ℂ = 0 := J.symplecticForm_isAlt x

/-- `⟪J x, y⟫ = -⟪J y, x⟫`: the form `ω_J` is skew. -/
theorem inner_map_swap (x y : V) : ⟪J x, y⟫_ℂ = -⟪J y, x⟫_ℂ := by
  have h := inner_map_self (J := J) (x + y)
  rw [J.map_add, inner_add_left, inner_add_right, inner_add_right, inner_map_self,
    inner_map_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem qproj_map (c v : V) : qproj J (J c) v = qproj J c v := by
  rw [qproj_apply, qproj_apply, J.map_map, inner_neg_left, neg_smul_neg]
  abel

theorem qangle_map (a b : V) : qangle J (J a) b = qangle J a b := by
  rw [qangle, qangle, J.map_map, inner_neg_left, norm_neg]; ring

theorem qangle_comm (a b : V) : qangle J a b = qangle J b a := by
  rw [qangle, qangle, ← inner_conj_symm, Complex.norm_conj, inner_map_swap, norm_neg]

theorem inner_self_of_norm {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ha]; simp

theorem qproj_self {a : V} (ha : ‖a‖ = 1) : qproj J a a = a := by
  rw [qproj_apply, inner_self_of_norm ha, inner_map_self, one_smul, zero_smul, add_zero]

/-- `P_a (P_b a) = |⟪a, b⟫_ℍ|² a` for a unit vector `a`. -/
theorem qproj_qproj_self (a b : V) :
    qproj J a (qproj J b a) = (qangle J a b : ℂ) • a := by
  have h1 : ⟪a, qproj J b a⟫_ℂ = (qangle J a b : ℂ) := by
    rw [qproj_apply, inner_add_right, inner_smul_right, inner_smul_right, qangle,
      ← inner_conj_symm a b, ← inner_conj_symm a (J b), inner_map_swap b a]
    push_cast
    rw [Complex.mul_conj', map_neg, neg_mul_neg, Complex.mul_conj', Complex.norm_conj]
  have h2 : ⟪J a, qproj J b a⟫_ℂ = 0 := by
    rw [qproj_apply, inner_add_right, inner_smul_right, inner_smul_right,
      QuaternionicStructure.inner_map_map, inner_map_swap b a]
    ring
  rw [qproj_apply, h1, h2, zero_smul, add_zero]

/-- **Two reflections of order two.** If `p = 1 - 2 P_a` and `q = 1 - 2 P_b` for unit vectors
`a`, `b`, then `(p q + q p) a = 2 (2 |⟪a, b⟫_ℍ|² - 1) a`. -/
theorem add_apply_of_qproj {p q : V → V} {a b : V} (ha : ‖a‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) :
    p (q a) + q (p a) = (2 * (2 * qangle J a b - 1) : ℂ) • a := by
  have hx : qproj J a (qproj J b a) = (qangle J a b : ℂ) • a := qproj_qproj_self a b
  rw [hq, hp, hp, hq, map_sub, map_smul, qproj_self ha, hx, map_sub, map_smul]
  module

/-- `P_a` is idempotent for a unit vector `a`. -/
theorem qproj_qproj {a : V} (ha : ‖a‖ = 1) (v : V) : qproj J a (qproj J a v) = qproj J a v := by
  have hJa : ⟪J a, J a⟫_ℂ = 1 := by rw [QuaternionicStructure.inner_map_map, inner_self_of_norm ha]
  have haJ : ⟪a, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_map_self, map_zero]
  simp only [qproj_apply, inner_add_right, inner_smul_right, inner_self_of_norm ha, hJa, haJ,
    inner_map_self]
  simp

/-- **Normal form of a reflection of order two.** A symplectic reflection of order `2` commuting
with `J` is `v ↦ v - 2 P_a v` for a unit vector `a`. -/
theorem exists_qproj_of_orderOf_eq_two [FiniteDimensional ℂ V] {r : V ≃ₗᵢ[ℂ] V}
    (hrJ : ∀ x, J (r x) = r (J x)) (hr : IsSymplecticReflection (linMap r)) (h2 : orderOf r = 2) :
    ∃ a : V, ‖a‖ = 1 ∧ ∀ v, r v = v - (2 : ℂ) • qproj J a v := by
  obtain ⟨a, ha, ζ, hζ1, -, hra, hrJa, hfix⟩ := exists_root_of_isSymplecticReflection hrJ hr
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hζ : ζ = -1 := by
    have hrr : r (r a) = a := by
      have h := pow_orderOf_eq_one r
      rw [h2, pow_two] at h
      have := congrArg (fun f : V ≃ₗᵢ[ℂ] V => f a) h
      simpa using this
    rw [hra, LinearIsometryEquiv.map_smul, hra, smul_smul] at hrr
    have : ζ * ζ = 1 := smul_left_injective ℂ ha0 (show (ζ * ζ) • a = (1 : ℂ) • a by rw [hrr, one_smul])
    rcases mul_self_eq_one_iff.mp this with h | h
    · exact absurd h hζ1
    · exact h
  subst hζ
  refine ⟨a, ha, fun v => ?_⟩
  have hJa : ⟪J a, J a⟫_ℂ = 1 := by rw [QuaternionicStructure.inner_map_map, inner_self_of_norm ha]
  have haJ : ⟪a, J a⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_map_self, map_zero]
  set w := v - qproj J a v
  have hw1 : ⟪a, w⟫_ℂ = 0 := by
    simp [w, qproj_apply, inner_sub_right, inner_add_right, inner_smul_right, haJ, ha]
  have hw2 : ⟪J a, w⟫_ℂ = 0 := by
    have hnJa : ‖J a‖ = 1 := by
      have h := J.inner_map_map a a
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ha] at h
      have h2 : ‖J a‖ ^ 2 = 1 := by
        have h' : ((‖J a‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; simpa using h
        exact_mod_cast h' 
      have := norm_nonneg (J a)
      nlinarith
    simp [w, qproj_apply, inner_sub_right, inner_add_right, inner_smul_right, inner_map_self, hnJa]
  have hv : v = (⟪a, v⟫_ℂ • a + ⟪J a, v⟫_ℂ • J a) + w := by simp [w, qproj_apply]
  have hrw := hfix w hw1 hw2
  conv_lhs => rw [hv]
  rw [map_add, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, hra, hrJa, hrw]
  simp only [map_neg, map_one, qproj_apply, w]
  module

theorem norm_map_J (x : V) : ‖J x‖ = ‖x‖ := by
  have h := J.inner_map_map x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- **One angle.** Let `G` be finite and primitive, `u ∈ G` and `U ≠ 0` a subspace with
`dim U < dim V` such that `u` fixes `Uᗮ` pointwise, `u v - v ∈ U` for all `v`, and
`u + u⁻¹ = τ` on `U`. Then the eigenvalues of `u` are `1`, `μ`, `μ⁻¹` with `μ + μ⁻¹ = τ`, so `u`
has order at most `5` by Blichfeldt's theorem, and `τ` is a root of `tracePoly`. -/
theorem tracePoly_eq_zero_of_add_inv [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {u : V ≃ₗᵢ[ℂ] V} (hu : u ∈ G)
    (U : Submodule ℂ V) (hU0 : U ≠ ⊥) (hU : finrank ℂ U < finrank ℂ V)
    (hfix : ∀ v ∈ Uᗮ, u v = v) (hrange : ∀ v, u v - v ∈ U) {τ : ℂ}
    (hkey : ∀ v ∈ U, u v + u.symm v = τ • v) : ComplexReflectionGroup.tracePoly τ = 0 := by
  -- Eigenvalues `≠ 1` of `u`.
  have heig : ∀ μ, (linMap u).HasEigenvalue μ → μ ≠ 1 → μ + μ⁻¹ = τ := by
    intro μ hμ hμ1
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv' : u v = μ • v := by simpa using mem_eigenspace_iff.mp hv.1
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hv'
      exact hv.2 (u.injective (by rw [hv', map_zero]))
    have hvS : v ∈ U := by
      have h := U.smul_mem (μ - 1)⁻¹ (hrange v)
      rwa [hv', ← one_smul ℂ v, ← smul_assoc, smul_eq_mul, mul_one, ← sub_smul, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hμ1), one_smul] at h
    have hinv : u.symm v = μ⁻¹ • v := by
      rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.map_smul, hv', smul_smul,
        inv_mul_cancel₀ hμ0, one_smul]
    have h := hkey v hvS
    rw [hv', hinv, ← add_smul] at h
    have h' : (μ + μ⁻¹ - τ) • v = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv.2)
  -- `u` has the eigenvalue `1` on `Uᗮ`.
  have h1 : (linMap u).HasEigenvalue 1 := by
    have hne : Uᗮ ≠ ⊥ := by
      intro h
      have := Submodule.finrank_add_finrank_orthogonal U
      rw [h, finrank_bot, add_zero] at this
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [mem_eigenspace_iff, linMap_apply, hfix v hv, one_smul]
  have hfin : IsOfFinOrder u := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : G))
  by_cases hex : ∃ μ, (linMap u).HasEigenvalue μ ∧ μ ≠ 1
  · obtain ⟨μ, hμ, hμ1⟩ := hex
    have hμc := heig μ hμ hμ1
    have hk := hfin.orderOf_pos
    have hne0 : ∀ ρ, (linMap u).HasEigenvalue ρ → ρ ≠ 0 := fun ρ hρ h => by
      have := pow_orderOf_eq_one_of_hasEigenvalue _ hρ
      rw [h, zero_pow hk.ne'] at this
      exact zero_ne_one this
    have hμ0 := hne0 μ hμ
    have hle := orderOf_le_five hG hu h1 hμ fun ρ hρ => by
      by_cases hρ1 : ρ = 1
      · exact Or.inl hρ1
      right
      have hρc := heig ρ hρ hρ1
      have hρ0 := hne0 ρ hρ
      have : (ρ - μ) * (ρ - μ⁻¹) = 0 := by
        have e : (ρ - μ) * (ρ - μ⁻¹) = ρ * ((ρ + ρ⁻¹) - (μ + μ⁻¹)) := by field_simp; ring
        rw [e, hρc, hμc, sub_self, mul_zero]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    rw [← hμc]
    exact ComplexReflectionGroup.tracePoly_add_inv_eq_zero hk hle
      (pow_orderOf_eq_one_of_hasEigenvalue _ hμ)
  · push Not at hex
    have h1' : u = 1 := eq_one_of_hasEigenvalue hfin fun ν hν => hex ν hν
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    have h := hkey v hv
    rw [h1'] at h
    have hτ : τ = 2 := by
      have : (2 - τ) • v = 0 := by
        rw [sub_smul, ← h, two_smul]
        change v + v - (v + (1 : V ≃ₗᵢ[ℂ] V).symm v) = 0
        rw [show (1 : V ≃ₗᵢ[ℂ] V).symm v = v from rfl]; abel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)).symm
    rw [hτ]
    simp [ComplexReflectionGroup.tracePoly]

/-- For `p = 1 - 2 P_a` and `q = 1 - 2 P_b` with unit vectors `a`, `b`, the sum `p q + q p` is the
scalar `2 (2 |⟪a, b⟫_ℍ|² - 1)` on the span of `a, J a, b, J b`. -/
theorem mul_add_symm_of_qproj {p q : V ≃ₗᵢ[ℂ] V} {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) :
    ∀ u ∈ span ℂ (Set.range ![a, J a, b, J b]),
      (p * q) u + (p * q).symm u = (2 * (2 * qangle J a b - 1) : ℂ) • u := by
  have hJa : ‖J a‖ = 1 := (norm_map_J a).trans ha
  have hJb : ‖J b‖ = 1 := (norm_map_J b).trans hb
  have hp' : ∀ v, p v = v - (2 : ℂ) • qproj J (J a) v := fun v => by rw [qproj_map]; exact hp v
  have hq' : ∀ v, q v = v - (2 : ℂ) • qproj J (J b) v := fun v => by rw [qproj_map]; exact hq v
  have hpp : ∀ v, p (p v) = v := fun v => by
    rw [hp (p v), hp v, map_sub, map_smul, qproj_qproj ha]; module
  have hqq : ∀ v, q (q v) = v := fun v => by
    rw [hq (q v), hq v, map_sub, map_smul, qproj_qproj hb]; module
  set S := span ℂ (Set.range ![a, J a, b, J b]) with hS
  have hmem : ∀ i, ![a, J a, b, J b] i ∈ S := fun i => subset_span ⟨i, rfl⟩
  have hPa : ∀ w, qproj J a w ∈ S := fun w =>
    S.add_mem (S.smul_mem _ (hmem 0)) (S.smul_mem _ (hmem 1))
  have hPb : ∀ w, qproj J b w ∈ S := fun w =>
    S.add_mem (S.smul_mem _ (hmem 2)) (S.smul_mem _ (hmem 3))
  have hinv : ∀ v, (p * q).symm v = q (p v) := fun v => by
    rw [LinearIsometryEquiv.symm_apply_eq]; exact (congrArg p (hqq (p v))).trans (hpp v) |>.symm
  intro u hu
  rw [hinv]
  change p (q u) + q (p u) = (2 * (2 * qangle J a b - 1) : ℂ) • u
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact add_apply_of_qproj ha hp hq
    · have := add_apply_of_qproj hJa hp' hq
      rwa [qangle_map] at this
    · have := add_apply_of_qproj hb hq hp
      rw [qangle_comm] at this
      simpa [add_comm] using this
    · have := add_apply_of_qproj hJb hq' hp
      rw [qangle_map, qangle_comm] at this
      simpa [add_comm] using this
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, map_add, smul_add, ← hx, ← hy]; abel
  | smul z x _ hx =>
    rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.map_smul, ← smul_add, hx, smul_comm]

/-- The conclusion of `tracePoly_qangle` holds whenever the span of `a, J a, b, J b` is a proper
subspace of `V`. -/
theorem tracePoly_qangle_of_lt [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {p q : V ≃ₗᵢ[ℂ] V} (hpG : p ∈ G) (hqG : q ∈ G) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v)
    (hSV : finrank ℂ (span ℂ (Set.range ![a, J a, b, J b])) < finrank ℂ V) :
    ComplexReflectionGroup.tracePoly (2 * (2 * qangle J a b - 1)) = 0 := by
  set S := span ℂ (Set.range ![a, J a, b, J b]) with hS
  have hkey := mul_add_symm_of_qproj ha hb hp hq
  have hmem : ∀ i, ![a, J a, b, J b] i ∈ S := fun i => subset_span ⟨i, rfl⟩
  have hPa : ∀ w, qproj J a w ∈ S := fun w =>
    S.add_mem (S.smul_mem _ (hmem 0)) (S.smul_mem _ (hmem 1))
  have hPb : ∀ w, qproj J b w ∈ S := fun w =>
    S.add_mem (S.smul_mem _ (hmem 2)) (S.smul_mem _ (hmem 3))
  have hrange : ∀ v, (p * q) v - v ∈ S := fun v => by
    have : (p * q) v - v = -((2 : ℂ) • qproj J a (q v)) - (2 : ℂ) • qproj J b v := by
      change p (q v) - v = _
      rw [hp, hq v]; abel
    rw [this]
    exact S.sub_mem (S.neg_mem (S.smul_mem _ (hPa _))) (S.smul_mem _ (hPb _))
  have hfix : ∀ v ∈ Sᗮ, (p * q) v = v := by
    intro v hv
    have hperp : ∀ i, ⟪![a, J a, b, J b] i, v⟫_ℂ = 0 := fun i =>
      Submodule.inner_right_of_mem_orthogonal (hmem i) hv
    have hPav : qproj J a v = 0 := by
      rw [qproj_apply, show ⟪a, v⟫_ℂ = 0 from hperp 0, show ⟪J a, v⟫_ℂ = 0 from hperp 1]; simp
    have hPbv : qproj J b v = 0 := by
      rw [qproj_apply, show ⟪b, v⟫_ℂ = 0 from hperp 2, show ⟪J b, v⟫_ℂ = 0 from hperp 3]; simp
    change p (q v) = v
    rw [hq, hPbv, smul_zero, sub_zero, hp, hPav, smul_zero, sub_zero]
  have hS0 : S ≠ ⊥ := fun h => by
    have := hmem 0
    rw [h, Submodule.mem_bot] at this
    simp only [Matrix.cons_val_zero] at this
    rw [this, norm_zero] at ha; exact zero_ne_one ha
  have hcC := tracePoly_eq_zero_of_add_inv hG (G.mul_mem hpG hqG) S hS0 hSV hfix hrange hkey
  have := ComplexReflectionGroup.ofReal_tracePoly (2 * (2 * qangle J a b - 1))
  push_cast at this
  rw [hcC] at this
  exact_mod_cast this


/-- **Angles between reflections of order two** (a quaternionic analogue of [LT, Corollary 8.6]).
Let `G` act primitively on `V` as a complex space, with `dim_ℂ V > 4`, and let `p = 1 - 2 P_a`
and `q = 1 - 2 P_b` in `G` for unit vectors `a`, `b`. On the span of `a, J a, b, J b` one has
`p q + q p = 2 (2 |⟪a, b⟫_ℍ|² - 1)`, so the eigenvalues of `p q` are `1`, `μ`, `μ⁻¹` with
`μ + μ⁻¹ = 2 (2 |⟪a, b⟫_ℍ|² - 1)`. By Blichfeldt's theorem `p q` has order at most `5`, and
`2 (2 |⟪a, b⟫_ℍ|² - 1)` is a root of `tracePoly`. -/
theorem tracePoly_qangle [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hpG : p ∈ G) (hqG : q ∈ G) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) :
    ComplexReflectionGroup.tracePoly (2 * (2 * qangle J a b - 1)) = 0 := by
  refine tracePoly_qangle_of_lt hG hpG hqG ha hb hp hq ?_
  have := finrank_range_le_card (R := ℂ) ![a, J a, b, J b]
  rw [Fintype.card_fin, Set.finrank] at this
  omega

/-- **The angles between reflections of order two.** Under the hypotheses of `tracePoly_qangle`,
`|⟪a, b⟫_ℍ|²` is `0`, `1/4`, `1/2`, `1` or a root `(3 ± √5)/8` of `16 x² - 12 x + 1`. -/
theorem qangle_mem [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {p q : V ≃ₗᵢ[ℂ] V} (hpG : p ∈ G) (hqG : q ∈ G) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) :
    qangle J a b = 0 ∨ qangle J a b = 1 / 4 ∨ qangle J a b = 1 / 2 ∨ qangle J a b = 1 ∨
      16 * qangle J a b ^ 2 - 12 * qangle J a b + 1 = 0 := by
  have h := tracePoly_qangle hG hV hpG hqG ha hb hp hq
  set x := qangle J a b
  have e : ComplexReflectionGroup.tracePoly (2 * (2 * x - 1)) =
      (4 * (x - 1)) * (4 * x) * (4 * x - 1) * (2 * (2 * x - 1)) * (16 * x ^ 2 - 12 * x + 1) := by
    simp only [ComplexReflectionGroup.tracePoly]; ring
  rw [e] at h
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · right; right; right; left; linarith
        · left; linarith
      · right; left; linarith
    · right; right; left; linarith
  · right; right; right; right; exact h

/-- **The angles between reflections of order two, in any dimension.** Let `G` act primitively on
`V` as a complex space, and let `p = 1 - 2 P_a` and `q = 1 - 2 P_b` in `G` commute with `J`.
Then `x = |⟪a, b⟫_ℍ|²` is `0`, `1/4`, `1/2`, `3/4` or `1`, or a root of `16 x² - 12 x + 1`,
`16 x² - 20 x + 5` or `8 x² - 8 x + 1`.

If `a, J a, b, J b` span a proper subspace, `qangle_mem` applies (via `tracePoly_qangle_of_lt`).
Otherwise `p q + q p = τ` on all of `V` with `τ = 2 (2x - 1)`, so the eigenvalues of `p q` are
`μ` and `μ⁻¹ = μ̄` with `μ + μ⁻¹ = τ` (`J` maps one eigenspace to the other). By
`UnitaryGroup.orderOf_eigenvalue_of_two`, `μ` has order `N ≤ 6`, `8` or `10`, and the cyclotomic
relation of `μ` gives the values of `τ`: `±2`, `-1`, `0`, `1`, a root of `τ² + τ - 1`, of
`τ² - τ - 1`, or of `τ² - 2`. -/
theorem qangle_mem_weak [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {p q : V ≃ₗᵢ[ℂ] V} (hpG : p ∈ G) (hqG : q ∈ G) (hpJ : ∀ x, J (p x) = p (J x))
    (hqJ : ∀ x, J (q x) = q (J x)) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : ∀ v, p v = v - (2 : ℂ) • qproj J a v) (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) :
    qangle J a b = 0 ∨ qangle J a b = 1 / 4 ∨ qangle J a b = 1 / 2 ∨ qangle J a b = 3 / 4 ∨
      qangle J a b = 1 ∨ 16 * qangle J a b ^ 2 - 12 * qangle J a b + 1 = 0 ∨
      16 * qangle J a b ^ 2 - 20 * qangle J a b + 5 = 0 ∨
      8 * qangle J a b ^ 2 - 8 * qangle J a b + 1 = 0 := by
  set x := qangle J a b with hx
  set S := span ℂ (Set.range ![a, J a, b, J b]) with hS
  by_cases hSV : finrank ℂ S < finrank ℂ V
  · have h := tracePoly_qangle_of_lt hG hpG hqG ha hb hp hq hSV
    have e : ComplexReflectionGroup.tracePoly (2 * (2 * x - 1)) =
        (4 * (x - 1)) * (4 * x) * (4 * x - 1) * (2 * (2 * x - 1)) * (16 * x ^ 2 - 12 * x + 1) := by
      simp only [ComplexReflectionGroup.tracePoly]; ring
    rw [e] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · right; right; right; right; left; linarith
          · left; linarith
        · right; left; linarith
      · right; right; left; linarith
    · right; right; right; right; right; left; exact h
  -- `a, J a, b, J b` span `V`, so `p q + q p = τ` on `V`.
  have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le S)
    (not_lt.mp hSV))
  set τ : ℂ := 2 * (2 * x - 1) with hτ
  set u := p * q with hu
  have hkey : ∀ v, u v + u.symm v = τ • v := fun v =>
    mul_add_symm_of_qproj ha hb hp hq v (show v ∈ S by rw [htop]; exact Submodule.mem_top)
  have huJ : ∀ v, J (u v) = u (J v) := fun v => by
    change J (p (q v)) = p (q (J v)); rw [hpJ, hqJ]
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  have : Nontrivial V := ⟨⟨a, 0, ha0⟩⟩
  -- the eigenvalues of `u`
  have heig : ∀ ρ, (linMap u).HasEigenvalue ρ → ρ ≠ 0 ∧ ρ + ρ⁻¹ = τ := by
    intro ρ hρ
    obtain ⟨v, hv⟩ := hρ.exists_hasEigenvector
    have hv' : u v = ρ • v := by simpa using mem_eigenspace_iff.mp hv.1
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hv'
      exact hv.2 (u.injective (by rw [hv', map_zero]))
    have hinv : u.symm v = ρ⁻¹ • v := by
      rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.map_smul, hv', smul_smul,
        inv_mul_cancel₀ hρ0, one_smul]
    have h := hkey v
    rw [hv', hinv, ← add_smul] at h
    have h' : (ρ + ρ⁻¹ - τ) • v = 0 := by rw [sub_smul, h, sub_self]
    exact ⟨hρ0, sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv.2)⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (linMap u)
  obtain ⟨hμ0, hμτ⟩ := heig μ hμ
  -- `J` maps the `μ`-eigenspace to the `μ⁻¹`-eigenspace.
  have hμ' : (linMap u).HasEigenvalue μ⁻¹ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv' : u v = μ • v := by simpa using mem_eigenspace_iff.mp hv.1
    have hμn : ‖μ‖ = 1 := norm_eq_one_of_hasEigenvalue u hμ
    have hconj : conj μ = μ⁻¹ := by
      rw [Complex.inv_def, ← Complex.sq_norm, hμn]; simp
    refine hasEigenvalue_of_hasEigenvector (x := J v) ⟨?_, ?_⟩
    · rw [mem_eigenspace_iff, linMap_apply, ← huJ, hv', J.map_smul, hconj]
    · intro h
      apply hv.2
      have := congrArg J h
      rwa [QuaternionicStructure.map_map, map_zero, neg_eq_zero] at this
  have hρ : ∀ ρ, (linMap u).HasEigenvalue ρ → ρ = μ ∨ ρ = μ⁻¹ := by
    intro ρ hρ'
    obtain ⟨hρ0, hρτ⟩ := heig ρ hρ'
    have : (ρ - μ) * (ρ - μ⁻¹) = 0 := by
      have e : (ρ - μ) * (ρ - μ⁻¹) = ρ * ((ρ + ρ⁻¹) - (μ + μ⁻¹)) := by field_simp; ring
      rw [e, hρτ, hμτ, sub_self, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hN := orderOf_eigenvalue_of_two hG (G.mul_mem hpG hqG) hμ hμ' hρ
  -- the cyclotomic relations
  have hfin : IsOfFinOrder u :=
    G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, G.mul_mem hpG hqG⟩ : G))
  have hN0 : 0 < orderOf μ := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, hfin.orderOf_pos, pow_orderOf_eq_one_of_hasEigenvalue u hμ⟩).orderOf_pos
  have hprim : IsPrimitiveRoot μ (orderOf μ) := IsPrimitiveRoot.orderOf μ
  have hxμ : (x : ℂ) = (μ + μ⁻¹ + 2) / 4 := by rw [hμτ, hτ]; ring
  have hne : ∀ l, 0 < l → l < orderOf μ → μ ^ l ≠ 1 := fun l h0 hl =>
    hprim.pow_ne_one_of_pos_of_lt h0.ne' hl
  have hneg : ∀ l, μ ^ (2 * l) = 1 → μ ^ l ≠ 1 → μ ^ l = -1 := fun l h2 h1 => by
    have e : (μ ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact h2
    have : (μ ^ l - 1) * (μ ^ l + 1) = 0 := by linear_combination e
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1))
  have hpow := hprim.pow_eq_one
  have hinv : ∀ k, orderOf μ = k + 1 → μ⁻¹ = μ ^ k := fun k hk =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ← hk]; exact hpow)
  have hreal : ∀ r : ℝ, (x : ℂ) = r → x = r := fun r h => Complex.ofReal_injective h
  rcases hN with hN | hN | hN
  · interval_cases hNv : orderOf μ
    · -- `μ = 1`
      right; right; right; right; left
      have : μ = 1 := by simpa using hpow
      exact hreal 1 (by rw [hxμ, this]; norm_num)
    · -- `μ = -1`
      left
      have : μ = -1 := by
        simpa using hneg 1 (by simpa using hpow) (by simpa using hne 1 one_pos one_lt_two)
      exact hreal 0 (by rw [hxμ, this]; norm_num)
    · -- `μ² + μ + 1 = 0`
      right; left
      have h1 := hne 1 one_pos (by norm_num)
      have hc : μ ^ 2 + μ + 1 = 0 := by
        have : (μ - 1) * (μ ^ 2 + μ + 1) = 0 := by linear_combination hpow
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by simpa using h1))
      exact hreal (1 / 4) (by rw [hxμ, hinv 2 rfl]; push_cast; linear_combination hc / 4)
    · -- `μ² = -1`
      right; right; left
      have h2 : μ ^ 2 = -1 := hneg 2 (by simpa using hpow) (hne 2 two_pos (by norm_num))
      exact hreal (1 / 2) (by rw [hxμ, hinv 3 rfl]; push_cast; linear_combination μ / 4 * h2)
    · -- `μ⁴ + μ³ + μ² + μ + 1 = 0`
      right; right; right; right; right; left
      have h1 := hne 1 one_pos (by norm_num)
      have hc : μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1 = 0 := by
        have : (μ - 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) = 0 := by linear_combination hpow
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by simpa using h1))
      have : 16 * (x : ℂ) ^ 2 - 12 * x + 1 = 0 := by
        rw [hxμ, hinv 4 rfl]; linear_combination (μ ^ 3 + 2) * hpow + hc
      exact_mod_cast this
    · -- `μ³ = -1`, `μ ≠ -1`
      right; right; right; left
      have h3 : μ ^ 3 = -1 := hneg 3 (by simpa using hpow) (hne 3 (by norm_num) (by norm_num))
      have h1 : μ + 1 ≠ 0 := fun h => by
        have := hne 2 two_pos (by norm_num)
        rw [eq_neg_of_add_eq_zero_left h] at this; norm_num at this
      have hc : μ ^ 2 - μ + 1 = 0 := by
        have : (μ + 1) * (μ ^ 2 - μ + 1) = 0 := by linear_combination h3
        exact (mul_eq_zero.mp this).resolve_left h1
      exact hreal (3 / 4) (by
        rw [hxμ, hinv 5 rfl]; push_cast; linear_combination (-1 / 4) * hc + μ ^ 2 / 4 * h3)
  · -- order `8`: `μ⁴ = -1`
    right; right; right; right; right; right; right
    rw [hN] at hpow hne
    have h4 : μ ^ 4 = -1 := hneg 4 (by simpa using hpow) (hne 4 (by norm_num) (by norm_num))
    have : 8 * (x : ℂ) ^ 2 - 8 * x + 1 = 0 := by
      rw [hxμ, hinv 7 hN]; linear_combination (1 + μ ^ 6 / 2) * hpow + μ ^ 2 / 2 * h4
    exact_mod_cast this
  · -- order `10`: `μ⁵ = -1`, `μ ≠ -1`
    right; right; right; right; right; right; left
    rw [hN] at hpow hne
    have h5 : μ ^ 5 = -1 := hneg 5 (by simpa using hpow) (hne 5 (by norm_num) (by norm_num))
    have h1 : μ + 1 ≠ 0 := fun h => by
      have := hne 2 two_pos (by norm_num)
      rw [eq_neg_of_add_eq_zero_left h] at this; norm_num at this
    have hc : μ ^ 4 - μ ^ 3 + μ ^ 2 - μ + 1 = 0 := by
      have : (μ + 1) * (μ ^ 4 - μ ^ 3 + μ ^ 2 - μ + 1) = 0 := by linear_combination h5
      exact (mul_eq_zero.mp this).resolve_left h1
    have : 16 * (x : ℂ) ^ 2 - 20 * x + 5 = 0 := by
      rw [hxμ, hinv 9 hN]; linear_combination (μ ^ 8 + 2) * hpow + (μ ^ 3 - μ ^ 4) * h5 + hc
    exact_mod_cast this

/-- A unitary map `g` commuting with `J` transports `P_b` to `P_{g b}`. -/
theorem qproj_apply_map {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (b v : V) :
    qproj J (g b) v = g (qproj J b (g.symm v)) := by
  have h1 : ⟪g b, v⟫_ℂ = ⟪b, g.symm v⟫_ℂ := by
    rw [← g.inner_map_map b (g.symm v), g.apply_symm_apply]
  have h2 : ⟪J (g b), v⟫_ℂ = ⟪J b, g.symm v⟫_ℂ := by
    rw [hgJ, ← g.inner_map_map (J b) (g.symm v), g.apply_symm_apply]
  rw [qproj_apply, qproj_apply, h1, h2, map_add, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul, hgJ]

/-- **Star-closedness.** If `q = 1 - 2 P_b` and `g` is unitary and commutes with `J`, then
`g q g⁻¹ = 1 - 2 P_{g b}`: the root lines of the reflections of order two in a group are permuted
by the group. -/
theorem conj_apply_of_qproj {g q : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {b : V}
    (hq : ∀ v, q v = v - (2 : ℂ) • qproj J b v) (v : V) :
    (g * q * g⁻¹) v = v - (2 : ℂ) • qproj J (g b) v := by
  rw [qproj_apply_map hgJ]
  change g (q (g.symm v)) = _
  rw [hq, map_sub, LinearIsometryEquiv.map_smul, g.apply_symm_apply]

end SymplecticReflectionGroup
