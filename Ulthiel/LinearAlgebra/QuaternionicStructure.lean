/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Quaternionic structures

Let `V` be a complex inner product space. A *quaternionic structure* on `V` is a conjugate-linear
map `J : V → V` with `J² = -1` and `⟪J x, J y⟫ = ⟪y, x⟫`. Writing a quaternion as `q = z + w j`
with `z w : ℂ` and letting it act as `z + w J` makes `V` a module over the quaternions
(`QuaternionicStructure.toModule`), on which `ℂ ⊆ ℍ` acts as before and `j` acts as `J`. Then
`finrank ℂ V = 2 * finrank ℍ V`, the quaternion-linear maps are the complex-linear maps commuting
with `J`, and for such a map `g` the image of `1 - g` has complex dimension `2` if and only if it
has quaternionic dimension `1`. This is how [Coh80, §1] passes from a quaternionic space to its
complexification. We use left modules, whereas [Coh80] uses right vector spaces; the two are
interchanged by quaternion conjugation.

A quaternionic structure defines the symplectic form `ω_J x y = ⟪J x, y⟫`, and a unitary
transformation preserves `ω_J` if and only if it commutes with `J`
(`QuaternionicStructure.symplecticForm_map_map_iff`). Conversely, if a set of unitary
transformations preserves some symplectic form `ω`, then there is a quaternionic structure `J`
commuting with it and an invertible map `T` commuting with it such that
`ω x y = ω_J (T x) (T y)` (`QuaternionicStructure.exists_of_isAlt`). This is the direction
(iii) ⇒ (ii) of [Coh80, Proposition 1.4], without the hypothesis that the group is finite and
irreducible. The proof is not Cohen's: `J` comes from the polar decomposition of the
conjugate-linear map `A` with `⟪A x, y⟫ = ω x y`.

Quaternionic structures are the setting of the symplectic reflection groups
(`SymplecticReflectionGroup.IsSymplecticReflectionGroup`) and of their classification
(`SymplecticReflectionGroup.cohen_compact`).

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module LinearMap InnerProductSpace Quaternion
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A *quaternionic structure* on a complex inner product space `V`: a conjugate-linear map `J`
with `J (J x) = -x` and `⟪J x, J y⟫ = ⟪y, x⟫`. With `j` acting as `J`, the space `V` becomes a
module over the quaternions [Coh80, §1]. -/
structure QuaternionicStructure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The underlying conjugate-linear map. -/
  toLinearMap : V →ₗ⋆[ℂ] V
  inner_map_map' : ∀ x y, ⟪toLinearMap x, toLinearMap y⟫_ℂ = ⟪y, x⟫_ℂ
  map_map' : ∀ x, toLinearMap (toLinearMap x) = -x

namespace QuaternionicStructure

instance : CoeFun (QuaternionicStructure V) (fun _ => V → V) := ⟨fun J => J.toLinearMap⟩

variable (J : QuaternionicStructure V)

@[simp] theorem inner_map_map (x y : V) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := J.inner_map_map' x y

@[simp] theorem map_map (x : V) : J (J x) = -x := J.map_map' x

@[simp] theorem map_add (x y : V) : J (x + y) = J x + J y := J.toLinearMap.map_add x y

@[simp] theorem map_smul (c : ℂ) (x : V) : J (c • x) = conj c • J x :=
  J.toLinearMap.map_smulₛₗ c x

@[simp] theorem map_neg (x : V) : J (-x) = -J x := J.toLinearMap.map_neg x

@[simp] theorem map_zero : J 0 = 0 := J.toLinearMap.map_zero

/-- The symplectic form `ω_J x y = ⟪J x, y⟫` of a quaternionic structure. -/
noncomputable def symplecticForm : LinearMap.BilinForm ℂ V :=
  LinearMap.mk₂ ℂ (fun x y => ⟪J x, y⟫_ℂ)
    (fun x x' y => by simp [inner_add_left])
    (fun c x y => by simp [inner_smul_left])
    (fun x y y' => inner_add_right _ _ _)
    (fun c x y => inner_smul_right _ _ _)

@[simp] theorem symplecticForm_apply (x y : V) : J.symplecticForm x y = ⟪J x, y⟫_ℂ := rfl

/-- The form `ω_J` is alternating. -/
theorem symplecticForm_isAlt : J.symplecticForm.IsAlt := by
  intro x
  have h := J.inner_map_map x (J x)
  rw [J.map_map, inner_neg_right] at h
  simp only [symplecticForm_apply]
  linear_combination (-1 / 2 : ℂ) * h

/-- The form `ω_J` is nondegenerate. -/
theorem symplecticForm_nondegenerate : J.symplecticForm.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have := hx (J x)
    simp only [symplecticForm_apply, inner_self_eq_zero] at this
    simpa using congrArg J this
  · have := hy (J y)
    rw [symplecticForm_apply, J.map_map, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at this
    exact this

/-- A unitary transformation preserves `ω_J` if and only if it commutes with `J`. -/
theorem symplecticForm_map_map_iff (g : V ≃ₗᵢ[ℂ] V) :
    (∀ x y, J.symplecticForm (g x) (g y) = J.symplecticForm x y) ↔ ∀ x, J (g x) = g (J x) := by
  simp only [symplecticForm_apply]
  constructor
  · intro h x
    refine ext_inner_right ℂ fun y => ?_
    obtain ⟨z, rfl⟩ := g.surjective y
    rw [h, g.inner_map_map]
  · intro h x y
    rw [h, g.inner_map_map]

/-! ### Functions of a symmetric map

For a symmetric map `P` of a finite-dimensional space and `f : ℝ → ℝ` we define `f(P)` through an
orthonormal eigenbasis of `P`. We only need that it is symmetric, multiplicative in `f`, and
commutes with every linear or conjugate-linear map which preserves the eigenspaces of `P`. -/

section FunctionalCalculus

variable [FiniteDimensional ℂ V] {P : V →ₗ[ℂ] V} (hP : P.IsSymmetric)

/-- `f(P)` for a symmetric map `P` and `f : ℝ → ℝ`. -/
noncomputable def fcalc (f : ℝ → ℝ) : V →ₗ[ℂ] V :=
  ∑ i, ((f (hP.eigenvalues rfl i) : ℂ) • (innerₛₗ ℂ (hP.eigenvectorBasis rfl i)).smulRight
    (hP.eigenvectorBasis rfl i))

theorem fcalc_apply (f : ℝ → ℝ) (x : V) :
    fcalc hP f x = ∑ i, ((f (hP.eigenvalues rfl i) : ℂ) * ⟪hP.eigenvectorBasis rfl i, x⟫_ℂ) •
      hP.eigenvectorBasis rfl i := by
  rw [fcalc, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul]
  rfl

/-- The eigenvector equation with the eigenvalue cast through `Complex.ofReal`. -/
theorem apply_basis (i : Fin (finrank ℂ V)) :
    P (hP.eigenvectorBasis rfl i) = (hP.eigenvalues rfl i : ℂ) • hP.eigenvectorBasis rfl i := by
  simp

/-- `f(P)` acts on the `μ`-eigenspace of `P` as `f μ`. -/
theorem fcalc_apply_of_eq (f : ℝ → ℝ) {μ : ℝ} {v : V} (hv : P v = (μ : ℂ) • v) :
    fcalc hP f v = (f μ : ℂ) • v := by
  have key : ∀ i, (f (hP.eigenvalues rfl i) : ℂ) * ⟪hP.eigenvectorBasis rfl i, v⟫_ℂ =
      (f μ : ℂ) * ⟪hP.eigenvectorBasis rfl i, v⟫_ℂ := by
    intro i
    by_cases h0 : ⟪hP.eigenvectorBasis rfl i, v⟫_ℂ = 0
    · rw [h0, mul_zero, mul_zero]
    have e1 : ⟪P (hP.eigenvectorBasis rfl i), v⟫_ℂ =
        (hP.eigenvalues rfl i : ℂ) * ⟪hP.eigenvectorBasis rfl i, v⟫_ℂ := by
      rw [apply_basis, inner_smul_left, Complex.conj_ofReal]
    have e2 : ⟪P (hP.eigenvectorBasis rfl i), v⟫_ℂ =
        (μ : ℂ) * ⟪hP.eigenvectorBasis rfl i, v⟫_ℂ := by
      rw [hP, hv, inner_smul_right]
    have : (hP.eigenvalues rfl i : ℂ) = μ := mul_right_cancel₀ h0 (e1.symm.trans e2)
    rw [Complex.ofReal_inj.mp this]
  rw [fcalc_apply]
  simp_rw [key, ← smul_smul]
  rw [← Finset.smul_sum, (hP.eigenvectorBasis rfl).sum_repr']

theorem fcalc_apply_basis (f : ℝ → ℝ) (i : Fin (finrank ℂ V)) :
    fcalc hP f (hP.eigenvectorBasis rfl i) =
      (f (hP.eigenvalues rfl i) : ℂ) • hP.eigenvectorBasis rfl i :=
  fcalc_apply_of_eq hP f (apply_basis hP i)

theorem fcalc_congr {f g : ℝ → ℝ} (h : ∀ i, f (hP.eigenvalues rfl i) = g (hP.eigenvalues rfl i)) :
    fcalc hP f = fcalc hP g := by
  simp only [fcalc, h]

theorem fcalc_comp (f g : ℝ → ℝ) (x : V) :
    fcalc hP f (fcalc hP g x) = fcalc hP (fun t => f t * g t) x := by
  rw [fcalc_apply hP g, map_sum, fcalc_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, fcalc_apply_basis, smul_smul]
  congr 1
  push_cast
  ring

theorem fcalc_one (x : V) : fcalc hP (fun _ => 1) x = x := by
  rw [fcalc_apply]
  simpa using (hP.eigenvectorBasis rfl).sum_repr' x

theorem fcalc_id (x : V) : fcalc hP (fun t => t) x = P x := by
  conv_rhs => rw [← (hP.eigenvectorBasis rfl).sum_repr' x]
  rw [fcalc_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, apply_basis, smul_smul, mul_comm]

theorem fcalc_isSymmetric (f : ℝ → ℝ) : (fcalc hP f).IsSymmetric := by
  intro x y
  simp only [fcalc_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm x]
  ring

/-- `f(P)` commutes with every linear or conjugate-linear map which preserves the eigenspaces of
`P`. -/
theorem fcalc_comm {σ : ℂ →+* ℂ} (hσ : ∀ r : ℝ, σ r = r) (X : V →ₛₗ[σ] V)
    (hX : ∀ (μ : ℝ) (v : V), P v = (μ : ℂ) • v → P (X v) = (μ : ℂ) • X v) (f : ℝ → ℝ) (x : V) :
    X (fcalc hP f x) = fcalc hP f (X x) := by
  conv_rhs => rw [← (hP.eigenvectorBasis rfl).sum_repr' x]
  rw [fcalc_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smul,
    fcalc_apply_of_eq hP f (hX _ _ (apply_basis hP i)), smul_smul, map_mul, hσ, mul_comm]

end FunctionalCalculus

/-! ### Quaternionic structures from symplectic forms -/

section Existence

variable [FiniteDimensional ℂ V]

/-- The conjugate-linear map `A` with `⟪A x, y⟫ = ω x y`. -/
noncomputable def ofForm (ω : LinearMap.BilinForm ℂ V) : V →ₗ⋆[ℂ] V where
  toFun x := ∑ i, conj (ω x (stdOrthonormalBasis ℂ V i)) • stdOrthonormalBasis ℂ V i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem inner_ofForm (ω : LinearMap.BilinForm ℂ V) (x y : V) : ⟪ofForm ω x, y⟫_ℂ = ω x y := by
  conv_rhs => rw [← (stdOrthonormalBasis ℂ V).sum_repr' y]
  simp [ofForm, sum_inner, inner_smul_left, map_sum, mul_comm]

/-- **Quaternionic structures from symplectic forms** [Coh80, Proposition 1.4, (iii) ⇒ (ii)].
Let `ω` be a nondegenerate alternating form on a finite-dimensional complex inner product space
`V`, and let `S` be a set of unitary transformations preserving `ω`. Then there are a quaternionic
structure `J` and an invertible map `T`, both commuting with every element of `S`, such that
`ω x y = ω_J (T x) (T y)`. In particular, `T` is a symplectic isomorphism from `(V, ω)` to
`(V, ω_J)` which fixes every element of `S` under conjugation.

[Coh80] assumes that `S` is a finite irreducible group; neither hypothesis is needed. -/
theorem exists_of_isAlt (ω : LinearMap.BilinForm ℂ V) (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (S : Set (V ≃ₗᵢ[ℂ] V)) (hS : ∀ g ∈ S, ∀ x y, ω (g x) (g y) = ω x y) :
    ∃ (J : QuaternionicStructure V) (T : V ≃ₗ[ℂ] V), (∀ g ∈ S, ∀ x, J (g x) = g (J x)) ∧
      (∀ g ∈ S, ∀ x, T (g x) = g (T x)) ∧ ∀ x y, ω x y = J.symplecticForm (T x) (T y) := by
  set A := ofForm ω
  have hA : ∀ x y, ⟪A x, y⟫_ℂ = ω x y := inner_ofForm ω
  have hanti : ∀ x y, ω y x = -ω x y := fun x y => (LinearMap.IsAlt.neg hω x y).symm
  -- `P = -A²` is symmetric and positive definite.
  set P : V →ₗ[ℂ] V := -((A.comp A : V →ₗ[ℂ] V))
  have hPA : ∀ x y, ⟪P x, y⟫_ℂ = ⟪A y, A x⟫_ℂ := by
    intro x y
    rw [show P x = -(A (A x)) from rfl, inner_neg_left, hA, hA y, hanti, neg_neg]
  have hPsymm : P.IsSymmetric := by
    intro x y
    rw [hPA, ← inner_conj_symm x, hPA, inner_conj_symm]
  have hAinj : ∀ x, A x = 0 → x = 0 := by
    intro x hx
    refine hnd.1 x fun y => ?_
    rw [← hA, hx, inner_zero_left]
  have hpos : ∀ i, 0 < hPsymm.eigenvalues rfl i := by
    intro i
    set b := hPsymm.eigenvectorBasis rfl
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ⟪P (b i), b i⟫_ℂ = (hPsymm.eigenvalues rfl i : ℂ) := by
      rw [apply_basis, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hn]
      simp
    have h2 : ⟪P (b i), b i⟫_ℂ = ((‖A (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hPA, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hne : A (b i) ≠ 0 := fun h => by
      have := hAinj _ h
      have hn := b.orthonormal.1 i
      rw [this, norm_zero] at hn
      exact zero_ne_one hn
    have : hPsymm.eigenvalues rfl i = ‖A (b i)‖ ^ 2 := by exact_mod_cast h1.symm.trans h2
    rw [this]
    positivity
  -- `A` and every `g ∈ S` preserve the eigenspaces of `P`.
  have hAP : ∀ x, A (P x) = P (A x) := by
    intro x
    simp [P]
  have hAeig : ∀ (μ : ℝ) (v : V), P v = (μ : ℂ) • v → P (A v) = (μ : ℂ) • A v := by
    intro μ v hv
    rw [← hAP, hv, LinearMap.map_smulₛₗ, Complex.conj_ofReal]
  have hgA : ∀ g ∈ S, ∀ x, A (g x) = g (A x) := by
    intro g hg x
    refine ext_inner_right ℂ fun y => ?_
    obtain ⟨z, rfl⟩ := g.surjective y
    rw [hA, hS g hg, ← hA, g.inner_map_map]
  have hgP : ∀ g ∈ S, ∀ x, P (g x) = g (P x) := by
    intro g hg x
    simp [P, hgA g hg]
  have hgeig : ∀ g ∈ S, ∀ (μ : ℝ) (v : V), P v = (μ : ℂ) • v →
      P (g.toLinearEquiv.toLinearMap v) = (μ : ℂ) • g.toLinearEquiv.toLinearMap v := by
    intro g hg μ v hv
    change P (g v) = (μ : ℂ) • g v
    rw [hgP g hg, hv, LinearIsometryEquiv.map_smul]
  have hσ : ∀ r : ℝ, (starRingEnd ℂ) r = r := fun r => Complex.conj_ofReal r
  have hσid : ∀ r : ℝ, (RingHom.id ℂ) r = r := fun _ => rfl
  -- `R = P^(-1/2)`, `T = P^(1/4)` and `J = A R`.
  set R := fcalc hPsymm (fun t => (√t)⁻¹) with hRdef
  set T₀ := fcalc hPsymm (fun t => √(√t)) with hT₀def
  set T₁ := fcalc hPsymm (fun t => (√(√t))⁻¹) with hT₁def
  have hRs : ∀ a b, ⟪R a, b⟫_ℂ = ⟪a, R b⟫_ℂ := fcalc_isSymmetric hPsymm _
  have hTs : ∀ a b, ⟪T₀ a, b⟫_ℂ = ⟪a, T₀ b⟫_ℂ := fcalc_isSymmetric hPsymm _
  have hRA : ∀ x, A (R x) = R (A x) := fcalc_comm hPsymm hσ A hAeig _
  have hRPR : ∀ x, R (P (R x)) = x := by
    intro x
    rw [hRdef, ← fcalc_id hPsymm, fcalc_comp, fcalc_comp, fcalc_congr hPsymm (g := fun _ => 1),
      fcalc_one]
    intro i
    have := hpos i
    have hs : √(hPsymm.eigenvalues rfl i) ≠ 0 := (Real.sqrt_pos.mpr this).ne'
    field_simp
    rw [Real.sq_sqrt this.le]
  have hTRT : ∀ x, T₀ (R (T₀ x)) = x := by
    intro x
    rw [hRdef, hT₀def, fcalc_comp, fcalc_comp, fcalc_congr hPsymm (g := fun _ => 1), fcalc_one]
    intro i
    have := hpos i
    have hs : √(hPsymm.eigenvalues rfl i) ≠ 0 := (Real.sqrt_pos.mpr this).ne'
    have hss : √(√(hPsymm.eigenvalues rfl i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr this)).ne'
    field_simp
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hT₁T₀ : ∀ x, T₁ (T₀ x) = x := by
    intro x
    rw [hT₀def, hT₁def, fcalc_comp, fcalc_congr hPsymm (g := fun _ => 1), fcalc_one]
    intro i
    have hss : √(√(hPsymm.eigenvalues rfl i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hpos i))).ne'
    field_simp
  have hT₀T₁ : ∀ x, T₀ (T₁ x) = x := by
    intro x
    rw [hT₀def, hT₁def, fcalc_comp, fcalc_congr hPsymm (g := fun _ => 1), fcalc_one]
    intro i
    have hss : √(√(hPsymm.eigenvalues rfl i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hpos i))).ne'
    field_simp
  have hTA : ∀ x, A (T₀ x) = T₀ (A x) := fcalc_comm hPsymm hσ A hAeig _
  let J : QuaternionicStructure V :=
    { toLinearMap := A.comp R
      inner_map_map' := by
        intro x y
        simp only [LinearMap.comp_apply]
        rw [← hPA, ← hRs, hRPR]
      map_map' := by
        intro x
        simp only [LinearMap.comp_apply]
        rw [hRA, ← LinearMap.comp_apply A A, show (A.comp A : V →ₗ[ℂ] V) = -P by simp [P],
          LinearMap.neg_apply, _root_.map_neg, hRPR] }
  refine ⟨J, LinearEquiv.ofLinearMap T₀ T₁ (LinearMap.ext hT₀T₁) (LinearMap.ext hT₁T₀),
    fun g hg x => ?_, fun g hg x => ?_, fun x y => ?_⟩
  · have hRg : R (g x) = g (R x) :=
      (fcalc_comm hPsymm hσid g.toLinearEquiv.toLinearMap (hgeig g hg) _ x).symm
    change A (R (g x)) = g (A (R x))
    rw [hRg, hgA g hg]
  · show T₀ (g x) = g (T₀ x)
    exact (fcalc_comm hPsymm hσid g.toLinearEquiv.toLinearMap (hgeig g hg) _ x).symm
  · show ω x y = ⟪A (R (T₀ x)), T₀ y⟫_ℂ
    rw [← hTs, ← hTA, hTRT, hA]

end Existence

/-! ### The quaternionic module -/

section QuaternionicModule

/-- The complex number `q.re + q.imI i`, so that `q = fst q + snd q j`. -/
def fst (q : ℍ) : ℂ := ⟨q.re, q.imI⟩
/-- The complex number `q.imJ + q.imK i`, so that `q = fst q + snd q j`. -/
def snd (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩

/-- `fst` of a product, from `(z + w j)(z' + w' j) = (z z' - w w̄') + (z w' + w z̄') j`. -/
theorem fst_mul (p q : ℍ) : fst (p * q) = fst p * fst q - snd p * conj (snd q) := by
  apply Complex.ext <;> simp [fst, snd] <;> ring
/-- `snd` of a product. -/
theorem snd_mul (p q : ℍ) : snd (p * q) = fst p * snd q + snd p * conj (fst q) := by
  apply Complex.ext <;> simp [fst, snd] <;> ring
@[simp] theorem fst_add (p q : ℍ) : fst (p + q) = fst p + fst q := by
  apply Complex.ext <;> simp [fst]
@[simp] theorem snd_add (p q : ℍ) : snd (p + q) = snd p + snd q := by
  apply Complex.ext <;> simp [snd]
@[simp] theorem fst_zero : fst 0 = 0 := by apply Complex.ext <;> simp [fst]
@[simp] theorem snd_zero : snd 0 = 0 := by apply Complex.ext <;> simp [snd]
@[simp] theorem fst_one : fst 1 = 1 := by apply Complex.ext <;> simp [fst]
@[simp] theorem snd_one : snd 1 = 0 := by apply Complex.ext <;> simp [snd]
@[simp] theorem fst_coe (z : ℂ) : fst z = z := by apply Complex.ext <;> simp [fst]
@[simp] theorem snd_coe (z : ℂ) : snd z = 0 := by apply Complex.ext <;> simp [snd]

/-- `V` as a module over the quaternions: `q = z + w j` with `z w : ℂ` acts as `z + w J`. -/
@[instance_reducible] noncomputable def toModule : Module ℍ V where
  smul q v := fst q • v + snd q • J v
  one_smul v := by show fst 1 • v + snd 1 • J v = v; simp
  mul_smul p q v := by
    show fst (p * q) • v + snd (p * q) • J v =
      fst p • (fst q • v + snd q • J v) + snd p • J (fst q • v + snd q • J v)
    rw [fst_mul, snd_mul, J.map_add, J.map_smul, J.map_smul, J.map_map]
    simp only [smul_add, smul_smul, smul_neg, sub_smul, add_smul]
    abel_nf
  smul_zero q := by show fst q • (0 : V) + snd q • J 0 = 0; simp
  smul_add q v w := by
    show fst q • (v + w) + snd q • J (v + w) = (fst q • v + snd q • J v) + (fst q • w + snd q • J w)
    rw [J.map_add, smul_add, smul_add]; abel
  add_smul p q v := by
    show fst (p + q) • v + snd (p + q) • J v = (fst p • v + snd p • J v) + (fst q • v + snd q • J v)
    rw [fst_add, snd_add, add_smul, add_smul]; abel
  zero_smul v := by show fst 0 • v + snd 0 • J v = 0; simp

theorem smul_def (q : ℍ) (v : V) :
    letI := J.toModule; q • v = fst q • v + snd q • J v := rfl

/-- The complex numbers act through `ℂ ⊆ ℍ` as before. -/
theorem coe_smul (z : ℂ) (v : V) : letI := J.toModule; (z : ℍ) • v = z • v := by
  simp [smul_def]

/-- The quaternion `j` acts as `J`. -/
theorem j_smul (v : V) : letI := J.toModule; (⟨0, 0, 1, 0⟩ : ℍ) • v = J v := by
  rw [smul_def]
  have h1 : fst ⟨0, 0, 1, 0⟩ = 0 := by apply Complex.ext <;> simp [fst]
  have h2 : snd ⟨0, 0, 1, 0⟩ = 1 := by apply Complex.ext <;> simp [snd]
  simp [h1, h2]

/-- `ℍ` as a module over `ℂ ⊆ ℍ` by left multiplication. -/
@[instance_reducible] noncomputable def complexModule : Module ℂ ℍ :=
  Module.compHom ℍ (Quaternion.ofComplex : ℂ →+* ℍ)

theorem isScalarTower : letI := J.toModule; letI := complexModule; IsScalarTower ℂ ℍ V := by
  let _ := J.toModule; let _ := complexModule
  refine ⟨fun z q v => ?_⟩
  show (Quaternion.ofComplex z * q) • v = z • q • v
  rw [mul_smul]
  exact coe_smul J z _

theorem finrank_complex_quaternion : letI := complexModule; finrank ℂ ℍ = 2 := by
  let _ := complexModule
  have : IsScalarTower ℝ ℂ ℍ := ⟨fun r z q => by
    show Quaternion.ofComplex (r • z) * q = r • (Quaternion.ofComplex z * q)
    rw [_root_.map_smul, smul_mul_assoc]⟩
  have h := Module.finrank_mul_finrank ℝ ℂ ℍ
  rw [Complex.finrank_real_complex, Quaternion.finrank_eq_four] at h
  omega

/-- `finrank ℂ V = 2 * finrank ℍ V`. -/
theorem finrank_eq (J : QuaternionicStructure V) :
    letI := J.toModule; finrank ℂ V = 2 * finrank ℍ V := by
  let _ := J.toModule; let _ := complexModule
  have _ := J.isScalarTower
  rw [← Module.finrank_mul_finrank ℂ ℍ V, finrank_complex_quaternion]


/-- A complex-linear map commuting with `J` is quaternion-linear. -/
noncomputable def toQuaternionLinear (g : V →ₗ[ℂ] V) (hg : ∀ x, J (g x) = g (J x)) :
    letI := J.toModule; V →ₗ[ℍ] V :=
  letI := J.toModule
  { toFun := g
    map_add' := g.map_add
    map_smul' q v := by
      simp only [smul_def, RingHom.id_apply, _root_.map_add, LinearMap.map_smul, hg] }

/-- For a quaternionic subspace `W`, `finrank ℂ W = 2 * finrank ℍ W`. -/
theorem finrank_restrictScalars (W : letI := J.toModule; Submodule ℍ V) :
    letI := J.toModule; letI := complexModule; letI := J.isScalarTower
    finrank ℂ (W.restrictScalars ℂ) = 2 * finrank ℍ W := by
  let _ := J.toModule; let _ := complexModule; have _ := J.isScalarTower
  rw [← finrank_complex_quaternion, Module.finrank_mul_finrank ℂ ℍ W]
  exact LinearEquiv.finrank_eq
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- **Symplectic reflections are quaternionic reflections.** For a complex-linear map `g`
commuting with `J`, the image of `1 - g` has complex dimension `2` if and only if it has
quaternionic dimension `1`. -/
theorem finrank_range_eq_two_iff (g : V →ₗ[ℂ] V) (hg : ∀ x, J (g x) = g (J x)) :
    letI := J.toModule
    finrank ℂ (LinearMap.range (1 - g)) = 2 ↔
      finrank ℍ (LinearMap.range (1 - J.toQuaternionLinear g hg)) = 1 := by
  let _ := J.toModule; let _ := complexModule; have _ := J.isScalarTower
  have e : (LinearMap.range (1 - J.toQuaternionLinear g hg)).restrictScalars ℂ =
      LinearMap.range (1 - g) := by
    ext x; rfl
  rw [← e, finrank_restrictScalars]
  omega

/-- A quaternion-linear map commutes with `J`. -/
theorem map_quaternionLinear (f : letI := J.toModule; V →ₗ[ℍ] V) (v : V) :
    f (J v) = J (f v) := by
  let _ := J.toModule
  rw [← j_smul, f.map_smul, j_smul]


end QuaternionicModule

section Standard

/-- The standard quaternionic structure on `ℂ²`: `J (z, w) = (-w̄, z̄)`. -/
noncomputable def std : QuaternionicStructure (EuclideanSpace ℂ (Fin 2)) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 ![-(starRingEnd ℂ (x 1)), starRingEnd ℂ (x 0)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  inner_map_map' := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  map_map' := fun x => by ext i; fin_cases i <;> simp

end Standard

end QuaternionicStructure
