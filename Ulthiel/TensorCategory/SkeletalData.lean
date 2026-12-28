/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Skeletal data

A split semisimple tensor category with finitely many simple objects is described, up to
equivalence, by linear-algebraic data [TY, Section 2]: the multiplicities of the simple objects in
tensor products of simple objects, and the matrices of the associativity constraint in bases of the
spaces `Hom(X_d, X_a ⊗ X_b)`. This file contains the data and the equations on it. How the data are
obtained from a category is in `Ulthiel.TensorCategory.SkeletalBasis`. TensorCategories.jl stores a
fusion category by such data, and the files on skeletal data give the checks by which it certifies
the data it computes (`certify`).

We index the matrices as Bonderson [Bon07, Eq. (2.6)]. For labels `a, b, c, d`, a *left path* is a
triple `(e, α, β)` with `α` a basis vector of `Hom(X_e, X_a ⊗ X_b)` and `β` one of
`Hom(X_d, X_e ⊗ X_c)`; it stands for a basis vector of `Hom(X_d, (X_a ⊗ X_b) ⊗ X_c)`. A
*right path* is a triple `(f, μ, ν)` with `μ` a basis vector of `Hom(X_f, X_b ⊗ X_c)` and `ν` one
of `Hom(X_d, X_a ⊗ X_f)`. The F-matrix `F^{abc}_d` has rows indexed by left paths and columns by
right paths; the associativity constraint maps the left path `u` to `∑_v F^{abc}_d(u, v) · v`.

## Comparison with the literature

* [TY, Section 2] work with the spaces `Hom(X_a ⊗ X_b, X_c)` and the maps between them induced by
  the associativity constraint, without choosing bases.
* In [Bon07, Eq. (2.9)] several multiplicity indices stand in slots of the wrong type for the
  indexing of Eq. (2.6). `SkeletalData.Pentagon` is the corrected equation.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
* [TY] D. Tambara, S. Yamagami, *Tensor categories with fusion rules of self-duality for finite
  abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public section

open Matrix

namespace TensorCategory

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Left paths for `(a, b, c, d)`: an intermediate label `e`, an index for `Hom(X_e, X_a ⊗ X_b)`
and an index for `Hom(X_d, X_e ⊗ X_c)` [Bon07, Eq. (2.6)]. -/
abbrev LeftPath (N : ι → ι → ι → ℕ) (a b c d : ι) : Type u :=
  Σ e : ι, Fin (N a b e) × Fin (N e c d)

/-- Right paths for `(a, b, c, d)`: an intermediate label `f`, an index for `Hom(X_f, X_b ⊗ X_c)`
and an index for `Hom(X_d, X_a ⊗ X_f)` [Bon07, Eq. (2.6)]. -/
abbrev RightPath (N : ι → ι → ι → ℕ) (a b c d : ι) : Type u :=
  Σ f : ι, Fin (N b c f) × Fin (N a f d)

/-- Skeletal data over `K` with labels `ι`: a unit label, multiplicities `N a b c` (the dimension
of `Hom(X_c, X_a ⊗ X_b)`), and F-matrices indexed by left and right paths. -/
structure SkeletalData (K : Type w) [Field K] (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- The label of the unit object. -/
  unit : ι
  /-- The multiplicity of `X_c` in `X_a ⊗ X_b`. -/
  N : ι → ι → ι → ℕ
  /-- The F-matrices [Bon07, Eq. (2.6)]. -/
  F : ∀ a b c d : ι, Matrix (LeftPath N a b c d) (RightPath N a b c d) K

namespace SkeletalData

variable {K : Type w} [Field K] (D : SkeletalData K ι)

/-- The pentagon equation [Bon07, Eq. (2.9)], [TY, Section 2]. On the left the tree
`(((ab)_f c)_g d)_e` is moved to `(a (b (cd)_l)_k)_e` along two F-moves, on the right along three.
-/
def Pentagon : Prop :=
  ∀ (a b c d e f g k l : ι) (α : Fin (D.N a b f)) (β : Fin (D.N f c g)) (γ : Fin (D.N g d e))
    (ν : Fin (D.N c d l)) (μ : Fin (D.N b l k)) (κ : Fin (D.N a k e)),
    ∑ δ : Fin (D.N f l e), D.F f c d e ⟨g, β, γ⟩ ⟨l, ν, δ⟩ * D.F a b l e ⟨f, α, δ⟩ ⟨k, μ, κ⟩ =
      ∑ h, ∑ ψ : Fin (D.N b c h), ∑ σ : Fin (D.N a h g), ∑ ρ : Fin (D.N h d k),
        D.F a b c g ⟨f, α, β⟩ ⟨h, ψ, σ⟩ * D.F a h d e ⟨g, σ, γ⟩ ⟨k, ρ, κ⟩ *
          D.F b c d k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩

open Classical in
/-- The unit label is normalized [Bon07, pp. 13, 15]: `X_1 ⊗ X_b` and `X_b ⊗ X_1` contain only
`X_b`, once, and the F-matrices `F^{abc}_d` with `a`, `b` or `c` the unit label are trivial. In
these cases the intermediate labels of the paths are forced, and the entry is `1` exactly if the
remaining indices agree. -/
structure UnitNormalized : Prop where
  N_unit_left : ∀ b c, D.N D.unit b c = if b = c then 1 else 0
  N_unit_right : ∀ a c, D.N a D.unit c = if a = c then 1 else 0
  F_left : ∀ b c d (x : LeftPath D.N D.unit b c d) (y : RightPath D.N D.unit b c d),
    D.F D.unit b c d x y = if HEq x.2.2 y.2.1 then 1 else 0
  F_middle : ∀ a c d (x : LeftPath D.N a D.unit c d) (y : RightPath D.N a D.unit c d),
    D.F a D.unit c d x y = if HEq x.2.2 y.2.2 then 1 else 0
  F_right : ∀ a b d (x : LeftPath D.N a b D.unit d) (y : RightPath D.N a b D.unit d),
    D.F a b D.unit d x y = if HEq x.2.1 y.2.2 then 1 else 0

/-- All F-matrices are invertible. -/
def FInvertible : Prop :=
  ∀ a b c d : ι, ∃ G : Matrix (RightPath D.N a b c d) (LeftPath D.N a b c d) K,
    D.F a b c d * G = 1 ∧ G * D.F a b c d = 1

end SkeletalData

/-- A gauge transformation: an invertible matrix for each multiplicity space, the change of basis
of `Hom(X_c, X_a ⊗ X_b)`. -/
abbrev Gauge (K : Type w) [Field K] (N : ι → ι → ι → ℕ) : Type _ :=
  ∀ a b c : ι, GL (Fin (N a b c)) K

variable {K : Type w} [Field K]

omit [Fintype ι] [DecidableEq ι] in
/-- A gauge transformation on a one-dimensional multiplicity space is a nonzero scalar. -/
theorem Gauge.inv_mul_apply {N : ι → ι → ι → ℕ} (u : Gauge K N) (a b c : ι) (μ : Fin (N a b c))
    [Subsingleton (Fin (N a b c))] :
    (((u a b c)⁻¹ : GL _ K) : Matrix _ _ K) μ μ * (u a b c : Matrix _ _ K) μ μ = 1 := by
  have h := congrFun (congrFun (Units.inv_mul (u a b c)) μ) μ
  rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ μ, Matrix.one_apply_eq] at h

omit [Fintype ι] [DecidableEq ι] in
theorem Gauge.apply_ne_zero {N : ι → ι → ι → ℕ} (u : Gauge K N) (a b c : ι) (μ : Fin (N a b c))
    [Subsingleton (Fin (N a b c))] : (u a b c : Matrix _ _ K) μ μ ≠ 0 := fun h0 => by
  have h := u.inv_mul_apply a b c μ
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- The F-matrices after the change of basis `u`. If the new basis vectors are
`s'_μ' = ∑_μ u(μ, μ') s_μ`, the new left paths are combinations of the old ones with coefficients
from `u`, and the new dual right paths are combinations of the old ones with coefficients from
`u⁻¹`. -/
def gaugeF {N : ι → ι → ι → ℕ} (u : Gauge K N)
    (F : ∀ a b c d : ι, Matrix (LeftPath N a b c d) (RightPath N a b c d) K) :
    ∀ a b c d : ι, Matrix (LeftPath N a b c d) (RightPath N a b c d) K :=
  fun a b c d x y =>
    ∑ ν, ∑ μ, ∑ α, ∑ β,
      ((u a y.1 d)⁻¹ : GL _ K) y.2.2 ν * ((u b c y.1)⁻¹ : GL _ K) y.2.1 μ *
        (u a b x.1 : Matrix _ _ K) α x.2.1 * (u x.1 c d : Matrix _ _ K) β x.2.2 *
        F a b c d ⟨x.1, α, β⟩ ⟨y.1, μ, ν⟩

namespace SkeletalData

/-- The skeletal data after the gauge transformation `u`. -/
def gauge (D : SkeletalData K ι) (u : Gauge K D.N) : SkeletalData K ι where
  unit := D.unit
  N := D.N
  F := gaugeF u D.F

/-- Two skeletal data with the same unit and multiplicities are gauge equivalent if a gauge
transformation maps the F-matrices of one to those of the other. -/
def GaugeEquivalent (D D' : SkeletalData K ι) : Prop :=
  ∃ (h : D.N = D'.N) (u : Gauge K D.N), D.unit = D'.unit ∧ h ▸ gaugeF u D.F = D'.F

/-- A gauge transformation between skeletal data normalized at the unit is the same scalar on all
spaces `Hom(X_b, X_1 ⊗ X_b)` and `Hom(X_a, X_a ⊗ X_1)`. -/
theorem UnitNormalized.gauge_unit (D : SkeletalData K ι) (u : Gauge K D.N)
    (hD : D.UnitNormalized) (hD' : (D.gauge u).UnitNormalized)
    (α : Fin (D.N D.unit D.unit D.unit)) :
    (∀ b μ, (u D.unit b b : Matrix (Fin (D.N D.unit b b)) (Fin (D.N D.unit b b)) K) μ μ =
        (u D.unit D.unit D.unit : Matrix _ _ K) α α) ∧
      ∀ a μ, (u a D.unit a : Matrix (Fin (D.N a D.unit a)) (Fin (D.N a D.unit a)) K) μ μ =
        (u D.unit D.unit D.unit : Matrix _ _ K) α α := by
  have sl : ∀ b, Subsingleton (Fin (D.N D.unit b b)) := fun b => by
    rw [Fin.subsingleton_iff_le_one, hD.N_unit_left, ite_eq_left rfl]
  have sr : ∀ a, Subsingleton (Fin (D.N a D.unit a)) := fun a => by
    rw [Fin.subsingleton_iff_le_one, hD.N_unit_right, ite_eq_left rfl]
  have inv1 : ∀ a b c (μ : Fin (D.N a b c)) [Subsingleton (Fin (D.N a b c))],
      (((u a b c)⁻¹ : GL _ K) : Matrix _ _ K) μ μ * (u a b c : Matrix _ _ K) μ μ = 1 :=
    fun a b c μ _ => u.inv_mul_apply a b c μ
  constructor
  · intro b μ
    have := sl b
    have := sl D.unit
    have key := hD'.F_left D.unit b b ⟨D.unit, α, μ⟩ ⟨b, μ, μ⟩
    change gaugeF u D.F D.unit _ _ _ _ _ = _ at key
    simp only [gaugeF, Fintype.sum_subsingleton _ μ, Fintype.sum_subsingleton _ α, hD.F_left,
      heq_eq_eq, ite_true, mul_one] at key
    have i1 := inv1 _ _ _ μ
    split_ifs at key with hh
    swap
    · exact absurd HEq.rfl hh
    linear_combination (-(u D.unit b b : Matrix _ _ K) μ μ) * key +
      ((u D.unit b b : Matrix _ _ K) μ μ * (((u D.unit b b)⁻¹ : GL _ K) : Matrix _ _ K) μ μ *
        (u D.unit D.unit D.unit : Matrix _ _ K) α α +
        (u D.unit D.unit D.unit : Matrix _ _ K) α α) * i1
  · intro a μ
    have := sr a
    have := sl D.unit
    have key := hD'.F_right a D.unit a ⟨a, μ, μ⟩ ⟨D.unit, α, μ⟩
    change gaugeF u D.F a D.unit D.unit a _ _ = _ at key
    simp only [gaugeF, Fintype.sum_subsingleton _ μ, Fintype.sum_subsingleton _ α, hD.F_right,
      heq_eq_eq, ite_true, mul_one] at key
    have i1 := inv1 _ _ _ μ
    have i2 := inv1 _ _ _ α
    split_ifs at key with hh
    swap
    · exact absurd HEq.rfl hh
    linear_combination (u D.unit D.unit D.unit : Matrix _ _ K) α α * key -
      (u D.unit D.unit D.unit : Matrix _ _ K) α α *
        (((u D.unit D.unit D.unit)⁻¹ : GL _ K) : Matrix _ _ K) α α *
        (u a D.unit a : Matrix _ _ K) μ μ * i1 - (u a D.unit a : Matrix _ _ K) μ μ * i2

/-! ### Braidings -/

variable (D : SkeletalData K ι)

/-- R-matrices for skeletal data: `R^{ab}_c` has rows indexed by a basis of `Hom(X_c, X_a ⊗ X_b)`
and columns by a basis of `Hom(X_c, X_b ⊗ X_a)`; the braiding maps the basis vector `μ` to
`∑_ν R^{ab}_c(μ, ν) · ν` [Bon07, Eq. (2.54)]. -/
abbrev RSymbols (D : SkeletalData K ι) : Type _ :=
  ∀ a b c : ι, Matrix (Fin (D.N a b c)) (Fin (D.N b a c)) K

/-- The hexagon equation [Bon07, Eq. (2.57)]: braiding `X_c` past `X_a ⊗ X_b` in one step agrees
with braiding it past `X_a` and then past `X_b`. -/
def Hexagon (R : D.RSymbols) : Prop :=
  ∀ (a b c d e g : ι) (α : Fin (D.N c a e)) (β : Fin (D.N e b d)) (γ : Fin (D.N a g d))
    (ν : Fin (D.N b c g)),
    ∑ κ : Fin (D.N a c e), ∑ μ : Fin (D.N c b g),
        R c a e α κ * D.F a c b d ⟨e, κ, β⟩ ⟨g, μ, γ⟩ * R c b g μ ν =
      ∑ f, ∑ σ : Fin (D.N a b f), ∑ δ : Fin (D.N c f d), ∑ ψ : Fin (D.N f c d),
        D.F c a b d ⟨e, α, β⟩ ⟨f, σ, δ⟩ * R c f d δ ψ * D.F a b c d ⟨f, σ, ψ⟩ ⟨g, ν, γ⟩

/-- All R-matrices are invertible. -/
def RInvertible (R : D.RSymbols) : Prop :=
  ∀ a b c : ι, ∃ G : Matrix (Fin (D.N b a c)) (Fin (D.N a b c)) K,
    R a b c * G = 1 ∧ G * R a b c = 1

/-- An inverse of the R-matrix `R^{ab}_c`, if it exists. -/
noncomputable def Rinv (R : D.RSymbols) (a b c : ι) :
    Matrix (Fin (D.N b a c)) (Fin (D.N a b c)) K :=
  open Classical in
  if h : ∃ G : Matrix (Fin (D.N b a c)) (Fin (D.N a b c)) K, R a b c * G = 1 ∧ G * R a b c = 1
  then h.choose else 0

/-- The R-matrices of the reverse braiding `(β_{Y,X})⁻¹`: `(R^{ba}_c)⁻¹`. -/
noncomputable def reverseR (R : D.RSymbols) : D.RSymbols := fun a b c => D.Rinv R b a c

/-- R-matrices defining a braiding: they are invertible and satisfy the hexagon equation together
with the R-matrices of the reverse braiding [Bon07, Eqs. (2.57), (2.58)]. -/
structure IsBraiding (R : D.RSymbols) : Prop where
  hexagon : D.Hexagon R
  invertible : D.RInvertible R
  hexagon_reverse : D.Hexagon (D.reverseR R)

theorem R_mul_Rinv {R : D.RSymbols} (hR : D.RInvertible R) (a b c : ι) :
    R a b c * D.Rinv R a b c = 1 := by
  have h := hR a b c
  simp only [Rinv, h, dite_true]
  exact h.choose_spec.1

theorem Rinv_mul_R {R : D.RSymbols} (hR : D.RInvertible R) (a b c : ι) :
    D.Rinv R a b c * R a b c = 1 := by
  have h := hR a b c
  simp only [Rinv, h, dite_true]
  exact h.choose_spec.2

end SkeletalData

/-- The R-matrices after the change of basis `u`. -/
def gaugeR {N : ι → ι → ι → ℕ} (u : Gauge K N)
    (R : ∀ a b c : ι, Matrix (Fin (N a b c)) (Fin (N b a c)) K) :
    ∀ a b c : ι, Matrix (Fin (N a b c)) (Fin (N b a c)) K :=
  fun a b c μ' ν' =>
    ∑ ν, ∑ μ, ((u b a c)⁻¹ : GL _ K) ν' ν * (u a b c : Matrix _ _ K) μ μ' * R a b c μ ν

namespace SkeletalData

/-- Two skeletal data with R-matrices are gauge equivalent if one gauge transformation maps the
F-matrices and the R-matrices of one to those of the other. -/
def BraidedGaugeEquivalent (D : SkeletalData K ι) (R : D.RSymbols) (D' : SkeletalData K ι)
    (R' : D'.RSymbols) : Prop :=
  ∃ (h : D.N = D'.N) (u : Gauge K D.N), D.unit = D'.unit ∧ h ▸ gaugeF u D.F = D'.F ∧
    ∀ a b c μ ν, gaugeR u R a b c μ ν =
      R' a b c (Fin.cast (by rw [h]) μ) (Fin.cast (by rw [h]) ν)

theorem GaugeEquivalent.congr_right {D : SkeletalData K ι} {o o' : ι} {N : ι → ι → ι → ℕ}
    {F F' : ∀ a b c d : ι, Matrix (LeftPath N a b c d) (RightPath N a b c d) K}
    (h : D.GaugeEquivalent ⟨o, N, F⟩) (ho : o = o') (hF : F = F') :
    D.GaugeEquivalent ⟨o', N, F'⟩ := by
  subst ho hF
  exact h

theorem BraidedGaugeEquivalent.congr_right {D : SkeletalData K ι} {R : D.RSymbols} {o o' : ι}
    {N : ι → ι → ι → ℕ} {F F' : ∀ a b c d : ι, Matrix (LeftPath N a b c d) (RightPath N a b c d) K}
    {R' R'' : ∀ a b c : ι, Matrix (Fin (N a b c)) (Fin (N b a c)) K}
    (h : D.BraidedGaugeEquivalent R ⟨o, N, F⟩ R') (ho : o = o') (hF : F = F') (hR : R' = R'') :
    D.BraidedGaugeEquivalent R ⟨o', N, F'⟩ R'' := by
  subst ho hF hR
  exact h

/-- Rigidity of skeletal data: every label `a` has a dual label `a'` with
`N_{aa'}^1 = N_{a'a}^1 = 1` such that the entries of `F^{aa'a}_a` and `F^{a'aa'}_{a'}` at the unit
labels are nonzero [Bon07, p. 13 and Eq. (2.11)]. -/
def IsRigid (D : SkeletalData K ι) : Prop :=
  ∀ a, ∃ a', D.N a a' D.unit = 1 ∧ D.N a' a D.unit = 1 ∧
    (∀ x y, x.1 = D.unit → y.1 = D.unit → D.F a a' a a x y ≠ 0) ∧
    ∀ x y, x.1 = D.unit → y.1 = D.unit → D.F a' a a' a' x y ≠ 0

/-- Gauge equivalent skeletal data are obtained by a gauge transformation. -/
theorem GaugeEquivalent.exists_eq_gauge {D D' : SkeletalData K ι} (h : D.GaugeEquivalent D') :
    ∃ u : Gauge K D.N, D' = D.gauge u := by
  obtain ⟨hN, u, hu, hF⟩ := h
  refine ⟨u, ?_⟩
  obtain ⟨o', N', F'⟩ := D'
  dsimp only at hN hu hF
  subst hN hu hF
  rfl

/-! ### Relabeling -/

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The skeletal data with the labels renamed along a bijection `σ : ι' ≃ ι`. -/
def relabel (D : SkeletalData K ι) (σ : ι' ≃ ι) : SkeletalData K ι' where
  unit := σ.symm D.unit
  N a b c := D.N (σ a) (σ b) (σ c)
  F a b c d x y := D.F (σ a) (σ b) (σ c) (σ d) ⟨σ x.1, x.2⟩ ⟨σ y.1, y.2⟩

/-- The R-matrices with the labels renamed along `σ`. -/
def relabelR (D : SkeletalData K ι) (R : D.RSymbols) (σ : ι' ≃ ι) : (D.relabel σ).RSymbols :=
  fun a b c => R (σ a) (σ b) (σ c)

/-- Skeletal data are equivalent if they are gauge equivalent after a renaming of the labels. -/
def Equivalent (D : SkeletalData K ι) (D' : SkeletalData K ι') : Prop :=
  ∃ σ : ι' ≃ ι, (D.relabel σ).GaugeEquivalent D'

/-- Skeletal data with R-matrices are equivalent if they are gauge equivalent after a renaming of
the labels. -/
def BraidedEquivalent (D : SkeletalData K ι) (R : D.RSymbols) (D' : SkeletalData K ι')
    (R' : D'.RSymbols) : Prop :=
  ∃ σ : ι' ≃ ι, (D.relabel σ).BraidedGaugeEquivalent (D.relabelR R σ) D' R'

end SkeletalData

end TensorCategory
