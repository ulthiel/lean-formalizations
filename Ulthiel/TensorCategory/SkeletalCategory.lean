/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalData
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The monoidal category of skeletal data

Skeletal data that satisfy the pentagon equation, have invertible F-matrices and are normalized at
the unit define a `K`-linear monoidal category [TY, Section 2]. An object is a family of finite sets `V_c` indexed by the labels; it stands for `⊕_c K^{V_c} ⊗ X_c`.
A morphism `V → W` is a family of matrices `W_c × V_c → K`. The tensor product of `V` and `W` has
the index sets `(V ⊗ W)_c = Σ_{a,b} V_a × W_b × {1, …, N_{ab}^c}`, the tensor product of morphisms
is a block diagonal Kronecker product, and the associativity constraint is given by the
transposed F-matrices. The unit object has one index at the unit label, and the unit constraints
are the identifications forced by the normalization at the unit.

The axioms are checked entrywise. For the pentagon axiom, the indices of the five bracketings of
`W ⊗ X ⊗ Y ⊗ Z` are brought into a common normal form (labels, elements of `W_a × X_b × Y_c × Z_d`,
and a path), in which the five morphisms become block matrices of F-entries; their products are
the two sides of the pentagon equation.

TensorCategories.jl uses this category to certify that computed skeletal data define a monoidal
category (`SkeletalData.IsMonoidal`). The proofs are our own.

## References

* [TY] D. Tambara, S. Yamagami, *Tensor categories with fusion rules of self-duality for finite
  abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Matrix Kronecker

namespace TensorCategory

-- The entrywise proofs split into many cases; the linters misjudge the combinators used there.
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace SkeletalData

variable {K : Type w} [Field K]

/-- An object of the category of the skeletal data `D`: a family of finite sets indexed by the
labels. -/
@[nolint unusedArguments]
structure Cat (_D : SkeletalData K ι) where
  /-- The multiplicity set of the label `c`. -/
  V : ι → Type u
  [fin : ∀ c, Fintype (V c)]
  [dec : ∀ c, DecidableEq (V c)]

attribute [instance] Cat.fin Cat.dec

variable {D : SkeletalData K ι}

/-- A morphism: a matrix for each label. -/
@[ext]
structure Hom (V W : D.Cat) where
  /-- The matrix at the label `c`. -/
  mat : ∀ c, Matrix (W.V c) (V.V c) K

instance : Category D.Cat where
  Hom := Hom
  id V := ⟨fun _ => 1⟩
  comp f g := ⟨fun c => g.mat c * f.mat c⟩
  id_comp f := by ext1; funext c; exact Matrix.mul_one _
  comp_id f := by ext1; funext c; exact Matrix.one_mul _
  assoc f g h := by ext1; funext c; exact (Matrix.mul_assoc _ _ _).symm

/-- An inverse of the F-matrix `F^{abc}_d`, if it exists. -/
def Finv (D : SkeletalData K ι) (a b c d : ι) :
    Matrix (RightPath D.N a b c d) (LeftPath D.N a b c d) K :=
  open Classical in
  if h : ∃ G : Matrix (RightPath D.N a b c d) (LeftPath D.N a b c d) K,
      D.F a b c d * G = 1 ∧ G * D.F a b c d = 1 then h.choose else 0

/-- Skeletal data defining a monoidal category: the pentagon equation holds, the F-matrices are
invertible and the unit label is normalized. -/
class IsMonoidal (D : SkeletalData K ι) : Prop where
  pentagon : D.Pentagon
  invertible : D.FInvertible
  unitNormalized : D.UnitNormalized

theorem F_mul_Finv [D.IsMonoidal] (a b c d : ι) : D.F a b c d * D.Finv a b c d = 1 := by
  have h := IsMonoidal.invertible (D := D) a b c d
  simp only [Finv, h, dite_true]
  exact h.choose_spec.1

theorem Finv_mul_F [D.IsMonoidal] (a b c d : ι) : D.Finv a b c d * D.F a b c d = 1 := by
  have h := IsMonoidal.invertible (D := D) a b c d
  simp only [Finv, h, dite_true]
  exact h.choose_spec.2

namespace Cat

@[ext]
theorem hom_ext {X Y : D.Cat} {f g : X ⟶ Y} (h : ∀ c, f.mat c = g.mat c) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_mat (X : D.Cat) (c : ι) : (𝟙 X : Hom X X).mat c = 1 := rfl

@[simp] theorem comp_mat {X Y Z : D.Cat} (f : X ⟶ Y) (g : Y ⟶ Z) (c : ι) :
    (f ≫ g : Hom X Z).mat c = g.mat c * f.mat c := rfl

variable (D) in
/-- The tensor product of objects: `(X ⊗ Y)_c = Σ_{a,b} X_a × Y_b × {1, …, N_{ab}^c}`. -/
abbrev tensorObj (X Y : D.Cat) : D.Cat :=
  ⟨fun c => Σ p : ι × ι, X.V p.1 × Y.V p.2 × Fin (D.N p.1 p.2 c)⟩

/-- The tensor product of morphisms: a block diagonal Kronecker product. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : D.Cat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj D X₁ X₂ ⟶ tensorObj D Y₁ Y₂ :=
  (⟨fun _ => blockDiagonal' fun p : ι × ι => f.mat p.1 ⊗ₖ (g.mat p.2 ⊗ₖ 1)⟩ : Hom _ _)

theorem tensorHom_mat {X₁ Y₁ X₂ Y₂ : D.Cat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (c : ι) :
    (tensorHom f g).mat c = blockDiagonal' fun p : ι × ι => f.mat p.1 ⊗ₖ (g.mat p.2 ⊗ₖ 1) := rfl

theorem tensorHom_id_id (X Y : D.Cat) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj D X Y) := by
  ext c : 1
  simp only [tensorHom_mat, id_mat, one_kronecker_one]
  exact blockDiagonal'_one

theorem tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : D.Cat} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  ext c : 1
  simp only [comp_mat, tensorHom_mat]
  refine (blockDiagonal'_mul _ _).symm.trans ?_
  congr 1
  funext p
  simp only [← mul_kronecker_mul, Matrix.mul_one]

/-! ### The linear structure -/

/-- Morphisms are families of matrices. -/
def homEquiv (X Y : D.Cat) : (X ⟶ Y) ≃ ∀ c, Matrix (Y.V c) (X.V c) K where
  toFun f := f.mat
  invFun m := (⟨m⟩ : Hom X Y)
  left_inv _ := rfl
  right_inv _ := rfl

instance (X Y : D.Cat) : AddCommGroup (X ⟶ Y) := (homEquiv X Y).addCommGroup

/-- Morphisms are families of matrices, as additive groups. -/
def homAddEquiv (X Y : D.Cat) : (X ⟶ Y) ≃+ ∀ c, Matrix (Y.V c) (X.V c) K :=
  { homEquiv X Y with map_add' := fun _ _ => rfl }

instance (X Y : D.Cat) : Module K (X ⟶ Y) := (homAddEquiv X Y).module K

@[simp] theorem add_mat {X Y : D.Cat} (f g : X ⟶ Y) (c : ι) :
    (f + g : Hom X Y).mat c = f.mat c + g.mat c := rfl

@[simp] theorem zero_mat (X Y : D.Cat) (c : ι) : ((0 : X ⟶ Y) : Hom X Y).mat c = 0 := rfl

@[simp] theorem smul_mat {X Y : D.Cat} (r : K) (f : X ⟶ Y) (c : ι) :
    (r • f : Hom X Y).mat c = r • f.mat c := rfl

instance : Preadditive D.Cat where
  add_comp _ _ _ _ _ _ := by ext c : 1; exact Matrix.mul_add _ _ _
  comp_add _ _ _ _ _ _ := by ext c : 1; exact Matrix.add_mul _ _ _

instance : Linear K D.Cat where
  smul_comp _ _ _ _ _ _ := by
    ext c : 1
    simp only [comp_mat, smul_mat]
    exact Matrix.mul_smul _ _ _
  comp_smul _ _ _ _ _ _ := by
    ext c : 1
    simp only [comp_mat, smul_mat]
    exact Matrix.smul_mul _ _ _

theorem tensorHom_add_left {X₁ Y₁ X₂ Y₂ : D.Cat} (f f' : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g := by
  ext c : 1
  simp only [tensorHom_mat, add_mat, add_kronecker]
  exact blockDiagonal'_add _ _

theorem tensorHom_add_right {X₁ Y₁ X₂ Y₂ : D.Cat} (f : X₁ ⟶ Y₁) (g g' : X₂ ⟶ Y₂) :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' := by
  ext c : 1
  simp only [tensorHom_mat, add_mat, add_kronecker, kronecker_add]
  exact blockDiagonal'_add _ _

theorem tensorHom_zero_left {X₁ Y₁ X₂ Y₂ : D.Cat} (g : X₂ ⟶ Y₂) :
    tensorHom (0 : X₁ ⟶ Y₁) g = 0 := by
  ext c : 1
  simp only [tensorHom_mat, zero_mat, zero_kronecker]
  exact blockDiagonal'_zero

theorem tensorHom_zero_right {X₁ Y₁ X₂ Y₂ : D.Cat} (f : X₁ ⟶ Y₁) :
    tensorHom f (0 : X₂ ⟶ Y₂) = 0 := by
  ext c : 1
  simp only [tensorHom_mat, zero_mat, zero_kronecker, kronecker_zero]
  exact blockDiagonal'_zero

theorem tensorHom_smul_left {X₁ Y₁ X₂ Y₂ : D.Cat} (r : K) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom (r • f) g = r • tensorHom f g := by
  ext c : 1
  simp only [tensorHom_mat, smul_mat, smul_kronecker]
  exact blockDiagonal'_smul (R := K) _ _

theorem tensorHom_smul_right {X₁ Y₁ X₂ Y₂ : D.Cat} (r : K) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHom f (r • g) = r • tensorHom f g := by
  ext c : 1
  simp only [tensorHom_mat, smul_mat, smul_kronecker, kronecker_smul]
  exact blockDiagonal'_smul (R := K) _ _

/-! ### The associativity constraint -/

section Assoc

variable (X Y Z : D.Cat) (d : ι)

/-- Normal form of the indices of `(X ⊗ Y) ⊗ Z` at `d`: labels `a, b, c`, elements of
`X_a × Y_b × Z_c`, and a left path. -/
abbrev LIdx := Σ q : ι × ι × ι, (X.V q.1 × Y.V q.2.1 × Z.V q.2.2) ×
  LeftPath D.N q.1 q.2.1 q.2.2 d

/-- Normal form of the indices of `X ⊗ (Y ⊗ Z)` at `d`. -/
abbrev RIdx := Σ q : ι × ι × ι, (X.V q.1 × Y.V q.2.1 × Z.V q.2.2) ×
  RightPath D.N q.1 q.2.1 q.2.2 d

/-- Rebracketing the indices of `(X ⊗ Y) ⊗ Z`. -/
def eL : (tensorObj D (tensorObj D X Y) Z).V d ≃ LIdx X Y Z d where
  toFun := fun ⟨⟨_, c⟩, ⟨⟨a, b⟩, x, y, α⟩, z, β⟩ => ⟨(a, b, c), (x, y, z), ⟨_, α, β⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨e, α, β⟩⟩ => ⟨(e, c), ⟨(a, b), x, y, α⟩, z, β⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

/-- Rebracketing the indices of `X ⊗ (Y ⊗ Z)`. -/
def eR : (tensorObj D X (tensorObj D Y Z)).V d ≃ RIdx X Y Z d where
  toFun := fun ⟨⟨a, _⟩, x, ⟨⟨b, c⟩, y, z, μ⟩, ν⟩ => ⟨(a, b, c), (x, y, z), ⟨_, μ, ν⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨f, μ, ν⟩⟩ => ⟨(a, f), x, ⟨(b, c), y, z, μ⟩, ν⟩
  left_inv := fun ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

variable {X Y Z} {X' Y' Z' : D.Cat}

theorem tensorHom_tensorHom_mat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorHom (tensorHom f g) h).mat d =
      (blockDiagonal' fun q : ι × ι × ι => (f.mat q.1 ⊗ₖ (g.mat q.2.1 ⊗ₖ h.mat q.2.2)) ⊗ₖ
        (1 : Matrix (LeftPath D.N q.1 q.2.1 q.2.2 d) _ K)).submatrix (eL X' Y' Z' d)
        (eL X Y Z d) := by
  ext ⟨⟨e', c'⟩, ⟨⟨a', b'⟩, x', y', α'⟩, z', β'⟩ ⟨⟨e, c⟩, ⟨⟨a, b⟩, x, y, α⟩, z, β⟩
  simp only [tensorHom_mat, submatrix_apply, eL, Equiv.coe_fn_mk, blockDiagonal'_apply']
  by_cases hc : c' = c
  · subst hc
    by_cases ha : a' = a
    · subst ha
      by_cases hb : b' = b
      · subst hb
        by_cases he : e' = e
        · subst he
          simp only [kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply, dite_true,
            cast_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          by_cases h1 : α' = α <;> by_cases h2 : β' = β <;> simp [h1, h2, mul_assoc]
        · simp [he, kroneckerMap_apply]
      · by_cases he : e' = e
        · subst he
          simp [hb, kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply]
        · simp [he, hb]
    · by_cases he : e' = e
      · subst he
        simp [ha, kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply]
      · simp [he, ha]
  · simp [hc]

theorem tensorHom_tensorHom_mat' (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorHom f (tensorHom g h)).mat d =
      (blockDiagonal' fun q : ι × ι × ι => (f.mat q.1 ⊗ₖ (g.mat q.2.1 ⊗ₖ h.mat q.2.2)) ⊗ₖ
        (1 : Matrix (RightPath D.N q.1 q.2.1 q.2.2 d) _ K)).submatrix (eR X' Y' Z' d)
        (eR X Y Z d) := by
  ext ⟨⟨a', f'⟩, x', ⟨⟨b', c'⟩, y', z', μ'⟩, ν'⟩ ⟨⟨a, f₀⟩, x, ⟨⟨b, c⟩, y, z, μ⟩, ν⟩
  simp only [tensorHom_mat, submatrix_apply, eR, Equiv.coe_fn_mk, blockDiagonal'_apply']
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      by_cases hc : c' = c
      · subst hc
        by_cases hf : f' = f₀
        · subst hf
          simp only [kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply, dite_true,
            cast_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          by_cases h1 : μ' = μ <;> by_cases h2 : ν' = ν <;> simp [h1, h2]
        · simp [hf, kroneckerMap_apply]
      · by_cases hf : f' = f₀
        · subst hf
          simp [hc, kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply]
        · simp [hf, hc]
    · by_cases hf : f' = f₀
      · subst hf
        simp [hb, kroneckerMap_apply, blockDiagonal'_apply', Matrix.one_apply]
      · simp [hf, hb]
  · simp [ha]

variable (X Y Z)

/-- The matrix of the associativity constraint at `d`: the transposed F-matrices, in the normal
forms of the indices. -/
def assocMat : Matrix ((tensorObj D X (tensorObj D Y Z)).V d)
    ((tensorObj D (tensorObj D X Y) Z).V d) K :=
  (blockDiagonal' fun q : ι × ι × ι =>
    (1 : Matrix (X.V q.1 × Y.V q.2.1 × Z.V q.2.2) _ K) ⊗ₖ (D.F q.1 q.2.1 q.2.2 d)ᵀ).submatrix
      (eR X Y Z d) (eL X Y Z d)

/-- The matrix of the inverse of the associativity constraint at `d`. -/
def assocInvMat : Matrix ((tensorObj D (tensorObj D X Y) Z).V d)
    ((tensorObj D X (tensorObj D Y Z)).V d) K :=
  (blockDiagonal' fun q : ι × ι × ι =>
    (1 : Matrix (X.V q.1 × Y.V q.2.1 × Z.V q.2.2) _ K) ⊗ₖ (D.Finv q.1 q.2.1 q.2.2 d)ᵀ).submatrix
      (eL X Y Z d) (eR X Y Z d)

variable {X Y Z}

theorem assocMat_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    assocMat X' Y' Z' d * (tensorHom (tensorHom f g) h).mat d =
      (tensorHom f (tensorHom g h)).mat d * assocMat X Y Z d := by
  rw [tensorHom_tensorHom_mat, tensorHom_tensorHom_mat', assocMat, assocMat,
    submatrix_mul_equiv, submatrix_mul_equiv, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 2
  funext q
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable [D.IsMonoidal]

theorem assocInvMat_mul_assocMat :
    assocInvMat X Y Z d * assocMat X Y Z d =
      (𝟙 (tensorObj D (tensorObj D X Y) Z) : Hom _ _).mat d := by
  rw [assocMat, assocInvMat, submatrix_mul_equiv, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul, D.F_mul_Finv,
    transpose_one, one_kronecker_one]
  rw [id_mat]
  refine (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans ?_
  let := Cat.dec (tensorObj D (tensorObj D X Y) Z) d
  exact submatrix_one_equiv _

theorem assocMat_mul_assocInvMat :
    assocMat X Y Z d * assocInvMat X Y Z d =
      (𝟙 (tensorObj D X (tensorObj D Y Z)) : Hom _ _).mat d := by
  rw [assocMat, assocInvMat, submatrix_mul_equiv, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul, D.Finv_mul_F,
    transpose_one, one_kronecker_one]
  rw [id_mat]
  refine (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans ?_
  let := Cat.dec (tensorObj D X (tensorObj D Y Z)) d
  exact submatrix_one_equiv _

end Assoc

/-! ### The pentagon axiom -/

section Pentagon

variable (W X Y Z : D.Cat) (e : ι)

/-- The leaves of a fourfold tensor product with labels `q = (a, b, c, d)`. -/
abbrev Leaves (q : ι × ι × ι × ι) : Type u :=
  W.V q.1 × X.V q.2.1 × Y.V q.2.2.1 × Z.V q.2.2.2

/-- The normal form of the indices of `((W ⊗ X) ⊗ Y) ⊗ Z` at `e`. -/
abbrev N1 := Σ q : ι × ι × ι × ι, Leaves W X Y Z q ×
  (Σ g : ι, LeftPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e))

/-- The normal form of the indices of `(W ⊗ X) ⊗ (Y ⊗ Z)` at `e`. -/
abbrev N5 := Σ q : ι × ι × ι × ι, Leaves W X Y Z q ×
  (Σ f : ι, Fin (D.N q.1 q.2.1 f) × RightPath D.N f q.2.2.1 q.2.2.2 e)

/-- The normal form of the indices of `(W ⊗ (X ⊗ Y)) ⊗ Z` at `e`. -/
abbrev N2 := Σ q : ι × ι × ι × ι, Leaves W X Y Z q ×
  (Σ g : ι, RightPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e))

/-- The normal form of the indices of `W ⊗ ((X ⊗ Y) ⊗ Z)` at `e`. -/
abbrev N3 := Σ q : ι × ι × ι × ι, Leaves W X Y Z q ×
  (Σ k : ι, Fin (D.N q.1 k e) × LeftPath D.N q.2.1 q.2.2.1 q.2.2.2 k)

/-- The normal form of the indices of `W ⊗ (X ⊗ (Y ⊗ Z))` at `e`. -/
abbrev N4 := Σ q : ι × ι × ι × ι, Leaves W X Y Z q ×
  (Σ k : ι, Fin (D.N q.1 k e) × RightPath D.N q.2.1 q.2.2.1 q.2.2.2 k)

/-- Rebracketing the indices of `((W ⊗ X) ⊗ Y) ⊗ Z`. -/
def e1 : (tensorObj D (tensorObj D (tensorObj D W X) Y) Z).V e ≃ N1 W X Y Z e where
  toFun := fun ⟨⟨g, d⟩, ⟨⟨f, c⟩, ⟨⟨a, b⟩, w, x, α⟩, y, β⟩, z, γ⟩ =>
    ⟨(a, b, c, d), (w, x, y, z), ⟨g, ⟨f, α, β⟩, γ⟩⟩
  invFun := fun ⟨⟨a, b, c, d⟩, (w, x, y, z), ⟨g, ⟨f, α, β⟩, γ⟩⟩ =>
    ⟨⟨g, d⟩, ⟨⟨f, c⟩, ⟨⟨a, b⟩, w, x, α⟩, y, β⟩, z, γ⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, (_, _, _, _), ⟨_, ⟨_, _, _⟩, _⟩⟩ => rfl

/-- Rebracketing the indices of `(W ⊗ X) ⊗ (Y ⊗ Z)`. -/
def e5 : (tensorObj D (tensorObj D W X) (tensorObj D Y Z)).V e ≃ N5 W X Y Z e where
  toFun := fun ⟨⟨f, l⟩, ⟨⟨a, b⟩, w, x, α⟩, ⟨⟨c, d⟩, y, z, ν⟩, δ⟩ =>
    ⟨(a, b, c, d), (w, x, y, z), ⟨f, α, ⟨l, ν, δ⟩⟩⟩
  invFun := fun ⟨⟨a, b, c, d⟩, (w, x, y, z), ⟨f, α, ⟨l, ν, δ⟩⟩⟩ =>
    ⟨⟨f, l⟩, ⟨⟨a, b⟩, w, x, α⟩, ⟨⟨c, d⟩, y, z, ν⟩, δ⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, (_, _, _, _), ⟨_, _, ⟨_, _, _⟩⟩⟩ => rfl

/-- Rebracketing the indices of `(W ⊗ (X ⊗ Y)) ⊗ Z`. -/
def e2 : (tensorObj D (tensorObj D W (tensorObj D X Y)) Z).V e ≃ N2 W X Y Z e where
  toFun := fun ⟨⟨g, d⟩, ⟨⟨a, h⟩, w, ⟨⟨b, c⟩, x, y, ψ⟩, σ⟩, z, γ⟩ =>
    ⟨(a, b, c, d), (w, x, y, z), ⟨g, ⟨h, ψ, σ⟩, γ⟩⟩
  invFun := fun ⟨⟨a, b, c, d⟩, (w, x, y, z), ⟨g, ⟨h, ψ, σ⟩, γ⟩⟩ =>
    ⟨⟨g, d⟩, ⟨⟨a, h⟩, w, ⟨⟨b, c⟩, x, y, ψ⟩, σ⟩, z, γ⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, _, _⟩, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, (_, _, _, _), ⟨_, ⟨_, _, _⟩, _⟩⟩ => rfl

/-- Rebracketing the indices of `W ⊗ ((X ⊗ Y) ⊗ Z)`. -/
def e3 : (tensorObj D W (tensorObj D (tensorObj D X Y) Z)).V e ≃ N3 W X Y Z e where
  toFun := fun ⟨⟨a, k⟩, w, ⟨⟨h, d⟩, ⟨⟨b, c⟩, x, y, ψ⟩, z, ρ⟩, κ⟩ =>
    ⟨(a, b, c, d), (w, x, y, z), ⟨k, κ, ⟨h, ψ, ρ⟩⟩⟩
  invFun := fun ⟨⟨a, b, c, d⟩, (w, x, y, z), ⟨k, κ, ⟨h, ψ, ρ⟩⟩⟩ =>
    ⟨⟨a, k⟩, w, ⟨⟨h, d⟩, ⟨⟨b, c⟩, x, y, ψ⟩, z, ρ⟩, κ⟩
  left_inv := fun ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, (_, _, _, _), ⟨_, _, ⟨_, _, _⟩⟩⟩ => rfl

/-- Rebracketing the indices of `W ⊗ (X ⊗ (Y ⊗ Z))`. -/
def e4 : (tensorObj D W (tensorObj D X (tensorObj D Y Z))).V e ≃ N4 W X Y Z e where
  toFun := fun ⟨⟨a, k⟩, w, ⟨⟨b, l⟩, x, ⟨⟨c, d⟩, y, z, ν⟩, μ⟩, κ⟩ =>
    ⟨(a, b, c, d), (w, x, y, z), ⟨k, κ, ⟨l, ν, μ⟩⟩⟩
  invFun := fun ⟨⟨a, b, c, d⟩, (w, x, y, z), ⟨k, κ, ⟨l, ν, μ⟩⟩⟩ =>
    ⟨⟨a, k⟩, w, ⟨⟨b, l⟩, x, ⟨⟨c, d⟩, y, z, ν⟩, μ⟩, κ⟩
  left_inv := fun ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, _, _⟩, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, (_, _, _, _), ⟨_, _, ⟨_, _, _⟩⟩⟩ => rfl

/-- The path matrix of `α_{W, X, Y} ⊗ 1_Z`. -/
def M1 (D : SkeletalData K ι) (e : ι) (q : ι × ι × ι × ι) :
    Matrix (Σ g : ι, RightPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e))
      (Σ g : ι, LeftPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e)) K :=
  blockDiagonal' fun g => (D.F q.1 q.2.1 q.2.2.1 g)ᵀ ⊗ₖ 1

/-- The path matrix of `α_{W, X ⊗ Y, Z}`. -/
def M2 (D : SkeletalData K ι) (e : ι) (q : ι × ι × ι × ι) :
    Matrix (Σ k : ι, Fin (D.N q.1 k e) × LeftPath D.N q.2.1 q.2.2.1 q.2.2.2 k)
      (Σ g : ι, RightPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e)) K :=
  fun p p' =>
    if hh : p'.2.1.1 = p.2.2.1 then
      (if hh ▸ p'.2.1.2.1 = p.2.2.2.1 then
        D.F q.1 p.2.2.1 q.2.2.2 e ⟨p'.1, hh ▸ p'.2.1.2.2, p'.2.2⟩ ⟨p.1, p.2.2.2.2, p.2.1⟩ else 0)
    else 0

/-- The path matrix of `1_W ⊗ α_{X, Y, Z}`. -/
def M3 (D : SkeletalData K ι) (e : ι) (q : ι × ι × ι × ι) :
    Matrix (Σ k : ι, Fin (D.N q.1 k e) × RightPath D.N q.2.1 q.2.2.1 q.2.2.2 k)
      (Σ k : ι, Fin (D.N q.1 k e) × LeftPath D.N q.2.1 q.2.2.1 q.2.2.2 k) K :=
  blockDiagonal' fun k => 1 ⊗ₖ (D.F q.2.1 q.2.2.1 q.2.2.2 k)ᵀ

/-- The path matrix of `α_{W, X, Y ⊗ Z}`. -/
def M5 (D : SkeletalData K ι) (e : ι) (q : ι × ι × ι × ι) :
    Matrix (Σ k : ι, Fin (D.N q.1 k e) × RightPath D.N q.2.1 q.2.2.1 q.2.2.2 k)
      (Σ f : ι, Fin (D.N q.1 q.2.1 f) × RightPath D.N f q.2.2.1 q.2.2.2 e) K :=
  fun p p' =>
    if hl : p'.2.2.1 = p.2.2.1 then
      (if hl ▸ p'.2.2.2.1 = p.2.2.2.1 then
        D.F q.1 q.2.1 p.2.2.1 e ⟨p'.1, p'.2.1, hl ▸ p'.2.2.2.2⟩ ⟨p.1, p.2.2.2.2, p.2.1⟩ else 0)
    else 0

/-- The path matrix of `α_{W ⊗ X, Y, Z}`. -/
def M4 (D : SkeletalData K ι) (e : ι) (q : ι × ι × ι × ι) :
    Matrix (Σ f : ι, Fin (D.N q.1 q.2.1 f) × RightPath D.N f q.2.2.1 q.2.2.2 e)
      (Σ g : ι, LeftPath D.N q.1 q.2.1 q.2.2.1 g × Fin (D.N g q.2.2.2 e)) K :=
  fun p p' =>
    if h : p'.2.1.1 = p.1 then
      (if h ▸ p'.2.1.2.1 = p.2.1 then
        D.F p.1 q.2.2.1 q.2.2.2 e ⟨p'.1, h ▸ p'.2.1.2.2, p'.2.2⟩ p.2.2 else 0)
    else 0


theorem assocMat_tensor_left :
    assocMat (tensorObj D W X) Y Z e =
      (blockDiagonal' fun q : ι × ι × ι × ι =>
        (1 : Matrix (Leaves W X Y Z q) _ K) ⊗ₖ M4 D e q).submatrix (e5 W X Y Z e)
        (e1 W X Y Z e) := by
  ext ⟨⟨f', l'⟩, ⟨⟨a', b'⟩, w', x', α'⟩, ⟨⟨c', d'⟩, y', z', ν'⟩, δ'⟩
    ⟨⟨g, d⟩, ⟨⟨f, c⟩, ⟨⟨a, b⟩, w, x, α⟩, y, β⟩, z, γ⟩
  simp only [assocMat, submatrix_apply, eL, eR, e1, e5, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply]
  unfold M4
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne d' d with rfl | hd <;>
    rcases eq_or_ne f f' with rfl | hf <;>
    (try have := Ne.symm hf) <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all

/-- The associativity constraint as a morphism. -/
def assocHom (X Y Z : D.Cat) : tensorObj D (tensorObj D X Y) Z ⟶ tensorObj D X (tensorObj D Y Z) :=
  (⟨fun d => assocMat X Y Z d⟩ : Hom _ _)

theorem tensorHom_assocHom_id :
    (tensorHom (assocHom W X Y) (𝟙 Z)).mat e =
      (blockDiagonal' fun q : ι × ι × ι × ι =>
        (1 : Matrix (Leaves W X Y Z q) _ K) ⊗ₖ M1 D e q).submatrix (e2 W X Y Z e)
        (e1 W X Y Z e) := by
  ext ⟨⟨g', d'⟩, ⟨⟨a', h'⟩, w', ⟨⟨b', c'⟩, x', y', ψ'⟩, σ'⟩, z', γ'⟩
    ⟨⟨g, d⟩, ⟨⟨f, c⟩, ⟨⟨a, b⟩, w, x, α⟩, y, β⟩, z, γ⟩
  simp only [tensorHom_mat, assocHom, assocMat, submatrix_apply, eL, eR, e1, e2,
    Equiv.coe_fn_mk, blockDiagonal'_apply', M1, id_mat]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne d' d with rfl | hd <;>
    rcases eq_or_ne g' g with rfl | hg <;>
    simp [*, kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply'] <;>
    split_ifs <;> simp_all

theorem assocMat_tensor_middle :
    assocMat W (tensorObj D X Y) Z e =
      (blockDiagonal' fun q : ι × ι × ι × ι =>
        (1 : Matrix (Leaves W X Y Z q) _ K) ⊗ₖ M2 D e q).submatrix (e3 W X Y Z e)
        (e2 W X Y Z e) := by
  ext ⟨⟨a', k'⟩, w', ⟨⟨h', d'⟩, ⟨⟨b', c'⟩, x', y', ψ'⟩, z', ρ'⟩, κ'⟩
    ⟨⟨g, d⟩, ⟨⟨a, h⟩, w, ⟨⟨b, c⟩, x, y, ψ⟩, σ⟩, z, γ⟩
  simp only [assocMat, submatrix_apply, eL, eR, e2, e3, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply]
  unfold M2
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne d' d with rfl | hd <;>
    rcases eq_or_ne h h' with rfl | hh <;>
    (try have := Ne.symm hh) <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all

theorem tensorHom_id_assocHom :
    (tensorHom (𝟙 W) (assocHom X Y Z)).mat e =
      (blockDiagonal' fun q : ι × ι × ι × ι =>
        (1 : Matrix (Leaves W X Y Z q) _ K) ⊗ₖ M3 D e q).submatrix (e4 W X Y Z e)
        (e3 W X Y Z e) := by
  ext ⟨⟨a', k'⟩, w', ⟨⟨b', l'⟩, x', ⟨⟨c', d'⟩, y', z', ν'⟩, μ'⟩, κ'⟩
    ⟨⟨a, k⟩, w, ⟨⟨h, d⟩, ⟨⟨b, c⟩, x, y, ψ⟩, z, ρ⟩, κ⟩
  simp only [tensorHom_mat, assocHom, assocMat, submatrix_apply, eL, eR, e3, e4,
    Equiv.coe_fn_mk, blockDiagonal'_apply', M3, id_mat]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne d' d with rfl | hd <;>
    rcases eq_or_ne k' k with rfl | hk <;>
    simp [*, kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply'] <;>
    split_ifs <;> simp_all

theorem assocMat_tensor_right :
    assocMat W X (tensorObj D Y Z) e =
      (blockDiagonal' fun q : ι × ι × ι × ι =>
        (1 : Matrix (Leaves W X Y Z q) _ K) ⊗ₖ M5 D e q).submatrix (e4 W X Y Z e)
        (e5 W X Y Z e) := by
  ext ⟨⟨a', k'⟩, w', ⟨⟨b', l'⟩, x', ⟨⟨c', d'⟩, y', z', ν'⟩, μ'⟩, κ'⟩
    ⟨⟨f, l⟩, ⟨⟨a, b⟩, w, x, α⟩, ⟨⟨c, d⟩, y, z, ν⟩, δ⟩
  simp only [assocMat, submatrix_apply, eL, eR, e4, e5, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply]
  unfold M5
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne d' d with rfl | hd <;>
    rcases eq_or_ne l l' with rfl | hl <;>
    (try have := Ne.symm hl) <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all



theorem M3_M2_apply (q : ι × ι × ι × ι) (k : ι) (κ : Fin (D.N q.1 k e)) (l : ι)
    (ν : Fin (D.N q.2.2.1 q.2.2.2 l)) (μ : Fin (D.N q.2.1 l k)) (g h : ι)
    (ψ : Fin (D.N q.2.1 q.2.2.1 h)) (σ : Fin (D.N q.1 h g)) (γ : Fin (D.N g q.2.2.2 e)) :
    (M3 D e q * M2 D e q) ⟨k, κ, ⟨l, ν, μ⟩⟩ ⟨g, ⟨h, ψ, σ⟩, γ⟩ =
      ∑ ρ : Fin (D.N h q.2.2.2 k), D.F q.2.1 q.2.2.1 q.2.2.2 k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩ *
        D.F q.1 h q.2.2.2 e ⟨g, σ, γ⟩ ⟨k, ρ, κ⟩ := by
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, M3,
    blockDiagonal'_apply', kroneckerMap_apply]
  unfold M2
  simp [Matrix.one_apply]


theorem M3_M2_M1_apply (q : ι × ι × ι × ι) (k : ι) (κ : Fin (D.N q.1 k e)) (l : ι)
    (ν : Fin (D.N q.2.2.1 q.2.2.2 l)) (μ : Fin (D.N q.2.1 l k)) (g f : ι)
    (α : Fin (D.N q.1 q.2.1 f)) (β : Fin (D.N f q.2.2.1 g)) (γ : Fin (D.N g q.2.2.2 e)) :
    (M3 D e q * M2 D e q * M1 D e q) ⟨k, κ, ⟨l, ν, μ⟩⟩ ⟨g, ⟨f, α, β⟩, γ⟩ =
      ∑ h, ∑ ψ : Fin (D.N q.2.1 q.2.2.1 h), ∑ σ : Fin (D.N q.1 h g),
        ∑ ρ : Fin (D.N h q.2.2.2 k),
          D.F q.1 q.2.1 q.2.2.1 g ⟨f, α, β⟩ ⟨h, ψ, σ⟩ * D.F q.1 h q.2.2.2 e ⟨g, σ, γ⟩ ⟨k, ρ, κ⟩ *
            D.F q.2.1 q.2.2.1 q.2.2.2 k ⟨h, ψ, ρ⟩ ⟨l, ν, μ⟩ := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, M3_M2_apply, M1, blockDiagonal'_apply',
    kroneckerMap_apply]
  simp only [Matrix.one_apply, Finset.sum_mul]
  simp
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ψ _ =>
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
  ring

theorem M5_M4_apply (q : ι × ι × ι × ι) (k : ι) (κ : Fin (D.N q.1 k e)) (l : ι)
    (ν : Fin (D.N q.2.2.1 q.2.2.2 l)) (μ : Fin (D.N q.2.1 l k)) (g f : ι)
    (α : Fin (D.N q.1 q.2.1 f)) (β : Fin (D.N f q.2.2.1 g)) (γ : Fin (D.N g q.2.2.2 e)) :
    (M5 D e q * M4 D e q) ⟨k, κ, ⟨l, ν, μ⟩⟩ ⟨g, ⟨f, α, β⟩, γ⟩ =
      ∑ δ : Fin (D.N f l e), D.F f q.2.2.1 q.2.2.2 e ⟨g, β, γ⟩ ⟨l, ν, δ⟩ *
        D.F q.1 q.2.1 l e ⟨f, α, δ⟩ ⟨k, μ, κ⟩ := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  unfold M4 M5
  simp [mul_comm (D.F q.1 q.2.1 l e _ _)]

theorem M_pentagon (hD : D.Pentagon) (q : ι × ι × ι × ι) :
    M3 D e q * M2 D e q * M1 D e q = M5 D e q * M4 D e q := by
  ext ⟨k, κ, ⟨l, ν, μ⟩⟩ ⟨g, ⟨f, α, β⟩, γ⟩
  rw [M3_M2_M1_apply, M5_M4_apply, hD]


@[simp] theorem assocHom_mat (X Y Z : D.Cat) (d : ι) : (assocHom X Y Z).mat d = assocMat X Y Z d :=
  rfl

theorem pentagon_assocHom (hD : D.Pentagon) :
    tensorHom (assocHom W X Y) (𝟙 Z) ≫ assocHom W (tensorObj D X Y) Z ≫
        tensorHom (𝟙 W) (assocHom X Y Z) =
      assocHom (tensorObj D W X) Y Z ≫ assocHom W X (tensorObj D Y Z) := by
  ext e : 1
  simp only [comp_mat, assocHom_mat]
  rw [tensorHom_assocHom_id, assocMat_tensor_middle, tensorHom_id_assocHom,
    assocMat_tensor_left, assocMat_tensor_right, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_mul_equiv, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 2
  funext q
  simp only [← mul_kronecker_mul, Matrix.mul_one, M_pentagon _ hD]

end Pentagon


/-! ### The unit object and the unit constraints -/

section Unit

variable (D) in
/-- The unit object: one element at the unit label. -/
def unitObj : D.Cat := ⟨fun c => {_x : PUnit.{u + 1} // c = D.unit}⟩

variable [D.IsMonoidal]

theorem N_unit_left (b c : ι) : D.N D.unit b c = if b = c then 1 else 0 :=
  IsMonoidal.unitNormalized.N_unit_left b c

theorem N_unit_right (a c : ι) : D.N a D.unit c = if a = c then 1 else 0 :=
  IsMonoidal.unitNormalized.N_unit_right a c

theorem eq_of_unit_left {b c : ι} (μ : Fin (D.N D.unit b c)) : b = c := by
  by_contra h
  have h1 := μ.isLt
  have h2 := N_unit_left (D := D) b c
  rw [ite_eq_right h] at h2
  omega

theorem eq_of_unit_right {a c : ι} (μ : Fin (D.N a D.unit c)) : a = c := by
  by_contra h
  have h1 := μ.isLt
  have h2 := N_unit_right (D := D) a c
  rw [ite_eq_right h] at h2
  omega

theorem subsingleton_unit_left (c : ι) : Subsingleton (Fin (D.N D.unit c c)) := by
  rw [N_unit_left, ite_eq_left rfl]
  infer_instance

theorem subsingleton_unit_right (c : ι) : Subsingleton (Fin (D.N c D.unit c)) := by
  rw [N_unit_right, ite_eq_left rfl]
  infer_instance

/-- The unique index of `X_c` in `X_1 ⊗ X_c`. -/
def unitLeftIdx (c : ι) : Fin (D.N D.unit c c) :=
  ⟨0, by rw [N_unit_left, ite_eq_left rfl]; exact one_pos⟩

/-- The unique index of `X_c` in `X_c ⊗ X_1`. -/
def unitRightIdx (c : ι) : Fin (D.N c D.unit c) :=
  ⟨0, by rw [N_unit_right, ite_eq_left rfl]; exact one_pos⟩

variable (X : D.Cat) (c : ι)

/-- The indices of `1 ⊗ X` at `c` are those of `X`. -/
def lEquiv : (tensorObj D (unitObj D) X).V c ≃ X.V c where
  toFun p := eq_of_unit_left (p.2.1.2 ▸ p.2.2.2) ▸ p.2.2.1
  invFun x := ⟨(D.unit, c), ⟨⟨PUnit.unit, rfl⟩, x, unitLeftIdx c⟩⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, ⟨⟨⟩, ha⟩, x, μ⟩
    dsimp only at ha
    subst ha
    obtain rfl := eq_of_unit_left μ
    have := subsingleton_unit_left (D := D) b
    simp [Subsingleton.elim μ (unitLeftIdx b)]
  right_inv x := rfl

/-- The indices of `X ⊗ 1` at `c` are those of `X`. -/
def rEquiv : (tensorObj D X (unitObj D)).V c ≃ X.V c where
  toFun p := eq_of_unit_right (p.2.2.1.2 ▸ p.2.2.2) ▸ p.2.1
  invFun x := ⟨(c, D.unit), ⟨x, ⟨PUnit.unit, rfl⟩, unitRightIdx c⟩⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, x, ⟨⟨⟩, hb⟩, μ⟩
    dsimp only at hb
    subst hb
    obtain rfl := eq_of_unit_right μ
    have := subsingleton_unit_right (D := D) a
    simp [Subsingleton.elim μ (unitRightIdx a)]
  right_inv x := rfl


variable {X c}

@[simp] theorem lEquiv_symm_apply (x : X.V c) :
    (lEquiv X c).symm x = ⟨(D.unit, c), ⟨⟨PUnit.unit, rfl⟩, x, unitLeftIdx c⟩⟩ := rfl

@[simp] theorem rEquiv_symm_apply (x : X.V c) :
    (rEquiv X c).symm x = ⟨(c, D.unit), ⟨x, ⟨PUnit.unit, rfl⟩, unitRightIdx c⟩⟩ := rfl

theorem lEquiv_apply_mk (x : X.V c) (u) (μ : Fin (D.N D.unit c c)) :
    lEquiv X c ⟨(D.unit, c), ⟨u, x, μ⟩⟩ = x := rfl

theorem rEquiv_apply_mk (x : X.V c) (u) (μ : Fin (D.N c D.unit c)) :
    rEquiv X c ⟨(c, D.unit), ⟨x, u, μ⟩⟩ = x := rfl

variable (X) in
/-- The left unit constraint. -/
def leftUnitorHom : tensorObj D (unitObj D) X ⟶ X :=
  (⟨fun c => (1 : Matrix (X.V c) (X.V c) K).submatrix (Equiv.refl _) (lEquiv X c)⟩ : Hom _ _)

variable (X) in
/-- The inverse of the left unit constraint. -/
def leftUnitorInv : X ⟶ tensorObj D (unitObj D) X :=
  (⟨fun c => (1 : Matrix (X.V c) (X.V c) K).submatrix (lEquiv X c) (Equiv.refl _)⟩ : Hom _ _)

variable (X) in
/-- The right unit constraint. -/
def rightUnitorHom : tensorObj D X (unitObj D) ⟶ X :=
  (⟨fun c => (1 : Matrix (X.V c) (X.V c) K).submatrix (Equiv.refl _) (rEquiv X c)⟩ : Hom _ _)

variable (X) in
/-- The inverse of the right unit constraint. -/
def rightUnitorInv : X ⟶ tensorObj D X (unitObj D) :=
  (⟨fun c => (1 : Matrix (X.V c) (X.V c) K).submatrix (rEquiv X c) (Equiv.refl _)⟩ : Hom _ _)

variable (X) in
theorem leftUnitor_hom_inv : leftUnitorHom X ≫ leftUnitorInv X = 𝟙 _ := by
  ext c : 1
  simp only [comp_mat, leftUnitorHom, leftUnitorInv, id_mat]
  rw [submatrix_mul_equiv, Matrix.mul_one]
  let := Cat.dec (tensorObj D (unitObj D) X) c
  exact submatrix_one_equiv _

variable (X) in
theorem leftUnitor_inv_hom : leftUnitorInv X ≫ leftUnitorHom X = 𝟙 _ := by
  ext c : 1
  simp only [comp_mat, leftUnitorHom, leftUnitorInv, id_mat]
  rw [submatrix_mul_equiv, Matrix.mul_one]
  exact submatrix_one_equiv _

variable (X) in
theorem rightUnitor_hom_inv : rightUnitorHom X ≫ rightUnitorInv X = 𝟙 _ := by
  ext c : 1
  simp only [comp_mat, rightUnitorHom, rightUnitorInv, id_mat]
  rw [submatrix_mul_equiv, Matrix.mul_one]
  let := Cat.dec (tensorObj D X (unitObj D)) c
  exact submatrix_one_equiv _

variable (X) in
theorem rightUnitor_inv_hom : rightUnitorInv X ≫ rightUnitorHom X = 𝟙 _ := by
  ext c : 1
  simp only [comp_mat, rightUnitorHom, rightUnitorInv, id_mat]
  rw [submatrix_mul_equiv, Matrix.mul_one]
  exact submatrix_one_equiv _

variable {Y : D.Cat}

theorem tensorHom_unit_left_mat (f : X ⟶ Y) (c : ι) :
    (tensorHom (𝟙 (unitObj D)) f).mat c = (f.mat c).submatrix (lEquiv Y c) (lEquiv X c) := by
  ext ⟨⟨a', b'⟩, ⟨⟨⟩, ha'⟩, y, μ'⟩ ⟨⟨a, b⟩, ⟨⟨⟩, ha⟩, x, μ⟩
  dsimp only at ha ha'
  subst ha ha'
  obtain rfl := eq_of_unit_left μ
  obtain rfl := eq_of_unit_left μ'
  have := subsingleton_unit_left (D := D) b'
  obtain rfl := Subsingleton.elim (α := Fin (D.N D.unit b' b')) μ' μ
  simp [tensorHom_mat, kroneckerMap_apply]
  rfl

theorem tensorHom_unit_right_mat (f : X ⟶ Y) (c : ι) :
    (tensorHom f (𝟙 (unitObj D))).mat c = (f.mat c).submatrix (rEquiv Y c) (rEquiv X c) := by
  ext ⟨⟨a', b'⟩, y, ⟨⟨⟩, hb'⟩, μ'⟩ ⟨⟨a, b⟩, x, ⟨⟨⟩, hb⟩, μ⟩
  dsimp only at hb hb'
  subst hb hb'
  obtain rfl := eq_of_unit_right μ
  obtain rfl := eq_of_unit_right μ'
  have := subsingleton_unit_right (D := D) a'
  obtain rfl := Subsingleton.elim (α := Fin (D.N a' D.unit a')) μ' μ
  simp [tensorHom_mat, kroneckerMap_apply]
  rfl

theorem leftUnitor_naturality (f : X ⟶ Y) :
    tensorHom (𝟙 (unitObj D)) f ≫ leftUnitorHom Y = leftUnitorHom X ≫ f := by
  ext c : 1
  simp only [comp_mat, leftUnitorHom, tensorHom_unit_left_mat]
  rw [submatrix_mul_equiv, Matrix.one_mul, ← submatrix_id_id (f.mat c)]
  erw [submatrix_mul_equiv (e₂ := Equiv.refl _)]
  rw [Matrix.mul_one]
  rfl

theorem rightUnitor_naturality (f : X ⟶ Y) :
    tensorHom f (𝟙 (unitObj D)) ≫ rightUnitorHom Y = rightUnitorHom X ≫ f := by
  ext c : 1
  simp only [comp_mat, rightUnitorHom, tensorHom_unit_right_mat]
  rw [submatrix_mul_equiv, Matrix.one_mul, ← submatrix_id_id (f.mat c)]
  erw [submatrix_mul_equiv (e₂ := Equiv.refl _)]
  rw [Matrix.mul_one]
  rfl


variable (X Y) in
/-- Removing the unit from the indices of `X ⊗ (1 ⊗ Y)`. -/
def tlEquiv (d : ι) : (tensorObj D X (tensorObj D (unitObj D) Y)).V d ≃ (tensorObj D X Y).V d :=
  Equiv.sigmaCongrRight fun p : ι × ι =>
    Equiv.prodCongr (Equiv.refl (X.V p.1)) (Equiv.prodCongr (lEquiv Y p.2) (Equiv.refl _))

variable (X Y) in
/-- Removing the unit from the indices of `(X ⊗ 1) ⊗ Y`. -/
def trEquiv (d : ι) : (tensorObj D (tensorObj D X (unitObj D)) Y).V d ≃ (tensorObj D X Y).V d :=
  Equiv.sigmaCongrRight fun p : ι × ι =>
    Equiv.prodCongr (rEquiv X p.1) (Equiv.prodCongr (Equiv.refl (Y.V p.2)) (Equiv.refl _))

theorem tensorHom_id_leftUnitor_mat (d : ι) :
    (tensorHom (𝟙 X) (leftUnitorHom Y)).mat d =
      (1 : Matrix ((tensorObj D X Y).V d) _ K).submatrix (Equiv.refl _) (tlEquiv X Y d) := by
  ext ⟨⟨a', f'⟩, x', y', ν'⟩ ⟨⟨a, f⟩, x, ⟨⟨o, b⟩, ⟨⟨⟩, ho⟩, y, μ⟩, ν⟩
  dsimp only at ho
  subst ho
  obtain rfl := eq_of_unit_left μ
  simp only [tensorHom_mat, blockDiagonal'_apply', kroneckerMap_apply, leftUnitorHom, id_mat,
    submatrix_apply, tlEquiv,
    Equiv.coe_refl]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne f' b with rfl | hb <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all

theorem tensorHom_rightUnitor_id_mat (d : ι) :
    (tensorHom (rightUnitorHom X) (𝟙 Y)).mat d =
      (1 : Matrix ((tensorObj D X Y).V d) _ K).submatrix (Equiv.refl _) (trEquiv X Y d) := by
  ext ⟨⟨a', c'⟩, x', y', β'⟩ ⟨⟨e, c⟩, ⟨⟨a, o⟩, x, ⟨⟨⟩, ho⟩, α⟩, y, β⟩
  dsimp only at ho
  subst ho
  obtain rfl := eq_of_unit_right α
  simp only [tensorHom_mat, blockDiagonal'_apply', kroneckerMap_apply, rightUnitorHom, id_mat,
    submatrix_apply, trEquiv,
    Equiv.coe_refl]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne c' c with rfl | hc <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all


omit [D.IsMonoidal] in
theorem one_submatrix_mul {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (E : n ≃ m) (M : Matrix n o K) :
    (1 : Matrix m m K).submatrix (Equiv.refl m) E * M = M.submatrix E.symm id := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_eq_single (E.symm i)]
  · rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.refl_apply, Matrix.one_apply_eq, one_mul]
    rfl
  · intro j hj
    have : i ≠ E j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
    simp [this]

theorem triangle_assocHom :
    assocHom X (unitObj D) Y ≫ tensorHom (𝟙 X) (leftUnitorHom Y) =
      tensorHom (rightUnitorHom X) (𝟙 Y) := by
  ext d : 1
  simp only [comp_mat, assocHom_mat, tensorHom_id_leftUnitor_mat, tensorHom_rightUnitor_id_mat,
    one_submatrix_mul]
  ext ⟨⟨a', c'⟩, x', y', β'⟩ ⟨⟨e, c⟩, ⟨⟨a, o⟩, x, ⟨⟨⟩, ho⟩, α⟩, y, β⟩
  dsimp only at ho
  subst ho
  obtain rfl := eq_of_unit_right α
  have hF := IsMonoidal.unitNormalized (D := D)
  have h1 : (tlEquiv X Y d).symm ⟨(a', c'), x', y', β'⟩ =
      ⟨(a', c'), x', ⟨(D.unit, c'), ⟨⟨PUnit.unit, rfl⟩, y', unitLeftIdx c'⟩⟩, β'⟩ := rfl
  have h2 : trEquiv X Y d ⟨(a, c), ⟨(a, D.unit), x, ⟨PUnit.unit, rfl⟩, α⟩, y, β⟩ =
      ⟨(a, c), x, y, β⟩ := rfl
  rw [submatrix_apply, submatrix_apply, h1, h2]
  simp only [assocMat, eL, eR, submatrix_apply, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply, transpose_apply, hF.F_middle]
  clear h1 h2 hF
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne c' c with rfl | hc <;>
    simp [*, Matrix.one_apply] <;>
    split_ifs <;> simp_all [Prod.ext_iff]

end Unit


/-! ### The monoidal structure -/

variable [D.IsMonoidal]

instance : MonoidalCategoryStruct D.Cat where
  tensorObj := tensorObj D
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj D
  associator X Y Z :=
    { hom := assocHom X Y Z
      inv := (⟨fun d => assocInvMat X Y Z d⟩ : Hom _ _)
      hom_inv_id := by ext d : 1; exact assocInvMat_mul_assocMat d
      inv_hom_id := by ext d : 1; exact assocMat_mul_assocInvMat d }
  leftUnitor X := ⟨leftUnitorHom X, leftUnitorInv X, leftUnitor_hom_inv X, leftUnitor_inv_hom X⟩
  rightUnitor X :=
    ⟨rightUnitorHom X, rightUnitorInv X, rightUnitor_hom_inv X, rightUnitor_inv_hom X⟩

/-- Skeletal data satisfying the pentagon equation, with invertible F-matrices and normalized at
the unit, define a monoidal category [TY, Section 2]. -/
instance : MonoidalCategory D.Cat :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp)
    (associator_naturality := fun f₁ f₂ f₃ => by ext d : 1; exact assocMat_naturality d f₁ f₂ f₃)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := fun W X Y Z => pentagon_assocHom W X Y Z IsMonoidal.pentagon)
    (triangle := fun X Y => triangle_assocHom)


instance : MonoidalPreadditive D.Cat where
  whiskerLeft_zero := tensorHom_zero_right _
  zero_whiskerRight := tensorHom_zero_left _
  whiskerLeft_add _ _ := tensorHom_add_right _ _ _
  add_whiskerRight _ _ := tensorHom_add_left _ _ _

instance : MonoidalLinear K D.Cat where
  whiskerLeft_smul X _ _ r f := tensorHom_smul_right r (𝟙 X) f
  smul_whiskerRight r _ _ f X := tensorHom_smul_left r f (𝟙 X)

end Cat

end SkeletalData

end TensorCategory
