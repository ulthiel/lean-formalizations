/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category of skeletal data

R-matrices satisfying the hexagon equations define a braiding on the category of skeletal data.
The braiding `X ⊗ Y → Y ⊗ X` maps the index `(x, y, μ)` with `x ∈ X_a`, `y ∈ Y_b` and `μ` a basis
vector of `Hom(X_c, X_a ⊗ X_b)` to `∑_ν R^{ab}_c(μ, ν) (y, x, ν)` [Bon07, Eq. (2.54)].

The hexagon axiom is checked as the pentagon axiom: the indices of the six bracketings of `X`, `Y`,
`Z` are brought into a common normal form (labels `a, b, c`, an element of `X_a × Y_b × Z_c`, and a
path), in which the six morphisms are block matrices of F- and R-entries; their products are the two
sides of the hexagon equation.

TensorCategories.jl uses this to certify that computed R-symbols define a braiding
(`SkeletalData.Cat.braided`). The proofs are our own.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Matrix Kronecker

namespace TensorCategory

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace SkeletalData

variable {K : Type w} [Field K] {D : SkeletalData K ι}

namespace Cat

/-! ### The braiding matrices -/

section Braiding

variable (X Y : D.Cat) (c : ι)

/-- The indices of `X ⊗ Y` at `c`, with the elements of `X` and `Y` grouped. -/
def eT : (tensorObj D X Y).V c ≃ Σ p : ι × ι, (X.V p.1 × Y.V p.2) × Fin (D.N p.1 p.2 c) where
  toFun := fun ⟨p, x, y, μ⟩ => ⟨p, (x, y), μ⟩
  invFun := fun ⟨p, (x, y), μ⟩ => ⟨p, x, y, μ⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, (_, _), _⟩ => rfl

/-- The indices of `Y ⊗ X` at `c`, sorted as those of `X ⊗ Y`. -/
def eS : (tensorObj D Y X).V c ≃ Σ p : ι × ι, (X.V p.1 × Y.V p.2) × Fin (D.N p.2 p.1 c) where
  toFun := fun ⟨⟨_, _⟩, y, x, ν⟩ => ⟨(_, _), (x, y), ν⟩
  invFun := fun ⟨⟨a, b⟩, (x, y), ν⟩ => ⟨(b, a), y, x, ν⟩
  left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, (_, _), _⟩ => rfl

variable (R : D.RSymbols)

/-- The matrix of the braiding `X ⊗ Y → Y ⊗ X` at `c` [Bon07, Eq. (2.54)]. -/
def brMat : Matrix ((tensorObj D Y X).V c) ((tensorObj D X Y).V c) K :=
  (blockDiagonal' fun p : ι × ι =>
    (1 : Matrix (X.V p.1 × Y.V p.2) _ K) ⊗ₖ (R p.1 p.2 c)ᵀ).submatrix (eS X Y c) (eT X Y c)

/-- The braiding morphism `X ⊗ Y → Y ⊗ X` of the R-matrices `R`. -/
def brHom : tensorObj D X Y ⟶ tensorObj D Y X := (⟨fun c => brMat X Y c R⟩ : Hom _ _)

@[simp] theorem brHom_mat : (brHom X Y R).mat c = brMat X Y c R := rfl

/-- The braiding matrix of `Y ⊗ X → X ⊗ Y` in the indices of `X ⊗ Y`. -/
theorem brMat_swap : brMat Y X c R =
    (blockDiagonal' fun p : ι × ι =>
      (1 : Matrix (X.V p.1 × Y.V p.2) _ K) ⊗ₖ (R p.2 p.1 c)ᵀ).submatrix (eT X Y c) (eS X Y c) := by
  ext ⟨⟨a', b'⟩, x', y', μ'⟩ ⟨⟨b, a⟩, y, x, ν⟩
  simp only [brMat, submatrix_apply, eS, eT, Equiv.coe_fn_mk]
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      simp [kroneckerMap_apply, Matrix.one_apply, and_comm]
    · simp [blockDiagonal'_apply', hb]
  · simp [blockDiagonal'_apply', ha]

variable {X Y}

/-- The tensor product of morphisms in the grouped indices. -/
theorem tensorHom_mat_eT {X' Y' : D.Cat} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom f g).mat c = (blockDiagonal' fun p : ι × ι =>
      (f.mat p.1 ⊗ₖ g.mat p.2) ⊗ₖ (1 : Matrix (Fin (D.N p.1 p.2 c)) _ K)).submatrix
        (eT X' Y' c) (eT X Y c) := by
  ext ⟨⟨a', b'⟩, x', y', μ'⟩ ⟨⟨a, b⟩, x, y, μ⟩
  simp only [tensorHom_mat, submatrix_apply, eT, Equiv.coe_fn_mk]
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      simp [kroneckerMap_apply, mul_assoc]
    · simp [blockDiagonal'_apply', hb]
  · simp [blockDiagonal'_apply', ha]

/-- The tensor product of morphisms `Y ⊗ X → Y' ⊗ X'` in the indices of `X ⊗ Y`. -/
theorem tensorHom_mat_eS {X' Y' : D.Cat} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom g f).mat c = (blockDiagonal' fun p : ι × ι =>
      (f.mat p.1 ⊗ₖ g.mat p.2) ⊗ₖ (1 : Matrix (Fin (D.N p.2 p.1 c)) _ K)).submatrix
        (eS X' Y' c) (eS X Y c) := by
  ext ⟨⟨b', a'⟩, y', x', μ'⟩ ⟨⟨b, a⟩, y, x, μ⟩
  simp only [tensorHom_mat, submatrix_apply, eS, Equiv.coe_fn_mk]
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      simp [kroneckerMap_apply, mul_assoc, mul_left_comm]
    · simp [blockDiagonal'_apply', hb]
  · simp [blockDiagonal'_apply', ha]

theorem brHom_naturality {X' Y' : D.Cat} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g ≫ brHom X' Y' R = brHom X Y R ≫ tensorHom g f := by
  ext c : 1
  rw [comp_mat, comp_mat, brHom_mat, brHom_mat, brMat, brMat, tensorHom_mat_eT, tensorHom_mat_eS,
    submatrix_mul_equiv, submatrix_mul_equiv, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 2
  funext p
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable (X Y)

theorem brHom_comp_brHom (hR : ∀ a b c, R a b c * D.Rinv R a b c = 1) :
    brHom X Y R ≫ brHom Y X (D.reverseR R) = 𝟙 (tensorObj D X Y) := by
  ext c : 1
  rw [comp_mat, brHom_mat, brHom_mat, brMat_swap, brMat, submatrix_mul_equiv,
    ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul, reverseR, hR, transpose_one,
    one_kronecker_one]
  rw [id_mat]
  refine (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans ?_
  let := Cat.dec (tensorObj D X Y) c
  exact submatrix_one_equiv _

theorem brHom_comp_brHom' (hR : ∀ a b c, D.Rinv R a b c * R a b c = 1) :
    brHom Y X (D.reverseR R) ≫ brHom X Y R = 𝟙 (tensorObj D Y X) := by
  ext c : 1
  rw [comp_mat, brHom_mat, brHom_mat, brMat_swap, brMat, submatrix_mul_equiv,
    ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul, reverseR, hR, transpose_one,
    one_kronecker_one]
  rw [id_mat]
  refine (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans ?_
  let := Cat.dec (tensorObj D Y X) c
  exact submatrix_one_equiv _

end Braiding

/-! ### The hexagon axiom -/

section Hexagon

variable (X Y Z : D.Cat) (d : ι)

/-- The leaves of a threefold tensor product with labels `q = (a, b, c)`. -/
abbrev HLeaves (q : ι × ι × ι) : Type u := X.V q.1 × Y.V q.2.1 × Z.V q.2.2

/-- Rebracketing the indices of `(Y ⊗ Z) ⊗ X`. -/
def h3 : (tensorObj D (tensorObj D Y Z) X).V d ≃
    Σ q : ι × ι × ι, HLeaves X Y Z q × LeftPath D.N q.2.1 q.2.2 q.1 d where
  toFun := fun ⟨⟨e, a⟩, ⟨⟨b, c⟩, y, z, α⟩, x, β⟩ => ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨e, α, β⟩⟩ => ⟨⟨e, a⟩, ⟨⟨b, c⟩, y, z, α⟩, x, β⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

/-- Rebracketing the indices of `Y ⊗ (Z ⊗ X)`. -/
def h4 : (tensorObj D Y (tensorObj D Z X)).V d ≃
    Σ q : ι × ι × ι, HLeaves X Y Z q × RightPath D.N q.2.1 q.2.2 q.1 d where
  toFun := fun ⟨⟨b, f⟩, y, ⟨⟨c, a⟩, z, x, μ⟩, ν⟩ => ⟨(a, b, c), (x, y, z), ⟨f, μ, ν⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨f, μ, ν⟩⟩ => ⟨⟨b, f⟩, y, ⟨⟨c, a⟩, z, x, μ⟩, ν⟩
  left_inv := fun ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

/-- Rebracketing the indices of `(Y ⊗ X) ⊗ Z`. -/
def h5 : (tensorObj D (tensorObj D Y X) Z).V d ≃
    Σ q : ι × ι × ι, HLeaves X Y Z q × LeftPath D.N q.2.1 q.1 q.2.2 d where
  toFun := fun ⟨⟨e, c⟩, ⟨⟨b, a⟩, y, x, α⟩, z, β⟩ => ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨e, α, β⟩⟩ => ⟨⟨e, c⟩, ⟨⟨b, a⟩, y, x, α⟩, z, β⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

/-- Rebracketing the indices of `Y ⊗ (X ⊗ Z)`. -/
def h6 : (tensorObj D Y (tensorObj D X Z)).V d ≃
    Σ q : ι × ι × ι, HLeaves X Y Z q × RightPath D.N q.2.1 q.1 q.2.2 d where
  toFun := fun ⟨⟨b, g⟩, y, ⟨⟨a, c⟩, x, z, μ⟩, γ⟩ => ⟨(a, b, c), (x, y, z), ⟨g, μ, γ⟩⟩
  invFun := fun ⟨⟨a, b, c⟩, (x, y, z), ⟨g, μ, γ⟩⟩ => ⟨⟨b, g⟩, y, ⟨⟨a, c⟩, x, z, μ⟩, γ⟩
  left_inv := fun ⟨⟨_, _⟩, _, ⟨⟨_, _⟩, _, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, (_, _, _), ⟨_, _, _⟩⟩ => rfl

variable (R : D.RSymbols)

/-- The path matrix of `β_{X, Y ⊗ Z}`. -/
def H2 (D : SkeletalData K ι) (R : D.RSymbols) (d : ι) (q : ι × ι × ι) :
    Matrix (LeftPath D.N q.2.1 q.2.2 q.1 d) (RightPath D.N q.1 q.2.1 q.2.2 d) K :=
  blockDiagonal' fun f => (1 : Matrix (Fin (D.N q.2.1 q.2.2 f)) _ K) ⊗ₖ (R q.1 f d)ᵀ

/-- The path matrix of `β_{X, Y} ⊗ 1_Z`. -/
def H4 (D : SkeletalData K ι) (R : D.RSymbols) (d : ι) (q : ι × ι × ι) :
    Matrix (LeftPath D.N q.2.1 q.1 q.2.2 d) (LeftPath D.N q.1 q.2.1 q.2.2 d) K :=
  blockDiagonal' fun e => (R q.1 q.2.1 e)ᵀ ⊗ₖ (1 : Matrix (Fin (D.N e q.2.2 d)) _ K)

/-- The path matrix of `1_Y ⊗ β_{X, Z}`. -/
def H6 (D : SkeletalData K ι) (R : D.RSymbols) (d : ι) (q : ι × ι × ι) :
    Matrix (RightPath D.N q.2.1 q.2.2 q.1 d) (RightPath D.N q.2.1 q.1 q.2.2 d) K :=
  blockDiagonal' fun g => (R q.1 q.2.2 g)ᵀ ⊗ₖ (1 : Matrix (Fin (D.N q.2.1 g d)) _ K)

theorem brMat_tensor_right :
    brMat X (tensorObj D Y Z) d R =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (HLeaves X Y Z q) _ K) ⊗ₖ H2 D R d q).submatrix (h3 X Y Z d)
        (eR X Y Z d) := by
  ext ⟨⟨e', a'⟩, ⟨⟨b', c'⟩, y', z', α'⟩, x', β'⟩ ⟨⟨a, f⟩, x, ⟨⟨b, c⟩, y, z, μ⟩, ν⟩
  simp only [brMat, submatrix_apply, eR, eS, eT, h3, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply, H2]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne e' f with rfl | hf <;>
    simp [*, kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply']
  split_ifs <;> simp_all

theorem assocMat_cyclic :
    assocMat Y Z X d =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (HLeaves X Y Z q) _ K) ⊗ₖ (D.F q.2.1 q.2.2 q.1 d)ᵀ).submatrix (h4 X Y Z d)
        (h3 X Y Z d) := by
  ext ⟨⟨b', f'⟩, y', ⟨⟨c', a'⟩, z', x', μ'⟩, ν'⟩ ⟨⟨e, a⟩, ⟨⟨b, c⟩, y, z, α⟩, x, β⟩
  simp only [assocMat, submatrix_apply, eL, eR, h3, h4, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;>
    simp [*, Matrix.one_apply]
  split_ifs <;> simp_all

theorem tensorHom_brHom_id :
    (tensorHom (brHom X Y R) (𝟙 Z)).mat d =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (HLeaves X Y Z q) _ K) ⊗ₖ H4 D R d q).submatrix (h5 X Y Z d)
        (eL X Y Z d) := by
  ext ⟨⟨e', c'⟩, ⟨⟨b', a'⟩, y', x', α'⟩, z', β'⟩ ⟨⟨e, c⟩, ⟨⟨a, b⟩, x, y, α⟩, z, β⟩
  simp only [tensorHom_mat, brHom_mat, brMat, submatrix_apply, eL, eS, eT, h5, Equiv.coe_fn_mk,
    blockDiagonal'_apply', H4, id_mat]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne e' e with rfl | he <;>
    simp [*, kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply']
  split_ifs <;> simp_all

theorem assocMat_swap :
    assocMat Y X Z d =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (HLeaves X Y Z q) _ K) ⊗ₖ (D.F q.2.1 q.1 q.2.2 d)ᵀ).submatrix (h6 X Y Z d)
        (h5 X Y Z d) := by
  ext ⟨⟨b', g'⟩, y', ⟨⟨a', c'⟩, x', z', μ'⟩, γ'⟩ ⟨⟨e, c⟩, ⟨⟨b, a⟩, y, x, α⟩, z, β⟩
  simp only [assocMat, submatrix_apply, eL, eR, h5, h6, Equiv.coe_fn_mk, blockDiagonal'_apply',
    kroneckerMap_apply]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;>
    simp [*, Matrix.one_apply]
  split_ifs <;> simp_all

theorem tensorHom_id_brHom :
    (tensorHom (𝟙 Y) (brHom X Z R)).mat d =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (HLeaves X Y Z q) _ K) ⊗ₖ H6 D R d q).submatrix (h4 X Y Z d)
        (h6 X Y Z d) := by
  ext ⟨⟨b', f'⟩, y', ⟨⟨c', a'⟩, z', x', μ'⟩, ν'⟩ ⟨⟨b, g⟩, y, ⟨⟨a, c⟩, x, z, μ⟩, γ⟩
  simp only [tensorHom_mat, brHom_mat, brMat, submatrix_apply, eS, eT, h4, h6, Equiv.coe_fn_mk,
    blockDiagonal'_apply', H6, id_mat]
  rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;>
    rcases eq_or_ne c' c with rfl | hc <;> rcases eq_or_ne f' g with rfl | hg <;>
    simp [*, kroneckerMap_apply, Matrix.one_apply, blockDiagonal'_apply']
  split_ifs <;> simp_all

theorem H_hexagon (hR : D.Hexagon R) (q : ι × ι × ι) :
    (D.F q.2.1 q.2.2 q.1 d)ᵀ * H2 D R d q * (D.F q.1 q.2.1 q.2.2 d)ᵀ =
      H6 D R d q * (D.F q.2.1 q.1 q.2.2 d)ᵀ * H4 D R d q := by
  ext ⟨g, ν, γ⟩ ⟨e, α, β⟩
  have h := hR q.2.1 q.2.2 q.1 d e g α β γ ν
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, H2, H4, H6,
    blockDiagonal'_apply', kroneckerMap_apply, transpose_apply, Finset.sum_mul] at h ⊢
  simp [Matrix.one_apply] at h ⊢
  refine (Eq.trans ?_ h.symm).trans ?_
  · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun ψ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun μ _ => ?_
    ring

theorem hexagon_brHom (hR : D.Hexagon R) :
    assocHom X Y Z ≫ brHom X (tensorObj D Y Z) R ≫ assocHom Y Z X =
      tensorHom (brHom X Y R) (𝟙 Z) ≫ assocHom Y X Z ≫ tensorHom (𝟙 Y) (brHom X Z R) := by
  ext d : 1
  simp only [comp_mat, assocHom_mat, brHom_mat]
  rw [assocMat_cyclic X Y Z, brMat_tensor_right X Y Z, tensorHom_id_brHom X Y Z,
    assocMat_swap X Y Z, tensorHom_brHom_id X Y Z, assocMat, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 2
  funext q
  simp only [← mul_kronecker_mul, Matrix.mul_one, H_hexagon _ _ hR]

end Hexagon

/-! ### The braided structure -/

variable [D.IsMonoidal] (R : D.RSymbols)

theorem hexagon_brHom' (hR : D.Hexagon R) (X Y Z : D.Cat) :
    (α_ X Y Z).hom ≫ brHom X (Y ⊗ Z) R ≫ (α_ Y Z X).hom =
      brHom X Y R ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ brHom X Z R :=
  hexagon_brHom X Y Z R hR

/-- The braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` of invertible R-matrices. -/
def brIso (hR : D.RInvertible R) (X Y : D.Cat) : X ⊗ Y ≅ Y ⊗ X where
  hom := brHom X Y R
  inv := brHom Y X (D.reverseR R)
  hom_inv_id := brHom_comp_brHom X Y R (D.R_mul_Rinv hR)
  inv_hom_id := brHom_comp_brHom' X Y R (D.Rinv_mul_R hR)

theorem hexagon_reverse_brIso (hR : D.IsBraiding R) (X Y Z : D.Cat) :
    (α_ X Y Z).inv ≫ (brIso R hR.invertible (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (brIso R hR.invertible Y Z).hom ≫ (α_ X Z Y).inv ≫
        (brIso R hR.invertible X Z).hom ▷ Y := by
  have h := hexagon_brHom' (D.reverseR R) hR.hexagon_reverse Z X Y
  have e : ∀ A B : D.Cat, brHom B A (D.reverseR R) = (brIso R hR.invertible A B).inv :=
    fun _ _ => rfl
  rw [e, e, e] at h
  have h' := IsIso.inv_eq_inv.mpr h
  simp only [IsIso.inv_comp, IsIso.Iso.inv_hom, IsIso.Iso.inv_inv, inv_whiskerRight,
    inv_whiskerLeft, Category.assoc] at h'
  exact h'

/-- R-matrices satisfying the hexagon equations define a braiding on the category of skeletal
data [Bon07, Section 2.3]. -/
@[instance_reducible]
def braided (hR : D.IsBraiding R) : BraidedCategory D.Cat where
  braiding := brIso R hR.invertible
  braiding_naturality_right X _ _ g := brHom_naturality R (𝟙 X) g
  braiding_naturality_left f Z := brHom_naturality R f (𝟙 Z)
  hexagon_forward X Y Z := hexagon_brHom' R hR.hexagon X Y Z
  hexagon_reverse := hexagon_reverse_brIso R hR

end Cat

end SkeletalData

end TensorCategory
