/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.CenterRigid
public import Ulthiel.TensorCategory.Fusion
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Half-braidings are determined by their values on simple objects

Let `C` be a preadditive monoidal category, and let `X i` be a family of objects of `C` through
which every object decomposes: for every `Y` there are morphisms `p m : Y ⟶ X (a m)` and
`q m : X (a m) ⟶ Y` with `∑ m, p m ≫ q m = 𝟙 Y`. In a semisimple category every family that
contains a representative of each simple object has this property (`familyDecomp_of_simples`).
Suppose that `X i₀ ≅ 𝟙`.

For an object `Z`, a family of morphisms `γ i : Z ⊗ X i ⟶ X i ⊗ Z` comes from a half-braiding on
`Z` if and only if

* for all `i`, `j`, `k` and `t : X k ⟶ X i ⊗ X j` the hexagon (3.2) of [MT] holds:
  `(Z ◁ t) ≫ α⁻¹ ≫ (γ i ▷ X j) ≫ α ≫ (X i ◁ γ j) = γ k ≫ (t ▷ Z) ≫ α`, and
* `γ i₀` is given by the unitors,

provided every object of `C` has a left dual. The half-braiding is then unique
(`halfBraidingEquiv`). This is [MT, Lemma 3.1], after [Mü03, Lemma 3.3]. It lets the certificate of
`Ulthiel.TensorCategory.CenterCertificate` take half-braidings as computed: by their values on the
simple objects.

The proof. The hexagon with `j = i₀` says that `γ` is natural with respect to morphisms
`X i ⟶ X j` (`naturality_family`). For an object `Y` with a decomposition as above put
`σ Y = ∑ m, (Z ◁ p m) ≫ γ (a m) ≫ (q m ▷ Z)`. Then `(Z ◁ f) ≫ σ Y = γ i ≫ (f ▷ Z)` for every
`f : X i ⟶ Y` (`whiskerLeft_comp_sigma`), and a morphism out of `Z ⊗ Y` is determined by its
composites with all `Z ◁ f` (`ext_whiskerLeft`). These two facts give that `σ` is natural, extends
`γ`, is unital and satisfies the hexagon, the last after decomposing `X i ⊗ X j` once more.
A natural, monoidal and unital family is invertible at every object with a left dual
(`TensorCategory.Center.lax_hom_inv`), so `σ` is a half-braiding. It is unique, since a natural
family is determined by its values on the `X i`.

## Comparison with the literature

[MT, Lemma 3.1] is stated for a fusion category and a set of representatives `X i` of the simple
objects, with `γ(𝟙) = id_Z`, which presupposes that the unitors are identities. We only use that
every object decomposes through the family and has a left dual. [MT, Equation (3.3)] checks the
hexagon on a basis of each `Hom(X k, X i ⊗ X j)`; this suffices by linearity
(`hexagonFamily_of_span`).

[Mü03, Lemma 3.3] works in a strict semisimple monoidal category over an algebraically closed field
and has no unit condition: families satisfying the hexagon correspond to natural families satisfying
the braid relation. Its proof uses that the endomorphisms of a simple object are scalars, which
gives the naturality on the simple objects. We obtain this naturality from the hexagon and the unit
condition instead (`naturality_family`). Invertibility follows from rigidity as in
[Mü03, Lemma 3.2].

## References

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
* [Mü03] M. Müger, *From subfactors to categories and topology II*, J. Pure Appl. Algebra 180
  (2003), 159–219.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {ι : Type*} (X : ι → C)

/-- A decomposition of `Y` through the family `X`: morphisms `p m : Y ⟶ X (a m)` and
`q m : X (a m) ⟶ Y` with `∑ m, p m ≫ q m = 𝟙 Y`. -/
structure FamilyDecomp (Y : C) where
  /-- The number of summands. -/
  n : ℕ
  /-- The index of the `m`-th summand. -/
  a : Fin n → ι
  /-- The projections. -/
  p : ∀ m, Y ⟶ X (a m)
  /-- The inclusions. -/
  q : ∀ m, X (a m) ⟶ Y
  sum_eq : ∑ m, p m ≫ q m = 𝟙 Y

variable {Z : C} (γ : ∀ i, Z ⊗ X i ⟶ X i ⊗ Z)

/-- The hexagon (3.2) of [MT] for a family `γ i : Z ⊗ X i ⟶ X i ⊗ Z`. -/
def HexagonFamily : Prop :=
  ∀ i j k (t : X k ⟶ X i ⊗ X j), Z ◁ t ≫ (α_ Z (X i) (X j)).inv ≫ γ i ▷ X j ≫
    (α_ (X i) Z (X j)).hom ≫ X i ◁ γ j = γ k ≫ t ▷ Z ≫ (α_ (X i) (X j) Z).hom

/-- The value of `γ` at the member `X i₀ ≅ 𝟙` is given by the unitors. -/
def UnitalFamily {i₀ : ι} (e : X i₀ ≅ 𝟙_ C) : Prop :=
  γ i₀ = Z ◁ e.hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ e.inv ▷ Z

variable {X γ}

section Family

variable {i₀ : ι} {e : X i₀ ≅ 𝟙_ C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The hexagon with `X j ≅ 𝟙` gives the naturality of `γ` on the family. -/
@[reassoc]
theorem naturality_family (hhex : HexagonFamily X γ) (hunit : UnitalFamily X γ e) {i j : ι}
    (g : X i ⟶ X j) : Z ◁ g ≫ γ j = γ i ≫ g ▷ Z := by
  have h := hhex j i₀ i (g ≫ (ρ_ (X j)).inv ≫ X j ◁ e.inv)
  rw [hunit] at h
  have key : Z ◁ g ≫ γ j ≫ X j ◁ ((λ_ Z).inv ≫ e.inv ▷ Z) =
      γ i ≫ g ▷ Z ≫ X j ◁ ((λ_ Z).inv ≫ e.inv ▷ Z) := by
    calc _ = Z ◁ (g ≫ (ρ_ (X j)).inv ≫ X j ◁ e.inv) ≫ (α_ Z (X j) (X i₀)).inv ≫ γ j ▷ X i₀ ≫
          (α_ (X j) Z (X i₀)).hom ≫ X j ◁ (Z ◁ e.hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ e.inv ▷ Z) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc (X j) (Z ◁ e.inv),
            MonoidalCategory.whiskerLeft_inv_hom, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, whiskerRight_id]
          monoidal
      _ = _ := h
      _ = _ := by
          simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
          rw [associator_naturality_middle]
          monoidal
  simpa using key =≫ X j ◁ (e.hom ▷ Z ≫ (λ_ Z).hom)

end Family

section Span

variable (R : Type*) [CommRing R] [Linear R C] [MonoidalLinear R C]

/-- Both sides of the hexagon (3.2) are linear in `t`, so it suffices to check it on a spanning set
of each `Hom(X k, X i ⊗ X j)`, as in [MT, Equation (3.3)]. -/
theorem hexagonFamily_of_span (B : ∀ i j l, Set (X l ⟶ X i ⊗ X j))
    (hB : ∀ i j l, Submodule.span R (B i j l) = ⊤)
    (h : ∀ i j l, ∀ t ∈ B i j l, Z ◁ t ≫ (α_ Z (X i) (X j)).inv ≫ γ i ▷ X j ≫
      (α_ (X i) Z (X j)).hom ≫ X i ◁ γ j = γ l ≫ t ▷ Z ≫ (α_ (X i) (X j) Z).hom) :
    HexagonFamily X γ := by
  intro i j l t
  have ht : t ∈ Submodule.span R (B i j l) := by rw [hB]; trivial
  induction ht using Submodule.span_induction with
  | mem t ht => exact h i j l t ht
  | zero => simp
  | add t t' _ _ h₁ h₂ => simp [h₁, h₂]
  | smul c t _ h₁ => simp [h₁]

end Span

section Extension

variable (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y))

include hgen in
/-- A morphism out of `Z ⊗ Y` is determined by its composites with `Z ◁ f` for `f : X i ⟶ Y`. -/
theorem ext_whiskerLeft {Y W : C} {s s' : Z ⊗ Y ⟶ W}
    (h : ∀ i (f : X i ⟶ Y), Z ◁ f ≫ s = Z ◁ f ≫ s') : s = s' := by
  obtain ⟨D⟩ := hgen Y
  have key (s : Z ⊗ Y ⟶ W) : s = ∑ m, Z ◁ D.p m ≫ Z ◁ D.q m ≫ s := by
    conv_lhs => rw [← Category.id_comp s, ← MonoidalCategory.whiskerLeft_id, ← D.sum_eq]
    simp only [whiskerLeft_sum, Preadditive.sum_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [key s, key s']
  simp only [h]

include hgen in
/-- A morphism out of `Z ⊗ (Y ⊗ Y')` is determined by its composites with `Z ◁ (f ⊗ f')` for
`f : X i ⟶ Y` and `f' : X j ⟶ Y'`. -/
theorem ext_whiskerLeft₂ {Y Y' W : C} {s s' : Z ⊗ (Y ⊗ Y') ⟶ W}
    (h : ∀ i j (f : X i ⟶ Y) (f' : X j ⟶ Y'), Z ◁ (f ⊗ₘ f') ≫ s = Z ◁ (f ⊗ₘ f') ≫ s') :
    s = s' := by
  obtain ⟨D⟩ := hgen Y
  obtain ⟨D'⟩ := hgen Y'
  have key (s : Z ⊗ (Y ⊗ Y') ⟶ W) :
      s = ∑ m, ∑ m', Z ◁ (D.p m ⊗ₘ D'.p m') ≫ Z ◁ (D.q m ⊗ₘ D'.q m') ≫ s := by
    conv_lhs => rw [← Category.id_comp s, ← MonoidalCategory.whiskerLeft_id, ← id_tensorHom_id,
      ← D.sum_eq, ← D'.sum_eq]
    simp only [sum_tensor, tensor_sum, whiskerLeft_sum, Preadditive.sum_comp,
      ← tensorHom_comp_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact Finset.sum_comm
  rw [key s, key s']
  simp only [h]

/-- The extension of `γ` to all objects, defined through a chosen decomposition. -/
def sigma (γ : ∀ i, Z ⊗ X i ⟶ X i ⊗ Z) (Y : C) : Z ⊗ Y ⟶ Y ⊗ Z :=
  ∑ m, Z ◁ (hgen Y).some.p m ≫ γ ((hgen Y).some.a m) ≫ (hgen Y).some.q m ▷ Z

variable {i₀ : ι} {e : X i₀ ≅ 𝟙_ C} (hhex : HexagonFamily X γ) (hunit : UnitalFamily X γ e)

include hhex hunit in
@[reassoc]
theorem whiskerLeft_comp_sigma {i : ι} {Y : C} (f : X i ⟶ Y) :
    Z ◁ f ≫ sigma hgen γ Y = γ i ≫ f ▷ Z := by
  set D := (hgen Y).some
  calc Z ◁ f ≫ sigma hgen γ Y = ∑ m, γ i ≫ (f ≫ D.p m ≫ D.q m) ▷ Z := by
        simp only [sigma, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, naturality_family_assoc hhex hunit]
        simp [D]
    _ = γ i ≫ f ▷ Z := by
        simp only [← Preadditive.comp_sum, ← sum_whiskerRight,
          ← Preadditive.comp_sum, D.sum_eq, Category.comp_id]

include hhex hunit in
theorem sigma_family (i : ι) : sigma hgen γ (X i) = γ i :=
  ext_whiskerLeft hgen fun _ f => by
    rw [whiskerLeft_comp_sigma hgen hhex hunit, naturality_family hhex hunit]

include hhex hunit in
theorem sigma_naturality {Y Y' : C} (g : Y ⟶ Y') :
    Z ◁ g ≫ sigma hgen γ Y' = sigma hgen γ Y ≫ g ▷ Z :=
  ext_whiskerLeft hgen fun _ f => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_comp_sigma hgen hhex hunit,
      whiskerLeft_comp_sigma_assoc hgen hhex hunit, comp_whiskerRight]

include hhex hunit in
theorem sigma_unit : sigma hgen γ (𝟙_ C) = (ρ_ Z).hom ≫ (λ_ Z).inv :=
  ext_whiskerLeft hgen fun i f => by
    rw [whiskerLeft_comp_sigma hgen hhex hunit]
    calc γ i ≫ f ▷ Z = γ i ≫ (f ≫ e.inv) ▷ Z ≫ e.hom ▷ Z := by simp [← comp_whiskerRight]
      _ = Z ◁ (f ≫ e.inv) ≫ γ i₀ ≫ e.hom ▷ Z := by
          rw [← naturality_family_assoc hhex hunit]
      _ = _ := by
          rw [hunit]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight,
            Category.comp_id, whiskerLeft_inv_hom_assoc]

include hhex hunit in
/-- Moving `f ⊗ f'` through the right side of the hexagon. -/
@[reassoc]
theorem whiskerLeft_tensorHom_comp_hexagon {i j : ι} {Y Y' : C} (f : X i ⟶ Y) (f' : X j ⟶ Y') :
    Z ◁ (f ⊗ₘ f') ≫ (α_ _ _ _).inv ≫ sigma hgen γ Y ▷ Y' ≫ (α_ _ _ _).hom ≫
      Y ◁ sigma hgen γ Y' = (α_ _ _ _).inv ≫ γ i ▷ X j ≫ (α_ _ _ _).hom ≫ X i ◁ γ j ≫
      (f ⊗ₘ f' ▷ Z) := by
  have h1 := whiskerLeft_comp_sigma hgen hhex hunit f
  have h2 := whiskerLeft_comp_sigma hgen hhex hunit f'
  calc _ = 𝟙 _ ⊗≫ (Z ⊗ X i) ◁ f' ⊗≫ (Z ◁ f ≫ sigma hgen γ Y) ▷ Y' ⊗≫
        Y ◁ sigma hgen γ Y' ⊗≫ 𝟙 _ := by rw [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ ((Z ⊗ X i) ◁ f' ≫ γ i ▷ Y') ⊗≫ (f ▷ (Z ⊗ Y') ≫ Y ◁ sigma hgen γ Y') ⊗≫ 𝟙 _ := by
        rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ γ i ▷ X j ⊗≫ X i ◁ (Z ◁ f' ≫ sigma hgen γ Y') ⊗≫ f ▷ (Y' ⊗ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange f (sigma hgen γ Y')]; monoidal
    _ = _ := by rw [h2, tensorHom_def']; monoidal

include hhex hunit in
theorem sigma_monoidal (Y Y' : C) : sigma hgen γ (Y ⊗ Y') =
    (α_ _ _ _).inv ≫ sigma hgen γ Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ sigma hgen γ Y' ≫
      (α_ _ _ _).inv := by
  refine ext_whiskerLeft₂ hgen fun i j f f' => ext_whiskerLeft hgen fun k t => ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_comp_sigma hgen hhex hunit]
  rw [whiskerLeft_tensorHom_comp_hexagon_assoc hgen hhex hunit]
  calc _ = γ k ≫ t ▷ Z ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ f' ▷ Z) ≫ (α_ _ _ _).inv := by
        simp [tensorHom_def]
    _ = _ := by rw [← reassoc_of% hhex]

variable [∀ U : C, HasLeftDual U]

/-- The half-braiding on `Z` extending `γ`. -/
@[simps]
def halfBraidingOfFamily : HalfBraiding Z where
  β U :=
    { hom := sigma hgen γ U
      inv := Center.laxInv (sigma hgen γ) U
      hom_inv_id := Center.lax_hom_inv _ (sigma_naturality hgen hhex hunit)
        (sigma_monoidal hgen hhex hunit) (sigma_unit hgen hhex hunit) U
      inv_hom_id := Center.lax_inv_hom _ (sigma_naturality hgen hhex hunit)
        (sigma_monoidal hgen hhex hunit) (sigma_unit hgen hhex hunit) U }
  monoidal := sigma_monoidal hgen hhex hunit
  naturality := sigma_naturality hgen hhex hunit

end Extension

section Restriction

variable {i₀ : ι} (e : X i₀ ≅ 𝟙_ C) (b : HalfBraiding Z)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The values of a half-braiding on the family satisfy the hexagon (3.2) of [MT]. -/
theorem hexagonFamily_halfBraiding : HexagonFamily X fun i => (b.β (X i)).hom := by
  intro i j k t
  have h := b.naturality t
  rw [b.monoidal] at h
  simpa using h =≫ (α_ _ _ _).hom

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The value of a half-braiding at `X i₀ ≅ 𝟙` is given by the unitors. -/
theorem unitalFamily_halfBraiding : UnitalFamily X (fun i => (b.β (X i)).hom) e := by
  have h := b.naturality e.hom
  rw [Center.halfBraiding_unit] at h
  simpa [UnitalFamily] using (h =≫ e.inv ▷ Z).symm

/-- A half-braiding is determined by its values on the family. -/
theorem halfBraiding_ext (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y)) {b b' : HalfBraiding Z}
    (h : ∀ i, (b.β (X i)).hom = (b'.β (X i)).hom) : b = b' := by
  have key : ∀ U, b.β U = b'.β U := fun U =>
    Iso.ext (ext_whiskerLeft hgen fun i f => by rw [b.naturality, b'.naturality, h])
  cases b; cases b'
  congr
  exact funext key

end Restriction

variable (X) in
/-- If every object decomposes through the family `X` and has a left dual, and `X i₀ ≅ 𝟙`, then
half-braidings on `Z` correspond to families `γ i : Z ⊗ X i ⟶ X i ⊗ Z` which satisfy the hexagon
(3.2) of [MT] and are unital, by restriction to the family. Generalizes [MT, Lemma 3.1], which
assumes a fusion category and a set of representatives `X i` of the simple objects. -/
def halfBraidingEquiv (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y)) {i₀ : ι} (e : X i₀ ≅ 𝟙_ C)
    [∀ U : C, HasLeftDual U] (Z : C) :
    HalfBraiding Z ≃ {γ : ∀ i, Z ⊗ X i ⟶ X i ⊗ Z // HexagonFamily X γ ∧ UnitalFamily X γ e} where
  toFun b := ⟨fun i => (b.β (X i)).hom, hexagonFamily_halfBraiding b,
    unitalFamily_halfBraiding e b⟩
  invFun γ := halfBraidingOfFamily hgen γ.2.1 γ.2.2
  left_inv b := halfBraiding_ext hgen fun i => by
    simp [sigma_family hgen (hexagonFamily_halfBraiding b) (unitalFamily_halfBraiding e b)]
  right_inv γ := Subtype.ext (funext fun i => by simp [sigma_family hgen γ.2.1 γ.2.2])

theorem halfBraidingEquiv_apply (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y)) {i₀ : ι}
    (e : X i₀ ≅ 𝟙_ C) [∀ U : C, HasLeftDual U] (b : HalfBraiding Z) (i : ι) :
    (halfBraidingEquiv X hgen e Z b).1 i = (b.β (X i)).hom := rfl

section Hom

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

variable (X) in
/-- The morphisms `f : Z ⟶ Z'` that intertwine the families `γ` and `γ'`. -/
def compatSubmodule {Z Z' : C} (γ : ∀ i, Z ⊗ X i ⟶ X i ⊗ Z) (γ' : ∀ i, Z' ⊗ X i ⟶ X i ⊗ Z') :
    Submodule R (Z ⟶ Z') where
  carrier := {f | ∀ i, f ▷ X i ≫ γ' i = γ i ≫ X i ◁ f}
  add_mem' {f g} hf hg i := by simp [hf i, hg i]
  zero_mem' i := by simp
  smul_mem' c f hf i := by simp [hf i]

/-- A morphism of `C` between central objects that commutes with the half-braidings on the family
commutes with them everywhere. -/
theorem comm_of_family (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y)) {Z' : C} (b : HalfBraiding Z)
    (b' : HalfBraiding Z') (f : Z ⟶ Z')
    (h : ∀ i, f ▷ X i ≫ (b'.β (X i)).hom = (b.β (X i)).hom ≫ X i ◁ f) (U : C) :
    f ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ f :=
  ext_whiskerLeft hgen fun i g => by
    rw [whisker_exchange_assoc, b'.naturality, reassoc_of% h, b.naturality_assoc,
      ← whisker_exchange]

/-- The central object given by an object and a half-braiding on it. -/
abbrev centerObj {Z : C} (b : HalfBraiding Z) : CategoryTheory.Center C := ⟨Z, b⟩

/-- Morphisms in the center between objects with half-braidings `b` and `b'` are the morphisms of
`C` that intertwine `b` and `b'` on the family. -/
def centerHomEquiv (hgen : ∀ Y : C, Nonempty (FamilyDecomp X Y)) {Z' : C} (b : HalfBraiding Z)
    (b' : HalfBraiding Z') :
    (centerObj b ⟶ centerObj b') ≃ₗ[R]
      compatSubmodule X R (fun i => (b.β (X i)).hom) (fun i => (b'.β (X i)).hom) where
  toFun φ := ⟨φ.f, fun i => φ.comm (X i)⟩
  invFun f := ⟨f.1, comm_of_family hgen b b' f.1 f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Hom

section Semisimple

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category D] [Abelian D] [IsSemisimple D] {Y : ι → D}

/-- In a semisimple category, every object decomposes through a family that contains a
representative of every simple object. -/
theorem familyDecomp_of_simples (hY : ∀ S : D, Simple S → ∃ i, Nonempty (S ≅ Y i)) (W : D) :
    Nonempty (FamilyDecomp Y W) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct W
  choose a θ using fun m => hY (S m) (hS m)
  exact ⟨{ n := n, a := a
           p := fun m => e.hom ≫ biproduct.π S m ≫ (θ m).some.hom
           q := fun m => (θ m).some.inv ≫ biproduct.ι S m ≫ e.inv
           sum_eq := by
             simp only [Category.assoc, Iso.hom_inv_id_assoc]
             rw [← Preadditive.comp_sum]
             simp only [← Category.assoc, ← Preadditive.sum_comp]
             simp }⟩

end Semisimple

end TensorCategory
