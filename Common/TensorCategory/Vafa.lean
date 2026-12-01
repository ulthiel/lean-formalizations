module

public import Common.TensorCategory.Fusion
public import Common.TensorCategory.Ribbon
public import Common.TensorCategory.Duals
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith

/-!
# Vafa's theorem

The twists of a ribbon fusion category are roots of unity, see `vafa`. This is [EGNO, Corollary 8.18.2(i)],
except that we do not bound the order.

## Comparison with the literature

* EGNO assumes that the ground field is algebraically closed of characteristic zero. We only assume that the
  category is split. The characteristic of the ground field is arbitrary and the unit need not be simple.
* EGNO deduces the theorem from [EGNO, Theorem 8.18.1] by summing over all simple objects, weighted with their
  dimensions. Instead, we only use this formula on `Hom(X, X ⊗ X* ⊗ X)`, for a simple object `X` for which the
  absolute value of the logarithm of the twist is maximal.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TensorCategory

set_option linter.unusedSectionVars false

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An element of infinite order of a commutative group is detected by a homomorphism to the rational numbers. -/
theorem exists_hom_rat {A : Type*} [CommGroup A] {a : A} (ha : ¬IsOfFinOrder a) :
    ∃ φ : A →* Multiplicative ℚ, φ a ≠ 1 := by
  let B := Additive A
  let b : B := Additive.ofMul a
  have hinj : Function.Injective (zmultiplesHom B b) := by
    intro m n h
    have h' : a ^ m = a ^ n := h
    exact injective_zpow_iff_not_isOfFinOrder.mpr ha h'
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hinj (Int.castAddHom ℚ)
  refine ⟨AddMonoidHom.toMultiplicativeRight g, fun h => ?_⟩
  have h1 : g b = 1 := by
    have := DFunLike.congr_fun hg (1 : ℤ)
    simpa [zmultiplesHom_apply] using this
  have h2 : g b = 0 := h
  exact one_ne_zero (h1.symm.trans h2)

/-- A product of `N` numbers which are bounded by `M`. -/
theorem abs_log_le {A : Type*} [CommGroup A] (φ : A →* Multiplicative ℚ) {M : ℚ} {n : ℕ} (t : Fin n → A)
    (m : Fin n → ℕ) (h : ∀ i, |Multiplicative.toAdd (φ (t i))| ≤ M) :
    |Multiplicative.toAdd (φ (∏ i, t i ^ m i))| ≤ (∑ i, m i : ℕ) * M := by
  rw [map_prod, toAdd_prod]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_pow, toAdd_pow, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

section Determinant

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- The determinant of an endomorphism of `P` on the space `R ⟶ P`. -/
def homDet (R : C) {P : C} (h : P ⟶ P) : k := LinearMap.det (Linear.rightComp k R h)

variable (R : C) {P Q : C}

theorem homDet_comp (g h : P ⟶ P) : homDet k R (g ≫ h) = homDet k R g * homDet k R h := by
  have : Linear.rightComp k R (g ≫ h) = Linear.rightComp k R h ∘ₗ Linear.rightComp k R g := by
    ext f; simp
  rw [homDet, this, LinearMap.det_comp, mul_comm]; rfl

/-- Composition with an isomorphism. -/
def homCongrRight (e : P ≅ Q) : (R ⟶ P) ≃ₗ[k] (R ⟶ Q) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  map_add' f g := by simp
  map_smul' c f := by simp
  left_inv f := by simp
  right_inv f := by simp

theorem homDet_conj (e : P ≅ Q) (h : Q ⟶ Q) : homDet k R (e.hom ≫ h ≫ e.inv) = homDet k R h := by
  rw [homDet, homDet, ← LinearMap.det_conj (Linear.rightComp k R (e.hom ≫ h ≫ e.inv))
    (homCongrRight k R e)]
  congr 1
  ext f
  simp [homCongrRight]

theorem homDet_smul (t : k) (h : P ⟶ P) :
    homDet k R (t • h) = t ^ Module.finrank k (R ⟶ P) * homDet k R h := by
  have : Linear.rightComp k R (t • h) = t • Linear.rightComp k R h := by ext f; simp
  rw [homDet, this, LinearMap.det_smul]; rfl

theorem homDet_id : homDet k R (𝟙 P) = 1 := by
  have : Linear.rightComp k R (𝟙 P) = LinearMap.id := by ext f; simp
  rw [homDet, this, LinearMap.det_id]

/-- The morphisms to a biproduct. -/
def homBiproduct {n : ℕ} (S : Fin n → C) : (R ⟶ ⨁ S) ≃ₗ[k] (∀ i, R ⟶ S i) where
  toFun f i := f ≫ biproduct.π S i
  invFun f := biproduct.lift f
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp
  left_inv f := by apply biproduct.hom_ext; simp
  right_inv f := by ext i; simp

/-- The determinant of an endomorphism which acts by scalars on the summands of a direct sum, and the dimension of
the space. -/
theorem homDet_biproduct [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {n : ℕ} (S : Fin n → C) (t : Fin n → k)
    (h : ⨁ S ⟶ ⨁ S) (hh : ∀ i, h ≫ biproduct.π S i = t i • biproduct.π S i) :
    homDet k R h = ∏ i, t i ^ Module.finrank k (R ⟶ S i) := by
  rw [homDet, ← LinearMap.det_conj (Linear.rightComp k R h) (homBiproduct k R S)]
  let g := (homBiproduct k R S : (R ⟶ ⨁ S) →ₗ[k] (∀ i, R ⟶ S i)) ∘ₗ Linear.rightComp k R h ∘ₗ
    ((homBiproduct k R S).symm : (∀ i, R ⟶ S i) →ₗ[k] (R ⟶ ⨁ S))
  have hg : ∀ f i, g f i = t i • f i := by
    intro f i
    change (biproduct.lift f ≫ h) ≫ biproduct.π S i = _
    rw [Category.assoc, hh, Linear.comp_smul, biproduct.lift_π]
  let b := Pi.basis fun i => Module.finBasis k (R ⟶ S i)
  change LinearMap.det g = _
  have hM : LinearMap.toMatrix b b g = Matrix.diagonal fun x => t x.1 := by
    ext x y
    have hy : g (b y) = t y.1 • b y := by
      funext i
      rw [hg, Pi.smul_apply]
      by_cases hi : i = y.1
      · rw [hi]
      · have : b y i = 0 := by
          simp only [b, Pi.basis_apply]
          exact Pi.single_eq_of_ne hi _
        rw [this, smul_zero, smul_zero]
    rw [LinearMap.toMatrix_apply, hy, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Finsupp.single_apply, Ne.symm hxy]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal, Fintype.prod_sigma]
  simp

theorem finrank_biproduct [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {n : ℕ} (S : Fin n → C) :
    Module.finrank k (R ⟶ ⨁ S) = ∑ i, Module.finrank k (R ⟶ S i) := by
  rw [(homBiproduct k R S).finrank_eq, Module.finrank_pi_fintype]

end Determinant

section Twist

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [TwistStructure C]

/-- The twist of `X` is the scalar `t`. -/
def HasTwist (X : C) (t : k) : Prop := (twist X).hom = t • 𝟙 X

variable {k}

theorem HasTwist.of_iso {X Y : C} (e : X ≅ Y) {t : k} (h : HasTwist k X t) : HasTwist k Y t := by
  have := twist_naturality e.inv
  rw [h] at this
  have h2 : (twist Y).hom = (twist Y).hom ≫ e.inv ≫ e.hom := by simp
  rw [HasTwist, h2, ← Category.assoc, ← this]
  simp

theorem exists_hasTwist [IsSplit k C] (X : C) [Simple X] : ∃ t : kˣ, HasTwist k X (t : k) := by
  obtain ⟨t, ht⟩ := (IsSplit.isScalar (k := k) X).2 (twist X).hom
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : (twist X).hom = 0 := by rw [← ht]; simp
    have h0 : 𝟙 X = 0 := by rw [← (twist X).hom_inv_id, this, zero_comp]
    exact id_ne_zero X h0
  exact ⟨Units.mk0 t ht0, ht.symm⟩

theorem HasTwist.unique {X : C} [Simple X] {s t : k} (hs : HasTwist k X s) (ht : HasTwist k X t) : s = t := by
  have h : (s - t) • 𝟙 X = 0 := by rw [sub_smul, sub_eq_zero]; exact hs.symm.trans ht
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (id_ne_zero X))

variable (k)

/-- If `F` is a linear functor, then the determinant of `F(θ_Y)` on `Hom(R, F(Y))` is a product of twists of simple
objects. The number of factors is the dimension of the space. -/
theorem homDet_twist [IsSemisimple C] [IsSplit k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (F : C ⥤ C) [F.Additive] [F.Linear k] (R Y : C) :
    ∃ (n : ℕ) (S : Fin n → C) (t : Fin n → kˣ) (m : Fin n → ℕ), (∀ i, Simple (S i)) ∧
      (∀ i, HasTwist k (S i) (t i : k)) ∧ ∑ i, m i = Module.finrank k (R ⟶ F.obj Y) ∧
      homDet k R (F.map (twist Y).hom) = ((∏ i, t i ^ m i : kˣ) : k) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct Y
  choose t ht using fun i => (have := hS i; exists_hasTwist (k := k) (S i))
  let e' : F.obj Y ≅ ⨁ fun i => F.obj (S i) := F.mapIso e ≪≫ F.mapBiproduct S
  refine ⟨n, S, t, fun i => Module.finrank k (R ⟶ F.obj (S i)), hS, ht, ?_, ?_⟩
  · rw [(homCongrRight k R e').finrank_eq, finrank_biproduct]
  · have h1 : F.map (twist Y).hom = e'.hom ≫ (e'.inv ≫ F.map (twist Y).hom ≫ e'.hom) ≫ e'.inv := by simp
    rw [h1, homDet_conj, homDet_biproduct k R _ (fun i => (t i : k))]
    · simp
    · intro i
      have h2 : e'.hom ≫ biproduct.π (fun i => F.obj (S i)) i = F.map (e.hom ≫ biproduct.π S i) := by
        simp only [e', Iso.trans_hom, Functor.mapIso_hom, Functor.mapBiproduct_hom, Category.assoc, F.map_comp]
        congr 1
        exact biproduct.lift_π _ _
      rw [← cancel_epi e'.hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [h2, ← F.map_comp, ← twist_naturality, ht i, Linear.comp_smul, Category.comp_id, F.map_smul,
        Linear.comp_smul, h2]

theorem twist_whisker (X Y : C) {a b : k} (ha : HasTwist k X a) (hb : HasTwist k Y b) :
    (twist (X ⊗ Y)).hom = (a * b) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  rw [twist_tensor, ha, hb, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  simp [smul_smul, mul_comm]

/-- The double braiding of `A ⊗ B` with `D`. -/
theorem double_braiding (A B D : C) : (β_ (A ⊗ B) D).hom ≫ (β_ D (A ⊗ B)).hom =
    ((α_ A B D).hom ≫ A ◁ (β_ B D).hom ≫ (α_ A D B).inv) ≫ ((β_ A D).hom ≫ (β_ D A).hom) ▷ B ≫
      (α_ A D B).hom ≫ A ◁ (β_ D B).hom ≫ (α_ A B D).inv := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp

variable (R A B D : C)

/-- The determinant of the double braiding of `A ⊗ B` with `D`. -/
theorem homDet_double_braiding : homDet k R ((β_ (A ⊗ B) D).hom ≫ (β_ D (A ⊗ B)).hom) =
    homDet k R (((β_ A D).hom ≫ (β_ D A).hom) ▷ B) * homDet k R (A ◁ ((β_ B D).hom ≫ (β_ D B).hom)) := by
  let e : (A ⊗ B) ⊗ D ≅ (A ⊗ D) ⊗ B :=
    α_ A B D ≪≫ whiskerLeftIso A (β_ B D) ≪≫ (α_ A D B).symm
  have h : (β_ (A ⊗ B) D).hom ≫ (β_ D (A ⊗ B)).hom =
      (e.hom ≫ (((β_ A D).hom ≫ (β_ D A).hom) ▷ B) ≫ e.inv) ≫
        ((α_ A B D).hom ≫ A ◁ ((β_ B D).hom ≫ (β_ D B).hom) ≫ (α_ A B D).inv) := by
    rw [double_braiding]
    simp [e]
  rw [h, homDet_comp, homDet_conj, homDet_conj k R (α_ A B D)]

/-- The formula of Anderson–Moore–Vafa, before it is expressed in terms of simple objects. -/
theorem anderson_moore_vafa [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {r a b d : kˣ}
    (hr : HasTwist k R (r : k)) (ha : HasTwist k A (a : k))
    (hb : HasTwist k B (b : k)) (hd : HasTwist k D (d : k)) :
    ((r * a * b * d : kˣ) : k) ^ Module.finrank k (R ⟶ (A ⊗ B) ⊗ D) =
      homDet k R ((tensorRight B).map (twist (A ⊗ D)).hom) * homDet k R ((tensorLeft A).map (twist (B ⊗ D)).hom) *
        homDet k R ((tensorRight D).map (twist (A ⊗ B)).hom) := by
  let N := Module.finrank k (R ⟶ (A ⊗ B) ⊗ D)
  have e1 : Module.finrank k (R ⟶ (A ⊗ D) ⊗ B) = N :=
    (homCongrRight k R (α_ A B D ≪≫ whiskerLeftIso A (β_ B D) ≪≫ (α_ A D B).symm)).finrank_eq.symm
  have e2 : Module.finrank k (R ⟶ A ⊗ (B ⊗ D)) = N := (homCongrRight k R (α_ A B D)).finrank_eq.symm
  have h1 : homDet k R ((tensorRight B).map (twist (A ⊗ D)).hom) =
      ((a : k) * d) ^ N * homDet k R (((β_ A D).hom ≫ (β_ D A).hom) ▷ B) := by
    rw [twist_whisker k A D ha hd, show (tensorRight B).map _ = _ ▷ B from rfl, MonoidalLinear.smul_whiskerRight, homDet_smul]
    exact congrArg (fun m => _ ^ m * _) e1
  have h2 : homDet k R ((tensorLeft A).map (twist (B ⊗ D)).hom) =
      ((b : k) * d) ^ N * homDet k R (A ◁ ((β_ B D).hom ≫ (β_ D B).hom)) := by
    rw [twist_whisker k B D hb hd, show (tensorLeft A).map _ = A ◁ _ from rfl, MonoidalLinear.whiskerLeft_smul, homDet_smul]
    exact congrArg (fun m => _ ^ m * _) e2
  have h3 : homDet k R (twist ((A ⊗ B) ⊗ D)).hom = (r : k) ^ N := by
    have : Linear.rightComp k R (twist ((A ⊗ B) ⊗ D)).hom = (r : k) • LinearMap.id := by
      ext f
      change f ≫ _ = (r : k) • f
      rw [twist_naturality, hr]
      simp
    rw [homDet, this, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have h4 : (twist ((A ⊗ B) ⊗ D)).hom = ((β_ (A ⊗ B) D).hom ≫ (β_ D (A ⊗ B)).hom) ≫
      ((d : k) • ((tensorRight D).map (twist (A ⊗ B)).hom)) := by
    rw [twist_tensor, hd, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    simp
  rw [h4, homDet_comp, homDet_smul, homDet_double_braiding] at h3
  have hd0 : (d : k) ^ N ≠ 0 := pow_ne_zero _ d.ne_zero
  apply mul_right_cancel₀ hd0
  rw [h1, h2]
  calc _ = (r : k) ^ N * ((a : k) ^ N * (b : k) ^ N * (d : k) ^ N * (d : k) ^ N) := by
        push_cast
        change ((r : k) * a * b * d) ^ N * (d : k) ^ N = _
        ring
    _ = _ := by rw [← h3]; ring

end Twist

section Vafa

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]

theorem rightAdjointMate_smul (X : C) (t : k) : ((t • 𝟙 X : X ⟶ X))ᘁ = t • 𝟙 Xᘁ := by
  have h : ((t • 𝟙 X : X ⟶ X))ᘁ = t • (𝟙 X)ᘁ := by
    simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
  rw [h, rightAdjointMate_id]

omit [Linear k C] [MonoidalLinear k C] [BraidedCategory C] [MonoidalPreadditive C] in
/-- `X` occurs in `(X ⊗ X*) ⊗ X`. -/
theorem coev_whiskerRight_ne_zero [MonoidalPreadditive C] (X : C) [Simple X] :
    (λ_ X).inv ≫ coev X ▷ X ≠ 0 := by
  intro h
  have h2 : ((λ_ X).inv ≫ coev X ▷ X) ≫ (α_ X (leftDual X) X).hom ≫ X ◁ ev X ≫ (ρ_ X).hom = 𝟙 X := by
    have := coev_ev X
    calc _ = (λ_ X).inv ≫ (coev X ▷ X ≫ (α_ X (leftDual X) X).hom ≫ X ◁ ev X) ≫ (ρ_ X).hom := by simp
      _ = _ := by rw [this]; simp
  rw [h, zero_comp] at h2
  exact id_ne_zero X h2.symm

variable [RibbonStructure C] [IsMultifusion k C]

include k

/-- The twist of a simple object is a root of unity. -/
theorem isOfFinOrder_twist (X : C) [Simple X] {t : kˣ} (ht : HasTwist k X (t : k)) : IsOfFinOrder t := by
  classical
  by_contra hinf
  obtain ⟨φ, hφ⟩ := exists_hom_rat hinf
  let x : kˣ → ℚ := fun s => Multiplicative.toAdd (φ s)
  have hxmul : ∀ s s', x (s * s') = x s + x s' := fun s s' => by simp [x]
  -- the logarithms of the twists of the simple objects
  let V : Set ℚ := {q | ∃ (Y : C) (_ : Simple Y) (s : kˣ), HasTwist k Y (s : k) ∧ q = |x s|}
  have hV : V.Finite := by
    obtain ⟨n, S, hS⟩ := HasFinitelyManySimples.exists_simples (C := C)
    let f : Fin n → ℚ := fun i =>
      if h : ∃ s : kˣ, Simple (S i) ∧ HasTwist k (S i) (s : k) then |x h.choose| else 0
    refine (Set.finite_range f).subset ?_
    rintro q ⟨Y, hY, s, hs, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hS Y hY
    have hi : Simple (S i) := Simple.of_iso e.symm
    have h : ∃ s : kˣ, Simple (S i) ∧ HasTwist k (S i) (s : k) := ⟨s, hi, hs.of_iso e⟩
    refine ⟨i, ?_⟩
    simp only [f, dite_eq_left h]
    congr 2
    exact Units.ext (h.choose_spec.2.unique (hs.of_iso e))
  have hne : V.Nonempty := ⟨|x t|, X, inferInstance, t, ht, rfl⟩
  obtain ⟨M, hMV, hM⟩ := Set.exists_max_image V id hV hne
  obtain ⟨Y, hY, s, hs, rfl⟩ := hMV
  have hbound : ∀ (Z : C) [Simple Z] (q : kˣ), HasTwist k Z (q : k) → |x q| ≤ |x s| :=
    fun Z hZ q hq => hM _ ⟨Z, hZ, q, hq, rfl⟩
  have hs' : HasTwist k (leftDual Y) (s : k) := by
    have := twist_dual Y
    rw [hs, rightAdjointMate_smul] at this
    exact this.symm
  let N := Module.finrank k (Y ⟶ (Y ⊗ leftDual Y) ⊗ Y)
  have hN : 0 < N := by
    have : Nontrivial (Y ⟶ (Y ⊗ leftDual Y) ⊗ Y) := ⟨_, _, coev_whiskerRight_ne_zero Y⟩
    exact Module.finrank_pos
  have hprod : ∀ (F : C ⥤ C) [F.Additive] [F.Linear k] (Z : C), Module.finrank k (Y ⟶ F.obj Z) = N →
      ∃ u : kˣ, homDet k Y (F.map (twist Z).hom) = (u : k) ∧ |x u| ≤ N * |x s| := by
    intro F _ _ Z hF
    obtain ⟨n, S, t, m, hS, ht, hm, hdet⟩ := homDet_twist k F Y Z
    refine ⟨_, hdet, ?_⟩
    rw [← hF, ← hm]
    exact abs_log_le φ t m fun i => (have := hS i; hbound (S i) (t i) (ht i))
  obtain ⟨u1, h1, b1⟩ := hprod (tensorRight (leftDual Y)) (Y ⊗ Y)
    (homCongrRight k Y (α_ Y (leftDual Y) Y ≪≫ whiskerLeftIso Y (β_ (leftDual Y) Y) ≪≫
      (α_ Y Y (leftDual Y)).symm)).finrank_eq.symm
  obtain ⟨u2, h2, b2⟩ := hprod (tensorLeft Y) (leftDual Y ⊗ Y)
    (homCongrRight k Y (α_ Y (leftDual Y) Y)).finrank_eq.symm
  obtain ⟨u3, h3, b3⟩ := hprod (tensorRight Y) (Y ⊗ leftDual Y) rfl
  have h := anderson_moore_vafa k Y Y (leftDual Y) Y hs hs hs' hs
  rw [h1, h2, h3] at h
  have h' : (s * s * s * s) ^ N = u1 * u2 * u3 := Units.ext (by push_cast; push_cast at h; exact h)
  have h4 : (N : ℚ) * (4 * x s) = x u1 + x u2 + x u3 := by
    have := congrArg x h'
    simp only [x, map_pow, map_mul, toAdd_pow, toAdd_mul, nsmul_eq_mul] at this
    simp only [x]
    linarith
  have h5 : (N : ℚ) * (4 * |x s|) ≤ 3 * (N * |x s|) := by
    calc (N : ℚ) * (4 * |x s|) = |(N : ℚ) * (4 * x s)| := by
          rw [abs_mul, abs_mul, Nat.abs_cast]; norm_num
      _ = |x u1 + x u2 + x u3| := by rw [h4]
      _ ≤ |x u1| + |x u2| + |x u3| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by linarith
  have hNpos : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have h6 : |x s| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hNpos hcon
    linarith
  have h7 : |x t| ≤ 0 := (hbound X t ht).trans h6
  exact hφ (by simpa [x] using abs_nonpos_iff.mp h7)

/-- **Vafa's theorem.** The twists of the simple objects are roots of unity, of bounded order. -/
theorem vafa : ∃ N : ℕ, 0 < N ∧ ∀ (X : C) [Simple X] (t : k), HasTwist k X t → t ^ N = 1 := by
  classical
  obtain ⟨n, S, hS⟩ := HasFinitelyManySimples.exists_simples (C := C)
  have h : ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ (_ : Simple (S i)) (t : k), HasTwist k (S i) t → t ^ N = 1 := by
    intro i
    by_cases hi : Simple (S i)
    · obtain ⟨t, ht⟩ := exists_hasTwist (k := k) (S i)
      obtain ⟨N, hN, h1⟩ := (isOfFinOrder_iff_pow_eq_one).mp (isOfFinOrder_twist k (S i) ht)
      refine ⟨N, hN, fun _ s hs => ?_⟩
      rw [hs.unique ht, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose N hN hN1 using h
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun X _ t ht => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hS X inferInstance
  have hi : Simple (S i) := Simple.of_iso e.symm
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  rw [hm, pow_mul, hN1 i hi t (ht.of_iso e), one_pow]

/-- The twists of all objects are of finite order. -/
theorem exists_twist_pow : ∃ N : ℕ, 0 < N ∧ ∀ X : C, (End.of (twist X).hom) ^ N = 1 := by
  obtain ⟨N, hN, h⟩ := vafa k (C := C)
  refine ⟨N, hN, fun X => ?_⟩
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  choose t ht using fun i => (have := hS i; exists_hasTwist (k := k) (S i))
  have key : ∀ (m : ℕ) (i : Fin n), ((End.of (twist X).hom) ^ m).asHom ≫ e.hom ≫ biproduct.π S i =
      ((t i : k) ^ m) • (e.hom ≫ biproduct.π S i) := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, End.mul_asHom, Category.assoc, ih, Linear.comp_smul]
      change _ • ((twist X).hom ≫ e.hom ≫ biproduct.π S i) = _
      rw [← twist_naturality, ht i, Linear.comp_smul, Category.comp_id, smul_smul, pow_succ]
  ext
  rw [← cancel_mono e.hom]
  apply biproduct.hom_ext
  intro i
  have := hS i
  rw [Category.assoc, key, h (S i) _ (ht i)]
  simp

/-- The braiding of a simple object with itself is of finite order. -/
theorem exists_braiding_pow (X : C) [Simple X] : ∃ N : ℕ, 0 < N ∧ (End.of (β_ X X).hom) ^ N = 1 := by
  obtain ⟨N, hN, h⟩ := exists_twist_pow k (C := C)
  obtain ⟨M, hM, h'⟩ := vafa k (C := C)
  obtain ⟨t, ht⟩ := exists_hasTwist (k := k) X
  have h1 := twist_whisker k X X ht ht
  have h2 : (β_ X X).hom ≫ (β_ X X).hom = ((t : k) * t)⁻¹ • (twist (X ⊗ X)).hom := by
    rw [h1, smul_smul, inv_mul_cancel₀ (mul_ne_zero t.ne_zero t.ne_zero), one_smul]
  have key : ∀ m : ℕ, (((End.of (β_ X X).hom) ^ 2) ^ m).asHom =
      (((t : k) * t)⁻¹) ^ m • ((End.of (twist (X ⊗ X)).hom) ^ m).asHom := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, End.mul_asHom, ih, pow_succ (End.of (twist (X ⊗ X)).hom), End.mul_asHom, pow_two,
        End.mul_asHom]
      change ((β_ X X).hom ≫ (β_ X X).hom) ≫ _ = _
      rw [h2, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ, mul_comm]
  refine ⟨2 * (N * M), by positivity, ?_⟩
  ext
  rw [pow_mul, key, pow_mul (End.of (twist (X ⊗ X)).hom), h, one_pow, inv_pow, mul_pow]
  have h3 : (t : k) ^ (N * M) = 1 := by rw [mul_comm, pow_mul, h' X _ ht, one_pow]
  rw [h3]
  simp

end Vafa

end TensorCategory
