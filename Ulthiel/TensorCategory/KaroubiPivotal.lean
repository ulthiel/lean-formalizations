module

public import Ulthiel.TensorCategory.KaroubiMonoidal
public import Ulthiel.TensorCategory.Pivotal

/-!
# The pivotal structure on the Karoubi envelope

Let `C` be a rigid monoidal category. The right dual of `(X, p)` in `Karoubi C` is `(X*, p*)`
(`Ulthiel.TensorCategory.KaroubiMonoidal`). Mates in `Karoubi C` are computed in `C`: the mate
of `f : (X, p) ⟶ (Y, q)` is `f*` (`rightAdjointMate_f`), and the monoidal structure of the double
dual functor is that of `C` followed by the idempotent (`doubleDualTensorHom_f`). Hence a pivotal
structure `a` on `C` gives the pivotal structure `a_(X, p) = p ≫ a_X` on `Karoubi C`.

The computation of mates uses only the evaluations: an exact pairing `(A, A')` of `Karoubi C` is
*given by* an exact pairing of `A.X` and `A'.X` in `C` if its evaluation is `A'.X ◁ A.p ≫ ε` and
the idempotents are mates of each other (`IsPairingOf`). The chosen right duals and tensor
products of such pairings have this property.

## Main results

* `TensorCategory.KaroubiMonoidal.pairingMate_f`: mates with respect to pairings given by pairings
  of `C` are computed in `C`.
* the instance `PivotalCategory (Karoubi C)`, with `pivot_hom_f`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Idempotents

universe v u

namespace TensorCategory

/-- The evaluation of a tensor product of exact pairings, with the coherence isomorphisms written
out. -/
theorem evaluation_tensor_explicit {D : Type*} [Category D] [MonoidalCategory D]
    {X₁ X₂ Y₁ Y₂ : D} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [evaluation_tensor]; monoidal

end TensorCategory

namespace TensorCategory.KaroubiMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of `Karoubi C` is given by an exact pairing of the underlying objects in `C`. -/
def IsPairingOf (A A' : Karoubi C) [ExactPairing A A'] (E : ExactPairing A.X A'.X) : Prop :=
  letI := E
  (ε_ A A').f = A'.X ◁ A.p ≫ ε_ A.X A'.X ∧ A'.p ▷ A.X ≫ ε_ A.X A'.X = A'.X ◁ A.p ≫ ε_ A.X A'.X

/-- Mates with respect to pairings given by pairings of `C` are the mates in `C`. -/
theorem pairingMate_f {A A' B B' : Karoubi C} [ExactPairing A A'] [ExactPairing B B']
    {EA : ExactPairing A.X A'.X} {EB : ExactPairing B.X B'.X} (hA : IsPairingOf A A' EA)
    (hB : IsPairingOf B B' EB) (f : A ⟶ B) :
    (pairingMate A' B' f).f = @pairingMate C _ _ A.X B.X A'.X B'.X EA EB f.f := by
  let _ := EA; let _ := EB
  have mA : pairingMate A'.X A'.X A.p = A'.p := (pairingMate_eq_iff (A' := A'.X) (B' := A'.X) A.p A'.p).2 hA.2
  have mB : pairingMate B'.X B'.X B.p = B'.p := (pairingMate_eq_iff (A' := B'.X) (B' := B'.X) B.p B'.p).2 hB.2
  let h : B' ⟶ A' := ⟨pairingMate A'.X B'.X f.f, by
    rw [← mA, ← mB, ← Category.assoc, ← pairingMate_comp (A' := A'.X) (B' := B'.X) (E' := B'.X),
      ← pairingMate_comp (A' := A'.X) (B' := A'.X) (E' := B'.X), f.comm]⟩
  have : pairingMate A' B' f = h := by
    rw [pairingMate_eq_iff]
    ext
    simp only [Karoubi.comp_f, whiskerRight_f, whiskerLeft_f, hA.1, hB.1, h]
    have e : pairingMate A'.X B'.X f.f ▷ A.X ≫ ε_ A.X A'.X = B'.X ◁ f.f ≫ ε_ B.X B'.X :=
      pairingMate_comp_evaluation _
    rw [tensorHom_def, tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      A.idem, ← whisker_exchange_assoc, e, ← MonoidalCategory.whiskerLeft_comp_assoc, Karoubi.p_comp,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Karoubi.comp_p,
      ← whisker_exchange_assoc, hB.2, ← MonoidalCategory.whiskerLeft_comp_assoc, Karoubi.comp_p]
  rw [this]

omit [MonoidalCategory C] in
/-- Every morphism of `Karoubi C` is given by its underlying morphism. -/
theorem isGiven_self {P Q : Karoubi C} (f : P ⟶ Q) : IsGiven f f.f :=
  ⟨(Karoubi.p_comp f).symm, by rw [Karoubi.comp_p, Karoubi.p_comp]⟩

omit [MonoidalCategory C] in
/-- If the target idempotent is the identity, a morphism is equal to any morphism it is given by. -/
theorem IsGiven.eq_of_unit {P : Karoubi C} {Q : Karoubi C} (hQ : Q.p = 𝟙 _) {f : P ⟶ Q}
    {c : P.X ⟶ Q.X} (h : IsGiven f c) : f.f = c := by
  rw [h.1, ← h.2, hQ, Category.comp_id]


section TensorPairing

variable {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] (p₁ : X₁ ⟶ X₁) (p₂ : X₂ ⟶ X₂)

/-- Moving the idempotents of `X₁ ⊗ X₂` into the evaluation of a tensor product of pairings. -/
theorem whiskerLeft_comp_evaluation_tensor :
    (Y₂ ⊗ Y₁) ◁ (p₁ ⊗ₘ p₂) ≫ (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ =
    (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ ((Y₁ ◁ p₁ ≫ ε_ X₁ Y₁) ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ Y₂ ◁ p₂ ≫ ε_ X₂ Y₂ := by
  rw [associator_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 3
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

variable {q₁ : Y₁ ⟶ Y₁} {q₂ : Y₂ ⟶ Y₂}

/-- Moving the idempotents of `Y₂ ⊗ Y₁` into the evaluation of a tensor product of pairings,
if they are mates of those of `X₁` and `X₂`. -/
theorem whiskerRight_comp_evaluation_tensor (h₁ : q₁ ▷ X₁ ≫ ε_ X₁ Y₁ = Y₁ ◁ p₁ ≫ ε_ X₁ Y₁)
    (h₂ : q₂ ▷ X₂ ≫ ε_ X₂ Y₂ = Y₂ ◁ p₂ ≫ ε_ X₂ Y₂) :
    (q₂ ⊗ₘ q₁) ▷ (X₁ ⊗ X₂) ≫ (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ =
    (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ ((Y₁ ◁ p₁ ≫ ε_ X₁ Y₁) ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ Y₂ ◁ p₂ ≫ ε_ X₂ Y₂ := by
  rw [tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, h₂]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁]
end TensorPairing

/-- A tensor product of pairings given by pairings of `C` is given by their tensor product. -/
theorem isPairingOf_tensor {P₁ P₂ Q₁ Q₂ : Karoubi C} [ExactPairing P₁ Q₁] [ExactPairing P₂ Q₂]
    {E₁ : ExactPairing P₁.X Q₁.X} {E₂ : ExactPairing P₂.X Q₂.X} (h₁ : IsPairingOf P₁ Q₁ E₁)
    (h₂ : IsPairingOf P₂ Q₂ E₂) :
    IsPairingOf (P₁ ⊗ P₂) (Q₂ ⊗ Q₁) (@ExactPairing.tensor C _ _ P₁.X P₂.X Q₁.X Q₂.X E₁ E₂) := by
  let _ := E₁; let _ := E₂
  have hf : (ε_ (P₁ ⊗ P₂) (Q₂ ⊗ Q₁)).f = (α_ Q₂.X Q₁.X (P₁.X ⊗ P₂.X)).hom ≫
      Q₂.X ◁ (α_ Q₁.X P₁.X P₂.X).inv ≫ Q₂.X ◁ ((ε_ P₁ Q₁).f ▷ P₂.X) ≫ Q₂.X ◁ (λ_ P₂.X).hom ≫
      (ε_ P₂ Q₂).f := by
    rw [evaluation_tensor_explicit]
    exact IsGiven.eq_of_unit rfl ((isGiven_associator_hom _ _ _).comp
      (((isGiven_associator_inv _ _ _).whiskerLeft _).comp
      ((((isGiven_self _).whiskerRight _).whiskerLeft _).comp
      (((isGiven_leftUnitor_hom _).whiskerLeft _).comp (isGiven_self _)))))
  refine ⟨?_, ?_⟩
  · rw [hf, h₁.1, h₂.1]
    change _ = (Q₂.X ⊗ Q₁.X) ◁ (P₁.p ⊗ₘ P₂.p) ≫ ε_ (P₁.X ⊗ P₂.X) (Q₂.X ⊗ Q₁.X)
    rw [evaluation_tensor_explicit, whiskerLeft_comp_evaluation_tensor]
  · change (Q₂.p ⊗ₘ Q₁.p) ▷ (P₁.X ⊗ P₂.X) ≫ ε_ (P₁.X ⊗ P₂.X) (Q₂.X ⊗ Q₁.X) =
      (Q₂.X ⊗ Q₁.X) ◁ (P₁.p ⊗ₘ P₂.p) ≫ ε_ (P₁.X ⊗ P₂.X) (Q₂.X ⊗ Q₁.X)
    rw [evaluation_tensor_explicit, whiskerRight_comp_evaluation_tensor _ _ h₁.2 h₂.2,
      whiskerLeft_comp_evaluation_tensor]

section Rigid

variable [RightRigidCategory C]

attribute [-instance] hasRightDualUnit

/-- The chosen right dual `(X*, p*)` of `(X, p)` is given by the right dual of `X`. -/
theorem isPairingOf_rightDual (P : Karoubi C) :
    IsPairingOf P Pᘁ (inferInstanceAs (ExactPairing P.X P.Xᘁ)) :=
  ⟨rfl, rightAdjointMate_comp_evaluation P.p⟩

/-- The mate in `Karoubi C` is the mate in `C`. -/
theorem rightAdjointMate_f {P Q : Karoubi C} (f : P ⟶ Q) : (fᘁ).f = (f.f)ᘁ :=
  pairingMate_f (isPairingOf_rightDual P) (isPairingOf_rightDual Q) f

/-- The comparison `(P ⊗ Q)* ≅ Q* ⊗ P*` of `Karoubi C` in terms of that of `C`. -/
theorem rightDualTensorIso_hom_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).hom.f = (P.p ⊗ₘ Q.p)ᘁ ≫ (rightDualTensorIso P.X Q.X).hom := by
  have h := pairingMate_f (A := P ⊗ Q) (A' := Qᘁ ⊗ Pᘁ) (B := P ⊗ Q) (B' := (P ⊗ Q)ᘁ)
    (isPairingOf_tensor (isPairingOf_rightDual P) (isPairingOf_rightDual Q))
    (isPairingOf_rightDual (P ⊗ Q)) (𝟙 _)
  refine h.trans ?_
  rw [Karoubi.id_f, tensorObj_p]
  conv_lhs => rw [← Category.id_comp (P.p ⊗ₘ Q.p)]
  exact pairingMate_comp (A := P.X ⊗ Q.X) (B := P.X ⊗ Q.X) (E := P.X ⊗ Q.X) (A' := Q.Xᘁ ⊗ P.Xᘁ) (B' := (P.X ⊗ Q.X)ᘁ) (E' := (P.X ⊗ Q.X)ᘁ) _ _

/-- The monoidal structure of the double dual functor of `Karoubi C` in terms of that of `C`. -/
theorem doubleDualTensorHom_f (P Q : Karoubi C) :
    (doubleDualTensorHom P Q).f = doubleDualTensorHom P.X Q.X ≫ ((P.p ⊗ₘ Q.p)ᘁ)ᘁ := by
  have h := pairingMate_f (A := (P ⊗ Q)ᘁ) (A' := ((P ⊗ Q)ᘁ)ᘁ) (B := Qᘁ ⊗ Pᘁ) (B' := (Pᘁ)ᘁ ⊗ (Qᘁ)ᘁ)
    (isPairingOf_rightDual _) (isPairingOf_tensor (isPairingOf_rightDual Qᘁ)
    (isPairingOf_rightDual Pᘁ)) (rightDualTensorIso P Q).hom
  refine h.trans ?_
  rw [rightDualTensorIso_hom_f]
  exact pairingMate_comp (A := (P.X ⊗ Q.X)ᘁ) (B := (P.X ⊗ Q.X)ᘁ) (E := Q.Xᘁ ⊗ P.Xᘁ)
    (A' := ((P.X ⊗ Q.X)ᘁ)ᘁ) (B' := ((P.X ⊗ Q.X)ᘁ)ᘁ) (E' := (P.Xᘁ)ᘁ ⊗ (Q.Xᘁ)ᘁ) _ _

variable [PivotalCategory C]

omit [PivotalCategory C] in
/-- The double mate of an idempotent is idempotent. -/
theorem idem_doubleDual (P : Karoubi C) : ((P.p)ᘁ)ᘁ ≫ ((P.p)ᘁ)ᘁ = ((P.p)ᘁ)ᘁ := by
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem]

/-- The pivotal structure of `Karoubi C`: `a_(X, p) = p ≫ a_X`. -/
def pivotIso (P : Karoubi C) : P ≅ (Pᘁ)ᘁ where
  hom := ⟨P.p ≫ (pivot P.X).hom, by
    change P.p ≫ (P.p ≫ (pivot P.X).hom) ≫ ((P.p)ᘁ)ᘁ = _
    rw [Category.assoc, ← pivot_naturality, reassoc_of% P.idem, reassoc_of% P.idem]⟩
  inv := ⟨((P.p)ᘁ)ᘁ ≫ (pivot P.X).inv, by
    change ((P.p)ᘁ)ᘁ ≫ (((P.p)ᘁ)ᘁ ≫ (pivot P.X).inv) ≫ P.p = _
    rw [Category.assoc, reassoc_of% idem_doubleDual, reassoc_of% (pivot_inv_naturality P.p), P.idem,
      pivot_inv_naturality]⟩
  hom_inv_id := by
    ext
    simp only [Karoubi.comp_f, Karoubi.id_f, Category.assoc]
    rw [← reassoc_of% (pivot_naturality P.p), Iso.hom_inv_id, Category.comp_id, P.idem]
  inv_hom_id := by
    ext
    simp only [Karoubi.comp_f, Karoubi.id_f, Category.assoc]
    change ((P.p)ᘁ)ᘁ ≫ (pivot P.X).inv ≫ P.p ≫ (pivot P.X).hom = ((P.p)ᘁ)ᘁ
    rw [← reassoc_of% (pivot_inv_naturality P.p), Iso.inv_hom_id, Category.comp_id,
      idem_doubleDual]

instance : PivotalCategory (Karoubi C) where
  pivot := pivotIso
  pivot_naturality f := by
    ext
    change f.f ≫ _ ≫ _ = (_ ≫ _) ≫ (((f)ᘁ)ᘁ).f
    rw [rightAdjointMate_f, rightAdjointMate_f, Category.assoc, ← pivot_naturality,
      Karoubi.p_comp_assoc, Karoubi.comp_p_assoc]
  pivot_tensor P Q := by
    ext
    change (P.p ⊗ₘ Q.p) ≫ (pivot (P.X ⊗ Q.X)).hom =
      ((P.p ≫ (pivot P.X).hom) ⊗ₘ (Q.p ≫ (pivot Q.X).hom)) ≫ (doubleDualTensorHom P Q).f
    rw [doubleDualTensorHom_f, ← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% pivot_tensor,
      ← pivot_naturality, ← Category.assoc, tensorHom_comp_tensorHom, P.idem, Q.idem]

/-- The pivotal structure of `Karoubi C` on underlying morphisms. -/
theorem pivot_hom_f (P : Karoubi C) : (pivot P).hom.f = P.p ≫ (pivot P.X).hom := rfl

/-- The left trace in `Karoubi C` is the left trace in `C`. -/
theorem leftTrace_f {P : Karoubi C} (f : P ⟶ P) : (leftTrace f).f = leftTrace f.f := by
  change (η_ P.X P.Xᘁ ≫ P.p ▷ P.Xᘁ) ≫ ((f.f ≫ P.p ≫ (pivot P.X).hom) ⊗ₘ (P.p)ᘁ) ≫
      ((P.Xᘁ)ᘁ ◁ (P.p)ᘁ ≫ ε_ P.Xᘁ (P.Xᘁ)ᘁ) = η_ P.X P.Xᘁ ≫ (f.f ≫ (pivot P.X).hom) ▷ P.Xᘁ ≫
      ε_ P.Xᘁ (P.Xᘁ)ᘁ
  have hp : (P.p)ᘁ ≫ (P.p)ᘁ = (P.p)ᘁ := by rw [← comp_rightAdjointMate, P.idem]
  rw [tensorHom_def, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    reassoc_of% (coevaluation_comp_rightAdjointMate P.p), ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, P.idem, Karoubi.p_comp_assoc, Karoubi.comp_p_assoc]

/-- The left dimension of `(X, p)` is the left trace of `p`. -/
theorem leftDim_f (P : Karoubi C) : (leftDim (Karoubi C) P).f = leftTrace P.p :=
  leftTrace_f (𝟙 P)

end Rigid

end TensorCategory.KaroubiMonoidal
