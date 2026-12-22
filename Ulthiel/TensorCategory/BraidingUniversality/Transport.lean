/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.Theorem
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.Analysis.Matrix.Order

/-!
# Braided equivalences

[Thi, Lemma 2.6]: the hypotheses of [Thi, Theorem 1.2] can be checked in a braided category `D` without a unitary
structure which is equivalent to a unitary braided fusion category `C`.

Let `F : D ⥤ C` be a `ℂ`-linear braided monoidal equivalence and `X` an object of `D`. For an isomorphism
`e : F(T) ≅ T'`, the map `homTransport F e (tensorPowIso F X n)`, `f ↦ J_n ∘ F(f) ∘ e⁻¹`, is a linear
isomorphism `V_X(T, n) ≅ V_{F(X)}(T', n)`, where `J_n : F(X^{⊗ n}) ≅ F(X)^{⊗ n}` is given by the monoidal
structure of `F`. It maps braids to braids (`homTransport_gen`, `isBraid_mapEnd`, `exists_isBraid_mapEnd`) and
is compatible with the decomposition of `V_X(T, n)` along `V_X(S, n - 1)` (`homTransport_branch`). The
representations `V_X(T, n)`, `End(V_X(T, n))` and `𝔰𝔩(V_X(T, n))` of the braid group are semisimple
(`exists_braid_invariant_compl`, `exists_conj_invariant_compl`, `exists_conj_invariant_compl_sl`). This is
part (1) of the lemma.

The hypotheses of [Thi, Lemma 2.5] and condition (2) of [Thi, Theorem 1.2] involve the dagger.
`StartHypothesesNoDagger` and `ConnectedNoDagger` are versions without it, conditions (1') and (2') of the lemma;
condition (3) is `FourStrands`, which does not involve the dagger. Part (2) of the lemma is
`hypotheses_of_equivalence`, and `sUnitary_subset_braidClosure_of_equivalence` and
`connectedComponentIn_braidClosure_eq_of_equivalence` combine it with [Thi, Theorem 1.2].

## Reference

* [Thi] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ComplexOrder

universe v u v' u'

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

variable (F : D ⥤ C) [F.Braided]

/-- The isomorphism `F(P ⊗ X^{⊗ n}) ≅ Q ⊗ F(X)^{⊗ n}` given by the monoidal structure of `F`, for an
isomorphism `F(P) ≅ Q`. -/
def powIso (X : D) {P : D} {Q : C} (e : F.obj P ≅ Q) : ∀ n : ℕ, F.obj (rp X P n) ≅ rp (F.obj X) Q n
  | 0 => e
  | n + 1 => (Functor.Monoidal.μIso F (rp X P n) X).symm ≪≫ whiskerRightIso (powIso X e n) (F.obj X)

theorem powIso_succ_hom (X : D) {P : D} {Q : C} (e : F.obj P ≅ Q) (n : ℕ) :
    (powIso F X e (n + 1)).hom = δ F (rp X P n) X ≫ (powIso F X e n).hom ▷ F.obj X := rfl

theorem powIso_succ_inv (X : D) {P : D} {Q : C} (e : F.obj P ≅ Q) (n : ℕ) :
    (powIso F X e (n + 1)).inv = (powIso F X e n).inv ▷ F.obj X ≫ μ F (rp X P n) X := rfl

theorem last_naturality (X : C) {P Q : C} (k : P ⟶ Q) :
    last X P ≫ (k ▷ X) ▷ X = (k ▷ X) ▷ X ≫ last X Q := by
  simp only [last, Category.assoc]
  rw [← associator_inv_naturality_left, whisker_exchange_assoc, ← associator_naturality_left_assoc]

theorem μ_comp_map_last (X P : D) :
    μ F P X ▷ F.obj X ≫ μ F _ X ≫ F.map (last X P) =
      last (F.obj X) (F.obj P) ≫ μ F P X ▷ F.obj X ≫ μ F _ X := by
  simp only [last, Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc,
    Functor.LaxBraided.braided, whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity_inv]
  simp only [Category.assoc]

theorem map_last (X P : D) : F.map (last X P) =
    δ F _ X ≫ δ F P X ▷ F.obj X ≫ last (F.obj X) (F.obj P) ≫ μ F P X ▷ F.obj X ≫ μ F _ X := by
  rw [← μ_comp_map_last]
  simp

theorem map_last_comp (X P : D) {Q : C} (k : F.obj P ⟶ Q) :
    F.map (last X P) ≫ δ F (P ⊗ X) X ≫ (δ F P X ≫ k ▷ F.obj X) ▷ F.obj X =
      (δ F (P ⊗ X) X ≫ (δ F P X ≫ k ▷ F.obj X) ▷ F.obj X) ≫ last (F.obj X) Q := by
  rw [map_last]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [last_naturality]

/-- `F` maps the braid generators on `P ⊗ X^{⊗ n}` to those on `Q ⊗ F(X)^{⊗ n}`. -/
theorem map_gen_comp (X : D) {P : D} {Q : C} (e : F.obj P ≅ Q) :
    ∀ (n : ℕ) (i : Fin (n + 1)), F.map (gen X P n i) ≫ (powIso F X e (n + 2)).hom =
      (powIso F X e (n + 2)).hom ≫ gen (F.obj X) Q n i
  | 0, _ => map_last_comp F X P e.hom
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [gen_last, gen_last]
      exact map_last_comp F X _ (powIso F X e (n + 1)).hom
    · rw [gen_castSucc, gen_castSucc, powIso_succ_hom, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
        ← comp_whiskerRight, map_gen_comp X e n j, comp_whiskerRight, Category.assoc]

theorem map_genInv_comp (X : D) {P : D} {Q : C} (e : F.obj P ≅ Q) (n : ℕ) (i : Fin (n + 1)) :
    F.map (genInv X P n i) ≫ (powIso F X e (n + 2)).hom =
      (powIso F X e (n + 2)).hom ≫ genInv (F.obj X) Q n i := by
  calc _ = F.map (genInv X P n i) ≫ (powIso F X e (n + 2)).hom ≫ gen (F.obj X) Q n i ≫
        genInv (F.obj X) Q n i := by rw [gen_comp_genInv, Category.comp_id]
    _ = F.map (genInv X P n i) ≫ F.map (gen X P n i) ≫ (powIso F X e (n + 2)).hom ≫
        genInv (F.obj X) Q n i := by rw [reassoc_of% (map_gen_comp F X e n i)]
    _ = _ := by rw [← F.map_comp_assoc, genInv_comp_gen, F.map_id, Category.id_comp]

/-- The endomorphism of `B'` corresponding to an endomorphism `h` of `B` under `F` and an isomorphism
`F(B) ≅ B'`. -/
def mapEnd {B : D} {B' : C} (e : F.obj B ≅ B') (h : B ⟶ B) : B' ⟶ B' := e.inv ≫ F.map h ≫ e.hom

theorem mapEnd_id {B : D} {B' : C} (e : F.obj B ≅ B') : mapEnd F e (𝟙 B) = 𝟙 B' := by
  simp [mapEnd]

theorem mapEnd_comp {B : D} {B' : C} (e : F.obj B ≅ B') (h h' : B ⟶ B) :
    mapEnd F e (h ≫ h') = mapEnd F e h ≫ mapEnd F e h' := by
  simp [mapEnd]

/-- The isomorphism `J_n : F(X^{⊗ n}) ≅ F(X)^{⊗ n}`, where the tensor powers start with the unit
objects. -/
def tensorPowIso (X : D) (n : ℕ) : F.obj (rp X (𝟙_ D) n) ≅ rp (F.obj X) (𝟙_ C) n :=
  powIso F X (Functor.Monoidal.εIso F).symm n

theorem mapEnd_gen (X : D) (n : ℕ) (i : Fin (n + 1)) :
    mapEnd F (tensorPowIso F X (n + 2)) (gen X (𝟙_ D) n i) = gen (F.obj X) (𝟙_ C) n i := by
  rw [mapEnd, tensorPowIso, map_gen_comp, Iso.inv_hom_id_assoc]

theorem mapEnd_genInv (X : D) (n : ℕ) (i : Fin (n + 1)) :
    mapEnd F (tensorPowIso F X (n + 2)) (genInv X (𝟙_ D) n i) = genInv (F.obj X) (𝟙_ C) n i := by
  rw [mapEnd, tensorPowIso, map_genInv_comp, Iso.inv_hom_id_assoc]

/-- The endomorphism of `F(X)^{⊗ n}` corresponding to a braid on `X^{⊗ n}` is a braid. -/
theorem isBraid_mapEnd {X : D} {n : ℕ} {h : rp X (𝟙_ D) (n + 2) ⟶ rp X (𝟙_ D) (n + 2)}
    (hh : IsBraid X n h) : IsBraid (F.obj X) n (mapEnd F (tensorPowIso F X (n + 2)) h) := by
  induction hh with
  | id => rw [mapEnd_id]; exact IsBraid.id
  | gen i => rw [mapEnd_gen]; exact IsBraid.gen i
  | genInv i => rw [mapEnd_genInv]; exact IsBraid.genInv i
  | comp _ _ h₁ h₂ => rw [mapEnd_comp]; exact IsBraid.comp h₁ h₂

/-- Every braid on `F(X)^{⊗ n}` corresponds to a braid on `X^{⊗ n}`. -/
theorem exists_isBraid_mapEnd {X : D} {n : ℕ}
    {h' : rp (F.obj X) (𝟙_ C) (n + 2) ⟶ rp (F.obj X) (𝟙_ C) (n + 2)} (hh : IsBraid (F.obj X) n h') :
    ∃ h, IsBraid X n h ∧ mapEnd F (tensorPowIso F X (n + 2)) h = h' := by
  induction hh with
  | id => exact ⟨𝟙 _, IsBraid.id, mapEnd_id F _⟩
  | gen i => exact ⟨_, IsBraid.gen i, mapEnd_gen F X n i⟩
  | genInv i => exact ⟨_, IsBraid.genInv i, mapEnd_genInv F X n i⟩
  | comp _ _ h₁ h₂ =>
    obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨b, hb, rfl⟩ := h₂
    exact ⟨a ≫ b, IsBraid.comp ha hb, mapEnd_comp F _ a b⟩

end Monoidal

/-! ### Hypotheses without a dagger -/

section Hypotheses

variable {D : Type u'} [Category.{v'} D] [Abelian D] [Linear ℂ D]

/-- The action of a pair of endomorphisms `h`, `h'` of `P` on `End(Hom(T, P))`, `Z ↦ h ∘ Z ∘ h'`, where
`h` and `h'` act on `Hom(T, P)` by composition. If `h'` is the inverse of `h`, this is conjugation by `h`. -/
def conjBy (T : D) {P : D} (h h' : P ⟶ P) :
    Module.End ℂ (T ⟶ P) →ₗ[ℂ] Module.End ℂ (T ⟶ P) where
  toFun Z := Linear.rightComp ℂ T h ∘ₗ Z ∘ₗ Linear.rightComp ℂ T h'
  map_add' Y Z := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c Z := by rw [LinearMap.smul_comp, LinearMap.comp_smul]; rfl

theorem conjBy_apply (T : D) {P : D} (h h' : P ⟶ P) (Z : Module.End ℂ (T ⟶ P)) (f : T ⟶ P) :
    conjBy T h h' Z f = Z (f ≫ h') ≫ h := rfl

theorem conjEnd_eq_conjBy [Dagger D] (T : D) {P : D} (h : P ⟶ P) : conjEnd T h = conjBy T h (dag h) := rfl

variable [MonoidalCategory D] [BraidedCategory D]

/-- The hypotheses of [Thi, Lemma 2.5] for a simple object `S`, without a dagger, with `V = Hom(S, X^{⊗ 3})`: the
image of the braid group on three strands in `PGL(V)` is infinite, the representation `𝔰𝔩(V)` is irreducible,
and there is no nonzero morphism from `𝔰𝔩(V)` to `End(Hom(T, X^{⊗ 3}))` for the simple objects `T` which are
not isomorphic to `S`. The braid group acts on `End(V)` by conjugation; the action of a braid `h` is
`conjBy S h h'`, where `h'` is the inverse of `h`. This is condition (1') of [Thi, Lemma 2.6] without the condition
on the dimension. -/
structure StartHypothesesNoDagger (X S : D) : Prop where
  infinite : ((fun h => Submodule.span ℂ {Linear.rightComp ℂ S h}) '' {h | IsBraid X 1 h}).Infinite
  irreducible : ∀ U : Submodule ℂ (Module.End ℂ (S ⟶ rp X (𝟙_ D) 3)),
    (∀ Z ∈ U, LinearMap.trace ℂ _ Z = 0) →
    (∀ h h', IsBraid X 1 h → h ≫ h' = 𝟙 _ → ∀ Z ∈ U, conjBy S h h' Z ∈ U) →
    U = ⊥ ∨ ∀ Z, LinearMap.trace ℂ _ Z = 0 → Z ∈ U
  isolated : ∀ T : D, Simple T → IsEmpty (T ≅ S) →
    ∀ φ : Module.End ℂ (S ⟶ rp X (𝟙_ D) 3) →ₗ[ℂ] Module.End ℂ (T ⟶ rp X (𝟙_ D) 3),
    (∀ h h', IsBraid X 1 h → h ≫ h' = 𝟙 _ → ∀ Z, LinearMap.trace ℂ _ Z = 0 →
      φ (conjBy S h h' Z) = conjBy T h h' (φ Z)) →
    ∀ Z, LinearMap.trace ℂ _ Z = 0 → φ Z = 0

/-- Condition (2') of [Thi, Lemma 2.6] for `S` and `T`, without a dagger: there are morphisms `g : T → S ⊗ X`,
`p : S ⊗ X → T`, `f : S → X^{⊗ 3}` and `q : X^{⊗ 3} → S` such that `p ∘ (q ⊗ id_X) ∘ σ_3 ∘ (f ⊗ id_X) ∘ g` is
nonzero. [Thi] states condition (2') as: `T` occurs in `S ⊗ X`, and `π_S σ_3` is nonzero on the summand
`V(S, 3)` of `V(T, 4)`, where `π_S` is the projection to `V(S, 3)` along the other summands of the decomposition
of `V(T, 4)` as a representation of the braid group on three strands. If every simple object occurs at most once in
`S' ⊗ X` for all simple objects `S'`, both conditions are equivalent; this equivalence is not formalized. -/
def ConnectedNoDagger (X S T : D) : Prop :=
  ∃ (g : T ⟶ S ⊗ X) (p : S ⊗ X ⟶ T) (f : S ⟶ rp X (𝟙_ D) 3) (q : rp X (𝟙_ D) 3 ⟶ S),
    (g ≫ f ▷ X) ≫ gen X (𝟙_ D) 2 (Fin.last 2) ≫ (q ▷ X) ≫ p ≠ 0

end Hypotheses

/-! ### Transport of morphism spaces -/

section Linear

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

/-- The linear isomorphism `Hom(A, B) ≅ Hom(A', B')`, `f ↦ e₂ ∘ F(f) ∘ e₁⁻¹`, given by `F` and isomorphisms
`e₁ : F(A) ≅ A'` and `e₂ : F(B) ≅ B'`. -/
def homTransport {A B : D} {A' B' : C} (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') :
    (A ⟶ B) ≃ₗ[ℂ] (A' ⟶ B') :=
  (LinearEquiv.ofBijective (F.mapLinearMap ℂ) ⟨F.map_injective, F.map_surjective⟩).trans
    (Linear.homCongr ℂ e₁ e₂)

variable {A B E : D} {A' B' E' : C}

theorem homTransport_apply (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (f : A ⟶ B) :
    homTransport F e₁ e₂ f = e₁.inv ≫ F.map f ≫ e₂.hom := by
  change (Linear.homCongr ℂ e₁ e₂) (F.map f) = _
  rw [Linear.homCongr_apply, Category.assoc]

theorem homTransport_comp (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (e₃ : F.obj E ≅ E') (f : A ⟶ B)
    (g : B ⟶ E) : homTransport F e₁ e₃ (f ≫ g) = homTransport F e₁ e₂ f ≫ homTransport F e₂ e₃ g := by
  simp [homTransport_apply]

theorem homTransport_self (e : F.obj B ≅ B') (h : B ⟶ B) : homTransport F e e h = mapEnd F e h :=
  homTransport_apply F e e h

theorem homTransport_comp_end (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (f : A ⟶ B) (h : B ⟶ B) :
    homTransport F e₁ e₂ (f ≫ h) = homTransport F e₁ e₂ f ≫ mapEnd F e₂ h := by
  rw [homTransport_comp F e₁ e₂ e₂, homTransport_self]

theorem homTransport_symm_comp_end (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (f : A' ⟶ B') (h : B ⟶ B) :
    (homTransport F e₁ e₂).symm (f ≫ mapEnd F e₂ h) = (homTransport F e₁ e₂).symm f ≫ h := by
  apply (homTransport F e₁ e₂).injective
  rw [LinearEquiv.apply_symm_apply, homTransport_comp_end, LinearEquiv.apply_symm_apply]

/-- The isomorphism `F(S ⊗ X) ≅ S' ⊗ F(X)` given by the monoidal structure of `F` and an isomorphism
`F(S) ≅ S'`. -/
def tensorIso {S : D} {S' : C} (e : F.obj S ≅ S') (X : D) : F.obj (S ⊗ X) ≅ S' ⊗ F.obj X :=
  (Functor.Monoidal.μIso F S X).symm ≪≫ whiskerRightIso e (F.obj X)

theorem tensorPowIso_succ (X : D) (n : ℕ) :
    tensorPowIso F X (n + 1) = tensorIso F (tensorPowIso F X n) X := rfl

/-- The transport is compatible with tensoring with `X` from the right. -/
theorem homTransport_whiskerRight (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (X : D) (f : A ⟶ B) :
    homTransport F (tensorIso F e₁ X) (tensorIso F e₂ X) (f ▷ X) = homTransport F e₁ e₂ f ▷ F.obj X := by
  simp only [homTransport_apply, tensorIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Category.assoc, comp_whiskerRight]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]

/-- **[Thi, Lemma 2.6 (1)], compatibility with the branching.** The transport of `(f ⊗ id_X) ∘ g`, for
`g : T → S ⊗ X` and `f : S → X^{⊗ n}`, is `(f' ⊗ id_{F(X)}) ∘ g'` for the transports `f'` of `f` and
`g'` of `g`. -/
theorem homTransport_branch {T S : D} {T' S' : C} (e_T : F.obj T ≅ T') (e_S : F.obj S ≅ S') (X : D) (n : ℕ)
    (g : T ⟶ S ⊗ X) (f : S ⟶ rp X (𝟙_ D) n) :
    homTransport F e_T (tensorPowIso F X (n + 1)) (g ≫ f ▷ X) =
      homTransport F e_T (tensorIso F e_S X) g ≫ homTransport F e_S (tensorPowIso F X n) f ▷ F.obj X := by
  rw [homTransport_comp F e_T (tensorIso F e_S X), tensorPowIso_succ, homTransport_whiskerRight]

/-- **[Thi, Lemma 2.6 (1)].** For the transport `f ↦ f' = J_n ∘ F(f) ∘ e⁻¹` from `Hom(T, X^{⊗ n})` to
`Hom(T', F(X)^{⊗ n})` and every endomorphism `h` of `X^{⊗ n}`, the transport of `h ∘ f` is `h' ∘ f'`, where
`h' = J_n ∘ F(h) ∘ J_n⁻¹` (`mapEnd`). Here, `n = n' + 2`. -/
theorem homTransport_braid {T : D} {T' : C} (e : F.obj T ≅ T') (X : D) (n : ℕ)
    (f : T ⟶ rp X (𝟙_ D) (n + 2)) (h : rp X (𝟙_ D) (n + 2) ⟶ rp X (𝟙_ D) (n + 2)) :
    homTransport F e (tensorPowIso F X (n + 2)) (f ≫ h) =
      homTransport F e (tensorPowIso F X (n + 2)) f ≫ mapEnd F (tensorPowIso F X (n + 2)) h :=
  homTransport_comp_end F _ _ f h

/-- **[Thi, Lemma 2.6 (1)].** The transport `Hom(T, X^{⊗ n}) ≅ Hom(T', F(X)^{⊗ n})` maps the action of the braid
generator `σ_i` on `V_X(T, n)` to its action on `V_{F(X)}(T', n)`, so it is an isomorphism of representations
of the braid group. Here, `n = n' + 2`. -/
theorem homTransport_gen {T : D} {T' : C} (e : F.obj T ≅ T') (X : D) (n : ℕ) (i : Fin (n + 1))
    (f : T ⟶ rp X (𝟙_ D) (n + 2)) :
    homTransport F e (tensorPowIso F X (n + 2)) (f ≫ gen X (𝟙_ D) n i) =
      homTransport F e (tensorPowIso F X (n + 2)) f ≫ gen (F.obj X) (𝟙_ C) n i := by
  rw [homTransport_braid, mapEnd_gen]

/-- The isomorphism `End(Hom(A, B)) ≅ End(Hom(A', B'))` given by conjugation with `homTransport`. -/
def endTransport (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') :
    Module.End ℂ (A ⟶ B) ≃ₗ[ℂ] Module.End ℂ (A' ⟶ B') :=
  (homTransport F e₁ e₂).conj

theorem trace_endTransport (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (Z : Module.End ℂ (A ⟶ B)) :
    LinearMap.trace ℂ _ (endTransport F e₁ e₂ Z) = LinearMap.trace ℂ _ Z :=
  LinearMap.trace_conj' Z _

theorem endTransport_rightComp (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (h : B ⟶ B) :
    endTransport F e₁ e₂ (Linear.rightComp ℂ A h) = Linear.rightComp ℂ A' (mapEnd F e₂ h) := by
  ext f
  simp only [endTransport, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Linear.rightComp_apply]
  rw [homTransport_comp_end, LinearEquiv.apply_symm_apply]

theorem endTransport_conjBy (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (h h' : B ⟶ B)
    (Z : Module.End ℂ (A ⟶ B)) :
    endTransport F e₁ e₂ (conjBy A h h' Z) =
      conjBy A' (mapEnd F e₂ h) (mapEnd F e₂ h') (endTransport F e₁ e₂ Z) := by
  ext f
  simp only [endTransport, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, conjBy_apply]
  rw [homTransport_comp_end, homTransport_symm_comp_end]

theorem endTransport_symm_conjBy (e₁ : F.obj A ≅ A') (e₂ : F.obj B ≅ B') (h h' : B ⟶ B)
    (Z : Module.End ℂ (A' ⟶ B')) :
    (endTransport F e₁ e₂).symm (conjBy A' (mapEnd F e₂ h) (mapEnd F e₂ h') Z) =
      conjBy A h h' ((endTransport F e₁ e₂).symm Z) := by
  apply (endTransport F e₁ e₂).injective
  rw [LinearEquiv.apply_symm_apply, endTransport_conjBy, LinearEquiv.apply_symm_apply]

end Linear

/-! ### Transport of the hypotheses -/

section Unitary

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

theorem mapEnd_eq_dag {X : D} {n : ℕ} {h h' : rp X (𝟙_ D) (n + 2) ⟶ rp X (𝟙_ D) (n + 2)}
    (hh : IsBraid X n h) (hh' : h ≫ h' = 𝟙 _) :
    mapEnd F (tensorPowIso F X (n + 2)) h' = dag (mapEnd F (tensorPowIso F X (n + 2)) h) := by
  obtain ⟨-, h2⟩ := unitary_braid (isBraid_mapEnd F hh)
  have h3 : mapEnd F (tensorPowIso F X (n + 2)) h ≫ mapEnd F (tensorPowIso F X (n + 2)) h' = 𝟙 _ := by
    rw [← mapEnd_comp, hh', mapEnd_id]
  calc _ = (dag (mapEnd F (tensorPowIso F X (n + 2)) h) ≫ mapEnd F (tensorPowIso F X (n + 2)) h) ≫
        mapEnd F (tensorPowIso F X (n + 2)) h' := by rw [h2, Category.id_comp]
    _ = _ := by rw [Category.assoc, h3, Category.comp_id]

theorem simple_objPreimage (T' : C) [Simple T'] : Simple (F.objPreimage T') := by
  have : Simple (F.obj (F.objPreimage T')) := Simple.of_iso (F.objObjPreimageIso T')
  exact (simple_obj_iff F _).mp this

/-- Condition (1') of [Thi, Lemma 2.6] for `S` gives the hypotheses of [Thi, Lemma 2.5] for every object `S'` isomorphic
to `F(S)`. -/
theorem startHypotheses_of_noDagger {X S : D} {S' : C} (e : F.obj S ≅ S')
    (hS : StartHypothesesNoDagger X S) : StartHypotheses (F.obj X) S' where
  infinite := by
    let Ψ := endTransport F e (tensorPowIso F X 3)
    have key : (fun h => Submodule.span ℂ {Linear.rightComp ℂ S' h}) '' {h | IsBraid (F.obj X) 1 h} =
        Submodule.map Ψ.toLinearMap ''
          ((fun h => Submodule.span ℂ {Linear.rightComp ℂ S h}) '' {h | IsBraid X 1 h}) := by
      rw [Set.image_image]
      ext W
      simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.map_span, Set.image_singleton,
        LinearEquiv.coe_coe, Ψ, endTransport_rightComp]
      constructor
      · rintro ⟨h', hh', rfl⟩
        obtain ⟨h, hh, rfl⟩ := exists_isBraid_mapEnd F hh'
        exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨_, isBraid_mapEnd F hh, rfl⟩
    rw [key]
    exact hS.infinite.image (Submodule.map_injective_of_injective Ψ.injective).injOn
  irreducible U hU0 hUinv := by
    let Ψ := endTransport F e (tensorPowIso F X 3)
    let UD := U.comap Ψ.toLinearMap
    have h1 : ∀ Z ∈ UD, LinearMap.trace ℂ _ Z = 0 := fun Z hZ => by
      rw [← trace_endTransport F e (tensorPowIso F X 3) Z]
      exact hU0 _ hZ
    have h2 : ∀ h h', IsBraid X 1 h → h ≫ h' = 𝟙 _ → ∀ Z ∈ UD, conjBy S h h' Z ∈ UD := by
      intro h h' hh hh' Z hZ
      change Ψ (conjBy S h h' Z) ∈ U
      rw [endTransport_conjBy, mapEnd_eq_dag F hh hh', ← conjEnd_eq_conjBy]
      exact hUinv _ (isBraid_mapEnd F hh) _ hZ
    rcases hS.irreducible UD h1 h2 with hbot | hall
    · left
      rw [eq_bot_iff]
      intro Z hZ
      have hZ' : Ψ.symm Z ∈ UD := by
        change Ψ (Ψ.symm Z) ∈ U
        rwa [LinearEquiv.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hZ'
      rw [Submodule.mem_bot, ← Ψ.apply_symm_apply Z, hZ', map_zero]
    · right
      intro Z hZ
      have hZ' := hall (Ψ.symm Z) (by
        rw [← trace_endTransport F e (tensorPowIso F X 3), LinearEquiv.apply_symm_apply]
        exact hZ)
      change Ψ (Ψ.symm Z) ∈ U at hZ'
      rwa [LinearEquiv.apply_symm_apply] at hZ'
  isolated T' hT' hiso φ' hφ' := by
    let eT := F.objObjPreimageIso T'
    have hT := simple_objPreimage F T'
    have hiso' : IsEmpty (F.objPreimage T' ≅ S) := ⟨fun u => hiso.false (eT.symm ≪≫ F.mapIso u ≪≫ e)⟩
    let ΨS := endTransport F e (tensorPowIso F X 3)
    let ΨT := endTransport F eT (tensorPowIso F X 3)
    let φ := ΨT.symm.toLinearMap ∘ₗ φ' ∘ₗ ΨS.toLinearMap
    have hφ : ∀ h h', IsBraid X 1 h → h ≫ h' = 𝟙 _ → ∀ Z, LinearMap.trace ℂ _ Z = 0 →
        φ (conjBy _ h h' Z) = conjBy _ h h' (φ Z) := by
      intro h h' hh hh' Z hZ
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, ΨS, ΨT]
      rw [endTransport_conjBy, mapEnd_eq_dag F hh hh', ← conjEnd_eq_conjBy,
        hφ' _ (isBraid_mapEnd F hh) _ (by rw [trace_endTransport]; exact hZ), conjEnd_eq_conjBy,
        ← mapEnd_eq_dag F hh hh', endTransport_symm_conjBy]
    intro Z hZ
    have h0 := hS.isolated _ hT hiso' φ hφ (ΨS.symm Z) (by
      rw [← trace_endTransport F e (tensorPowIso F X 3), LinearEquiv.apply_symm_apply]
      exact hZ)
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, ΨS] at h0
    exact (LinearEquiv.map_eq_zero_iff _).mp h0

/-- Condition (3') of [Thi, Lemma 2.6] gives condition (3) of [Thi, Theorem 1.2] for `F(X)`. -/
theorem fourStrands_map {X : D} (h4 : FourStrands X) : FourStrands (F.obj X) where
  irreducible T' hT' U hU := by
    let eT := F.objObjPreimageIso T'
    have hT := simple_objPreimage F T'
    let Θ := homTransport F eT (tensorPowIso F X 4)
    let UD := U.comap Θ.toLinearMap
    have hUD : ∀ h, IsBraid X 2 h → ∀ f ∈ UD, f ≫ h ∈ UD := by
      intro h hh f hf
      change Θ (f ≫ h) ∈ U
      rw [homTransport_braid]
      exact hU _ (isBraid_mapEnd F hh) _ hf
    rcases h4.irreducible _ hT UD hUD with hbot | htop
    · left
      rw [eq_bot_iff]
      intro f hf
      have hf' : Θ.symm f ∈ UD := by
        change Θ (Θ.symm f) ∈ U
        rwa [LinearEquiv.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hf'
      rw [Submodule.mem_bot, ← Θ.apply_symm_apply f, hf', map_zero]
    · right
      rw [eq_top_iff]
      intro f _
      have hf' : Θ.symm f ∈ UD := by rw [htop]; trivial
      change Θ (Θ.symm f) ∈ U at hf'
      rwa [LinearEquiv.apply_symm_apply] at hf'
  nonisomorphic T' R' hT' hR' hiso E' hE' := by
    let eT := F.objObjPreimageIso T'
    let eR := F.objObjPreimageIso R'
    let ΘT := homTransport F eT (tensorPowIso F X 4)
    let ΘR := homTransport F eR (tensorPowIso F X 4)
    refine h4.nonisomorphic _ _ (simple_objPreimage F T') (simple_objPreimage F R')
      ⟨fun u => hiso.false (eT.symm ≪≫ F.mapIso u ≪≫ eR)⟩ (ΘR.trans (E'.trans ΘT.symm)) ?_
    intro h hh f
    simp only [LinearEquiv.trans_apply, ΘR, ΘT]
    rw [homTransport_braid, hE' _ (isBraid_mapEnd F hh), homTransport_symm_comp_end]

/-- Condition (2') of [Thi, Lemma 2.6] is preserved by `F`. -/
theorem connectedNoDagger_map {X S T : D} {S' T' : C} (eS : F.obj S ≅ S') (eT : F.obj T ≅ T')
    (h : ConnectedNoDagger X S T) : ConnectedNoDagger (F.obj X) S' T' := by
  obtain ⟨g, p, f, q, hne⟩ := h
  refine ⟨homTransport F eT (tensorIso F eS X) g, homTransport F (tensorIso F eS X) eT p,
    homTransport F eS (tensorPowIso F X 3) f, homTransport F (tensorPowIso F X 3) eS q, ?_⟩
  have key : homTransport F eT eT ((g ≫ f ▷ X) ≫ gen X (𝟙_ D) 2 (Fin.last 2) ≫ (q ▷ X) ≫ p) =
      (homTransport F eT (tensorIso F eS X) g ≫ homTransport F eS (tensorPowIso F X 3) f ▷ F.obj X) ≫
        gen (F.obj X) (𝟙_ C) 2 (Fin.last 2) ≫
          (homTransport F (tensorPowIso F X 3) eS q ▷ F.obj X) ≫ homTransport F (tensorIso F eS X) eT p := by
    rw [homTransport_comp F eT (tensorPowIso F X 4), homTransport_branch F eT eS,
      homTransport_comp F (tensorPowIso F X 4) (tensorPowIso F X 4), homTransport_self, mapEnd_gen,
      homTransport_comp F (tensorPowIso F X 4) (tensorIso F eS X), tensorPowIso_succ F X 3,
      homTransport_whiskerRight]
  rw [← key]
  exact (LinearEquiv.map_ne_zero_iff _).mpr hne

/-- In a unitary category, if `T` occurs at most once in `S ⊗ X`, condition (2') of [Thi, Lemma 2.6] for `S` and `T`
gives condition (2) of [Thi, Theorem 1.2]. -/
theorem connected_of_noDagger {X S T : C} [FiniteDimensional ℂ (T ⟶ S ⊗ X)]
    (hN : Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1) (h : ConnectedNoDagger X S T) : Connected X S T := by
  obtain ⟨g, p, f, q, hne⟩ := h
  have hg : g ≠ 0 := by
    rintro rfl
    apply hne
    simp
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hN
  obtain ⟨a, rfl⟩ := hv g
  obtain ⟨b, hb⟩ := hv (dag p)
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg (zero_smul _ _)
  have hp : p = star (b * a⁻¹) • dag (a • v) := by
    rw [← Dagger.dag_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one, hb, Dagger.dag_dag]
  refine ⟨a • v, f, dag q, fun h0 => hne ?_⟩
  have hdag : dag ((a • v) ≫ dag q ▷ X) = (q ▷ X) ≫ dag (a • v) := by
    rw [Dagger.dag_comp, UnitaryMonoidal.dag_whiskerRight, Dagger.dag_dag]
  rw [hdag] at h0
  rw [hp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, h0, smul_zero]

variable [RigidCategory C] [RigidCategory D]

/-- `F` preserves self-duality. -/
theorem selfDual_map {X : D} (hself : Nonempty (X ≅ Xᘁ)) : Nonempty (F.obj X ≅ (F.obj X)ᘁ) := by
  obtain ⟨u⟩ := hself
  let eZ := F.objObjPreimageIso (F.obj X)ᘁ
  let _ : ExactPairing (F.obj X) (F.obj (F.objPreimage (F.obj X)ᘁ)) := exactPairingCongrRight eZ
  let w := rightDualIso (ExactPairing.ofFullyFaithful F X (F.objPreimage (F.obj X)ᘁ))
    (inferInstance : ExactPairing X Xᘁ)
  exact ⟨F.mapIso (u ≪≫ w.symm) ≪≫ eZ⟩

variable [IsFusion ℂ C]

/-- **[Thi, Lemma 2.6 (2)].** Let `F : D ⥤ C` be a `ℂ`-linear braided monoidal equivalence from a braided rigid
category `D` to a unitary braided fusion category `C`, and let `X` be a self-dual simple object of `D`.
Suppose that every simple object of `D` occurs in `X^{⊗ 3}` and at most once in `S ⊗ X` for every simple
object `S`, and let `𝒮` be a set of simple objects of `D` such that:
1. (1') every `S ∈ 𝒮` satisfies `3 ≤ dim V(S, 3)` and `StartHypothesesNoDagger X S`;
2. (2') for every simple object `T` there is `S ∈ 𝒮` with `ConnectedNoDagger X S T`;
3. (3') `FourStrands X`.
Then `F(X)` and the set `F(𝒮)` of the objects `F(S)`, `S ∈ 𝒮`, satisfy the hypotheses of [Thi, Theorem 1.2]
(`sUnitary_subset_braidClosure`): `F(X)` is simple and self-dual, every simple object occurs in `F(X)^{⊗ 3}` and at most
once in `S ⊗ F(X)` for every simple object `S`, the objects of `F(𝒮)` are simple and satisfy condition (1),
condition (3) holds, and condition (2) holds with `F(𝒮)`. -/
theorem hypotheses_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ T : D, Simple T → ∃ S : D, 𝒮 S ∧ ConnectedNoDagger X S T) (h4 : FourStrands X) :
    Simple (F.obj X) ∧ Nonempty (F.obj X ≅ (F.obj X)ᘁ) ∧
      (∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ F.obj X) ≤ 1) ∧
      (∀ T : C, Simple T → ∃ f : T ⟶ rp (F.obj X) (𝟙_ C) 3, f ≠ 0) ∧
      (∀ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') → Simple S') ∧
      (∀ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') → StartCondition (F.obj X) S') ∧
      FourStrands (F.obj X) ∧
      (∀ T' : C, Simple T' → ∃ S' : C, (∃ S, 𝒮 S ∧ F.obj S = S') ∧ Connected (F.obj X) S' T') := by
  have hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    IsWeakMultifusion.finiteDimensional_hom X Y
  have hNC : ∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ F.obj X) ≤ 1 := by
    intro S' T' hS' hT'
    rw [← (homTransport F (F.objObjPreimageIso T') (tensorIso F (F.objObjPreimageIso S') X)).finrank_eq]
    exact hN _ _ (simple_objPreimage F S') (simple_objPreimage F T')
  refine ⟨simple_obj F X, selfDual_map F hself, hNC, ?_, ?_, ?_, fourStrands_map F h4, ?_⟩
  · intro T' hT'
    obtain ⟨f, hf⟩ := hocc _ (simple_objPreimage F T')
    exact ⟨homTransport F (F.objObjPreimageIso T') (tensorPowIso F X 3) f,
      (LinearEquiv.map_ne_zero_iff _).mpr hf⟩
  · rintro _ ⟨S, hS, rfl⟩
    have := h𝒮simple S hS
    exact simple_obj F S
  · rintro _ ⟨S, hS, rfl⟩
    have := h𝒮simple S hS
    obtain ⟨ι, _, _, ⟨𝒮'⟩⟩ := exists_simpleFamily (C := C)
    obtain ⟨R, ⟨u⟩⟩ := 𝒮'.exhaust (F.obj S) (simple_obj F S)
    have hdim : 3 ≤ Module.finrank ℂ (𝒮'.S R ⟶ rp (F.obj X) (𝟙_ C) 3) := by
      rw [← (homTransport F u (tensorPowIso F X 3)).finrank_eq]
      exact (h3 S hS).1
    exact (startCondition_of_startHypotheses (𝒮 := 𝒮') hfin hdim
      (startHypotheses_of_noDagger F u (h3 S hS).2)).of_iso u.symm
  · intro T' hT'
    obtain ⟨S, hS, hc⟩ := hconn _ (simple_objPreimage F T')
    refine ⟨F.obj S, ⟨S, hS, rfl⟩, connected_of_noDagger (hNC _ _ ?_ hT') ?_⟩
    · have := h𝒮simple S hS
      exact simple_obj F S
    · exact connectedNoDagger_map F (Iso.refl _) (F.objObjPreimageIso T') hc

/-- **[Thi, Lemma 2.6] together with [Thi, Theorem 1.2].** Under the hypotheses of `hypotheses_of_equivalence`, for all
`n ≥ 4`, the closure `G_{F(X),n}` of the image of the braid group on `n` strands contains all unitary
endomorphisms of `F(X)^{⊗ n}` which act with determinant one on the spaces `V(T, n) = Hom(T, F(X)^{⊗ n})`.
Here, `n = n' + 4`. -/
theorem sUnitary_subset_braidClosure_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ T : D, Simple T → ∃ S : D, 𝒮 S ∧ ConnectedNoDagger X S T) (h4 : FourStrands X) (n : ℕ) :
    SUnitary (rp (F.obj X) (𝟙_ C) (n + 4)) ⊆ braidClosure (F.obj X) n := by
  obtain ⟨hX, hselfC, hNC, hoccC, hsimpleC, h3C, h4C, hconnC⟩ :=
    hypotheses_of_equivalence F X hself hN hocc 𝒮 h𝒮simple h3 hconn h4
  exact sUnitary_subset_braidClosure (F.obj X) hselfC hNC hoccC _ hsimpleC h3C h4C hconnC n

/-- **[Thi, Lemma 2.6] together with [Thi, Theorem 1.2], identity component.** Under the hypotheses of
`hypotheses_of_equivalence`, for all `n ≥ 4`, the identity component of `G_{F(X),n}` consists of the unitary
endomorphisms of `F(X)^{⊗ n}` which act with determinant one on all spaces `V(T, n)`. Here, `n = n' + 4`. -/
theorem connectedComponentIn_braidClosure_eq_of_equivalence (X : D) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : D, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : D, Simple T → ∃ f : T ⟶ rp X (𝟙_ D) 3, f ≠ 0) (𝒮 : D → Prop)
    (h𝒮simple : ∀ S : D, 𝒮 S → Simple S)
    (h3 : ∀ S : D, 𝒮 S → 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ D) 3) ∧ StartHypothesesNoDagger X S)
    (hconn : ∀ T : D, Simple T → ∃ S : D, 𝒮 S ∧ ConnectedNoDagger X S T) (h4 : FourStrands X) (n : ℕ) :
    connectedComponentIn (braidClosure (F.obj X) n) (𝟙 _) = SUnitary (rp (F.obj X) (𝟙_ C) (n + 4)) := by
  obtain ⟨hX, hselfC, hNC, hoccC, hsimpleC, h3C, h4C, hconnC⟩ :=
    hypotheses_of_equivalence F X hself hN hocc 𝒮 h𝒮simple h3 hconn h4
  exact connectedComponentIn_braidClosure_eq (F.obj X) hselfC hNC hoccC _ hsimpleC h3C h4C hconnC n

end Unitary

/-! ### Semisimplicity -/

section Semisimple

/-- Let `𝒜` be a set of endomorphisms of a finite-dimensional complex inner product space which preserve the
inner product. If `U ≤ W` are `𝒜`-invariant subspaces, then `U` has an `𝒜`-invariant complement in `W`. -/
theorem exists_invariant_compl_of_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (𝒜 : Set (Module.End ℂ E))
    (h𝒜 : ∀ A ∈ 𝒜, ∀ x y, inner ℂ (A x) (A y) = inner ℂ x y) {U W : Submodule ℂ E} (hUW : U ≤ W)
    (hU : ∀ A ∈ 𝒜, ∀ x ∈ U, A x ∈ U) (hW : ∀ A ∈ 𝒜, ∀ x ∈ W, A x ∈ W) :
    ∃ U' : Submodule ℂ E, U' ≤ W ∧ Disjoint U U' ∧ U ⊔ U' = W ∧ ∀ A ∈ 𝒜, ∀ x ∈ U', A x ∈ U' := by
  refine ⟨Uᗮ ⊓ W, inf_le_right, U.orthogonal_disjoint.mono_right inf_le_left, ?_, ?_⟩
  · rw [← sup_inf_assoc_of_le _ hUW, Submodule.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq]
  · rintro A hA x ⟨hxU, hxW⟩
    refine ⟨?_, hW A hA x hxW⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    have hinj : Function.Injective (A.restrict (hU A hA)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 : A z = 0 := congrArg Subtype.val hz
      have h1 := h𝒜 A hA z z
      rw [h0, inner_zero_left, eq_comm, inner_self_eq_zero] at h1
      exact Subtype.ext h1
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨u, hu⟩
    have hz' : A z = u := congrArg Subtype.val hz
    rw [← hz', h𝒜 A hA]
    exact Submodule.inner_right_of_mem_orthogonal z.2 hxU

/-- The same as `exists_invariant_compl_of_isometry` for a space with a linear isomorphism `Ξ` to a
finite-dimensional complex inner product space, such that `Ξ A Ξ⁻¹` preserves the inner product for all
`A ∈ 𝒜`. -/
theorem exists_invariant_compl_of_equiv {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (Ξ : V ≃ₗ[ℂ] E) (𝒜 : Set (Module.End ℂ V))
    (h𝒜 : ∀ A ∈ 𝒜, ∀ x y, inner ℂ (Ξ.conj A x) (Ξ.conj A y) = inner ℂ x y) {U W : Submodule ℂ V}
    (hUW : U ≤ W) (hU : ∀ A ∈ 𝒜, ∀ x ∈ U, A x ∈ U) (hW : ∀ A ∈ 𝒜, ∀ x ∈ W, A x ∈ W) :
    ∃ U' : Submodule ℂ V, U' ≤ W ∧ Disjoint U U' ∧ U ⊔ U' = W ∧ ∀ A ∈ 𝒜, ∀ x ∈ U', A x ∈ U' := by
  let o := Submodule.orderIsoMapComap Ξ
  have hinv : ∀ (Y : Submodule ℂ V), (∀ A ∈ 𝒜, ∀ x ∈ Y, A x ∈ Y) →
      ∀ A ∈ Ξ.conj '' 𝒜, ∀ x ∈ o Y, A x ∈ o Y := by
    rintro Y hY _ ⟨A, hA, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact ⟨A y, hY A hA y hy, rfl⟩
  obtain ⟨U'', hle, hdis, hsup, hinv''⟩ := exists_invariant_compl_of_isometry (Ξ.conj '' 𝒜)
    (by rintro _ ⟨A, hA, rfl⟩; exact h𝒜 A hA) (o.monotone hUW) (hinv U hU) (hinv W hW)
  refine ⟨o.symm U'', ?_, ?_, ?_, ?_⟩
  · rw [← o.le_iff_le, OrderIso.apply_symm_apply]
    exact hle
  · rw [← disjoint_map_orderIso_iff o, OrderIso.apply_symm_apply]
    exact hdis
  · apply o.injective
    rw [o.map_sup, OrderIso.apply_symm_apply, hsup]
  · intro A hA x hx
    have hx' : Ξ x ∈ U'' := hx
    change Ξ (A x) ∈ U''
    have := hinv'' (Ξ.conj A) ⟨A, hA, rfl⟩ (Ξ x) hx'
    rwa [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this

end Semisimple

section SemisimpleTransport

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C]
  [RigidCategory C] [IsFusion ℂ C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

include F in
/-- **[Thi, Lemma 2.6 (1)], semisimplicity of `V(T, n)`.** Let `T` be a simple object of `D`. If `U ≤ W` are
subspaces of `V(T, n) = Hom(T, X^{⊗ n})` which are invariant under the braid group on `n` strands, then `U` has
an invariant complement in `W`. Here, `n = n' + 2`. -/
theorem exists_braid_invariant_compl {X T : D} [Simple T] (n : ℕ)
    {U W : Submodule ℂ (T ⟶ rp X (𝟙_ D) (n + 2))} (hUW : U ≤ W)
    (hU : ∀ h, IsBraid X n h → ∀ f ∈ U, f ≫ h ∈ U) (hW : ∀ h, IsBraid X n h → ∀ f ∈ W, f ≫ h ∈ W) :
    ∃ U' : Submodule ℂ (T ⟶ rp X (𝟙_ D) (n + 2)), U' ≤ W ∧ Disjoint U U' ∧ U ⊔ U' = W ∧
      ∀ h, IsBraid X n h → ∀ f ∈ U', f ≫ h ∈ U' := by
  have hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    IsWeakMultifusion.finiteDimensional_hom X Y
  obtain ⟨ι, _, _, ⟨𝒮⟩⟩ := exists_simpleFamily (C := C)
  obtain ⟨R, ⟨u⟩⟩ := 𝒮.exhaust (F.obj T) (simple_obj F T)
  let P := rp (F.obj X) (𝟙_ C) (n + 2)
  let _ : NormedAddCommGroup (𝒮.S R ⟶ P) := (core 𝒮 R P).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (𝒮.S R ⟶ P) := InnerProductSpace.ofCore (core 𝒮 R P).toCore
  have := hfin (𝒮.S R) P
  let Θ := homTransport F u (tensorPowIso F X (n + 2))
  let 𝒜 : Set (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2))) :=
    {A | ∃ h, IsBraid X n h ∧ A = Linear.rightComp ℂ T h}
  have hiso : ∀ A ∈ 𝒜, ∀ x y, inner ℂ (Θ.conj A x) (Θ.conj A y) = inner ℂ x y := by
    rintro _ ⟨h, hh, rfl⟩ x y
    have e1 : Θ.conj (Linear.rightComp ℂ T h) =
        Linear.rightComp ℂ (𝒮.S R) (mapEnd F (tensorPowIso F X (n + 2)) h) :=
      endTransport_rightComp F u _ h
    rw [e1]
    obtain ⟨hu1, -⟩ := unitary_braid (isBraid_mapEnd F hh)
    change scal 𝒮 R ((y ≫ _) ≫ dag (x ≫ _)) = scal 𝒮 R (y ≫ dag x)
    rw [Dagger.dag_comp, Category.assoc, reassoc_of% hu1]
  obtain ⟨U', h1, h2, h3, h4⟩ := exists_invariant_compl_of_equiv Θ 𝒜 hiso hUW
    (by rintro _ ⟨h, hh, rfl⟩ f hf; exact hU h hh f hf)
    (by rintro _ ⟨h, hh, rfl⟩ f hf; exact hW h hh f hf)
  exact ⟨U', h1, h2, h3, fun h hh f hf => h4 _ ⟨h, hh, rfl⟩ f hf⟩

include F in
/-- **[Thi, Lemma 2.6 (1)], semisimplicity of `End(V(T, n))`.** Let `T` be a simple object of `D`. The braid group
acts on `End(V(T, n))` by conjugation, where a braid `h` with inverse `h'` acts by `conjBy T h h'`. If `U ≤ W`
are invariant subspaces of `End(V(T, n))`, then `U` has an invariant complement in `W`. Here, `n = n' + 2`. -/
theorem exists_conj_invariant_compl {X T : D} [Simple T] (n : ℕ)
    {U W : Submodule ℂ (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2)))} (hUW : U ≤ W)
    (hU : ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ U, conjBy T h h' Z ∈ U)
    (hW : ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ W, conjBy T h h' Z ∈ W) :
    ∃ U' : Submodule ℂ (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2))), U' ≤ W ∧ Disjoint U U' ∧ U ⊔ U' = W ∧
      ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ U', conjBy T h h' Z ∈ U' := by
  have hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    IsWeakMultifusion.finiteDimensional_hom X Y
  obtain ⟨ι, _, _, ⟨𝒮⟩⟩ := exists_simpleFamily (C := C)
  obtain ⟨R, ⟨u⟩⟩ := 𝒮.exhaust (F.obj T) (simple_obj F T)
  obtain ⟨B⟩ := exists_onb 𝒮 hfin (rp (F.obj X) (𝟙_ C) (n + 2))
  let K := Fin (Module.finrank ℂ (𝒮.S R ⟶ rp (F.obj X) (𝟙_ C) (n + 2)))
  let _ : NormedAddCommGroup (Matrix K K ℂ) :=
    Matrix.toMatrixNormedAddCommGroup K (1 : Matrix K K ℂ) Matrix.PosDef.one
  let _ : InnerProductSpace ℂ (Matrix K K ℂ) :=
    Matrix.toMatrixInnerProductSpace K (1 : Matrix K K ℂ) Matrix.PosSemidef.one
  let Ξ := (endTransport F u (tensorPowIso F X (n + 2))).trans (B.toMat R)
  let 𝒜 : Set (Module.End ℂ (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2)))) :=
    {A | ∃ h h', IsBraid X n h ∧ h ≫ h' = 𝟙 _ ∧ A = conjBy T h h'}
  have hiso : ∀ A ∈ 𝒜, ∀ x y, inner ℂ (Ξ.conj A x) (Ξ.conj A y) = inner ℂ x y := by
    rintro _ ⟨h, h', hh, hh', rfl⟩ x y
    set M := B.mat (mapEnd F (tensorPowIso F X (n + 2)) h) R with hM
    have e1 : ∀ x, Ξ.conj (conjBy T h h') x = M * x * star M := by
      intro x
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, endTransport_conjBy, mapEnd_eq_dag F hh hh',
        ← conjEnd_eq_conjBy, B.toMat_conjEnd]
      congr 2
      exact Ξ.apply_symm_apply x
    obtain ⟨hu1, hu2⟩ := unitary_braid (isBraid_mapEnd F hh)
    have hMu := mat_star_mul B hu1 hu2
    have hMM : star M * M = 1 := by
      have := congrFun (Unitary.mem_iff.mp hMu).1 R
      simpa using this
    rw [e1, e1]
    change ((M * y * star M) * 1 * star (M * x * star M)).trace = (y * 1 * star x).trace
    have e2 : (M * y * star M) * 1 * star (M * x * star M) = M * (y * star x) * star M := by
      simp only [Matrix.mul_one, star_mul, star_star]
      calc M * y * star M * (M * (star x * star M)) = M * y * (star M * M) * (star x * star M) := by
            simp only [Matrix.mul_assoc]
        _ = M * (y * star x) * star M := by
            rw [hMM, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [e2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨U', h1, h2, h3, h4⟩ := exists_invariant_compl_of_equiv Ξ 𝒜 hiso hUW
    (by rintro _ ⟨h, h', hh, hh', rfl⟩ Z hZ; exact hU h h' hh hh' Z hZ)
    (by rintro _ ⟨h, h', hh, hh', rfl⟩ Z hZ; exact hW h h' hh hh' Z hZ)
  exact ⟨U', h1, h2, h3, fun h h' hh hh' Z hZ => h4 _ ⟨h, h', hh, hh', rfl⟩ Z hZ⟩

include F in
/-- **[Thi, Lemma 2.6 (1)], semisimplicity of `𝔰𝔩(V(T, n))`.** Let `T` be a simple object of `D`. Every subspace `U`
of `𝔰𝔩(V(T, n))` which is invariant under conjugation by the braid group has an invariant complement in
`𝔰𝔩(V(T, n))`. Here, `n = n' + 2`. -/
theorem exists_conj_invariant_compl_sl {X T : D} [Simple T] (n : ℕ)
    {U : Submodule ℂ (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2)))}
    (hU0 : ∀ Z ∈ U, LinearMap.trace ℂ _ Z = 0)
    (hU : ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ U, conjBy T h h' Z ∈ U) :
    ∃ U' : Submodule ℂ (Module.End ℂ (T ⟶ rp X (𝟙_ D) (n + 2))),
      (∀ Z ∈ U', LinearMap.trace ℂ _ Z = 0) ∧ Disjoint U U' ∧
      (∀ Z, LinearMap.trace ℂ _ Z = 0 → Z ∈ U ⊔ U') ∧
      ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ U', conjBy T h h' Z ∈ U' := by
  have hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    IsWeakMultifusion.finiteDimensional_hom X Y
  have : FiniteDimensional ℂ (T ⟶ rp X (𝟙_ D) (n + 2)) :=
    Module.Finite.equiv (homTransport F (Iso.refl _) (tensorPowIso F X (n + 2))).symm
  let W := LinearMap.ker (LinearMap.trace ℂ (T ⟶ rp X (𝟙_ D) (n + 2)))
  have hW : ∀ h h', IsBraid X n h → h ≫ h' = 𝟙 _ → ∀ Z ∈ W, conjBy T h h' Z ∈ W := by
    intro h h' _ hh' Z hZ
    rw [LinearMap.mem_ker] at hZ ⊢
    have e : Linear.rightComp ℂ T h' ∘ₗ Linear.rightComp ℂ T h = LinearMap.id := by
      ext f
      change (f ≫ h) ≫ h' = f
      rw [Category.assoc, hh', Category.comp_id]
    change LinearMap.trace ℂ _ (Linear.rightComp ℂ T h ∘ₗ (Z ∘ₗ Linear.rightComp ℂ T h')) = 0
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, e, LinearMap.comp_id, hZ]
  obtain ⟨U', h1, h2, h3, h4⟩ := exists_conj_invariant_compl F n (W := W) (fun Z hZ => hU0 Z hZ) hU hW
  refine ⟨U', fun Z hZ => h1 hZ, h2, fun Z hZ => ?_, h4⟩
  rw [h3]
  exact hZ

end SemisimpleTransport

end TensorCategory.BraidingUniversality
