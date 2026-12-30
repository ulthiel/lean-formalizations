/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.IdentityComponent
public import Ulthiel.LinearAlgebra.UnitaryGroup.Conjugation
public import Ulthiel.TensorCategory.UnitaryRibbon
public import Ulthiel.TensorCategory.Vafa
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Braiding universality

Let `X` be a self-dual simple object of a unitary braided fusion category. [Thi26, Theorem 1.2] is a criterion,
in terms of the braid groups on three and four strands, for the closures `G_{X,n}` of the images of the braid
groups to contain the special unitary groups `SU(V(T, n))` of the spaces `V(T, n) = Hom(T, X^{⊗ n})`
independently, for all `n ≥ 4`. The theorem has two forms: `sUnitary_subset_braidClosure` states that `G_{X,n}`
contains `∏_T SU(V(T, n))`, and `connectedComponentIn_braidClosure_eq` that the identity component of `G_{X,n}` is
equal to it. The conditions of the theorem are `StartCondition`, `Connected` and `FourStrands`.

[Thi26, Lemma 2.5] (`mem_braidClosureThree_of_startHypotheses`) is a criterion for condition (1) of the theorem
in terms of the representations of the braid group on three strands (`StartHypotheses`).

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory Matrix
open scoped Matrix.Norms.L2Operator Pointwise

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]

/-- The action of an endomorphism of `P` on `End(Hom(T, P))` by conjugation. This is conjugation if the
endomorphism is unitary. -/
def conjEnd [Dagger C] (T : C) {P : C} (h : P ⟶ P) : Module.End ℂ (T ⟶ P) →ₗ[ℂ] Module.End ℂ (T ⟶ P) where
  toFun Z := Linear.rightComp ℂ T h ∘ₗ Z ∘ₗ Linear.rightComp ℂ T (dag h)
  map_add' Y Z := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c Z := by rw [LinearMap.smul_comp, LinearMap.comp_smul]; rfl

/-! ### Coordinates -/

section Coordinates

variable [Dagger C] {ι : Type} [Fintype ι] [DecidableEq ι] {𝒮 : SimpleFamily C ι} {P : C} {k : ι → Type}
  [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] (B : ONB 𝒮 P k)

/-- The basis of `Hom(T, P)`. -/
def ONB.basis (T : ι) : Module.Basis (k T) ℂ (𝒮.S T ⟶ P) := Module.Basis.ofEquivFun (B.coord T)

theorem ONB.basis_apply (T : ι) (a : k T) : B.basis T a = B.f T a := by
  simp only [ONB.basis, Module.Basis.coe_ofEquivFun]
  change ∑ b, (Pi.single a 1 : k T → ℂ) b • B.f T b = _
  simp [Pi.single_apply]

/-- The matrix of an endomorphism of `Hom(T, P)`. -/
def ONB.toMat (T : ι) : Module.End ℂ (𝒮.S T ⟶ P) ≃ₗ[ℂ] Matrix (k T) (k T) ℂ :=
  LinearMap.toMatrix (B.basis T) (B.basis T)

theorem ONB.toMat_rightComp (T : ι) (u : P ⟶ P) : B.toMat T (Linear.rightComp ℂ (𝒮.S T) u) = B.mat u T := by
  ext x y
  rw [ONB.toMat, LinearMap.toMatrix_apply, ONB.basis_apply]
  change scal 𝒮 T ((B.f T y ≫ u) ≫ dag (B.f T x)) = _
  rw [Category.assoc]
  rfl

theorem ONB.toMat_comp (T : ι) (Y Z : Module.End ℂ (𝒮.S T ⟶ P)) :
    B.toMat T (Y ∘ₗ Z) = B.toMat T Y * B.toMat T Z :=
  LinearMap.toMatrix_comp _ _ _ _ _

theorem ONB.trace_toMat (T : ι) (Z : Module.End ℂ (𝒮.S T ⟶ P)) :
    (B.toMat T Z).trace = LinearMap.trace ℂ _ Z :=
  (LinearMap.trace_eq_matrix_trace ℂ (B.basis T) Z).symm

theorem ONB.toMat_conjEnd (T : ι) (h : P ⟶ P) (Z : Module.End ℂ (𝒮.S T ⟶ P)) :
    B.toMat T (conjEnd (𝒮.S T) h Z) = B.mat h T * B.toMat T Z * star (B.mat h T) := by
  change B.toMat T (_ ∘ₗ _ ∘ₗ _) = _
  rw [B.toMat_comp, B.toMat_comp, B.toMat_rightComp, B.toMat_rightComp, B.mat_dag, mul_assoc]
  rfl

include B in
theorem ONB.card_eq (T : ι) : Fintype.card (k T) = Module.finrank ℂ (𝒮.S T ⟶ P) :=
  (Module.finrank_eq_card_basis (B.basis T)).symm

end Coordinates

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [Dagger C] [UnitaryMonoidal C] [UnitaryBraided C]

/-! ### The assumptions -/

/-- The hypotheses of [Thi26, Lemma 2.5] for a simple object `S`, with `V = Hom(S, X^{⊗ 3})`: the image of the braid group
in `PU(V)` is infinite, the representation `𝔰𝔩(V)` is irreducible, and there is no nonzero morphism from `𝔰𝔩(V)`
to `End(Hom(T, X^{⊗ 3}))` for the simple objects `T` which are not isomorphic to `S`. -/
structure StartHypotheses (X S : C) : Prop where
  infinite : ((fun h => Submodule.span ℂ {Linear.rightComp ℂ S h}) '' {h | IsBraid X 1 h}).Infinite
  irreducible : ∀ U : Submodule ℂ (Module.End ℂ (S ⟶ rp X (𝟙_ C) 3)),
    (∀ Z ∈ U, LinearMap.trace ℂ _ Z = 0) → (∀ h, IsBraid X 1 h → ∀ Z ∈ U, conjEnd S h Z ∈ U) →
    U = ⊥ ∨ ∀ Z, LinearMap.trace ℂ _ Z = 0 → Z ∈ U
  isolated : ∀ T : C, Simple T → IsEmpty (T ≅ S) →
    ∀ φ : Module.End ℂ (S ⟶ rp X (𝟙_ C) 3) →ₗ[ℂ] Module.End ℂ (T ⟶ rp X (𝟙_ C) 3),
    (∀ h, IsBraid X 1 h → ∀ Z, LinearMap.trace ℂ _ Z = 0 → φ (conjEnd S h Z) = conjEnd T h (φ Z)) →
    ∀ Z, LinearMap.trace ℂ _ Z = 0 → φ Z = 0

/-- Condition (3) (Separation) of [Thi26, Theorem 1.2]: the spaces `V(T, 4) = Hom(T, X^{⊗ 4})` are irreducible and pairwise
non-isomorphic as representations of the braid group on four strands. -/
structure FourStrands (X : C) : Prop where
  irreducible : ∀ T : C, Simple T → ∀ U : Submodule ℂ (T ⟶ rp X (𝟙_ C) 4),
    (∀ h, IsBraid X 2 h → ∀ f ∈ U, f ≫ h ∈ U) → U = ⊥ ∨ U = ⊤
  nonisomorphic : ∀ T R : C, Simple T → Simple R → IsEmpty (T ≅ R) →
    ∀ e : (R ⟶ rp X (𝟙_ C) 4) ≃ₗ[ℂ] (T ⟶ rp X (𝟙_ C) 4), ¬∀ h, IsBraid X 2 h → ∀ f, e (f ≫ h) = e f ≫ h

/-- Condition (2) (Connection) of [Thi26, Theorem 1.2] for `S` and `T`: there is a morphism `g : T → S ⊗ X` such that, for the
map `V(S, 3) → V(T, 4)`, `f ↦ g ≫ (f ▷ X)`, the image of `V(S, 3)` under `σ_3` is not orthogonal to `V(S, 3)`. In
particular, `g ≠ 0`, so `T` occurs in `S ⊗ X`. -/
def Connected (X S T : C) : Prop :=
  ∃ (g : T ⟶ S ⊗ X) (f f' : S ⟶ rp X (𝟙_ C) 3),
    (g ≫ f ▷ X) ≫ gen X (𝟙_ C) 2 (Fin.last 2) ≫ dag (g ≫ f' ▷ X) ≠ 0

variable (X) in
/-- The closure `G_{X,3}` of the image of the braid group on three strands. -/
def braidClosureThree : Set (rp X (𝟙_ C) 3 ⟶ rp X (𝟙_ C) 3) :=
  closure {h | IsBraid X 1 h}

/-- Condition (1) (Start) of [Thi26, Theorem 1.2] for a simple object `S`: the space `V(S, 3) = Hom(S, X^{⊗ 3})` is of
dimension at least three, and `G_{X,3}` contains `SU(V(S, 3))`, acting trivially on `V(T, 3)` for all simple
objects `T` which are not isomorphic to `S`. -/
structure StartCondition (X S : C) : Prop where
  dim : 3 ≤ Module.finrank ℂ (S ⟶ rp X (𝟙_ C) 3)
  contains : ∀ u : rp X (𝟙_ C) 3 ⟶ rp X (𝟙_ C) 3, u ≫ dag u = 𝟙 _ → dag u ≫ u = 𝟙 _ →
    LinearMap.det (Linear.rightComp ℂ S u) = 1 →
    (∀ T : C, Simple T → IsEmpty (T ≅ S) → ∀ f : T ⟶ rp X (𝟙_ C) 3, f ≫ u = f) →
    u ∈ braidClosureThree X

theorem StartCondition.of_iso {X S R : C} (e : S ≅ R) (h : StartCondition X S) : StartCondition X R where
  dim := by
    let E : (S ⟶ rp X (𝟙_ C) 3) ≃ₗ[ℂ] (R ⟶ rp X (𝟙_ C) 3) :=
      { toFun := fun f => e.inv ≫ f
        map_add' := by simp
        map_smul' := by simp
        invFun := fun f => e.hom ≫ f
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← E.finrank_eq]
    exact h.dim
  contains u h1 h2 hdet htriv := by
    refine h.contains u h1 h2 ?_ fun T hT hiso => htriv T hT ⟨fun f => hiso.false (f ≪≫ e.symm)⟩
    rw [det_rightComp_of_iso e u]
    exact hdet

/-! ### The proof -/

section Proof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝒮 : SimpleFamily C ι} {X : C} {k : ι → Type}
  [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)]

theorem unitary_braid {n : ℕ} {h : rp X (𝟙_ C) (n + 2) ⟶ rp X (𝟙_ C) (n + 2)} (hh : IsBraid X n h) :
    h ≫ dag h = 𝟙 _ ∧ dag h ≫ h = 𝟙 _ := by
  induction hh with
  | id => simp [dag_id]
  | gen i => rw [dag_gen]; exact ⟨gen_comp_genInv X _ _ _, genInv_comp_gen X _ _ _⟩
  | genInv i =>
    rw [← dag_gen, Dagger.dag_dag, dag_gen]
    exact ⟨genInv_comp_gen X _ _ _, gen_comp_genInv X _ _ _⟩
  | comp _ _ h1 h2 =>
    rw [Dagger.dag_comp]
    constructor
    · calc _ = _ ≫ (_ ≫ dag _) ≫ dag _ := by simp only [Category.assoc]; rfl
        _ = _ := by rw [h2.1, Category.id_comp, h1.1]
    · calc _ = dag _ ≫ (dag _ ≫ _) ≫ _ := by simp only [Category.assoc]; rfl
        _ = _ := by rw [h1.2, Category.id_comp, h2.2]

/-- The closure of the image of the braid group on three strands. -/
def threeGroup (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) : ClosedUnitaryGroup (Fam k) :=
  generated (Set.range fun i => B.mat (gen X (𝟙_ C) 1 i)) (by
    rintro _ ⟨i, rfl⟩
    exact mat_star_mul _ (unitary_braid (IsBraid.gen i)).1 (unitary_braid (IsBraid.gen i)).2)

theorem mat_mem_threeGroup (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) {h : rp X (𝟙_ C) 3 ⟶ rp X (𝟙_ C) 3}
    (hh : IsBraid X 1 h) : B.mat h ∈ (threeGroup B).carrier := by
  refine subset_closure ?_
  change B.mat h ∈ Submonoid.closure _
  induction hh with
  | id => rw [B.mat_id]; exact Submonoid.one_mem _
  | gen i => exact Submonoid.subset_closure (Or.inl ⟨i, rfl⟩)
  | genInv i =>
    refine Submonoid.subset_closure (Or.inr ⟨i, ?_⟩)
    rw [← B.mat_dag, ← dag_gen, Dagger.dag_dag]
  | comp _ _ hf hg => rw [B.mat_comp]; exact Submonoid.mul_mem _ hg hf

theorem mem_braidClosureThree_iff (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) (u : rp X (𝟙_ C) 3 ⟶ rp X (𝟙_ C) 3) :
    u ∈ braidClosureThree X ↔ B.mat u ∈ (threeGroup B).carrier := by
  constructor
  · intro hu
    have h := map_mem_closure (continuous_mat B) hu fun h hh => mat_mem_threeGroup B hh
    exact (threeGroup B).isClosed.closure_eq.le h
  · intro hu
    have h : B.ofMat (B.mat u) ∈ closure {h | IsBraid X 1 h} := by
      refine map_mem_closure (continuous_ofMat B) hu fun M hM => ?_
      change IsBraid X 1 (B.ofMat M)
      have hM' : M ∈ Submonoid.closure ((Set.range fun i => B.mat (gen X (𝟙_ C) 1 i)) ∪
          star (Set.range fun i => B.mat (gen X (𝟙_ C) 1 i))) := hM
      clear hM
      induction hM' using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩ | ⟨i, hi⟩
        · rw [B.ofMat_mat]; exact IsBraid.gen i
        · have hy : y = B.mat (genInv X (𝟙_ C) 1 i) := by
            rw [← dag_gen, B.mat_dag]
            exact (congrArg star hi).symm ▸ (star_star y).symm
          rw [hy, B.ofMat_mat]; exact IsBraid.genInv i
      | one => rw [← B.mat_id, B.ofMat_mat]; exact IsBraid.id
      | mul a b _ _ ha hb =>
        have : a * b = B.mat (B.ofMat b ≫ B.ofMat a) := by
          rw [B.mat_comp, B.mat_ofMat, B.mat_ofMat]
        rw [this, B.ofMat_mat]
        exact IsBraid.comp hb ha
    rwa [B.ofMat_mat] at h

theorem ONB.comp_eq_of_mat_eq_one {P : C} (B : ONB 𝒮 P k) {u : P ⟶ P} {R : ι} (hR : B.mat u R = 1)
    (f : 𝒮.S R ⟶ P) : f ≫ u = f := by
  have hb : ∀ b, B.f R b ≫ u = B.f R b := by
    intro b
    rw [B.f_comp, hR]
    simp [Matrix.one_apply]
  conv_lhs => rw [B.expand f]
  simp only [Preadditive.sum_comp, Linear.smul_comp, hb]
  exact (B.expand f).symm

theorem ONB.mat_eq_one_of_comp {P : C} (B : ONB 𝒮 P k) {u : P ⟶ P} {R : ι}
    (h : ∀ b, B.f R b ≫ u = B.f R b) : B.mat u R = 1 := by
  ext a b
  rw [B.mat_apply, ← Category.assoc, h, B.ortho, Matrix.one_apply]
  by_cases hab : b = a
  · subst hab; simp [scal_id]
  · simp [hab, Ne.symm hab]

/-- Condition (1) gives the matrices of trace zero on `V(S, 3)` in the complexified Lie algebra of `G_{X,3}`. -/
theorem single_mem_threeGroup_of_start (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) {S : ι}
    (hS : StartCondition X (𝒮.S S)) {a b : k S} (hab : a ≠ b) :
    (Pi.single S (Matrix.single a b 1) : Fam k) ∈ (threeGroup B).lieAlgebraC := by
  let G := threeGroup B
  -- families which are special unitary on `S` and the identity elsewhere lie in the group
  have hSU : ∀ U : Fam k, U S ∈ SU (k S) → (∀ R, R ≠ S → U R = 1) → U ∈ G.carrier := by
    intro U hU hU1
    have hUu : U ∈ unitary (Fam k) := by
      rw [Unitary.mem_iff]
      constructor <;> funext R <;> by_cases hR : R = S
      · subst hR; exact (Unitary.mem_iff.mp hU.1).1
      · simp [hU1 R hR]
      · subst hR; exact (Unitary.mem_iff.mp hU.1).2
      · simp [hU1 R hR]
    have hmat : B.mat (B.ofMat U) = U := B.mat_ofMat U
    have h1 : B.ofMat U ≫ dag (B.ofMat U) = 𝟙 _ := by
      apply B.matEquiv.injective
      change B.mat _ = B.mat _
      rw [B.mat_comp, B.mat_dag, hmat, B.mat_id]
      exact (Unitary.mem_iff.mp hUu).1
    have h2 : dag (B.ofMat U) ≫ B.ofMat U = 𝟙 _ := by
      apply B.matEquiv.injective
      change B.mat _ = B.mat _
      rw [B.mat_comp, B.mat_dag, hmat, B.mat_id]
      exact (Unitary.mem_iff.mp hUu).2
    have hdet : LinearMap.det (Linear.rightComp ℂ (𝒮.S S) (B.ofMat U)) = 1 := by
      have := det_post B (B.ofMat U) S
      rw [hmat] at this
      exact this.trans hU.2
    have htriv : ∀ T : C, Simple T → IsEmpty (T ≅ 𝒮.S S) → ∀ f : T ⟶ rp X (𝟙_ C) 3,
        f ≫ B.ofMat U = f := by
      intro T hT hiso f
      obtain ⟨R, ⟨e⟩⟩ := 𝒮.exhaust T hT
      have hRS : R ≠ S := by
        rintro rfl
        exact hiso.false e
      have h := B.comp_eq_of_mat_eq_one (u := B.ofMat U) (by rw [hmat]; exact hU1 R hRS) (e.inv ≫ f)
      calc f ≫ B.ofMat U = e.hom ≫ (e.inv ≫ f) ≫ B.ofMat U := by simp
        _ = f := by rw [h, e.hom_inv_id_assoc]
    have hmem := hS.contains _ h1 h2 hdet htriv
    rw [mem_braidClosureThree_iff B] at hmem
    rwa [hmat] at hmem
  have key : ∀ z : Matrix (k S) (k S) ℂ, star z = -z → z.trace = 0 →
      (Pi.single S z : Fam k) ∈ G.lieAlgebra := by
    intro z hz ht
    have hs : star (Pi.single S z : Fam k) = -Pi.single S z := by
      funext R
      by_cases hR : R = S
      · subst hR; simp [hz]
      · simp [Pi.single_eq_of_ne hR]
    refine ⟨hs, fun t => hSU _ ?_ fun R hR => ?_⟩
    · let _ : ∀ R, NormedAlgebra ℚ (Matrix (k R) (k R) ℂ) := fun R => .restrictScalars ℚ ℝ _
      rw [Pi.coe_exp]
      refine exp_mem_SU ?_ ?_
      · rw [Pi.smul_apply, Pi.single_eq_same, star_smul, hz, star_trivial, smul_neg]
      · simp [ht]
    · let _ : ∀ R, NormedAlgebra ℚ (Matrix (k R) (k R) ℂ) := fun R => .restrictScalars ℚ ℝ _
      rw [Pi.coe_exp]
      simp [Pi.single_eq_of_ne hR]
  have h1 := G.subset_lieAlgebraC (key (Matrix.single a b 1 - Matrix.single b a 1) (by
    simp [star_eq_conjTranspose]) (by simp [Matrix.trace_single_eq_of_ne, hab, hab.symm]))
  have h2 := G.subset_lieAlgebraC (key (Matrix.single a b Complex.I + Matrix.single b a Complex.I) (by
    simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_single, Complex.star_def,
      Complex.conj_I, ← single_neg]
    abel) (by simp [Matrix.trace_single_eq_of_ne, hab, hab.symm]))
  have e3 : (Pi.single S (Matrix.single a b 1) : Fam k) =
      (2 : ℂ)⁻¹ • ((Pi.single S (Matrix.single a b 1 - Matrix.single b a 1) : Fam k) + (-Complex.I) •
        (Pi.single S (Matrix.single a b Complex.I + Matrix.single b a Complex.I) : Fam k)) := by
    rw [← Pi.single_smul, ← Pi.single_add, ← Pi.single_smul]
    congr 1
    rw [smul_add (-Complex.I), Matrix.smul_single, Matrix.smul_single, smul_eq_mul, neg_mul,
      Complex.I_mul_I, neg_neg, sub_add_add_cancel, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [e3]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))

/-- The matrices of trace zero for three strands. -/
theorem single_mem_threeGroup (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) {S : ι} (hS : StartHypotheses X (𝒮.S S))
    (Z : Matrix (k S) (k S) ℂ) (hZ : Z.trace = 0) :
    (Pi.single S Z : Fam k) ∈ (threeGroup B).lieAlgebraC := by
  have hD : B.mat '' {h | IsBraid X 1 h} ⊆ (threeGroup B).carrier := by
    rintro _ ⟨h, hh, rfl⟩
    exact mat_mem_threeGroup B hh
  have hns : ∃ Z ∈ (threeGroup B).lieAlgebra, Z S ∉ Submodule.span ℂ {(1 : Matrix (k S) (k S) ℂ)} := by
    refine exists_not_scalar _ S hD ?_
    -- the image is infinite
    have hinj : Function.Injective (Submodule.map (B.toMat S).toLinearMap) :=
      Submodule.map_injective_of_injective (B.toMat S).injective
    have h := hS.infinite.image (f := Submodule.map (B.toMat S).toLinearMap) hinj.injOn
    rw [Set.image_image] at h ⊢
    convert h using 2 with h'
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    exact (B.toMat_rightComp S _).symm
  -- the space `V(S, 3)` is of dimension at least two, since otherwise all matrices are scalars
  have hcard : 2 ≤ Fintype.card (k S) := by
    by_contra hlt
    have : Subsingleton (k S) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨Y, -, hY⟩ := hns
    apply hY
    rcases isEmpty_or_nonempty (k S) with hE | ⟨⟨a⟩⟩
    · have : Y S = 0 := by ext i; exact isEmptyElim i
      rw [this]; exact Submodule.zero_mem _
    · refine Submodule.mem_span_singleton.mpr ⟨Y S a a, ?_⟩
      ext i j
      rw [Subsingleton.elim i a, Subsingleton.elim j a]
      simp
  refine single_mem_of_irreducible (threeGroup B) S hcard hD hns ?_ ?_ Z hZ
  · -- irreducibility
    intro U hU0 hU
    have h := hS.irreducible (U.comap (B.toMat S).toLinearMap) (by
      intro Z hZ
      rw [← B.trace_toMat]
      exact hU0 _ hZ) (by
      intro h hh Z hZ
      change B.toMat S _ ∈ U
      rw [B.toMat_conjEnd]
      exact hU _ ⟨h, hh, rfl⟩ _ hZ)
    rcases h with h | h
    · left
      rw [eq_bot_iff]
      intro Z hZ
      have h1 : (B.toMat S).symm Z ∈ U.comap (B.toMat S).toLinearMap := by
        change B.toMat S _ ∈ U
        rwa [LinearEquiv.apply_symm_apply]
      rw [h, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot, ← (B.toMat S).apply_symm_apply Z, h1, map_zero]
    · right
      intro Z hZ
      have h1 := h ((B.toMat S).symm Z) (by
        rw [← B.trace_toMat, LinearEquiv.apply_symm_apply, hZ])
      change B.toMat S _ ∈ U at h1
      rwa [LinearEquiv.apply_symm_apply] at h1
  · -- no morphisms to the other spaces
    intro T hT φ hφ Z hZ
    have hiso : IsEmpty (𝒮.S T ≅ 𝒮.S S) := ⟨fun e => by
      have h0 := 𝒮.disjoint T S hT e.hom
      have : 𝟙 (𝒮.S T) = 0 := by rw [← e.hom_inv_id, h0, zero_comp]
      exact id_ne_zero (𝒮.S T) this⟩
    have h := hS.isolated (𝒮.S T) (𝒮.simple T) hiso
      ((B.toMat T).symm.toLinearMap ∘ₗ φ ∘ₗ (B.toMat S).toLinearMap) (by
        intro h hh Z hZ
        apply (B.toMat T).injective
        change B.toMat T ((B.toMat T).symm (φ (B.toMat S _))) = _
        rw [LinearEquiv.apply_symm_apply, B.toMat_conjEnd, B.toMat_conjEnd]
        change _ = _ * B.toMat T ((B.toMat T).symm (φ (B.toMat S Z))) * _
        rw [LinearEquiv.apply_symm_apply]
        exact hφ _ ⟨h, hh, rfl⟩ _ (by rw [B.trace_toMat, hZ]))
      ((B.toMat S).symm Z) (by rw [← B.trace_toMat, LinearEquiv.apply_symm_apply, hZ])
    change (B.toMat T).symm (φ (B.toMat S ((B.toMat S).symm Z))) = 0 at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact (LinearEquiv.map_eq_zero_iff _).mp h

variable [TensorCategory.IsSemisimple C] in
/-- **[Thi26, Lemma 2.5].** Let `S` be one of the representatives of the simple objects. Suppose that the image of the braid
group on three strands in `PU(V(S, 3))` is infinite, that the representation `𝔰𝔩(V(S, 3))` is irreducible, and
that it does not occur in `End(V(T, 3))` for any `T ≠ S`. Then `G_{X,3}` contains `SU(V(S, 3))`, acting trivially
on `V(T, 3)` for all simple objects `T` which are not isomorphic to `S`.

[Thi26] proves the first claim of the lemma, `𝔰𝔩(V(S, 3)) ⊆ 𝔩_3`, with the decomposition of `A_3`
into irreducible representations of the braid group; here it is proved with matrix units
(`single_mem_of_irreducible`). -/
theorem mem_braidClosureThree_of_startHypotheses (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) {S : ι}
    (hS : StartHypotheses X (𝒮.S S)) (u : rp X (𝟙_ C) 3 ⟶ rp X (𝟙_ C) 3) (h1 : u ≫ dag u = 𝟙 _)
    (h2 : dag u ≫ u = 𝟙 _) (hdet : LinearMap.det (Linear.rightComp ℂ (𝒮.S S) u) = 1)
    (htriv : ∀ T : C, Simple T → IsEmpty (T ≅ 𝒮.S S) → ∀ f : T ⟶ rp X (𝟙_ C) 3, f ≫ u = f) :
    u ∈ braidClosureThree X := by
  obtain ⟨B⟩ := exists_onb 𝒮 hfin (rp X (𝟙_ C) 3)
  set k' : ι → Type := fun T => Fin (Module.finrank ℂ (𝒮.S T ⟶ rp X (𝟙_ C) 3)) with hk'
  rw [mem_braidClosureThree_iff B]
  have hu := mat_star_mul B h1 h2
  have hU1 : ∀ R, R ≠ S → B.mat u R = 1 := by
    intro R hR
    refine B.mat_eq_one_of_comp fun b => htriv _ (𝒮.simple R) ⟨fun e => ?_⟩ _
    have h0 := 𝒮.disjoint R S hR e.hom
    have : 𝟙 (𝒮.S R) = 0 := by rw [← e.hom_inv_id, h0, zero_comp]
    exact id_ne_zero (𝒮.S R) this
  rcases isEmpty_or_nonempty (k' S) with hE | hne
  · have : B.mat u = 1 := by
      funext R
      by_cases hR : R = S
      · subst hR; ext i; exact isEmptyElim i
      · exact hU1 R hR
    rw [this]
    exact (threeGroup B).one_mem
  have hUS : B.mat u S ∈ SU _ := by
    refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, (det_post B u S).symm.trans hdet⟩
    · have := congrFun (Unitary.mem_iff.mp hu).1 S
      simpa using this
    · have := congrFun (Unitary.mem_iff.mp hu).2 S
      simpa using this
  obtain ⟨Z, hZs, hZt, hZe⟩ := exists_exp_of_mem_SU hUS
  have hs : star (Pi.single S Z : Fam k') = -Pi.single S Z := by
    funext R
    by_cases hR : R = S
    · subst hR; simp [hZs]
    · simp [Pi.single_eq_of_ne hR]
  have hL := (threeGroup B).mem_lieAlgebra_of_mem_lieAlgebraC (single_mem_threeGroup B hS Z hZt) hs
  have hexp := hL.2 1
  rw [one_smul] at hexp
  have e : NormedSpace.exp (Pi.single S Z : Fam k') = B.mat u := by
    let _ : ∀ R, NormedAlgebra ℚ (Matrix (k' R) (k' R) ℂ) := fun R => .restrictScalars ℚ ℝ _
    funext R
    rw [Pi.coe_exp]
    by_cases hR : R = S
    · subst hR; simp [hZe]
    · simp [Pi.single_eq_of_ne hR, hU1 R hR]
  rw [← e]
  exact hexp

variable [TensorCategory.IsSemisimple C] in
/-- The hypotheses of [Thi26, Lemma 2.5], together with `dim V(S, 3) ≥ 3`, give condition (1) of [Thi26, Theorem 1.2] for `S`. -/
theorem startCondition_of_startHypotheses (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) {S : ι}
    (hdim : 3 ≤ Module.finrank ℂ (𝒮.S S ⟶ rp X (𝟙_ C) 3)) (hS : StartHypotheses X (𝒮.S S)) :
    StartCondition X (𝒮.S S) :=
  ⟨hdim, fun u h1 h2 hdet htriv => mem_braidClosureThree_of_startHypotheses (𝒮 := 𝒮) hfin hS u h1 h2 hdet htriv⟩

/-- The group for three strands is mapped to the group for four strands. -/
theorem blockMap_mem (g : Branching 𝒮 X) (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) {Z : Fam k}
    (hZ : Z ∈ (threeGroup B).carrier) :
    blockMap (Adj 𝒮 X) k Z ∈ ((tower g (extend g B)).G 0).carrier := by
  have hmap : Set.MapsTo (blockMap (Adj 𝒮 X) k)
      (Submonoid.closure ((Set.range fun i => B.mat (gen X (𝟙_ C) 1 i)) ∪
        star (Set.range fun i => B.mat (gen X (𝟙_ C) 1 i))) : Set (Fam k))
      ((tower g (extend g B)).G 0).carrier := by
    have hgen : ∀ i, blockMap (Adj 𝒮 X) k (B.mat (gen X (𝟙_ C) 1 i)) ∈
        ((tower g (extend g B)).G 0).carrier := by
      intro i
      rw [← mat_whiskerRight, ← gen_castSucc]
      exact (tower g (extend g B)).σ_mem 0 i.castSucc
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, hi⟩
      · exact hgen i
      · have hy : y = B.mat (genInv X (𝟙_ C) 1 i) := by
          rw [← dag_gen, B.mat_dag]
          exact (congrArg star hi).symm ▸ (star_star y).symm
        rw [hy, ← mat_whiskerRight, ← genInv_castSucc, ← dag_gen, ONB.mat_dag]
        exact ((tower g (extend g B)).G 0).star_mem ((tower g (extend g B)).σ_mem 0 i.castSucc)
    | one => rw [map_one]; exact ((tower g (extend g B)).G 0).one_mem
    | mul a b _ _ ha hb => rw [map_mul]; exact ((tower g (extend g B)).G 0).mul_mem ha hb
  have h := map_mem_closure (continuous_blockMap (Adj 𝒮 X) k) hZ hmap
  exact ((tower g (extend g B)).G 0).isClosed.closure_eq.le h

/-- The braids on four strands span all families of matrices. -/
theorem span_four (g : Branching 𝒮 X) (hX : FourStrands X) {l : ι → Type} [∀ T, Fintype (l T)]
    [∀ T, DecidableEq (l T)] (B : ONB 𝒮 (rp X (𝟙_ C) 4) l) :
    Submodule.span ℂ ((tower g B).G 0).carrier = ⊤ := by
  let G : ClosedUnitaryGroup (Fam l) := (tower g B).G 0
  change Submodule.span ℂ G.carrier = ⊤
  have hmem : ∀ h, IsBraid X 2 h → B.mat h ∈ G.carrier := fun h hh =>
    (mem_braidClosure_iff g B 0 h).mp (subset_closure hh)
  let 𝓔 : Subalgebra ℂ (Fam l) := Algebra.adjoin ℂ G.carrier
  have h𝓔span : Subalgebra.toSubmodule 𝓔 = Submodule.span ℂ G.carrier := by
    rw [Algebra.adjoin_eq_span]
    congr 1
    have : Submonoid.closure G.carrier = ⟨⟨G.carrier, G.mul_mem⟩, G.one_mem⟩ :=
      Submonoid.closure_eq ⟨⟨G.carrier, G.mul_mem⟩, G.one_mem⟩
    rw [this]
    rfl
  have hstar : ∀ E ∈ 𝓔, star E ∈ 𝓔 := by
    intro E hE
    induction hE using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (G.star_mem hx)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
    | add x y _ _ hx hy => rw [star_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [star_mul]; exact Subalgebra.mul_mem _ hy hx
  -- intertwining matrices define intertwining maps
  let F : ∀ T R, Matrix (l T) (l R) ℂ → ((𝒮.S R ⟶ rp X (𝟙_ C) 4) →ₗ[ℂ] (𝒮.S T ⟶ rp X (𝟙_ C) 4)) :=
    fun T R f => Matrix.toLin (B.basis R) (B.basis T) f
  have hF : ∀ T R f, Intertwines (𝓔 : Set (Fam l)) T R f → ∀ h, IsBraid X 2 h → ∀ x,
      F T R f (x ≫ h) = F T R f x ≫ h := by
    intro T R f hf h hh x
    have h1 := hf (B.mat h) (Algebra.subset_adjoin (hmem h hh))
    have h2 : F T R f ∘ₗ Linear.rightComp ℂ (𝒮.S R) h = Linear.rightComp ℂ (𝒮.S T) h ∘ₗ F T R f := by
      apply (LinearMap.toMatrix (B.basis R) (B.basis T)).injective
      rw [LinearMap.toMatrix_comp _ (B.basis R), LinearMap.toMatrix_comp _ (B.basis T),
        LinearMap.toMatrix_toLin]
      have e1 := B.toMat_rightComp R h
      have e2 := B.toMat_rightComp T h
      rw [ONB.toMat] at e1 e2
      rw [e1, e2, h1]
    exact congrFun (congrArg DFunLike.coe h2) x
  have htop : 𝓔 = ⊤ := by
    refine eq_top_of_intertwines 𝓔 hstar ?_ ?_
    · intro T f hf
      rcases isEmpty_or_nonempty (l T) with hE | hN
      · exact ⟨0, Subsingleton.elim _ _⟩
      have hfd : FiniteDimensional ℂ (𝒮.S T ⟶ rp X (𝟙_ C) 4) := (B.basis T).finiteDimensional_of_finite
      have hnt : Nontrivial (𝒮.S T ⟶ rp X (𝟙_ C) 4) := by
        refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
        rw [← B.card_eq]
        exact Fintype.card_pos
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (F T T f)
      refine ⟨c, ?_⟩
      have h := hX.irreducible (𝒮.S T) (𝒮.simple T) (Module.End.eigenspace (F T T f) c) (by
        intro h hh x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hF T T f hf h hh, hx, Linear.smul_comp])
      rcases h with h | h
      · exact absurd h hc
      · have h1 : F T T f = c • LinearMap.id := by
          ext x
          have : x ∈ Module.End.eigenspace (F T T f) c := by rw [h]; trivial
          exact Module.End.mem_eigenspace_iff.mp this
        have h2 := congrArg (LinearMap.toMatrix (B.basis T) (B.basis T)) h1
        rw [LinearMap.toMatrix_toLin, map_smul, LinearMap.toMatrix_id] at h2
        exact h2
    · intro T R f hTR hf
      by_contra hne
      have hF0 : F T R f ≠ 0 := by
        intro h0
        apply hne
        have := congrArg (LinearMap.toMatrix (B.basis R) (B.basis T)) h0
        rwa [LinearMap.toMatrix_toLin, map_zero] at this
      have hker := hX.irreducible (𝒮.S R) (𝒮.simple R) (LinearMap.ker (F T R f)) (by
        intro h hh x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hF T R f hf h hh, hx, zero_comp])
      have hran := hX.irreducible (𝒮.S T) (𝒮.simple T) (LinearMap.range (F T R f)) (by
        rintro h hh _ ⟨x, rfl⟩
        exact ⟨x ≫ h, hF T R f hf h hh x⟩)
      have hker' : LinearMap.ker (F T R f) = ⊥ :=
        hker.resolve_right fun h => hF0 (LinearMap.ker_eq_top.mp h)
      have hran' : LinearMap.range (F T R f) = ⊤ :=
        hran.resolve_left fun h => hF0 (LinearMap.range_eq_bot.mp h)
      have hiso : IsEmpty (𝒮.S T ≅ 𝒮.S R) := ⟨fun e => by
        have h0 := 𝒮.disjoint T R hTR e.hom
        have : 𝟙 (𝒮.S T) = 0 := by rw [← e.hom_inv_id, h0, zero_comp]
        exact id_ne_zero (𝒮.S T) this⟩
      exact hX.nonisomorphic (𝒮.S T) (𝒮.S R) (𝒮.simple T) (𝒮.simple R) hiso
        (LinearEquiv.ofBijective (F T R f) ⟨LinearMap.ker_eq_bot.mp hker', LinearMap.range_eq_top.mp hran'⟩)
        (fun h hh x => hF T R f hf h hh x)
  rw [← h𝓔span, htop]
  rfl

theorem comp_dag_eq_zero_of_basis (B : ONB 𝒮 (rp X (𝟙_ C) 3) k) {S T : ι} (γ : 𝒮.S T ⟶ 𝒮.S S ⊗ X)
    (u : rp X (𝟙_ C) 3 ⊗ X ⟶ rp X (𝟙_ C) 3 ⊗ X)
    (hent : ∀ a b, (γ ≫ B.f S b ▷ X) ≫ u ≫ dag (γ ≫ B.f S a ▷ X) = 0) (c : ℂ)
    (f f' : 𝒮.S S ⟶ rp X (𝟙_ C) 3) :
    ((c • γ) ≫ f ▷ X) ≫ u ≫ dag ((c • γ) ≫ f' ▷ X) = 0 := by
  have h1 : ∀ b f', (γ ≫ B.f S b ▷ X) ≫ u ≫ dag (γ ≫ f' ▷ X) = 0 := by
    intro b f'
    have e : γ ≫ f' ▷ X = ∑ a, scal 𝒮 S (f' ≫ dag (B.f S a)) • (γ ≫ B.f S a ▷ X) := by
      conv_lhs => rw [B.expand f']
      simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
        Linear.comp_smul]
    rw [e, dag_sum, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Dagger.dag_smul, Linear.comp_smul, Linear.comp_smul, hent, smul_zero]
  have e : γ ≫ f ▷ X = ∑ a, scal 𝒮 S (f ≫ dag (B.f S a)) • (γ ≫ B.f S a ▷ X) := by
    conv_lhs => rw [B.expand f]
    simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
      Linear.comp_smul]
  have h2 : (γ ≫ f ▷ X) ≫ u ≫ dag (γ ≫ f' ▷ X) = 0 := by
    rw [e, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Linear.smul_comp, h1, smul_zero]
  have h3 : ∀ f : 𝒮.S S ⟶ rp X (𝟙_ C) 3, (c • γ) ≫ f ▷ X = c • (γ ≫ f ▷ X) := fun f =>
    Linear.smul_comp _ _ _ _ _ _
  rw [h3, h3, Dagger.dag_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, h2,
    smul_zero, smul_zero]

/-- The base of the induction. -/
theorem SUFam_subset_tower_zero (g : Branching 𝒮 X) (B : ONB 𝒮 (rp X (𝟙_ C) 3) k)
    (hN : ∀ S T, Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) ≤ 1)
    (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (hX : FourStrands X) (J : Set ι)
    (h3 : ∀ S ∈ J, StartCondition X (𝒮.S S))
    (hconn : ∀ T, ∃ S ∈ J, Connected X (𝒮.S S) (𝒮.S T)) :
    SUFam (Blocks (Adj 𝒮 X) k) ⊆ ((tower g (extend g B)).G 0).carrier := by
  let G : ClosedUnitaryGroup (Fam (Blocks (Adj 𝒮 X) k)) := (tower g (extend g B)).G 0
  change SUFam (Blocks (Adj 𝒮 X) k) ⊆ G.carrier
  have hcard : ∀ S ∈ J, 3 ≤ Fintype.card (k S) := fun S hS => by
    rw [B.card_eq]; exact (h3 S hS).dim
  have hL : ∀ S ∈ J, ∀ a b : k S, a ≠ b → unit (Adj 𝒮 X) k ⟨S, a⟩ ⟨S, b⟩ ∈ G.lieAlgebraC := by
    intro S hS a b hab
    refine unit_mem_of_single_mem (H := threeGroup B) (fun Z hZ => blockMap_mem g B hZ) ?_
    exact single_mem_threeGroup_of_start B (h3 S hS) hab
  have hadj : ∀ S T, Connected X (𝒮.S S) (𝒮.S T) → Adj 𝒮 X S T := by
    rintro S T ⟨g', f, f', h⟩ h0
    have := hfin (𝒮.S T) (𝒮.S S ⊗ X)
    have hg : g' = 0 := by
      have := Module.finrank_zero_iff.mp h0
      exact Subsingleton.elim _ _
    apply h
    rw [hg, zero_comp, zero_comp]
  -- the generators have nonzero diagonal blocks
  have hover : ∀ T, ∃ S ∈ J, ∃ hST : Adj 𝒮 X S T, ∀ s ∈ Set.range ((tower g (extend g B)).σ 0),
      ∃ a b : k S, (s : Fam (Blocks (Adj 𝒮 X) k)) T (mk hST a) (mk hST b) ≠ 0 := by
    intro T
    obtain ⟨S, hS, hc⟩ := hconn T
    have hST := hadj S T hc
    refine ⟨S, hS, hST, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨a₀⟩ : Nonempty (k S) :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hcard S hS))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · -- the last generator
      obtain ⟨g', f, f', h⟩ := hc
      by_contra! hzero
      apply h
      have hent : ∀ a b, (g.g S T hST ≫ B.f S b ▷ X) ≫
          gen X (𝟙_ C) 2 (Fin.last 2) ≫ dag (g.g S T hST ≫ B.f S a ▷ X) = 0 := by
        intro a b
        have h1 := hzero a b
        change scal 𝒮 T _ = 0 at h1
        exact (LinearEquiv.map_eq_zero_iff _).mp h1
      obtain ⟨c, hc⟩ : ∃ c : ℂ, c • g.g S T hST = g' := by
        have := hfin (𝒮.S T) (𝒮.S S ⊗ X)
        have hg0 : g.g S T hST ≠ 0 := by
          intro h0
          have h1 := g.isometry S T hST
          rw [h0, zero_comp] at h1
          exact id_ne_zero (𝒮.S T) h1.symm
        have h1 : Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) = 1 :=
          le_antisymm (hN S T) (Nat.one_le_iff_ne_zero.mpr hST)
        exact (finrank_eq_one_iff_of_ne_zero' _ hg0).mp h1 g'
      rw [← hc]
      exact comp_dag_eq_zero_of_basis B _ _ hent c f f'
    · -- the other generators
      have e : (tower g (extend g B)).σ 0 i.castSucc =
          blockMap (Adj 𝒮 X) k (B.mat (gen X (𝟙_ C) 1 i)) := by
        rw [← mat_whiskerRight, ← gen_castSucc]
        rfl
      have hu := (threeGroup B).mem_unitary (mat_mem_threeGroup B (IsBraid.gen i))
      have hu' := congrFun (congrFun (congrFun (Unitary.mul_star_self_of_mem hu) S) a₀) a₀
      rw [Pi.mul_apply, Matrix.mul_apply, Pi.one_apply, Matrix.one_apply_eq] at hu'
      obtain ⟨b, hb⟩ : ∃ b, B.mat (gen X (𝟙_ C) 1 i) S a₀ b ≠ 0 := by
        by_contra! h0
        rw [Finset.sum_eq_zero (fun b _ => by rw [h0, zero_mul])] at hu'
        exact zero_ne_one hu'
      refine ⟨a₀, b, ?_⟩
      rw [e]
      rw [blockMap_apply, blockDiagonal'_apply, dite_eq_left rfl]
      exact hb
  have hspan : Submodule.span ℂ G.carrier = ⊤ := span_four g hX (extend g B)
  have h0 : (tower g (extend g B)).σ 0 0 = blockMap (Adj 𝒮 X) k (B.mat (gen X (𝟙_ C) 1 0)) := by
    rw [← mat_whiskerRight, ← gen_castSucc]
    rfl
  have htop : derivedAlgebra G.lieAlgebraC = ⊤ := by
    refine UnitaryGroup.derivedAlgebra_eq_top G (Set.range ((tower g (extend g B)).σ 0)) ?_ subset_rfl
      hspan (B.mat (gen X (𝟙_ C) 1 0)) ?_ ?_ J hcard hL hover
    · rintro _ ⟨i, rfl⟩; exact (tower g (extend g B)).σ_mem 0 i
    · rw [← h0]; exact (tower g (extend g B)).σ_mem 0 0
    · rintro _ ⟨i, rfl⟩
      obtain ⟨g', hg', h⟩ := (tower g (extend g B)).exists_conj 0 i
      refine ⟨g', hg', ?_⟩
      rw [← h0]
      exact h
  refine SUFam_subset_of_derivedAlgebra_eq_top G J hcard hL (fun T => ?_) htop
  obtain ⟨S, hS, hc⟩ := hconn T
  exact ⟨S, hS, hadj S T hc⟩

end Proof

/-! ### The theorem -/

variable [RigidCategory C]

theorem exists_tower [IsFusion ℂ C] (X : C) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : C, Simple T → ∃ f : T ⟶ rp X (𝟙_ C) 3, f ≠ 0) (𝒥 : C → Prop)
    (h𝒥simple : ∀ S : C, 𝒥 S → Simple S)
    (h3 : ∀ S : C, 𝒥 S → StartCondition X S) (h4 : FourStrands X)
    (hconn : ∀ T : C, Simple T → ∃ S : C, 𝒥 S ∧ Connected X S T) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (𝒮 : SimpleFamily C ι) (k : ι → Type)
      (_ : ∀ T, Fintype (k T)) (_ : ∀ T, DecidableEq (k T)) (g : Branching 𝒮 X)
      (B : ONB 𝒮 (rp X (𝟙_ C) 4) k),
      (∀ n T, Nonempty (Paths (Adj 𝒮 X) k n T)) ∧
      ∀ n, SUFam (Paths (Adj 𝒮 X) k n) ⊆ ((tower g B).G n).carrier := by
  obtain ⟨ι, _, _, ⟨𝒮⟩⟩ := exists_simpleFamily (C := C)
  obtain ⟨e⟩ := hself
  let _ : ExactPairing X X := exactPairingCongrRight e
  have hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    IsWeakMultifusion.finiteDimensional_hom X Y
  have hN' : ∀ S T, Module.finrank ℂ (𝒮.S T ⟶ 𝒮.S S ⊗ X) ≤ 1 := fun S T =>
    hN _ _ (𝒮.simple S) (𝒮.simple T)
  obtain ⟨g⟩ := exists_branching 𝒮 X hfin hN'
  obtain ⟨B⟩ := exists_onb 𝒮 hfin (rp X (𝟙_ C) 3)
  let J : Set ι := {R | ∃ S : C, 𝒥 S ∧ Nonempty (S ≅ 𝒮.S R)}
  have h3' : ∀ R ∈ J, StartCondition X (𝒮.S R) := by
    rintro R ⟨S, hS, ⟨u⟩⟩
    exact (h3 S hS).of_iso u
  have hconn' : ∀ T, ∃ S ∈ J, Connected X (𝒮.S S) (𝒮.S T) := by
    intro T
    obtain ⟨S, hS, g', f, f', h⟩ := hconn _ (𝒮.simple T)
    obtain ⟨R, ⟨u⟩⟩ := 𝒮.exhaust S (h𝒥simple S hS)
    refine ⟨R, ⟨S, hS, ⟨u⟩⟩, g' ≫ u.hom ▷ X, u.inv ≫ f, u.inv ≫ f', ?_⟩
    have e : ∀ f : S ⟶ rp X (𝟙_ C) 3, (g' ≫ u.hom ▷ X) ≫ (u.inv ≫ f) ▷ X = g' ≫ f ▷ X := by
      intro f
      rw [Category.assoc, ← comp_whiskerRight, u.hom_inv_id_assoc]
    rw [e, e]
    exact h
  have hbase := SUFam_subset_tower_zero g B hN' hfin h4 J h3' hconn'
  have hcard : ∀ T, 3 ≤ Fintype.card (Blocks (Adj 𝒮 X) (fun T => Fin (Module.finrank ℂ (𝒮.S T ⟶ rp X (𝟙_ C) 3))) T) := by
    intro T
    obtain ⟨S, hS, hc⟩ := hconn' T
    have hST : Adj 𝒮 X S T := by
      obtain ⟨g', f, f', h⟩ := hc
      intro h0
      have := hfin (𝒮.S T) (𝒮.S S ⊗ X)
      have hg : g' = 0 := by
        have := Module.finrank_zero_iff.mp h0
        exact Subsingleton.elim _ _
      apply h
      rw [hg, zero_comp, zero_comp]
    have h1 : 3 ≤ Fintype.card (Fin (Module.finrank ℂ (𝒮.S S ⟶ rp X (𝟙_ C) 3))) := by
      rw [Fintype.card_fin]; exact (h3' _ hS).dim
    refine h1.trans (Fintype.card_le_of_injective (fun a => mk hST a) ?_)
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hocc' : ∀ T, ∃ f : 𝒮.S T ⟶ rp X (𝟙_ C) 3, f ≠ 0 := fun T => hocc _ (𝒮.simple T)
  have hadj := tower_adj hfin g (extend g B) hcard
  refine ⟨ι, inferInstance, inferInstance, 𝒮, _, inferInstance, inferInstance, g, extend g B, ?_, ?_⟩
  · exact fun n T => Fintype.card_pos_iff.mp
      (lt_of_lt_of_le (by norm_num) (card_paths (Adj 𝒮 X) _ hcard hadj n T))
  · exact (tower g (extend g B)).SUFam_subset hcard hadj
      (tower_span hfin g (extend g B) hocc' hcard hbase) hbase

/-- Under the hypotheses of [Thi26, Theorem 1.2], for all `n ≥ 4`, the closure `G_{X,n}` of the image of the braid group on
`n` strands contains all unitary endomorphisms of `X^{⊗ n}` which act with determinant one on the spaces
`V(T, n) = Hom(T, X^{⊗ n})`. -/
theorem sUnitary_subset_braidClosure [IsFusion ℂ C] (X : C) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : C, Simple T → ∃ f : T ⟶ rp X (𝟙_ C) 3, f ≠ 0) (𝒥 : C → Prop)
    (h𝒥simple : ∀ S : C, 𝒥 S → Simple S)
    (h3 : ∀ S : C, 𝒥 S → StartCondition X S) (h4 : FourStrands X)
    (hconn : ∀ T : C, Simple T → ∃ S : C, 𝒥 S ∧ Connected X S T) (n : ℕ) :
    SUnitary (rp X (𝟙_ C) (n + 4)) ⊆ braidClosure X n := by
  obtain ⟨ι, _, _, 𝒮, k, _, _, g, B, -, hSU⟩ := exists_tower X hself hN hocc 𝒥 h𝒥simple h3 h4 hconn
  rw [SUnitary_eq 𝒮]
  intro u hu
  rw [mem_braidClosure_iff g B]
  exact hSU n ((mem_specialUnitary_iff (pathONB g B n) u).mp hu)

/-- The powers of an endomorphism. -/
def endPow {P : C} (u : P ⟶ P) : ℕ → (P ⟶ P)
  | 0 => 𝟙 P
  | N + 1 => endPow u N ≫ u

theorem endPow_eq {P : C} (u : P ⟶ P) (N : ℕ) : endPow u N = ((End.of u) ^ N).asHom := by
  induction N with
  | zero => rfl
  | succ N ih => rw [endPow, ih, pow_succ', End.mul_asHom]

theorem endPow_whiskerRight {P : C} (u : P ⟶ P) (X : C) (N : ℕ) :
    endPow (u ▷ X) N = endPow u N ▷ X := by
  induction N with
  | zero => exact (id_whiskerRight P X).symm
  | succ N ih => simp only [endPow, ih, comp_whiskerRight]

theorem endPow_last (X P : C) (N : ℕ) :
    endPow (last X P) N = (α_ P X X).hom ≫ P ◁ endPow (β_ X X).hom N ≫ (α_ P X X).inv := by
  induction N with
  | zero => simp [endPow]
  | succ N ih =>
    rw [endPow, ih, endPow, last]
    simp

theorem endPow_gen (X : C) {N : ℕ} (hβ : endPow (β_ X X).hom N = 𝟙 (X ⊗ X)) :
    endPow (gen X (𝟙_ C) 2 0) N = 𝟙 _ := by
  have h : gen X (𝟙_ C) 2 0 = (last X (𝟙_ C) ▷ X) ▷ X := rfl
  rw [h, endPow_whiskerRight, endPow_whiskerRight, endPow_last, hβ]
  simp

theorem det_rightComp_endPow (T : C) {P : C} (u : P ⟶ P) (N : ℕ) :
    LinearMap.det (Linear.rightComp ℂ T (endPow u N)) = LinearMap.det (Linear.rightComp ℂ T u) ^ N := by
  induction N with
  | zero =>
    have : Linear.rightComp ℂ T (endPow u 0) = LinearMap.id := by
      ext f
      change f ≫ 𝟙 P = f
      simp
    rw [this, LinearMap.det_id, pow_zero]
  | succ N ih =>
    have : Linear.rightComp ℂ T (endPow u (N + 1)) =
        Linear.rightComp ℂ T u ∘ₗ Linear.rightComp ℂ T (endPow u N) := by
      ext f
      change f ≫ (endPow u N ≫ u) = (f ≫ endPow u N) ≫ u
      rw [Category.assoc]
    rw [this, LinearMap.det_comp, ih, pow_succ, mul_comm]

/-- **[Thi26, Theorem 1.2].** Let `X` be a self-dual simple object of a unitary braided fusion category. Suppose that every simple
object occurs in `X^{⊗ 3}`, and that every simple object occurs at most once in `S ⊗ X` for every simple object `S`.
Suppose moreover that there is a set `𝒥` of simple objects such that:
1. (Start) every `S ∈ 𝒥` satisfies `StartCondition X S`;
2. (Connection) for every simple object `T` there is `S ∈ 𝒥` with `Connected X S T`;
3. (Separation) the representations `V(T, 4)` of the braid group on four strands are irreducible and pairwise
   non-isomorphic for non-isomorphic `T` (`FourStrands X`).
Then, for all `n ≥ 4`, the identity component `G_{X,n}°` consists of the unitary endomorphisms of `X^{⊗ n}` which act
with determinant one on all spaces `V(T, n)`, that is, `G_{X,n}° = ∏_T SU(V(T, n))`. Here, `n = n' + 4`. The proof
uses Vafa's theorem for the ribbon structure of a unitary braided fusion category. -/
theorem connectedComponentIn_braidClosure_eq [IsFusion ℂ C] (X : C) [Simple X] (hself : Nonempty (X ≅ Xᘁ))
    (hN : ∀ S T : C, Simple S → Simple T → Module.finrank ℂ (T ⟶ S ⊗ X) ≤ 1)
    (hocc : ∀ T : C, Simple T → ∃ f : T ⟶ rp X (𝟙_ C) 3, f ≠ 0) (𝒥 : C → Prop)
    (h𝒥simple : ∀ S : C, 𝒥 S → Simple S)
    (h3 : ∀ S : C, 𝒥 S → StartCondition X S) (h4 : FourStrands X)
    (hconn : ∀ T : C, Simple T → ∃ S : C, 𝒥 S ∧ Connected X S T) (n : ℕ) :
    connectedComponentIn (braidClosure X n) (𝟙 _) = SUnitary (rp X (𝟙_ C) (n + 4)) := by
  obtain ⟨ι, _, _, 𝒮, k, _, _, g, B, hne, hSU⟩ := exists_tower X hself hN hocc 𝒥 h𝒥simple h3 h4 hconn
  obtain ⟨r⟩ := TensorCategory.exists_ribbonStructure (C := C)
  obtain ⟨N, hNpos, hβ'⟩ := TensorCategory.exists_braiding_pow ℂ X
  have hβ : endPow (β_ X X).hom N = 𝟙 (X ⊗ X) := by
    rw [endPow_eq, hβ', End.one_asHom]
  rw [SUnitary_eq 𝒮]
  have hdet : ∀ T, ((tower g B).σ 0 0 T).det ^ N = 1 := by
    intro T
    have h1 : ((pathONB g B 0).mat (gen X (𝟙_ C) 2 0) T).det ^ N = 1 := by
      rw [← det_post, post, ← det_rightComp_endPow, endPow_gen X hβ]
      have : Linear.rightComp ℂ (𝒮.S T) (𝟙 (rp X (𝟙_ C) 4)) = LinearMap.id := by
        ext f
        change f ≫ 𝟙 _ = f
        simp
      rw [this, LinearMap.det_id]
    exact h1
  refine connectedComponentIn_braidClosure_eq_specialUnitary g B n (subset_antisymm
    (component_subset _ hNpos fun M hM => (tower g B).det_pow_of_mem hdet n hM)
    (isPreconnected_SUFam.subset_connectedComponentIn one_mem_SUFam (hSU n)))

end TensorCategory.BraidingUniversality
