/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.ScalarExtensionModular
public import Ulthiel.TensorCategory.Induction
public import Ulthiel.TensorCategory.CenterPivotal
public import Ulthiel.TensorCategory.CenterSemisimple
public import Ulthiel.TensorCategory.Center
public import Ulthiel.TensorCategory.GlobalDimension

/-!
# The center is weak modular

Let `C` be a spherical fusion category over a perfect field `k` with `dim(C) ≠ 0`. Then the center
`Z(C)` is weak modular (`Ulthiel.TensorCategory.Modular`); if `Z(C)` is split, it is modular, and
`Z(C) ⊠ K` is modular for every algebraically closed `K ⊇ k`.

## Proof

Let `x` be in the radical of the trace pairing of `Z(C)`.

1. The radical is an ideal for the product `[f] · [g] = [f ⊗ g]` of `HH₀(Z(C))`, and `x` acts by
   zero on every object `W` by the double braiding, since the trace form `(a, b) ↦ Tr(ab)` on
   `End(W)` is nondegenerate (`tracePairing_traceMul_eq_zero`, `sActL_eq_zero`).
2. Let `δ₁₁(W) : V ⊗ W ⟶ W ⊗ V` be the component of the half-braiding of `I(V)` at `W` from the
   summand `V` at `𝟙` to itself. It is natural in `W`, zero at simple objects other than `𝟙`, and
   the unitor at `𝟙`; hence `δ₁₁(W) = ∑ₐ b'ₐ ⊗ bₐ` for dual bases `bₐ : 𝟙 ⟶ W`, `b'ₐ : W ⟶ 𝟙`
   (`δ₁₁_eq`). For `g ∈ End(Z)`, the corresponding component of the action of `[g]` on `I(V)` is the
   partial trace of `δ₁₁(Z) ≫ (g ⊗ 1) ≫ γ_Z(V)` (`block_sAct`), and its trace is
   `∑ₐ bₐ ≫ g ≫ loop_V(b'ₐ)` (`leftTrace_block`).
3. Summing over the simple objects `Xᵢ` with weights `dim(Xᵢ*)` turns the loops into the averaging
   operator `E` of [MT, Lemma 4.5]: the sum is `dim(C) ∑ₐ bₐ ≫ E(g ≫ b'ₐ)`, which is `dim(C)` times the
   trace of `h ↦ g ≫ h` on `Hom_{Z(C)}(Z, 𝟙)` (`killing_cls`). Applied to `x`, this trace vanishes.
4. By 1, the same holds for `x · y` for every `y`. The form `(x, y) ↦ t(x · y)`, with `t` this trace,
   is nondegenerate: after extending scalars to an algebraic closure it is the permutation matrix of
   duality (`ScalarExt.unitTrace_traceMul_nondegenerate_of_scalarExt`). Hence `x = 0`.

## Comparison with the literature

* [Müger 2003, Theorem 1.2] proves that `Z(C)` is modular for a spherical fusion category `C` with
  `dim(C) ≠ 0` over an algebraically closed field. [BV, Theorem 2.1] prove, for a pivotal fusion
  category over any commutative ring and without a condition on `dim(C)`, that `Z(C)` is modular in
  the sense of a nondegenerate Hopf pairing on the coend. The proof above is our own.
* We assume `C` spherical, since weak modularity includes trace sphericity, `dim(C) ≠ 0`, so that
  `Z(C)` is semisimple, and `k` perfect. Perfectness is used only in step 4. In characteristic zero
  both assumptions hold automatically (`isWeakModular_center_of_charZero`).
* [MT, Theorem 2.1] states that `Z(C)` is modular if it splits; this is `isModular_center`.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
* [Müger 2003] M. Müger, *From subfactors to categories and topology II: The quantum double of
  tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory.Induction

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

variable {k}

section UnitBlock

variable [Simple (𝟙_ C)] (V : C)

/-- The inclusion of `V` into `I(V)` as the summand at `𝟙`. -/
def ιV : V ⟶ obj V := inv (cu V) ≫ biproduct.ι (summand V) unitClass

/-- The projection of `I(V)` onto its summand `V` at `𝟙`. -/
def πV : obj V ⟶ V := biproduct.π (summand V) unitClass ≫ cu V

theorem ιV_πV : ιV V ≫ πV V = 𝟙 V := by
  simp [ιV, πV]

variable (k) in
/-- The component of the half-braiding of `I(V)` at `W` from the summand at `𝟙` to the summand at
`𝟙`, as a morphism `V ⊗ W ⟶ W ⊗ V`. -/
def δ₁₁ (W : C) : V ⊗ W ⟶ W ⊗ V := ιV V ▷ W ≫ σ k V W ≫ W ◁ πV V

theorem δ₁₁_naturality {W W' : C} (h : W ⟶ W') :
    V ◁ h ≫ δ₁₁ k V W' = δ₁₁ k V W ≫ h ▷ V := by
  unfold δ₁₁
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% (σ_naturality (k := k) V h), ← whisker_exchange]

theorem δ₁₁_unit : δ₁₁ k V (𝟙_ C) = (ρ_ V).hom ≫ (λ_ V).inv := by
  unfold δ₁₁
  simp only [σ_unit, Category.assoc]
  rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, ← Category.assoc (ιV V),
    ιV_πV, Category.id_comp]

theorem δ₁₁_simple {i : SimpleClass C} (hi : i ≠ unitClass) : δ₁₁ k V i.rep = 0 := by
  unfold δ₁₁ ιV πV
  calc _ = inv (cu V) ▷ i.rep ≫ (biproduct.ι (summand V) unitClass ▷ i.rep ≫ σ k V i.rep ≫
        i.rep ◁ biproduct.π (summand V) unitClass) ≫ i.rep ◁ cu V := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 0 := by rw [ι_σ_π, comp_unitClass_ne V (Ne.symm hi)]; simp

/-- The isomorphism `X_𝟙 ≅ 𝟙`. -/
abbrev eU : (unitClass (C := C)).rep ≅ 𝟙_ C := SimpleClass.repIso (𝟙_ C)

/-- The unit block of the half-braiding of `I(V)` at `W` is the sum of `b' ≫ b` over dual bases
`b : 𝟙 ⟶ W`, `b' : W ⟶ 𝟙` given by a decomposition of `W`. -/
theorem δ₁₁_eq (W : C) (D : Decomp W) : δ₁₁ k V W = ∑ a, V ◁ (D.u unitClass a ≫ eU.hom) ≫
    (ρ_ V).hom ≫ (λ_ V).inv ≫ (eU.inv ≫ D.v unitClass a) ▷ V := by
  have hu : δ₁₁ k V (unitClass (C := C)).rep =
      V ◁ eU.hom ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ eU.inv ▷ V := by
    have h := δ₁₁_naturality (k := k) V eU.hom
    rw [δ₁₁_unit] at h
    rw [← cancel_mono (eU.hom ▷ V), ← h]
    simp
  calc δ₁₁ k V W = V ◁ (∑ i, ∑ a, D.u i a ≫ D.v i a) ≫ δ₁₁ k V W := by
        rw [D.sum_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ∑ i, ∑ a, V ◁ D.u i a ≫ δ₁₁ k V i.rep ≫ D.v i a ▷ V := by
        simp only [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, δ₁₁_naturality]
    _ = _ := by
        rw [Fintype.sum_eq_single unitClass fun i hi => by
          simp [δ₁₁_simple (k := k) V hi]]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hu]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end UnitBlock

/-- The half-braiding of the unit of the center, on `𝟙` itself. -/
def unitHB : HalfBraiding (𝟙_ C) := (𝟙_ (CategoryTheory.Center C)).2

theorem unitHB_β (U : C) : unitHB.β U = λ_ U ≪≫ (ρ_ U).symm := rfl

section CenterBlock

variable [Simple (𝟙_ C)] [PivotalCategory C]

/-- Partial traces in the center are computed in `C`. -/
theorem ptr_center_f {Z W A : CategoryTheory.Center C} (G : Z ⊗ A ⟶ W ⊗ A) :
    (ptr G).f = ptr G.f := by
  simp [ptr, pev]
  rfl

theorem leftTrace_sum {X : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) :
    leftTrace (∑ a ∈ s, f a) = ∑ a ∈ s, leftTrace (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftTrace, qtrace]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftTrace_add, ih]

/-- The unit block of the action of `g ∈ End(Z)` on `I(V)` by the double braiding. -/
theorem block_sAct (Zc : CategoryTheory.Center C) (g : Zc ⟶ Zc) (V : C) :
    ιV V ≫ (sAct g (induced k V)).f ≫ πV V =
      ptr (δ₁₁ k V Zc.1 ≫ g.f ▷ V ≫ (Zc.2.β V).hom) := by
  rw [sAct, ptr_center_f]
  simp only [CategoryTheory.Center.comp_f, CategoryTheory.Center.whiskerRight_f,
    TensorCategory.Center.braiding_hom_f]
  change ιV V ≫ ptr (σ k V Zc.1 ≫ g.f ▷ obj V ≫ (Zc.2.β (obj V)).hom) ≫ πV V = _
  rw [← ptr_comp_whiskerRight, ← ptr_whiskerRight_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Zc.2.naturality, ← whisker_exchange_assoc]
  simp only [δ₁₁, Category.assoc]

/-- The trace of the unit block is a sum of loops. -/
theorem leftTrace_block (Zc : CategoryTheory.Center C) (g : Zc ⟶ Zc) (V : C) :
    leftTrace (ptr (δ₁₁ k V Zc.1 ≫ g.f ▷ V ≫ (Zc.2.β V).hom)) =
      ∑ a, (eU.inv ≫ (Decomp.choose Zc.1).v unitClass a ≫ g.f) ≫
        TensorCategory.Center.loop Zc.2 unitHB
          ((Decomp.choose Zc.1).u unitClass a ≫ eU.hom) V := by
  rw [← leftTrace_eq_leftTrace_ptr, δ₁₁_eq (k := k) V Zc.1 (Decomp.choose Zc.1),
    Preadditive.sum_comp, leftTrace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set b := eU.inv ≫ (Decomp.choose Zc.1).v unitClass a
  set b' := (Decomp.choose Zc.1).u unitClass a ≫ eU.hom
  have h1 : (V ◁ b' ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ b ▷ V) ≫ g.f ▷ V ≫ (Zc.2.β V).hom =
      (V ◁ b' ≫ (ρ_ V).hom ≫ (λ_ V).inv) ≫ ((b ≫ g.f) ▷ V ≫ (Zc.2.β V).hom) := by
    simp only [comp_whiskerRight, Category.assoc]
  rw [h1, leftTrace_comp, leftTrace_eq_leftTrace_ptr, TensorCategory.Center.leftTrace_unit k,
    Category.assoc, ptr_whiskerRight_comp, Category.assoc, TensorCategory.Center.loop, unitHB_β]
  simp only [b, b', Category.assoc, MonoidalCategory.whiskerLeft_comp, Iso.trans_inv,
    Iso.symm_inv]

end CenterBlock

section DualBasis

variable [Simple (𝟙_ C)]

/-- The trace of an endomorphism of `Hom(W, X_i)` in terms of the dual bases given by a
decomposition of `W`. -/
theorem trace_eq_sum_decomp {W : C} (D : Decomp W) (i : SimpleClass C)
    (T : (W ⟶ i.rep) →ₗ[k] (W ⟶ i.rep)) :
    LinearMap.trace k _ T = ∑ a, scal k (D.v i a ≫ T (D.u i a)) := by
  have hli : LinearIndependent k (D.u i) := by
    refine linearIndependent_iff'.mpr fun s c hc a ha => ?_
    have h := congrArg (D.v i a ≫ ·) hc
    simp only [Preadditive.comp_sum, Linear.comp_smul, D.v_u, smul_ite, smul_zero,
      Finset.sum_ite_eq, ha, ite_true, comp_zero] at h
    by_contra hca
    exact id_ne_zero i.rep ((smul_eq_zero.mp h).resolve_left hca)
  have hsp : ⊤ ≤ Submodule.span k (Set.range (D.u i)) := fun g _ => by
    rw [D.eq_sum_u k i g]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let b := Module.Basis.mk hli hsp
  have hrepr (g : W ⟶ i.rep) (a : D.ι i) : b.repr g a = scal k (D.v i a ≫ g) := by
    symm
    apply scal_eq
    conv_rhs => rw [← b.sum_repr g]
    simp only [b, Module.Basis.mk_apply, Preadditive.comp_sum, Linear.comp_smul, D.v_u, smul_ite,
      smul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, hrepr, Module.Basis.mk_apply]

/-- The trace of an endomorphism of `Hom(W, 𝟙)` in terms of the dual bases `b : 𝟙 ⟶ W`,
`b' : W ⟶ 𝟙` given by a decomposition of `W`. -/
theorem sum_comp_eq_trace_smul {W : C} (D : Decomp W) (T : (W ⟶ 𝟙_ C) →ₗ[k] (W ⟶ 𝟙_ C)) :
    ∑ a, (eU.inv ≫ D.v unitClass a) ≫ T (D.u unitClass a ≫ eU.hom) =
      LinearMap.trace k _ T • 𝟙 (𝟙_ C) := by
  let e : (W ⟶ (unitClass (C := C)).rep) ≃ₗ[k] (W ⟶ 𝟙_ C) := Linear.homCongr k (Iso.refl W) eU
  rw [← LinearMap.trace_conj' T e.symm, trace_eq_sum_decomp D unitClass, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  set x := D.v unitClass a ≫ e.symm.conj T (D.u unitClass a)
  have hx : x = D.v unitClass a ≫ T (D.u unitClass a ≫ eU.hom) ≫ eU.inv := by
    simp [x, e, LinearEquiv.conj_apply, Linear.homCongr_apply, Linear.homCongr_symm_apply]
  have := scal_smul k x
  rw [hx] at this
  calc (eU.inv ≫ D.v unitClass a) ≫ T (D.u unitClass a ≫ eU.hom) =
        eU.inv ≫ (D.v unitClass a ≫ T (D.u unitClass a ≫ eU.hom) ≫ eU.inv) ≫ eU.hom := by simp
    _ = _ := by rw [← this, ← hx]; simp

end DualBasis

end TensorCategory.Induction

namespace TensorCategory.Center

open Induction TraceSpace

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C] [PivotalCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [-instance] hasRightDualUnit

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

variable {k}

section Average

theorem loop_add {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f f' : X ⟶ Y) (A : C) :
    loop γ δ (f + f') A = loop γ δ f A + loop γ δ f' A := by
  simp [loop, ptr, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

theorem loop_smul {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (c : k) (f : X ⟶ Y)
    (A : C) : loop γ δ (c • f) A = c • loop γ δ f A := by
  simp [loop, ptr]

theorem average_add {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (f f' : X ⟶ Y) :
    average (k := k) γ δ (f + f') = average (k := k) γ δ f + average (k := k) γ δ f' := by
  simp only [average, loop_add, smul_add, Finset.sum_add_distrib]

theorem average_smul {X Y : C} (γ : HalfBraiding X) (δ : HalfBraiding Y) (c : k) (f : X ⟶ Y) :
    average (k := k) γ δ (c • f) = c • average (k := k) γ δ f := by
  simp only [average, loop_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul]
  ring_nf

variable (k) in
/-- The average of morphisms `Z ⟶ 𝟙` as a linear map to morphisms of the center. -/
def averageHom (Zc : CategoryTheory.Center C) :
    (Zc.1 ⟶ 𝟙_ C) →ₗ[k] (Zc ⟶ 𝟙_ (CategoryTheory.Center C)) where
  toFun α := CategoryTheory.Center.Hom.mk (average (k := k) Zc.2 unitHB α)
    (average_comm Zc.2 _ α)
  map_add' α β := by ext; exact average_add Zc.2 _ α β
  map_smul' c α := by ext; exact average_smul Zc.2 _ c α

variable (k) in
/-- The linear map `α ↦ E(g ≫ α)` on `Hom(Z, 𝟙)`. -/
def averageComp (Zc : CategoryTheory.Center C) (g : Zc ⟶ Zc) :
    (Zc.1 ⟶ 𝟙_ C) →ₗ[k] (Zc.1 ⟶ 𝟙_ C) :=
  { toFun := fun α => average (k := k) Zc.2 unitHB (g.f ≫ α)
    map_add' := fun α β => by
      rw [Preadditive.comp_add]; exact average_add (k := k) _ _ _ _
    map_smul' := fun c α => by
      rw [Linear.comp_smul]; exact average_smul (k := k) _ _ _ _ }

/-- Averaging `α ↦ g ≫ α` over `Hom(Z, 𝟙)` has the trace of `h ↦ g ≫ h` on `Hom_{Z(C)}(Z, 𝟙)`. -/
theorem trace_averageComp (hD : globalDim (k := k) (C := C) ≠ 0) (Zc : CategoryTheory.Center C)
    (g : Zc ⟶ Zc) :
    LinearMap.trace k (Zc.1 ⟶ 𝟙_ C) (averageComp k Zc g) =
      LinearMap.trace k (Zc ⟶ 𝟙_ (CategoryTheory.Center C))
        (Linear.leftComp k (𝟙_ (CategoryTheory.Center C)) g) := by
  let ιZ : (Zc ⟶ 𝟙_ (CategoryTheory.Center C)) →ₗ[k] (Zc.1 ⟶ 𝟙_ C) :=
    { toFun := fun h => h.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : averageComp k Zc g = ιZ ∘ₗ (averageHom k Zc ∘ₗ Linear.leftComp k (𝟙_ C) g.f) := rfl
  have h2 : (averageHom k Zc ∘ₗ Linear.leftComp k (𝟙_ C) g.f) ∘ₗ ιZ =
      Linear.leftComp k (𝟙_ (CategoryTheory.Center C)) g := by
    apply LinearMap.ext
    intro h
    ext
    change average (k := k) Zc.2 _ (g.f ≫ h.f) = (g ≫ h).f
    rw [← CategoryTheory.Center.comp_f]
    exact average_eq_self hD Zc.2 _ (g ≫ h).f (g ≫ h).comm
  rw [h1, LinearMap.trace_comp_comm', h2]

end Average

section Main

variable (k) in
/-- The trace of the unit block of the action of `HH₀(Z(C))` on `I(V)`. -/
def blockTrace (V : C) : TraceSpace k (CategoryTheory.Center C) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun x := leftTrace (ιV V ≫ (sActL k (induced k V) x).f ≫ πV V)
  map_add' x y := by
    rw [map_add]
    change leftTrace (ιV V ≫ ((sActL k (induced k V) x).f + (sActL k (induced k V) y).f) ≫
      πV V) = _
    erw [Preadditive.add_comp, Preadditive.comp_add, leftTrace_add]
  map_smul' c x := by
    rw [map_smul]
    change leftTrace (ιV V ≫ (c • (sActL k (induced k V) x).f) ≫ πV V) = _
    erw [Linear.smul_comp, Linear.comp_smul, leftTrace_smul]
    rfl

theorem blockTrace_cls (V : C) {Zc : CategoryTheory.Center C} (g : Zc ⟶ Zc) :
    blockTrace k V (cls g) =
      ∑ a, (eU.inv ≫ (Decomp.choose Zc.1).v unitClass a ≫ g.f) ≫
        loop Zc.2 unitHB
          ((Decomp.choose Zc.1).u unitClass a ≫ eU.hom) V := by
  change leftTrace (ιV V ≫ (sActL k (induced k V) (cls g)).f ≫ πV V) = _
  rw [sActL_cls, block_sAct, leftTrace_block]

variable (k) in
/-- The weighted sum `∑ᵢ dim(Xᵢ*) Tr(unit block of the action on I(Xᵢ))`. -/
def killing : TraceSpace k (CategoryTheory.Center C) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  ∑ i : SimpleClass C, dim k C i.repᘁ • blockTrace k i.rep

/-- The killing property: the weighted sum of the unit blocks is `dim(C)` times the trace of the
action on `Hom_{Z(C)}(Z, 𝟙)`. -/
theorem killing_cls (hD : globalDim (k := k) (C := C) ≠ 0) {Zc : CategoryTheory.Center C}
    (g : Zc ⟶ Zc) :
    killing k (cls g : TraceSpace k (CategoryTheory.Center C)) =
      (globalDim (k := k) (C := C) * unitTrace k (cls g : TraceSpace k _)) • 𝟙 (𝟙_ C) := by
  set D := Decomp.choose Zc.1
  have hsum (b' : Zc.1 ⟶ 𝟙_ C) : ∑ i : SimpleClass C, dim k C i.repᘁ •
      loop Zc.2 unitHB b' i.rep =
        globalDim (k := k) (C := C) • average (k := k) Zc.2 unitHB b' := by
    simp only [average, smul_smul, mul_inv_cancel₀ hD, one_smul]
  have e1 : killing k (cls g : TraceSpace k (CategoryTheory.Center C)) =
      ∑ a, (eU.inv ≫ D.v unitClass a ≫ g.f) ≫ ∑ i : SimpleClass C, dim k C i.repᘁ •
        loop Zc.2 unitHB (D.u unitClass a ≫ eU.hom) i.rep := by
    simp only [killing, LinearMap.sum_apply, LinearMap.smul_apply,
      blockTrace_cls, Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  have e2 : ∀ a, (eU.inv ≫ D.v unitClass a ≫ g.f) ≫ ∑ i : SimpleClass C, dim k C i.repᘁ •
      loop Zc.2 unitHB (D.u unitClass a ≫ eU.hom) i.rep =
      globalDim (k := k) (C := C) • ((eU.inv ≫ D.v unitClass a) ≫
        averageComp k Zc g (D.u unitClass a ≫ eU.hom)) := by
    intro a
    erw [hsum]
    rw [Linear.comp_smul]
    congr 1
    change _ = _ ≫ average (k := k) Zc.2 _ (g.f ≫ _)
    erw [average_comp_left (k := k) Zc.2 Zc.2 _ g.f g.comm]
    simp only [Category.assoc]
  rw [e1, Finset.sum_congr rfl fun a _ => e2 a]
  calc _ = globalDim (k := k) (C := C) • ∑ a, (eU.inv ≫ D.v unitClass a) ≫
        averageComp k Zc g (D.u unitClass a ≫ eU.hom) := Finset.smul_sum.symm
    _ = _ := by
      rw [sum_comp_eq_trace_smul (k := k) D, trace_averageComp hD, smul_smul, unitTrace_cls]

include k in
/-- The center of a spherical fusion category is trace spherical. -/
theorem isTraceSpherical_center (hC : IsSpherical C) :
    IsTraceSpherical (CategoryTheory.Center C) := fun Z f => by
  ext
  rw [leftTrace_f, rightTrace_f]
  exact leftTrace_eq_rightTrace k hC f.f

variable [PerfectField k]

/-- An element of the radical of the trace pairing of `Z(C)` has trace zero on
`Hom_{Z(C)}(-, 𝟙)`. -/
theorem unitTrace_eq_zero_of_radical (hD : globalDim (k := k) (C := C) ≠ 0)
    {x : TraceSpace k (CategoryTheory.Center C)}
    (hx : ∀ z, tracePairing k (CategoryTheory.Center C) x z = 0) : unitTrace k x = 0 := by
  have : IsSemisimple (CategoryTheory.Center C) := isSemisimple_center k hD
  have : Simple (𝟙_ (CategoryTheory.Center C)) := simple_unit_center k
  have h0 : killing k x = 0 := by
    simp only [killing, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change dim k C i.repᘁ • leftTrace (ιV i.rep ≫ (sActL k (induced k i.rep) x).f ≫ πV i.rep) = 0
    rw [sActL_eq_zero hx]
    erw [zero_comp, comp_zero]
    simp [leftTrace, qtrace]
  have h1 (y : TraceSpace k (CategoryTheory.Center C)) :
      killing k y = (globalDim (k := k) (C := C) * unitTrace k y) • 𝟙 (𝟙_ C) := by
    induction y using TraceSpace.induction with
    | zero => simp
    | add y y' hy hy' => rw [map_add, hy, hy', map_add, mul_add, add_smul]
    | cls g => exact killing_cls hD g
  rw [h1] at h0
  have h2 : globalDim (k := k) (C := C) * unitTrace k x = 0 :=
    (IsSplit.isScalar (k := k) (𝟙_ C)).1 (by beta_reduce; rw [h0, zero_smul])
  exact (mul_eq_zero.mp h2).resolve_left hD

/-- The trace pairing of `Z(C)` is nondegenerate if `dim(C) ≠ 0` and `k` is perfect. -/
theorem isNondegenerate_center (hD : globalDim (k := k) (C := C) ≠ 0) :
    IsNondegenerate k (CategoryTheory.Center C) := by
  intro x hx
  have : IsWeakFusion k (CategoryTheory.Center C) := Induction.isWeakFusion_center k hD
  have : IsSemisimple (CategoryTheory.Center C) := isSemisimple_center k hD
  have : IsFusion (AlgebraicClosure k) (ScalarExt k (AlgebraicClosure k) (CategoryTheory.Center C)) :=
    ScalarExt.isFusion_of_perfectField_of_isAlgClosed
  exact ScalarExt.unitTrace_traceMul_nondegenerate_of_scalarExt (K := AlgebraicClosure k) x
    fun y => unitTrace_eq_zero_of_radical hD (tracePairing_traceMul_eq_zero hx y)

/-- **Müger's theorem.** The center of a spherical fusion category over a perfect field with
`dim(C) ≠ 0` is weak modular. Generalizes [Müger 2003, Theorem 1.2], which assumes an algebraically
closed field; see also [BV, Theorem 2.1]. -/
theorem isWeakModular_center (hC : IsSpherical C) (hD : globalDim (k := k) (C := C) ≠ 0) :
    letI := Induction.isWeakFusion_center k hD
    IsWeakModular k (CategoryTheory.Center C) :=
  ⟨isTraceSpherical_center (k := k) hC, isNondegenerate_center hD⟩

/-- If the center of a spherical fusion category over a perfect field with `dim(C) ≠ 0` is split,
it is modular [MT, Theorem 2.1]. -/
theorem isModular_center (hC : IsSpherical C) (hD : globalDim (k := k) (C := C) ≠ 0)
    [IsSplit k (CategoryTheory.Center C)] :
    letI : IsFusion k (CategoryTheory.Center C) := { Induction.isWeakFusion_center k hD with }
    IsModular k (CategoryTheory.Center C) := by
  let _ : IsFusion k (CategoryTheory.Center C) := { Induction.isWeakFusion_center k hD with }
  exact (isWeakModular_iff_isModular k _).1 (isWeakModular_center hC hD)

/-- Over an algebraically closed extension `K` of a perfect field, the scalar extension of the
center of a spherical fusion category with `dim(C) ≠ 0` is modular. -/
theorem isModular_scalarExt_center (hC : IsSpherical C) (hD : globalDim (k := k) (C := C) ≠ 0)
    (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K] :
    letI := Induction.isWeakFusion_center k hD
    letI := isSemisimple_center k hD
    letI := ScalarExt.isFusion_of_isAlgClosed (k := k) (K := K) (C := CategoryTheory.Center C)
    IsModular K (ScalarExt k K (CategoryTheory.Center C)) := by
  let _ := Induction.isWeakFusion_center k hD
  let _ := isSemisimple_center k hD
  exact ScalarExt.isWeakModular_iff_isModular_of_isAlgClosed.1 (isWeakModular_center hC hD)

omit [PerfectField k] in
/-- In characteristic zero, the center of every spherical fusion category is weak modular: `k` is
perfect and `dim(C) ≠ 0` by `globalDim_ne_zero`. -/
theorem isWeakModular_center_of_charZero [CharZero k] (hC : IsSpherical C) :
    letI := isWeakFusion_center_of_charZero k (C := C)
    IsWeakModular k (CategoryTheory.Center C) :=
  isWeakModular_center hC (globalDim_ne_zero k)

end Main


end TensorCategory.Center
