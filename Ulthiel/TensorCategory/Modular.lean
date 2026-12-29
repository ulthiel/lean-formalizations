/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.PivotalFusion
public import Ulthiel.TensorCategory.Multiplicity
public import Ulthiel.TensorCategory.PartialTrace
public import Ulthiel.TensorCategory.SplitMono
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Modular and weak modular categories

Let `C` be a braided pivotal category over a field `k`. The S-matrix of a fusion category,
`S_ij = Tr(c_{X_j,X_i} c_{X_i,X_j})` for the simple objects `X_i` [EGNO, Definition 8.13.2],
uses that the simple objects form a basis of the space in which traces live. If `C` is not split,
an endomorphism of a simple object need not be a scalar, and the classes of the identities of the
simple objects do not span this space. We therefore work with the space itself. This is needed for
the center of a fusion category, which need not be split, see
`Ulthiel.TensorCategory.CenterModular`.

The *trace space* `HH₀(C)` is the quotient of `⨁_X End(X)` by the span of all `fg - gf`, for
`f : X ⟶ Y` and `g : Y ⟶ X`. Every trace in `C` factors through it. The *trace pairing* is
```
s([f], [g]) = Tr(c_{Y,X} ∘ c_{X,Y} ∘ (f ⊗ g)),    f ∈ End(X), g ∈ End(Y).
```
It is well defined by naturality of the braiding and cyclicity of the trace, and it is symmetric.
We call the pairing *nondegenerate* if `s(x, y) = 0` for all `y` implies `x = 0`.

If `C` is fusion, the classes `[id_{X_i}]` of the simple objects form a basis of `HH₀(C)`, and the
Gram matrix of `s` in this basis is the S-matrix. Hence the pairing is nondegenerate if and only if
the S-matrix is invertible (`isNondegenerate_iff_det_sMatrix_ne_zero`).

## Main definitions

* `TensorCategory.TraceSpace`: the trace space `HH₀(C)`.
* `TensorCategory.tracePairing`: the trace pairing.
* `TensorCategory.IsTraceSpherical`: left and right traces agree [BV, Section 1E].
* `TensorCategory.IsModular`: a braided spherical fusion category with invertible S-matrix
  [EGNO, Definition 8.13.4], [MT, Section 2.4].
* `TensorCategory.IsWeakModular`: a braided spherical weak fusion category with nondegenerate trace
  pairing.

## Main results

* `TensorCategory.TraceSpace.span_cls_simple`: `HH₀(C)` is spanned by the classes of endomorphisms
  of simple objects, if `C` is semisimple. In particular it is finite-dimensional for a weak fusion
  category.
* `TensorCategory.isNondegenerate_iff_det_sMatrix_ne_zero`: for a fusion category, the trace
  pairing is nondegenerate if and only if the S-matrix is invertible.
* `TensorCategory.isWeakModular_iff_isModular`: a fusion category is weak modular if and only if it
  is modular.

## Comparison with the literature

* [EGNO, Definition 8.13.4] and [MT, Section 2.4] define a modular category as a pre-modular
  category with invertible S-matrix; EGNO assume that `k` is algebraically closed of characteristic
  zero. For us a modular category is split, as fusion categories are.
* For a weak fusion category, [MT, Section 2.4] uses the same n×n matrix `S`. It is the restriction
  of the trace pairing to the span of the `[id_{X_i}]`, which is a proper subspace of `HH₀(C)` if
  some `End(X_i)` has a center larger than `k`. We use the full trace pairing instead. The weak
  modular categories are those whose scalar extension to a splitting field is modular, see
  `Ulthiel.TensorCategory.ScalarExtensionModular`.
* [BV, Section 3E] define modularity over any commutative ring by nondegeneracy of a Hopf pairing
  on the coend, after [Lyubashenko 1995]; for fusion categories this is equivalent to the
  invertibility of `S` [BV, Remark 3.4]. The coend is formalized in
  `Ulthiel.TensorCategory.Coend`, but not its Hopf algebra structure or this pairing.
* EGNO call a pivotal structure spherical if `dim(X) = dim(X*)` for all `X` [EGNO, Definition
  4.7.14]; for fusion categories this is equivalent to `Tr^L = Tr^R` [EGNO, Theorem 4.7.15], see
  `isTraceSpherical_iff_isSpherical`. For weak fusion categories we use `Tr^L = Tr^R`, as
  [BV, Section 1E] do; the trace pairing is defined with the left trace.

## References

* [BV] A. Bruguières, A. Virelizier, *On the center of fusion categories*, Pacific J. Math. 264
  (2013), 1–30.
* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module Finset

universe w v u

namespace TensorCategory

set_option linter.unusedSectionVars false

attribute [local instance] Abelian.hasFiniteBiproducts

section TraceSpace

open Classical

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The span of the commutators `fg - gf` in `⨁_X End(X)`. -/
def commutatorSpan : Submodule k (DirectSum C fun X : C => X ⟶ X) :=
  Submodule.span k {v | ∃ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
    v = DirectSum.lof k C (fun X : C => X ⟶ X) X (f ≫ g) -
      DirectSum.lof k C (fun X : C => X ⟶ X) Y (g ≫ f)}

/-- The trace space `HH₀(C)`: the quotient of `⨁_X End(X)` by the commutators. -/
def TraceSpace : Type _ := (DirectSum C fun X : C => X ⟶ X) ⧸ commutatorSpan k C

instance : AddCommGroup (TraceSpace k C) := Submodule.Quotient.addCommGroup _
instance : Module k (TraceSpace k C) := Submodule.Quotient.module _

namespace TraceSpace

variable {k C}

/-- The class of an endomorphism in `HH₀(C)`, as a linear map. -/
def clsL (X : C) : (X ⟶ X) →ₗ[k] TraceSpace k C :=
  (commutatorSpan k C).mkQ ∘ₗ DirectSum.lof k C (fun X : C => X ⟶ X) X

/-- The class of an endomorphism in `HH₀(C)`. -/
def cls {X : C} (f : X ⟶ X) : TraceSpace k C := clsL X f

theorem cls_add {X : C} (f g : X ⟶ X) : (cls (f + g) : TraceSpace k C) = cls f + cls g :=
  map_add _ _ _

theorem cls_smul {X : C} (c : k) (f : X ⟶ X) : (cls (c • f) : TraceSpace k C) = c • cls f :=
  map_smul _ _ _

theorem cls_zero (X : C) : (cls (0 : X ⟶ X) : TraceSpace k C) = 0 := map_zero _

theorem cls_sum {X : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) :
    (cls (∑ i ∈ s, f i) : TraceSpace k C) = ∑ i ∈ s, cls (f i) := map_sum _ _ _

/-- Classes are invariant under cyclic permutation. -/
theorem cls_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    (cls (f ≫ g) : TraceSpace k C) = cls (g ≫ f) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨X, Y, f, g, rfl⟩

/-- Classes are invariant under conjugation. -/
theorem cls_conj {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    (cls (e.hom ≫ f ≫ e.inv) : TraceSpace k C) = cls f := by
  rw [cls_comp_comm, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- An induction principle: every element of `HH₀(C)` is a sum of classes. -/
theorem induction {P : TraceSpace k C → Prop} (x : TraceSpace k C) (zero : P 0)
    (cls : ∀ {X : C} (f : X ⟶ X), P (cls f)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero
  | of X f => exact cls f
  | add v w hv hw => rw [map_add]; exact add _ _ hv hw

/-- Two linear maps out of `HH₀(C)` agree if they agree on classes. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] {φ ψ : TraceSpace k C →ₗ[k] M}
    (h : ∀ {X : C} (f : X ⟶ X), φ (cls f) = ψ (cls f)) : φ = ψ := by
  ext x
  induction x using induction with
  | zero => rw [map_zero, map_zero]
  | cls f => exact h f
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A family of linear maps `End(X) → M` that is invariant under cyclic permutation descends to
`HH₀(C)`. -/
def lift {M : Type*} [AddCommGroup M] [Module k M] (t : ∀ X : C, (X ⟶ X) →ₗ[k] M)
    (ht : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), t X (f ≫ g) = t Y (g ≫ f)) :
    TraceSpace k C →ₗ[k] M :=
  (commutatorSpan k C).liftQ (DirectSum.toModule k C M t) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, Y, f, g, rfl⟩
    simp [ht f g])

@[simp]
theorem lift_cls {M : Type*} [AddCommGroup M] [Module k M] (t : ∀ X : C, (X ⟶ X) →ₗ[k] M)
    (ht : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), t X (f ≫ g) = t Y (g ≫ f)) {X : C} (f : X ⟶ X) :
    lift t ht (cls f) = t X f := by
  change (commutatorSpan k C).liftQ _ _
    ((commutatorSpan k C).mkQ (DirectSum.lof k C (fun X : C => X ⟶ X) X f)) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, DirectSum.toModule_lof]

end TraceSpace

end TraceSpace

/-! ### Semisimple categories -/

section Semisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

namespace TraceSpace

/-- In a semisimple category, the class of an endomorphism is a sum of classes of endomorphisms of
simple objects. -/
theorem mem_span_simple [IsSemisimple C] {X : C} (f : X ⟶ X) :
    (cls f : TraceSpace k C) ∈
      Submodule.span k (⋃ i : SimpleClass C, Set.range (clsL (k := k) i.rep)) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  rw [← cls_conj e.symm, Iso.symm_hom, Iso.symm_inv]
  set F := e.inv ≫ f ≫ e.hom
  have hF : F = ∑ q, F ≫ biproduct.π S q ≫ biproduct.ι S q := by
    rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  rw [hF, cls_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  have := hS q
  rw [← Category.assoc, cls_comp_comm, ← Category.assoc]
  set g := biproduct.ι S q ≫ F ≫ biproduct.π S q
  have hg : biproduct.ι S q ≫ F ≫ biproduct.π S q = g := rfl
  rw [Category.assoc, hg]
  refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨SimpleClass.mk (S q), ?_⟩)
  exact ⟨(SimpleClass.repIso (S q)).hom ≫ g ≫ (SimpleClass.repIso (S q)).inv,
    cls_conj (SimpleClass.repIso (S q)) g⟩

/-- In a semisimple category, `HH₀(C)` is spanned by the classes of endomorphisms of simple
objects. -/
theorem span_cls_simple [IsSemisimple C] :
    Submodule.span k (⋃ i : SimpleClass C, Set.range (clsL (k := k) i.rep)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  induction x using induction with
  | zero => exact Submodule.zero_mem _
  | cls f => exact mem_span_simple f
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- The trace space of a semisimple category with finitely many simple objects and
finite-dimensional morphism spaces is finite-dimensional. -/
theorem finiteDimensional [IsSemisimple C] [HasFinitelyManySimples C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] : FiniteDimensional k (TraceSpace k C) := by
  have htop : (⊤ : Submodule k (TraceSpace k C)) =
      ⨆ i : SimpleClass C, LinearMap.range (clsL (k := k) i.rep) := by
    rw [← span_cls_simple (k := k) (C := C), Submodule.span_iUnion]
    congr 1
    ext i : 1
    rw [← LinearMap.coe_range, Submodule.span_eq]
  refine Module.finite_def.mpr ?_
  rw [htop]
  exact Submodule.fg_iSup _ fun i => Module.Finite.iff_fg.mp inferInstance

/-- In a split semisimple category, `HH₀(C)` is spanned by the classes of the identities of the
simple objects. -/
theorem span_cls_id [IsSemisimple C] [IsSplit k C] :
    Submodule.span k (Set.range fun i : SimpleClass C => (cls (𝟙 i.rep) : TraceSpace k C)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← span_cls_simple (k := k) (C := C), Submodule.span_le]
  intro x hx
  obtain ⟨i, f, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨c, hc⟩ := (IsSplit.isScalar (k := k) i.rep).2 f
  change c • 𝟙 _ = f at hc
  rw [← hc]
  change cls (c • 𝟙 i.rep) ∈ _
  rw [cls_smul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

variable (k) in
/-- The trace functional `f ↦ tr(h ↦ h ≫ f)` on `End(X)`, acting on `Hom(R, X)`. -/
def homTrace [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (R : C) : TraceSpace k C →ₗ[k] k :=
  lift (fun X => LinearMap.trace k (R ⟶ X) ∘ₗ
      { toFun := fun f => Linear.rightComp k R f
        map_add' := fun f g => by ext h; simp
        map_smul' := fun c f => by ext h; simp })
    (fun {X Y} f g => by
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      have h1 : Linear.rightComp k R (f ≫ g) =
          Linear.rightComp k R g ∘ₗ Linear.rightComp k R f := by ext h; simp
      have h2 : Linear.rightComp k R (g ≫ f) =
          Linear.rightComp k R f ∘ₗ Linear.rightComp k R g := by ext h; simp
      rw [h1, h2, LinearMap.trace_comp_comm'])

theorem homTrace_cls [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (R : C) {X : C} (f : X ⟶ X) :
    homTrace k R (cls f) = LinearMap.trace k (R ⟶ X) (Linear.rightComp k R f) := by
  simp [homTrace]

/-- In a split semisimple category, the classes of the identities of the simple objects are
linearly independent. -/
theorem linearIndependent_cls_id [IsSemisimple C] [IsSplit k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    LinearIndependent k fun i : SimpleClass C => (cls (𝟙 i.rep) : TraceSpace k C) := by
  have key (i j : SimpleClass C) :
      homTrace k i.rep (cls (𝟙 j.rep)) = if i = j then 1 else 0 := by
    rw [homTrace_cls]
    have : Linear.rightComp k i.rep (𝟙 j.rep) = LinearMap.id := by ext h; simp
    rw [this, LinearMap.trace_id, finrank_hom_simple k]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬Nonempty (i.rep ≅ j.rep) := fun h' => h ((SimpleClass.eq_iff i j).mpr h')
      simp [h, h']
  refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
  have := congrArg (homTrace k i.rep) hc
  rw [map_sum, map_zero] at this
  simp only [map_smul, key, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simpa [Finset.sum_ite_eq, hi] using this

end TraceSpace

end Semisimple

/-! ### The trace pairing -/

section Pairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [BraidedCategory C]

attribute [-instance] hasRightDualUnit

open BraidedCategory

/-- The double braiding is natural. -/
theorem doubleBraiding_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (β_ X' Y').hom ≫ (β_ Y' X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (f ⊗ₘ g) := by
  rw [braiding_naturality_assoc, braiding_naturality]

variable {k}

/-- The value `Tr(c_{Y,X} ∘ c_{X,Y} ∘ (f ⊗ g))` of the trace pairing on `f ∈ End(X)` and
`g ∈ End(Y)`. -/
def pairHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) : 𝟙_ C ⟶ 𝟙_ C :=
  leftTrace ((f ⊗ₘ g) ≫ (β_ X Y).hom ≫ (β_ Y X).hom)

/-- The trace pairing is symmetric. -/
theorem pairHom_symm {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) : pairHom f g = pairHom g f := by
  unfold pairHom
  rw [← Category.assoc, leftTrace_comp, ← braiding_naturality_assoc]

/-- The trace pairing is invariant under cyclic permutation in the first variable. -/
theorem pairHom_comp_left {X X' Y : C} (a : X ⟶ X') (b : X' ⟶ X) (g : Y ⟶ Y) :
    pairHom (a ≫ b) g = pairHom (b ≫ a) g := by
  unfold pairHom
  have h1 : (a ≫ b) ⊗ₘ g = (a ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 Y) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : (b ≫ a) ⊗ₘ g = (b ⊗ₘ 𝟙 Y) ≫ (a ⊗ₘ g) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1, h2, Category.assoc, doubleBraiding_naturality b (𝟙 Y)]
  simp only [← Category.assoc]
  rw [leftTrace_comp]
  simp only [Category.assoc]

theorem pairHom_add_left {X Y : C} (f f' : X ⟶ X) (g : Y ⟶ Y) :
    pairHom (f + f') g = pairHom f g + pairHom f' g := by
  simp [pairHom, MonoidalPreadditive.add_tensor, leftTrace_add]

theorem pairHom_smul_left {X Y : C} (c : k) (f : X ⟶ X) (g : Y ⟶ Y) :
    pairHom (c • f) g = c • pairHom f g := by
  simp [pairHom, tensorHom_def, leftTrace_smul]

variable (k) in
/-- The trace pairing against a fixed `g ∈ End(Y)`, as a linear form on `HH₀(C)`. -/
def pairingLeft {Y : C} (g : Y ⟶ Y) : TraceSpace k C →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  TraceSpace.lift
    (fun _ => { toFun := fun f => pairHom f g
                map_add' := fun f f' => pairHom_add_left f f' g
                map_smul' := fun c f => pairHom_smul_left c f g })
    (fun a b => pairHom_comp_left a b g)

@[simp]
theorem pairingLeft_cls {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    pairingLeft k g (TraceSpace.cls f) = pairHom f g := by
  simp [pairingLeft]

variable (k C) in
/-- The trace pairing `s : HH₀(C) × HH₀(C) → End(𝟙)`,
`s([f], [g]) = Tr(c_{Y,X} ∘ c_{X,Y} ∘ (f ⊗ g))`. -/
def tracePairing : TraceSpace k C →ₗ[k] TraceSpace k C →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  (TraceSpace.lift
    (fun Y => { toFun := fun g => pairingLeft k g
                map_add' := fun g g' => TraceSpace.hom_ext fun f => by
                  simp [pairHom_symm f, pairHom_add_left]
                map_smul' := fun c g => TraceSpace.hom_ext fun f => by
                  simp [pairHom_symm f, pairHom_smul_left] })
    (fun a b => TraceSpace.hom_ext fun f => by
      simp [pairHom_symm f, pairHom_comp_left])).flip

@[simp]
theorem tracePairing_cls {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    tracePairing k C (TraceSpace.cls f) (TraceSpace.cls g) = pairHom f g := by
  rw [tracePairing, LinearMap.flip_apply, TraceSpace.lift_cls]
  · exact pairingLeft_cls f g
  · intro _ _ a b
    exact TraceSpace.hom_ext fun f => by simp [pairHom_symm f, pairHom_comp_left]

/-- The trace pairing is symmetric. -/
theorem tracePairing_symm (x y : TraceSpace k C) : tracePairing k C x y = tracePairing k C y x := by
  induction x using TraceSpace.induction with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | cls f =>
    induction y using TraceSpace.induction with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | cls g => simp [pairHom_symm f]

variable (k C) in
/-- The trace pairing is nondegenerate. -/
def IsNondegenerate : Prop := ∀ x : TraceSpace k C, (∀ y, tracePairing k C x y = 0) → x = 0

variable (C) in
/-- A pivotal category is trace spherical if left and right traces agree [BV, Section 1E]. -/
def IsTraceSpherical : Prop := ∀ ⦃X : C⦄ (f : X ⟶ X), leftTrace f = rightTrace f

end Pairing

/-! ### The product of the trace space and the radical of the trace pairing -/

section Product

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open TraceSpace

theorem tensorHom_add_left' {X X' Y Y' : C} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g := MonoidalPreadditive.add_tensor f f' g

theorem tensorHom_smul_left' {X X' Y Y' : C} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by simp [tensorHom_def]

theorem tensorHom_add_right' {X X' Y Y' : C} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g' := MonoidalPreadditive.tensor_add f g g'

theorem tensorHom_smul_right' {X X' Y Y' : C} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by simp [tensorHom_def]

variable (k) in
/-- Multiplication by the class of `g ∈ End(Y)` on `HH₀(C)`: `[f] ↦ [f ⊗ g]`. -/
def mulRight {Y : C} (g : Y ⟶ Y) : TraceSpace k C →ₗ[k] TraceSpace k C :=
  lift (fun _ =>
    { toFun := fun f => cls (f ⊗ₘ g)
      map_add' := fun f f' => by rw [tensorHom_add_left', cls_add]
      map_smul' := fun c f => by rw [tensorHom_smul_left', cls_smul]; rfl })
    (fun a b => by
      change cls ((a ≫ b) ⊗ₘ g) = cls ((b ≫ a) ⊗ₘ g)
      have h1 : (a ≫ b) ⊗ₘ g = (a ⊗ₘ g) ≫ (b ⊗ₘ 𝟙 _) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : (b ≫ a) ⊗ₘ g = (b ⊗ₘ 𝟙 _) ≫ (a ⊗ₘ g) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      rw [h1, h2, cls_comp_comm])

@[simp]
theorem mulRight_cls {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    mulRight k g (cls f : TraceSpace k C) = cls (f ⊗ₘ g) := by
  simp [mulRight]

variable (k C) in
/-- The product `[f] · [g] = [f ⊗ g]` of `HH₀(C)`. -/
def traceMul : TraceSpace k C →ₗ[k] TraceSpace k C →ₗ[k] TraceSpace k C :=
  (lift (fun _ =>
    { toFun := fun g => mulRight k g
      map_add' := fun g g' => hom_ext fun f => by simp [tensorHom_add_right', cls_add]
      map_smul' := fun c g => hom_ext fun f => by simp [tensorHom_smul_right', cls_smul] })
    (fun a b => hom_ext fun f => by
      change mulRight k (a ≫ b) (cls f) = mulRight k (b ≫ a) (cls f)
      rw [mulRight_cls, mulRight_cls]
      have h1 : f ⊗ₘ (a ≫ b) = (𝟙 _ ⊗ₘ a) ≫ (f ⊗ₘ b) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have h2 : f ⊗ₘ (b ≫ a) = (f ⊗ₘ b) ≫ (𝟙 _ ⊗ₘ a) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      rw [h1, h2, cls_comp_comm])).flip

@[simp]
theorem traceMul_cls {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    traceMul k C (cls f) (cls g) = (cls (f ⊗ₘ g) : TraceSpace k C) := by
  rw [traceMul, LinearMap.flip_apply, lift_cls]
  · exact mulRight_cls f g
  · intro _ _ a b
    exact hom_ext fun f => by
      change mulRight k (a ≫ b) (cls f) = mulRight k (b ≫ a) (cls f)
      rw [mulRight_cls, mulRight_cls]
      have h1 : f ⊗ₘ (a ≫ b) = (𝟙 _ ⊗ₘ a) ≫ (f ⊗ₘ b) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have h2 : f ⊗ₘ (b ≫ a) = (f ⊗ₘ b) ≫ (𝟙 _ ⊗ₘ a) := by
        rw [tensorHom_comp_tensorHom, Category.comp_id]
      rw [h1, h2, cls_comp_comm]

end Product

/-! ### The trace form -/

section TraceForm

variable {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimple C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]

attribute [-instance] hasRightDualUnit

/-- In a semisimple category, every epimorphism has a right inverse. -/
theorem exists_section {X P : C} (e : X ⟶ P) [Epi e] : ∃ s : P ⟶ X, s ≫ e = 𝟙 P := by
  obtain ⟨q, hq⟩ := exists_retraction (kernel.ι e)
  have hg : kernel.ι e ≫ (𝟙 X - q ≫ kernel.ι e) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, reassoc_of% hq, sub_self]
  refine ⟨Abelian.epiDesc e _ hg, (cancel_epi e).1 ?_⟩
  rw [← Category.assoc, Abelian.comp_epiDesc, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, kernel.condition, comp_zero, sub_zero, Category.comp_id]

/-- A morphism `P ⊗ P* ⟶ 𝟙` is `b ⊗ 1` followed by the evaluation, for some `b : P ⟶ P**`. -/
theorem exists_eq_whiskerRight_evaluation {P : C} (r : P ⊗ Pᘁ ⟶ 𝟙_ C) :
    ∃ b : P ⟶ (Pᘁ)ᘁ, r = b ▷ Pᘁ ≫ ε_ Pᘁ (Pᘁ)ᘁ := by
  refine ⟨(ρ_ P).inv ≫ P ◁ η_ Pᘁ (Pᘁ)ᘁ ≫ (α_ _ _ _).inv ≫ r ▷ (Pᘁ)ᘁ ≫ (λ_ _).hom, ?_⟩
  calc r = 𝟙 _ ⊗≫ (P ◁ (η_ Pᘁ (Pᘁ)ᘁ ▷ Pᘁ ⊗≫ Pᘁ ◁ ε_ Pᘁ (Pᘁ)ᘁ)) ⊗≫ r := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ Pᘁ (Pᘁ)ᘁ ▷ Pᘁ ⊗≫ (((P ⊗ Pᘁ) ◁ ε_ Pᘁ (Pᘁ)ᘁ) ≫ r ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [whisker_exchange]; simp only [comp_whiskerRight]; monoidal

/-- In a semisimple pivotal category with simple unit, every nonzero object has an endomorphism
with nonzero trace. -/
theorem exists_leftTrace_ne_zero [Simple (𝟙_ C)] {P : C} (hP : 𝟙 P ≠ 0) :
    ∃ y : P ⟶ P, leftTrace y ≠ 0 := by
  have hη : η_ P Pᘁ ≠ 0 := by
    intro h
    have := ExactPairing.evaluation_coevaluation P Pᘁ
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
    apply hP
    rw [← cancel_epi (λ_ P).hom, ← cancel_mono (ρ_ P).inv, comp_zero, zero_comp, Category.comp_id,
      ← this]
  obtain ⟨p, hp⟩ := exists_comp_eq_id (η_ P Pᘁ) hη
  obtain ⟨b, hb⟩ := exists_eq_whiskerRight_evaluation p
  refine ⟨b ≫ (pivot P).inv, ?_⟩
  rw [leftTrace, Category.assoc, Iso.inv_hom_id, Category.comp_id, qtrace, ← hb, hp]
  exact id_ne_zero (𝟙_ C)

/-- The trace form is nondegenerate: in a semisimple pivotal category with simple unit, if
`Tr(a b) = 0` for all `b`, then `a = 0`. -/
theorem eq_zero_of_leftTrace_comp_eq_zero [Simple (𝟙_ C)] {X Y : C} (a : X ⟶ Y)
    (h : ∀ b : Y ⟶ X, leftTrace (a ≫ b) = 0) : a = 0 := by
  by_contra ha
  -- Factor `a = e ≫ m` through its image, with `e` split epi and `m` split mono.
  obtain ⟨r, hr⟩ := exists_retraction (Limits.image.ι a)
  obtain ⟨s, hs⟩ := exists_section (factorThruImage a)
  have hP : 𝟙 (Limits.image a) ≠ 0 := by
    intro h0
    apply ha
    rw [← Limits.image.fac a, ← Category.id_comp (Limits.image.ι a), h0, zero_comp, comp_zero]
  obtain ⟨y, hy⟩ := exists_leftTrace_ne_zero hP
  apply hy
  calc leftTrace y = leftTrace ((factorThruImage a ≫ Limits.image.ι a) ≫ r ≫ y ≫ s) := by
        rw [Category.assoc, reassoc_of% hr, leftTrace_comp, Category.assoc, hs, Category.comp_id]
    _ = 0 := by rw [Limits.image.fac]; exact h _

end TraceForm

section Radical

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [BraidedCategory C]

attribute [-instance] hasRightDualUnit

open TraceSpace BraidedCategory

/-- The partial trace of a morphism `X ◁ N`, up to associators, is `X ◁ ptr N`. -/
theorem ptr_associator_whiskerLeft {X W Y : C} (N : W ⊗ Y ⟶ W ⊗ Y) :
    ptr ((α_ X W Y).hom ≫ X ◁ N ≫ (α_ X W Y).inv) = X ◁ ptr N := by
  rw [ptr_eq, ptr_eq]
  simp only [comp_whiskerRight]
  monoidal

/-- The action of `g ∈ End(Y)` on an object `W` by the double braiding,
`ptr_Y(c_{Y,W} (g ⊗ 1) c_{W,Y})`. -/
def sAct {Y : C} (g : Y ⟶ Y) (W : C) : W ⟶ W :=
  ptr ((β_ W Y).hom ≫ g ▷ W ≫ (β_ Y W).hom)

/-- The action commutes with endomorphisms of `W`. -/
theorem sAct_comm {Y W : C} (g : Y ⟶ Y) (h : W ⟶ W) : sAct g W ≫ h = h ≫ sAct g W := by
  unfold sAct
  rw [← ptr_comp_whiskerRight, ← ptr_whiskerRight_comp]
  congr 1
  simp only [Category.assoc, braiding_naturality_left, braiding_naturality_left_assoc,
    braiding_naturality_right_assoc]
  rw [whisker_exchange]

/-- The pairing with a product: `s([f ⊗ g], [h]) = s([f], [φ(g) h])`. -/
theorem pairHom_tensor_left {X Y W : C} (f : X ⟶ X) (g : Y ⟶ Y) (h : W ⟶ W) :
    pairHom (f ⊗ₘ g) h = pairHom f (sAct g W ≫ h) := by
  -- The comparison `(X ⊗ Y) ⊗ W ≅ (X ⊗ W) ⊗ Y` and its counterpart with the other braiding.
  let e : (X ⊗ Y) ⊗ W ⟶ (X ⊗ W) ⊗ Y := (α_ X Y W).hom ≫ X ◁ (β_ Y W).hom ≫ (α_ X W Y).inv
  let e' : (X ⊗ W) ⊗ Y ⟶ (X ⊗ Y) ⊗ W := (α_ X W Y).hom ≫ X ◁ (β_ W Y).hom ≫ (α_ X Y W).inv
  have hL : ((f ⊗ₘ g) ⊗ₘ h) ≫ (β_ (X ⊗ Y) W).hom ≫ (β_ W (X ⊗ Y)).hom =
      ((f ⊗ₘ g) ⊗ₘ h) ≫ e ≫ ((β_ X W).hom ≫ (β_ W X).hom) ▷ Y ≫ e' := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp [e, e']
  have he : ((f ⊗ₘ g) ⊗ₘ h) ≫ e = e ≫ ((f ⊗ₘ h) ⊗ₘ g) := by
    simp only [e, Category.assoc]
    rw [associator_naturality_assoc, ← associator_inv_naturality]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [tensorHom_def' f (g ⊗ₘ h), tensorHom_def' f (h ⊗ₘ g), Category.assoc,
      ← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_naturality]
  have hee : e' ≫ e = (α_ X W Y).hom ≫ X ◁ ((β_ W Y).hom ≫ (β_ Y W).hom) ≫ (α_ X W Y).inv := by
    simp [e, e']
  have hg : (X ⊗ W) ◁ g ≫ (α_ X W Y).hom ≫ X ◁ ((β_ W Y).hom ≫ (β_ Y W).hom) ≫ (α_ X W Y).inv =
      (α_ X W Y).hom ≫ X ◁ (W ◁ g ≫ (β_ W Y).hom ≫ (β_ Y W).hom) ≫ (α_ X W Y).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc]
  unfold pairHom
  rw [hL, ← Category.assoc, he, Category.assoc, leftTrace_comp, Category.assoc, Category.assoc,
    hee, tensorHom_def ((f ⊗ₘ h)) g, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, hg, leftTrace_eq_leftTrace_ptr, ptr_whiskerRight_comp,
    ptr_associator_whiskerLeft, braiding_naturality_right_assoc, ← sAct, leftTrace_comp,
    ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- `s([x] · [g], [h]) = s(x, [φ(g) h])`. -/
theorem tracePairing_traceMul_cls (x : TraceSpace k C) {Y W : C} (g : Y ⟶ Y) (h : W ⟶ W) :
    tracePairing k C (traceMul k C x (cls g)) (cls h) =
      tracePairing k C x (cls (sAct g W ≫ h)) := by
  induction x using TraceSpace.induction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | cls f => rw [traceMul_cls, tracePairing_cls, tracePairing_cls, pairHom_tensor_left]

/-- The radical of the trace pairing is an ideal. -/
theorem tracePairing_traceMul_eq_zero {x : TraceSpace k C} (hx : ∀ z, tracePairing k C x z = 0)
    (y z : TraceSpace k C) : tracePairing k C (traceMul k C x y) z = 0 := by
  induction y using TraceSpace.induction with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy', add_zero]
  | cls g =>
    induction z using TraceSpace.induction with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
    | cls h => rw [tracePairing_traceMul_cls, hx]

/-- The pairing with the unit is the trace. -/
theorem pairHom_unit_left {W : C} (h : W ⟶ W) : pairHom (𝟙 (𝟙_ C)) h = leftTrace h := by
  unfold pairHom
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right, id_tensorHom]
  have : 𝟙_ C ◁ h ≫ ((λ_ W).hom ≫ (ρ_ W).inv) ≫ (ρ_ W).hom ≫ (λ_ W).inv =
      (λ_ W).hom ≫ h ≫ (λ_ W).inv := by simp
  rw [this, leftTrace_conj (λ_ W) h]

/-- The trace pairing in terms of the action: `s([g], [h]) = Tr(φ(g) h)`. -/
theorem pairHom_eq_leftTrace_sAct {Y W : C} (g : Y ⟶ Y) (h : W ⟶ W) :
    pairHom g h = leftTrace (sAct g W ≫ h) := by
  have hg : 𝟙 (𝟙_ C) ⊗ₘ g = (λ_ Y).hom ≫ g ≫ (λ_ Y).inv := by
    rw [id_tensorHom, ← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have := pairHom_tensor_left (𝟙 (𝟙_ C)) g h
  rw [hg, pairHom_comp_left, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    pairHom_unit_left] at this
  exact this

theorem ptr_add {X Y A : C} (g g' : X ⊗ A ⟶ Y ⊗ A) : ptr (g + g') = ptr g + ptr g' := by
  simp [ptr, MonoidalPreadditive.add_whiskerRight]

theorem ptr_smul {X Y A : C} (c : k) (g : X ⊗ A ⟶ Y ⊗ A) : ptr (c • g) = c • ptr g := by
  simp [ptr]

theorem sAct_comp_comm {Y Y' W : C} (a : Y ⟶ Y') (b : Y' ⟶ Y) :
    sAct (a ≫ b) W = sAct (b ≫ a) W := by
  unfold sAct
  have h1 : (β_ W Y).hom ≫ (a ≫ b) ▷ W ≫ (β_ Y W).hom =
      W ◁ a ≫ ((β_ W Y').hom ≫ b ▷ W ≫ (β_ Y W).hom) := by
    rw [comp_whiskerRight, Category.assoc, ← braiding_naturality_right_assoc]
  have h2 : ((β_ W Y').hom ≫ b ▷ W ≫ (β_ Y W).hom) ≫ W ◁ a =
      (β_ W Y').hom ≫ (b ≫ a) ▷ W ≫ (β_ Y' W).hom := by
    rw [Category.assoc, Category.assoc, ← braiding_naturality_left, comp_whiskerRight,
      Category.assoc]
  rw [h1, ptr_cyclic, h2]

variable (k) in
/-- The action of `HH₀(C)` on an object `W` by the double braiding. -/
def sActL (W : C) : TraceSpace k C →ₗ[k] (W ⟶ W) :=
  lift (fun _ =>
    { toFun := fun g => sAct g W
      map_add' := fun g g' => by simp only [sAct, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, ptr_add]
      map_smul' := fun c g => by simp only [sAct, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, ptr_smul]; rfl })
    (fun a b => sAct_comp_comm a b)

theorem sActL_cls {Y W : C} (g : Y ⟶ Y) : sActL k W (cls g) = sAct g W := by
  simp [sActL]

/-- `s(x, [h]) = Tr(φ(x) h)`. -/
theorem tracePairing_cls_right (x : TraceSpace k C) {W : C} (h : W ⟶ W) :
    tracePairing k C x (cls h) = leftTrace (sActL k W x ≫ h) := by
  induction x using TraceSpace.induction with
  | zero => simp [leftTrace, qtrace]
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, hx, hx', map_add, Preadditive.add_comp, leftTrace_add]
  | cls g => rw [tracePairing_cls, sActL_cls, pairHom_eq_leftTrace_sAct]

/-- In a semisimple category with simple unit, an element of the radical of the trace pairing acts
by zero on every object. -/
theorem sActL_eq_zero [IsSemisimple C] [Simple (𝟙_ C)] {x : TraceSpace k C}
    (hx : ∀ z, tracePairing k C x z = 0) (W : C) : sActL k W x = 0 :=
  eq_zero_of_leftTrace_comp_eq_zero _ fun h => by rw [← tracePairing_cls_right, hx]

end Radical


/-! ### The Frobenius form -/

section Frobenius

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open TraceSpace

variable (k) in
/-- The trace functional `[f] ↦ tr(h ↦ f ≫ h)` on `HH₀(C)`, acting on `Hom(X, 𝟙)`. -/
def unitTrace [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] : TraceSpace k C →ₗ[k] k :=
  lift (fun X => LinearMap.trace k (X ⟶ 𝟙_ C) ∘ₗ
      { toFun := fun f => Linear.leftComp k (𝟙_ C) f
        map_add' := fun f g => by ext h; simp
        map_smul' := fun c f => by ext h; simp })
    (fun {X Y} f g => by
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      have h1 : Linear.leftComp k (𝟙_ C) (f ≫ g) =
          Linear.leftComp k (𝟙_ C) f ∘ₗ Linear.leftComp k (𝟙_ C) g := by ext h; simp
      have h2 : Linear.leftComp k (𝟙_ C) (g ≫ f) =
          Linear.leftComp k (𝟙_ C) g ∘ₗ Linear.leftComp k (𝟙_ C) f := by ext h; simp
      rw [h1, h2, LinearMap.trace_comp_comm'])

theorem unitTrace_cls [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {X : C} (f : X ⟶ X) :
    unitTrace k (cls f : TraceSpace k C) = LinearMap.trace k (X ⟶ 𝟙_ C) (Linear.leftComp k _ f) := by
  simp [unitTrace]

variable [RigidCategory C]

/-- For a fusion category, the Frobenius form `(x, y) ↦ t(x · y)` is nondegenerate, where `t` is
`unitTrace`: in the basis of simple objects it is the permutation matrix of duality. -/
theorem unitTrace_traceMul_nondegenerate [IsFusion k C] (x : TraceSpace k C)
    (hx : ∀ y, unitTrace k (traceMul k C x y) = 0) : x = 0 := by
  classical
  have : IsSemisimple C := (IsFusion.toIsWeakFusion (k := k) (C := C)).toIsSemisimple
  set v : SimpleClass C → TraceSpace k C := fun i => cls (𝟙 i.rep)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
    ((span_cls_id (k := k) (C := C)) ▸ Submodule.mem_top : x ∈ Submodule.span k (Set.range v))
  -- For every class `i`, a class `j` with `X_j* ≅ X_i`.
  have hdual (i : SimpleClass C) : ∃ j : SimpleClass C, Nonempty (j.repᘁ ≅ i.rep) := by
    refine ⟨SimpleClass.mk (ᘁi.rep), ⟨?_⟩⟩
    let e := SimpleClass.repIso (ᘁi.rep)
    exact { hom := (e.inv)ᘁ, inv := (e.hom)ᘁ
            hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
            inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id] } ≪≫
      rightDualIso (Y₁ := (ᘁi.rep)ᘁ) inferInstance (HasLeftDual.exact (Y := i.rep))
  -- The value of the Frobenius form on two simple objects.
  have hval (l j : SimpleClass C) :
      unitTrace k (traceMul k C (cls (𝟙 l.rep)) (cls (𝟙 j.rep))) =
        if Nonempty (l.rep ≅ j.repᘁ) then 1 else 0 := by
    simp only [traceMul_cls, id_tensorHom_id, unitTrace_cls]
    have : Linear.leftComp k (𝟙_ C) (𝟙 (l.rep ⊗ j.rep)) = LinearMap.id := by ext h; simp
    rw [this, LinearMap.trace_id,
      (tensorRightHomLinearEquiv k l.rep j.rep j.repᘁ (𝟙_ C)).finrank_eq,
      (Linear.homCongr k (Iso.refl l.rep) (λ_ j.repᘁ)).finrank_eq, finrank_hom_simple k]
    split_ifs <;> simp
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨j, ⟨ej⟩⟩ := hdual i
  have h := hx (cls (𝟙 j.rep))
  rw [map_sum, LinearMap.sum_apply, map_sum] at h
  simp only [map_smul, LinearMap.smul_apply, hval, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  have hiff (l : SimpleClass C) : Nonempty (l.rep ≅ j.repᘁ) ↔ l = i := by
    rw [SimpleClass.eq_iff]
    exact ⟨fun ⟨e⟩ => ⟨e ≪≫ ej⟩, fun ⟨e⟩ => ⟨e ≪≫ ej.symm⟩⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, zero_smul]

end Frobenius

/-! ### The unit and sphericity -/

section Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C]

attribute [-instance] hasRightDualUnit

/-- If `End(𝟙) = k`, the component `a_𝟙` of the pivotal structure is the canonical isomorphism
`𝟙 ≅ 𝟙**`. This generalizes `pivot_unit` from fusion categories. -/
theorem pivot_unit_of_isScalar (h1 : IsScalar k (𝟙_ C)) :
    (pivot (𝟙_ C)).hom = doubleDualUnitHom := by
  obtain ⟨c, hc⟩ := h1.2 ((pivot (𝟙_ C)).hom ≫ inv doubleDualUnitHom)
  have hp : (pivot (𝟙_ C)).hom = c • doubleDualUnitHom := by
    rw [← Category.id_comp doubleDualUnitHom, ← Linear.smul_comp]
    change _ = (fun a : k => a • 𝟙 (𝟙_ C)) c ≫ _
    rw [hc]
    simp
  have hdim : leftDim C (𝟙_ C) = c • 𝟙 (𝟙_ C) := by
    rw [leftDim, leftTrace, Category.id_comp, hp, qtrace_smul, qtrace_doubleDualUnitHom]
  have hsq : leftDim C (𝟙_ C) ≫ leftDim C (𝟙_ C) = leftDim C (𝟙_ C) := by
    rw [leftDim, ← leftTrace_tensor h1, id_tensorHom_id, ← leftDim,
      leftDim_of_iso (λ_ (𝟙_ C))]
    rfl
  rw [hdim] at hsq
  have hcc : c * c = c := h1.1 (by simpa [smul_smul] using hsq)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : (pivot (𝟙_ C)).hom = 0 := by rw [hp, zero_smul]
    have : (𝟙 (𝟙_ C)) = 0 := by
      rw [← (pivot (𝟙_ C)).hom_inv_id, h0, zero_comp]
    exact one_ne_zero (α := k) (h1.1 (by simp [this]))
  have hc1 : c = 1 := mul_left_cancel₀ hc0 (hcc.trans (mul_one c).symm)
  rw [hp, hc1, one_smul]

/-- If `End(𝟙) = k`, trace sphericity means that `Tr^L(f) = Tr^L(f*)` for all `f`. -/
theorem isTraceSpherical_iff_leftTrace_rightAdjointMate (h1 : IsScalar k (𝟙_ C)) :
    IsTraceSpherical C ↔ ∀ ⦃X : C⦄ (f : X ⟶ X), leftTrace f = leftTrace (fᘁ) := by
  simp only [IsTraceSpherical, rightTrace_eq_leftTrace_dual (pivot_unit_of_isScalar h1)]

end Unit

/-! ### Fusion categories -/

section Fusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C]

attribute [-instance] hasRightDualUnit

/-- For fusion categories, trace sphericity is sphericity [EGNO, Theorem 4.7.15]. -/
theorem isTraceSpherical_iff_isSpherical [IsFusion k C] : IsTraceSpherical C ↔ IsSpherical C := by
  refine ⟨fun h X => ?_, fun h X f => leftTrace_eq_rightTrace k h f⟩
  rw [← rightDim_eq_leftDim_dual_of_isFusion k]
  exact h (𝟙 X)

variable [BraidedCategory C]

/-- The S-matrix `S_ij = Tr(c_{X_j,X_i} c_{X_i,X_j})` of a braided pivotal fusion category
[EGNO, Definition 8.13.2], [MT, Equation (2.5)]. -/
def sMatrix [IsFusion k C] : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun i j => toScalar k (pairHom (𝟙 i.rep) (𝟙 j.rep))

/-- A braided pivotal fusion category is modular if it is spherical and its S-matrix is invertible
[EGNO, Definition 8.13.4], [MT, Section 2.4]. -/
def IsModular [IsFusion k C] : Prop := IsSpherical C ∧ (sMatrix k C).det ≠ 0

/-- A braided pivotal weak fusion category is weak modular if it is trace spherical and its trace
pairing is nondegenerate. -/
def IsWeakModular [IsWeakFusion k C] : Prop := IsTraceSpherical C ∧ IsNondegenerate k C

/-- For a fusion category, the trace pairing is nondegenerate if and only if the S-matrix is
invertible: the classes of the identities of the simple objects form a basis of `HH₀(C)`, in which
the Gram matrix of the trace pairing is the S-matrix. -/
theorem isNondegenerate_iff_det_sMatrix_ne_zero [IsFusion k C] :
    IsNondegenerate k C ↔ (sMatrix k C).det ≠ 0 := by
  have := isSemisimple_of_isFusion k (C := C)
  set v : SimpleClass C → TraceSpace k C := fun i => TraceSpace.cls (𝟙 i.rep)
  have hspan := TraceSpace.span_cls_id (k := k) (C := C)
  have hli := TraceSpace.linearIndependent_cls_id (k := k) (C := C)
  have hinj (a : k) (h : a • 𝟙 (𝟙_ C) = 0) : a = 0 :=
    (IsSplit.isScalar (k := k) (𝟙_ C)).1 (by simpa using h)
  have hsum (c : SimpleClass C → k) (j : SimpleClass C) :
      tracePairing k C (∑ i, c i • v i) (v j) = Matrix.vecMul c (sMatrix k C) j • 𝟙 (𝟙_ C) := by
    rw [map_sum, LinearMap.sum_apply, Matrix.vecMul, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, tracePairing_cls, sMatrix, mul_smul, toScalar_smul]
  constructor
  · intro h hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    refine hc0 ?_
    have hx : ∑ i, c i • v i = 0 := by
      refine h _ fun y => ?_
      have hy : y ∈ Submodule.span k (Set.range v) := hspan ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [hsum, hc]
        simp
      | zero => simp
      | add y y' _ _ hy hy' => rw [map_add, hy, hy', add_zero]
      | smul a y _ hy => rw [map_smul, hy, smul_zero]
    funext i
    exact Fintype.linearIndependent_iff.mp hli c hx i
  · intro hdet x hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (hspan ▸ Submodule.mem_top : x ∈ Submodule.span k (Set.range v))
    have hc : Matrix.vecMul c (sMatrix k C) = 0 := funext fun j => hinj _ (by rw [← hsum]; exact hx (v j))
    rw [Matrix.eq_zero_of_vecMul_eq_zero hdet hc]
    simp

/-- A fusion category is weak modular if and only if it is modular. -/
theorem isWeakModular_iff_isModular [IsFusion k C] : IsWeakModular k C ↔ IsModular k C := by
  rw [IsWeakModular, IsModular, isTraceSpherical_iff_isSpherical k C,
    isNondegenerate_iff_det_sMatrix_ne_zero k C]

end Fusion

end TensorCategory
