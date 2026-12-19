/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalBasis
public import Ulthiel.TensorCategory.SkeletalCategory

/-!
# Equivalence with the category of skeletal data

Let `B` be a fusion basis of a linear monoidal category `C` with objects `X_c`, normalized at the
unit. The functor from the category of the skeletal data of `B` to `C` sends a family of finite sets
`V` to the biproduct `⊕_c X_c^{V_c}` and a family of matrices to the morphism with these entries.
It is fully faithful because `End(X_c) = K` and `Hom(X_c, X_d) = 0` for `c ≠ d`. The monoidal
structure `Φ(V) ⊗ Φ(W) ≅ Φ(V ⊗ W)` is given by the projections `p_μ` and inclusions `s_μ` of the
fusion basis. Its compatibility with the associativity constraints is the definition of the
F-matrices, and its compatibility with the unit constraints is the normalization at the unit.

If `C` is split semisimple with finitely many simple objects and the `X_c` represent all simple
objects, the functor is essentially surjective, hence a monoidal equivalence [TY, Section 2].
TensorCategories.jl uses this to certify that skeletal data describe a given category
(`FusionBasis.functor_isEquivalence`). The proofs are our own.

## References

* [TY] D. Tambara, S. Yamagami, *Tensor categories with fusion rules of self-duality for finite
  abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Matrix Kronecker

namespace TensorCategory

set_option linter.unusedSectionVars false

universe u w v uC

section General

variable {K : Type w} [Field K] {C : Type uC} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem smul_tensorHom' {A A' Y Y' : C} (r : K) (f : A ⟶ A') (g : Y ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

theorem tensorHom_smul' {A A' Y Y' : C} (r : K) (f : A ⟶ A') (g : Y ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

namespace FusionBasis

open SkeletalData

variable {X : ι → C} {N : ι → ι → ι → ℕ} (B : FusionBasis K X N) {o : ι}

/-! ### Dual families -/

include B in
/-- Composing with a family dual to a family of inclusions picks out one summand. -/
theorem sum_dual {P Y : C} {T : ι → Type*} [∀ c, Fintype (T c)] [∀ c, DecidableEq (T c)]
    (i : ∀ c, T c → (X c ⟶ P)) (q : ∀ c, T c → (P ⟶ X c))
    (h : ∀ c v w, i c v ≫ q c w = if v = w then 𝟙 _ else 0) (c : ι) (v : T c)
    (G : ∀ c, T c → (X c ⟶ Y)) :
    ∑ c', ∑ v', i c v ≫ q c' v' ≫ G c' v' = G c v := by
  simp only [← Category.assoc]
  rw [Finset.sum_eq_single c, Finset.sum_eq_single v]
  · simp [h]
  · intro w _ hw
    simp [h, Ne.symm hw]
  · intro hv; exact absurd (Finset.mem_univ v) hv
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [B.eq_zero_of_ne (Ne.symm hc') (i c v ≫ q c' w), Limits.zero_comp]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-! ### The functor on objects and morphisms -/

/-- The object `⊕_c X_c^{V_c}` of an object `V` of the category of skeletal data. -/
def obj (V : (B.data o).Cat) : C := ⨁ fun t : (Σ c, V.V c) => X t.1

/-- The inclusion of the summand `(c, v)`. -/
def incl (V : (B.data o).Cat) (c : ι) (v : V.V c) : X c ⟶ B.obj V :=
  biproduct.ι (fun t : (Σ c, V.V c) => X t.1) ⟨c, v⟩

/-- The projection to the summand `(c, v)`. -/
def proj (V : (B.data o).Cat) (c : ι) (v : V.V c) : B.obj V ⟶ X c :=
  biproduct.π (fun t : (Σ c, V.V c) => X t.1) ⟨c, v⟩

@[reassoc]
theorem incl_proj (V : (B.data o).Cat) (c : ι) (v w : V.V c) :
    B.incl V c v ≫ B.proj V c w = if v = w then 𝟙 _ else 0 := by
  split_ifs with h
  · subst h; exact biproduct.ι_π_self _ _
  · exact biproduct.ι_π_ne _ (fun h' => h (eq_of_heq (Sigma.mk.inj h').2))

theorem incl_proj_ne (V : (B.data o).Cat) {c c' : ι} (h : c ≠ c') (v : V.V c) (w : V.V c') :
    B.incl V c v ≫ B.proj V c' w = 0 :=
  B.eq_zero_of_ne h _

theorem sum_proj_incl (V : (B.data o).Cat) :
    ∑ c, ∑ v, B.proj V c v ≫ B.incl V c v = 𝟙 (B.obj V) := by
  have h := biproduct.total (f := fun t : (Σ c, V.V c) => X t.1)
  rw [Fintype.sum_sigma] at h
  exact h

theorem incl_sum (V : (B.data o).Cat) {Y : C} (c : ι) (v : V.V c) (G : ∀ c, V.V c → (X c ⟶ Y)) :
    ∑ c', ∑ v', B.incl V c v ≫ B.proj V c' v' ≫ G c' v' = G c v :=
  B.sum_dual _ _ (B.incl_proj V) c v G

theorem hom_ext_out {V : (B.data o).Cat} {Y : C} {g h : B.obj V ⟶ Y}
    (H : ∀ c v, B.incl V c v ≫ g = B.incl V c v ≫ h) : g = h :=
  biproduct.hom_ext' _ _ fun t => H t.1 t.2

theorem hom_ext_in {V : (B.data o).Cat} {Y : C} {g h : Y ⟶ B.obj V}
    (H : ∀ c v, g ≫ B.proj V c v = h ≫ B.proj V c v) : g = h :=
  biproduct.hom_ext _ _ fun t => H t.1 t.2

theorem hom_ext_X {V : (B.data o).Cat} {d : ι} {g h : X d ⟶ B.obj V}
    (H : ∀ w, g ≫ B.proj V d w = h ≫ B.proj V d w) : g = h := by
  refine B.hom_ext_in fun c w => ?_
  by_cases hc : d = c
  · subst hc; exact H w
  · exact (B.eq_zero_of_ne hc _).trans (B.eq_zero_of_ne hc _).symm

theorem hom_ext_coeff {V W : (B.data o).Cat} {g h : B.obj V ⟶ B.obj W}
    (H : ∀ c v w, B.incl V c v ≫ g ≫ B.proj W c w = B.incl V c v ≫ h ≫ B.proj W c w) :
    g = h :=
  B.hom_ext_out fun c v => B.hom_ext_X fun w => by simpa only [Category.assoc] using H c v w

/-- The morphism `Φ(V) → Φ(W)` with the entries of a morphism of the category of skeletal data. -/
def map {V W : (B.data o).Cat} (f : V ⟶ W) : B.obj V ⟶ B.obj W :=
  ∑ c, ∑ v, B.proj V c v ≫ ∑ w, f.mat c w v • B.incl W c w

theorem incl_map {V W : (B.data o).Cat} (f : V ⟶ W) (c : ι) (v : V.V c) :
    B.incl V c v ≫ B.map f = ∑ w, f.mat c w v • B.incl W c w := by
  rw [map, Preadditive.comp_sum, Finset.sum_congr rfl fun c' _ => Preadditive.comp_sum _ _ _]
  exact B.incl_sum V c v (fun c v => ∑ w, f.mat c w v • B.incl W c w)

theorem incl_map_proj {V W : (B.data o).Cat} (f : V ⟶ W) (c : ι) (v : V.V c) (w : W.V c) :
    B.incl V c v ≫ B.map f ≫ B.proj W c w = f.mat c w v • 𝟙 (X c) := by
  rw [← Category.assoc, incl_map, Preadditive.sum_comp]
  simp [incl_proj]

variable (o) in
/-- The functor from the category of skeletal data of `B` to `C`. -/
def functor : (B.data o).Cat ⥤ C where
  obj := B.obj
  map := B.map
  map_id V := B.hom_ext_out fun c v => by
    rw [incl_map, Category.comp_id]
    simp [Matrix.one_apply]
  map_comp {U V W} f g := B.hom_ext_out fun c u => by
    rw [← Category.assoc, incl_map, incl_map, Preadditive.sum_comp]
    simp only [Linear.smul_comp, incl_map, Finset.smul_sum, smul_smul, Cat.comp_mat,
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by rw [mul_comm]

@[simp] theorem functor_obj (V : (B.data o).Cat) : (B.functor o).obj V = B.obj V := rfl

@[simp] theorem functor_map {V W : (B.data o).Cat} (f : V ⟶ W) :
    (B.functor o).map f = B.map f := rfl

/-- The morphism of the category of skeletal data with the entries of a morphism of `C`. -/
def preimage {V W : (B.data o).Cat} (g : B.obj V ⟶ B.obj W) : V ⟶ W :=
  (⟨fun c w v => B.scal (B.incl V c v ≫ g ≫ B.proj W c w)⟩ : Hom V W)

variable (o) in
/-- The functor is fully faithful. -/
def fullyFaithful : (B.functor o).FullyFaithful where
  preimage := B.preimage
  map_preimage {V W} g := B.hom_ext_coeff fun c v w => by
    rw [functor_map, incl_map_proj]
    exact B.scal_smul_id _
  preimage_map {V W} f := by
    ext c w v
    change B.scal (B.incl V c v ≫ B.map f ≫ B.proj W c w) = _
    rw [incl_map_proj, scal_smul_one]

instance functor_additive : (B.functor o).Additive where
  map_add {V W f g} := B.hom_ext_out fun c v => by
    change B.incl V c v ≫ B.map (f + g) = B.incl V c v ≫ (B.map f + B.map g)
    rw [Preadditive.comp_add, incl_map, incl_map, incl_map, ← Finset.sum_add_distrib]
    simp only [Cat.add_mat, Matrix.add_apply, add_smul]

instance functor_linear : (B.functor o).Linear K where
  map_smul {V W} f r := B.hom_ext_out fun c v => by
    change B.incl V c v ≫ B.map (r • f) = B.incl V c v ≫ (r • B.map f)
    rw [Linear.comp_smul, incl_map, incl_map, Finset.smul_sum]
    simp only [Cat.smul_mat, Matrix.smul_apply, smul_eq_mul, smul_smul]

/-! ### Extensionality for tensor products -/

theorem hom_ext_tensor {V W : (B.data o).Cat} {Y : C} {g h : B.obj V ⊗ B.obj W ⟶ Y}
    (H : ∀ a v b w, (B.incl V a v ⊗ₘ B.incl W b w) ≫ g = (B.incl V a v ⊗ₘ B.incl W b w) ≫ h) :
    g = h := by
  have key : ∀ k : B.obj V ⊗ B.obj W ⟶ Y, k = ∑ b, ∑ w, ∑ a, ∑ v,
      ((B.proj V a v ≫ B.incl V a v) ⊗ₘ (B.proj W b w ≫ B.incl W b w)) ≫ k := by
    intro k
    conv_lhs => rw [← Category.id_comp k, ← id_tensorHom_id, ← B.sum_proj_incl V,
      ← B.sum_proj_incl W]
    simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
  rw [key g, key h]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, H]

theorem hom_ext_tensor₃ {U V W : (B.data o).Cat} {Y : C}
    {g h : (B.obj U ⊗ B.obj V) ⊗ B.obj W ⟶ Y}
    (H : ∀ a x b y c z, ((B.incl U a x ⊗ₘ B.incl V b y) ⊗ₘ B.incl W c z) ≫ g =
      ((B.incl U a x ⊗ₘ B.incl V b y) ⊗ₘ B.incl W c z) ≫ h) :
    g = h := by
  have key : ∀ k : (B.obj U ⊗ B.obj V) ⊗ B.obj W ⟶ Y, k = ∑ c, ∑ z, ∑ b, ∑ y, ∑ a, ∑ x,
      (((B.proj U a x ≫ B.incl U a x) ⊗ₘ (B.proj V b y ≫ B.incl V b y)) ⊗ₘ
        (B.proj W c z ≫ B.incl W c z)) ≫ k := by
    intro k
    conv_lhs => rw [← Category.id_comp k, ← id_tensorHom_id, ← id_tensorHom_id,
      ← B.sum_proj_incl U, ← B.sum_proj_incl V, ← B.sum_proj_incl W]
    simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
  rw [key g, key h]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, H]

theorem hom_ext_whiskerLeft (A : C) {V : (B.data o).Cat} {Y : C} {g h : A ⊗ B.obj V ⟶ Y}
    (H : ∀ c v, (A ◁ B.incl V c v) ≫ g = (A ◁ B.incl V c v) ≫ h) : g = h := by
  have key : ∀ k : A ⊗ B.obj V ⟶ Y, k = ∑ c, ∑ v, (A ◁ B.proj V c v) ≫ (A ◁ B.incl V c v) ≫ k := by
    intro k
    conv_lhs => rw [← Category.id_comp k, ← MonoidalCategory.whiskerLeft_id, ← B.sum_proj_incl V]
    simp only [CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [key g, key h]
  simp only [H]

theorem hom_ext_whiskerRight (A : C) {V : (B.data o).Cat} {Y : C} {g h : B.obj V ⊗ A ⟶ Y}
    (H : ∀ c v, (B.incl V c v ▷ A) ≫ g = (B.incl V c v ▷ A) ≫ h) : g = h := by
  have key : ∀ k : B.obj V ⊗ A ⟶ Y, k = ∑ c, ∑ v, (B.proj V c v ▷ A) ≫ (B.incl V c v ▷ A) ≫ k := by
    intro k
    conv_lhs => rw [← Category.id_comp k, ← MonoidalCategory.id_whiskerRight, ← B.sum_proj_incl V]
    simp only [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [key g, key h]
  simp only [H]

theorem hom_ext_s (a b : ι) {Y : C} {g h : X a ⊗ X b ⟶ Y}
    (H : ∀ c μ, B.s a b c μ ≫ g = B.s a b c μ ≫ h) : g = h := by
  rw [← Category.id_comp g, ← Category.id_comp h, ← B.sum_p_s]
  simp only [Preadditive.sum_comp, Category.assoc, H]

theorem hom_ext_Ltree (a b c : ι) {Y : C} {g h : (X a ⊗ X b) ⊗ X c ⟶ Y}
    (H : ∀ d x, B.Ltree a b c d x ≫ g = B.Ltree a b c d x ≫ h) : g = h := by
  rw [← Category.id_comp g, ← Category.id_comp h, ← B.sum_Lproj_Ltree]
  simp only [Preadditive.sum_comp, Category.assoc, H]

theorem sum_dual₂ {V W : (B.data o).Cat} {Y : C} (a : ι) (v : V.V a) (b : ι) (w : W.V b)
    (G : ∀ a, V.V a → ∀ b, W.V b → (X a ⊗ X b ⟶ Y)) :
    ∑ a', ∑ v', ∑ b', ∑ w', (B.incl V a v ⊗ₘ B.incl W b w) ≫
      (B.proj V a' v' ⊗ₘ B.proj W b' w') ≫ G a' v' b' w' = G a v b w := by
  simp only [← Category.assoc, tensorHom_comp_tensorHom]
  rw [Finset.sum_eq_single a]; rotate_left
  · intro a' _ ha
    refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun w' _ => ?_
    rw [B.incl_proj_ne V (Ne.symm ha), MonoidalPreadditive.zero_tensor, Limits.zero_comp]
  · simp
  rw [Finset.sum_eq_single v]; rotate_left
  · intro v' _ hv
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun w' _ => ?_
    simp [B.incl_proj, Ne.symm hv]
  · simp
  rw [Finset.sum_eq_single b]; rotate_left
  · intro b' _ hb
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [B.incl_proj_ne W (Ne.symm hb), MonoidalPreadditive.tensor_zero, Limits.zero_comp]
  · simp
  rw [Finset.sum_eq_single w]; rotate_left
  · intro w' _ hw
    simp [B.incl_proj, Ne.symm hw]
  · simp
  simp [B.incl_proj]

/-! ### The tensor structure -/

variable [(B.data o).IsMonoidal]

/-- The component of `μhom` at the summand `X_a ⊗ X_b`. -/
def μcomp (V W : (B.data o).Cat) (a : ι) (v : V.V a) (b : ι) (w : W.V b) :
    X a ⊗ X b ⟶ B.obj (V ⊗ W) :=
  ∑ c, ∑ α : Fin (N a b c), B.p a b c α ≫ B.incl (V ⊗ W) c ⟨(a, b), v, w, α⟩

/-- The isomorphism `Φ(V) ⊗ Φ(W) → Φ(V ⊗ W)`, given by the projections `p_μ`. -/
def μhom (V W : (B.data o).Cat) : B.obj V ⊗ B.obj W ⟶ B.obj (V ⊗ W) :=
  ∑ a, ∑ v, ∑ b, ∑ w, (B.proj V a v ⊗ₘ B.proj W b w) ≫ B.μcomp V W a v b w

/-- The inverse of `μhom`, given by the inclusions `s_μ`. -/
def μinv (V W : (B.data o).Cat) : B.obj (V ⊗ W) ⟶ B.obj V ⊗ B.obj W :=
  ∑ c, ∑ t : (V ⊗ W).V c, B.proj (V ⊗ W) c t ≫ B.s t.1.1 t.1.2 c t.2.2.2 ≫
    (B.incl V t.1.1 t.2.1 ⊗ₘ B.incl W t.1.2 t.2.2.1)

section Tensor

variable {V W : (B.data o).Cat}

@[reassoc]
theorem incl_tensor_μhom (a : ι) (v : V.V a) (b : ι) (w : W.V b) :
    (B.incl V a v ⊗ₘ B.incl W b w) ≫ B.μhom V W = B.μcomp V W a v b w := by
  simp only [μhom, Preadditive.comp_sum]
  exact B.sum_dual₂ a v b w (B.μcomp V W)

@[reassoc]
theorem s_incl_tensor_μhom (a : ι) (v : V.V a) (b : ι) (w : W.V b) (c : ι) (α : Fin (N a b c)) :
    B.s a b c α ≫ (B.incl V a v ⊗ₘ B.incl W b w) ≫ B.μhom V W =
      B.incl (V ⊗ W) c ⟨(a, b), v, w, α⟩ := by
  rw [incl_tensor_μhom, μcomp, Preadditive.comp_sum, Finset.sum_eq_single c]
  · simp only [Preadditive.comp_sum, ← Category.assoc, B.s_p, ite_comp, Category.id_comp,
      Limits.zero_comp, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro c' _ hc
    simp only [Preadditive.comp_sum, ← Category.assoc, B.s_p_of_ne (Ne.symm hc), Limits.zero_comp,
      Finset.sum_const_zero]
  · simp

@[reassoc]
theorem incl_μinv (c a b : ι) (v : V.V a) (w : W.V b) (α : Fin (N a b c)) :
    B.incl (V ⊗ W) c ⟨(a, b), v, w, α⟩ ≫ B.μinv V W =
      B.s a b c α ≫ (B.incl V a v ⊗ₘ B.incl W b w) := by
  simp only [μinv, Preadditive.comp_sum]
  exact B.incl_sum (V ⊗ W) c _ (fun c t => B.s t.1.1 t.1.2 c t.2.2.2 ≫
    (B.incl V t.1.1 t.2.1 ⊗ₘ B.incl W t.1.2 t.2.2.1))

theorem μhom_μinv : B.μhom V W ≫ B.μinv V W = 𝟙 _ := B.hom_ext_tensor fun a v b w => by
  rw [← Category.assoc, incl_tensor_μhom, Category.comp_id, μcomp]
  simp only [Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
    congrArg (B.p a b c α ≫ ·) (B.incl_μinv c a b v w α)]
  simp only [← Category.assoc, ← Preadditive.sum_comp, B.sum_p_s, Category.id_comp]

theorem μinv_μhom : B.μinv V W ≫ B.μhom V W = 𝟙 _ := B.hom_ext_out fun c t => by
  obtain ⟨⟨a, b⟩, v, w, α⟩ := t
  rw [← Category.assoc, incl_μinv, Category.assoc, s_incl_tensor_μhom, Category.comp_id]

variable (V W) in
/-- The tensor structure of the functor. -/
def μIso : B.obj V ⊗ B.obj W ≅ B.obj (V ⊗ W) :=
  ⟨B.μhom V W, B.μinv V W, B.μhom_μinv, B.μinv_μhom⟩

theorem tensorHom_mat {V V' W W' : (B.data o).Cat} (f : V ⟶ V') (g : W ⟶ W') (c : ι) :
    (f ⊗ₘ g : Hom (V ⊗ W) (V' ⊗ W')).mat c =
      blockDiagonal' fun p : ι × ι => f.mat p.1 ⊗ₖ (g.mat p.2 ⊗ₖ 1) := rfl

theorem incl_map_tensorHom {V V' W W' : (B.data o).Cat} (f : V ⟶ V') (g : W ⟶ W') (c a b : ι)
    (v : V.V a) (w : W.V b) (α : Fin (N a b c)) :
    B.incl (V ⊗ W) c ⟨(a, b), v, w, α⟩ ≫ B.map (f ⊗ₘ g) =
      ∑ v', ∑ w', (f.mat a v' v * g.mat b w' w) • B.incl (V' ⊗ W') c ⟨(a, b), v', w', α⟩ := by
  rw [incl_map]
  erw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (a, b)]
  · simp only [tensorHom_mat, blockDiagonal'_apply_eq, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · intro p _ hp
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [tensorHom_mat, blockDiagonal'_apply_ne _ _ _ hp, zero_smul]
  · simp

theorem μ_natural {V V' W W' : (B.data o).Cat} (f : V ⟶ V') (g : W ⟶ W') :
    (B.map f ⊗ₘ B.map g) ≫ B.μhom V' W' = B.μhom V W ≫ B.map (f ⊗ₘ g) :=
  B.hom_ext_tensor fun a v b w => B.hom_ext_s a b fun c α => by
    rw [s_incl_tensor_μhom_assoc, incl_map_tensorHom, ← Category.assoc (B.incl V a v ⊗ₘ _),
      tensorHom_comp_tensorHom, incl_map, incl_map]
    simp only [sum_tensor, tensor_sum, smul_tensorHom', tensorHom_smul', Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, s_incl_tensor_μhom,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end Tensor

/-! ### Associativity -/

theorem assocMat_eq {U V W : (B.data o).Cat} (d : ι) (r : Cat.RIdx U V W d) (l : Cat.LIdx U V W d) :
    Cat.assocMat U V W d ((Cat.eR U V W d).symm r) ((Cat.eL U V W d).symm l) =
      (blockDiagonal' fun q : ι × ι × ι =>
        (1 : Matrix (U.V q.1 × V.V q.2.1 × W.V q.2.2) _ K) ⊗ₖ
          ((B.data o).F q.1 q.2.1 q.2.2 d)ᵀ) r l := by
  simp [Cat.assocMat]

theorem μ_assoc (U V W : (B.data o).Cat) :
    (B.μhom U V ▷ B.obj W) ≫ B.μhom (U ⊗ V) W ≫ B.map (α_ U V W).hom =
      (α_ _ _ _).hom ≫ (B.obj U ◁ B.μhom V W) ≫ B.μhom U (V ⊗ W) := by
  refine B.hom_ext_tensor₃ fun a x b y c z => B.hom_ext_Ltree a b c fun d l =>
    B.hom_ext_X fun r => ?_
  obtain ⟨e, α, β⟩ := l
  obtain ⟨rr, rfl⟩ := (Cat.eR U V W d).symm.surjective r
  -- the left side
  have hL : B.Ltree a b c d ⟨e, α, β⟩ ≫ ((B.incl U a x ⊗ₘ B.incl V b y) ⊗ₘ B.incl W c z) ≫
      (B.μhom U V ▷ B.obj W) ≫ B.μhom (U ⊗ V) W =
        B.incl ((U ⊗ V) ⊗ W) d ((Cat.eL U V W d).symm ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩) := by
    rw [tensorHom_comp_whiskerRight_assoc]
    simp only [Ltree, Category.assoc]
    rw [whiskerRight_comp_tensorHom_assoc, s_incl_tensor_μhom]
    exact B.s_incl_tensor_μhom _ _ c z d β
  -- the right side
  have hR : ∀ q : RightPath N a b c d, B.Rtree a b c d q ≫
      (B.incl U a x ⊗ₘ (B.incl V b y ⊗ₘ B.incl W c z)) ≫ (B.obj U ◁ B.μhom V W) ≫
        B.μhom U (V ⊗ W) =
        B.incl (U ⊗ (V ⊗ W)) d ((Cat.eR U V W d).symm ⟨(a, b, c), (x, y, z), q⟩) := by
    intro q
    rw [tensorHom_comp_whiskerLeft_assoc]
    simp only [Rtree, Category.assoc]
    rw [whiskerLeft_comp_tensorHom_assoc, s_incl_tensor_μhom]
    exact B.s_incl_tensor_μhom a x _ _ d q.2.2
  have lhs : (B.Ltree a b c d ⟨e, α, β⟩ ≫ ((B.incl U a x ⊗ₘ B.incl V b y) ⊗ₘ B.incl W c z) ≫
      (B.μhom U V ▷ B.obj W) ≫ B.μhom (U ⊗ V) W ≫ B.map (α_ U V W).hom) ≫
        B.proj (U ⊗ (V ⊗ W)) d ((Cat.eR U V W d).symm rr) =
      Cat.assocMat U V W d ((Cat.eR U V W d).symm rr)
        ((Cat.eL U V W d).symm ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩) • 𝟙 (X d) := by
    rw [show Cat.assocMat U V W d ((Cat.eR U V W d).symm rr)
        ((Cat.eL U V W d).symm ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩) =
        ((α_ U V W).hom : Hom _ _).mat d ((Cat.eR U V W d).symm rr)
          ((Cat.eL U V W d).symm ⟨(a, b, c), (x, y, z), ⟨e, α, β⟩⟩) from rfl,
      ← incl_map_proj, ← hL]
    simp only [Category.assoc]
  have rhs : (B.Ltree a b c d ⟨e, α, β⟩ ≫ ((B.incl U a x ⊗ₘ B.incl V b y) ⊗ₘ B.incl W c z) ≫
      (α_ _ _ _).hom ≫ (B.obj U ◁ B.μhom V W) ≫ B.μhom U (V ⊗ W)) ≫
        B.proj (U ⊗ (V ⊗ W)) d ((Cat.eR U V W d).symm rr) =
      ∑ q, B.Fmat a b c d ⟨e, α, β⟩ q •
        (B.incl (U ⊗ (V ⊗ W)) d ((Cat.eR U V W d).symm ⟨(a, b, c), (x, y, z), q⟩) ≫
          B.proj (U ⊗ (V ⊗ W)) d ((Cat.eR U V W d).symm rr)) := by
    rw [associator_naturality_assoc, ← Category.assoc (B.Ltree _ _ _ _ _), B.Ltree_assoc]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hR q]
    simp only [Category.assoc]
  rw [lhs, rhs, assocMat_eq]
  simp only [B.incl_proj, (Cat.eR U V W d).symm.injective.eq_iff, smul_ite, smul_zero]
  obtain ⟨q', xyz, p'⟩ := rr
  by_cases hq : q' = (a, b, c)
  · subst hq
    simp only [blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply, transpose_apply,
      Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
    by_cases hx : xyz = (x, y, z)
    · subst hx
      simp [Finset.sum_ite_eq']
    · simp [hx, Ne.symm hx]
  · rw [blockDiagonal'_apply_ne _ _ _ hq, zero_smul]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    exact ite_eq_right fun h => hq (congrArg Sigma.fst h).symm

/-! ### The unit -/

variable (ε : X o ≅ 𝟙_ C)

/-- The element of the unit object at the unit label. -/
def unitPt : (𝟙_ (B.data o).Cat).V o := ⟨PUnit.unit, rfl⟩

/-- The unit structure `𝟙 ≅ Φ(𝟙)` of the functor. -/
def εIso : 𝟙_ C ≅ B.obj (𝟙_ (B.data o).Cat) where
  hom := ε.inv ≫ B.incl _ o B.unitPt
  inv := B.proj _ o B.unitPt ≫ ε.hom
  hom_inv_id := by
    rw [Category.assoc, B.incl_proj_assoc, ite_eq_left rfl, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := B.hom_ext_out fun c t => by
    have hc : c = o := t.2
    subst hc
    have ht : t = B.unitPt := Subtype.ext rfl
    subst ht
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [B.incl_proj_assoc, ite_eq_left rfl, Category.id_comp]

theorem incl_map_leftUnitor {V : (B.data o).Cat} (b : ι) (v : V.V b) (α : Fin (N o b b)) :
    B.incl (𝟙_ _ ⊗ V) b ⟨(o, b), B.unitPt, v, α⟩ ≫ B.map (λ_ V).hom = B.incl V b v := by
  rw [incl_map]
  change ∑ w, (1 : Matrix (V.V b) (V.V b) K) w (Cat.lEquiv V b ⟨(o, b), B.unitPt, v, α⟩) •
    B.incl V b w = _
  rw [show Cat.lEquiv V b ⟨(o, b), B.unitPt, v, α⟩ = v from rfl]
  simp [Matrix.one_apply]

theorem incl_map_rightUnitor {V : (B.data o).Cat} (b : ι) (v : V.V b) (α : Fin (N b o b)) :
    B.incl (V ⊗ 𝟙_ _) b ⟨(b, o), v, B.unitPt, α⟩ ≫ B.map (ρ_ V).hom = B.incl V b v := by
  rw [incl_map]
  change ∑ w, (1 : Matrix (V.V b) (V.V b) K) w (Cat.rEquiv V b ⟨(b, o), v, B.unitPt, α⟩) •
    B.incl V b w = _
  rw [show Cat.rEquiv V b ⟨(b, o), v, B.unitPt, α⟩ = v from rfl]
  simp [Matrix.one_apply]

variable {B ε}

theorem μ_left_unitality (hB : B.IsNormalized ε) (V : (B.data o).Cat) :
    (λ_ (B.obj V)).hom = ((B.εIso ε).hom ▷ B.obj V) ≫ B.μhom (𝟙_ _) V ≫ B.map (λ_ V).hom := by
  refine B.hom_ext_whiskerLeft (𝟙_ C) fun b v => ?_
  rw [leftUnitor_naturality, whisker_exchange_assoc, εIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← tensorHom_def_assoc, incl_tensor_μhom_assoc, μcomp]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single b]
  · have : Subsingleton (Fin (N o b b)) := Cat.subsingleton_unit_left (D := B.data o) b
    rw [Fintype.sum_subsingleton _ (Cat.unitLeftIdx (D := B.data o) b : Fin (N o b b)),
      Category.assoc, incl_map_leftUnitor,
      hB.p_left]
    simp [luIso]
  · intro c _ hc
    exact Finset.sum_eq_zero fun α _ => absurd (B.eq_of_left ε α) hc
  · simp

theorem μ_right_unitality (hB : B.IsNormalized ε) (V : (B.data o).Cat) :
    (ρ_ (B.obj V)).hom = (B.obj V ◁ (B.εIso ε).hom) ≫ B.μhom V (𝟙_ _) ≫ B.map (ρ_ V).hom := by
  refine B.hom_ext_whiskerRight (𝟙_ C) fun b v => ?_
  rw [rightUnitor_naturality, ← whisker_exchange_assoc, εIso]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← tensorHom_def'_assoc, incl_tensor_μhom_assoc, μcomp]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single b]
  · have : Subsingleton (Fin (N b o b)) := Cat.subsingleton_unit_right (D := B.data o) b
    rw [Fintype.sum_subsingleton _ (Cat.unitRightIdx (D := B.data o) b : Fin (N b o b)),
      Category.assoc, incl_map_rightUnitor,
      hB.p_right]
    simp [ruIso]
  · intro c _ hc
    exact Finset.sum_eq_zero fun α _ => absurd (B.eq_of_right ε α) hc
  · simp

variable (B o ε)

/-- The monoidal structure of the functor, given by the projections `p_μ` of the fusion basis. -/
def coreMonoidal (hB : B.IsNormalized ε) : (B.functor o).CoreMonoidal where
  εIso := B.εIso ε
  μIso V W := B.μIso V W
  μIso_hom_natural_left {V V'} f W := by
    have h := B.μ_natural f (𝟙 W)
    rwa [show B.map (𝟙 W) = 𝟙 _ from (B.functor o).map_id W, tensorHom_id] at h
  μIso_hom_natural_right {W W'} V g := by
    have h := B.μ_natural (𝟙 V) g
    rwa [show B.map (𝟙 V) = 𝟙 _ from (B.functor o).map_id V, id_tensorHom] at h
  associativity U V W := B.μ_assoc U V W
  left_unitality V := μ_left_unitality hB V
  right_unitality V := μ_right_unitality hB V

/-- The functor is monoidal. -/
@[instance_reducible]
def monoidal (hB : B.IsNormalized ε) : (B.functor o).Monoidal :=
  (B.coreMonoidal o ε hB).toMonoidal

/-! ### Essential surjectivity -/

variable {o ε}

theorem incl_sum_comp (V : (B.data o).Cat) {Y : C} (i : ∀ c, V.V c → (X c ⟶ Y)) (c : ι)
    (v : V.V c) : B.incl V c v ≫ (∑ c, ∑ v, B.proj V c v ≫ i c v) = i c v := by
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun c' _ => Preadditive.comp_sum _ _ _]
  exact B.incl_sum V c v i

/-- An object with a decomposition into the `X_c` with multiplicity sets `V_c` is isomorphic to
`Φ(V)`. -/
def isoOfDecomp (V : (B.data o).Cat) {Y : C} (i : ∀ c, V.V c → (X c ⟶ Y))
    (q : ∀ c, V.V c → (Y ⟶ X c)) (hiq : ∀ c v w, i c v ≫ q c w = if v = w then 𝟙 _ else 0)
    (hsum : ∑ c, ∑ v, q c v ≫ i c v = 𝟙 Y) : B.obj V ≅ Y where
  hom := ∑ c, ∑ v, B.proj V c v ≫ i c v
  inv := ∑ c, ∑ v, q c v ≫ B.incl V c v
  hom_inv_id := B.hom_ext_out fun c v => by
    rw [Category.comp_id, ← Category.assoc, B.incl_sum_comp V i, Preadditive.comp_sum,
      Finset.sum_congr rfl fun c' _ => Preadditive.comp_sum _ _ _]
    exact B.sum_dual i q hiq c v (B.incl V)
  inv_hom_id := by
    simp only [Preadditive.sum_comp, Category.assoc, B.incl_sum_comp V i, hsum]

end FusionBasis

/-! ### Split semisimple categories -/

end General

section GivenBasis

/-! ### Equivalence for a given fusion basis -/

open SimpleClass

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type w} [Field K] {C : Type uC} [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C]
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → C} {N : ι → ι → ι → ℕ} (B : FusionBasis K X N) (o : ι)

namespace FusionBasis

/-- If every simple object is isomorphic to some `X_i`, the functor of a fusion basis is
essentially surjective. -/
theorem functor_essSurj [(B.data o).IsMonoidal]
    (hX : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) : (B.functor o).EssSurj where
  mem_essImage Y := by
    classical
    let D := Decomp.choose Y
    let j : SimpleClass C → ι := fun i => (hX i.rep inferInstance).choose
    let θ : ∀ i, i.rep ≅ X (j i) := fun i => (hX i.rep inferInstance).choose_spec.some
    let L := Σ i : SimpleClass C, D.ι i
    let e := Fintype.equivFin L
    let a : Fin (Fintype.card L) → ι := fun m => j (e.symm m).1
    let V : (B.data o).Cat := ⟨fun c => ULift.{u} {m // a m = c}⟩
    let incl : ∀ c, V.V c → (X c ⟶ Y) := fun c v =>
      eqToHom (congrArg X v.down.2.symm) ≫ (θ _).inv ≫ D.v _ (e.symm v.down.1).2
    let proj : ∀ c, V.V c → (Y ⟶ X c) := fun c v =>
      D.u _ (e.symm v.down.1).2 ≫ (θ _).hom ≫ eqToHom (congrArg X v.down.2)
    have key : ∀ p p' : L, p ≠ p' → D.v p.1 p.2 ≫ D.u p'.1 p'.2 = 0 := by
      rintro ⟨i, x⟩ ⟨i', y⟩ h
      by_cases hi : i = i'
      · subst hi
        have hxy : x ≠ y := fun hxy => h (by rw [hxy])
        simpa [hxy] using D.v_u i x y
      · exact D.v_comp_eq_zero hi x _
    refine ⟨V, ⟨B.isoOfDecomp V incl proj (fun c v w => ?_) ?_⟩⟩
    · obtain ⟨⟨m, hm⟩⟩ := v
      obtain ⟨⟨m', hm'⟩⟩ := w
      simp only [incl, proj, Category.assoc]
      by_cases hmm : m = m'
      · subst hmm
        rw [← Category.assoc (D.v _ _), D.v_u, ite_eq_left rfl, Category.id_comp,
          Iso.inv_hom_id_assoc]
        simp
      · have hne : (⟨⟨m, hm⟩⟩ : V.V c) ≠ ⟨⟨m', hm'⟩⟩ := fun h => hmm (by
          simpa using congrArg (fun t : V.V c => t.down.1) h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ← Category.assoc (D.v _ _), key _ _ (e.symm.injective.ne hmm), zero_comp,
          comp_zero, comp_zero]
    · have hs : ∀ c (v : V.V c), proj c v ≫ incl c v =
          D.u _ (e.symm v.down.1).2 ≫ D.v _ (e.symm v.down.1).2 := by
        intro c v
        simp [proj, incl]
      simp only [hs]
      rw [← D.sum_eq, ← Fintype.sum_sigma (fun p : L => D.u p.1 p.2 ≫ D.v p.1 p.2),
        ← Equiv.sum_comp e.symm, ← Fintype.sum_fiberwise a]
      exact Finset.sum_congr rfl fun c _ =>
        Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

/-- Let `C` be semisimple with finitely many simple objects, and let every simple object be
isomorphic to some `X_i`. Then the functor from the category of skeletal data of a fusion basis
to `C` is an equivalence. For a basis normalized at the unit it is monoidal
(`FusionBasis.monoidal`), so it is a monoidal equivalence. -/
theorem functor_isEquivalence [(B.data o).IsMonoidal]
    (hX : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) : (B.functor o).IsEquivalence :=
  haveI := (B.fullyFaithful o).full
  haveI := (B.fullyFaithful o).faithful
  haveI := B.functor_essSurj o hX
  { }

end FusionBasis

end GivenBasis

section Existence

open SimpleClass FusionBasis SkeletalData

attribute [local instance] Abelian.hasFiniteBiproducts

variable (K : Type w) [Field K] (C : Type uC) [Category.{v} C] [Abelian C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit K C] [Simple (𝟙_ C)]

instance : (skeletalData K C).IsMonoidal :=
  ⟨(skeletalData_spec K C).1, (skeletalData_spec K C).2.1, (skeletalData_spec K C).2.2⟩

/-- The normalized fusion basis defining `skeletalData K C`. -/
abbrev skeletalBasis :
    FusionBasis K (fun i : SimpleClass C => i.rep) (simpleMult C) :=
  (FusionBasis.ofSimpleClasses K C).normalize (repIso (𝟙_ C))

instance : ((skeletalBasis K C).data (mk (𝟙_ C))).IsMonoidal :=
  inferInstanceAs (skeletalData K C).IsMonoidal

/-- The functor from the category of the skeletal data of `C` to `C`: it sends a family of finite
sets `V` to `⊕_i X_i^{V_i}`. -/
def skeletalFunctor : (skeletalData K C).Cat ⥤ C :=
  (skeletalBasis K C).functor (mk (𝟙_ C))

/-- The functor is monoidal, with the tensor structure given by the fusion basis. -/
instance skeletalFunctor_monoidal : (skeletalFunctor K C).Monoidal :=
  (skeletalBasis K C).monoidal (mk (𝟙_ C)) (repIso (𝟙_ C))
    (FusionBasis.normalize_isNormalized _ _)

instance : (skeletalFunctor K C).Additive :=
  (skeletalBasis K C).functor_additive (o := mk (𝟙_ C))

instance skeletalFunctor_linear : (skeletalFunctor K C).Linear K :=
  (skeletalBasis K C).functor_linear (o := mk (𝟙_ C))

instance : (skeletalFunctor K C).Full := ((skeletalBasis K C).fullyFaithful (mk (𝟙_ C))).full

instance : (skeletalFunctor K C).Faithful :=
  ((skeletalBasis K C).fullyFaithful (mk (𝟙_ C))).faithful

instance : (skeletalFunctor K C).EssSurj where
  mem_essImage Y := by
    let D := Decomp.choose Y
    let V : (skeletalData K C).Cat := ⟨fun i => ULift (D.ι i)⟩
    refine ⟨V, ⟨(skeletalBasis K C).isoOfDecomp (o := mk (𝟙_ C)) V
      (fun i t => D.v i t.down) (fun i t => D.u i t.down) (fun i a b => ?_) ?_⟩⟩
    · rw [D.v_u]
      simp only [ULift.down_inj]
    · rw [← D.sum_eq]
      exact Finset.sum_congr rfl fun i _ =>
        Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)

/-- The functor is an equivalence of categories [TY, Section 2, pp. 696–697]. -/
instance skeletalFunctor_isEquivalence : (skeletalFunctor K C).IsEquivalence where

/-- A split semisimple category with simple unit and finitely many simple objects is equivalent to
the category of its skeletal data; the functor is monoidal and linear [TY, Section 2,
pp. 696–697]. -/
def skeletalEquivalence : (skeletalData K C).Cat ≌ C :=
  (skeletalFunctor K C).asEquivalence

end Existence

end TensorCategory
