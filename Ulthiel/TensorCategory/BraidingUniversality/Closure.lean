/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.BraidingUniversality.Span
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.Determinant

/-!
# The braid tower of an object and the closures of the braid groups

Let `X` be an object of a unitary braided category as in `Ulthiel.TensorCategory.BraidingUniversality.Branching`.
The orthonormal bases of `X^{⊗ (n + 4)}` given by paths (`pathONB`) turn the braid generators into a braid tower
in the sense of `BraidTower` (`tower`). `IsBraid X n h` says that `h` is a braid on `n + 2` strands, a composition of
generators and their inverses, and `braidClosure X n` is the closure `G_{X, n + 4}` of the set of braids on
`n + 4` strands in `End(X^{⊗ (n + 4)})`. In coordinates it is the closed group of the tower
(`mem_braidClosure_iff`). We also show that the braids span the endomorphism algebras for all numbers of strands
if they do for four strands (`tower_span`, using [Thi26, Lemma 2.1]). These are the objects of [Thi26, Theorem 1.2].

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCategory Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator Pointwise

universe v u

namespace TensorCategory.BraidingUniversality

open UnitaryGroup

set_option linter.unusedSectionVars false

/-! ### Special unitary families span -/

section Span

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ T, Fintype (m T)]
  [∀ T, DecidableEq (m T)]

/-- The span of a closed group of unitaries contains its Lie algebra. -/
theorem lieAlgebraC_le_span (G : ClosedUnitaryGroup (Fam m)) :
    G.lieAlgebraC ≤ Submodule.span ℂ G.carrier := by
  refine Submodule.span_le.mpr fun Z hZ => ?_
  have hclosed : IsClosed (Submodule.span ℂ G.carrier : Set (Fam m)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  refine hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Eventually.of_forall fun t => ?_)
  rw [slope, vsub_eq_sub, ← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (hZ.2 t))
    (Submodule.subset_span (hZ.2 0)))

theorem span_eq_top (G : ClosedUnitaryGroup (Fam m)) (hSU : SUFam m ⊆ G.carrier)
    (h2 : ∀ T, 2 ≤ Fintype.card (m T)) : Submodule.span ℂ G.carrier = ⊤ := by
  have hmul : ∀ x ∈ Submodule.span ℂ G.carrier, ∀ y ∈ Submodule.span ℂ G.carrier,
      x * y ∈ Submodule.span ℂ G.carrier := by
    intro x hx y hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact G.mul_mem ha hb
  have hoff : ∀ (T : ι) (a b : m T), a ≠ b →
      (Pi.single T (Matrix.single a b 1) : Fam m) ∈ Submodule.span ℂ G.carrier :=
    fun T a b hab => lieAlgebraC_le_span G (single_mem_lieAlgebraC G hSU hab)
  have hall : ∀ (T : ι) (a b : m T),
      (Pi.single T (Matrix.single a b 1) : Fam m) ∈ Submodule.span ℂ G.carrier := by
    intro T a b
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (h2 T) a
      have h := hmul _ (hoff T a c (Ne.symm hc)) _ (hoff T c a hc)
      rwa [← Pi.single_mul, Matrix.single_mul_single_same, one_mul] at h
    · exact hoff T a b hab
  rw [eq_top_iff]
  intro M _
  have hM : M = ∑ T, ∑ a, ∑ b, M T a b • (Pi.single T (Matrix.single a b 1) : Fam m) := by
    funext R
    rw [Finset.sum_apply, Finset.sum_eq_single R]
    · conv_lhs => rw [matrix_eq_sum_single (M R)]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_same, Matrix.smul_single, smul_eq_mul, mul_one]
    · intro S _ hS
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hS), smul_zero]
    · simp
  rw [hM]
  exact Submodule.sum_mem _ fun T _ => Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hall T a b)

end Span

/-! ### The tower of a category -/

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [Dagger C] [UnitaryMonoidal C]
  [UnitaryBraided C] {ι : Type} [Fintype ι] [DecidableEq ι] {𝒮 : SimpleFamily C ι} {X : C}

section Tower

variable {k : ι → Type} [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] (g : Branching 𝒮 X)
  (B : ONB 𝒮 (rp X (𝟙_ C) 4) k)

/-- The orthonormal bases given by paths. -/
def pathONB : ∀ n, ONB 𝒮 (rp X (𝟙_ C) (n + 4)) (Paths (Adj 𝒮 X) k n)
  | 0 => B
  | n + 1 => extend g (pathONB n)

theorem mat_star_mul {P : C} {l : ι → Type} [∀ T, Fintype (l T)] [∀ T, DecidableEq (l T)]
    (B : ONB 𝒮 P l) {h : P ⟶ P} (h1 : h ≫ dag h = 𝟙 _) (h2 : dag h ≫ h = 𝟙 _) :
    B.mat h ∈ unitary (Fam l) := by
  rw [Unitary.mem_iff, ← B.mat_dag, ← B.mat_comp, ← B.mat_comp, h1, h2, B.mat_id]
  exact ⟨rfl, rfl⟩

/-- The braid tower of `X`. -/
def tower : BraidTower (Adj 𝒮 X) k where
  σ n i := (pathONB g B n).mat (gen X (𝟙_ C) (n + 2) i)
  unitary n i := mat_star_mul _ (by rw [dag_gen]; exact gen_comp_genInv X _ _ _)
    (by rw [dag_gen]; exact genInv_comp_gen X _ _ _)
  braid n i := by
    rw [← ONB.mat_comp, ← ONB.mat_comp, ← ONB.mat_comp, ← ONB.mat_comp]
    have h := braid_gen X (𝟙_ C) (n + 1) i
    rw [h]
  restrict n i := by
    rw [gen_castSucc X (𝟙_ C) (n + 2) i]
    exact mat_whiskerRight g (pathONB g B n) _

theorem tower_σ (n : ℕ) (i : Fin (n + 3)) :
    (tower g B).σ n i = (pathONB g B n).mat (gen X (𝟙_ C) (n + 2) i) := rfl

/-- If `h` is in the span of the braids, its matrices are in the span of the closure. -/
theorem mat_mem_span (n : ℕ) {h : rp X (𝟙_ C) (n + 4) ⟶ rp X (𝟙_ C) (n + 4)}
    (hh : Br X (𝟙_ C) (n + 2) h) :
    (pathONB g B n).mat h ∈ Submodule.span ℂ ((tower g B).G n).carrier := by
  induction hh with
  | id => rw [ONB.mat_id]; exact Submodule.subset_span ((tower g B).G n).one_mem
  | gen i => exact Submodule.subset_span ((tower g B).σ_mem n i)
  | genInv i =>
    rw [← dag_gen, ONB.mat_dag]
    exact Submodule.subset_span (((tower g B).G n).star_mem ((tower g B).σ_mem n i))
  | comp _ _ hf hg =>
    rw [ONB.mat_comp]
    have h := Submodule.mul_mem_mul hg hf
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ((tower g B).G n).mul_mem ha hb
  | add _ _ hf hg => rw [ONB.mat_add]; exact Submodule.add_mem _ hf hg
  | smul c _ hf => rw [ONB.mat_smul]; exact Submodule.smul_mem _ c hf

/-- Conversely, if the matrices span, then so do the braids. -/
theorem br_of_span (n : ℕ) (hspan : Submodule.span ℂ ((tower g B).G n).carrier = ⊤)
    (h : rp X (𝟙_ C) (n + 4) ⟶ rp X (𝟙_ C) (n + 4)) : Br X (𝟙_ C) (n + 2) h := by
  let PB := pathONB g B n
  let S : Submodule ℂ (Fam (Paths (Adj 𝒮 X) k n)) :=
    { carrier := {M | Br X (𝟙_ C) (n + 2) (PB.ofMat M)}
      add_mem' := by
        intro a b ha hb
        have : PB.ofMat (a + b) = PB.ofMat a + PB.ofMat b := map_add PB.matEquiv.symm a b
        change Br X (𝟙_ C) (n + 2) (PB.ofMat (a + b))
        rw [this]; exact Br.add ha hb
      zero_mem' := by
        have : PB.ofMat 0 = 0 := map_zero PB.matEquiv.symm
        change Br X (𝟙_ C) (n + 2) (PB.ofMat 0)
        rw [this]; exact Br.zero
      smul_mem' := by
        intro c a ha
        have : PB.ofMat (c • a) = c • PB.ofMat a := map_smul PB.matEquiv.symm c a
        change Br X (𝟙_ C) (n + 2) (PB.ofMat (c • a))
        rw [this]; exact Br.smul c ha }
  have hclosed : IsClosed (S : Set (Fam (Paths (Adj 𝒮 X) k n))) := S.isClosed_of_finiteDimensional
  have hmon : ∀ M ∈ Submonoid.closure (Set.range ((tower g B).σ n) ∪ star (Set.range ((tower g B).σ n))),
      Br X (𝟙_ C) (n + 2) (PB.ofMat M) := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, hi⟩
      · have : PB.ofMat ((tower g B).σ n i) = gen X (𝟙_ C) (n + 2) i := PB.ofMat_mat _
        rw [this]; exact Br.gen i
      · have hy : y = PB.mat (genInv X (𝟙_ C) (n + 2) i) := by
          rw [← dag_gen, PB.mat_dag]
          exact (congrArg star hi).symm ▸ (star_star y).symm
        rw [hy, PB.ofMat_mat]; exact Br.genInv i
    | one => rw [← PB.mat_id, PB.ofMat_mat]; exact Br.id
    | mul a b _ _ ha hb =>
      have : a * b = PB.mat (PB.ofMat b ≫ PB.ofMat a) := by
        rw [PB.mat_comp, PB.mat_ofMat, PB.mat_ofMat]
      rw [this, PB.ofMat_mat]
      exact Br.comp hb ha
  have hG : ((tower g B).G n).carrier ⊆ (S : Set (Fam (Paths (Adj 𝒮 X) k n))) :=
    closure_minimal hmon hclosed
  have htop : PB.mat h ∈ S := by
    have h1 : Submodule.span ℂ ((tower g B).G n).carrier ≤ S := Submodule.span_le.mpr hG
    rw [hspan] at h1
    exact h1 Submodule.mem_top
  have : Br X (𝟙_ C) (n + 2) (PB.ofMat (PB.mat h)) := htop
  rwa [PB.ofMat_mat] at this

end Tower

/-! ### Occurrence of simple objects -/

/-- A nonzero morphism from a simple object gives a retract. -/
theorem retract_of_ne_zero {S P : C} [Simple S] (f : S ⟶ P) (hf : f ≠ 0) : Nonempty (Retract S P) := by
  obtain ⟨c, hc, h⟩ := Dagger.pos f hf
  refine ⟨⟨f, (c : ℂ)⁻¹ • dag f, ?_⟩⟩
  rw [Linear.comp_smul, h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul]

theorem occurs_succ (g : Branching 𝒮 X) (hadj : ∀ T, ∃ S, Adj 𝒮 X S T) {P : C}
    (h : ∀ T, ∃ f : 𝒮.S T ⟶ P, f ≠ 0) (T : ι) : ∃ f : 𝒮.S T ⟶ P ⊗ X, f ≠ 0 := by
  obtain ⟨S, hS⟩ := hadj T
  obtain ⟨f, hf⟩ := h S
  obtain ⟨c, hc, hcf⟩ := Dagger.pos f hf
  refine ⟨g.g S T hS ≫ f ▷ X, fun h0 => ?_⟩
  have h1 : (g.g S T hS ≫ f ▷ X) ≫ (dag f ▷ X ≫ dag (g.g S T hS)) = (c : ℂ) • 𝟙 _ := by
    calc _ = g.g S T hS ≫ ((f ≫ dag f) ▷ X) ≫ dag (g.g S T hS) := by
          rw [comp_whiskerRight]; simp only [Category.assoc]
      _ = _ := by
          rw [hcf, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
            Category.id_comp, Linear.comp_smul, g.isometry]
  rw [h0, zero_comp] at h1
  have h2 := smul_eq_zero.mp h1.symm
  rcases h2 with h2 | h2
  · exact hc.ne' (by exact_mod_cast h2)
  · exact id_ne_zero _ h2

theorem exists_adj (g : Branching 𝒮 X) {P : C} {k : ι → Type} [∀ T, Fintype (k T)]
    [∀ T, DecidableEq (k T)] (B : ONB 𝒮 P k) (T : ι) (f : 𝒮.S T ⟶ P ⊗ X) (hf : f ≠ 0) :
    ∃ S, Adj 𝒮 X S T := by
  by_contra! h
  apply hf
  rw [(extend g B).expand f]
  refine Finset.sum_eq_zero fun x _ => ?_
  exact absurd x.1.2 (h x.1.1)

variable {k : ι → Type} [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)]

/-- Every simple object occurs in `S ⊗ X` for some simple object `S`. -/
theorem tower_adj [TensorCategory.IsSemisimple C]
    (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (g : Branching 𝒮 X)
    (B : ONB 𝒮 (rp X (𝟙_ C) 4) k) (h3 : ∀ T, 3 ≤ Fintype.card (k T)) (T : ι) : ∃ S, Adj 𝒮 X S T := by
  obtain ⟨B3⟩ := exists_onb 𝒮 hfin (rp X (𝟙_ C) 3)
  have hpos : 0 < Fintype.card (k T) := lt_of_lt_of_le (by norm_num) (h3 T)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  refine exists_adj g B3 T (B.f T a) fun h0 => ?_
  have h := B.ortho T a a
  rw [ite_eq_left rfl, h0, zero_comp] at h
  exact id_ne_zero (𝒮.S T) h.symm

/-- The braids span the families of matrices for all numbers of strands. -/
theorem tower_span [TensorCategory.IsSemisimple C]
    (hfin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) [ExactPairing X X] (g : Branching 𝒮 X)
    (B : ONB 𝒮 (rp X (𝟙_ C) 4) k) (hocc : ∀ T, ∃ f : 𝒮.S T ⟶ rp X (𝟙_ C) 3, f ≠ 0)
    (h3 : ∀ T, 3 ≤ Fintype.card (k T))
    (h4 : SUFam (Paths (Adj 𝒮 X) k 0) ⊆ ((tower g B).G 0).carrier) (n : ℕ) :
    Submodule.span ℂ ((tower g B).G n).carrier = ⊤ := by
  have hadj := tower_adj hfin g B h3
  have hoccn : ∀ n T, ∃ f : 𝒮.S T ⟶ rp X (𝟙_ C) (n + 3), f ≠ 0 := by
    intro n
    induction n with
    | zero => exact hocc
    | succ n ih => exact fun T => occurs_succ g hadj ih T
  have hretract : ∀ n, ∀ S : C, Simple S → Nonempty (Retract S (rp X (𝟙_ C) (n + 3))) := by
    intro n S hS
    obtain ⟨T, ⟨u⟩⟩ := 𝒮.exhaust S hS
    obtain ⟨f, hf⟩ := hoccn n T
    refine retract_of_ne_zero (u.hom ≫ f) fun h0 => hf ?_
    rw [← cancel_epi u.hom, h0, comp_zero]
  have hspan0 : Submodule.span ℂ ((tower g B).G 0).carrier = ⊤ :=
    span_eq_top _ h4 fun T => le_trans (by norm_num) (h3 T)
  have hbr := forall_br_of_forall_br_two (X := X) hretract (br_of_span g B 0 hspan0)
  rw [eq_top_iff]
  intro M _
  have h := mat_mem_span g B n (hbr n ((pathONB g B n).ofMat M))
  rwa [ONB.mat_ofMat] at h

/-! ### The intrinsic statement -/

section Intrinsic

variable (X) in
/-- Braids on `n` strands, as endomorphisms of the `n`-th tensor power, for `n ≥ 2`. -/
inductive IsBraid (n : ℕ) : (rp X (𝟙_ C) (n + 2) ⟶ rp X (𝟙_ C) (n + 2)) → Prop
  | id : IsBraid n (𝟙 _)
  | gen (i : Fin (n + 1)) : IsBraid n (gen X (𝟙_ C) n i)
  | genInv (i : Fin (n + 1)) : IsBraid n (genInv X (𝟙_ C) n i)
  | comp {f g : rp X (𝟙_ C) (n + 2) ⟶ rp X (𝟙_ C) (n + 2)} :
      IsBraid n f → IsBraid n g → IsBraid n (f ≫ g)

/-- The canonical topology of a finite-dimensional space of endomorphisms. -/
instance endTopology (P : C) : TopologicalSpace (P ⟶ P) := moduleTopology ℂ (P ⟶ P)

instance (P : C) : IsModuleTopology ℂ (P ⟶ P) := ⟨rfl⟩

instance (P : C) : ContinuousAdd (P ⟶ P) := IsModuleTopology.toContinuousAdd ℂ _

variable (X) in
/-- The closure of the image of the braid group on `n + 4` strands. -/
def braidClosure (n : ℕ) : Set (rp X (𝟙_ C) (n + 4) ⟶ rp X (𝟙_ C) (n + 4)) :=
  closure {h | IsBraid X (n + 2) h}

variable (𝒮) in
/-- Composition with an endomorphism of `P` on the space `S T ⟶ P`. -/
def post (T : ι) {P : C} (u : P ⟶ P) : (𝒮.S T ⟶ P) →ₗ[ℂ] (𝒮.S T ⟶ P) := Linear.rightComp ℂ (𝒮.S T) u

variable (𝒮) in
/-- The unitary endomorphisms of `P` which act with determinant one on all spaces `S T ⟶ P`. -/
def specialUnitary (P : C) : Set (P ⟶ P) :=
  {u | u ≫ dag u = 𝟙 P ∧ dag u ≫ u = 𝟙 P ∧ ∀ T, LinearMap.det (post 𝒮 T u) = 1}

variable {P : C} {k : ι → Type} [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] (B : ONB 𝒮 P k)

/-- The coordinates with respect to an orthonormal basis. -/
def ONB.coord (T : ι) : (𝒮.S T ⟶ P) ≃ₗ[ℂ] (k T → ℂ) where
  toFun f a := scal 𝒮 T (f ≫ dag (B.f T a))
  map_add' f g := by funext a; simp [Preadditive.add_comp]
  map_smul' c f := by funext a; simp [Linear.smul_comp]
  invFun c := ∑ a, c a • B.f T a
  left_inv f := (B.expand f).symm
  right_inv c := by
    funext a
    simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul, B.ortho]
    rw [Finset.sum_eq_single a]
    · simp [scal_id]
    · intro b _ hb
      simp [hb]
    · simp

theorem det_post (u : P ⟶ P) (T : ι) : LinearMap.det (post 𝒮 T u) = (B.mat u T).det := by
  let b := Module.Basis.ofEquivFun (B.coord T)
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext x y
  rw [LinearMap.toMatrix_apply]
  have hb : b y = B.f T y := by
    simp only [b, Module.Basis.coe_ofEquivFun]
    change ∑ a, (Pi.single y 1 : k T → ℂ) a • B.f T a = _
    simp [Pi.single_apply]
  rw [hb]
  change scal 𝒮 T ((B.f T y ≫ u) ≫ dag (B.f T x)) = _
  rw [Category.assoc]
  rfl

theorem mem_specialUnitary_iff (u : P ⟶ P) : u ∈ specialUnitary 𝒮 P ↔ B.mat u ∈ SUFam k := by
  have hinj : Function.Injective B.mat := B.matEquiv.injective
  have hu : (u ≫ dag u = 𝟙 P ∧ dag u ≫ u = 𝟙 P) ↔ ∀ T, B.mat u T ∈ unitary (Matrix (k T) (k T) ℂ) := by
    have h1 : u ≫ dag u = 𝟙 P ↔ star (B.mat u) * B.mat u = 1 := by
      rw [← B.mat_dag, ← B.mat_comp, ← B.mat_id]
      exact ⟨fun h => by rw [h], fun h => hinj h⟩
    have h2 : dag u ≫ u = 𝟙 P ↔ B.mat u * star (B.mat u) = 1 := by
      rw [← B.mat_dag, ← B.mat_comp, ← B.mat_id]
      exact ⟨fun h => by rw [h], fun h => hinj h⟩
    rw [h1, h2]
    constructor
    · rintro ⟨h1, h2⟩ T
      exact Unitary.mem_iff.mpr ⟨congrFun h1 T, congrFun h2 T⟩
    · intro h
      exact ⟨funext fun T => (Unitary.mem_iff.mp (h T)).1, funext fun T => (Unitary.mem_iff.mp (h T)).2⟩
  constructor
  · rintro ⟨h1, h2, h3⟩ T
    exact ⟨hu.mp ⟨h1, h2⟩ T, by rw [← det_post]; exact h3 T⟩
  · intro h
    obtain ⟨h1, h2⟩ := hu.mpr fun T => (h T).1
    exact ⟨h1, h2, fun T => by rw [det_post B]; exact (h T).2⟩

instance (m : ι → Type*) [∀ T, Fintype (m T)] [∀ T, DecidableEq (m T)] : IsModuleTopology ℂ (Fam m) :=
  inferInstanceAs (IsModuleTopology ℂ (∀ T, m T → m T → ℂ))

theorem continuous_mat : Continuous B.mat := IsModuleTopology.continuous_of_linearMap B.matLin

theorem continuous_ofMat : Continuous B.ofMat :=
  IsModuleTopology.continuous_of_linearMap (B.matEquiv.symm : Fam k →ₗ[ℂ] (P ⟶ P))

end Intrinsic

section

variable {k : ι → Type} [∀ T, Fintype (k T)] [∀ T, DecidableEq (k T)] (g : Branching 𝒮 X)
  (B : ONB 𝒮 (rp X (𝟙_ C) 4) k)

theorem mem_braidClosure_iff (n : ℕ) (u : rp X (𝟙_ C) (n + 4) ⟶ rp X (𝟙_ C) (n + 4)) :
    u ∈ braidClosure X n ↔ (pathONB g B n).mat u ∈ ((tower g B).G n).carrier := by
  let PB := pathONB g B n
  constructor
  · intro hu
    refine map_mem_closure (continuous_mat PB) hu fun h hh => ?_
    change PB.mat h ∈ Submonoid.closure _
    induction hh with
    | id => rw [PB.mat_id]; exact Submonoid.one_mem _
    | gen i => exact Submonoid.subset_closure (Or.inl ⟨i, rfl⟩)
    | genInv i =>
      refine Submonoid.subset_closure (Or.inr ⟨i, ?_⟩)
      rw [← PB.mat_dag, ← dag_gen, Dagger.dag_dag]
      rfl
    | comp _ _ hf hg => rw [PB.mat_comp]; exact Submonoid.mul_mem _ hg hf
  · intro hu
    have h : PB.ofMat (PB.mat u) ∈ closure {h | IsBraid X (n + 2) h} := by
      refine map_mem_closure (continuous_ofMat PB) hu fun M hM => ?_
      change IsBraid X (n + 2) (PB.ofMat M)
      have hM' : M ∈ Submonoid.closure
        (Set.range ((tower g B).σ n) ∪ star (Set.range ((tower g B).σ n))) := hM
      clear hM
      induction hM' using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩ | ⟨i, hi⟩
        · have : PB.ofMat ((tower g B).σ n i) = gen X (𝟙_ C) (n + 2) i := PB.ofMat_mat _
          rw [this]; exact IsBraid.gen i
        · have hy : y = PB.mat (genInv X (𝟙_ C) (n + 2) i) := by
            rw [← dag_gen, PB.mat_dag]
            exact (congrArg star hi).symm ▸ (star_star y).symm
          rw [hy, PB.ofMat_mat]; exact IsBraid.genInv i
      | one => rw [← PB.mat_id, PB.ofMat_mat]; exact IsBraid.id
      | mul a b _ _ ha hb =>
        have : a * b = PB.mat (PB.ofMat b ≫ PB.ofMat a) := by
          rw [PB.mat_comp, PB.mat_ofMat, PB.mat_ofMat]
        rw [this, PB.ofMat_mat]
        exact IsBraid.comp hb ha
    rwa [PB.ofMat_mat] at h

end

end TensorCategory.BraidingUniversality
