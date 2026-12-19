/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SplitMono
public import Ulthiel.TensorCategory.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive endomorphisms in unitary categories

Let `C` be a semisimple `ℂ`-linear category with a dagger structure, finitely many simple objects
and finite-dimensional morphism spaces. An endomorphism `x` of an object `P` is positive definite
(`IsPosDef`) if `x† = x` and if `s ≫ x ≫ s†` is a positive multiple of the identity for every
nonzero morphism `s` from a simple object to `P`. Every positive definite endomorphism is of the
form `g ≫ g†` for an automorphism `g` of `P` (`exists_iso_comp_dag_eq`). This is a standard fact,
not taken from a specific source. It is used in `Ulthiel.TensorCategory.UnitaryCenter` to make a
half-braiding unitary.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe v u

namespace TensorCategory

set_option linter.unusedSectionVars false

section Form

/-- A positive definite Hermitian form on a finite-dimensional complex vector space has an
orthonormal basis. The form is linear in the first and conjugate-linear in the second argument. -/
theorem exists_orthonormal_basis_of_form {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : V → V → ℂ) (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y) (hherm : ∀ x y, B y x = star (B x y))
    (hpos : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ B x x = r) :
    ∃ w : Fin (Module.finrank ℂ V) → V, (∀ a b, B (w a) (w b) = if a = b then 1 else 0) ∧
      Submodule.span ℂ (Set.range w) = ⊤ := by
  let core : InnerProductSpace.Core ℂ V :=
    { inner x y := B y x
      conj_inner_symm x y := by simp [hherm x y]
      re_inner_nonneg x := by
        by_cases hx : x = 0
        · subst hx
          have := hsmul 0 0 0
          simp at this
          simp [this]
        · obtain ⟨r, hr, h⟩ := hpos x hx
          simp [h, hr.le]
      add_left x y z := by
        change B z (x + y) = B z x + B z y
        rw [hherm (x + y) z, hadd, star_add, ← hherm, ← hherm]
      smul_left x y c := by
        change B y (c • x) = _ * B y x
        rw [hherm (c • x) y, hsmul, star_mul', ← hherm]
        rfl
      definite x h := by
        by_contra hx
        obtain ⟨r, hr, h'⟩ := hpos x hx
        change B x x = 0 at h
        rw [h'] at h
        exact hr.ne' (by exact_mod_cast h) }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℂ V
  refine ⟨b, fun a c => ?_, b.toBasis.span_eq⟩
  have h := (orthonormal_iff_ite.mp b.orthonormal) c a
  change B (b a) (b c) = _ at h
  rw [h]
  simp [eq_comm]

end Form

section Endo

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [Dagger C]

/-- An endomorphism `x` of `P` is positive definite if `x† = x` and if `s ≫ x ≫ s†` is a positive
multiple of the identity for every nonzero morphism `s` from a simple object to `P`. -/
def IsPosDef {P : C} (x : P ⟶ P) : Prop :=
  dag x = x ∧ ∀ (T : C) [Simple T] (s : T ⟶ P), s ≠ 0 → ∃ r : ℝ, 0 < r ∧ s ≫ x ≫ dag s = (r : ℂ) • 𝟙 T

/-- A positive linear combination of morphisms `B j ≫ (B j)†` is positive definite if one of the
`B j` has a left inverse. -/
theorem isPosDef_sum {P : C} {J : Type*} (s : Finset J) (Q : J → C) (B : ∀ j, P ⟶ Q j) (w : J → ℝ)
    (hw : ∀ j ∈ s, 0 < w j) (j₀ : J) (hj₀ : j₀ ∈ s) (r : Q j₀ ⟶ P) (hr : B j₀ ≫ r = 𝟙 P) :
    IsPosDef (∑ j ∈ s, (w j : ℂ) • (B j ≫ dag (B j))) := by
  refine ⟨?_, fun T _ t ht => ?_⟩
  · rw [dag_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Dagger.dag_smul, Dagger.dag_comp, Dagger.dag_dag, Complex.star_def, Complex.conj_ofReal]
  · have hpos : ∀ j, ∃ c : ℝ, 0 ≤ c ∧ (t ≫ B j) ≫ dag (t ≫ B j) = (c : ℂ) • 𝟙 T := fun j => by
      by_cases h0 : t ≫ B j = 0
      · exact ⟨0, le_rfl, by simp [h0]⟩
      · obtain ⟨c, hc, h⟩ := Dagger.pos _ h0
        exact ⟨c, hc.le, h⟩
    choose c hc0 hc using hpos
    have hne : t ≫ B j₀ ≠ 0 := fun h0 => ht (by rw [← Category.comp_id t, ← hr, ← Category.assoc, h0,
      zero_comp])
    obtain ⟨c₀, hc₀, hc₀'⟩ := Dagger.pos _ hne
    have hcj₀ : c j₀ = c₀ := by
      have h := (hc j₀).symm.trans hc₀'
      have hT : (𝟙 T : T ⟶ T) ≠ 0 := id_ne_zero T
      have : ((c j₀ : ℂ) - c₀) • 𝟙 T = 0 := by rw [sub_smul, h, sub_self]
      have := (smul_eq_zero.mp this).resolve_right hT
      exact_mod_cast sub_eq_zero.mp this
    refine ⟨∑ j ∈ s, w j * c j, ?_, ?_⟩
    · refine Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj).le (hc0 j)) ⟨j₀, hj₀, ?_⟩
      rw [hcj₀]
      exact mul_pos (hw j₀ hj₀) hc₀
    · simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, ← hc j, Dagger.dag_comp]
      simp only [Category.assoc]

section Factor

variable [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]

/-- A morphism between the representatives of two different simple classes is zero. -/
theorem rep_hom_eq_zero {i j : SimpleClass C} (hij : i ≠ j) (f : i.rep ⟶ j.rep) : f = 0 := by
  by_contra hne
  exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩)

/-- Morphisms out of `P` are determined by their composites with morphisms from the
representatives of the simple objects. -/
theorem hom_ext_rep {P Q : C} {f f' : P ⟶ Q} (h : ∀ (i : SimpleClass C) (s : i.rep ⟶ P), s ≫ f = s ≫ f') :
    f = f' := by
  let D := Decomp.choose P
  calc f = 𝟙 P ≫ f := (Category.id_comp f).symm
    _ = 𝟙 P ≫ f' := by
      rw [← D.sum_eq, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Category.assoc, Category.assoc, h]
    _ = f' := Category.id_comp f'

omit [IsSemisimple C] [HasFinitelyManySimples C] [IsSplit ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Two morphisms agree after composition with all elements of `Hom(T, P)` if they agree after
composition with a spanning family. -/
theorem comp_eq_of_span {T P Q : C} {n : ℕ} {w : Fin n → (T ⟶ P)}
    (hw : Submodule.span ℂ (Set.range w) = ⊤) {f f' : P ⟶ Q} (h : ∀ a, w a ≫ f = w a ≫ f')
    (s : T ⟶ P) : s ≫ f = s ≫ f' := by
  have := LinearMap.ext_on_range hw (f := Linear.rightComp ℂ T f) (g := Linear.rightComp ℂ T f') h
  exact LinearMap.congr_fun this s

/-- The Hermitian form `(s, t) ↦ s ≫ x ≫ t†` on `Hom(T, P)` for simple `T`. -/
def form {T P : C} [Simple T] (x : P ⟶ P) (s t : T ⟶ P) : ℂ := scal ℂ (s ≫ x ≫ dag t)

theorem form_smul_id {T P : C} [Simple T] (x : P ⟶ P) (s t : T ⟶ P) :
    form x s t • 𝟙 T = s ≫ x ≫ dag t := scal_smul ℂ _

/-- For a positive definite `x`, every space `Hom(T, P)` with `T` simple has a basis which is
orthonormal for the form defined by `x`. -/
theorem exists_orthonormal {T P : C} [Simple T] [FiniteDimensional ℂ (T ⟶ P)] {x : P ⟶ P}
    (hx : IsPosDef x) :
    ∃ w : Fin (Module.finrank ℂ (T ⟶ P)) → (T ⟶ P),
      (∀ a b, w a ≫ x ≫ dag (w b) = if a = b then 𝟙 T else 0) ∧
        Submodule.span ℂ (Set.range w) = ⊤ := by
  obtain ⟨w, hw, hspan⟩ := exists_orthonormal_basis_of_form (form (T := T) x)
    (fun s s' t => by
      refine scal_eq ℂ ((s + s') ≫ x ≫ dag t) _ ?_
      rw [add_smul, form_smul_id, form_smul_id, Preadditive.add_comp])
    (fun c s t => by
      refine scal_eq ℂ ((c • s) ≫ x ≫ dag t) _ ?_
      rw [mul_smul, form_smul_id, Linear.smul_comp])
    (fun s t => by
      refine scal_eq ℂ (t ≫ x ≫ dag s) _ ?_
      have h := congrArg dag (form_smul_id x s t)
      rw [Dagger.dag_smul, dag_id, Dagger.dag_comp, Dagger.dag_comp, Dagger.dag_dag, hx.1] at h
      rw [h, Category.assoc])
    (fun s hs => by
      obtain ⟨r, hr, h⟩ := hx.2 T s hs
      exact ⟨r, hr, scal_eq ℂ _ _ h.symm⟩)
  refine ⟨w, fun a b => ?_, hspan⟩
  rw [← form_smul_id, hw]
  split_ifs <;> simp

/-- A positive definite endomorphism `x` is of the form `g ≫ g†` for an automorphism `g`. -/
theorem exists_iso_comp_dag_eq {P : C} {x : P ⟶ P} (hx : IsPosDef x) :
    ∃ g : P ≅ P, g.hom ≫ dag g.hom = x := by
  have h1 : IsPosDef (𝟙 P) := ⟨dag_id P, fun T _ s hs => by
    obtain ⟨r, hr, h⟩ := Dagger.pos s hs
    exact ⟨r, hr, by rw [Category.id_comp, h]⟩⟩
  choose s hs hsspan using fun i : SimpleClass C => exists_orthonormal (T := i.rep) hx
  choose t ht htspan using fun i : SimpleClass C => exists_orthonormal (T := i.rep) h1
  simp only [Category.id_comp] at ht
  let g : P ⟶ P := ∑ i, ∑ a, x ≫ dag (s i a) ≫ t i a
  let g' : P ⟶ P := ∑ i, ∑ a, dag (t i a) ≫ s i a
  -- Composites of the two families with the sums.
  have key : ∀ {Q : C} (u : ∀ i, Fin (Module.finrank ℂ (i.rep ⟶ P)) → (i.rep ⟶ P))
      (y : P ⟶ P) (hu : ∀ i a b, u i a ≫ y ≫ dag (u i b) = if a = b then 𝟙 _ else 0)
      (v : ∀ i, Fin (Module.finrank ℂ (i.rep ⟶ P)) → (i.rep ⟶ Q)) (j : SimpleClass C) b,
      u j b ≫ (∑ i, ∑ a, y ≫ dag (u i a) ≫ v i a) = v j b := by
    intro Q u y hu v j b
    rw [Preadditive.comp_sum, Fintype.sum_eq_single j (fun i hij => by
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc (u j b),
        rep_hom_eq_zero (Ne.symm hij) (u j b ≫ y ≫ dag (u i a)), zero_comp])]
    rw [Preadditive.comp_sum, Finset.sum_eq_single b (fun a _ hab => by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (u j b), hu]
      simp [Ne.symm hab]) (by simp)]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (u j b), hu]
    simp
  have hsg : ∀ j b, s j b ≫ g = t j b := fun j b => key s x hs t j b
  have htg' : ∀ j b, t j b ≫ g' = s j b := fun j b => by
    have := key t (𝟙 P) (fun i a b => by rw [Category.id_comp]; exact ht i a b) s j b
    simpa only [Category.id_comp] using this
  have hgg' : g ≫ g' = 𝟙 P := hom_ext_rep fun i s' => comp_eq_of_span (hsspan i)
    (fun b => by rw [← Category.assoc, hsg, htg', Category.comp_id]) s'
  have hg'g : g' ≫ g = 𝟙 P := hom_ext_rep fun i s' => comp_eq_of_span (htspan i)
    (fun b => by rw [← Category.assoc, htg', hsg, Category.comp_id]) s'
  refine ⟨⟨g, g', hgg', hg'g⟩, ?_⟩
  change g ≫ dag g = x
  refine hom_ext_rep fun i s' => comp_eq_of_span (hsspan i) (fun b => ?_) s'
  rw [← Category.assoc, hsg]
  -- `t b ≫ g† = (g ≫ (t b)†)†` and `g ≫ (t b)† = x ≫ (s b)†`.
  have hgt : g ≫ dag (t i b) = x ≫ dag (s i b) := by
    have h := congrArg dag (key t (𝟙 P) (fun i a b => by rw [Category.id_comp]; exact ht i a b)
      (fun i a => dag (x ≫ dag (s i a))) i b)
    simp only [Category.id_comp, Dagger.dag_dag, dag_sum, Dagger.dag_comp] at h
    rw [← h]
    simp only [g, Preadditive.sum_comp, Category.assoc]
  have h := congrArg dag hgt
  rw [Dagger.dag_comp, Dagger.dag_comp, Dagger.dag_dag, Dagger.dag_dag, hx.1] at h
  exact h

end Factor

end Endo

end TensorCategory
