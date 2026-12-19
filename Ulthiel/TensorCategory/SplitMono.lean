/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Multiplicity

/-!
# Monomorphisms split in semisimple categories

In an abelian category in which every object is a finite direct sum of simple objects, every
monomorphism has a left inverse.

The proof is by induction on the number of simple summands of the source. A family of morphisms
`v p : S p ⟶ X` from simple objects is jointly monomorphic if `∑ p, g p ≫ v p = 0` implies
`g p = 0` for all `p`. We construct `r q : X ⟶ S q` with `v p ≫ r q = δ_{pq}`. The last morphism
`v n` has a left inverse `a`; the other morphisms, composed with the idempotent `1 - a ≫ v n`, form
a jointly monomorphic family with one member less.

If moreover the category is `k`-linear with finite-dimensional Hom spaces, then
`dim Hom(A, B) = dim Hom(B, A)` (`finrank_hom_symm`): both sides are sums over pairs of simple
summands, and for simple `S`, `T` both `Hom(S, T)` and `Hom(T, S)` are zero unless `S ≅ T`.

Both facts are used in the files on fusion categories and their centers, for instance in
`Ulthiel.TensorCategory.Induction` and `Ulthiel.TensorCategory.Modular`. The proofs are our own.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Finset

universe v u

namespace TensorCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimple C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A jointly monomorphic family of morphisms from finitely many simple objects has a family of left
inverses which is dual to it. -/
theorem exists_dual_family {X : C} : ∀ (n : ℕ) (S : Fin n → C) [∀ p, Simple (S p)]
    (v : ∀ p, S p ⟶ X),
    (∀ {W : C} (g : ∀ p, W ⟶ S p), ∑ p, g p ≫ v p = 0 → ∀ p, g p = 0) →
    ∃ r : ∀ q, X ⟶ S q, (∀ p, v p ≫ r p = 𝟙 _) ∧ ∀ p q, p ≠ q → v p ≫ r q = 0
  | 0, _, _, _, _ => ⟨fun q => Fin.elim0 q, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
  | n + 1, S, _, v, hv => by
    have hlast : v (Fin.last n) ≠ 0 := by
      intro h0
      have := hv (W := S (Fin.last n))
        (fun p => Fin.lastCases (motive := fun p => S (Fin.last n) ⟶ S p) (𝟙 _)
          (fun _ => 0) p) (by
          rw [Fin.sum_univ_castSucc]
          simp [h0])
        (Fin.last n)
      simp only [Fin.lastCases_last] at this
      exact id_ne_zero _ this
    obtain ⟨a, ha⟩ := exists_comp_eq_id (v (Fin.last n)) hlast
    set P : X ⟶ X := 𝟙 X - a ≫ v (Fin.last n) with hP
    have hvP : v (Fin.last n) ≫ P = 0 := by simp [hP, reassoc_of% ha]
    obtain ⟨r', hr'1, hr'0⟩ := exists_dual_family n (fun p => S p.castSucc)
      (fun p => v p.castSucc ≫ P) (by
        intro W g hg p
        have := hv (W := W)
          (fun p => Fin.lastCases (motive := fun p => W ⟶ S p)
            (-(∑ q, g q ≫ v q.castSucc ≫ a)) (fun q => g q) p) (by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Preadditive.neg_comp]
            rw [← sub_eq_add_neg]
            simpa [hP, Preadditive.comp_sub, Finset.sum_sub_distrib, Preadditive.sum_comp] using hg)
          p.castSucc
        simpa using this)
    refine ⟨fun q => Fin.lastCases (motive := fun q => X ⟶ S q)
      (a - ∑ q, P ≫ r' q ≫ v q.castSucc ≫ a) (fun q => P ≫ r' q) q, ?_, ?_⟩
    · intro p
      induction p using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Preadditive.comp_sub, Preadditive.comp_sum, ha,
          reassoc_of% hvP, zero_comp, Finset.sum_const_zero, sub_zero]
      | cast p =>
        simp only [Fin.lastCases_castSucc]
        rw [← Category.assoc]; exact hr'1 p
    · intro p q hpq
      induction p using Fin.lastCases with
      | last =>
        induction q using Fin.lastCases with
        | last => exact absurd rfl hpq
        | cast q => simp [reassoc_of% hvP]
      | cast p =>
        induction q using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Preadditive.comp_sub, Preadditive.comp_sum]
          rw [Finset.sum_eq_single p]
          · rw [reassoc_of% (hr'1 p)]; simp
          · intro q _ hq
            rw [reassoc_of% (hr'0 p q (fun h => hq h.symm))]
            simp
          · simp
        | cast q =>
          simp only [Fin.lastCases_castSucc]
          rw [← Category.assoc]; exact hr'0 p q (fun h => hpq (by rw [h]))

/-- In a semisimple category, every monomorphism has a left inverse. -/
theorem exists_retraction {K X : C} (ι : K ⟶ X) [Mono ι] : ∃ r : X ⟶ K, ι ≫ r = 𝟙 K := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct K
  obtain ⟨r, hr1, hr0⟩ := exists_dual_family n S (fun p => biproduct.ι S p ≫ e.inv ≫ ι) (by
    intro W g hg q
    have h1 : (∑ p, g p ≫ biproduct.ι S p) ≫ e.inv ≫ ι = 0 := by
      simpa [Preadditive.sum_comp] using hg
    have h2 : ∑ p, g p ≫ biproduct.ι S p = 0 :=
      (cancel_mono (e.inv ≫ ι)).1 (by simpa using h1)
    have h3 := congrArg (· ≫ biproduct.π S q) h2
    simp only [Preadditive.sum_comp, Category.assoc, zero_comp] at h3
    rw [Finset.sum_eq_single q (fun p _ hp => by rw [biproduct.ι_π_ne S hp, comp_zero])
      (by simp)] at h3
    simpa using h3)
  refine ⟨biproduct.lift r ≫ e.inv, ?_⟩
  rw [← cancel_epi e.inv, ← cancel_mono e.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  ext p q
  by_cases h : q = p
  · subst h; simpa using hr1 q
  · rw [Category.id_comp, biproduct.ι_π_ne S h]
    simpa using hr0 q p h

section Complete

variable (k : Type*) [Field k] [Linear k C]

/-- Let `R j` be representatives of the simple objects up to isomorphism. If for every `j` the
morphisms `v j a : R j ⟶ W` span `Hom(R j, W)` and `u j a : W ⟶ R j` is a dual family, then
`∑ u j a ≫ v j a` is the identity of `W`. -/
theorem sum_comp_eq_id {J : Type*} [Fintype J] (R : J → C) [∀ j, Simple (R j)]
    (hR : ∀ j j', Nonempty (R j ≅ R j') → j = j')
    (hS : ∀ S : C, Simple S → ∃ j, Nonempty (S ≅ R j))
    {W : C} (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (v : ∀ j, ι j → (R j ⟶ W)) (u : ∀ j, ι j → (W ⟶ R j))
    (hvu : ∀ j a b, v j a ≫ u j b = if a = b then 𝟙 _ else 0)
    (hspan : ∀ j (h : R j ⟶ W), ∃ c : ι j → k, h = ∑ a, c a • v j a) :
    ∑ j, ∑ a, u j a ≫ v j a = 𝟙 W := by
  set e := ∑ j, ∑ a, u j a ≫ v j a with he
  have key : ∀ (S : C) [Simple S] (h : S ⟶ W), h ≫ e = h := by
    intro S _ h
    obtain ⟨j₀, ⟨θ⟩⟩ := hS S inferInstance
    obtain ⟨c, hc⟩ := hspan j₀ (θ.inv ≫ h)
    have hz : ∀ j, j ≠ j₀ → (θ.inv ≫ h) ≫ (∑ a, u j a ≫ v j a) = 0 := by
      intro j hj
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : (θ.inv ≫ h) ≫ u j a = 0 := by
        by_contra hne
        exact hj (hR _ _ ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩).symm
      rw [← Category.assoc, this, zero_comp]
    have hj0 : (θ.inv ≫ h) ≫ (∑ a, u j₀ a ≫ v j₀ a) = θ.inv ≫ h := by
      rw [Preadditive.comp_sum]
      conv_rhs => rw [hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Category.assoc, hc, Preadditive.sum_comp, Fintype.sum_eq_single a]
      · simp [hvu]
      · intro b hb; simp [hvu, hb]
    have h' : (θ.inv ≫ h) ≫ e = θ.inv ≫ h := by
      rw [he, Preadditive.comp_sum, Fintype.sum_eq_single j₀ hz, hj0]
    calc h ≫ e = θ.hom ≫ (θ.inv ≫ h) ≫ e := by simp
      _ = h := by rw [h']; simp
  obtain ⟨n, T, hT, ⟨eW⟩⟩ := IsSemisimple.exists_iso_biproduct W
  have htot : 𝟙 W = ∑ m, (eW.hom ≫ biproduct.π T m) ≫ (biproduct.ι T m ≫ eW.inv) := by
    calc 𝟙 W = eW.hom ≫ (∑ m, biproduct.π T m ≫ biproduct.ι T m) ≫ eW.inv := by
          rw [biproduct.total]; simp
      _ = _ := by rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp only [Category.assoc]
  calc e = 𝟙 W ≫ e := (Category.id_comp _).symm
    _ = 𝟙 W := by
      rw [htot, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Category.assoc, key]

/-- Every object is a direct sum of the representatives of the simple objects: there are dual
families of morphisms to and from the representatives which decompose the identity. -/
theorem exists_decomposition [HasFinitelyManySimples C] (P : C) :
    ∃ (ι : SimpleClass C → Type) (_ : ∀ i, Fintype (ι i)) (_ : ∀ i, DecidableEq (ι i))
      (u : ∀ i, ι i → (P ⟶ i.rep)) (v : ∀ i, ι i → (i.rep ⟶ P)),
      (∑ i, ∑ a, u i a ≫ v i a = 𝟙 P) ∧ ∀ i a b, v i a ≫ u i b = if a = b then 𝟙 _ else 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct P
  let θ : ∀ i (q : {q : Fin n // SimpleClass.mk (S q) = i}), i.rep ≅ S q.1 := fun i q =>
    Classical.choice ((SimpleClass.eq_mk_iff i (S q.1)).1 q.2.symm)
  refine ⟨fun i => {q : Fin n // SimpleClass.mk (S q) = i}, fun _ => inferInstance,
    fun _ => inferInstance, fun i q => e.hom ≫ biproduct.π S q.1 ≫ (θ i q).inv,
    fun i q => (θ i q).hom ≫ biproduct.ι S q.1 ≫ e.inv, ?_, ?_⟩
  · have := Fintype.sum_fiberwise (fun q : Fin n => SimpleClass.mk (S q))
      (fun q => e.hom ≫ biproduct.π S q ≫ biproduct.ι S q ≫ e.inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [this, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp
  · intro i a b
    split_ifs with h
    · subst h; simp
    · have hne : a.1 ≠ b.1 := fun h' => h (Subtype.ext h')
      simp [biproduct.ι_π_ne_assoc S hne]

omit [IsSemisimple C] in
variable {k} in
/-- The morphisms from a representative in a decomposition span all morphisms from it. -/
theorem exists_eq_sum_of_decomposition [HasFinitelyManySimples C] [IsSplit k C] {P : C}
    {ι : SimpleClass C → Type} [∀ i, Fintype (ι i)]
    (u : ∀ i, ι i → (P ⟶ i.rep)) (v : ∀ i, ι i → (i.rep ⟶ P))
    (hsum : ∑ i, ∑ a, u i a ≫ v i a = 𝟙 P) (i : SimpleClass C) (h : i.rep ⟶ P) :
    ∃ c : ι i → k, h = ∑ a, c a • v i a := by
  choose c hc using fun a => (IsSplit.isScalar (k := k) i.rep).2 (h ≫ u i a)
  refine ⟨c, ?_⟩
  calc h = h ≫ 𝟙 P := (Category.comp_id h).symm
    _ = ∑ j, ∑ a, (h ≫ u j a) ≫ v j a := by
      rw [← hsum, Preadditive.comp_sum]; simp [Preadditive.comp_sum]
    _ = ∑ a, (h ≫ u i a) ≫ v i a := by
      refine Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => ?_
      have : h ≫ u j a = 0 := by
        by_contra hne
        exact hj ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩).symm
      rw [this, zero_comp]
    _ = _ := by simp [← hc]

end Complete

/-! ### Decompositions into representatives -/

section Decomp

set_option linter.unusedSectionVars false

variable (k : Type*) [Field k] [Linear k C] [HasFinitelyManySimples C]

/-- A decomposition of `P` into the representatives of the simple objects, given by dual families
of morphisms. -/
structure Decomp (P : C) where
  /-- The index set of the summands isomorphic to `i.rep`. -/
  ι : SimpleClass C → Type
  [fintype : ∀ i, Fintype (ι i)]
  [decEq : ∀ i, DecidableEq (ι i)]
  /-- The projections. -/
  u : ∀ i, ι i → (P ⟶ i.rep)
  /-- The inclusions. -/
  v : ∀ i, ι i → (i.rep ⟶ P)
  sum_eq : ∑ i, ∑ a, u i a ≫ v i a = 𝟙 P
  v_u : ∀ i a b, v i a ≫ u i b = if a = b then 𝟙 _ else 0

attribute [instance] Decomp.fintype Decomp.decEq

/-- A chosen decomposition. -/
noncomputable def Decomp.choose (P : C) : Decomp P :=
  let h := exists_decomposition P
  { ι := h.choose, fintype := h.choose_spec.choose, decEq := h.choose_spec.choose_spec.choose
    u := h.choose_spec.choose_spec.choose_spec.choose
    v := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    sum_eq := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    v_u := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 }

variable [IsSplit k C]

/-- The scalar of an endomorphism of a simple object. -/
noncomputable def scal {X : C} [Simple X] (x : X ⟶ X) : k :=
  ((IsSplit.isScalar (k := k) X).2 x).choose

theorem scal_smul {X : C} [Simple X] (x : X ⟶ X) : scal k x • 𝟙 X = x :=
  ((IsSplit.isScalar (k := k) X).2 x).choose_spec

theorem scal_eq {X : C} [Simple X] (x : X ⟶ X) (c : k) (h : c • 𝟙 X = x) : scal k x = c :=
  (IsSplit.isScalar (k := k) X).1 ((scal_smul k x).trans h.symm)

theorem scal_comp {X : C} [Simple X] (x y : X ⟶ X) : scal k (x ≫ y) = scal k x * scal k y := by
  apply scal_eq
  conv_rhs => rw [← scal_smul k x, ← scal_smul k y]
  simp [smul_smul, mul_comm]

theorem scal_sum {X : C} [Simple X] {ι : Type*} (s : Finset ι) (x : ι → (X ⟶ X)) :
    scal k (∑ j ∈ s, x j) = ∑ j ∈ s, scal k (x j) := by
  apply scal_eq
  conv_rhs => rw [Finset.sum_congr rfl fun j _ => (scal_smul k (x j)).symm]
  rw [Finset.sum_smul]

theorem scal_id {X : C} [Simple X] : scal k (𝟙 X) = 1 := scal_eq k _ _ (one_smul _ _)

theorem scal_zero {X : C} [Simple X] : scal k (0 : X ⟶ X) = 0 := scal_eq k _ _ (zero_smul _ _)

variable {k}

omit [IsSplit k C] in
theorem Decomp.comp_u_eq_zero {P : C} (D : Decomp P) {i j : SimpleClass C} (hij : i ≠ j)
    (h : i.rep ⟶ P) (a : D.ι j) : h ≫ D.u j a = 0 := by
  by_contra hne
  exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩)

omit [IsSplit k C] in
theorem Decomp.v_comp_eq_zero {P : C} (D : Decomp P) {i j : SimpleClass C} (hij : i ≠ j)
    (a : D.ι i) (h : P ⟶ j.rep) : D.v i a ≫ h = 0 := by
  by_contra hne
  exact hij ((SimpleClass.eq_iff i j).2 ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩)

variable (k) in
theorem Decomp.eq_sum_v {P : C} (D : Decomp P) (i : SimpleClass C) (h : i.rep ⟶ P) :
    h = ∑ a, scal k (h ≫ D.u i a) • D.v i a := by
  calc h = h ≫ 𝟙 P := (Category.comp_id h).symm
    _ = ∑ j, ∑ a, (h ≫ D.u j a) ≫ D.v j a := by
      rw [← D.sum_eq, Preadditive.comp_sum]; simp [Preadditive.comp_sum]
    _ = ∑ a, (h ≫ D.u i a) ≫ D.v i a := by
      refine Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => ?_
      rw [D.comp_u_eq_zero (Ne.symm hj), zero_comp]
    _ = _ := Finset.sum_congr rfl fun a _ => by
      conv_lhs => rw [← scal_smul k (h ≫ D.u i a)]
      simp

variable (k) in
theorem Decomp.eq_sum_u {P : C} (D : Decomp P) (i : SimpleClass C) (g : P ⟶ i.rep) :
    g = ∑ a, scal k (D.v i a ≫ g) • D.u i a := by
  calc g = 𝟙 P ≫ g := (Category.id_comp g).symm
    _ = ∑ j, ∑ a, D.u j a ≫ (D.v j a ≫ g) := by
      rw [← D.sum_eq, Preadditive.sum_comp]; simp [Preadditive.sum_comp]
    _ = ∑ a, D.u i a ≫ (D.v i a ≫ g) := by
      refine Fintype.sum_eq_single i fun j hj => Finset.sum_eq_zero fun a _ => ?_
      rw [D.v_comp_eq_zero hj, comp_zero]
    _ = _ := Finset.sum_congr rfl fun a _ => by
      conv_lhs => rw [← scal_smul k (D.v i a ≫ g)]
      simp

/-- Sums over dual bases do not depend on the decomposition. -/
theorem Decomp.sum_bilin_eq {P : C} (D D' : Decomp P) (i : SimpleClass C) {M : Type*}
    [AddCommGroup M] [Module k M] (F : (i.rep ⟶ P) →ₗ[k] (P ⟶ i.rep) →ₗ[k] M) :
    ∑ b, F (D'.v i b) (D'.u i b) = ∑ a, F (D.v i a) (D.u i a) := by
  have hcoef : ∀ a a', ∑ b, scal k (D'.v i b ≫ D.u i a) * scal k (D.v i a' ≫ D'.u i b) =
      if a' = a then 1 else 0 := by
    intro a a'
    simp_rw [mul_comm (scal k (D'.v i _ ≫ D.u i a)), ← scal_comp]
    have : ∑ b, (D.v i a' ≫ D'.u i b) ≫ (D'.v i b ≫ D.u i a) = D.v i a' ≫ D.u i a := by
      have h1 := congrArg (fun x => D.v i a' ≫ x ≫ D.u i a) D'.sum_eq
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp] at h1
      rw [← h1, Fintype.sum_eq_single i (fun j hj => Finset.sum_eq_zero fun b _ => by
        rw [Category.assoc, reassoc_of% (D'.comp_u_eq_zero (Ne.symm hj) (D.v i a') b),
          zero_comp])]
      simp only [Category.assoc]
    rw [← scal_sum, this, D.v_u]
    split_ifs with h
    · exact scal_id k
    · exact scal_zero k
  conv_lhs =>
    arg 2; ext b
    rw [D.eq_sum_v k i (D'.v i b), D.eq_sum_u k i (D'.u i b)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, mul_comm (scal k (D.v i a ≫ _)), hcoef, ite_smul, one_smul,
    zero_smul]
  simp

/-- Sums over dual bases are dinatural: for decompositions of `P` and `P'` and `φ : P ⟶ P'`,
moving `φ` from one side of the dual pair to the other does not change the sum. -/
theorem Decomp.sum_bilin_dinat {P P' : C} (D : Decomp P) (D' : Decomp P') (φ : P ⟶ P')
    (i : SimpleClass C) {M : Type*} [AddCommGroup M] [Module k M]
    (F : (i.rep ⟶ P') →ₗ[k] (P ⟶ i.rep) →ₗ[k] M) :
    ∑ b, F (D'.v i b) (φ ≫ D'.u i b) = ∑ a, F (D.v i a ≫ φ) (D.u i a) := by
  conv_lhs =>
    arg 2; ext b
    rw [D.eq_sum_u k i (φ ≫ D'.u i b)]
  conv_rhs =>
    arg 2; ext a
    rw [D'.eq_sum_v k i (D.v i a ≫ φ)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Category.assoc]
  rw [Finset.sum_comm]

/-- For `P` isomorphic to a representative, the sum over dual bases is given by the isomorphism. -/
theorem Decomp.sum_bilin_eq_of_iso {P : C} (D : Decomp P) (i : SimpleClass C) (θ : i.rep ≅ P)
    {M : Type*} [AddCommGroup M] [Module k M] (F : (i.rep ⟶ P) →ₗ[k] (P ⟶ i.rep) →ₗ[k] M) :
    ∑ a, F (D.v i a) (D.u i a) = F θ.hom θ.inv := by
  have h1 : ∑ a, scal k (D.v i a ≫ θ.inv) * scal k (θ.hom ≫ D.u i a) = 1 := by
    simp_rw [mul_comm (scal k (D.v i _ ≫ θ.inv)), ← scal_comp, ← scal_sum]
    have : ∑ a, (θ.hom ≫ D.u i a) ≫ (D.v i a ≫ θ.inv) = 𝟙 _ := by
      have h := congrArg (fun x => θ.hom ≫ x ≫ θ.inv) D.sum_eq
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp,
        Iso.hom_inv_id] at h
      rw [← h, Fintype.sum_eq_single i (fun j hj => Finset.sum_eq_zero fun b _ => by
        rw [Category.assoc, reassoc_of% (D.comp_u_eq_zero (Ne.symm hj) θ.hom b), zero_comp])]
      simp only [Category.assoc]
    rw [this, scal_id]
  have hv : ∀ a, D.v i a = scal k (D.v i a ≫ θ.inv) • θ.hom := fun a => by
    conv_lhs => rw [← Category.comp_id (D.v i a), ← θ.inv_hom_id, ← Category.assoc,
      ← scal_smul k (D.v i a ≫ θ.inv)]
    simp
  have hu : ∀ a, D.u i a = scal k (θ.hom ≫ D.u i a) • θ.inv := fun a => by
    conv_lhs => rw [← Category.id_comp (D.u i a), ← θ.inv_hom_id, Category.assoc,
      ← scal_smul k (θ.hom ≫ D.u i a)]
    simp
  conv_lhs => arg 2; ext a; rw [hv a, hu a]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Finset.sum_smul]
  simp_rw [mul_comm (scal k (θ.hom ≫ _)), h1, one_smul]

variable (k) in
/-- If `Hom(X_i, P)` is spanned by `v₀` and `v₀ ≫ u₀ = 𝟙`, the sum over dual bases is given by
`v₀` and `u₀`. -/
theorem Decomp.sum_bilin_eq_of_line {P : C} (D : Decomp P)
    (i : SimpleClass C) (v₀ : i.rep ⟶ P) (u₀ : P ⟶ i.rep) (h₀ : v₀ ≫ u₀ = 𝟙 _)
    (hv : ∀ v : i.rep ⟶ P, ∃ c : k, v = c • v₀) {M : Type*} [AddCommGroup M] [Module k M]
    (F : (i.rep ⟶ P) →ₗ[k] (P ⟶ i.rep) →ₗ[k] M) :
    ∑ a, F (D.v i a) (D.u i a) = F v₀ u₀ := by
  choose c hc using fun a => hv (D.v i a)
  have hs : ∀ a, scal k (D.v i a ≫ u₀) = c a := fun a =>
    scal_eq k _ _ (by rw [hc a, Linear.smul_comp, h₀])
  conv_rhs => rw [D.eq_sum_u k i u₀]
  simp only [map_sum, map_smul, hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [hc a]
  rw [map_smul, LinearMap.smul_apply]

end Decomp

section Criterion

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An object is the direct sum of finitely many simple objects, in terms of dual families. -/
def HasSimpleDecomposition (Z : C) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → C) (_ : ∀ x, Simple (S x)) (u : ∀ x, Z ⟶ S x)
    (v : ∀ x, S x ⟶ Z), (∑ x, u x ≫ v x = 𝟙 Z) ∧ (∀ x, v x ≫ u x = 𝟙 _) ∧
      ∀ x y, x ≠ y → v x ≫ u y = 0

theorem HasSimpleDecomposition.exists_iso {Z : C} (h : HasSimpleDecomposition Z) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (Z ≅ ⨁ S) := by
  classical
  obtain ⟨I, _, S, hS, u, v, hsum, h1, h0⟩ := h
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => S (e.symm j), fun j => hS _, ⟨?_⟩⟩
  refine ⟨biproduct.lift fun j => u (e.symm j), biproduct.desc fun j => v (e.symm j), ?_, ?_⟩
  · rw [biproduct.lift_desc, ← hsum]
    exact Equiv.sum_comp e.symm (fun x => u x ≫ v x)
  · ext j j'
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π]
    by_cases hj : j' = j
    · subst hj; simp [h1]
    · rw [Category.id_comp, biproduct.ι_π_ne _ hj, h0 _ _ (fun h => hj (e.symm.injective h))]

variable (k : Type*) [Field k] [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

include k in
/-- An abelian category with finite-dimensional morphism spaces in which every monomorphism has a
left inverse is semisimple. -/
theorem isSemisimple_of_exists_retraction
    (hsplit : ∀ {K Z : C} (ι : K ⟶ Z) [Mono ι], ∃ r : Z ⟶ K, ι ≫ r = 𝟙 K) : IsSemisimple C := by
  classical
  suffices hD : ∀ (n : ℕ) (Z : C), Module.finrank k (Z ⟶ Z) = n → HasSimpleDecomposition Z from
    ⟨fun Z => (hD _ Z rfl).exists_iso⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hn
  by_cases hZ : IsZero Z
  · refine ⟨Empty, inferInstance, fun x => x.elim, fun x => x.elim, fun x => x.elim,
      fun x => x.elim, ?_, fun x => x.elim, fun x => x.elim⟩
    simp [hZ.eq_of_src (𝟙 Z) 0]
  by_cases hs : Simple Z
  · exact ⟨Unit, inferInstance, fun _ => Z, fun _ => hs, fun _ => 𝟙 Z, fun _ => 𝟙 Z,
      by simp, fun _ => by simp, fun x y h => absurd (Subsingleton.elim x y) h⟩
  obtain ⟨K, ι, _, hι⟩ : ∃ (K : C) (ι : K ⟶ Z) (_ : Mono ι), ¬ (IsIso ι ↔ ι ≠ 0) := by
    by_contra h
    push Not at h
    exact hs ⟨fun f _ => h _ f inferInstance⟩
  have hιiso : ¬ IsIso ι := fun hi => hZ (by
    have h0 : ι = 0 := by by_contra h0; exact hι ⟨fun _ => h0, fun _ => hi⟩
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id ι]
    exact (congrArg (inv ι ≫ ·) h0).trans comp_zero)
  have hι0 : ι ≠ 0 := fun h0 => hι ⟨fun hi => absurd hi hιiso, fun h => absurd h0 h⟩
  obtain ⟨r, hr⟩ := hsplit ι
  set p : Z ⟶ kernel r := kernel.lift r (𝟙 Z - r ≫ ι) (by simp [Preadditive.sub_comp, hr])
  have hp : p ≫ kernel.ι r = 𝟙 Z - r ≫ ι := kernel.lift_ι _ _ _
  have hιp : ι ≫ p = 0 := by
    rw [← cancel_mono (kernel.ι r), Category.assoc, hp]; simp [Preadditive.comp_sub, reassoc_of% hr]
  have hkp : kernel.ι r ≫ p = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι r), Category.assoc, hp]; simp [Preadditive.comp_sub]
  have hK : ¬ IsZero K := fun h => hι0 (h.eq_of_src _ _)
  have hQ : ¬ IsZero (kernel r) := fun h => hιiso ⟨r, hr, by
    have := hp
    rw [h.eq_of_tgt p 0, zero_comp] at this
    exact (sub_eq_zero.mp this.symm).symm⟩
  -- Dimension count.
  let Φ : ((K ⟶ K) × (kernel r ⟶ kernel r)) →ₗ[k] (Z ⟶ Z) :=
    { toFun := fun ab => r ≫ ab.1 ≫ ι + p ≫ ab.2 ≫ kernel.ι r
      map_add' := fun a b => by simp [Preadditive.add_comp, Preadditive.comp_add]; abel
      map_smul' := fun c a => by simp }
  have hΦ : Function.Injective Φ := by
    intro a b hab
    have h1 := congrArg (fun g => ι ≫ g ≫ r) hab
    have h2 := congrArg (fun g => kernel.ι r ≫ g ≫ p) hab
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, hr, reassoc_of% hr, hιp, reassoc_of% hιp, hkp,
      reassoc_of% hkp, zero_comp, comp_zero, add_zero, zero_add, Category.comp_id] at h1 h2
    exact Prod.ext h1 h2
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_prod] at hle
  have hposK : 0 < Module.finrank k (K ⟶ K) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 K, fun h => hK ((IsZero.iff_id_eq_zero K).2 h)⟩
  have hposQ : 0 < Module.finrank k (kernel r ⟶ kernel r) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨𝟙 _, fun h => hQ ((IsZero.iff_id_eq_zero _).2 h)⟩
  obtain ⟨IK, _, SK, hSK, uK, vK, hsK, h1K, h0K⟩ := ih _ (by omega) K rfl
  obtain ⟨IQ, _, SQ, hSQ, uQ, vQ, hsQ, h1Q, h0Q⟩ := ih _ (by omega) (kernel r) rfl
  refine ⟨IK ⊕ IQ, inferInstance, Sum.elim SK SQ, fun x => by cases x <;> simp [*],
    fun x => match x with | .inl a => r ≫ uK a | .inr b => p ≫ uQ b,
    fun x => match x with | .inl a => vK a ≫ ι | .inr b => vQ b ≫ kernel.ι r, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    change (∑ a, (r ≫ uK a) ≫ (vK a ≫ ι)) + (∑ b, (p ≫ uQ b) ≫ (vQ b ≫ kernel.ι r)) = 𝟙 Z
    have e1 : ∑ a, (r ≫ uK a) ≫ (vK a ≫ ι) = r ≫ ι := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc, ← Preadditive.sum_comp, hsK, Category.comp_id]
    have e2 : ∑ b, (p ≫ uQ b) ≫ (vQ b ≫ kernel.ι r) = p ≫ kernel.ι r := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc, ← Preadditive.sum_comp, hsQ, Category.comp_id]
    rw [e1, e2, hp]; abel
  · rintro (a | b)
    · change (vK a ≫ ι) ≫ (r ≫ uK a) = 𝟙 _
      simp [reassoc_of% hr, h1K]
    · change (vQ b ≫ kernel.ι r) ≫ (p ≫ uQ b) = 𝟙 _
      simp [reassoc_of% hkp, h1Q]
  · rintro (a | b) (a' | b') h
    · change (vK a ≫ ι) ≫ (r ≫ uK a') = 0
      simp [reassoc_of% hr, h0K a a' (fun e => h (by rw [e]))]
    · change (vK a ≫ ι) ≫ (p ≫ uQ b') = 0
      simp [reassoc_of% hιp]
    · change (vQ b ≫ kernel.ι r) ≫ (r ≫ uK a') = 0
      simp
    · change (vQ b ≫ kernel.ι r) ≫ (p ≫ uQ b') = 0
      simp [reassoc_of% hkp, h0Q b b' (fun e => h (by rw [e]))]

end Criterion

section Symmetry

variable {C : Type u} [Category.{v} C] [Abelian C] (k : Type*) [Field k] [Linear k C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- For simple objects `S`, `T`, `dim Hom(S, T) = dim Hom(T, S)`. -/
theorem finrank_hom_simple_symm (S T : C) [Simple S] [Simple T] :
    Module.finrank k (S ⟶ T) = Module.finrank k (T ⟶ S) := by
  by_cases h : Nonempty (S ≅ T)
  · obtain ⟨e⟩ := h
    rw [(Linear.homCongr k (Iso.refl S) e.symm).finrank_eq,
      (Linear.homCongr k e.symm (Iso.refl S)).finrank_eq]
  · have h1 : ∀ f : S ⟶ T, f = 0 := fun f => by
      by_contra hf; exact h ⟨@asIso _ _ _ _ f (isIso_of_hom_simple hf)⟩
    have h2 : ∀ f : T ⟶ S, f = 0 := fun f => by
      by_contra hf; exact h ⟨(@asIso _ _ _ _ f (isIso_of_hom_simple hf)).symm⟩
    have : Subsingleton (S ⟶ T) := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
    have : Subsingleton (T ⟶ S) := ⟨fun a b => (h2 a).trans (h2 b).symm⟩
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

/-- In a semisimple category, `dim Hom(A, B) = dim Hom(B, A)`. -/
theorem finrank_hom_symm [IsSemisimple C] (A B : C) :
    Module.finrank k (A ⟶ B) = Module.finrank k (B ⟶ A) := by
  obtain ⟨n, S, hS, ⟨eA⟩⟩ := IsSemisimple.exists_iso_biproduct A
  obtain ⟨m, T, hT, ⟨eB⟩⟩ := IsSemisimple.exists_iso_biproduct B
  rw [(Linear.homCongr k eA eB).finrank_eq, (Linear.homCongr k eB eA).finrank_eq,
    finrank_biproduct, finrank_biproduct_left]
  have h : ∀ p q, Module.finrank k (S p ⟶ T q) = Module.finrank k (T q ⟶ S p) :=
    fun p q => @finrank_hom_simple_symm C _ _ k _ _ (S p) (T q) (hS p) (hT q)
  simp only [finrank_biproduct, finrank_biproduct_left, h]

end Symmetry

end TensorCategory
