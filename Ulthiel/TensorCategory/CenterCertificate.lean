/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.Induction
public import Ulthiel.TensorCategory.HalfBraidingSimple

/-!
# A certificate for the simple objects of the center

Let `C` be a pivotal fusion category over `k` with `dim(C) ≠ 0` and simple objects `X_i`, so that
the center `Z(C)` is semisimple. We give conditions on a finite family `Z_1, …, Z_m` of objects of
`Z(C)` that imply that the `Z_a` are representatives of the isomorphism classes of simple objects
of `Z(C)` (`certificate`). Let `d_a = dim_k End_{Z(C)}(Z_a)`.

1. `End_{Z(C)}(Z_a)` is a division ring: `d_a ≠ 0`, and every nonzero endomorphism is invertible;
2. `Hom_{Z(C)}(Z_a, Z_b) = 0` for `a ≠ b`;
3. `∑_a ∑_i [F(Z_a) : X_i]² / d_a = ∑_i [F(I(X_i)) : X_i]`, where `[A : X_i] = dim_k Hom_C(X_i, A)`.

The center need not be split. If it is, `d_a = 1`, condition 1 holds trivially, and 3 reads
`∑_a ∑_i [F(Z_a) : X_i]² = ∑_i [F(I(X_i)) : X_i]` (`certificate_split`).

`certificate_of_families` states the same in terms of objects `Z_a` of `C` and the values of
their half-braidings on the simple objects, as produced by a computer program; it rests on
[MT, Lemma 3.1] (`halfBraidingEquiv`). TensorCategories.jl checks its hypotheses to certify the
simple objects of a center it has computed. The certificate is our own.

The right side of 3 is computed from the fusion rules of `C`, since
`F(I(X_i)) = ⨁_j (X_j ⊗ X_i) ⊗ X_j*` (`mult_obj`).

The proof: by 1 and semisimplicity each `Z_a` is simple, and by 2 they are pairwise
non-isomorphic. By the adjunction `F ⊣ I`, `dim Hom_{Z(C)}(Z_a, I(X_i)) = [F(Z_a) : X_i]` and
`dim End_{Z(C)}(I(X_i)) = [F(I(X_i)) : X_i]`. For every object `X` of `Z(C)`,
`∑_a dim Hom(Z_a, X)² / d_a ≤ dim End(X)`, with strict inequality if `X` has a simple summand that
is not isomorphic to any `Z_a` (`sum_sq_div_finrank_le`): if `X ≅ ⨁_p T_p` with simple `T_p`, and
`c_a` of the `T_p` are isomorphic to `Z_a`, then `dim Hom(Z_a, X) = c_a d_a`, and both sides count
the pairs `(p, q)` with `T_p ≅ T_q` weighted by `dim Hom(T_p, T_q)`, the left side only those with
`T_p` isomorphic to some `Z_a`. Every simple object of `Z(C)` is a subobject of some `I(X_i)`
[MT, Lemma 4.2], so 3 excludes a simple object that is not isomorphic to any `Z_a`.

## Reference

* [MT] F. Mäurer, U. Thiel, *Computing the center of a fusion category*, arXiv:2406.13438.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Module

universe v u v' u'

namespace TensorCategory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### Counting in a semisimple category -/

section Semisimple

variable (k : Type*) [Field k] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]

omit [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] in
open Classical in
/-- Morphisms between simple objects (Schur's lemma). -/
theorem finrank_hom_simple_eq (Z T : D) [Simple Z] [Simple T] :
    finrank k (Z ⟶ T) = if Nonempty (Z ≅ T) then finrank k (Z ⟶ Z) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨e⟩ := h
    exact (Linear.homCongr k (Iso.refl Z) e).finrank_eq.symm
  · have hZ0 : ∀ f : Z ⟶ T, f = 0 := fun f => by
      by_contra hf; exact h ⟨@asIso _ _ _ _ f (isIso_of_hom_simple hf)⟩
    have : Subsingleton (Z ⟶ T) := ⟨fun a b => (hZ0 a).trans (hZ0 b).symm⟩
    exact Module.finrank_zero_of_subsingleton

omit [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] in
open Classical in
/-- Morphisms between simple objects, the first with one-dimensional endomorphisms. -/
theorem finrank_hom_of_finrank_end (Z T : D) [Simple Z] [Simple T] (hZ : finrank k (Z ⟶ Z) = 1) :
    finrank k (Z ⟶ T) = if Nonempty (Z ≅ T) then 1 else 0 := by
  rw [finrank_hom_simple_eq k Z T, hZ]

theorem eq_zero_of_finrank_eq_zero {X Y : D} (h : finrank k (X ⟶ Y) = 0) (f : X ⟶ Y) : f = 0 := by
  have : Subsingleton (X ⟶ Y) := Module.finrank_zero_iff.mp h
  exact Subsingleton.elim _ _

theorem finrank_ne_zero_of_ne_zero {X Y : D} {f : X ⟶ Y} (hf : f ≠ 0) : finrank k (X ⟶ Y) ≠ 0 :=
  fun h => hf (eq_zero_of_finrank_eq_zero k h f)

variable [IsSemisimple D]

/-- In a semisimple category, an object with one-dimensional endomorphisms is simple. -/
theorem simple_of_finrank_end_eq_one (Z : D) (h : finrank k (Z ⟶ Z) = 1) : Simple Z := by
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct Z
  have hfin : finrank k (Z ⟶ Z) = ∑ p, finrank k (T p ⟶ ⨁ T) := by
    rw [(Linear.homCongr k e e).finrank_eq, finrank_biproduct_left]
  have hpos : ∀ p, 1 ≤ finrank k (T p ⟶ ⨁ T) := fun p => by
    have := hT p
    refine Nat.one_le_iff_ne_zero.2 (finrank_ne_zero_of_ne_zero k (f := biproduct.ι T p) ?_)
    intro h0
    exact id_ne_zero (T p) (by rw [← biproduct.ι_π_self T p, h0, zero_comp])
  have hle : n ≤ 1 := by
    have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpos p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hne : n ≠ 0 := by
    rintro rfl
    simp at hfin
    omega
  obtain rfl : n = 1 := by omega
  have := hT default
  exact Simple.of_iso (e ≪≫ biproductUniqueIso T)

/-- Let `Z_1, …, Z_m` be pairwise non-isomorphic simple objects with one-dimensional endomorphisms.
Then `∑_a dim Hom(Z_a, X)² ≤ dim End(X)`, with strict inequality if some simple `R` that is not
isomorphic to any `Z_a` admits a nonzero morphism `R ⟶ X`. -/
theorem sum_sq_finrank_le {m : ℕ} (Z : Fin m → D) (hZ : ∀ a, Simple (Z a))
    (hEnd : ∀ a, finrank k (Z a ⟶ Z a) = 1) (hHom : ∀ a b, a ≠ b → finrank k (Z a ⟶ Z b) = 0)
    (X : D) :
    ∑ a, finrank k (Z a ⟶ X) ^ 2 ≤ finrank k (X ⟶ X) ∧
      ∀ (R : D) [Simple R], (∀ a, IsEmpty (R ≅ Z a)) → finrank k (R ⟶ X) ≠ 0 →
        ∑ a, finrank k (Z a ⟶ X) ^ 2 < finrank k (X ⟶ X) := by
  classical
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  set ind : Fin m → Fin n → ℕ := fun a p => if Nonempty (Z a ≅ T p) then 1 else 0
  set w : Fin n → ℕ := fun p => ∑ a, ind a p
  set h : Fin n → ℕ := fun p => finrank k (T p ⟶ X)
  have hX : finrank k (X ⟶ X) = ∑ p, h p := by
    rw [(Linear.homCongr k e (Iso.refl X)).finrank_eq, finrank_biproduct_left]
  have hc : ∀ a, finrank k (Z a ⟶ X) = ∑ p, ind a p := by
    intro a
    rw [(Linear.homCongr k (Iso.refl _) e).finrank_eq, finrank_biproduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := hZ a; have := hT p
    exact finrank_hom_of_finrank_end k (Z a) (T p) (hEnd a)
  have hsq : ∀ a, finrank k (Z a ⟶ X) ^ 2 = ∑ p, ind a p * h p := by
    intro a
    rw [sq]
    nth_rewrite 1 [hc a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ind]
    split_ifs with hp
    · obtain ⟨e'⟩ := hp
      rw [one_mul, one_mul, (Linear.homCongr k e' (Iso.refl X)).finrank_eq]
    · rw [zero_mul, zero_mul]
  have hsum : ∑ a, finrank k (Z a ⟶ X) ^ 2 = ∑ p, w p * h p := by
    simp_rw [hsq, w, Finset.sum_mul]
    exact Finset.sum_comm
  have hw : ∀ p, w p ≤ 1 := by
    intro p
    simp only [w, ind]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    obtain ⟨ea⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨eb⟩ := (Finset.mem_filter.1 hb).2
    have := hZ a
    have h0 := eq_zero_of_finrank_eq_zero k (hHom a b hab) (ea.hom ≫ eb.inv)
    exact id_ne_zero (Z a) (by
      rw [← (ea ≪≫ eb.symm).hom_inv_id]; simp only [Iso.trans_hom, Iso.symm_hom] at h0 ⊢
      rw [h0, zero_comp])
  have hle : ∀ p, w p * h p ≤ h p := fun p =>
    (Nat.mul_le_mul_right _ (hw p)).trans (by rw [one_mul])
  refine ⟨by rw [hsum, hX]; exact Finset.sum_le_sum fun p _ => hle p, fun R _ hR hRX => ?_⟩
  have hRT : ∑ p, finrank k (R ⟶ T p) ≠ 0 := by
    rwa [← finrank_biproduct, ← (Linear.homCongr k (Iso.refl R) e).finrank_eq]
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRT
  obtain ⟨g, hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 (Nat.pos_of_ne_zero hp₀)
  have := hT p₀
  let e₀ : R ≅ T p₀ := @asIso _ _ _ _ g (isIso_of_hom_simple hg)
  have hw0 : w p₀ = 0 := Finset.sum_eq_zero fun a _ => by
    simp only [ind, ite_eq_right_iff]
    rintro ⟨ea⟩
    exact ((hR a).false (e₀ ≪≫ ea.symm)).elim
  have hh0 : h p₀ ≠ 0 := finrank_ne_zero_of_ne_zero k (f := biproduct.ι T p₀ ≫ e.inv) fun h0 =>
    id_ne_zero (T p₀) (by
      rw [← biproduct.ι_π_self T p₀, ← Category.comp_id (biproduct.ι T p₀), ← e.inv_hom_id,
        ← Category.assoc, h0, zero_comp, zero_comp])
  rw [hsum, hX]
  exact Finset.sum_lt_sum (fun p _ => hle p) ⟨p₀, Finset.mem_univ _, by rw [hw0, zero_mul]; omega⟩

omit [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] in
/-- In a semisimple category, a nonzero object whose nonzero endomorphisms are all isomorphisms,
i.e. whose endomorphism ring is a division ring, is simple. -/
theorem simple_of_isIso_of_ne_zero (Z : D) (h0 : finrank k (Z ⟶ Z) ≠ 0)
    (hDiv : ∀ f : Z ⟶ Z, f ≠ 0 → IsIso f) : Simple Z := by
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct Z
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hz : ∀ f : Z ⟶ Z, f = 0 := fun f => by
      have : f ≫ e.hom = 0 := biproduct.hom_ext _ _ fun j => Fin.elim0 j
      rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, this, zero_comp]
    have : Subsingleton (Z ⟶ Z) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact h0 Module.finrank_zero_of_subsingleton
  have hn1 : n ≤ 1 := by
    by_contra hn
    let p₀ : Fin n := ⟨0, by omega⟩
    let p₁ : Fin n := ⟨1, by omega⟩
    have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
    let P : Fin n → (Z ⟶ Z) := fun p => e.hom ≫ biproduct.π T p ≫ biproduct.ι T p ≫ e.inv
    have hP : ∀ p, P p ≠ 0 := fun p hp => by
      have := hT p
      apply id_ne_zero (T p)
      have h1 : biproduct.ι T p ≫ e.inv ≫ P p ≫ e.hom ≫ biproduct.π T p = 𝟙 (T p) := by
        simp [P]
      rw [← h1, hp]
      simp
    have hPQ : P p₀ ≫ P p₁ = 0 := by
      simp [P, biproduct.ι_π_ne_assoc _ h01]
    have := hDiv _ (hP p₀)
    apply hP p₁
    rw [← Category.id_comp (P p₁), ← IsIso.inv_hom_id (P p₀), Category.assoc, hPQ, comp_zero]
  obtain rfl : n = 1 := by omega
  have := hT default
  exact Simple.of_iso (e ≪≫ biproductUniqueIso T)

/-- Let `Z_1, …, Z_m` be pairwise non-isomorphic simple objects, with `d_a = dim End(Z_a)`. Then
`∑_a dim Hom(Z_a, X)² / d_a ≤ dim End(X)`, with strict inequality if some simple `R` that is not
isomorphic to any `Z_a` admits a nonzero morphism `R ⟶ X`. -/
theorem sum_sq_div_finrank_le {m : ℕ} (Z : Fin m → D) (hZ : ∀ a, Simple (Z a))
    (hHom : ∀ a b, a ≠ b → finrank k (Z a ⟶ Z b) = 0) (X : D) :
    ∑ a, (finrank k (Z a ⟶ X) : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) ≤ finrank k (X ⟶ X) ∧
      ∀ (R : D) [Simple R], (∀ a, IsEmpty (R ≅ Z a)) → finrank k (R ⟶ X) ≠ 0 →
        ∑ a, (finrank k (Z a ⟶ X) : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) <
          finrank k (X ⟶ X) := by
  classical
  obtain ⟨n, T, hT, ⟨e⟩⟩ := IsSemisimple.exists_iso_biproduct X
  set ind : Fin m → Fin n → ℕ := fun a p => if Nonempty (Z a ≅ T p) then 1 else 0
  set w : Fin n → ℕ := fun p => ∑ a, ind a p
  set h : Fin n → ℕ := fun p => finrank k (T p ⟶ X)
  have hX : finrank k (X ⟶ X) = ∑ p, h p := by
    rw [(Linear.homCongr k e (Iso.refl X)).finrank_eq, finrank_biproduct_left]
  have hc : ∀ a, finrank k (Z a ⟶ X) = finrank k (Z a ⟶ Z a) * ∑ p, ind a p := by
    intro a
    rw [(Linear.homCongr k (Iso.refl _) e).finrank_eq, finrank_biproduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := hZ a; have := hT p
    rw [finrank_hom_simple_eq k (Z a) (T p)]
    simp only [ind]
    split_ifs <;> simp
  have hd : ∀ a, (finrank k (Z a ⟶ Z a) : ℚ) ≠ 0 := fun a => by
    have := hZ a
    exact_mod_cast finrank_ne_zero_of_ne_zero k (id_ne_zero (Z a))
  have hsq : ∀ a, (finrank k (Z a ⟶ X) : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) =
      ((∑ p, ind a p * h p : ℕ) : ℚ) := by
    intro a
    have key : finrank k (Z a ⟶ X) * ∑ p, ind a p = ∑ p, ind a p * h p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [ind]
      split_ifs with hp
      · obtain ⟨e'⟩ := hp
        rw [mul_one, one_mul, (Linear.homCongr k e' (Iso.refl X)).finrank_eq]
      · rw [mul_zero, zero_mul]
    rw [← key]
    have hca := hc a
    rw [hca]
    push_cast
    field_simp [hd a]
  have hnat : ∑ a, ∑ p, ind a p * h p = ∑ p, w p * h p := by
    simp_rw [w, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum : ∑ a, (finrank k (Z a ⟶ X) : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) =
      ((∑ p, w p * h p : ℕ) : ℚ) := by
    rw [Finset.sum_congr rfl fun a _ => hsq a, ← Nat.cast_sum, hnat]
  have hw : ∀ p, w p ≤ 1 := by
    intro p
    simp only [w, ind]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    obtain ⟨ea⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨eb⟩ := (Finset.mem_filter.1 hb).2
    have := hZ a
    have h0 := eq_zero_of_finrank_eq_zero k (hHom a b hab) (ea.hom ≫ eb.inv)
    exact id_ne_zero (Z a) (by
      rw [← (ea ≪≫ eb.symm).hom_inv_id]; simp only [Iso.trans_hom, Iso.symm_hom] at h0 ⊢
      rw [h0, zero_comp])
  have hle : ∀ p, w p * h p ≤ h p := fun p =>
    (Nat.mul_le_mul_right _ (hw p)).trans (by rw [one_mul])
  refine ⟨by
    rw [hsum, hX]; exact_mod_cast Finset.sum_le_sum fun p _ => hle p, fun R _ hR hRX => ?_⟩
  have hRT : ∑ p, finrank k (R ⟶ T p) ≠ 0 := by
    rwa [← finrank_biproduct, ← (Linear.homCongr k (Iso.refl R) e).finrank_eq]
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRT
  obtain ⟨g, hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 (Nat.pos_of_ne_zero hp₀)
  have := hT p₀
  let e₀ : R ≅ T p₀ := @asIso _ _ _ _ g (isIso_of_hom_simple hg)
  have hw0 : w p₀ = 0 := Finset.sum_eq_zero fun a _ => by
    simp only [ind, ite_eq_right_iff]
    rintro ⟨ea⟩
    exact ((hR a).false (e₀ ≪≫ ea.symm)).elim
  have hh0 : h p₀ ≠ 0 := finrank_ne_zero_of_ne_zero k (f := biproduct.ι T p₀ ≫ e.inv) fun h0 =>
    id_ne_zero (T p₀) (by
      rw [← biproduct.ι_π_self T p₀, ← Category.comp_id (biproduct.ι T p₀), ← e.inv_hom_id,
        ← Category.assoc, h0, zero_comp, zero_comp])
  rw [hsum, hX]
  exact_mod_cast
    Finset.sum_lt_sum (fun p _ => hle p) ⟨p₀, Finset.mem_univ _, by rw [hw0, zero_mul]; omega⟩

end Semisimple

/-! ### The certificate -/

namespace Induction

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C] [HasFinitelyManySimples C]

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-- The multiplicity of `X_i` in `F(I(V)) = ⨁_j (X_j ⊗ V) ⊗ X_j*`. -/
theorem mult_obj (V : C) (i : SimpleClass C) :
    mult k (obj V) i = ∑ j : SimpleClass C, mult k (summand V j) i := by
  let e : (i.rep ⟶ obj V) ≃ₗ[k] (∀ j, i.rep ⟶ summand V j) :=
    { toFun := fun f j => f ≫ biproduct.π _ j
      invFun := fun f => biproduct.lift f
      map_add' := fun f g => by ext j; simp
      map_smul' := fun c f => by ext j; simp
      left_inv := fun f => by apply biproduct.hom_ext; simp
      right_inv := fun f => by ext j; simp }
  rw [mult, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

variable [Simple (𝟙_ C)] [PivotalCategory C]

/-- `dim Hom_{Z(C)}(Z, I(V)) = dim Hom_C(V, F(Z))`, by the adjunction `F ⊣ I`. -/
theorem finrank_hom_induced (Z : CategoryTheory.Center C) (V : C) :
    finrank k (Z ⟶ induced k V) = finrank k (V ⟶ Z.1) := by
  have := isSemisimple_of_isFusion k (C := C)
  rw [(adjLinearEquiv (k := k) V Z).finrank_eq, finrank_hom_symm k]

/-- A certificate for the simple objects of the center. Let `C` be pivotal with `dim(C) ≠ 0`, and
let `Z_1, …, Z_m` be objects of `Z(C)` such that
1. `End(Z_a)` is a division ring: `Z_a ≠ 0`, and every nonzero endomorphism of `Z_a` is an
   isomorphism;
2. `Hom(Z_a, Z_b) = 0` for `a ≠ b`;
3. `∑_a ∑_i [F(Z_a) : X_i]² / d_a = ∑_i [F(I(X_i)) : X_i]`, where `d_a = dim End(Z_a)`.
Then the `Z_a` are simple, pairwise non-isomorphic, and every simple object of `Z(C)` is
isomorphic to one of them. -/
theorem certificate (hD : Center.globalDim (k := k) (C := C) ≠ 0) {m : ℕ}
    (Z : Fin m → CategoryTheory.Center C) (hEnd : ∀ a, finrank k (Z a ⟶ Z a) ≠ 0)
    (hDiv : ∀ a (f : Z a ⟶ Z a), f ≠ 0 → IsIso f)
    (hHom : ∀ a b, a ≠ b → finrank k (Z a ⟶ Z b) = 0)
    (hcount : ∑ a, ∑ i : SimpleClass C, (mult k (Z a).1 i : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) =
      ∑ i : SimpleClass C, (mult k (obj i.rep) i : ℚ)) :
    (∀ a, Simple (Z a)) ∧ (∀ a b, a ≠ b → IsEmpty (Z a ≅ Z b)) ∧
      ∀ R : CategoryTheory.Center C, Simple R → ∃ a, Nonempty (R ≅ Z a) := by
  have := Center.isSemisimple_center k hD
  have hS : ∀ a, Simple (Z a) := fun a => simple_of_isIso_of_ne_zero k (Z a) (hEnd a) (hDiv a)
  refine ⟨hS, fun a b hab => ⟨fun e => ?_⟩, fun R hR => ?_⟩
  · have := hS a
    exact id_ne_zero (Z a) (by
      rw [← e.hom_inv_id, eq_zero_of_finrank_eq_zero k (hHom a b hab) e.hom, zero_comp])
  · by_contra hne
    have hR' : ∀ a, IsEmpty (R ≅ Z a) := fun a => ⟨fun e => hne ⟨a, ⟨e⟩⟩⟩
    obtain ⟨i₀, f, hf⟩ := exists_mono_induced k R
    have hf0 : f ≠ 0 := fun h0 =>
      id_ne_zero R ((cancel_mono f).1 (by rw [h0, comp_zero, zero_comp]))
    have key := fun i : SimpleClass C =>
      sum_sq_div_finrank_le k Z hS hHom (induced k i.rep)
    have hlt : ∑ i : SimpleClass C, ∑ a,
        (finrank k (Z a ⟶ induced k i.rep) : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) <
        ∑ i : SimpleClass C, (finrank k (induced k i.rep ⟶ induced k i.rep) : ℚ) :=
      Finset.sum_lt_sum (fun i _ => (key i).1)
        ⟨i₀, Finset.mem_univ _, (key i₀).2 R hR' (finrank_ne_zero_of_ne_zero k hf0)⟩
    simp only [finrank_hom_induced] at hlt
    rw [Finset.sum_comm] at hlt
    change ∑ a, ∑ i : SimpleClass C, (mult k (Z a).1 i : ℚ) ^ 2 / finrank k (Z a ⟶ Z a) <
      ∑ i : SimpleClass C, (mult k (obj i.rep) i : ℚ) at hlt
    exact (ne_of_lt hlt) hcount

/-- The certificate `certificate` for a split center: if `dim End(Z_a) = 1` for all `a`,
`Hom(Z_a, Z_b) = 0` for `a ≠ b`, and `∑_a ∑_i [F(Z_a) : X_i]² = ∑_i [F(I(X_i)) : X_i]`, then the
`Z_a` are representatives of the isomorphism classes of simple objects of `Z(C)`. -/
theorem certificate_split (hD : Center.globalDim (k := k) (C := C) ≠ 0) {m : ℕ}
    (Z : Fin m → CategoryTheory.Center C) (hEnd : ∀ a, finrank k (Z a ⟶ Z a) = 1)
    (hHom : ∀ a b, a ≠ b → finrank k (Z a ⟶ Z b) = 0)
    (hcount : ∑ a, ∑ i : SimpleClass C, mult k (Z a).1 i ^ 2 =
      ∑ i : SimpleClass C, mult k (obj i.rep) i) :
    (∀ a, Simple (Z a)) ∧ (∀ a b, a ≠ b → IsEmpty (Z a ≅ Z b)) ∧
      ∀ R : CategoryTheory.Center C, Simple R → ∃ a, Nonempty (R ≅ Z a) := by
  have := Center.isSemisimple_center k hD
  refine certificate hD Z (fun a => by rw [hEnd a]; exact one_ne_zero) (fun a f hf => ?_) hHom ?_
  · have := simple_of_finrank_end_eq_one k (Z a) (hEnd a)
    exact isIso_of_hom_simple hf
  · simp only [hEnd, Nat.cast_one, div_one]
    exact_mod_cast hcount

/-- The certificate in terms of the data that a computer program produces. Let `X i` be objects of
`C` such that every simple object is isomorphic to one of them, with `X i₀ ≅ 𝟙`, and let `B i j l`
span `Hom(X l, X i ⊗ X j)`. Let `Z_1, …, Z_m` be objects of `C` with morphisms
`γ a i : Z_a ⊗ X i ⟶ X i ⊗ Z_a`, and let `E_a` be the algebra of morphisms `Z_a ⟶ Z_a`
intertwining `γ a` with itself, of dimension `d_a`. Suppose that
1. the hexagon (3.2) of [MT] holds for all `t` in `B i j l`, and `γ a i₀` is given by the unitors;
2. `E_a` is a division algebra: `d_a ≠ 0`, and every nonzero element of `E_a` is an isomorphism
   of `C`;
3. the only morphism `Z_a ⟶ Z_b` intertwining `γ a` and `γ b` is zero, for `a ≠ b`;
4. `∑_a ∑_i [Z_a : X_i]² / d_a = ∑_i [F(I(X_i)) : X_i]`.
Then there are unique half-braidings on the `Z_a` extending the `γ a`, and the resulting objects
of `Z(C)` are representatives of the isomorphism classes of simple objects of `Z(C)`. -/
theorem certificate_of_families (hD : Center.globalDim (k := k) (C := C) ≠ 0) {ι : Type*}
    (X : ι → C) (hX : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) {i₀ : ι} (e : X i₀ ≅ 𝟙_ C)
    (B : ∀ i j l, Set (X l ⟶ X i ⊗ X j)) (hB : ∀ i j l, Submodule.span k (B i j l) = ⊤)
    {m : ℕ} (Z : Fin m → C) (γ : ∀ a i, Z a ⊗ X i ⟶ X i ⊗ Z a)
    (hhex : ∀ a i j l, ∀ t ∈ B i j l, Z a ◁ t ≫ (α_ (Z a) (X i) (X j)).inv ≫ γ a i ▷ X j ≫
      (α_ (X i) (Z a) (X j)).hom ≫ X i ◁ γ a j = γ a l ≫ t ▷ Z a ≫ (α_ (X i) (X j) (Z a)).hom)
    (hunit : ∀ a, UnitalFamily X (γ a) e)
    (hEnd : ∀ a, finrank k (compatSubmodule X k (γ a) (γ a)) ≠ 0)
    (hDiv : ∀ a, ∀ f ∈ compatSubmodule X k (γ a) (γ a), f ≠ 0 → IsIso f)
    (hHom : ∀ a b, a ≠ b → compatSubmodule X k (γ a) (γ b) = ⊥)
    (hcount : ∑ a, ∑ i : SimpleClass C,
        (mult k (Z a) i : ℚ) ^ 2 / finrank k (compatSubmodule X k (γ a) (γ a)) =
      ∑ i : SimpleClass C, (mult k (obj i.rep) i : ℚ)) :
    ∃ b : ∀ a, HalfBraiding (Z a), (∀ a i, ((b a).β (X i)).hom = γ a i) ∧
      (∀ a, Simple (centerObj (b a))) ∧
      (∀ a a', a ≠ a' → IsEmpty (centerObj (b a) ≅ centerObj (b a'))) ∧
      ∀ R : CategoryTheory.Center C, Simple R → ∃ a, Nonempty (R ≅ centerObj (b a)) := by
  have := isSemisimple_of_isFusion k (C := C)
  have hgen := familyDecomp_of_simples hX
  have hhex' a := hexagonFamily_of_span k B hB (hhex a)
  let b a := halfBraidingOfFamily hgen (hhex' a) (hunit a)
  have hb a : (fun i => ((b a).β (X i)).hom) = γ a :=
    funext fun i => sigma_family hgen (hhex' a) (hunit a) i
  have hfin a a' : finrank k (centerObj (b a) ⟶ centerObj (b a')) =
      finrank k (compatSubmodule X k (γ a) (γ a')) := by
    rw [(centerHomEquiv k hgen (b a) (b a')).finrank_eq, hb, hb]
  have hDiv' a (f : centerObj (b a) ⟶ centerObj (b a)) (hf : f ≠ 0) : IsIso f := by
    have hmem : f.f ∈ compatSubmodule X k (γ a) (γ a) := by
      rw [← hb a]
      exact fun i => f.comm (X i)
    have h1 : centerHomEquiv k hgen (b a) (b a) f ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 hf
    have h2 : f.f ≠ 0 := fun h => h1 (Subtype.ext h)
    have := hDiv a f.f hmem h2
    infer_instance
  refine ⟨b, fun a => congrFun (hb a), certificate hD (fun a => centerObj (b a))
    (fun a => by rw [hfin]; exact hEnd a) hDiv'
    (fun a a' h => by rw [hfin, hHom a a' h, finrank_bot]) ?_⟩
  simp only [hfin]
  exact hcount

/-- The certificate `certificate_of_families` for a split center: condition 2 there is replaced
by `d_a = 1`, and condition 4 becomes `∑_a ∑_i [Z_a : X_i]² = ∑_i [F(I(X_i)) : X_i]`. -/
theorem certificate_of_families_split (hD : Center.globalDim (k := k) (C := C) ≠ 0) {ι : Type*}
    (X : ι → C) (hX : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) {i₀ : ι} (e : X i₀ ≅ 𝟙_ C)
    (B : ∀ i j l, Set (X l ⟶ X i ⊗ X j)) (hB : ∀ i j l, Submodule.span k (B i j l) = ⊤)
    {m : ℕ} (Z : Fin m → C) (γ : ∀ a i, Z a ⊗ X i ⟶ X i ⊗ Z a)
    (hhex : ∀ a i j l, ∀ t ∈ B i j l, Z a ◁ t ≫ (α_ (Z a) (X i) (X j)).inv ≫ γ a i ▷ X j ≫
      (α_ (X i) (Z a) (X j)).hom ≫ X i ◁ γ a j = γ a l ≫ t ▷ Z a ≫ (α_ (X i) (X j) (Z a)).hom)
    (hunit : ∀ a, UnitalFamily X (γ a) e)
    (hEnd : ∀ a, finrank k (compatSubmodule X k (γ a) (γ a)) = 1)
    (hHom : ∀ a b, a ≠ b → compatSubmodule X k (γ a) (γ b) = ⊥)
    (hcount : ∑ a, ∑ i : SimpleClass C, mult k (Z a) i ^ 2 =
      ∑ i : SimpleClass C, mult k (obj i.rep) i) :
    ∃ b : ∀ a, HalfBraiding (Z a), (∀ a i, ((b a).β (X i)).hom = γ a i) ∧
      (∀ a, Simple (centerObj (b a))) ∧
      (∀ a a', a ≠ a' → IsEmpty (centerObj (b a) ≅ centerObj (b a'))) ∧
      ∀ R : CategoryTheory.Center C, Simple R → ∃ a, Nonempty (R ≅ centerObj (b a)) := by
  have := isSemisimple_of_isFusion k (C := C)
  have hgen := familyDecomp_of_simples hX
  have hhex' a := hexagonFamily_of_span k B hB (hhex a)
  let b a := halfBraidingOfFamily hgen (hhex' a) (hunit a)
  have hb a : (fun i => ((b a).β (X i)).hom) = γ a :=
    funext fun i => sigma_family hgen (hhex' a) (hunit a) i
  have hfin a a' : finrank k (centerObj (b a) ⟶ centerObj (b a')) =
      finrank k (compatSubmodule X k (γ a) (γ a')) := by
    rw [(centerHomEquiv k hgen (b a) (b a')).finrank_eq, hb, hb]
  refine ⟨b, fun a => congrFun (hb a), certificate_split hD (fun a => centerObj (b a))
    (fun a => by rw [hfin, hEnd]) (fun a a' h => by rw [hfin, hHom a a' h, finrank_bot]) hcount⟩

end Induction

end TensorCategory
