/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.NumberTheory.QuadraticSubfield
public import Ulthiel.RepresentationTheory.QuaternionicRealization
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.SymplecticFieldOfDefinition
public import Mathlib.RepresentationTheory.Character

/-!
# The fields over which a symplectic reflection representation can be written

Let `ρ` be an irreducible symplectic reflection representation of a finite group on `V ≠ 0`, and let
`K` be its character field. Every field over which `ρ` can be written by matrices contains `K`, but
`K` itself is not such a field, since it is real and `ρ` is not
(`SymplecticFieldOfDefinition.lean`). The `K`-algebra spanned by the image of `ρ` is the algebra of
`n × n` matrices over a quaternion algebra `D` with center `K`, a case of the theorem of Brauer and
Speiser [Neb98, Section 3] (`QuaternionAlgebraOfDefinition.lean`). Here we describe the fields over
which `ρ` can be written in terms of `D`. We show:

* `ρ` can be written over a subfield `E` of `ℂ` if and only if `E` contains `K` and `D` splits over
  `E` (`SymplecticReflectionGroup.exists_basis_toMatrix_mem_iff_isSplit`);
* `ρ` can be written over a quadratic extension `K(z)` with `z² ∈ K` if and only if `D` contains a
  square root of `z²`
  (`IsSymplecticReflectionRepresentation.exists_basis_toMatrix_mem_closure_iff`);
* there are two fields over which `ρ` can be written with intersection `K`; in particular, there is
  no least field over which `ρ` can be written
  (`IsSymplecticReflectionRepresentation.exists_inf_eq_charField`);
* `D` is the only quaternion algebra over which `ρ` can be written, up to extension of the center
  (`SymplecticReflectionGroup.nonempty_algEquiv_of_mem_range`).

The first, second and last statement are standard facts on splitting fields of central simple
algebras. They hold for every representation of a group whose image spans a matrix algebra over a
quaternion algebra, and the first and last are stated in this generality. The proof of the third is
our own.

## Reference

* [Neb98] G. Nebe, *Finite quaternionic matrix groups*, Representation Theory 2 (1998), 106–223.
-/

@[expose] public section

open Module End ComplexReflectionGroup Quaternion QuaternionicRealization

namespace SymplecticReflectionGroup

section General

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V} {n : ℕ} {α β : charField ρ}

/-- The homomorphism `Mₙ((α, β)) → End V` given by an isomorphism of the algebra spanned by the
image of `ρ` with `Mₙ((α, β))`. -/
noncomputable def quaternionHom (e : Algebra.adjoin (charField ρ) (Set.range ρ) ≃ₐ[charField ρ]
    Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β]) :
    Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β] →ₐ[charField ρ] End ℂ V :=
  (Subalgebra.val _).comp e.symm.toAlgHom

omit [FiniteDimensional ℂ V] in
theorem range_quaternionHom (e : Algebra.adjoin (charField ρ) (Set.range ρ) ≃ₐ[charField ρ]
    Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β]) :
    Algebra.adjoin (charField ρ) (Set.range ρ) = (quaternionHom e).range := by
  ext x
  constructor
  · intro hx
    exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  · rintro ⟨M, rfl⟩
    exact (e.symm M).2

omit [FiniteDimensional ℂ V] in
/-- If `ρ` can be written by matrices over `E`, then `E` contains the character field of `ρ`. -/
theorem charField_le_of_toMatrix_mem {E : Subfield ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) (hb : ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E) : charField ρ ≤ E := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  change LinearMap.trace ℂ V (ρ g) ∈ E
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  exact E.sum_mem fun i _ => hb g i i

/-- **Fields of realization are splitting fields.** Let `ρ` be a representation of a group on a
complex vector space `V ≠ 0` of dimension `2n`. Let `K` be its character field, and suppose that the
`K`-algebra spanned by the image of `ρ` is isomorphic to the algebra of `n × n` matrices over the
quaternion algebra `(α, β)`, where `α, β ∈ K` are not zero. For a subfield `E` of `ℂ`, there is a
basis of `V` in which every `ρ g` has its matrix entries in `E` if and only if `E` contains `K` and
`(α, β)` splits over `E`. -/
theorem exists_basis_toMatrix_mem_iff_isSplit [Nontrivial V] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn : finrank ℂ V = 2 * n) (e : Algebra.adjoin (charField ρ) (Set.range ρ) ≃ₐ[charField ρ]
      Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β]) {E : Subfield ℂ} :
    (∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E) ↔
      ∃ h : charField ρ ≤ E,
        QuaternionAlgebra.IsSplit E (Subfield.inclusion h α) (Subfield.inclusion h β) := by
  have : NeZero n := ⟨by
    rintro rfl; exact (finrank_pos (R := ℂ) (M := V)).ne' (hn.trans (mul_zero 2))⟩
  have key := fun h => exists_basis_iff_isSplit (E := E) hα hβ hn (quaternionHom e)
    (range_quaternionHom e) h
  constructor
  · rintro ⟨b, hb⟩
    have h := charField_le_of_toMatrix_mem b hb
    exact ⟨h, (key h).mp ⟨b, by rintro _ ⟨g, rfl⟩; exact hb g⟩⟩
  · rintro ⟨h, hs⟩
    obtain ⟨b, hb⟩ := (key h).mpr hs
    exact ⟨b, fun g => hb _ ⟨g, rfl⟩⟩

/-- **Uniqueness of the quaternion algebra.** Let `ρ`, `K` and `(α, β)` be as in
`exists_basis_toMatrix_mem_iff_isSplit`. Let `E` be a subfield of `ℂ` and `(γ, δ)` a quaternion
algebra over `E`, where `γ, δ ≠ 0`. If every `ρ g` lies in the image of a homomorphism of
`E`-algebras `Mₙ((γ, δ)) → End V`, then `E` contains `K`, and `(γ, δ)` is isomorphic to the
quaternion algebra `(α, β)` over `E`. -/
theorem nonempty_algEquiv_of_mem_range [Nontrivial V] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hn : finrank ℂ V = 2 * n) (e : Algebra.adjoin (charField ρ) (Set.range ρ) ≃ₐ[charField ρ]
      Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β]) {E : Subfield ℂ} {γ δ : E} (hγ : γ ≠ 0)
    (hδ : δ ≠ 0) (Ψ : Matrix (Fin n) (Fin n) ℍ[E,γ,δ] →ₐ[E] End ℂ V) (hΨ : ∀ g, ρ g ∈ Ψ.range) :
    ∃ h : charField ρ ≤ E, Nonempty (ℍ[E,γ,δ] ≃ₐ[E]
      ℍ[E,Subfield.inclusion h α,Subfield.inclusion h β]) := by
  have : NeZero n := ⟨by
    rintro rfl; exact (finrank_pos (R := ℂ) (M := V)).ne' (hn.trans (mul_zero 2))⟩
  have h : charField ρ ≤ E := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact trace_mem hγ hδ hn Ψ (hΨ g)
  exact ⟨h, nonempty_algEquiv_of_subset_range hα hβ hn (quaternionHom e) (range_quaternionHom e) h
    hγ hδ Ψ (by rintro _ ⟨g, rfl⟩; exact hΨ g)⟩

/-- The character field of a finite group does not contain the square roots of all natural
numbers. -/
theorem exists_natCast_not_isSquare_charField [Finite G] :
    ∃ m : ℕ, ¬ IsSquare (m : charField ρ) := by
  let S : Set ℂ := Set.range fun g => LinearMap.trace ℂ V (ρ g)
  have hS : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro _ ⟨g, rfl⟩
    exact (ρ.isIntegral_character g).tower_top
  have : Finite S := Set.finite_range _
  let L := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin hS
  have hle : charField ρ ≤ L.toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin ℚ S)
  obtain ⟨m, hm⟩ := exists_natCast_not_isSquare (L := L)
  refine ⟨m, fun ⟨s, hs⟩ => hm ⟨⟨s, hle s.2⟩, Subtype.ext ?_⟩⟩
  have h : (m : ℂ) = s * s := by simpa using congrArg (charField ρ).subtype hs
  simpa using h

end General

section Definite

variable {K : Subfield ℂ} {α β : K}

/-- A totally definite quaternion algebra over a real field has no nonzero element of norm
`0`. -/
theorem eq_zero_of_norm_eq_zero (hK : ∀ x ∈ K, x.im = 0)
    (hσ : ∀ σ : K →+* ℝ, σ α < 0 ∧ σ β < 0) (q : ℍ[K,α,β]) (hq : q.norm = 0) : q = 0 := by
  let σ := DefiniteQuaternionAlgebra.reHom hK
  obtain ⟨ha, hb⟩ := hσ σ
  have h1 : σ q.re ^ 2 - σ α * σ q.imI ^ 2 - σ β * σ q.imJ ^ 2 + σ α * σ β * σ q.imK ^ 2 = 0 := by
    have := congrArg σ hq
    simpa only [QuaternionAlgebra.norm, map_add, map_sub, map_mul, map_pow, map_zero] using this
  have h2 := mul_pos_of_neg_of_neg ha hb
  have hnn := fun x : K => sq_nonneg (σ x)
  have e0 : σ q.re ^ 2 = 0 := by nlinarith [hnn q.re, hnn q.imI, hnn q.imJ, hnn q.imK]
  have e1 : σ q.imI ^ 2 = 0 := by nlinarith [hnn q.re, hnn q.imI, hnn q.imJ, hnn q.imK]
  have e2 : σ q.imJ ^ 2 = 0 := by nlinarith [hnn q.re, hnn q.imI, hnn q.imJ, hnn q.imK]
  have e3 : σ q.imK ^ 2 = 0 := by nlinarith [hnn q.re, hnn q.imI, hnn q.imJ, hnn q.imK]
  have hz : ∀ x : K, σ x ^ 2 = 0 → x = 0 := fun x hx =>
    (map_eq_zero σ).mp (pow_eq_zero_iff two_ne_zero |>.mp hx)
  exact QuaternionAlgebra.ext (hz _ e0) (hz _ e1) (hz _ e2) (hz _ e3)

end Definite

namespace IsSymplecticReflectionRepresentation

variable {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ω : LinearMap.BilinForm ℂ V} {ρ : Representation ℂ G V} {n : ℕ}
  {α β : charField ρ}

/-- **Quadratic fields of realization.** Let `ρ` be a symplectic reflection representation on
`V ≠ 0`, `dim V = 2n`, with character field `K`. Suppose that the `K`-algebra spanned by its image
is isomorphic to the algebra of `n × n` matrices over a quaternion algebra `D = (α, β)`, where every
embedding of `K` into `ℝ` maps `α` and `β` to negative numbers. Let `z ∉ K` be a complex number with
`z² ∈ K`. There is a basis of `V` in which every `ρ g` has its matrix entries in the field generated
by `K` and `z` if and only if `D` contains an element `d` with `d² = z²`. -/
theorem exists_basis_toMatrix_mem_closure_iff [Nontrivial V]
    (hρ : IsSymplecticReflectionRepresentation ω ρ)
    (hσ : ∀ σ : charField ρ →+* ℝ, σ α < 0 ∧ σ β < 0) (hn : finrank ℂ V = 2 * n)
    (e : Algebra.adjoin (charField ρ) (Set.range ρ) ≃ₐ[charField ρ]
      Matrix (Fin n) (Fin n) ℍ[charField ρ,α,β])
    {z : ℂ} (hz : z ∉ charField ρ) (hz2 : z ^ 2 ∈ charField ρ) :
    (∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈
        Subfield.closure (insert z (charField ρ : Set ℂ))) ↔
      ∃ d : ℍ[charField ρ,α,β], d * d = algebraMap (charField ρ) _ ⟨z ^ 2, hz2⟩ := by
  have hK : ∀ x ∈ charField ρ, x.im = 0 := fun x hx => hρ.im_eq_zero_of_mem_charField hx
  obtain ⟨ha, hb⟩ := hσ (DefiniteQuaternionAlgebra.reHom hK)
  have hα : α ≠ 0 := by rintro rfl; simp at ha
  have hβ : β ≠ 0 := by rintro rfl; simp at hb
  set E := Subfield.closure (insert z (charField ρ : Set ℂ)) with hE
  have h : charField ρ ≤ E := fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)
  have hzE : z ∈ E := Subfield.subset_closure (Set.mem_insert _ _)
  rw [exists_basis_toMatrix_mem_iff_isSplit hα hβ hn e, exists_prop_of_true h]
  let _ : Algebra (charField ρ) E := (Subfield.inclusion h).toAlgebra
  refine QuaternionAlgebra.isSplit_algebraMap_iff (K := charField ρ) (L := E)
    (c := ⟨z ^ 2, hz2⟩) (z := ⟨z, hzE⟩) two_ne_zero hα hβ (Subtype.ext rfl)
    (fun x hx => hz ?_) (fun x => ?_) (eq_zero_of_norm_eq_zero hK hσ)
  · have : (x : ℂ) = z := congrArg Subtype.val hx
    exact this ▸ x.2
  · obtain ⟨p, hp, q, hq, hx⟩ := (Subfield.mem_closure_insert_iff hz hz2).mp x.2
    exact ⟨⟨p, hp⟩, ⟨q, hq⟩, Subtype.ext hx⟩

/-- **There is no least field of realization.** For an irreducible symplectic reflection
representation `ρ` on `V ≠ 0`, there are two subfields `E₁` and `E₂` of `ℂ` whose intersection is
the character field of `ρ`, such that `ρ` can be written by matrices over `E₁` and by matrices over
`E₂`. It cannot be written over the intersection (`SymplecticFieldOfDefinition.lean`). -/
theorem exists_inf_eq_charField [Nontrivial V] (hρ : IsSymplecticReflectionRepresentation ω ρ)
    (hirr : IsIrreducible (Set.range ρ)) :
    ∃ E₁ E₂ : Subfield ℂ, E₁ ⊓ E₂ = charField ρ ∧
      (∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E₁) ∧
      ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E₂ := by
  have hK : ∀ x ∈ charField ρ, x.im = 0 := fun x hx => hρ.im_eq_zero_of_mem_charField hx
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ V = 2 * n := by
    obtain ⟨_, _, J, -, -⟩ := hρ.exists_unitaryRep rfl
    obtain ⟨n, hn⟩ := even_finrank_of_isStable (J := J) (U := ⊤) fun x _ => Submodule.mem_top
    rw [finrank_top, finrank_euclideanSpace_fin] at hn
    exact ⟨n, by omega⟩
  obtain ⟨α, β, hσ, ⟨e⟩⟩ := hρ.exists_quaternionAlgebra hirr hn
  let σ := DefiniteQuaternionAlgebra.reHom hK
  obtain ⟨ha, hb⟩ := hσ σ
  have hα : α ≠ 0 := by rintro rfl; simp at ha
  have hβ : β ≠ 0 := by rintro rfl; simp at hb
  -- The square roots of `α x² + β y²` give fields of realization.
  have hroot : ∀ x y : charField ρ, x ≠ 0 ∨ y ≠ 0 → ∃ z : ℂ, z ∉ charField ρ ∧
      z ^ 2 = ((α * x ^ 2 + β * y ^ 2 : charField ρ) : ℂ) ∧
      ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈
        Subfield.closure (insert z (charField ρ : Set ℂ)) := fun x y hxy => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      ((α * x ^ 2 + β * y ^ 2 : charField ρ) : ℂ) two_pos
    have hzK : z ∉ charField ρ := fun h => by
      have h1 : (⟨z, h⟩ : charField ρ) ^ 2 = α * x ^ 2 + β * y ^ 2 := Subtype.ext hz
      have h2 := congrArg σ h1
      simp only [map_add, map_mul, map_pow] at h2
      have h3 : σ x ≠ 0 ∨ σ y ≠ 0 := hxy.imp (map_ne_zero σ).mpr (map_ne_zero σ).mpr
      have h4 := sq_nonneg (σ ⟨z, h⟩)
      rcases h3 with h3 | h3
      · nlinarith [pow_pos (abs_pos.mpr h3) 2, sq_abs (σ x), sq_nonneg (σ y),
          mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero h3),
          mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg (σ y))]
      · nlinarith [mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero h3),
          mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (σ x))]
    have hz2 : z ^ 2 ∈ charField ρ := hz ▸ Subtype.property _
    refine ⟨z, hzK, hz, (hρ.exists_basis_toMatrix_mem_closure_iff hσ hn e hzK hz2).mpr
      ⟨⟨0, x, y, 0⟩, ?_⟩⟩
    rw [show (⟨z ^ 2, hz2⟩ : charField ρ) = α * x ^ 2 + β * y ^ 2 from Subtype.ext hz,
      QuaternionAlgebra.algebraMap_eq_mk]
    ext <;> simp <;> ring
  obtain ⟨z, hz, hz2, hbz⟩ := hroot 1 0 (Or.inl one_ne_zero)
  by_contra! hcon
  -- Otherwise every sum of two squares in `K` is a square.
  have hsq : ∀ x y : charField ρ, x ≠ 0 ∨ y ≠ 0 →
      ∃ a : charField ρ, α = a ^ 2 * (α * x ^ 2 + β * y ^ 2) := fun x y hxy => by
    obtain ⟨w, hw, hw2, hbw⟩ := hroot x y hxy
    by_contra! h
    obtain ⟨b, hb⟩ := hbw
    obtain ⟨g, i, j, hgij⟩ := hcon _ _ (Subfield.closure_insert_inf_closure_insert hz
      (hz2 ▸ Subtype.property _) hw (hw2 ▸ Subtype.property _) fun a ha haw => h ⟨a, ha⟩
        (Subtype.ext (by
          change (α : ℂ) = a ^ 2 * ((α * x ^ 2 + β * y ^ 2 : charField ρ) : ℂ)
          rw [← hw2, ← mul_pow, ← haw, hz2]; simp))) hbz b
    exact hgij (hb g i j)
  obtain ⟨u, hu⟩ := hsq 0 1 (Or.inr one_ne_zero)
  have hu0 : u ≠ 0 := by rintro rfl; exact hα (by rw [hu]; ring)
  have hone : ∀ x : charField ρ, IsSquare (1 + x ^ 2) := fun x => by
    obtain ⟨a, ha⟩ := hsq 1 (u * x) (Or.inl one_ne_zero)
    have h1 : a ^ 2 * (1 + x ^ 2) = 1 := by
      refine mul_left_cancel₀ hα ?_
      linear_combination -ha + a ^ 2 * x ^ 2 * hu
    have ha0 : a ≠ 0 := by rintro rfl; simp at h1
    exact ⟨a⁻¹, by field_simp; linear_combination h1⟩
  obtain ⟨m, hm⟩ := exists_natCast_not_isSquare_charField (ρ := ρ)
  refine hm ?_
  clear hm
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    have := hone s
    rwa [pow_two, ← hs, add_comm, ← Nat.cast_succ] at this

end IsSymplecticReflectionRepresentation

end SymplecticReflectionGroup
