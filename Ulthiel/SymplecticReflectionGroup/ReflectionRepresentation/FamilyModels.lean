/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.PairStructure

/-!
# The groups of the types `G_n(K, H)` and `G(A)` as abstract groups

A symplectic reflection group of a type `QRType.mono n κ` with non-cyclic `κ`, `QRType.dic m a b r`
or `QRType.pairs i` is isomorphic to a group of monomial matrices that depends only on the type:
`MonomialMatrix.ofPair κ.K κ.H` (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_ofPair`)
or `MonomialMatrix.ofPairs A` (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_ofPairs`).
-/

@[expose] public section

open Module Quaternion UnitaryGroup QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem QPair.H_eq_K_of_isFull {κ : QPair} (h : κ.IsFull) : κ.H = κ.K := by
  cases κ with
  | cyc m p => obtain rfl : p = 1 := h; simp [QPair.H, QPair.K, QPair.qgroup, QGroup.sub]
  | dic m x => obtain rfl : x = .full := h; rfl
  | tet b => obtain rfl : b = true := h; rfl
  | oct b => obtain rfl : b = true := h; rfl
  | ico => rfl

/-- In rank one every unit vector is a frame. -/
theorem isFrame_fin_one (hV : finrank ℂ V = 2) {u : V} (hu : ‖u‖ = 1) :
    J.IsFrame (fun _ : Fin 1 => u) := by
  obtain ⟨h1, h2⟩ := isFrame_single (J := J) hV hu
  have he : J.frameVec (fun _ : Fin 1 => u) = J.frameVec (fun _ : Unit => u) ∘
      Sum.map (fun _ => ()) (fun _ => ()) := by
    funext i; rcases i with i | i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [he]
    exact h1.comp _ (by
      rintro (i | i) (j | j) hij
      · rw [Subsingleton.elim i j]
      · simp at hij
      · simp at hij
      · rw [Subsingleton.elim i j])
  · refine h2.trans (Submodule.span_mono ?_)
    rintro _ ⟨i | i, rfl⟩
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- In rank one `G(K, K)` is the group of left multiplications by elements of `K`. -/
theorem monomialGroup_fin_one_eq (u : V) (K : Subgroup ℍˣ) :
    monomialGroup J (fun _ : Fin 1 => u) K K = quatGroup J u K := by
  ext g
  constructor
  · rintro ⟨hgJ, π, d, -, hg⟩
    exact ⟨hgJ, d 0, (d 0).2, hg 0⟩
  · rintro ⟨hgJ, q, hq, hgu⟩
    refine ⟨hgJ, 1, fun _ => ⟨q, hq⟩, ?_, fun _ => hgu⟩
    rw [Fin.prod_univ_one]
    exact ⟨⟨q, hq⟩, hq, rfl⟩

/-- A group of the type `G_n(K, H)` is isomorphic to the group of monomial matrices of
`(K, H)`. -/
theorem IsQRTypeOf.nonempty_mulEquiv_ofPair {n : ℕ} {κ : QPair} (hτ : (QRType.mono n κ).Valid)
    (hnc : κ.NonCyc) (h : IsQRTypeOf J G (.mono n κ)) :
    Nonempty (MonomialMatrix.ofPair (ι := Fin n) κ.K κ.H ≃* G) := by
  have : Finite κ.K := QPair.finite_K hτ.1
  obtain ⟨hdim, h⟩ := h
  rw [QRType.toCohen_mono hnc] at h
  split_ifs at h with h1 h2
  · subst h1
    obtain ⟨hV, u, hu, rfl⟩ := h
    rw [← monomialGroup_fin_one_eq, QPair.H_eq_K_of_isFull (hτ.2.2.1 rfl)]
    have he := isFrame_fin_one (J := J) hV hu
    exact ⟨monomialGroupEquiv he κ.K κ.K⟩
  · subst h2
    obtain ⟨e₁, e₂, he, hB, rfl⟩ := h
    exact ⟨(monomialGroupEquiv he κ.K κ.H).trans (MulEquiv.subgroupCongr
      (QPair.pairGroup_pairs he hτ.1 hnc hB).symm)⟩
  · obtain ⟨e, he, rfl⟩ := h
    exact ⟨monomialGroupEquiv he κ.K κ.H⟩

/-- A group of a type of rank two given by a group of pairs `A` is isomorphic to the group of
monomial matrices of `A`. -/
theorem IsQRTypeOf.nonempty_mulEquiv_ofPairs {τ : QRType} (hτ : τ.Valid) (hp : τ.IsPairType)
    (h : IsQRTypeOf J G τ) :
    ∃ hA : ∀ p ∈ τ.pairB, p.swap ∈ τ.pairB,
      Nonempty (MonomialMatrix.ofPairs τ.pairB hA ≃* G) := by
  obtain ⟨hdim, h⟩ := h
  have hv := QRType.valid_toCohen hτ
  rw [QRType.toCohen_pairs hp] at h hv
  obtain ⟨e₁, e₂, he, hB, rfl⟩ := h
  refine ⟨hB, ⟨pairGroupEquiv he _ hB fun p hp' =>
    (norm_eq_one_of_mem_pairs (IsCohenRankTwoCanon.isOfFinOrder hv) hp').1⟩⟩

end SymplecticReflectionGroup
