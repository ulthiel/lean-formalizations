/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.TypeKinds
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.Uniqueness

/-!
# Isomorphic irreducible symplectic reflection groups

If two irreducible symplectic reflection groups, possibly on spaces of different dimension, are
isomorphic as abstract groups, then they have the same type, with two exceptions
(`SymplecticReflectionGroup.IsQRTypeOf.eq_or_isExceptionalPair_of_mulEquiv`): the binary tetrahedral
group `T` of rank one may be isomorphic to `G₄` of rank two, and the binary icosahedral group `I` of
rank one to `O₁` of rank two. Both isomorphisms exist, see `ExceptionalIsomorphisms.lean`.

The groups are compared separately for each kind of `TypeKinds.lean`. For the unitary reflection
groups, the corresponding statement is `ComplexReflectionGroup.stClass_eq_of_mulEquiv`.

The result and its proof are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup QuaternionicStructure

namespace SymplecticReflectionGroup

open MonomialMatrix

/-! ### The types of each kind -/

/-- The types of kind `0` are those of the cyclic groups of rank one. -/
theorem QRType.of_kind_zero {τ : QRType} (hτ : τ.Valid) (h : τ.kind = 0) :
    ∃ m, τ = .mono 1 (.cyc m 1) := by
  cases τ with
  | mono n κ =>
    cases κ with
    | cyc m p =>
      by_cases hn : n = 1
      · subst hn
        obtain rfl : p = 1 := QRType.isFull_of_valid hτ rfl
        exact ⟨m, rfl⟩
      · simp [QRType.kind, hn] at h
    | dic => simp [QRType.kind] at h
    | _ => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
  | pairs i => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
  | _ => simp [QRType.kind] at h

/-- The types of kind `1` are those of the groups `G(m, p, n)`, `G_n(D_m, H)` and `G_m(a, b, r)`. -/
theorem QRType.of_kind_one {τ : QRType} (hτ : τ.Valid) (h : τ.kind = 1) :
    (∃ n m p, 2 ≤ n ∧ τ = .mono n (.cyc m p)) ∨ (∃ n m d, τ = .mono n (.dic m d)) ∨
      ∃ m a b r, τ = .dic m a b r := by
  cases τ with
  | mono n κ =>
    cases κ with
    | cyc m p =>
      by_cases hn : n = 1
      · simp [QRType.kind, hn] at h
      · exact Or.inl ⟨n, m, p, by have := hτ.2.1; omega, rfl⟩
    | dic m d => exact Or.inr (Or.inl ⟨n, m, d, rfl⟩)
    | _ => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
  | dic m a b r => exact Or.inr (Or.inr ⟨m, a, b, r, rfl⟩)
  | pairs i => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
  | _ => simp [QRType.kind] at h

/-- The types of kind `2` are those of the groups `G_n(K, H)` with binary polyhedral `K`, of the
sporadic groups of rank two and of the groups `E(H)`. -/
theorem QRType.of_kind_two {τ : QRType} (h : τ.kind = 2) :
    (∃ n κ, κ.IsPolyhedral ∧ τ = .mono n κ) ∨ (∃ i, τ = .pairs i) ∨
      ∃ t n tw, τ = .groupE t n tw := by
  cases τ with
  | mono n κ =>
    cases κ with
    | cyc m p => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
    | dic m d => simp [QRType.kind] at h
    | _ =>
      refine Or.inl ⟨n, _, ?_, rfl⟩
      trivial
  | pairs i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | groupE t n tw => exact Or.inr (Or.inr ⟨t, n, tw, rfl⟩)
  | _ => simp [QRType.kind] at h

/-- The types of kind `3` are those of the binary polyhedral groups of rank one, of the group `{(x,
α(x))}` of rank two, of the primitive unitary reflection groups and of the thirteen groups primitive
over `ℂ`. -/
theorem QRType.of_kind_three {τ : QRType} (h : τ.kind = 3) :
    (∃ κ, κ.IsPolyhedral ∧ τ = .mono 1 κ) ∨ τ = .pairs 3 ∨ (∃ c n, τ = .complex c n) ∨
      ∃ t, τ = .primitive t := by
  cases τ with
  | mono n κ =>
    cases κ with
    | cyc m p => simp only [QRType.kind] at h; split_ifs at h <;> exact absurd h (by decide)
    | dic m d => simp [QRType.kind] at h
    | _ =>
      simp only [QRType.kind] at h
      split_ifs at h with hn
      · subst hn
        refine Or.inl ⟨_, ?_, rfl⟩
        trivial
      · exact absurd h (by decide)
  | pairs i =>
    simp only [QRType.kind] at h
    split_ifs at h with hi
    · subst hi
      exact Or.inr (Or.inl rfl)
    · exact absurd h (by decide)
  | complex c n => exact Or.inr (Or.inr (Or.inl ⟨c, n, rfl⟩))
  | primitive t => exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
  | _ => simp [QRType.kind] at h

/-! ### Comparison within each kind -/

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
  {J : QuaternionicStructure V} {J' : QuaternionicStructure V'}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {G' : Subgroup (V' ≃ₗᵢ[ℂ] V')}

/-- Two different types with isomorphic groups: `T` in rank one and `G₄` in rank two, or `I` in
rank one and `O₁` in rank two. -/
def QRType.IsExceptionalPair (τ τ' : QRType) : Prop :=
  (τ = .mono 1 (.tet true) ∧ τ' = .complex (.rankTwo 4) 2) ∨
    (τ = .mono 1 .ico ∧ τ' = .primitive (.four 0))

/-- Isomorphic cyclic groups have the same type. -/
theorem IsQRTypeOf.eq_of_kind_zero {m m' : ℕ} (hτ : (QRType.mono 1 (.cyc m 1)).Valid)
    (hτ' : (QRType.mono 1 (.cyc m' 1)).Valid) (h : IsQRTypeOf J G (.mono 1 (.cyc m 1)))
    (h' : IsQRTypeOf J' G' (.mono 1 (.cyc m' 1))) (φ : G ≃* G') : m = m' := by
  obtain ⟨W, H, hH, ⟨e⟩⟩ := h.exists_mulEquiv_cyc
  obtain ⟨W', H', hH', ⟨e'⟩⟩ := h'.exists_mulEquiv_cyc
  have hv : (STClass.cyclic m).Valid := QRType.valid_toCohen hτ
  have hv' : (STClass.cyclic m').Valid := QRType.valid_toCohen hτ'
  have h1 := stClass_eq_of_mulEquiv hv hv' hH hH'
    (e.symm.trans (φ.trans e'))
  exact STClass.cyclic.inj h1

/-- The parameters of a type `G(m, p, n)` are valid in the Shephard–Todd list. -/
theorem valid_monomial_of_mono {n m p : ℕ} (hn : 2 ≤ n) (hτ : (QRType.mono n (.cyc m p)).Valid) :
    (STClass.monomial m p n).Valid := by
  have hv := QRType.valid_toCohen hτ
  rw [QRType.toCohen_mono_cyc, ite_eq_right (by omega)] at hv
  exact hv

/-- A group of type `G(m, p, n)` is isomorphic to the unitary reflection group `G(m, p, n)`. -/
theorem IsQRTypeOf.exists_mulEquiv_monomial {n m p : ℕ} (hn : 2 ≤ n)
    (h : IsQRTypeOf J G (.mono n (.cyc m p))) :
    ∃ (W : Submodule ℂ V) (b : OrthonormalBasis (Fin n) ℂ W),
      Nonempty (G ≃* ComplexReflectionGroup.monomialGroup b m p) := by
  obtain ⟨W, H, hH, e⟩ := h.exists_mulEquiv_cyc
  rw [ite_eq_right (by omega)] at hH
  obtain ⟨b, rfl⟩ := hH
  exact ⟨W, b, e⟩

/-- Isomorphic groups of kind `1` have the same type. -/
theorem IsQRTypeOf.eq_of_kind_one {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G') (hk : τ.kind = 1)
    (hk' : τ'.kind = 1) : τ = τ' := by
  rcases QRType.of_kind_one hτ hk with ⟨n, m, p, hn, rfl⟩ | ⟨n, m, d, rfl⟩ | ⟨m, a, b, r, rfl⟩ <;>
    rcases QRType.of_kind_one hτ' hk' with
      ⟨n', m', p', hn', rfl⟩ | ⟨n', m', d', rfl⟩ | ⟨m', a', b', r', rfl⟩
  · obtain ⟨W, b, ⟨e⟩⟩ := h.exists_mulEquiv_monomial hn
    obtain ⟨W', b', ⟨e'⟩⟩ := h'.exists_mulEquiv_monomial hn'
    have h1 := stClass_eq_of_mulEquiv (valid_monomial_of_mono hn hτ)
      (valid_monomial_of_mono hn' hτ') ⟨b, rfl⟩ ⟨b', rfl⟩ (e.symm.trans (φ.trans e'))
    obtain ⟨rfl, rfl, rfl⟩ := STClass.monomial.inj h1
    rfl
  · obtain ⟨W, b, ⟨e⟩⟩ := h.exists_mulEquiv_monomial hn
    obtain ⟨e'⟩ := h'.nonempty_mulEquiv_ofPair hτ' trivial
    obtain ⟨h1, h2, h3, h4, h5⟩ := valid_monomial_of_mono hn hτ
    exact (not_mulEquiv_dic_monomialGroup hτ'.2.1 hτ'.1 (QRType.isFull_of_valid hτ') b h1 h2 h3 h4
      h5 (e'.trans (φ.symm.trans e))).elim
  · obtain ⟨W, b, ⟨e⟩⟩ := h.exists_mulEquiv_monomial hn
    obtain ⟨hA, ⟨e'⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    obtain ⟨h1, h2, h3, h4, h5⟩ := valid_monomial_of_mono hn hτ
    exact (not_mulEquiv_dicPairs_monomialGroup hτ'.1 hA hτ'.2 b h1 h2 h3 h4
      h5 (e'.trans (φ.symm.trans e))).elim
  · obtain ⟨W, b, ⟨e⟩⟩ := h'.exists_mulEquiv_monomial hn'
    obtain ⟨e'⟩ := h.nonempty_mulEquiv_ofPair hτ trivial
    obtain ⟨h1, h2, h3, h4, h5⟩ := valid_monomial_of_mono hn' hτ'
    exact (not_mulEquiv_dic_monomialGroup hτ.2.1 hτ.1 (QRType.isFull_of_valid hτ) b h1 h2 h3 h4
      h5 (e'.trans (φ.trans e))).elim
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ trivial
    obtain ⟨e'⟩ := h'.nonempty_mulEquiv_ofPair hτ' trivial
    obtain ⟨rfl, rfl, rfl⟩ := dic_params_eq_of_mulEquiv hτ.2.1 hτ'.2.1 hτ.1 hτ'.1
      (QRType.isFull_of_valid hτ) (QRType.isFull_of_valid hτ') (e.trans (φ.trans e'.symm))
    rfl
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ trivial
    obtain ⟨hA, ⟨e'⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    exact (not_mulEquiv_dic_dicPairs hτ'.1 hA hτ'.2 hτ.2.1 hτ.1 (QRType.isFull_of_valid hτ)
      (e.trans (φ.trans e'.symm))).elim
  · obtain ⟨W, b, ⟨e⟩⟩ := h'.exists_mulEquiv_monomial hn'
    obtain ⟨hA, ⟨e'⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    obtain ⟨h1, h2, h3, h4, h5⟩ := valid_monomial_of_mono hn' hτ'
    exact (not_mulEquiv_dicPairs_monomialGroup hτ.1 hA hτ.2 b h1 h2 h3 h4
      h5 (e'.trans (φ.trans e))).elim
  · obtain ⟨e⟩ := h'.nonempty_mulEquiv_ofPair hτ' trivial
    obtain ⟨hA, ⟨e'⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    exact (not_mulEquiv_dic_dicPairs hτ.1 hA hτ.2 hτ'.2.1 hτ'.1 (QRType.isFull_of_valid hτ')
      (e.trans (φ.symm.trans e'.symm))).elim
  · obtain ⟨hA, ⟨e⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    obtain ⟨hA', ⟨e'⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dicPairs_params_eq_of_mulEquiv hτ.1 hA hτ.2 hτ'.1 hτ'.2 hA'
      (e.trans (φ.trans e'.symm))
    rfl

/-- Isomorphic groups of kind `2` have the same type. -/
theorem IsQRTypeOf.eq_of_kind_two {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G') (hk : τ.kind = 2)
    (hk' : τ'.kind = 2) : τ = τ' := by
  rcases QRType.of_kind_two hk with ⟨n, κ, hκ, rfl⟩ | ⟨i, rfl⟩ | ⟨t, n, tw, rfl⟩ <;>
    rcases QRType.of_kind_two hk' with ⟨n', κ', hκ', rfl⟩ | ⟨i', rfl⟩ | ⟨t', n', tw', rfl⟩
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ hκ.nonCyc
    obtain ⟨e'⟩ := h'.nonempty_mulEquiv_ofPair hτ' hκ'.nonCyc
    obtain ⟨rfl, rfl⟩ := polyhedral_params_eq_of_mulEquiv hκ hκ' hτ.2.1 hτ'.2.1
      (QRType.isFull_of_valid hτ) (QRType.isFull_of_valid hτ') (e.trans (φ.trans e'.symm))
    rfl
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ hκ.nonCyc
    obtain ⟨hA, ⟨e'⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    exact (not_mulEquiv_polyhedral_sporadicPairs hκ hτ.2.1 (QRType.isFull_of_valid hτ)
      (e.trans (φ.trans e'.symm))).elim
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ hκ.nonCyc
    exact (IsCohenEOf.not_mulEquiv_polyhedral h'.2 hκ hτ.2.1 (QRType.isFull_of_valid hτ)
      (e.trans φ)).elim
  · obtain ⟨e⟩ := h'.nonempty_mulEquiv_ofPair hτ' hκ'.nonCyc
    obtain ⟨hA, ⟨e'⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    exact (not_mulEquiv_polyhedral_sporadicPairs hκ' hτ'.2.1 (QRType.isFull_of_valid hτ')
      (e.trans (φ.symm.trans e'.symm))).elim
  · obtain ⟨hA, ⟨e⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    obtain ⟨hA', ⟨e'⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    rw [sporadicPairs_eq_of_mulEquiv (e.trans (φ.trans e'.symm))]
  · obtain ⟨hA, ⟨e⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    exact (IsCohenEOf.not_mulEquiv_sporadicPairs h'.2 (e.trans φ)).elim
  · obtain ⟨e⟩ := h'.nonempty_mulEquiv_ofPair hτ' hκ'.nonCyc
    exact (IsCohenEOf.not_mulEquiv_polyhedral h.2 hκ' hτ'.2.1 (QRType.isFull_of_valid hτ')
      (e.trans φ.symm)).elim
  · obtain ⟨hA, ⟨e⟩⟩ := h'.nonempty_mulEquiv_ofPairs hτ' trivial
    exact (IsCohenEOf.not_mulEquiv_sporadicPairs h.2 (e.trans φ.symm)).elim
  · obtain ⟨rfl, rfl, rfl⟩ := IsCohenEOf.params_eq_of_mulEquiv h.2 h'.2 φ
    rfl

/-! ### The groups whose abelian normal subgroups are central -/

/-- The groups `T`, `O`, `I` of rank one have the orders `24`, `48`, `120`, and their elements
`x` with `x² = 1` are central. -/
theorem IsQRTypeOf.card_of_rank_one {κ : QPair} (hκ : κ.IsPolyhedral)
    (hτ : (QRType.mono 1 κ).Valid) (h : IsQRTypeOf J G (.mono 1 κ)) :
    ((κ = .tet true ∧ Nat.card G = 24) ∨ (κ = .oct true ∧ Nat.card G = 48) ∨
      (κ = .ico ∧ Nat.card G = 120)) ∧ ∀ x : G, x ^ 2 = 1 → x ∈ Subgroup.center G := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ hκ.nonCyc
  have hc := Nat.card_congr e.toEquiv
  rw [card_ofPair le_rfl hτ.1] at hc
  simp only [Nat.factorial_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hc
  have hf : κ.IsFull := QRType.isFull_of_valid hτ rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← hc]
    cases κ with
    | cyc => exact hκ.elim
    | dic => exact hκ.elim
    | tet b => obtain rfl : b = true := hf; exact Or.inl ⟨rfl, card_cohenT⟩
    | oct b => obtain rfl : b = true := hf; exact Or.inr (Or.inl ⟨rfl, card_cohenO⟩)
    | ico => exact Or.inr (Or.inr ⟨rfl, card_cohenI⟩)
  · have h1 := mem_center_of_sq_eq_one (x := e.symm x) (by rw [← map_pow, hx, map_one])
    rw [Subgroup.mem_center_iff] at h1 ⊢
    intro g
    exact e.symm.injective (by rw [map_mul, map_mul]; exact h1 _)

/-- The group `G(A)` for `A = {(x, α(x)) : x ∈ I}` has order `240`. -/
theorem IsQRTypeOf.card_of_pairs_three (h : IsQRTypeOf J G (.pairs 3)) : Nat.card G = 240 := by
  have hv : (QRType.pairs 3).Valid := trivial
  obtain ⟨hA, ⟨e⟩⟩ := h.nonempty_mulEquiv_ofPairs hv trivial
  exact (Nat.card_congr e.toEquiv).symm.trans (card_ofPairs_sporadicPairs 3)

/-- A primitive unitary reflection group which is isomorphic to one of the groups `T`, `O`, `I` of
rank one or to the group of order `240` is `G₄`, and the other group is `T`. -/
theorem eq_rankTwo_four_of_card {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {H : Subgroup (W ≃ₗᵢ[ℂ] W)} [Finite H] {c : STClass} (hv : c.Valid)
    (he : ¬ c.IsCyclicOrMonomial) (hH : IsOfClass H c) (hc : Nat.card (Subgroup.center H) ≤ 2)
    (h : Nat.card H = 240 ∨ ((Nat.card H = 24 ∨ Nat.card H = 48 ∨ Nat.card H = 120) ∧
      ∀ x : H, x ^ 2 = 1 → x ∈ Subgroup.center H)) : c = .rankTwo 4 ∧ Nat.card H = 24 := by
  obtain ⟨hprim, hd⟩ := isPrimitive_of_isOfClass hv hH he
  have hr : HasReflOfOrder H 2 → Nat.card H = 240 := fun hr => by
    rcases h with h | ⟨-, h⟩
    · exact h
    · obtain ⟨x, hx, hx'⟩ := hr.exists_involution_notMem_center
        (isIrreducible_of_isPrimitive_unitary hprim) hd
      exact absurd (h x hx) hx'
  have hn : Nat.card H = 240 ∨ Nat.card H = 24 ∨ Nat.card H = 48 ∨ Nat.card H = 120 := by
    tauto
  rcases exceptional_cases hv he hH hc with h1 | ⟨h1, h2⟩ | ⟨m, hm, h1, h2⟩ | ⟨h1, h2⟩ | h1
  · exact h1
  · have := hr h2; omega
  · have h3 := hr h2
    rw [h1] at h3
    by_cases h6 : 6 ≤ m
    · have := Nat.factorial_le h6
      rw [h3] at this
      exact absurd this (by decide)
    · obtain rfl : m = 5 := by omega
      exact absurd h3 (by decide)
  · have := hr h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    omega

/-- Of the thirteen groups primitive over `ℂ`, only `O₁` can have order `24`, `48`, `120` or `240`,
and its order is `120`. -/
theorem CohenPrimType.eq_four_zero_of_cardCond {t : CohenPrimType} {n : ℕ} (h : t.CardCond n)
    (hn : n = 240 ∨ n = 24 ∨ n = 48 ∨ n = 120) : t = .four 0 ∧ n = 120 := by
  rcases t with i | i | i | _ <;> (try fin_cases i) <;>
    simp [CohenPrimType.CardCond, rankTwoCard] at h ⊢ <;> omega

/-- If a binary polyhedral group of rank one is isomorphic to a primitive unitary reflection group
or to one of the thirteen groups primitive over `ℂ`, then the types form an exceptional pair. -/
theorem IsQRTypeOf.isExceptionalPair_of_rank_one {κ : QPair} (hκ : κ.IsPolyhedral) {τ' : QRType}
    (hτ : (QRType.mono 1 κ).Valid) (hτ' : τ'.Valid) (h : IsQRTypeOf J G (.mono 1 κ))
    (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G')
    (ht : (∃ c n, τ' = .complex c n) ∨ ∃ t, τ' = .primitive t) :
    QRType.IsExceptionalPair (.mono 1 κ) τ' := by
  obtain ⟨hcard, hinv⟩ := h.card_of_rank_one hκ hτ
  have hc : Nat.card G = Nat.card G' := Nat.card_congr φ.toEquiv
  rcases ht with ⟨c, n, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h'.exists_mulEquiv_complex
    have ψ := φ.trans e
    have hcH : Nat.card G = Nat.card H := Nat.card_congr ψ.toEquiv
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have hcen := h.card_center_le_two hτ hκ.nonCyc
    rw [Nat.card_congr (Subgroup.centerCongr ψ).toEquiv] at hcen
    obtain ⟨rfl, h24⟩ := eq_rankTwo_four_of_card hτ'.1 hτ'.2.1.not_isCyclicOrMonomial hH hcen
      (Or.inr ⟨by omega, fun x hx => by
        have h1 := hinv (ψ.symm x) (by rw [← map_pow, hx, map_one])
        rw [Subgroup.mem_center_iff] at h1 ⊢
        intro g
        exact ψ.symm.injective (by rw [map_mul, map_mul]; exact h1 _)⟩)
    have hn : n = 2 := hW.symm.trans hH.1
    subst hn
    rcases hcard with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · omega
    · omega
  · have h1 : t.CardCond (Nat.card G) := hc ▸ IsCohenPrimitiveOf.cardCond h'.2
    obtain ⟨rfl, h2⟩ := CohenPrimType.eq_four_zero_of_cardCond h1 (by omega)
    rcases hcard with ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨rfl, -⟩
    · omega
    · omega
    · exact Or.inr ⟨rfl, rfl⟩

/-- The group `G(A)` for `A = {(x, α(x)) : x ∈ I}` is isomorphic neither to a primitive unitary
reflection group nor to one of the thirteen groups primitive over `ℂ`. -/
theorem IsQRTypeOf.not_mulEquiv_pairs_three {τ' : QRType} (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G (.pairs 3)) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G')
    (ht : (∃ c n, τ' = .complex c n) ∨ ∃ t, τ' = .primitive t) : False := by
  have hcard := h.card_of_pairs_three
  have hc : Nat.card G = Nat.card G' := Nat.card_congr φ.toEquiv
  rcases ht with ⟨c, n, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h'.exists_mulEquiv_complex
    have ψ := φ.trans e
    have hcH : Nat.card G = Nat.card H := Nat.card_congr ψ.toEquiv
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have hv : (QRType.pairs 3).Valid := trivial
    have hcen := h.card_center_le_two hv trivial
    rw [Nat.card_congr (Subgroup.centerCongr ψ).toEquiv] at hcen
    obtain ⟨-, h24⟩ := eq_rankTwo_four_of_card hτ'.1 hτ'.2.1.not_isCyclicOrMonomial hH hcen
      (Or.inl (by omega))
    omega
  · have h1 : t.CardCond (Nat.card G) := hc ▸ IsCohenPrimitiveOf.cardCond h'.2
    obtain ⟨-, h2⟩ := CohenPrimType.eq_four_zero_of_cardCond h1 (by omega)
    omega

/-- Isomorphic groups have the same type if each of them is a primitive unitary reflection group or
one of the thirteen groups primitive over `ℂ`. -/
theorem IsQRTypeOf.eq_of_primitive_or_complex {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G')
    (ht : (∃ c n, τ = .complex c n) ∨ ∃ t, τ = .primitive t)
    (ht' : (∃ c n, τ' = .complex c n) ∨ ∃ t, τ' = .primitive t) : τ = τ' := by
  rcases ht with ⟨c, n, rfl⟩ | ⟨t, rfl⟩ <;> rcases ht' with ⟨c', n', rfl⟩ | ⟨t', rfl⟩
  · obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h.exists_mulEquiv_complex
    obtain ⟨W', H', hH', hW', ⟨e'⟩⟩ := h'.exists_mulEquiv_complex
    have ψ := e.symm.trans (φ.trans e')
    obtain rfl := stClass_eq_of_mulEquiv hτ.1 hτ'.1 hH hH' ψ
    have := ComplexReflectionGroup.finrank_eq_of_mulEquiv hH hH' ψ
    rw [← hW, ← hW', this]
  · obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h.exists_mulEquiv_complex
    exact (IsCohenPrimitiveOf.not_mulEquiv_of_isOfClass h'.2 hτ.1
      hτ.2.1.not_isCyclicOrMonomial hH (h'.card_center_le_two hτ' trivial) (φ.symm.trans e)).elim
  · obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h'.exists_mulEquiv_complex
    exact (IsCohenPrimitiveOf.not_mulEquiv_of_isOfClass h.2 hτ'.1
      hτ'.2.1.not_isCyclicOrMonomial hH (h.card_center_le_two hτ trivial) (φ.trans e)).elim
  · rw [IsCohenPrimitiveOf.eq_of_mulEquiv h.2 h'.2 φ]

/-- Isomorphic groups of kind `3` have the same type or form an exceptional pair. -/
theorem IsQRTypeOf.eq_of_kind_three {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G') (hk : τ.kind = 3)
    (hk' : τ'.kind = 3) : τ = τ' ∨ τ.IsExceptionalPair τ' ∨ τ'.IsExceptionalPair τ := by
  rcases QRType.of_kind_three hk with ⟨κ, hκ, rfl⟩ | rfl | ht <;>
    rcases QRType.of_kind_three hk' with ⟨κ', hκ', rfl⟩ | rfl | ht'
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_ofPair hτ hκ.nonCyc
    obtain ⟨e'⟩ := h'.nonempty_mulEquiv_ofPair hτ' hκ'.nonCyc
    obtain ⟨-, rfl⟩ := polyhedral_params_eq_of_mulEquiv hκ hκ' hτ.2.1 hτ'.2.1
      (QRType.isFull_of_valid hτ) (QRType.isFull_of_valid hτ') (e.trans (φ.trans e'.symm))
    exact Or.inl rfl
  · have h1 := (h.card_of_rank_one hκ hτ).1
    have h2 := h'.card_of_pairs_three
    have hc : Nat.card G = Nat.card G' := Nat.card_congr φ.toEquiv
    omega
  · exact Or.inr (Or.inl (h.isExceptionalPair_of_rank_one hκ hτ hτ' h' φ ht'))
  · have h1 := (h'.card_of_rank_one hκ' hτ').1
    have h2 := h.card_of_pairs_three
    have hc : Nat.card G = Nat.card G' := Nat.card_congr φ.toEquiv
    omega
  · exact Or.inl rfl
  · exact (h.not_mulEquiv_pairs_three hτ' h' φ ht').elim
  · exact Or.inr (Or.inr (h'.isExceptionalPair_of_rank_one hκ' hτ' hτ h φ.symm ht))
  · exact (h'.not_mulEquiv_pairs_three hτ h φ.symm ht).elim
  · exact Or.inl (h.eq_of_primitive_or_complex hτ hτ' h' φ ht ht')

/-- **Isomorphic irreducible symplectic reflection groups have the same type, with two
exceptions.** -/
theorem IsQRTypeOf.eq_or_isExceptionalPair_of_mulEquiv {τ τ' : QRType} (hτ : τ.Valid)
    (hτ' : τ'.Valid) (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G') :
    τ = τ' ∨ τ.IsExceptionalPair τ' ∨ τ'.IsExceptionalPair τ := by
  have hk := h.kind_eq_of_mulEquiv hτ hτ' h' φ
  obtain h0 | h1 | h2 | h3 : τ.kind = 0 ∨ τ.kind = 1 ∨ τ.kind = 2 ∨ τ.kind = 3 := by
    generalize τ.kind = i; fin_cases i <;> simp
  · obtain ⟨m, rfl⟩ := QRType.of_kind_zero hτ h0
    obtain ⟨m', rfl⟩ := QRType.of_kind_zero hτ' (hk ▸ h0)
    rw [h.eq_of_kind_zero hτ hτ' h' φ]
    exact Or.inl rfl
  · exact Or.inl (h.eq_of_kind_one hτ hτ' h' φ h1 (hk ▸ h1))
  · exact Or.inl (h.eq_of_kind_two hτ hτ' h' φ h2 (hk ▸ h2))
  · exact h.eq_of_kind_three hτ hτ' h' φ h3 (hk ▸ h3)

end SymplecticReflectionGroup
