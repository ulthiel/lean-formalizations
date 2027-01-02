/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CohenEFamilies
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.PolyhedralFamilies
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.FamilyModels
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.PrimitiveFamilies

/-!
# Types and abelian normal subgroups

We divide the types of irreducible symplectic reflection groups into four kinds, by properties of
the abstract group: it is commutative; it is not commutative and has a self-centralizing abelian
normal subgroup; it has no such subgroup, but a non-central abelian normal one; it is not
commutative and all its abelian normal subgroups are central (`Subgroup.HasAbelianNormalKind`). The
type determines the kind (`SymplecticReflectionGroup.IsQRTypeOf.hasAbelianNormalKind`), so
isomorphic groups have types of the same kind
(`SymplecticReflectionGroup.IsQRTypeOf.kind_eq_of_mulEquiv`).

The proofs are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup QuaternionicStructure

/-! ### Four kinds of groups -/

/-- Four kinds of groups, distinguished by their abelian normal subgroups:
* `0`: the group is abelian;
* `1`: it is not abelian and has a self-centralizing abelian normal subgroup;
* `2`: it has a non-central abelian normal subgroup, but no self-centralizing one;
* `3`: it is not abelian, and all its abelian normal subgroups are central. -/
def Subgroup.HasAbelianNormalKind (Γ : Type*) [Group Γ] : Fin 4 → Prop
  | 0 => ∀ x y : Γ, Commute x y
  | 1 => (¬ ∀ x y : Γ, Commute x y) ∧ ∃ B : Subgroup Γ, B.IsSelfCentralizing
  | 2 => (∃ N : Subgroup Γ, N.IsAbelianNormal ∧ ¬ N ≤ Subgroup.center Γ) ∧
      ∀ B : Subgroup Γ, ¬ B.IsSelfCentralizing
  | 3 => (¬ ∀ x y : Γ, Commute x y) ∧
      ∀ N : Subgroup Γ, N.IsAbelianNormal → N ≤ Subgroup.center Γ

namespace Subgroup

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- Isomorphic groups have the same kind. -/
theorem HasAbelianNormalKind.of_mulEquiv {i : Fin 4} (h : HasAbelianNormalKind Γ i)
    (e : Γ ≃* Δ) : HasAbelianNormalKind Δ i := by
  have hc : (∀ x y : Δ, Commute x y) → ∀ x y : Γ, Commute x y := fun h x y =>
    e.injective (by rw [map_mul, map_mul]; exact h _ _)
  have hcen : ∀ N : Subgroup Γ, N.map e.toMonoidHom ≤ center Δ ↔ N ≤ center Γ := fun N => by
    constructor
    · intro h1 x hx
      rw [mem_center_iff]
      intro g
      have h2 := mem_center_iff.mp (h1 ⟨x, hx, rfl⟩) (e g)
      exact e.injective (by rw [map_mul, map_mul]; exact h2)
    · rintro h1 _ ⟨x, hx, rfl⟩
      rw [mem_center_iff]
      intro g
      have h2 := mem_center_iff.mp (h1 hx) (e.symm g)
      have h3 := congrArg e h2
      rw [map_mul, map_mul, e.apply_symm_apply] at h3
      exact h3
  match i, h with
  | 0, h => exact fun x y => e.symm.injective (by rw [map_mul, map_mul]; exact h _ _)
  | 1, ⟨h1, B, hB⟩ => exact ⟨fun h => h1 (hc h), _, hB.map_mulEquiv e⟩
  | 2, ⟨⟨N, hN, hN'⟩, h2⟩ =>
    exact ⟨⟨_, hN.map_mulEquiv e, fun h => hN' ((hcen N).mp h)⟩,
      fun B hB => h2 _ (hB.map_mulEquiv e.symm)⟩
  | 3, ⟨h1, h2⟩ =>
    refine ⟨fun h => h1 (hc h), fun N hN x hx => ?_⟩
    have h3 := h2 _ (hN.map_mulEquiv e.symm) ⟨x, hx, rfl⟩
    rw [mem_center_iff] at h3 ⊢
    intro g
    have h4 := h3 (e.symm g)
    exact e.symm.injective (by rw [map_mul, map_mul]; exact h4)

/-- A group has at most one kind. -/
theorem HasAbelianNormalKind.eq {i j : Fin 4} (hi : HasAbelianNormalKind Γ i)
    (hj : HasAbelianNormalKind Γ j) : i = j := by
  have h02 : (∀ x y : Γ, Commute x y) →
      ¬ ∃ N : Subgroup Γ, N.IsAbelianNormal ∧ ¬ N ≤ Subgroup.center Γ := fun h ⟨N, _, hN⟩ =>
    hN fun x _ => mem_center_iff.mpr fun g => h g x
  have h13 : (∃ B : Subgroup Γ, B.IsSelfCentralizing) → ¬ HasAbelianNormalKind Γ 3 :=
    fun ⟨B, hB⟩ h => hB.not_le_center h.1 (h.2 B hB.1)
  match i, j, hi, hj with
  | 0, 0, _, _ => rfl
  | 0, 1, h, h' => exact absurd h h'.1
  | 0, 2, h, h' => exact absurd h'.1 (h02 h)
  | 0, 3, h, h' => exact absurd h h'.1
  | 1, 0, h', h => exact absurd h h'.1
  | 1, 1, _, _ => rfl
  | 1, 2, ⟨_, B, hB⟩, h' => exact absurd hB (h'.2 B)
  | 1, 3, h, h' => exact absurd h' (h13 h.2)
  | 2, 0, h', h => exact absurd h'.1 (h02 h)
  | 2, 1, h', ⟨_, B, hB⟩ => exact absurd hB (h'.2 B)
  | 2, 2, _, _ => rfl
  | 2, 3, ⟨⟨N, hN, hN'⟩, _⟩, h => exact absurd (h.2 N hN) hN'
  | 3, 0, h', h => exact absurd h h'.1
  | 3, 1, h', h => exact absurd h' (h13 h.2)
  | 3, 2, h, ⟨⟨N, hN, hN'⟩, _⟩ => exact absurd (h.2 N hN) hN'
  | 3, 3, _, _ => rfl

end Subgroup

namespace SymplecticReflectionGroup

open MonomialMatrix Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- An irreducible group in dimension at least two is not abelian. -/
theorem not_commute_of_isIrreducible (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 2 ≤ finrank ℂ V) : ¬ ∀ x y : G, Commute x y := by
  intro hab
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : V)
  rcases hirr (ℂ ∙ v) (by
    rintro _ ⟨g, hg, rfl⟩
    have hc : (⟨g, hg⟩ : G) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun x => hab x _
    rw [center_eq_scalars hirr, Subgroup.mem_subgroupOf] at hc
    obtain ⟨c, hc⟩ := hc
    have hc' : ∀ v, g v = c • v := hc
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
    change g v ∈ _
    rw [hc']
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) with h | h
  · exact hv (Submodule.span_singleton_eq_bot.mp h)
  · have h1 := finrank_span_singleton (K := ℂ) hv
    rw [h, finrank_top] at h1
    omega

/-- The groups of the types that are not complex are not abelian. -/
theorem IsQRTypeOf.not_commute {τ : QRType} (hτ : τ.Valid) (hp : τ.IsProper)
    (h : IsQRTypeOf J G τ) : ¬ ∀ x y : G, Commute x y :=
  not_commute_of_isIrreducible (h.isIrreducible hτ hp) (by
    have := QRType.one_le_rank hτ; have := h.1; omega)

/-- The group of a type `G_n(C_m, C_{m/p})` is isomorphic to a cyclic group or to `G(m, p, n)`. -/
theorem IsQRTypeOf.exists_mulEquiv_cyc {n m p : ℕ} (h : IsQRTypeOf J G (.mono n (.cyc m p))) :
    ∃ (W : Submodule ℂ V) (H : Subgroup (W ≃ₗᵢ[ℂ] W)),
      IsOfClass H (if n = 1 then .cyclic m else .monomial m p n) ∧ Nonempty (G ≃* H) := by
  obtain ⟨hdim, h⟩ := h
  rw [QRType.toCohen_mono_cyc] at h
  split_ifs at h ⊢ with h1 <;>
  · obtain ⟨hG, -, hc⟩ := h
    obtain ⟨W, H, -, hH, e⟩ := hc.exists_mulEquiv hG.2.1
    exact ⟨W, H, hH, e⟩

/-- The group of an exceptional class `c` is isomorphic to a unitary reflection group of class
`c` in dimension `n`. -/
theorem IsQRTypeOf.exists_mulEquiv_complex {c : STClass} {n : ℕ}
    (h : IsQRTypeOf J G (.complex c n)) :
    ∃ (W : Submodule ℂ V) (H : Subgroup (W ≃ₗᵢ[ℂ] W)),
      IsOfClass H c ∧ finrank ℂ W = n ∧ Nonempty (G ≃* H) := by
  obtain ⟨hdim, hG, -, hc⟩ := h
  obtain ⟨W, H, hW, hH, e⟩ := hc.exists_mulEquiv hG.2.1
  have hdim : finrank ℂ V = 2 * n := hdim
  exact ⟨W, H, hH, by omega, e⟩

/-- The number of the kind (`Subgroup.HasAbelianNormalKind`) of the groups of a type. -/
def QRType.kind : QRType → Fin 4
  | .mono n (.cyc _ _) => if n = 1 then 0 else 1
  | .mono _ (.dic _ _) => 1
  | .mono n _ => if n = 1 then 3 else 2
  | .dic .. => 1
  | .pairs i => if i = 3 then 3 else 2
  | .groupE .. => 2
  | .complex _ _ => 3
  | .primitive _ => 3

theorem QRType.kind_mono_polyhedral {n : ℕ} {κ : QPair} (hκ : κ.IsPolyhedral) :
    (QRType.mono n κ).kind = if n = 1 then 3 else 2 := by
  cases κ with
  | cyc => exact hκ.elim
  | dic => exact hκ.elim
  | _ => rfl

theorem _root_.ComplexReflectionGroup.STClass.IsExceptional.not_isCyclicOrMonomial {c : STClass}
    (h : c.IsExceptional) : ¬ c.IsCyclicOrMonomial := by
  cases c <;> simp_all [STClass.IsExceptional, STClass.IsCyclicOrMonomial]

theorem QRType.isFull_of_valid {n : ℕ} {κ : QPair} (hτ : (QRType.mono n κ).Valid) :
    n = 1 → κ.IsFull := hτ.2.2.1

/-- The groups of a type have the kind of the type. -/
theorem IsQRTypeOf.hasAbelianNormalKind {τ : QRType} (hτ : τ.Valid) (h : IsQRTypeOf J G τ) :
    HasAbelianNormalKind G τ.kind := by
  cases τ with
  | mono n κ =>
    by_cases hp : κ.IsPolyhedral
    · have hnc := h.not_commute hτ (hp.nonCyc)
      obtain ⟨φ⟩ := h.nonempty_mulEquiv_ofPair hτ hp.nonCyc
      obtain ⟨B, hB, -, -, h2, h1⟩ := exists_isLargestAbelianNormal_polyhedral hp hτ.2.1
        (QRType.isFull_of_valid hτ)
      rw [QRType.kind_mono_polyhedral hp]
      split_ifs with hn
      · refine HasAbelianNormalKind.of_mulEquiv (i := 3) ⟨fun hc => hnc fun x y => ?_,
          fun N hN => (hB.2 N hN).trans (h1 hn)⟩ φ
        exact φ.symm.injective (by rw [map_mul, map_mul]; exact hc _ _)
      · exact HasAbelianNormalKind.of_mulEquiv (i := 2)
          ⟨⟨B, hB.1, h2 (by have := hτ.2.1; omega)⟩,
            not_isSelfCentralizing_polyhedral hp hτ.2.1 (QRType.isFull_of_valid hτ)⟩ φ
    · cases κ with
      | cyc m p =>
        obtain ⟨W, H, hH, ⟨e⟩⟩ := h.exists_mulEquiv_cyc
        have hv := QRType.valid_toCohen hτ
        rw [QRType.toCohen_mono_cyc] at hv
        change HasAbelianNormalKind G (if n = 1 then 0 else 1)
        split_ifs at hH hv ⊢ with hn
        · obtain ⟨b, rfl⟩ := hH
          exact HasAbelianNormalKind.of_mulEquiv (i := 0)
            (commute_of_card_eq_one b (Fintype.card_fin 1)) e.symm
        · obtain ⟨b, rfl⟩ := hH
          obtain ⟨hm, hpm, hn, h222, h442⟩ : (STClass.monomial m p n).Valid := hv
          obtain ⟨c, ⟨B, hB, -⟩, -⟩ := hasSCData_monomialGroup b hm hpm (by simpa using hn)
            (by simpa using h222) (by simpa using h442)
          exact HasAbelianNormalKind.of_mulEquiv (i := 1) ⟨fun hc =>
            not_abelianNormalLeCenter_monomialGroup b hm hpm (by simpa using hn)
              (by simpa using h222) (abelianNormalLeCenter_of_commute hc), B, hB⟩ e.symm
      | dic m d =>
        obtain ⟨φ⟩ := h.nonempty_mulEquiv_ofPair hτ trivial
        obtain ⟨c, -, ⟨B, hB, -⟩, -⟩ := hasSCData_dic hτ.2.1 hτ.1 (QRType.isFull_of_valid hτ)
        exact ⟨h.not_commute hτ trivial, _, hB.map_mulEquiv φ⟩
      | _ => exact absurd trivial hp
  | dic m a b r =>
    obtain ⟨hA, ⟨φ⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    obtain ⟨c, -, ⟨B, hB, -⟩, -⟩ := hasSCData_dicPairs hτ.1 hA hτ.2
    exact ⟨h.not_commute hτ trivial, _, hB.map_mulEquiv φ⟩
  | pairs i =>
    obtain ⟨hA, ⟨φ⟩⟩ := h.nonempty_mulEquiv_ofPairs hτ trivial
    have hnc := h.not_commute hτ trivial
    change HasAbelianNormalKind G (if i = 3 then 3 else 2)
    split_ifs with hi
    · subst hi
      refine HasAbelianNormalKind.of_mulEquiv (i := 3) ⟨fun hc => hnc fun x y => ?_,
        fun N hN => le_center_of_isAbelianNormal_galPairs hN⟩ φ
      exact φ.symm.injective (by rw [map_mul, map_mul]; exact hc _ _)
    · have := finite_sporadicProj i
      obtain ⟨N, hN, -, hN'⟩ := exists_isAbelianNormal_not_le_center_ofPairs (hA := hA)
        (neg_one_mem_sporadicPairs hi)
      exact HasAbelianNormalKind.of_mulEquiv (i := 2) ⟨⟨N, hN, hN'⟩,
        fun B => not_isSelfCentralizing_ofPairs (map_fst_sporadicPairs i)
          (sporadicProj_not_sq_comm i) B⟩ φ
  | groupE t n tw =>
    have h : IsCohenEOf J G t n tw := h.2
    exact ⟨h.exists_isAbelianNormal_not_le_center, h.not_isSelfCentralizing⟩
  | complex c n =>
    obtain ⟨W, H, hH, -, ⟨e⟩⟩ := h.exists_mulEquiv_complex
    obtain ⟨h1, h2⟩ := isPrimitive_of_isOfClass hτ.1 hH hτ.2.1.not_isCyclicOrMonomial
    exact HasAbelianNormalKind.of_mulEquiv (i := 3)
      ⟨UnitaryGroup.not_commute_of_isPrimitive h1 h2,
        fun N hN => UnitaryGroup.le_center_of_isPrimitive h1 hN⟩ e.symm
  | primitive t =>
    exact ⟨h.not_commute hτ trivial, fun N hN =>
      UnitaryGroup.le_center_of_isPrimitive (isPrimitive_of_isCohenPrimitiveOf h.2).2 hN⟩

/-- Isomorphic groups have types of the same kind. -/
theorem IsQRTypeOf.kind_eq_of_mulEquiv {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] {J' : QuaternionicStructure V'}
    {G' : Subgroup (V' ≃ₗᵢ[ℂ] V')} {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (φ : G ≃* G') : τ.kind = τ'.kind :=
  ((h.hasAbelianNormalKind hτ).of_mulEquiv φ).eq (h'.hasAbelianNormalKind hτ')

end SymplecticReflectionGroup
