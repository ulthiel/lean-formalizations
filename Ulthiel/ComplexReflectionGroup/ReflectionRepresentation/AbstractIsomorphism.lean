/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.MonomialAbelianNormal
public import Ulthiel.ComplexReflectionGroup.Classification.ShephardTodd

/-!
# Abstract isomorphisms between irreducible reflection groups

Two irreducible finite unitary reflection groups of the same type are conjugate, hence
isomorphic. We prove a part of the converse: if two irreducible finite unitary reflection groups,
possibly in different spaces, are isomorphic as abstract groups and one of them is cyclic or
imprimitive, then they have the same type
(`ComplexReflectionGroup.stClass_eq_of_mulEquiv_of_isCyclicOrMonomial`). In particular, two such
groups in the same space are isomorphic if and only if they are conjugate
(`ComplexReflectionGroup.nonempty_mulEquiv_iff_conj_of_isCyclicOrMonomial`). The full statement,
for all types, is [Thi14, Theorem 15.54] (`ComplexReflectionGroup.stClass_eq_of_mulEquiv`).

The proof compares abelian normal subgroups.

* In a primitive group every abelian normal subgroup is central
  (`UnitaryGroup.le_center_of_isPrimitive`), and a primitive group in dimension at least two is
  not abelian. The diagonal subgroup of `G(m, p, n)`, `n ≥ 2`, is an abelian normal subgroup
  which is not central. Cyclic groups are abelian.
* For `G(m, p, n)` and `G(m', p', n')`, apart from five exceptional parameters with pairwise
  distinct group orders, the diagonal subgroup `A` contains every abelian normal subgroup
  (`ComplexReflectionGroup.le_diagonalPart_of_isAbelianNormal`). Since `A` is its own
  centralizer, an isomorphism maps `A` onto `A'`. Then `m = exp(A)`, `n! = |G| / |A|` and
  `p = mⁿ / |A|` determine the parameters.

[Thi14, Lemma 15.28] takes the second step from [GM06, §1.13], where it is stated without
proof. The argument here is our own.

## References

* [GM06] M. Geck, G. Malle, *Reflection groups*, in: Handbook of Algebra, Vol. 4, Elsevier,
  2006, 337–383.
* [Thi14] U. Thiel, *On restricted rational Cherednik algebras*, PhD thesis, TU Kaiserslautern,
  2014.
-/

@[expose] public section

open Module End

namespace ComplexReflectionGroup

/-! ### Abstract invariants -/

section Abstract

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- Every abelian normal subgroup of `Γ` is central. -/
def AbelianNormalLeCenter (Γ : Type*) [Group Γ] : Prop :=
  ∀ N : Subgroup Γ, N.IsAbelianNormal → N ≤ Subgroup.center Γ

theorem AbelianNormalLeCenter.of_mulEquiv (h : AbelianNormalLeCenter Γ) (e : Γ ≃* Δ) :
    AbelianNormalLeCenter Δ := by
  intro N hN y hy
  have hx : e.symm y ∈ N.comap e.toMonoidHom := by simpa using hy
  have hc := Subgroup.mem_center_iff.mp (h _ (hN.comap_mulEquiv e) hx)
  rw [Subgroup.mem_center_iff]
  intro g
  have := congrArg e (hc (e.symm g))
  simpa using this

theorem abelianNormalLeCenter_of_commute (h : ∀ x y : Γ, Commute x y) :
    AbelianNormalLeCenter Γ :=
  fun _ _ x _ => Subgroup.mem_center_iff.mpr fun g => h g x

theorem commute_of_mulEquiv (h : ∀ x y : Γ, Commute x y) (e : Γ ≃* Δ) (x y : Δ) :
    Commute x y := by
  have := (h (e.symm x) (e.symm y)).map e
  simpa using this

end Abstract

/-! ### Groups `G(m, p, n)` with different parameters -/

section Monomial

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The diagonal subgroup of `G(m, p, n)`, `n ≥ 2`, is an abelian normal subgroup which is not
central. -/
theorem not_abelianNormalLeCenter_monomialGroup (b : OrthonormalBasis ι ℂ V) {m p : ℕ}
    (hm : 2 ≤ m) (hpm : p ∣ m) (hn : 2 ≤ Fintype.card ι)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2)) :
    ¬ AbelianNormalLeCenter (monomialGroup b m p) := fun h =>
  not_diagonalPart_le_center b hm hpm hn h222 (h _ (isAbelianNormal_diagonalPart b))

/-- If `G(m', p', n')` is not exceptional, an isomorphism `G(m, p, n) ≃ G(m', p', n')` maps the
diagonal subgroup onto the diagonal subgroup. -/
theorem map_diagonalPart_eq (b : OrthonormalBasis ι ℂ V) (b' : OrthonormalBasis κ ℂ W)
    {m p m' p' : ℕ} (hm : 2 ≤ m) (hpm : p ∣ m) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2))
    (hm' : 2 ≤ m') (hpm' : p' ∣ m') (hn' : 2 ≤ Fintype.card κ)
    (h222' : ¬ (Fintype.card κ = 2 ∧ m' = 2 ∧ p' = 2))
    (h442' : ¬ (Fintype.card κ = 2 ∧ m' = 4 ∧ p' = 4))
    (hE' : ¬ IsExceptionalMonomial m' p' (Fintype.card κ))
    (e : monomialGroup b m p ≃* monomialGroup b' m' p') :
    (diagonalPart b m p).map (e : monomialGroup b m p →* monomialGroup b' m' p') =
      diagonalPart b' m' p' := by
  set A := diagonalPart b m p
  set A' := diagonalPart b' m' p'
  have hL : (A'.comap e.toMonoidHom).IsAbelianNormal :=
    (isAbelianNormal_diagonalPart b').comap_mulEquiv e
  have hAL : A ≤ A'.comap e.toMonoidHom := fun a ha =>
    le_diagonalPart_of_isAbelianNormal b' hm' hpm' hn' h222' h442' hE'
      ((isAbelianNormal_diagonalPart b).map_mulEquiv e) ⟨a, ha, rfl⟩
  have hLA : A'.comap e.toMonoidHom ≤ A := fun g hg =>
    mem_diagonalPart_of_commute b hm hpm h222 fun d hd => hL.2 g hg d (hAL hd)
  have : A'.comap e.toMonoidHom = A := le_antisymm hLA hAL
  rw [← this]
  exact Subgroup.map_comap_eq_self_of_surjective e.surjective A'

theorem div_pos_of_dvd {m p n : ℕ} (hm : 0 < m) (hpm : p ∣ m) (hn : 0 < n) : 0 < m ^ n / p :=
  Nat.div_pos (Nat.le_of_dvd (pow_pos hm n) (hpm.trans (dvd_pow_self m hn.ne')))
    (Nat.pos_of_dvd_of_pos hpm hm)

/-- If `G(m', p', n')` is not exceptional and `G(m, p, n) ≃ G(m', p', n')`, then the parameters
agree. -/
theorem params_eq_of_mulEquiv (b : OrthonormalBasis ι ℂ V) (b' : OrthonormalBasis κ ℂ W)
    {m p m' p' : ℕ} (hm : 2 ≤ m) (hpm : p ∣ m) (hn : 2 ≤ Fintype.card ι)
    (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2))
    (hm' : 2 ≤ m') (hpm' : p' ∣ m') (hn' : 2 ≤ Fintype.card κ)
    (h222' : ¬ (Fintype.card κ = 2 ∧ m' = 2 ∧ p' = 2))
    (h442' : ¬ (Fintype.card κ = 2 ∧ m' = 4 ∧ p' = 4))
    (hE' : ¬ IsExceptionalMonomial m' p' (Fintype.card κ))
    (e : monomialGroup b m p ≃* monomialGroup b' m' p') :
    m = m' ∧ p = p' ∧ Fintype.card ι = Fintype.card κ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hmap := map_diagonalPart_eq b b' hm hpm h222 hm' hpm' hn' h222' h442' hE' e
  let eA : diagonalPart b m p ≃* diagonalPart b' m' p' :=
    (e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  obtain ⟨i', j', hij'⟩ := Fintype.one_lt_card_iff.mp hn'
  have hmm : m = m' := by
    have h1 := exponent_diagonalPart b (m := m) (p := p) (by omega) hij
    have h2 := exponent_diagonalPart b' (m := m') (p := p') (by omega) hij'
    rw [← h1, ← h2, Monoid.exponent_eq_of_mulEquiv eA]
  subst hmm
  have hA := Nat.card_congr eA.toEquiv
  have hG := Nat.card_congr e.toEquiv
  rw [card_diagonalPart b (by omega) hpm, card_diagonalPart b' (by omega) hpm'] at hA
  rw [card_monomialGroup b (by omega) hpm, card_monomialGroup b' (by omega) hpm', hA] at hG
  have hfact := Nat.eq_of_mul_eq_mul_right (div_pos_of_dvd (by omega) hpm' (by omega)) hG
  have hnn : Fintype.card ι = Fintype.card κ := (Nat.factorial_inj (by omega)).mp hfact
  refine ⟨rfl, ?_, hnn⟩
  rw [hnn] at hA
  have hdvd : ∀ {q}, q ∣ m → q ∣ m ^ Fintype.card κ := fun hq =>
    hq.trans (dvd_pow_self m (by omega))
  rw [← Nat.div_div_self (hdvd hpm) (pow_pos (by omega) _).ne', hA,
    Nat.div_div_self (hdvd hpm') (pow_pos (by omega) _).ne']

/-- The exceptional groups have pairwise distinct orders. -/
theorem params_eq_of_isExceptionalMonomial {m p n m' p' n' : ℕ}
    (h : IsExceptionalMonomial m p n) (h' : IsExceptionalMonomial m' p' n')
    (hcard : n.factorial * (m ^ n / p) = n'.factorial * (m' ^ n' / p')) :
    m = m' ∧ p = p' ∧ n = n' := by
  unfold IsExceptionalMonomial at h h'
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  simp_all [Nat.factorial]

/-- **Groups `G(m, p, n)` with different parameters are not isomorphic.** If `G(m, p, n)` and
`G(m', p', n')`, with parameters of the list, are isomorphic as abstract groups, then
`(m, p, n) = (m', p', n')`. -/
theorem monomial_params_eq_of_mulEquiv (b : OrthonormalBasis ι ℂ V)
    (b' : OrthonormalBasis κ ℂ W) {m p m' p' : ℕ} (hm : 2 ≤ m) (hpm : p ∣ m)
    (hn : 2 ≤ Fintype.card ι) (h222 : ¬ (Fintype.card ι = 2 ∧ m = 2 ∧ p = 2))
    (h442 : ¬ (Fintype.card ι = 2 ∧ m = 4 ∧ p = 4))
    (hm' : 2 ≤ m') (hpm' : p' ∣ m') (hn' : 2 ≤ Fintype.card κ)
    (h222' : ¬ (Fintype.card κ = 2 ∧ m' = 2 ∧ p' = 2))
    (h442' : ¬ (Fintype.card κ = 2 ∧ m' = 4 ∧ p' = 4))
    (e : monomialGroup b m p ≃* monomialGroup b' m' p') :
    m = m' ∧ p = p' ∧ Fintype.card ι = Fintype.card κ := by
  by_cases hE' : IsExceptionalMonomial m' p' (Fintype.card κ)
  · by_cases hE : IsExceptionalMonomial m p (Fintype.card ι)
    · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
      have hG := Nat.card_congr e.toEquiv
      rw [card_monomialGroup b (by omega) hpm, card_monomialGroup b' (by omega) hpm'] at hG
      exact params_eq_of_isExceptionalMonomial hE hE' hG
    · obtain ⟨h1, h2, h3⟩ :=
        params_eq_of_mulEquiv b' b hm' hpm' hn' h222' hm hpm hn h222 h442 hE e.symm
      exact ⟨h1.symm, h2.symm, h3.symm⟩
  · exact params_eq_of_mulEquiv b b' hm hpm hn h222 hm' hpm' hn' h222' h442' hE' e

end Monomial

/-! ### Irreducible reflection groups -/

/-- The classes of cyclic groups and of the groups `G(m, p, n)`. -/
def STClass.IsCyclicOrMonomial : STClass → Prop
  | .cyclic _ => True
  | .monomial _ _ _ => True
  | _ => False

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The groups of the classes `G_k` and of the primitive classes in rank at least three are
primitive, in dimension at least two. -/
theorem isPrimitive_of_isOfClass {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {c : STClass} (hc : c.Valid)
    (hG : IsOfClass G c) (himp : ¬ c.IsCyclicOrMonomial) :
    IsPrimitive (UnitaryGroup.linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ∧ 2 ≤ finrank ℂ V := by
  cases c with
  | cyclic m => exact absurd trivial himp
  | monomial m p n => exact absurd trivial himp
  | rankTwo k =>
    obtain ⟨hd, e₁, e₂, he₁, he₂, h₁₂, rfl⟩ := hG
    exact ⟨(stGroup_spec hd he₁ he₂ h₁₂ hc.1 hc.2).2.1, hd.ge⟩
  | prim t =>
    exact ⟨isPrimitive_of_isPrimGroup hG.1 hG.2,
      (three_le_finrank_of_isPrimGroup hG.1 hG.2).trans' (by norm_num)⟩

theorem stClass_eq_of_mulEquiv_aux {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid) (hG : IsOfClass G c) (hH : IsOfClass H c')
    (e : G ≃* H) (himp : c.IsCyclicOrMonomial) : c = c' := by
  -- A group of a class which is not cyclic or monomial is primitive, so it is not abelian and
  -- its abelian normal subgroups are central.
  have hprim : ¬ c'.IsCyclicOrMonomial →
      AbelianNormalLeCenter H ∧ ¬ ∀ x y : H, Commute x y := fun h' => by
    obtain ⟨hHp, hd⟩ := isPrimitive_of_isOfClass hc' hH h'
    exact ⟨fun N hN => UnitaryGroup.le_center_of_isPrimitive hHp hN,
      UnitaryGroup.not_commute_of_isPrimitive hHp hd⟩
  cases c with
  | cyclic m =>
    obtain ⟨b, rfl⟩ := hG
    have hab : ∀ x y : monomialGroup b m 1, Commute x y :=
      commute_of_card_eq_one b (Fintype.card_fin 1)
    cases c' with
    | cyclic m' =>
      obtain ⟨b', rfl⟩ := hH
      have h := Nat.card_congr e.toEquiv
      rw [card_monomialGroup b (by simp only [STClass.Valid] at hc; omega) (one_dvd m),
        card_monomialGroup b' (by simp only [STClass.Valid] at hc'; omega) (one_dvd m')] at h
      simp only [Fintype.card_fin, Nat.factorial_one, pow_one, Nat.div_one, one_mul] at h
      rw [h]
    | monomial m' p' n' =>
      obtain ⟨b', rfl⟩ := hH
      obtain ⟨hm', hpm', hn', h222', -⟩ := hc'
      exact absurd (abelianNormalLeCenter_of_commute (commute_of_mulEquiv hab e))
        (not_abelianNormalLeCenter_monomialGroup b' hm' hpm' (by simpa using hn')
          (by simpa using h222'))
    | rankTwo k => exact absurd (commute_of_mulEquiv hab e) (hprim id).2
    | prim t => exact absurd (commute_of_mulEquiv hab e) (hprim id).2
  | monomial m p n =>
    obtain ⟨b, rfl⟩ := hG
    obtain ⟨hm, hpm, hn, h222, h442⟩ := hc
    have hnot := not_abelianNormalLeCenter_monomialGroup b hm hpm (by simpa using hn)
      (by simpa using h222)
    cases c' with
    | cyclic m' =>
      obtain ⟨b', rfl⟩ := hH
      exact absurd (abelianNormalLeCenter_of_commute
        (commute_of_mulEquiv (commute_of_card_eq_one b' (Fintype.card_fin 1)) e.symm)) hnot
    | monomial m' p' n' =>
      obtain ⟨b', rfl⟩ := hH
      obtain ⟨hm', hpm', hn', h222', h442'⟩ := hc'
      obtain ⟨rfl, rfl, h⟩ := monomial_params_eq_of_mulEquiv b b' hm hpm (by simpa using hn)
        (by simpa using h222) (by simpa using h442) hm' hpm' (by simpa using hn')
        (by simpa using h222') (by simpa using h442') e
      simp only [Fintype.card_fin] at h
      rw [h]
    | rankTwo k => exact absurd ((hprim id).1.of_mulEquiv e.symm) hnot
    | prim t => exact absurd ((hprim id).1.of_mulEquiv e.symm) hnot
  | rankTwo k => exact absurd himp id
  | prim t => exact absurd himp id

/-- **Isomorphic irreducible reflection groups have the same type** (for cyclic and imprimitive
types). Let `G` and `H` be irreducible finite unitary reflection groups of classes `c` and `c'`
of the Shephard–Todd list, in possibly different spaces. If `G` and `H` are isomorphic as
abstract groups and one of `c`, `c'` is the class of a cyclic group or of a group `G(m, p, n)`,
then `c = c'`. This is the part of [Thi14, Theorem 15.54] for these classes. -/
theorem stClass_eq_of_mulEquiv_of_isCyclicOrMonomial {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {H : Subgroup (W ≃ₗᵢ[ℂ] W)} {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid)
    (hG : IsOfClass G c) (hH : IsOfClass H c')
    (e : G ≃* H) (himp : c.IsCyclicOrMonomial ∨ c'.IsCyclicOrMonomial) : c = c' := by
  rcases himp with h | h
  · exact stClass_eq_of_mulEquiv_aux hc hc' hG hH e h
  · exact (stClass_eq_of_mulEquiv_aux hc' hc hH hG e.symm h).symm

/-- **Isomorphism and conjugacy.** Let `G` be a group of a cyclic or imprimitive class of the
Shephard–Todd list and `H` an irreducible finite unitary reflection group in the same space. Then
`G` and `H` are isomorphic as abstract groups if and only if they are conjugate. -/
theorem nonempty_mulEquiv_iff_conj_of_isCyclicOrMonomial {G H : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {c : STClass} (hc : c.Valid) (hG : IsOfClass G c) (himp : c.IsCyclicOrMonomial)
    (hH : IsUnitaryReflectionGroup H)
    (hHirr : IsIrreducible (UnitaryGroup.linMaps (H : Set (V ≃ₗᵢ[ℂ] V)))) :
    Nonempty (G ≃* H) ↔ ∃ u : V ≃ₗᵢ[ℂ] V, G.map (MulAut.conj u).toMonoidHom = H := by
  constructor
  · rintro ⟨e⟩
    have hV : 0 < finrank ℂ V := by
      have := fits_of_isOfClass hG
      cases c with
      | cyclic m => simp only [STClass.Fits] at this; omega
      | monomial m p n => simp only [STClass.Fits] at this; have := hc.2.2.1; omega
      | rankTwo k => exact (himp : False).elim
      | prim t => exact (himp : False).elim
    obtain ⟨c', ⟨hc', hHc'⟩, -⟩ := existsUnique_stClass hH hHirr hV
    exact (conj_iff_stClass_eq hc hc' hG hHc').mpr
      (stClass_eq_of_mulEquiv_of_isCyclicOrMonomial hc hc' hG hHc' e (Or.inl himp))
  · rintro ⟨u, rfl⟩
    exact ⟨G.equivMapOfInjective _ (MulAut.conj u).injective⟩

end ComplexReflectionGroup
