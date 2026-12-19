/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyConverse

/-!
# The classification of the finite quaternionic reflection groups up to conjugacy

Cohen's classification [Coh80] lists the symplectically irreducible symplectic reflection groups
by types. The list here is Cohen's with the corrections found by Yamagishi [Yam18], Waldron
[Wal25, Wal26b], Taylor [Tay26] and in this formalization. This file shows that the list is complete
and irredundant: every such group has a type, two groups are conjugate by a unitary transformation
commuting with `J` exactly if their types agree (up to conjugation of the quaternion groups `K`, `H`
in the families of rank one and of monomial groups). Cohen addresses non-conjugacy only for the
imprimitive groups [Coh80, Theorems 2.6 and 2.9], and his list contains conjugate groups.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Yam18] R. Yamagishi, *On smoothness of minimal models of quotient singularities by finite
  subgroups of SL_n(C)*, Glasgow Math. J. 60 (2018), 603–634.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
* [Tay26] D. E. Taylor, *Systems of imprimitivity for rank two quaternionic reflection groups*,
  J. London Math. Soc. 114 (2026), e70751; arXiv:2510.22134.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Auxiliary facts -/

theorem abelImage_top : abelImage (⊤ : Subgroup ℍˣ) ⊤ = ⊤ := by
  rw [abelImage, Subgroup.subgroupOf_self, Subgroup.map_top, MonoidHom.range_eq_top]
  exact QuotientGroup.mk_surjective

theorem pairGroup_le_monomialGroup {e₁ e₂ : V} {B : Subgroup (ℍˣ × ℍˣ)}
    (hB : ∀ p ∈ B, p.swap ∈ B) : pairGroup J e₁ e₂ B hB ≤ monomialGroup J ![e₁, e₂] ⊤ ⊤ := by
  rintro g ⟨hgJ, p, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨hgJ, 1, ![⟨p.1, trivial⟩, ⟨p.2, trivial⟩], by rw [abelImage_top]; trivial,
      fun i => ?_⟩
    fin_cases i
    · simpa using h1
    · simpa using h2
  · refine ⟨hgJ, Equiv.swap 0 1, ![⟨p.2, trivial⟩, ⟨p.1, trivial⟩], by rw [abelImage_top]; trivial,
      fun i => ?_⟩
    fin_cases i
    · simpa using h1
    · simpa using h2

theorem hasJSystem_pairGroup [FiniteDimensional ℂ V] {e₁ e₂ : V} (he : J.IsFrame ![e₁, e₂])
    {B : Subgroup (ℍˣ × ℍˣ)} (hB : ∀ p ∈ B, p.swap ∈ B) : HasJSystem J (pairGroup J e₁ e₂ B hB) := by
  obtain ⟨𝒲, h𝒲, hJ⟩ := hasJSystem_monomialGroup (K := ⊤) (H := ⊤) he (by simp)
  refine ⟨𝒲, ⟨h𝒲.nontrivial, h𝒲.bot_notMem, h𝒲.sSupIndep, h𝒲.sSup_eq_top, fun g hg => ?_⟩, hJ⟩
  obtain ⟨k, hk, rfl⟩ := hg
  exact h𝒲.map_mem _ ⟨k, pairGroup_le_monomialGroup hB hk, rfl⟩

theorem IsCohenRankTwoCanon.isCohenRankTwo {B : Subgroup (ℍˣ × ℍˣ)} (h : IsCohenRankTwoCanon B) :
    IsCohenRankTwo B := by
  rcases h with ⟨m, a, b, r, ⟨hm, ha, hab, ham, hbm, hcop, hr, hex, -, -⟩, rfl⟩ |
    ⟨m, hn, hc, hm, rfl⟩ | ⟨m, hn, hc, hm, he, rfl⟩ | h
  · exact Or.inl ⟨m, a, b, r, hm, ha, hab, ham, hbm, hcop, hr, hex, rfl⟩
  · exact Or.inr (Or.inl ⟨m, dicyclicQ m, hn, hc, hm,
      fun x hx => cyclicQ_le_dicyclicQ m (cyclicQ_le_two_mul hx), le_rfl,
      fun h => kD_not_mem _ (h (kD_mem m)), rfl⟩)
  · have h2 : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even he
    refine Or.inr (Or.inl ⟨m, dicyclicQ (m / 2), hn, hc, hm, fun x hx => ?_, dicyclicQ_half_le he,
      fun h => kD_not_mem _ (h (kD_mem _)), rfl⟩)
    exact cyclicQ_le_dicyclicQ (m / 2) (by rw [h2]; exact hx)
  · exact Or.inr (Or.inr h)

theorem not_isComplex_of_isIrreducible [Nontrivial V] {S : Set (End ℂ V)} (h : IsIrreducible S) :
    ¬ IsComplex J S := by
  rintro ⟨W, hinv, hinf, hsup⟩
  rcases h W hinv with rfl | rfl
  · rw [QuaternionicStructure.mapSubmodule, Submodule.map_bot, sup_bot_eq] at hsup
    exact bot_ne_top hsup
  · rw [top_inf_eq] at hinf
    have : J.mapSubmodule ⊤ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact J.mem_mapSubmodule.mpr Submodule.mem_top
    rw [this] at hinf
    exact top_ne_bot hinf

theorem finrank_of_isFrame [FiniteDimensional ℂ V] {n : ℕ} {e : Fin n → V} (he : J.IsFrame e) :
    finrank ℂ V = 2 * n := by
  rw [Module.finrank_eq_card_basis he.basis.toBasis]
  simp [two_mul]

theorem isPrimitive_of_isCohenPrimitiveOf [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {t : CohenPrimType} (h : IsCohenPrimitiveOf J G t) :
    IsSymplecticReflectionGroup J G ∧ IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  cases t with
  | four i =>
    obtain ⟨hV, a, f, h, rfl⟩ := h
    refine OrderThree.models_four h hV ?_
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | six i =>
    obtain ⟨f, hf, rfl⟩ := h
    refine models_high.1 f hf _ ?_
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  | eight i =>
    obtain ⟨f, hf, rfl⟩ := h
    refine models_high.2.1 f hf _ ?_
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | ten =>
    obtain ⟨f, hf, rfl⟩ := h
    exact models_high.2.2 f hf

theorem isFrame_map_iso {ι : Type*} {e : ι → V} (he : J.IsFrame e) {w : V ≃ₗᵢ[ℂ] V}
    (hw : ∀ x, J (w x) = w (J x)) : J.IsFrame (fun i => w (e i)) := by
  have hv : J.frameVec (fun i => w (e i)) = w ∘ J.frameVec e := by
    funext k; rcases k with k | k
    · rfl
    · exact hw (e k)
  refine ⟨?_, ?_⟩
  · rw [hv]; exact he.orthonormal.comp_linearIsometryEquiv w
  · rw [hv, Set.range_comp]
    intro x _
    have hx : w.symm x ∈ span ℂ (Set.range (J.frameVec e)) := he.span_eq Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := (w.toLinearEquiv : V →ₗ[ℂ] V)) hx
    rw [Submodule.map_span] at this
    simpa using this

theorem iff_of_map_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (e : G.map (MulAut.conj w).toMonoidHom = G') (g : V ≃ₗᵢ[ℂ] V) :
    w * g * w⁻¹ ∈ G' ↔ g ∈ G := by
  rw [← e]
  constructor
  · rintro ⟨k, hk, hkg⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hkg
    have : k = g := by
      have := congrArg (fun x => w⁻¹ * x * w) hkg
      simpa [mul_assoc] using this
    exact this ▸ hk
  · intro hg; exact ⟨g, hg, rfl⟩

theorem map_conj_inv {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (e : G.map (MulAut.conj w).toMonoidHom = G') : G'.map (MulAut.conj w⁻¹).toMonoidHom = G := by
  rw [← e, ← map_map_conj, inv_mul_cancel]
  convert Subgroup.map_id G
  exact MonoidHom.ext fun x => by simp

/-! ### The types -/

/-- The types of the symplectically irreducible symplectic reflection groups ([Coh80, Table II],
corrected):
1. `complex c`: complex, the extension of an irreducible unitary reflection group of
   Shephard–Todd class `c`;
2. `rankOne K`: `dim_ℂ V = 2`, the group of the finite subgroup `K` of `ℍˣ`;
3. `monomial n K H`: the monomial group `G_n(K, H)`, `n ≥ 3`;
4. `pairs B`: the group `G(B)` of a member `B` of the irredundant rank-two list;
5. `groupE t n χ`: Cohen's group `E(H)`;
6. `primitive t`: one of the thirteen groups primitive over `ℂ`. -/
inductive CohenType
  | complex (c : ComplexReflectionGroup.STClass)
  | rankOne (K : Subgroup ℍˣ)
  | monomial (n : ℕ) (K H : Subgroup ℍˣ)
  | pairs (B : Subgroup (ℍˣ × ℍˣ))
  | groupE (t n : ℕ) (tw : Bool)
  | primitive (t : CohenPrimType)

/-- The admissible parameters. -/
def CohenType.Valid : CohenType → Prop
  | .complex c => c.Valid
  | .rankOne K => Finite K ∧ ¬ ∀ a ∈ K, ∀ b ∈ K, a * b = b * a
  | .monomial n K H =>
      3 ≤ n ∧ Finite K ∧ H ≤ K ∧ ⁅K, K⁆ ≤ H ∧ ¬ ∀ a ∈ K, ∀ b ∈ K, a * b = b * a
  | .pairs B => IsCohenRankTwoCanon B
  | .groupE t n tw => IsCohenParam t n tw ∧ ¬ IsCohenExcluded n tw
  | .primitive _ => True

/-- Equivalence of types: equality, up to simultaneous conjugation of `K` and `H` in `ℍˣ`. -/
def CohenType.Equiv : CohenType → CohenType → Prop
  | .complex c, .complex c' => c = c'
  | .rankOne K, .rankOne K' => ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = K'
  | .monomial n K H, .monomial n' K' H' => n = n' ∧ ∃ r : ℍˣ,
      K.map (MulAut.conj r).toMonoidHom = K' ∧ H.map (MulAut.conj r).toMonoidHom = H'
  | .pairs B, .pairs B' => B = B'
  | .groupE t n tw, .groupE t' n' tw' => t = t' ∧ n = n' ∧ tw = tw'
  | .primitive t, .primitive t' => t = t'
  | _, _ => False

/-- The six families as numbers, to separate them. -/
def CohenType.code : CohenType → ℕ
  | .complex _ => 0
  | .rankOne _ => 1
  | .monomial _ _ _ => 2
  | .pairs _ => 3
  | .groupE _ _ _ => 4
  | .primitive _ => 5

variable [FiniteDimensional ℂ V]

/-- `G` has type `τ`. -/
def IsCohenOf (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : CohenType → Prop
  | .complex c => IsSymplecticReflectionGroup J G ∧
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ∧ IsComplexOfClass J G c
  | .rankOne K => finrank ℂ V = 2 ∧ IsQuatOf J G K
  | .monomial n K H => IsMonomialOf J G n K H
  | .pairs B => IsPairOf J G B
  | .groupE t n tw => IsCohenEOf J G t n tw
  | .primitive t => IsCohenPrimitiveOf J G t

open Classical in
/-- The family of `G`, read off from conjugation invariants. -/
noncomputable def cohenTag (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : ℕ :=
  if IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) then 0
  else if finrank ℂ V = 2 then 1
  else if HasJSystem J G then (if finrank ℂ V = 4 then 3 else 2)
  else if IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) then 5 else 4

omit [FiniteDimensional ℂ V] in
theorem cohenTag_map_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) (e : G.map (MulAut.conj w).toMonoidHom = G') :
    cohenTag J G = cohenTag J G' := by
  have e' := map_conj_inv e
  have hwJ' := comm_inv_of_comm hwJ
  have hc : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ↔
      IsComplex J (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V))) :=
    ⟨isComplex_of_conj hwJ' (iff_of_map_conj e'), isComplex_of_conj hwJ (iff_of_map_conj e)⟩
  have hs : HasJSystem J G ↔ HasJSystem J G' :=
    ⟨fun h => e ▸ h.map_conj hwJ, fun h => e' ▸ h.map_conj hwJ'⟩
  have hp : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) ↔
      IsPrimitive (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V))) :=
    ⟨fun h h' => h (e' ▸ isImprimitive_map_conj h' w⁻¹),
      fun h h' => h (e ▸ isImprimitive_map_conj h' w)⟩
  unfold cohenTag
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The invariants determine the family of the type. -/
theorem IsCohenOf.cohenTag_eq [Nontrivial V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {τ : CohenType}
    (hτ : τ.Valid) (h : IsCohenOf J G τ) : cohenTag J G = τ.code := by
  cases τ with
  | complex c =>
    obtain ⟨W, hW, -⟩ := h.2.2
    have hc : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) :=
      ⟨W, by rintro _ ⟨k, hk, rfl⟩; exact hW.1 k hk, hW.inf, hW.sup⟩
    simp [cohenTag, hc, CohenType.code]
  | rankOne K =>
    obtain ⟨hV, u, hu, rfl⟩ := h
    obtain ⟨hfin, hnab⟩ := hτ
    have hc : ¬ IsComplex J (linMaps (quatGroup J u K : Set (V ≃ₗᵢ[ℂ] V))) := fun hc =>
      hnab ((isComplex_quatGroup_iff hV hu K).mp hc)
    simp [cohenTag, hc, hV, CohenType.code]
  | monomial n K H =>
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨hn, hfin, hHK, hKH, hnab⟩ := hτ
    have hn2 : 2 ≤ Fintype.card (Fin n) := by simp; omega
    have hc : ¬ IsComplex J (linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) := fun hc =>
      hnab ((isComplex_monomialGroup_iff he hn2 hHK hKH).mp hc)
    have hd := finrank_of_isFrame he
    have h2 : finrank ℂ V ≠ 2 := by omega
    have h4 : finrank ℂ V ≠ 4 := by omega
    simp [cohenTag, hc, h2, h4, hasJSystem_monomialGroup he hn2, CohenType.code]
  | pairs B =>
    obtain ⟨e₁, e₂, he, hB, rfl⟩ := h
    have hc := (isCohenRankTwo_proper he hτ.isCohenRankTwo hB).2.2
    have hd : finrank ℂ V = 4 := finrank_of_isFrame he
    simp [cohenTag, hc, hd, hasJSystem_pairGroup he hB, CohenType.code]
  | groupE t n tw =>
    obtain ⟨W, hW, hdim, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, hpar,
      hex, rfl⟩ := h
    obtain ⟨-, hirr, hsys, hnoJ⟩ :=
      hs.cohenE_cohenH hW hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hf₁ hf₂ hf₁₂ hpar hex
    have hd := hW.finrank_eq hdim
    have hJ : ¬ HasJSystem J (cohenE hW (cohenH f₁ f₂ t n tw) s) := fun ⟨𝒲, h𝒲, hJ⟩ =>
      hnoJ 𝒲 h𝒲 hJ
    have hp : ¬ IsPrimitive (linMaps (cohenE hW (cohenH f₁ f₂ t n tw) s :
        Set (V ≃ₗᵢ[ℂ] V))) := fun hp => hp (isImprimitive_iff.mpr ⟨_, hsys⟩)
    simp [cohenTag, not_isComplex_of_isIrreducible hirr, hd, hJ, hp, CohenType.code]
  | primitive t =>
    obtain ⟨hG, hprim⟩ := isPrimitive_of_isCohenPrimitiveOf h
    have hd := h.finrank_eq
    have h4 : 4 ≤ t.dim := by cases t <;> simp [CohenPrimType.dim]
    have h2 : finrank ℂ V ≠ 2 := by omega
    have hc : ¬ IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := fun hc =>
      hprim (isImprimitive_of_isComplex hG.2.1 hc)
    have hJ : ¬ HasJSystem J G := fun ⟨𝒲, h𝒲, _⟩ => hprim (isImprimitive_iff.mpr ⟨𝒲, h𝒲⟩)
    simp [cohenTag, hc, h2, hJ, hprim, CohenType.code]

/-- **Groups of the same type are conjugate.** -/
theorem IsCohenOf.exists_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {τ τ' : CohenType}
    (hτ : τ.Valid) (hτ' : τ'.Valid) (h : IsCohenOf J G τ) (h' : IsCohenOf J G' τ')
    (hτττ : τ.Equiv τ') :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G' := by
  cases τ <;> cases τ' <;> simp only [CohenType.Equiv] at hτττ
  case complex.complex c c' =>
    subst hτττ
    exact IsComplexOfClass.exists_conj h.1.2.1 h'.1.2.1 hτ h.2.2 h'.2.2
  case rankOne.rankOne K K' =>
    obtain ⟨hV, u, hu, rfl⟩ := h
    obtain ⟨-, u', hu', rfl⟩ := h'
    have := hτ.1
    have := hτ'.1
    exact (conj_quatGroup_iff hV hu hu' K K').mpr hτττ
  case monomial.monomial n K H n' K' H' =>
    obtain ⟨rfl, r, hK, hH⟩ := hτττ
    exact IsMonomialOf.exists_conj h h' hK hH
  case pairs.pairs B B' =>
    subst hτττ
    exact IsPairOf.exists_conj h h'
  case groupE.groupE t n tw t' n' tw' =>
    obtain ⟨rfl, rfl, rfl⟩ := hτττ
    exact IsCohenEOf.exists_conj h h'
  case primitive.primitive t t' =>
    subst hτττ
    exact IsCohenPrimitiveOf.exists_conj h h'

/-- **Conjugate groups have the same type.** -/
theorem IsCohenOf.equiv_of_conj [Nontrivial V] {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {τ τ' : CohenType}
    (hτ : τ.Valid) (hτ' : τ'.Valid) (h : IsCohenOf J G τ) (h' : IsCohenOf J G' τ')
    {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x))
    (e : G.map (MulAut.conj w).toMonoidHom = G') : τ.Equiv τ' := by
  have hcode : τ.code = τ'.code := by
    rw [← h.cohenTag_eq hτ, ← h'.cohenTag_eq hτ', cohenTag_map_conj hwJ e]
  cases τ <;> cases τ' <;> simp only [CohenType.code] at hcode <;> try omega
  case complex.complex c c' =>
    have h2 := IsComplexOfClass.map_conj hτ h.2.2 hwJ
    rw [e] at h2
    exact IsComplexOfClass.unique h'.1.2.1 h'.2.1 hτ hτ' h2 h'.2.2
  case rankOne.rankOne K K' =>
    obtain ⟨hV, u, hu, rfl⟩ := h
    obtain ⟨-, u', hu', rfl⟩ := h'
    have := hτ.1
    have := hτ'.1
    exact (conj_quatGroup_iff hV hu hu' K K').mp ⟨w, hwJ, e⟩
  case monomial.monomial n K H n' K' H' =>
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨f', hf', rfl⟩ := h'
    have hnn : n = n' := by
      have := finrank_of_isFrame hf
      have := finrank_of_isFrame hf'
      omega
    subst hnn
    obtain ⟨hn, hfin, hHK, hKH, -⟩ := hτ
    obtain ⟨-, hfin', hHK', hKH', -⟩ := hτ'
    exact ⟨rfl, conj_of_monomialGroup_conj hf hf' hHK hKH hHK' hKH' (by simpa using hn) hwJ
      (iff_of_map_conj e)⟩
  case pairs.pairs B B' =>
    obtain ⟨e₁, e₂, he, hB, rfl⟩ := h
    obtain ⟨f₁, f₂, hf, hB', rfl⟩ := h'
    exact IsCohenRankTwoCanon.eq_of_conj_frame hf he hτ hτ' hB hB' hwJ (iff_of_map_conj e)
  case groupE.groupE t n tw t' n' tw' =>
    exact IsCohenEOf.eq_of_conj h h' hwJ e
  case primitive.primitive t t' =>
    exact CohenPrimType.eq_of_conj h h' hwJ e

/-- **Every symplectically irreducible symplectic reflection group has a type** ([Coh80],
corrected). -/
theorem exists_isCohenOf [Nontrivial V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ τ : CohenType, τ.Valid ∧ IsCohenOf J G τ := by
  classical
  by_cases hcx : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))
  · obtain ⟨c, hc, h⟩ := exists_isComplexOfClass hG hirr hcx Module.finrank_pos
    exact ⟨.complex c, hc, hG, hirr, h⟩
  have := hG.1
  rcases classification_complete hG hirr with h | h2 |
      ⟨𝒲, _, -, -, h3, e, K, H, he, -, hKfin, hHK, hKH, rfl⟩ |
      ⟨e₁, e₂, hfr, B, hB, hBc, w, hwJ, hw⟩ |
      ⟨hV4, W, hW, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, t, n, tw, hpar,
        hex, rfl⟩ | hprim
  · exact absurd h hcx
  · obtain ⟨x, hx⟩ := _root_.exists_ne (0 : V)
    obtain ⟨u, hu⟩ : ∃ u : V, ‖u‖ = 1 := ⟨((‖x‖ : ℂ)⁻¹) • x, norm_smul_inv_norm hx⟩
    have hGJ := hG.2.1
    have hfin := finite_kOf h2 hu hGJ
    have heq := eq_quatGroup_kOf h2 hu hGJ
    refine ⟨.rankOne (kOf J u hGJ), ⟨hfin, fun hab => hcx ?_⟩, h2, u, hu, heq⟩
    rw [heq]
    exact (isComplex_quatGroup_iff h2 hu _).mpr hab
  · refine ⟨.monomial (Fintype.card 𝒲) K H, ⟨h3, hKfin, hHK, hKH, fun hab => hcx ?_⟩,
      e ∘ (Fintype.equivFin 𝒲).symm, he.comp_equiv _, (monomialGroup_comp_equiv e _ K H).symm⟩
    exact (isComplex_monomialGroup_iff he (by omega) hHK hKH).mpr hab
  · obtain ⟨B', hA', hcan, w', hw'J, hw'⟩ := IsCohenRankTwo.exists_canon hfr hBc hB
    set v := w' * w
    have hvJ : ∀ x, J (v x) = v (J x) := fun x => by
      simp only [v, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hw'J, hwJ]
    have hv : ∀ g, v * g * v⁻¹ ∈ pairGroup J e₁ e₂ B' hA' ↔ g ∈ G := fun g => by
      rw [show v * g * v⁻¹ = w' * (w * g * w⁻¹) * w'⁻¹ by simp only [v]; group, hw', hw]
    have hvi := comm_inv_of_comm hvJ
    refine ⟨.pairs B', hcan, v⁻¹ e₁, v⁻¹ e₂, ?_, hA', ?_⟩
    · have := isFrame_map_iso hfr hvi
      convert this using 1
      funext i
      fin_cases i <;> rfl
    · ext g
      rw [← hv g, ← mem_pairGroup_conj_iff hA' hvi rfl rfl (v * g * v⁻¹),
        show v⁻¹ * (v * g * v⁻¹) * v⁻¹⁻¹ = g by group]
  · have hdim : finrank ℂ W = 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
      rw [hW.sup_eq_top, hW.disjoint.eq_bot, finrank_bot, finrank_top, J.finrank_mapSubmodule]
        at h1
      omega
    exact ⟨.groupE t n tw, ⟨hpar, hex⟩, W, hW, hdim, f₁, f₂, hf₁, hf₂, hf₁₂, u₁, u₂, hu₁, hu₂,
      hn₁, hn₂, h₁₂, s, hs, hpar, hex, rfl⟩
  · obtain ⟨t, ht⟩ := isCohenPrimitive_iff.mp hprim
    exact ⟨.primitive t, trivial, ht⟩

/-- **Cohen's classification of the finite quaternionic reflection groups up to conjugacy**
([Coh80, Table II], corrected).
1. Every symplectically irreducible symplectic reflection group has a type `τ`
   (`CohenType`).
2. Two groups with types `τ` and `τ'` are conjugate by a unitary transformation commuting
   with `J` if and only if `τ` and `τ'` are equivalent: equal, up to simultaneous conjugation of
   `K` and `H` in `ℍˣ` for the groups of rank one and the monomial groups. -/
theorem cohen_classification [Nontrivial V] :
    (∀ G : Subgroup (V ≃ₗᵢ[ℂ] V), IsSymplecticReflectionGroup J G →
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) →
      ∃ τ : CohenType, τ.Valid ∧ IsCohenOf J G τ) ∧
    (∀ (G G' : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ τ' : CohenType), τ.Valid → τ'.Valid →
      IsCohenOf J G τ → IsCohenOf J G' τ' →
      ((∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G') ↔
        τ.Equiv τ')) :=
  ⟨fun _ hG hirr => exists_isCohenOf hG hirr, fun _ _ _ _ hτ hτ' h h' =>
    ⟨fun ⟨_, hwJ, e⟩ => h.equiv_of_conj hτ hτ' h' hwJ e, h.exists_conj hτ hτ' h'⟩⟩

end SymplecticReflectionGroup
