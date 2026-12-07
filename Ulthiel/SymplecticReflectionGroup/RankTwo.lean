module

public import Ulthiel.SymplecticReflectionGroup.Imprimitive

/-!
# Imprimitive symplectic reflection groups of rank two

Let `e₁, e₂` be a quaternionic frame of `V`, so that `V` has quaternionic dimension `2`. For a
finite group `K` of unit quaternions, a normal subgroup `H` of `K` and an endomorphism `α` of
`K / H` with `α ∘ α = 1`, Cohen's group `G(K, H, α)` [Coh80, 2.1] consists of the unitary
transformations commuting with `J` which act as `e₁ ↦ x e₁, e₂ ↦ y e₂` or as
`e₁ ↦ y e₂, e₂ ↦ x e₁` with `x, y ∈ K` and `y H = α (x H)` (`SymplecticReflectionGroup.cohenGroup`).
Let `L_α = {x ∈ K : α (x H) = x⁻¹ H}` (`SymplecticReflectionGroup.reflSystem`).

A symplectically irreducible symplectic reflection group with a system of imprimitivity of two
quaternionic lines is `G(K, H, α)` for a suitable frame, with `L_α` generating `K`
(`SymplecticReflectionGroup.eq_cohenGroup`) [Coh80, Theorem 2.2].

The proof first shows that `G` is the group `G(A)` of a subgroup `A ≤ ℍˣ × ℍˣ` invariant under
exchanging the factors, namely the diagonal entries of the diagonal elements of `G`
(`SymplecticReflectionGroup.eq_pairGroup`). Then `K` is the projection of `A`, `H` consists of the
`h` with `(h, 1) ∈ A`, and `α (x H) = y H` for `(x, y) ∈ A`. The symplectic reflections of `G(A)`
are the diagonal elements `diag(a, b)` with exactly one of `a, b` equal to `1`
(`SymplecticReflectionGroup.isSymplecticReflection_iff_of_diag`) and the antidiagonal elements
`e₁ ↦ y e₂`, `e₂ ↦ x e₁` with `x y = 1`
(`SymplecticReflectionGroup.isSymplecticReflection_iff_of_antidiag`); since they generate `G`,
`L_α` generates `K`.

Conversely, `G(K, H, α)` has order `2 |K| |H|` (`SymplecticReflectionGroup.card_cohenGroup`), and
it is a symplectic reflection group if `L_α` generates `K`
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_cohenGroup`), irreducible if moreover
`K ≠ C₁, C₂` (`SymplecticReflectionGroup.isSymplecticallyIrreducible_cohenGroup`) [Coh80, 2.1].

Replacing the frame `e₁, e₂` by `r e₁, s e₂` replaces the pairs `(x, y)` by `(r x r⁻¹, s y s⁻¹)`,
provided `(r⁻¹ s, s⁻¹ r) ∈ A` (`SymplecticReflectionGroup.pairGroup_scale`). This gives Cohen's
Lemma 2.4 (i) and (ii) (`SymplecticReflectionGroup.exists_conj_cohenGroup`,
`SymplecticReflectionGroup.exists_conj_cohenGroup_twist`). Conversely, if `g` conjugates `G(A)`
to `G(A')`, then either `g` is monomial with respect to the frame and `A'` arises from `A` in this
way, or `H ⊆ {±1}` (`SymplecticReflectionGroup.conj_pairGroup_cases`). This corrects Cohen's
Lemma 2.3, which claims that the groups `K` of conjugate groups are always conjugate; Waldron
gives a counterexample with `H ⊆ {±1}` [Wal25, Example 4.4].

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)

/-- The group `G(A)` for a subgroup `A ≤ ℍˣ × ℍˣ` invariant under exchanging the factors: the
unitary transformations commuting with `J` acting as `e₁ ↦ x e₁, e₂ ↦ y e₂` or as
`e₁ ↦ y e₂, e₂ ↦ x e₁` with `(x, y) ∈ A`. -/
def pairGroup (e₁ e₂ : V) (A : Subgroup (ℍˣ × ℍˣ)) (hA : ∀ p ∈ A, p.swap ∈ A) :
    Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | (∀ x, J (g x) = g (J x)) ∧ ∃ p ∈ A,
    (g e₁ = J.qsmul (p.1 : ℍ) e₁ ∧ g e₂ = J.qsmul (p.2 : ℍ) e₂) ∨
    (g e₁ = J.qsmul (p.2 : ℍ) e₂ ∧ g e₂ = J.qsmul (p.1 : ℍ) e₁)}
  one_mem' := ⟨fun _ => rfl, 1, A.one_mem, Or.inl ⟨by simp, by simp⟩⟩
  mul_mem' := by
    rintro g g' ⟨hgJ, p, hp, hg⟩ ⟨hg'J, p', hp', hg'⟩
    refine ⟨fun x => by change J (g (g' x)) = g (g' (J x)); rw [hgJ, hg'J], ?_⟩
    have h1 : ∀ (q : ℍ) v, g (J.qsmul q v) = J.qsmul q (g v) := J.map_qsmul g hgJ
    rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ <;> rcases hg' with ⟨hg'1, hg'2⟩ | ⟨hg'1, hg'2⟩
    · refine ⟨p' * p, A.mul_mem hp' hp, Or.inl ⟨?_, ?_⟩⟩
      · change g (g' e₁) = _; rw [hg'1, h1, hg1, ← J.mul_qsmul]; rfl
      · change g (g' e₂) = _; rw [hg'2, h1, hg2, ← J.mul_qsmul]; rfl
    · refine ⟨p' * p, A.mul_mem hp' hp, Or.inr ⟨?_, ?_⟩⟩
      · change g (g' e₁) = _; rw [hg'1, h1, hg2, ← J.mul_qsmul]; rfl
      · change g (g' e₂) = _; rw [hg'2, h1, hg1, ← J.mul_qsmul]; rfl
    · refine ⟨p'.swap * p, A.mul_mem (hA p' hp') hp, Or.inr ⟨?_, ?_⟩⟩
      · change g (g' e₁) = _; rw [hg'1, h1, hg1, ← J.mul_qsmul]; rfl
      · change g (g' e₂) = _; rw [hg'2, h1, hg2, ← J.mul_qsmul]; rfl
    · refine ⟨p'.swap * p, A.mul_mem (hA p' hp') hp, Or.inl ⟨?_, ?_⟩⟩
      · change g (g' e₁) = _; rw [hg'1, h1, hg2, ← J.mul_qsmul]; rfl
      · change g (g' e₂) = _; rw [hg'2, h1, hg1, ← J.mul_qsmul]; rfl
  inv_mem' := by
    rintro g ⟨hgJ, p, hp, hg⟩
    have hg' : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
      apply g.injective
      rw [← hgJ]
      simp [LinearIsometryEquiv.coe_inv]
    have hinv : ∀ (q : ℍˣ) v w, g v = J.qsmul (q : ℍ) w →
        g⁻¹ w = J.qsmul ((q⁻¹ : ℍˣ) : ℍ) v := by
      intro q v w h
      apply g.injective
      rw [show g (g⁻¹ w) = w by simp [LinearIsometryEquiv.coe_inv], J.map_qsmul g hgJ, h,
        ← J.mul_qsmul]
      simp
    refine ⟨hg', ?_⟩
    rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · exact ⟨p⁻¹, A.inv_mem hp, Or.inl ⟨hinv _ _ _ hg1, hinv _ _ _ hg2⟩⟩
    · exact ⟨p⁻¹.swap, hA _ (A.inv_mem hp), Or.inr ⟨hinv _ _ _ hg2, hinv _ _ _ hg1⟩⟩

variable {J} [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}

/-- **Imprimitive symplectic reflection groups of rank two** [Coh80, Theorem 2.2]. A
symplectically irreducible symplectic reflection group with a system of imprimitivity of two
quaternionic lines is `G(A)` with respect to a quaternionic frame of unit vectors in the two lines,
where `A` consists of the diagonal entries of the diagonal elements of `G`. -/
theorem eq_pairGroup [Fintype 𝒲] (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) (hn : Fintype.card 𝒲 = 2) :
    ∃ (e : 𝒲 → V) (W₁ W₂ : 𝒲) (A : Subgroup (ℍˣ × ℍˣ)) (hA : ∀ p ∈ A, p.swap ∈ A),
      W₁ ≠ W₂ ∧ J.IsFrame e ∧ (∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)}) ∧
      (∀ U : 𝒲, U = W₁ ∨ U = W₂) ∧
      (∀ p ∈ A, ∃ g ∈ G, g (e W₁) = J.qsmul (p.1 : ℍ) (e W₁) ∧
        g (e W₂) = J.qsmul (p.2 : ℍ) (e W₂)) ∧
      G = pairGroup J (e W₁) (e W₂) A hA := by
  classical
  have hJG := hG.2.1
  obtain ⟨W₁, W₂, h12⟩ : ∃ a b : 𝒲, a ≠ b :=
    (Fintype.one_lt_card_iff_nontrivial.mp (by omega)).exists_pair_ne
  have hW : ∀ U : 𝒲, U = W₁ ∨ U = W₂ := fun U => by
    by_contra! h
    have := Fintype.two_lt_card_iff.mpr ⟨W₁, W₂, U, h12, Ne.symm h.1, Ne.symm h.2⟩
    omega
  obtain ⟨e, he, hspan, hperm⟩ := exists_frame_perm hG hirr h𝒲 h𝒲J W₁
  obtain ⟨S, hS, hSe⟩ := hperm (Equiv.swap W₁ W₂)
  have hS1 : S (e W₁) = e W₂ := by rw [hSe, Equiv.swap_apply_left]
  have hS2 : S (e W₂) = e W₁ := by rw [hSe, Equiv.swap_apply_right]
  -- Images of frame vectors.
  have himg : ∀ g (hg : g ∈ G) (U : 𝒲), ∃ q : ℍˣ, g (e U) = J.qsmul (q : ℍ)
      (e ⟨(U : Submodule ℂ V).map (linMap g),
        ComplexReflectionGroup.map_mem_of_mem h𝒲 hg U.2⟩) := by
    intro g hg U
    have hmem : g (e U) ∈ (U : Submodule ℂ V).map (linMap g) :=
      ⟨e U, by simpa using mem_line hspan U 1, rfl⟩
    obtain ⟨q, hq⟩ := (mem_line_iff hspan ⟨_, ComplexReflectionGroup.map_mem_of_mem h𝒲 hg U.2⟩).mp
      hmem
    have hq0 : q ≠ 0 := by
      intro h0
      have := congrArg norm hq
      rw [LinearIsometryEquiv.norm_map, he.norm_eq, h0, J.norm_qsmul, norm_zero, zero_mul] at this
      exact one_ne_zero this
    exact ⟨Units.mk0 q hq0, hq⟩
  -- The diagonal part `A`.
  let A : Subgroup (ℍˣ × ℍˣ) :=
    { carrier := {p | ∃ g ∈ G, g (e W₁) = J.qsmul (p.1 : ℍ) (e W₁) ∧
        g (e W₂) = J.qsmul (p.2 : ℍ) (e W₂)}
      one_mem' := ⟨1, G.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro p p' ⟨g, hg, hg1, hg2⟩ ⟨g', hg', hg'1, hg'2⟩
        refine ⟨g' * g, G.mul_mem hg' hg, ?_, ?_⟩
        · change g' (g (e W₁)) = _
          rw [hg1, J.map_qsmul g' (hJG g' hg'), hg'1, ← J.mul_qsmul]; rfl
        · change g' (g (e W₂)) = _
          rw [hg2, J.map_qsmul g' (hJG g' hg'), hg'2, ← J.mul_qsmul]; rfl
      inv_mem' := by
        rintro p ⟨g, hg, hg1, hg2⟩
        have hinv : ∀ (q : ℍˣ) v, g v = J.qsmul (q : ℍ) v → g⁻¹ v = J.qsmul ((q⁻¹ : ℍˣ) : ℍ) v := by
          intro q v h
          apply g.injective
          rw [show g (g⁻¹ v) = v by simp [LinearIsometryEquiv.coe_inv],
            J.map_qsmul g (hJG g hg), h, ← J.mul_qsmul]
          simp
        exact ⟨g⁻¹, G.inv_mem hg, hinv _ _ hg1, hinv _ _ hg2⟩ }
  have hA : ∀ p ∈ A, p.swap ∈ A := by
    rintro p ⟨g, hg, hg1, hg2⟩
    have hSinv1 : S⁻¹ (e W₁) = e W₂ := by
      apply S.injective; rw [show S (S⁻¹ (e W₁)) = e W₁ by simp [LinearIsometryEquiv.coe_inv], hS2]
    have hSinv2 : S⁻¹ (e W₂) = e W₁ := by
      apply S.injective; rw [show S (S⁻¹ (e W₂)) = e W₂ by simp [LinearIsometryEquiv.coe_inv], hS1]
    refine ⟨S * g * S⁻¹, G.mul_mem (G.mul_mem hS hg) (G.inv_mem hS), ?_, ?_⟩
    · change S (g (S⁻¹ (e W₁))) = _
      rw [hSinv1, hg2, J.map_qsmul S (hJG S hS), hS2]; rfl
    · change S (g (S⁻¹ (e W₂))) = _
      rw [hSinv2, hg1, J.map_qsmul S (hJG S hS), hS1]; rfl
  refine ⟨e, W₁, W₂, A, hA, h12, he, hspan, hW, fun p hp => hp, le_antisymm ?_ ?_⟩
  · intro g hg
    refine ⟨hJG g hg, ?_⟩
    obtain ⟨q₁, hq₁⟩ := himg g hg W₁
    obtain ⟨q₂, hq₂⟩ := himg g hg W₂
    have hinj : Function.Injective (Submodule.map (linMap g)) :=
      Submodule.map_injective_of_injective g.injective
    rcases hW ⟨(W₁ : Submodule ℂ V).map (linMap g),
        ComplexReflectionGroup.map_mem_of_mem h𝒲 hg W₁.2⟩ with h1 | h1
    · -- `g` fixes both lines.
      have h2 : (⟨(W₂ : Submodule ℂ V).map (linMap g),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 hg W₂.2⟩ : 𝒲) = W₂ := by
        rcases hW ⟨(W₂ : Submodule ℂ V).map (linMap g),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 hg W₂.2⟩ with h | h
        · exact absurd (Subtype.ext (hinj ((congrArg Subtype.val h).trans
            (congrArg Subtype.val h1).symm))).symm h12
        · exact h
      rw [h1] at hq₁
      rw [h2] at hq₂
      exact ⟨(q₁, q₂), ⟨g, hg, hq₁, hq₂⟩, Or.inl ⟨hq₁, hq₂⟩⟩
    · -- `g` interchanges the lines.
      have h2 : (⟨(W₂ : Submodule ℂ V).map (linMap g),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 hg W₂.2⟩ : 𝒲) = W₁ := by
        rcases hW ⟨(W₂ : Submodule ℂ V).map (linMap g),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 hg W₂.2⟩ with h | h
        · exact h
        · exact absurd (Subtype.ext (hinj ((congrArg Subtype.val h).trans
            (congrArg Subtype.val h1).symm))).symm h12
      rw [h1] at hq₁
      rw [h2] at hq₂
      refine ⟨(q₂, q₁), ⟨g * S, G.mul_mem hg hS, ?_, ?_⟩, Or.inr ⟨hq₁, hq₂⟩⟩
      · change g (S (e W₁)) = _; rw [hS1, hq₂]
      · change g (S (e W₂)) = _; rw [hS2, hq₁]
  · rintro g ⟨hgJ, p, ⟨g', hg', hg'1, hg'2⟩, hg⟩
    have hext : ∀ h : V ≃ₗᵢ[ℂ] V, (∀ x, J (h x) = h (J x)) → h (e W₁) = g (e W₁) →
        h (e W₂) = g (e W₂) → h = g := fun h hhJ h1 h2 =>
      LinearIsometryEquiv.ext fun v => he.ext_of_comm hhJ hgJ (fun U => by
        rcases hW U with rfl | rfl
        · exact h1
        · exact h2) v
    rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · rw [← hext g' (hJG g' hg') (hg'1.trans hg1.symm) (hg'2.trans hg2.symm)]
      exact hg'
    · have h1 : (g' * S) (e W₁) = g (e W₁) := by
        change g' (S (e W₁)) = _; rw [hS1, hg'2, hg1]
      have h2 : (g' * S) (e W₂) = g (e W₂) := by
        change g' (S (e W₂)) = _; rw [hS2, hg'1, hg2]
      have hJ' : ∀ x, J ((g' * S) x) = (g' * S) (J x) := fun x => by
        change J (g' (S x)) = g' (S (J x)); rw [hJG g' hg', hJG S hS]
      rw [← hext _ hJ' h1 h2]
      exact G.mul_mem hg' hS

/-- The root plane of a symplectic reflection commuting with `J` is the quaternionic line through
each of its nonzero vectors. -/
theorem range_eq_span_of_mem {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hg : IsSymplecticReflection (linMap g)) {f : V} (hf : f ∈ LinearMap.range (1 - linMap g))
    (hf0 : f ≠ 0) : span ℂ {f, J f} = LinearMap.range (1 - linMap g) := by
  have hRJ := isStable_range hgJ
  have hspanJ : J.IsStable (span ℂ {f, J f}) := by
    intro v hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [J.map_add, J.map_smul, J.map_smul, J.map_map, smul_neg]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hle : span ℂ {f, J f} ≤ LinearMap.range (1 - linMap g) := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact hf
    · exact hRJ f hf
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [show finrank ℂ (LinearMap.range (1 - linMap g)) = 2 from hg.2]
  exact J.two_le_finrank hspanJ (fun h => hf0 (by
    have : f ∈ span ℂ {f, J f} := Submodule.subset_span (by simp)
    rwa [h, Submodule.mem_bot] at this))

section Reflections

variable {e₁ e₂ : V} (he : J.IsFrame ![e₁, e₂])
include he

omit [FiniteDimensional ℂ V] in
private theorem c00 (q : ℍ) : J.frameCoeff ![e₁, e₂] 0 (J.qsmul q e₁) = q := by
  have := he.coeff_qsmul 0 0 q; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem c01 (q : ℍ) : J.frameCoeff ![e₁, e₂] 0 (J.qsmul q e₂) = 0 := by
  have := he.coeff_qsmul 0 1 q; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem c10 (q : ℍ) : J.frameCoeff ![e₁, e₂] 1 (J.qsmul q e₁) = 0 := by
  have := he.coeff_qsmul 1 0 q; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem c11 (q : ℍ) : J.frameCoeff ![e₁, e₂] 1 (J.qsmul q e₂) = q := by
  have := he.coeff_qsmul 1 1 q; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem d00 : J.frameCoeff ![e₁, e₂] 0 e₁ = 1 := by
  have := he.coeff_frame 0 0; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem d01 : J.frameCoeff ![e₁, e₂] 0 e₂ = 0 := by
  have := he.coeff_frame 0 1; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem d10 : J.frameCoeff ![e₁, e₂] 1 e₁ = 0 := by
  have := he.coeff_frame 1 0; simpa using this
omit [FiniteDimensional ℂ V] in
private theorem d11 : J.frameCoeff ![e₁, e₂] 1 e₂ = 1 := by
  have := he.coeff_frame 1 1; simpa using this

/-- **Diagonal symplectic reflections.** A unitary transformation of finite order commuting
with `J` and acting as `diag(a, b)` is a symplectic reflection iff exactly one of `a, b` is `1`. -/
theorem isSymplecticReflection_iff_of_diag {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hfin : IsOfFinOrder g) {a b : ℍ} (hga : g e₁ = J.qsmul a e₁) (hgb : g e₂ = J.qsmul b e₂) :
    IsSymplecticReflection (linMap g) ↔ (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) := by
  have e1 : e₁ = J.qsmul 1 e₁ := (J.one_qsmul e₁).symm
  have e2 : e₂ = J.qsmul 1 e₂ := (J.one_qsmul e₂).symm
  have hR1 : J.qsmul (1 - a) e₁ ∈ LinearMap.range (1 - linMap g) :=
    ⟨e₁, by simp [hga, J.sub_qsmul]⟩
  have hR2 : J.qsmul (1 - b) e₂ ∈ LinearMap.range (1 - linMap g) :=
    ⟨e₂, by simp [hgb, J.sub_qsmul]⟩
  have hnz : ∀ (q : ℍ) (i : Fin 2), q ≠ 0 → J.qsmul q (![e₁, e₂] i) ≠ 0 := fun q i hq h => by
    have := he.coeff_qsmul i i q
    rw [h, QuaternionicStructure.IsFrame.coeff_zero] at this
    simp at this; exact hq this.symm
  constructor
  · intro hr
    by_cases ha : a = 1
    · by_cases hb : b = 1
      · exfalso
        have hg1 : ∀ v, g v = v := fun v =>
          he.ext_of_comm (g := g) (h := LinearIsometryEquiv.refl ℂ V) hgJ (fun _ => rfl)
            (fun i => by fin_cases i <;> simp [hga, hgb, ha, hb]) v
        have := hr.2
        have h0 : LinearMap.range (1 - linMap g) = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨v, rfl⟩; simp [hg1 v]
        rw [h0, finrank_bot] at this
        exact absurd this (by norm_num)
      · exact Or.inl ⟨ha, hb⟩
    · by_cases hb : b = 1
      · exact Or.inr ⟨ha, hb⟩
      · exfalso
        have h1 : J.qsmul (1 - a) e₁ ≠ 0 := hnz (1 - a) 0 (sub_ne_zero.mpr (Ne.symm ha))
        have hR := range_eq_span_of_mem hgJ hr hR1 h1
        rw [← hR] at hR2
        obtain ⟨l, hl⟩ := exists_qsmul_of_mem_span hR2
        rw [← J.mul_qsmul] at hl
        have := congrArg (J.frameCoeff ![e₁, e₂] 1) hl
        rw [c11 he, c10 he] at this
        exact hb (sub_eq_zero.mp this).symm
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · refine isSymplecticReflection_of he hgJ hfin (f := J.qsmul (1 - b) e₂)
        (hnz _ 1 (sub_ne_zero.mpr (Ne.symm hb))) (fun i => ?_) hR2
      fin_cases i
      · exact ⟨0, by simp [hga, ha]⟩
      · exact ⟨1, by simp [hgb, J.sub_qsmul]⟩
    · refine isSymplecticReflection_of he hgJ hfin (f := J.qsmul (1 - a) e₁)
        (hnz _ 0 (sub_ne_zero.mpr (Ne.symm ha))) (fun i => ?_) hR1
      fin_cases i
      · exact ⟨1, by simp [hga, J.sub_qsmul]⟩
      · exact ⟨0, by simp [hgb, hb]⟩

/-- **Antidiagonal symplectic reflections.** A unitary transformation of finite order commuting
with `J` and acting as `e₁ ↦ y e₂`, `e₂ ↦ x e₁` is a symplectic reflection iff `x y = 1`. -/
theorem isSymplecticReflection_iff_of_antidiag {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) (hfin : IsOfFinOrder g) {x y : ℍ}
    (hg1 : g e₁ = J.qsmul y e₂) (hg2 : g e₂ = J.qsmul x e₁) :
    IsSymplecticReflection (linMap g) ↔ x * y = 1 := by
  set f := e₁ - J.qsmul y e₂
  have hfR : f ∈ LinearMap.range (1 - linMap g) := ⟨e₁, by simp [f, hg1]⟩
  have hf0 : f ≠ 0 := fun h => by
    have := congrArg (J.frameCoeff ![e₁, e₂] 0) h
    rw [QuaternionicStructure.IsFrame.coeff_sub, c01 he, QuaternionicStructure.IsFrame.coeff_zero,
      sub_zero, d00 he] at this
    exact one_ne_zero this
  constructor
  · intro hr
    have hR := range_eq_span_of_mem hgJ hr hfR hf0
    have h2 : e₂ - J.qsmul x e₁ ∈ LinearMap.range (1 - linMap g) := ⟨e₂, by simp [hg2]⟩
    rw [← hR] at h2
    obtain ⟨l, hl⟩ := exists_qsmul_of_mem_span h2
    rw [J.qsmul_sub, ← J.mul_qsmul] at hl
    have k0 := congrArg (J.frameCoeff ![e₁, e₂] 0) hl
    have k1 := congrArg (J.frameCoeff ![e₁, e₂] 1) hl
    simp only [QuaternionicStructure.IsFrame.coeff_sub, c00 he, c01 he, c10 he, c11 he,
      d01 he, d11 he, sub_zero, zero_sub] at k0 k1
    -- `-x = l` and `1 = -(l y)`.
    rw [k1, ← k0, neg_mul, neg_neg]
  · intro hxy
    refine isSymplecticReflection_of he hgJ hfin hf0 (fun i => ?_) hfR
    fin_cases i
    · exact ⟨1, by simp [f, hg1]⟩
    · refine ⟨-x, ?_⟩
      show e₂ - g e₂ = J.qsmul (-x) (e₁ - J.qsmul y e₂)
      rw [hg2, J.qsmul_sub, J.neg_qsmul, J.neg_qsmul, ← J.mul_qsmul, hxy, J.one_qsmul]
      abel

end Reflections

/-! ### Cohen's parametrization -/

section Cohen

variable (J) (K H : Subgroup ℍˣ) [(H.subgroupOf K).Normal]

/-- The pairs `(x, y) ∈ K × K` with `y H = α (x H)`. -/
def cohenPairs (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K) : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | ∃ (h1 : p.1 ∈ K) (h2 : p.2 ∈ K),
    (QuotientGroup.mk ⟨p.2, h2⟩ : K ⧸ H.subgroupOf K) = α (QuotientGroup.mk ⟨p.1, h1⟩)}
  one_mem' := ⟨K.one_mem, K.one_mem, by
    rw [show (⟨(1 : ℍˣ × ℍˣ).1, K.one_mem⟩ : K) = 1 from rfl, QuotientGroup.mk_one, map_one]; rfl⟩
  mul_mem' := by
    rintro p q ⟨hp1, hp2, hp⟩ ⟨hq1, hq2, hq⟩
    refine ⟨K.mul_mem hp1 hq1, K.mul_mem hp2 hq2, ?_⟩
    have e1 : (⟨(p * q).2, K.mul_mem hp2 hq2⟩ : K) = ⟨p.2, hp2⟩ * ⟨q.2, hq2⟩ := rfl
    have e2 : (⟨(p * q).1, K.mul_mem hp1 hq1⟩ : K) = ⟨p.1, hp1⟩ * ⟨q.1, hq1⟩ := rfl
    rw [e1, e2, QuotientGroup.mk_mul, QuotientGroup.mk_mul, map_mul, hp, hq]
  inv_mem' := by
    rintro p ⟨hp1, hp2, hp⟩
    refine ⟨K.inv_mem hp1, K.inv_mem hp2, ?_⟩
    have e1 : (⟨p⁻¹.2, K.inv_mem hp2⟩ : K) = (⟨p.2, hp2⟩ : K)⁻¹ := rfl
    have e2 : (⟨p⁻¹.1, K.inv_mem hp1⟩ : K) = (⟨p.1, hp1⟩ : K)⁻¹ := rfl
    rw [e1, e2, QuotientGroup.mk_inv, QuotientGroup.mk_inv, map_inv, hp]

omit [FiniteDimensional ℂ V] in
variable {K H} in
theorem swap_mem_cohenPairs {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hα : ∀ q, α (α q) = q) : ∀ p ∈ cohenPairs K H α, p.swap ∈ cohenPairs K H α := by
  rintro p ⟨hp1, hp2, hp⟩
  refine ⟨hp2, hp1, ?_⟩
  change (QuotientGroup.mk ⟨p.1, hp1⟩ : K ⧸ H.subgroupOf K) = α (QuotientGroup.mk ⟨p.2, hp2⟩)
  rw [hp, hα]

/-- Cohen's group `G(K, H, α)` [Coh80, 2.1] for `H ⊴ K` and an automorphism `α` of `K / H` of
order at most `2`: the unitary transformations commuting with `J` which act as
`e₁ ↦ x e₁, e₂ ↦ y e₂` or as `e₁ ↦ y e₂, e₂ ↦ x e₁` with `x, y ∈ K` and `y H = α (x H)`. -/
def cohenGroup (e₁ e₂ : V) (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K)
    (hα : ∀ q, α (α q) = q) : Subgroup (V ≃ₗᵢ[ℂ] V) :=
  pairGroup J e₁ e₂ (cohenPairs K H α) (swap_mem_cohenPairs hα)

/-- Cohen's set `L_α = {x ∈ K : α (x H) = x⁻¹ H}` [Coh80, 2.1]; the antidiagonal symplectic
reflections of `G(K, H, α)` are the maps `e₁ ↦ x e₂, e₂ ↦ x⁻¹ e₁` with `x⁻¹ ∈ L_α`. -/
def reflSystem (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K) : Set K :=
  {x | α (QuotientGroup.mk x) = QuotientGroup.mk x⁻¹}

end Cohen

omit [FiniteDimensional ℂ V] in
theorem pairGroup_congr {e₁ e₂ : V} {A A' : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {hA' : ∀ p ∈ A', p.swap ∈ A'} (h : A = A') :
    pairGroup J e₁ e₂ A hA = pairGroup J e₁ e₂ A' hA' := by
  subst h; rfl

/-- **Imprimitive symplectic reflection groups of rank two** [Coh80, Theorem 2.2]. A
symplectically irreducible symplectic reflection group with a system of imprimitivity of two
quaternionic lines is `G(K, H, α)` with respect to a quaternionic frame `e₁, e₂` of unit vectors in
the two lines, for a finite group `K` of unit quaternions, a normal subgroup `H` of `K` and an
automorphism `α` of `K / H` of order at most `2` such that `L_α` generates `K`. -/
theorem eq_cohenGroup [Fintype 𝒲] (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) (hn : Fintype.card 𝒲 = 2) :
    ∃ (e₁ e₂ : V) (K H : Subgroup ℍˣ) (_ : (H.subgroupOf K).Normal)
      (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K) (hα : ∀ q, α (α q) = q),
      J.IsFrame ![e₁, e₂] ∧ Finite K ∧ H ≤ K ∧ Subgroup.closure (reflSystem K H α) = ⊤ ∧
      G = cohenGroup J K H e₁ e₂ α hα := by
  classical
  obtain ⟨e, W₁, W₂, A, hA, h12, he, hspan, hW, hreal, hGA⟩ := eq_pairGroup hG hirr h𝒲 h𝒲J hn
  set e₁ := e W₁
  set e₂ := e W₂
  have hfr : J.IsFrame ![e₁, e₂] := by
    have hbij : Function.Bijective ![W₁, W₂] := by
      refine ⟨fun a b h => ?_, fun U => ?_⟩
      · fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> first | exact h12 h | exact h12 h.symm
      · rcases hW U with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have := he.comp_equiv (Equiv.ofBijective _ hbij)
    convert this using 1
    funext k; fin_cases k <;> rfl
  -- Facts about `A`.
  have hswap : ∀ {x y : ℍˣ}, (x, y) ∈ A → (y, x) ∈ A := fun h => hA _ h
  let K : Subgroup ℍˣ := A.map (MonoidHom.fst ℍˣ ℍˣ)
  let H : Subgroup ℍˣ :=
    { carrier := {h | (h, 1) ∈ A}
      one_mem' := A.one_mem
      mul_mem' := fun {a b} ha hb => by
        have := A.mul_mem ha hb
        rwa [show ((a, 1) * (b, 1) : ℍˣ × ℍˣ) = (a * b, 1) by ext <;> simp] at this
      inv_mem' := fun {a} ha => by
        have := A.inv_mem ha
        rwa [show ((a, 1)⁻¹ : ℍˣ × ℍˣ) = (a⁻¹, 1) by ext <;> simp] at this }
  have hmemK : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ K := fun h => ⟨_, h, rfl⟩
  have hmemK2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ K := fun h => hmemK (hswap h)
  have hHK : H ≤ K := fun h hh => hmemK hh
  have hKex : ∀ x ∈ K, ∃ y : ℍˣ, (x, y) ∈ A := by
    rintro x ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  have hpair_mul : ∀ (a b c d : ℍˣ), ((a, b) * (c, d) : ℍˣ × ℍˣ) = (a * c, b * d) :=
    fun _ _ _ _ => rfl
  have hpair_inv : ∀ (a b : ℍˣ), ((a, b)⁻¹ : ℍˣ × ℍˣ) = (a⁻¹, b⁻¹) := fun _ _ => rfl
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ H := by
    intro x y y' h h'
    have := A.mul_mem (A.inv_mem h) h'
    rw [hpair_inv, hpair_mul, inv_mul_cancel] at this
    exact hswap this
  have hN : (H.subgroupOf K).Normal := by
    refine ⟨fun h hh k => ?_⟩
    obtain ⟨y, hy⟩ := hKex k k.2
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    have := A.mul_mem (A.mul_mem hy hh) (A.inv_mem hy)
    rw [hpair_inv, hpair_mul, hpair_mul, mul_one, mul_inv_cancel] at this
    exact this
  -- The map `α`.
  have hchoose : ∀ x : K, ∃ y : K, ((x : ℍˣ), (y : ℍˣ)) ∈ A := fun x => by
    obtain ⟨y, hy⟩ := hKex x x.2
    exact ⟨⟨y, hmemK2 hy⟩, hy⟩
  choose c hc using hchoose
  have hcspec : ∀ (x y : K), ((x : ℍˣ), (y : ℍˣ)) ∈ A →
      (QuotientGroup.mk (c x) : K ⧸ H.subgroupOf K) = QuotientGroup.mk y := by
    intro x y h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact huniq (hc x) h
  let φ : K →* K ⧸ H.subgroupOf K :=
    { toFun := fun x => QuotientGroup.mk (c x)
      map_one' := by
        rw [hcspec 1 1 A.one_mem]; rfl
      map_mul' := fun x y => by
        rw [hcspec (x * y) (c x * c y) (by
          have := A.mul_mem (hc x) (hc y)
          rwa [hpair_mul] at this), QuotientGroup.mk_mul] }
  have hφH : H.subgroupOf K ≤ φ.ker := by
    intro h hh
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (c h) = 1
    rw [hcspec h 1 hh]; rfl
  let α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K := QuotientGroup.lift _ φ hφH
  have hαmk : ∀ x : K, α (QuotientGroup.mk x) = QuotientGroup.mk (c x) := fun x => rfl
  have hα : ∀ q, α (α q) = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => rw [hαmk, hαmk, hcspec (c x) x (hswap (hc x))]
  -- `A` is Cohen's set of pairs.
  have hAeq : cohenPairs K H α = A := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy, hxy⟩
      rw [hαmk, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
      have h1 := hc ⟨x, hx⟩
      have h2 : ((1 : ℍˣ), ((c ⟨x, hx⟩ : K) : ℍˣ)⁻¹ * y) ∈ A := hswap hxy
      have := A.mul_mem h1 h2
      rwa [hpair_mul, mul_one, mul_inv_cancel_left] at this
    · intro h
      exact ⟨hmemK h, hmemK2 h, by rw [hαmk, hcspec ⟨x, hmemK h⟩ ⟨y, hmemK2 h⟩ h]⟩
  have hGc : G = cohenGroup J K H e₁ e₂ α hα := hGA.trans (pairGroup_congr hAeq.symm)
  -- `K` is finite.
  have hfinG : Finite G := hG.1
  have hKfin : Finite K := by
    have hinj : ∀ x : K, ∃ g : G, (g : V ≃ₗᵢ[ℂ] V) e₁ = J.qsmul ((x : ℍˣ) : ℍ) e₁ := fun x => by
      obtain ⟨g, hg, hg1, -⟩ := hreal _ (hc x)
      exact ⟨⟨g, hg⟩, hg1⟩
    choose f hf using hinj
    refine Finite.of_injective f fun x x' hxx' => Subtype.ext (Units.ext ?_)
    have h := (hf x).symm.trans ((congrArg (fun g : G => (g : V ≃ₗᵢ[ℂ] V) e₁) hxx').trans (hf x'))
    exact hfr.qsmul_left_injective (0 : Fin 2) h
  refine ⟨e₁, e₂, K, H, hN, α, hα, hfr, hKfin, hHK, ?_, hGc⟩
  -- `L_α` generates `K`.
  set K₀ := Subgroup.closure (reflSystem K H α)
  have hHL : ∀ h : K, (h : ℍˣ) ∈ H → h ∈ K₀ := fun h hh => by
    refine Subgroup.subset_closure ?_
    change α (QuotientGroup.mk h) = QuotientGroup.mk h⁻¹
    rw [(QuotientGroup.eq_one_iff h).mpr ((Subgroup.mem_subgroupOf).mpr hh), map_one, eq_comm,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact H.inv_mem hh
  let B : Subgroup (ℍˣ × ℍˣ) :=
    { carrier := {p | p ∈ A ∧ ∃ (h1 : p.1 ∈ K) (h2 : p.2 ∈ K), (⟨p.1, h1⟩ : K) ∈ K₀ ∧
        (⟨p.2, h2⟩ : K) ∈ K₀}
      one_mem' := ⟨A.one_mem, K.one_mem, K.one_mem, K₀.one_mem, K₀.one_mem⟩
      mul_mem' := by
        rintro p q ⟨hp, hp1, hp2, hp1', hp2'⟩ ⟨hq, hq1, hq2, hq1', hq2'⟩
        exact ⟨A.mul_mem hp hq, K.mul_mem hp1 hq1, K.mul_mem hp2 hq2, K₀.mul_mem hp1' hq1',
          K₀.mul_mem hp2' hq2'⟩
      inv_mem' := by
        rintro p ⟨hp, hp1, hp2, hp1', hp2'⟩
        exact ⟨A.inv_mem hp, K.inv_mem hp1, K.inv_mem hp2, K₀.inv_mem hp1', K₀.inv_mem hp2'⟩ }
  have hB : ∀ p ∈ B, p.swap ∈ B := by
    rintro p ⟨hp, hp1, hp2, hp1', hp2'⟩
    exact ⟨hA p hp, hp2, hp1, hp2', hp1'⟩
  have hfin : ∀ g ∈ G, IsOfFinOrder g := fun g hg => G.subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨g, hg⟩ : G))
  have hGB : G ≤ pairGroup J e₁ e₂ B hB := by
    rw [← hG.2.2, Subgroup.closure_le]
    rintro r ⟨hrG, hr⟩
    have hrA := hGA ▸ hrG
    obtain ⟨hrJ, ⟨x, y⟩, hp, hform⟩ := hrA
    refine ⟨hrJ, (x, y), ⟨hp, hmemK hp, hmemK2 hp, ?_⟩, hform⟩
    rcases hform with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases (isSymplecticReflection_iff_of_diag hfr hrJ (hfin r hrG) h1 h2).mp hr with
        ⟨hx1, -⟩ | ⟨-, hy1⟩
      · have hx : x = 1 := Units.ext hx1
        subst hx
        exact ⟨K₀.one_mem, hHL _ (hswap hp)⟩
      · have hy : y = 1 := Units.ext hy1
        subst hy
        exact ⟨hHL _ hp, K₀.one_mem⟩
    · have hxy := (isSymplecticReflection_iff_of_antidiag hfr hrJ (hfin r hrG) h1 h2).mp hr
      have hyx : y = x⁻¹ := Units.ext (by rw [Units.val_inv_eq_inv_val]; exact
        (eq_inv_of_mul_eq_one_right hxy))
      subst hyx
      have hxL : (⟨x, hmemK hp⟩ : K) ∈ K₀ := Subgroup.subset_closure (by
        change α (QuotientGroup.mk _) = QuotientGroup.mk _
        rw [hαmk, hcspec _ ⟨x⁻¹, hmemK2 hp⟩ hp]; rfl)
      exact ⟨hxL, K₀.inv_mem hxL⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨g, hg, hg1, hg2⟩ := hreal _ (hc x)
  obtain ⟨-, ⟨x', y'⟩, ⟨-, hx'1, -, hx'K, -⟩, hform⟩ := hGB hg
  rcases hform with ⟨h1, -⟩ | ⟨h1, -⟩
  · have := hg1.symm.trans h1
    have hxx : ((x : ℍˣ) : ℍ) = (x' : ℍ) := hfr.qsmul_left_injective 0 (by simpa using this)
    have : x = ⟨x', hx'1⟩ := Subtype.ext (Units.ext hxx)
    rw [this]; exact hx'K
  · exfalso
    have := congrArg (J.frameCoeff ![e₁, e₂] 0) (hg1.symm.trans h1)
    rw [c00 hfr, c01 hfr] at this
    exact Units.ne_zero _ this

/-! ### The groups `G(K, H, α)` -/

section Converse

variable {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
  {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}

omit [FiniteDimensional ℂ V] in
/-- `|{(x, y) ∈ K × K : y H = α (x H)}| = |K| |H|`. -/
theorem card_cohenPairs (hHK : H ≤ K) : Nat.card (cohenPairs K H α) = Nat.card K * Nat.card H := by
  let f : cohenPairs K H α →* K :=
    { toFun := fun p => ⟨(p : ℍˣ × ℍˣ).1, p.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (α (QuotientGroup.mk x))
    exact ⟨⟨((x : ℍˣ), (y : ℍˣ)), x.2, y.2, by simpa using hy⟩, rfl⟩
  have hker : Nat.card f.ker = Nat.card H := by
    refine Nat.card_congr
      { toFun := fun p => ⟨((p : cohenPairs K H α) : ℍˣ × ℍˣ).2, ?_⟩
        invFun := fun h => ⟨⟨((1 : ℍˣ), (h : ℍˣ)), K.one_mem, hHK h.2, ?_⟩, ?_⟩
        left_inv := fun p => ?_
        right_inv := fun h => rfl }
    · obtain ⟨⟨⟨x, y⟩, hx, hy, hxy⟩, hp⟩ := p
      have hx1 : x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hp)
      subst hx1
      have : (QuotientGroup.mk ⟨y, hy⟩ : K ⧸ H.subgroupOf K) = 1 := by
        rw [hxy, show (⟨(1 : ℍˣ), hx⟩ : K) = 1 from rfl, QuotientGroup.mk_one, map_one]
      exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (⟨y, hy⟩ : K)).mp this)
    · rw [show (⟨(1 : ℍˣ), K.one_mem⟩ : K) = 1 from rfl, QuotientGroup.mk_one, map_one]
      exact (QuotientGroup.eq_one_iff (⟨h, hHK h.2⟩ : K)).mpr (Subgroup.mem_subgroupOf.mpr h.2)
    · exact MonoidHom.mem_ker.mpr rfl
    · obtain ⟨⟨⟨x, y⟩, hx, hy, hxy⟩, hp⟩ := p
      have hx1 : x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hp)
      subst hx1
      rfl
  rw [← Subgroup.card_ker_mul_card_range f, f.range_eq_top_of_surjective hsurj, Subgroup.card_top, hker,
    mul_comm]

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂]) [Finite K]
include hfr

omit [FiniteDimensional ℂ V] in
/-- The diagonal and antidiagonal elements of `G(K, H, α)`: for `(x, y)` with `y H = α (x H)`,
the transformations `e₁ ↦ x e₁, e₂ ↦ y e₂` and `e₁ ↦ y e₂, e₂ ↦ x e₁`. -/
theorem exists_cohenElems (p : cohenPairs K H α) :
    (∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧
      g e₁ = J.qsmul ((p : ℍˣ × ℍˣ).1 : ℍ) e₁ ∧ g e₂ = J.qsmul ((p : ℍˣ × ℍˣ).2 : ℍ) e₂) ∧
    (∃ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) ∧
      g e₁ = J.qsmul ((p : ℍˣ × ℍˣ).2 : ℍ) e₂ ∧ g e₂ = J.qsmul ((p : ℍˣ × ℍˣ).1 : ℍ) e₁) := by
  obtain ⟨⟨x, y⟩, hx, hy, -⟩ := p
  have n1 := norm_eq_one_of_mem (⟨x, hx⟩ : K)
  have n2 := norm_eq_one_of_mem (⟨y, hy⟩ : K)
  have hd : ∀ i, ‖(![(x : ℍ), (y : ℍ)] i)‖ = 1 := fun i => by fin_cases i <;> simpa
  have hd' : ∀ i, ‖(![(y : ℍ), (x : ℍ)] i)‖ = 1 := fun i => by fin_cases i <;> simpa
  have hf := hfr.qsmul_perm 1 hd
  have hf' := hfr.qsmul_perm (Equiv.swap 0 1) hd'
  refine ⟨⟨hfr.map hf, hfr.map_comm hf, ?_, ?_⟩, ⟨hfr.map hf', hfr.map_comm hf', ?_, ?_⟩⟩
  · simpa using hfr.map_apply hf 0
  · simpa using hfr.map_apply hf 1
  · simpa using hfr.map_apply hf' 0
  · simpa using hfr.map_apply hf' 1

omit [FiniteDimensional ℂ V] in
/-- **Order of `G(K, H, α)`** [Coh80, 2.1]: `|G(K, H, α)| = 2 |K| |H|`. -/
theorem card_cohenGroup (hHK : H ≤ K) (hα : ∀ q, α (α q) = q) :
    Finite (cohenGroup J K H e₁ e₂ α hα) ∧
      Nat.card (cohenGroup J K H e₁ e₂ α hα) = 2 * (Nat.card K * Nat.card H) := by
  classical
  choose D hDJ hD1 hD2 using fun p : cohenPairs K H α => (exists_cohenElems hfr p).1
  choose T hTJ hT1 hT2 using fun p : cohenPairs K H α => (exists_cohenElems hfr p).2
  let Φ : cohenPairs K H α × Bool → cohenGroup J K H e₁ e₂ α hα := fun pb =>
    match pb with
    | (p, false) => ⟨D p, hDJ p, p, p.2, Or.inl ⟨hD1 p, hD2 p⟩⟩
    | (p, true) => ⟨T p, hTJ p, p, p.2, Or.inr ⟨hT1 p, hT2 p⟩⟩
  have hext : ∀ {g g' : V ≃ₗᵢ[ℂ] V}, (∀ x, J (g x) = g (J x)) → (∀ x, J (g' x) = g' (J x)) →
      g e₁ = g' e₁ → g e₂ = g' e₂ → g = g' := fun hg hg' h1 h2 =>
    LinearIsometryEquiv.ext (hfr.ext_of_comm hg hg' (fun i => by fin_cases i <;> simpa))
  have hpair : ∀ {p q : cohenPairs K H α}, ((p : ℍˣ × ℍˣ).1 : ℍ) = (q : ℍˣ × ℍˣ).1 →
      ((p : ℍˣ × ℍˣ).2 : ℍ) = (q : ℍˣ × ℍˣ).2 → p = q := fun h1 h2 =>
    Subtype.ext (Prod.ext (Units.ext h1) (Units.ext h2))
  have hunit : ∀ (a : ℍˣ) (b : ℍ), J.qsmul (a : ℍ) e₁ ≠ J.qsmul b e₂ := fun a b h => by
    have := congrArg (J.frameCoeff ![e₁, e₂] 0) h
    rw [c00 hfr, c01 hfr] at this
    exact a.ne_zero this
  have hinj : Function.Injective Φ := by
    rintro ⟨p, _ | _⟩ ⟨q, _ | _⟩ h <;> have h' := congrArg Subtype.val h <;> simp only [Φ] at h'
    · have e1 := congrArg (fun g : V ≃ₗᵢ[ℂ] V => J.frameCoeff ![e₁, e₂] 0 (g e₁)) h'
      have e2 := congrArg (fun g : V ≃ₗᵢ[ℂ] V => J.frameCoeff ![e₁, e₂] 1 (g e₂)) h'
      simp only [hD1, hD2, c00 hfr, c11 hfr] at e1 e2
      rw [hpair e1 e2]
    · exact absurd (by rw [← hD1 p, h', hT1 q]) (hunit _ _)
    · exact absurd (by rw [← hD1 q, ← h', hT1 p]) (hunit _ _)
    · have e1 := congrArg (fun g : V ≃ₗᵢ[ℂ] V => J.frameCoeff ![e₁, e₂] 0 (g e₂)) h'
      have e2 := congrArg (fun g : V ≃ₗᵢ[ℂ] V => J.frameCoeff ![e₁, e₂] 1 (g e₁)) h'
      simp only [hT1, hT2, c00 hfr, c11 hfr] at e1 e2
      rw [hpair e1 e2]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hgJ, p, hp, h | h⟩
    · exact ⟨(⟨p, hp⟩, false), Subtype.ext (hext (hDJ _) hgJ (by rw [hD1, h.1]) (by rw [hD2, h.2]))⟩
    · exact ⟨(⟨p, hp⟩, true), Subtype.ext (hext (hTJ _) hgJ (by rw [hT1, h.1]) (by rw [hT2, h.2]))⟩
  have hbij : Function.Bijective Φ := ⟨hinj, hsurj⟩
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHK)
  have hfin : Finite (cohenPairs K H α) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_cohenPairs hHK]
    exact mul_ne_zero Nat.card_pos.ne' (Nat.card_pos (α := H)).ne'
  refine ⟨Finite.of_surjective Φ hsurj, ?_⟩
  rw [← Nat.card_eq_of_bijective Φ hbij, Nat.card_prod, card_cohenPairs hHK,
    show Nat.card Bool = 2 by simp, mul_comm]

/-- **`G(K, H, α)` is a symplectic reflection group if `L_α` generates `K`** [Coh80, 2.1]. -/
theorem isSymplecticReflectionGroup_cohenGroup (hHK : H ≤ K)
    (hα : ∀ q, α (α q) = q) (hgen : Subgroup.closure (reflSystem K H α) = ⊤) :
    IsSymplecticReflectionGroup J (cohenGroup J K H e₁ e₂ α hα) := by
  classical
  set G := cohenGroup J K H e₁ e₂ α hα
  obtain ⟨hGfin, -⟩ := card_cohenGroup hfr hHK hα
  set C := Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)}
  have hCG : C ≤ G := (Subgroup.closure_le _).mpr fun g hg => hg.1
  have hfin : ∀ g ∈ G, IsOfFinOrder g := fun g hg =>
    G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : G))
  have hext : ∀ {g g' : V ≃ₗᵢ[ℂ] V}, (∀ x, J (g x) = g (J x)) → (∀ x, J (g' x) = g' (J x)) →
      g e₁ = g' e₁ → g e₂ = g' e₂ → g = g' := fun hg hg' h1 h2 =>
    LinearIsometryEquiv.ext (hfr.ext_of_comm hg hg' (fun i => by fin_cases i <;> simpa))
  have hcomm : ∀ g ∈ G, ∀ x, J (g x) = g (J x) := fun g hg => hg.1
  have hmk : ∀ (x y : ℍˣ) (hx : x ∈ K) (hy : y ∈ K),
      (QuotientGroup.mk ⟨y, hy⟩ : K ⧸ H.subgroupOf K) = α (QuotientGroup.mk ⟨x, hx⟩) →
      ((x, y) : ℍˣ × ℍˣ) ∈ cohenPairs K H α := fun x y hx hy h => ⟨hx, hy, h⟩
  -- The swap `t : e₁ ↦ e₂, e₂ ↦ e₁`.
  obtain ⟨t, htJ, ht1, ht2⟩ := (exists_cohenElems hfr (⟨1, (cohenPairs K H α).one_mem⟩ :
    cohenPairs K H α)).2
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, J.one_qsmul] at ht1 ht2
  have htG : t ∈ G := ⟨htJ, 1, (cohenPairs K H α).one_mem, Or.inr ⟨by simpa using ht1,
    by simpa using ht2⟩⟩
  have htC : t ∈ C := Subgroup.subset_closure ⟨htG, (isSymplecticReflection_iff_of_antidiag hfr
    htJ (hfin t htG) (x := 1) (y := 1) (by simpa using ht1) (by simpa using ht2)).mpr (mul_one 1)⟩
  -- Diagonal elements `diag(1, h)`, `h ∈ H`.
  have hdiagH : ∀ h ∈ H, ∃ g ∈ C, (∀ x, J (g x) = g (J x)) ∧ g e₁ = e₁ ∧
      g e₂ = J.qsmul (h : ℍ) e₂ := by
    intro h hh
    have hp : ((1, h) : ℍˣ × ℍˣ) ∈ cohenPairs K H α := hmk 1 h K.one_mem (hHK hh) (by
      rw [show (⟨(1 : ℍˣ), K.one_mem⟩ : K) = 1 from rfl, QuotientGroup.mk_one, map_one]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hh))
    obtain ⟨g, hgJ, hg1, hg2⟩ := (exists_cohenElems hfr ⟨_, hp⟩).1
    simp only [Units.val_one, J.one_qsmul] at hg1 hg2
    have hgG : g ∈ G := ⟨hgJ, _, hp, Or.inl ⟨by simpa using hg1, hg2⟩⟩
    refine ⟨g, ?_, hgJ, hg1, hg2⟩
    by_cases h1 : h = 1
    · have : g = 1 := hext hgJ (fun _ => rfl) (by simpa using hg1) (by simp [hg2, h1])
      rw [this]; exact C.one_mem
    · refine Subgroup.subset_closure ⟨hgG, (isSymplecticReflection_iff_of_diag hfr hgJ
        (hfin g hgG) (a := 1) (b := h) (by simpa using hg1) hg2).mpr (Or.inl ⟨rfl, ?_⟩)⟩
      exact fun h' => h1 (Units.ext h')
  -- The subgroup of first diagonal entries realized in `C`.
  let S : Subgroup ℍˣ :=
    { carrier := {x | ∃ g ∈ C, ∃ y : ℍ, g e₁ = J.qsmul (x : ℍ) e₁ ∧ g e₂ = J.qsmul y e₂}
      one_mem' := ⟨1, C.one_mem, 1, by simp, by simp⟩
      mul_mem' := by
        rintro x x' ⟨g, hg, y, hg1, hg2⟩ ⟨g', hg', y', hg'1, hg'2⟩
        refine ⟨g' * g, C.mul_mem hg' hg, y * y', ?_, ?_⟩
        · change g' (g e₁) = _
          rw [hg1, J.map_qsmul g' (hcomm g' (hCG hg')), hg'1, ← J.mul_qsmul, Units.val_mul]
        · change g' (g e₂) = _
          rw [hg2, J.map_qsmul g' (hcomm g' (hCG hg')), hg'2, ← J.mul_qsmul]
      inv_mem' := by
        rintro x ⟨g, hg, y, hg1, hg2⟩
        have hy : y ≠ 0 := fun h0 => by
          have h := congrArg norm hg2
          rw [h0, J.zero_qsmul, norm_zero, LinearIsometryEquiv.norm_map] at h
          have h2 : ‖e₂‖ = 1 := by simpa using hfr.norm_eq 1
          rw [h2] at h; exact one_ne_zero h
        have hginv : ∀ (q : ℍ) (v w : V), q ≠ 0 → g v = J.qsmul q w → g⁻¹ w = J.qsmul q⁻¹ v := by
          intro q v w hq h
          apply g.injective
          rw [show g (g⁻¹ w) = w by simp [LinearIsometryEquiv.coe_inv],
            J.map_qsmul g (hcomm g (hCG hg)), h, ← J.mul_qsmul, inv_mul_cancel₀ hq, J.one_qsmul]
        refine ⟨g⁻¹, C.inv_mem hg, y⁻¹, ?_, hginv y _ _ hy hg2⟩
        rw [Units.val_inv_eq_inv_val]
        exact hginv _ _ _ x.ne_zero hg1 }
  have hLS : ∀ x : K, x ∈ reflSystem K H α → (x : ℍˣ) ∈ S := by
    intro x hx
    have hp : (((x : ℍˣ), ((x⁻¹ : K) : ℍˣ)) : ℍˣ × ℍˣ) ∈ cohenPairs K H α :=
      ⟨x.2, (x⁻¹).2, hx.symm⟩
    obtain ⟨r, hrJ, hr1, hr2⟩ := (exists_cohenElems hfr ⟨_, hp⟩).2
    have hrG : r ∈ G := ⟨hrJ, _, hp, Or.inr ⟨hr1, hr2⟩⟩
    have hrC : r ∈ C := Subgroup.subset_closure ⟨hrG, (isSymplecticReflection_iff_of_antidiag hfr
      hrJ (hfin r hrG) hr1 hr2).mpr (by simp)⟩
    refine ⟨r * t, C.mul_mem hrC htC, ((x⁻¹ : K) : ℍˣ), ?_, ?_⟩
    · change r (t e₁) = _; rw [ht1, hr2]
    · change r (t e₂) = _; rw [ht2, hr1]
  have hKS : ∀ x : K, (x : ℍˣ) ∈ S := by
    intro x
    have hx : x ∈ Subgroup.closure (reflSystem K H α) := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact hLS y hy
    | one => exact S.one_mem
    | mul y z _ _ hy hz => exact S.mul_mem hy hz
    | inv y _ hy => exact S.inv_mem hy
  have hunit : ∀ (a b : ℍ), a ≠ 0 → J.qsmul a e₁ ≠ J.qsmul b e₂ := fun a b ha h => by
    have := congrArg (J.frameCoeff ![e₁, e₂] 0) h
    rw [c00 hfr, c01 hfr] at this; exact ha this
  -- Every diagonal element of `G` lies in `C`.
  have hdiag : ∀ p ∈ cohenPairs K H α, ∀ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) →
      g e₁ = J.qsmul (p.1 : ℍ) e₁ → g e₂ = J.qsmul (p.2 : ℍ) e₂ → g ∈ C := by
    rintro p ⟨hp1, hp2, hp⟩ g hgJ h1 h2
    obtain ⟨g₀, hg₀, y₀, hg₀1, -⟩ := hKS ⟨p.1, hp1⟩
    obtain ⟨hg₀J, p₀, ⟨hq1, hq2, hq⟩, hg₀p⟩ := hCG hg₀
    rcases hg₀p with ⟨k1, k2⟩ | ⟨k1, -⟩
    swap
    · exact absurd (hg₀1.symm.trans k1) (hunit _ _ (Units.ne_zero _))
    have hx₀ : p₀.1 = p.1 := Units.ext (hfr.qsmul_left_injective 0
      (by simpa using k1.symm.trans hg₀1))
    have hmem : p₀.2⁻¹ * p.2 ∈ H := by
      have heq : (QuotientGroup.mk ⟨p₀.2, hq2⟩ : K ⧸ H.subgroupOf K) =
          QuotientGroup.mk ⟨p.2, hp2⟩ := by
        rw [hq, hp]; congr 2; exact Subtype.ext hx₀
      exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq)
    obtain ⟨d, hd, hdJ, hd1, hd2⟩ := hdiagH _ hmem
    have hdg₀J : ∀ x, J ((d * g₀) x) = (d * g₀) (J x) := fun x => by
      change J (d (g₀ x)) = d (g₀ (J x)); rw [hdJ, hg₀J]
    have : g = d * g₀ := hext hgJ hdg₀J
      (by change _ = d (g₀ e₁); rw [h1, k1, J.map_qsmul d hdJ, hd1, hx₀])
      (by change _ = d (g₀ e₂); rw [h2, k2, J.map_qsmul d hdJ, hd2, ← J.mul_qsmul,
        ← Units.val_mul, mul_inv_cancel_left])
    rw [this]; exact C.mul_mem hd hg₀
  refine ⟨hGfin, hcomm, le_antisymm hCG fun g hg => ?_⟩
  obtain ⟨hgJ, p, hp, h | h⟩ := hg
  · exact hdiag p hp g hgJ h.1 h.2
  · have hgtJ : ∀ x, J ((g * t) x) = (g * t) (J x) := fun x => by
      change J (g (t x)) = g (t (J x)); rw [hgJ, htJ]
    have hgt : g * t ∈ C := hdiag p hp _ hgtJ
      (by change g (t e₁) = _; rw [ht1, h.2]) (by change g (t e₂) = _; rw [ht2, h.1])
    have : g = g * t * t⁻¹ := by group
    rw [this]; exact C.mul_mem hgt (C.inv_mem htC)

omit [FiniteDimensional ℂ V] [Finite K] hfr in
private theorem eq_one_or_neg_of_mul_self {q : ℍ} (h : q * q = 1) : q = 1 ∨ q = -1 := by
  have : (q - 1) * (q + 1) = 0 := by rw [sub_mul, mul_add, mul_add, h]; noncomm_ring
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

omit [FiniteDimensional ℂ V] in
/-- **Irreducibility of `G(K, H, α)`** [Coh80, 2.1]. If `L_α` generates `K` and `K ≠ C₁, C₂`,
then `G(K, H, α)` is symplectically irreducible. -/
theorem isSymplecticallyIrreducible_cohenGroup (hα : ∀ q, α (α q) = q)
    (hgen : Subgroup.closure (reflSystem K H α) = ⊤) (hK : ∃ x ∈ K, x ≠ 1 ∧ x ≠ -1) :
    IsSymplecticallyIrreducible J (linMaps (cohenGroup J K H e₁ e₂ α hα : Set (V ≃ₗᵢ[ℂ] V))) := by
  classical
  set G := cohenGroup J K H e₁ e₂ α hα
  intro E hEJ hE
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  right
  have hEinv : ∀ g ∈ G, ∀ v ∈ E, g v ∈ E := fun g hg v hv => hE _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  have hEq : ∀ (q : ℍ) v, v ∈ E → J.qsmul q v ∈ E := fun q v hv => by
    rw [J.qsmul_def]; exact E.add_mem (E.smul_mem _ hv) (E.smul_mem _ (hEJ v hv))
  have hsum : ∀ w : V, w = J.qsmul (J.frameCoeff ![e₁, e₂] 0 w) e₁ +
      J.qsmul (J.frameCoeff ![e₁, e₂] 1 w) e₂ := fun w => by
    have := hfr.sum_coeff_qsmul w
    rw [Fin.sum_univ_two] at this
    simpa using this.symm
  -- The swap.
  obtain ⟨t, htJ, ht1, ht2⟩ := (exists_cohenElems hfr (⟨1, (cohenPairs K H α).one_mem⟩ :
    cohenPairs K H α)).2
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, J.one_qsmul] at ht1 ht2
  have htG : t ∈ G := ⟨htJ, 1, (cohenPairs K H α).one_mem, Or.inr ⟨by simpa using ht1,
    by simpa using ht2⟩⟩
  -- If some `d e₂ ≠ 0` lies in `E`, then `E = V`.
  have htop : ∀ d : ℍ, d ≠ 0 → J.qsmul d e₂ ∈ E → E = ⊤ := by
    intro d hd hdE
    have h2 : e₂ ∈ E := by
      have := hEq d⁻¹ _ hdE
      rwa [← J.mul_qsmul, inv_mul_cancel₀ hd, J.one_qsmul] at this
    have h1 : e₁ ∈ E := by rw [← ht2]; exact hEinv t htG _ h2
    refine eq_top_iff.mpr fun w _ => ?_
    rw [hsum w]
    exact E.add_mem (hEq _ _ h1) (hEq _ _ h2)
  by_contra hne
  have hkill : ∀ d : ℍ, J.qsmul d e₂ ∈ E → d = 0 := fun d hd => by
    by_contra h; exact hne (htop d h hd)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  set a := J.frameCoeff ![e₁, e₂] 0 v
  set b := J.frameCoeff ![e₁, e₂] 1 v
  have hvab : v = J.qsmul a e₁ + J.qsmul b e₂ := hsum v
  have htv : t v = J.qsmul b e₁ + J.qsmul a e₂ := by
    rw [hvab, map_add, J.map_qsmul t htJ, J.map_qsmul t htJ, ht1, ht2, add_comm]
  have hb : b ≠ 0 := fun hb0 => by
    have ha : a ≠ 0 := fun ha0 => hv0 (by rw [hvab, ha0, hb0]; simp)
    apply ha
    apply hkill
    have := hEinv t htG v hv
    rwa [htv, hb0, J.zero_qsmul, zero_add] at this
  have ha : a ≠ 0 := by
    intro ha0
    apply hb
    apply hkill
    have h := hv
    rwa [hvab, ha0, J.zero_qsmul, zero_add] at h
  -- The key computation: `w - c v` for `w = c' e₁ + d e₂`.
  have hdiff : ∀ (c d : ℍ), J.qsmul (c * a) e₁ + J.qsmul d e₂ ∈ E → d = c * b := by
    intro c d hw
    have hcv := hEq c v hv
    rw [hvab, J.qsmul_add, ← J.mul_qsmul, ← J.mul_qsmul] at hcv
    have := E.sub_mem hw hcv
    rw [add_sub_add_left_eq_sub, ← J.sub_qsmul] at this
    exact sub_eq_zero.mp (hkill _ this)
  -- From the swap: `(a⁻¹ b)² = 1`.
  have hq : (a⁻¹ * b) * (a⁻¹ * b) = 1 := by
    have h := hdiff (b * a⁻¹) a (by
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, ← htv]; exact hEinv t htG v hv)
    calc (a⁻¹ * b) * (a⁻¹ * b) = a⁻¹ * (b * a⁻¹ * b) := by noncomm_ring
      _ = 1 := by rw [← h, inv_mul_cancel₀ ha]
  -- From `diag(x, x⁻¹)`, `x ∈ L_α`: `x² = 1`.
  have hL : ∀ x : K, x ∈ reflSystem K H α → (x : ℍˣ) = 1 ∨ (x : ℍˣ) = -1 := by
    intro x hx
    have hp : (((x : ℍˣ), ((x⁻¹ : K) : ℍˣ)) : ℍˣ × ℍˣ) ∈ cohenPairs K H α :=
      ⟨x.2, (x⁻¹).2, hx.symm⟩
    obtain ⟨g, hgJ, hg1, hg2⟩ := (exists_cohenElems hfr ⟨_, hp⟩).1
    have hgG : g ∈ G := ⟨hgJ, _, hp, Or.inl ⟨hg1, hg2⟩⟩
    have hgv : g v = J.qsmul (a * ((x : ℍˣ) : ℍ)) e₁ + J.qsmul (b * ((x⁻¹ : K) : ℍˣ)) e₂ := by
      rw [hvab, map_add, J.map_qsmul g hgJ, J.map_qsmul g hgJ, hg1, hg2, ← J.mul_qsmul,
        ← J.mul_qsmul]
    have h := hdiff (a * ((x : ℍˣ) : ℍ) * a⁻¹) _ (by
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, ← hgv]; exact hEinv g hgG v hv)
    -- `x⁻¹ = q⁻¹ x q` with `q = a⁻¹ b = ±1`, so `x⁻¹ = x`.
    have hxinv : (((x⁻¹ : K) : ℍˣ) : ℍ) = ((x : ℍˣ) : ℍ)⁻¹ := by
      simp [Units.val_inv_eq_inv_val]
    have hx0 : ((x : ℍˣ) : ℍ) ≠ 0 := Units.ne_zero _
    have hconj : ((x : ℍˣ) : ℍ)⁻¹ = (a⁻¹ * b)⁻¹ * ((x : ℍˣ) : ℍ) * (a⁻¹ * b) := by
      rw [hxinv] at h
      rw [mul_inv_rev, inv_inv]
      calc ((x : ℍˣ) : ℍ)⁻¹ = b⁻¹ * (b * ((x : ℍˣ) : ℍ)⁻¹) := by rw [inv_mul_cancel_left₀ hb]
        _ = _ := by rw [h]; noncomm_ring
    have hxx : ((x : ℍˣ) : ℍ) * ((x : ℍˣ) : ℍ) = 1 := by
      rcases eq_one_or_neg_of_mul_self hq with h1 | h1 <;> rw [h1] at hconj <;>
        simp at hconj <;> have h' := mul_inv_cancel₀ hx0 <;> rwa [hconj] at h'
    rcases eq_one_or_neg_of_mul_self hxx with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by simp [h1]))
  -- Hence `K ⊆ {±1}`.
  let S : Subgroup K :=
    { carrier := {x | (x : ℍˣ) = 1 ∨ (x : ℍˣ) = -1}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro x y hx hy
        change ((x : ℍˣ) * y = 1 ∨ (x : ℍˣ) * y = -1)
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> simp
      inv_mem' := by
        rintro x hx
        change ((x : ℍˣ)⁻¹ = 1 ∨ (x : ℍˣ)⁻¹ = -1)
        rcases hx with hx | hx <;> rw [hx] <;> simp }
  have hKS : Subgroup.closure (reflSystem K H α) ≤ S := (Subgroup.closure_le _).mpr hL
  rw [hgen] at hKS
  obtain ⟨x, hxK, hx1, hx2⟩ := hK
  rcases hKS (Subgroup.mem_top (⟨x, hxK⟩ : K)) with h | h
  · exact hx1 h
  · exact hx2 h

end Converse

/-! ### Change of frame -/

section FrameChange

omit [FiniteDimensional ℂ V]

/-- Conjugation of the two entries of a pair by `r` and `s`. -/
def conjPair (r s : ℍˣ) : ℍˣ × ℍˣ →* ℍˣ × ℍˣ :=
  (MulAut.conj r).toMonoidHom.prodMap (MulAut.conj s).toMonoidHom

theorem conjPair_apply (r s : ℍˣ) (p : ℍˣ × ℍˣ) :
    conjPair r s p = (r * p.1 * r⁻¹, s * p.2 * s⁻¹) := rfl

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

theorem isFrame_scale {r s : ℍˣ} (hr : ‖(r : ℍ)‖ = 1) (hs : ‖(s : ℍ)‖ = 1) :
    J.IsFrame ![J.qsmul (r : ℍ) e₁, J.qsmul (s : ℍ) e₂] := by
  have hd : ∀ i, ‖(![(r : ℍ), (s : ℍ)] i)‖ = 1 := fun i => by fin_cases i <;> simpa
  have := hfr.qsmul_perm 1 hd
  convert this using 1
  funext i; fin_cases i <;> rfl

omit hfr in
/-- **Change of frame.** Replacing the frame `e₁, e₂` by `r e₁, s e₂` replaces the pairs `(x, y)`
by `(r x r⁻¹, s y s⁻¹)`, provided `(r⁻¹ s, s⁻¹ r) ∈ A`. -/
theorem pairGroup_scale {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) (r s : ℍˣ)
    (hu : ((r⁻¹ * s, s⁻¹ * r) : ℍˣ × ℍˣ) ∈ A) :
    pairGroup J e₁ e₂ A hA = pairGroup J (J.qsmul (r : ℍ) e₁) (J.qsmul (s : ℍ) e₂)
      (A.map (conjPair r s)) (by
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨(r⁻¹ * s, s⁻¹ * r) * p.swap * (r⁻¹ * s, s⁻¹ * r)⁻¹,
          A.mul_mem (A.mul_mem hu (hA p hp)) (A.inv_mem hu), ?_⟩
        refine Prod.ext ?_ ?_ <;>
          simp only [conjPair_apply, Prod.swap, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
            Prod.snd_inv] <;> group) := by
  have hq : ∀ (g : V ≃ₗᵢ[ℂ] V), (∀ x, J (g x) = g (J x)) → ∀ (q : ℍ) v,
      g (J.qsmul q v) = J.qsmul q (g v) := fun g hg => J.map_qsmul g hg
  have hcancel : ∀ (a b : ℍˣ) (v : V), J.qsmul ((a * b * a⁻¹ : ℍˣ) : ℍ) (J.qsmul (a : ℍ) v) =
      J.qsmul (a : ℍ) (J.qsmul (b : ℍ) v) := fun a b v => by
    rw [← J.mul_qsmul, ← J.mul_qsmul, ← Units.val_mul, ← Units.val_mul]; congr 2; group
  have hcancel' : ∀ (a b c : ℍˣ) (v : V), J.qsmul ((a * b * c⁻¹ : ℍˣ) : ℍ) (J.qsmul (c : ℍ) v) =
      J.qsmul (a : ℍ) (J.qsmul (b : ℍ) v) := fun a b c v => by
    rw [← J.mul_qsmul, ← J.mul_qsmul, ← Units.val_mul, ← Units.val_mul]; congr 2; group
  have hinj : ∀ (a : ℍˣ) (v w : V), J.qsmul (a : ℍ) v = J.qsmul (a : ℍ) w → v = w :=
    fun a v w h => by
      have := congrArg (J.qsmul ((a⁻¹ : ℍˣ) : ℍ)) h
      rwa [← J.mul_qsmul, ← J.mul_qsmul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        J.one_qsmul, J.one_qsmul] at this
  ext g
  constructor
  · rintro ⟨hgJ, p, hp, h | h⟩
    · refine ⟨hgJ, conjPair r s p, ⟨p, hp, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · rw [hq g hgJ, h.1, conjPair_apply, hcancel]
      · rw [hq g hgJ, h.2, conjPair_apply, hcancel]
    · refine ⟨hgJ, conjPair r s ((r⁻¹ * s, s⁻¹ * r) * p), ⟨_, A.mul_mem hu hp, rfl⟩,
        Or.inr ⟨?_, ?_⟩⟩
      · rw [hq g hgJ, h.1, conjPair_apply, Prod.snd_mul, ← J.mul_qsmul, ← J.mul_qsmul,
          ← Units.val_mul, ← Units.val_mul]
        congr 2; group
      · rw [hq g hgJ, h.2, conjPair_apply, Prod.fst_mul, ← J.mul_qsmul, ← J.mul_qsmul,
          ← Units.val_mul, ← Units.val_mul]
        congr 2; group
  · rintro ⟨hgJ, _, ⟨p, hp, rfl⟩, h | h⟩
    · refine ⟨hgJ, p, hp, Or.inl ⟨?_, ?_⟩⟩
      · apply hinj r; rw [← hq g hgJ, h.1, conjPair_apply, hcancel]
      · apply hinj s; rw [← hq g hgJ, h.2, conjPair_apply, hcancel]
    · refine ⟨hgJ, (s⁻¹ * r, r⁻¹ * s) * p, A.mul_mem (by simpa using A.inv_mem hu) hp,
        Or.inr ⟨?_, ?_⟩⟩
      · apply hinj r
        rw [← hq g hgJ, h.1, conjPair_apply, Prod.snd_mul, ← J.mul_qsmul, ← J.mul_qsmul,
          ← Units.val_mul, ← Units.val_mul]
        congr 2; group
      · apply hinj s
        rw [← hq g hgJ, h.2, conjPair_apply, Prod.fst_mul, ← J.mul_qsmul, ← J.mul_qsmul,
          ← Units.val_mul, ← Units.val_mul]
        congr 2; group

omit hfr in
/-- Conjugation by a transformation `w` commuting with `J` and mapping the frame `e` to the
frame `f` maps `G(A)` in the frame `e` to `G(A)` in the frame `f`. -/
theorem mem_pairGroup_conj_iff {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {f₁ f₂ : V}
    {w : V ≃ₗᵢ[ℂ] V} (hw : ∀ x, J (w x) = w (J x)) (hw₁ : w e₁ = f₁) (hw₂ : w e₂ = f₂)
    (g : V ≃ₗᵢ[ℂ] V) :
    w * g * w⁻¹ ∈ pairGroup J f₁ f₂ A hA ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  have hww : ∀ v, w⁻¹ (w v) = v := w.symm_apply_apply
  have hw' : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  have hcomm : (∀ x, J ((w * g * w⁻¹) x) = (w * g * w⁻¹) (J x)) ↔ ∀ x, J (g x) = g (J x) := by
    constructor
    · intro h x
      have := h (w x)
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at this
      rw [hww, hw, hw x, hww] at this
      exact w.injective this
    · intro h x
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [hw, h, hw']
  have he₁ : w⁻¹ f₁ = e₁ := by rw [← hw₁, hww]
  have he₂ : w⁻¹ f₂ = e₂ := by rw [← hw₂, hww]
  have hval : ∀ v, (w * g * w⁻¹) (w v) = w (g v) := fun v => by
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hww]
  have hinj : ∀ v v', w v = w v' → v = v' := fun v v' h => w.injective h
  constructor
  · rintro ⟨hJ, p, hp, h | h⟩
    have hgJ := hcomm.mp hJ
    · refine ⟨hgJ, p, hp, Or.inl ⟨hinj _ _ ?_, hinj _ _ ?_⟩⟩
      · rw [← hval, hw₁, h.1, J.map_qsmul w hw, hw₁]
      · rw [← hval, hw₂, h.2, J.map_qsmul w hw, hw₂]
    · have hgJ := hcomm.mp hJ
      refine ⟨hgJ, p, hp, Or.inr ⟨hinj _ _ ?_, hinj _ _ ?_⟩⟩
      · rw [← hval, hw₁, h.1, J.map_qsmul w hw, hw₂]
      · rw [← hval, hw₂, h.2, J.map_qsmul w hw, hw₁]
  · rintro ⟨hgJ, p, hp, h | h⟩
    · refine ⟨hcomm.mpr hgJ, p, hp, Or.inl ⟨?_, ?_⟩⟩
      · rw [← hw₁, hval, h.1, J.map_qsmul w hw]
      · rw [← hw₂, hval, h.2, J.map_qsmul w hw]
    · refine ⟨hcomm.mpr hgJ, p, hp, Or.inr ⟨?_, ?_⟩⟩
      · rw [← hw₁, hval, h.1, J.map_qsmul w hw, hw₂]
      · rw [← hw₂, hval, h.2, J.map_qsmul w hw, hw₁]

/-- **Conjugacy of `G(A)` under a change of frame** [Coh80, Lemma 2.4]. If `(r⁻¹ s, s⁻¹ r) ∈ A`
for unit quaternions `r, s`, then `G(A)` is conjugate, by a transformation commuting with `J`, to
`G(A')` with `A' = {(r x r⁻¹, s y s⁻¹) : (x, y) ∈ A}`, in the same frame. -/
theorem exists_conj_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {r s : ℍˣ}
    (hr : ‖(r : ℍ)‖ = 1) (hs : ‖(s : ℍ)‖ = 1) (hu : ((r⁻¹ * s, s⁻¹ * r) : ℍˣ × ℍˣ) ∈ A)
    (hA' : ∀ p ∈ A.map (conjPair r s), p.swap ∈ A.map (conjPair r s)) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (A.map (conjPair r s)) hA' ↔
        g ∈ pairGroup J e₁ e₂ A hA := by
  have hf := isFrame_scale hfr hr hs
  -- `w` maps the frame `r e₁, s e₂` to `e₁, e₂`.
  refine ⟨hf.map hfr, hf.map_comm hfr, fun g => ?_⟩
  rw [mem_pairGroup_conj_iff hA' (hf.map_comm hfr) (by simpa using hf.map_apply hfr 0)
    (by simpa using hf.map_apply hfr 1), pairGroup_scale hA r s hu]

omit hfr in
/-- **Every swap-invariant group of pairs is Cohen's `(K, H, α)`.** For a subgroup `A` of
`ℍˣ × ℍˣ` invariant under exchanging the factors, let `K` be its first projection and `H` the set
of `h` with `(h, 1) ∈ A`. Then `H ⊴ K`, and `A = {(x, y) : y H = α (x H)}` for an automorphism
`α` of `K / H` of order at most `2`. -/
theorem exists_cohenPairs_eq (A : Subgroup (ℍˣ × ℍˣ)) (hA : ∀ p ∈ A, p.swap ∈ A) :
    ∃ (H : Subgroup ℍˣ) (_ : (H.subgroupOf (A.map (MonoidHom.fst ℍˣ ℍˣ))).Normal)
      (α : A.map (MonoidHom.fst ℍˣ ℍˣ) ⧸ H.subgroupOf (A.map (MonoidHom.fst ℍˣ ℍˣ)) →*
        A.map (MonoidHom.fst ℍˣ ℍˣ) ⧸ H.subgroupOf (A.map (MonoidHom.fst ℍˣ ℍˣ)))
      (_ : ∀ q, α (α q) = q),
      H ≤ A.map (MonoidHom.fst ℍˣ ℍˣ) ∧ (∀ h, h ∈ H ↔ (h, 1) ∈ A) ∧
        cohenPairs (A.map (MonoidHom.fst ℍˣ ℍˣ)) H α = A := by
  classical
  have hswap : ∀ {x y : ℍˣ}, (x, y) ∈ A → (y, x) ∈ A := fun h => hA _ h
  set K : Subgroup ℍˣ := A.map (MonoidHom.fst ℍˣ ℍˣ)
  let H : Subgroup ℍˣ :=
    { carrier := {h | (h, 1) ∈ A}
      one_mem' := A.one_mem
      mul_mem' := fun {a b} ha hb => by
        have := A.mul_mem ha hb
        rwa [show ((a, 1) * (b, 1) : ℍˣ × ℍˣ) = (a * b, 1) by ext <;> simp] at this
      inv_mem' := fun {a} ha => by
        have := A.inv_mem ha
        rwa [show ((a, 1)⁻¹ : ℍˣ × ℍˣ) = (a⁻¹, 1) by ext <;> simp] at this }
  have hmemK : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ K := fun h => ⟨_, h, rfl⟩
  have hmemK2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ K := fun h => hmemK (hswap h)
  have hHK : H ≤ K := fun h hh => hmemK hh
  have hKex : ∀ x ∈ K, ∃ y : ℍˣ, (x, y) ∈ A := by
    rintro x ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  have hpair_mul : ∀ (a b c d : ℍˣ), ((a, b) * (c, d) : ℍˣ × ℍˣ) = (a * c, b * d) :=
    fun _ _ _ _ => rfl
  have hpair_inv : ∀ (a b : ℍˣ), ((a, b)⁻¹ : ℍˣ × ℍˣ) = (a⁻¹, b⁻¹) := fun _ _ => rfl
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ H := by
    intro x y y' h h'
    have := A.mul_mem (A.inv_mem h) h'
    rw [hpair_inv, hpair_mul, inv_mul_cancel] at this
    exact hswap this
  have hN : (H.subgroupOf K).Normal := by
    refine ⟨fun h hh k => ?_⟩
    obtain ⟨y, hy⟩ := hKex k k.2
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    have := A.mul_mem (A.mul_mem hy hh) (A.inv_mem hy)
    rw [hpair_inv, hpair_mul, hpair_mul, mul_one, mul_inv_cancel] at this
    exact this
  have hchoose : ∀ x : K, ∃ y : K, ((x : ℍˣ), (y : ℍˣ)) ∈ A := fun x => by
    obtain ⟨y, hy⟩ := hKex x x.2
    exact ⟨⟨y, hmemK2 hy⟩, hy⟩
  choose c hc using hchoose
  have hcspec : ∀ (x y : K), ((x : ℍˣ), (y : ℍˣ)) ∈ A →
      (QuotientGroup.mk (c x) : K ⧸ H.subgroupOf K) = QuotientGroup.mk y := by
    intro x y h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact huniq (hc x) h
  let φ : K →* K ⧸ H.subgroupOf K :=
    { toFun := fun x => QuotientGroup.mk (c x)
      map_one' := by
        rw [hcspec 1 1 A.one_mem]; rfl
      map_mul' := fun x y => by
        rw [hcspec (x * y) (c x * c y) (by
          have := A.mul_mem (hc x) (hc y)
          rwa [hpair_mul] at this), QuotientGroup.mk_mul] }
  have hφH : H.subgroupOf K ≤ φ.ker := by
    intro h hh
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (c h) = 1
    rw [hcspec h 1 hh]; rfl
  let α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K := QuotientGroup.lift _ φ hφH
  have hαmk : ∀ x : K, α (QuotientGroup.mk x) = QuotientGroup.mk (c x) := fun x => rfl
  have hα : ∀ q, α (α q) = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => rw [hαmk, hαmk, hcspec (c x) x (hswap (hc x))]
  refine ⟨H, hN, α, hα, hHK, fun h => Iff.rfl, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy, hxy⟩
    rw [hαmk, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
    have h1 := hc ⟨x, hx⟩
    have h2 : ((1 : ℍˣ), ((c ⟨x, hx⟩ : K) : ℍˣ)⁻¹ * y) ∈ A := hswap hxy
    have := A.mul_mem h1 h2
    rwa [hpair_mul, mul_one, mul_inv_cancel_left] at this
  · intro h
    exact ⟨hmemK h, hmemK2 h, by rw [hαmk, hcspec ⟨x, hmemK h⟩ ⟨y, hmemK2 h⟩ h]⟩

omit hfr in
/-- `exists_cohenPairs_eq` with a prescribed first projection `K`. -/
theorem exists_cohenPairs_eq_of (A : Subgroup (ℍˣ × ℍˣ)) (hA : ∀ p ∈ A, p.swap ∈ A)
    (K : Subgroup ℍˣ) (hK : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) :
    ∃ (H : Subgroup ℍˣ) (_ : (H.subgroupOf K).Normal)
      (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K) (_ : ∀ q, α (α q) = q),
      H ≤ K ∧ (∀ h, h ∈ H ↔ (h, 1) ∈ A) ∧ cohenPairs K H α = A := by
  subst hK
  exact exists_cohenPairs_eq A hA

omit hfr in
theorem map_fst_cohenPairs {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} :
    (cohenPairs K H α).map (MonoidHom.fst ℍˣ ℍˣ) = K := by
  ext x
  constructor
  · rintro ⟨p, ⟨h1, -, -⟩, rfl⟩; exact h1
  · intro hx
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (α (QuotientGroup.mk ⟨x, hx⟩))
    exact ⟨(x, y), ⟨hx, y.2, by simpa using hy⟩, rfl⟩

/-- **Conjugating `K`** [Coh80, Lemma 2.4(i)]. For a unit quaternion `r`, the group `G(K, H, α)`
is conjugate, by a transformation commuting with `J`, to a group `G(r K r⁻¹, H', α')` in the same
frame, whose pairs are the `(r x r⁻¹, r y r⁻¹)` with `y H = α (x H)`. -/
theorem exists_conj_cohenGroup {K H : Subgroup ℍˣ} [Finite K] [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} (hα : ∀ q, α (α q) = q) {r : ℍˣ}
    (hr : ‖(r : ℍ)‖ = 1) :
    ∃ (H' : Subgroup ℍˣ) (_ : (H'.subgroupOf (K.map (MulAut.conj r).toMonoidHom)).Normal)
      (α' : K.map (MulAut.conj r).toMonoidHom ⧸ H'.subgroupOf (K.map (MulAut.conj r).toMonoidHom)
        →* K.map (MulAut.conj r).toMonoidHom ⧸
          H'.subgroupOf (K.map (MulAut.conj r).toMonoidHom))
      (hα' : ∀ q, α' (α' q) = q),
      cohenPairs (K.map (MulAut.conj r).toMonoidHom) H' α' =
        (cohenPairs K H α).map (conjPair r r) ∧
      ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
        w * g * w⁻¹ ∈ cohenGroup J (K.map (MulAut.conj r).toMonoidHom) H' e₁ e₂ α' hα' ↔
          g ∈ cohenGroup J K H e₁ e₂ α hα := by
  set A := cohenPairs K H α
  have hA := swap_mem_cohenPairs hα
  have hu : ((r⁻¹ * r, r⁻¹ * r) : ℍˣ × ℍˣ) ∈ A := by
    rw [inv_mul_cancel]; exact A.one_mem
  have hA' : ∀ p ∈ A.map (conjPair r r), p.swap ∈ A.map (conjPair r r) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.swap, hA p hp, rfl⟩
  have hfst : (A.map (conjPair r r)).map (MonoidHom.fst ℍˣ ℍˣ) =
      K.map (MulAut.conj r).toMonoidHom := by
    rw [Subgroup.map_map, ← map_fst_cohenPairs (K := K) (H := H) (α := α), Subgroup.map_map]
    rfl
  obtain ⟨H', hN, α', hα', -, -, hAeq⟩ := exists_cohenPairs_eq_of (A.map (conjPair r r)) hA' _ hfst
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hA hr hr hu hA'
  refine ⟨H', hN, α', hα', hAeq, w, hw, fun g => ?_⟩
  rw [cohenGroup, pairGroup_congr (hA' := hA') hAeq, hwg]
  rfl

omit hfr in
/-- Cohen's `c_s α`: `α` followed by conjugation with `s H`. -/
def cohenTwist {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
    (α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K) (s : K) :
    K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K :=
  (MulAut.conj (QuotientGroup.mk s : K ⧸ H.subgroupOf K)).toMonoidHom.comp α

omit hfr in
theorem cohenTwist_involutive {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} (hα : ∀ q, α (α q) = q) {s : K}
    (hs : s ∈ reflSystem K H α) : ∀ q, cohenTwist α s (cohenTwist α s q) = q := by
  intro q
  have hs' : α (QuotientGroup.mk s) = (QuotientGroup.mk s)⁻¹ := by
    rw [hs, QuotientGroup.mk_inv]
  simp only [cohenTwist, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply, map_mul, map_inv, hα, hs', inv_inv]
  group

/-- **Twisting `α`** [Coh80, Lemma 2.4(ii)]. For `s ∈ L_α`, the group `G(K, H, α)` is conjugate,
by a transformation commuting with `J`, to `G(K, H, c_s α)`. -/
theorem exists_conj_cohenGroup_twist {K H : Subgroup ℍˣ} [Finite K] [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} (hα : ∀ q, α (α q) = q) {s : K}
    (hs : s ∈ reflSystem K H α) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ cohenGroup J K H e₁ e₂ (cohenTwist α s) (cohenTwist_involutive hα hs) ↔
        g ∈ cohenGroup J K H e₁ e₂ α hα := by
  set A := cohenPairs K H α
  have hA := swap_mem_cohenPairs hα
  have hu : (((1 : ℍˣ)⁻¹ * s, (s : ℍˣ)⁻¹ * 1) : ℍˣ × ℍˣ) ∈ A := by
    refine ⟨by simp, by simp, ?_⟩
    have e1 : (⟨((1 : ℍˣ)⁻¹ * s, (s : ℍˣ)⁻¹ * 1).1, by simp⟩ : K) = s :=
      Subtype.ext (by simp)
    have e2 : (⟨((1 : ℍˣ)⁻¹ * s, (s : ℍˣ)⁻¹ * 1).2, by simp⟩ : K) = s⁻¹ :=
      Subtype.ext (by simp)
    rw [e1, e2]; exact hs.symm
  have hAeq : A.map (conjPair 1 s) = cohenPairs K H (cohenTwist α s) := by
    ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, ⟨hx, hy, hxy⟩, h⟩
      simp only [conjPair_apply, one_mul, inv_one, mul_one, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hx, K.mul_mem (K.mul_mem s.2 hy) (K.inv_mem s.2), ?_⟩
      have : (⟨(s : ℍˣ) * y * (s : ℍˣ)⁻¹, K.mul_mem (K.mul_mem s.2 hy) (K.inv_mem s.2)⟩ : K) =
          s * ⟨y, hy⟩ * s⁻¹ := rfl
      rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hxy]
      rfl
    · rintro ⟨hx, hz, hxz⟩
      have hy : (s : ℍˣ)⁻¹ * z * s ∈ K := K.mul_mem (K.mul_mem (K.inv_mem s.2) hz) s.2
      refine ⟨(x, (s : ℍˣ)⁻¹ * z * s), ⟨hx, hy, ?_⟩, ?_⟩
      · have : (⟨(s : ℍˣ)⁻¹ * z * s, hy⟩ : K) = s⁻¹ * ⟨z, hz⟩ * s := rfl
        rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        change _ = α _
        rw [show (QuotientGroup.mk ⟨z, hz⟩ : K ⧸ H.subgroupOf K) = _ from hxz]
        simp only [cohenTwist, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
          Function.comp_apply, MulAut.conj_apply]
        group
      · simp only [conjPair_apply, one_mul, inv_one, mul_one]
        congr 1; group
  have hA' : ∀ p ∈ A.map (conjPair 1 s), p.swap ∈ A.map (conjPair 1 s) := by
    rw [hAeq]; exact swap_mem_cohenPairs (cohenTwist_involutive hα hs)
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hA (r := 1) (s := s) (by simp)
    (norm_eq_one_of_mem s) hu hA'
  refine ⟨w, hw, fun g => ?_⟩
  rw [cohenGroup, ← pairGroup_congr (hA := hA') hAeq, hwg]
  rfl

omit hfr in
theorem inner_qsmul_eq_zero {u w : V} (h1 : ⟪u, w⟫_ℂ = 0) (h2 : ⟪J u, w⟫_ℂ = 0) (q : ℍ) :
    ⟪J.qsmul q u, w⟫_ℂ = 0 ∧ ⟪J (J.qsmul q u), w⟫_ℂ = 0 := by
  rw [J.qsmul_def]
  refine ⟨by rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp, ?_⟩
  rw [J.map_add, J.map_smul, J.map_smul, J.map_map, inner_add_left, inner_smul_left,
    inner_smul_left, inner_neg_left, h1, h2]
  simp

/-- If a unitary transformation commuting with `J` maps `e i` into the quaternionic line of `e k`,
then `g (e j)`, `j ≠ i`, has no `e k`-coordinate. -/
theorem coeff_eq_zero_of_apply {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {i j k : Fin 2}
    (hij : i ≠ j) {c : ℍ} (hc : c ≠ 0) (hg : g (![e₁, e₂] i) = J.qsmul c (![e₁, e₂] k)) :
    J.frameCoeff ![e₁, e₂] k (g (![e₁, e₂] j)) = 0 := by
  set u := g (![e₁, e₂] i)
  have h1 : ⟪u, g (![e₁, e₂] j)⟫_ℂ = 0 := by
    rw [LinearIsometryEquiv.inner_map_map]; exact hfr.inner_ne hij
  have h2 : ⟪J u, g (![e₁, e₂] j)⟫_ℂ = 0 := by
    rw [hgJ, LinearIsometryEquiv.inner_map_map]; exact hfr.inner_map i j
  have hk : ![e₁, e₂] k = J.qsmul c⁻¹ u := by
    rw [hg, ← J.mul_qsmul, inv_mul_cancel₀ hc, J.one_qsmul]
  obtain ⟨h3, h4⟩ := inner_qsmul_eq_zero h1 h2 c⁻¹
  rw [← hk] at h3 h4
  apply quaternion_ext_fst_snd
  · rw [QuaternionicStructure.IsFrame.fst_coeff, h3]; simp
  · rw [QuaternionicStructure.IsFrame.snd_coeff, h4]; simp

omit hfr in
theorem norm_eq_one_of_mem_pairs {A : Subgroup (ℍˣ × ℍˣ)} (hfin : ∀ p ∈ A, IsOfFinOrder p)
    {p : ℍˣ × ℍˣ} (hp : p ∈ A) : ‖(p.1 : ℍ)‖ = 1 ∧ ‖(p.2 : ℍ)‖ = 1 := by
  obtain ⟨n, hn, hpn⟩ := (isOfFinOrder_iff_pow_eq_one).mp (hfin p hp)
  have h1 : (p.1 : ℍ) ^ n = 1 := by
    have := map_pow (MonoidHom.fst ℍˣ ℍˣ) p n
    rw [hpn, map_one] at this
    rw [← Units.val_pow_eq_pow_val]; exact (congrArg Units.val this).symm
  have h2 : (p.2 : ℍ) ^ n = 1 := by
    have := map_pow (MonoidHom.snd ℍˣ ℍˣ) p n
    rw [hpn, map_one] at this
    rw [← Units.val_pow_eq_pow_val]; exact (congrArg Units.val this).symm
  have n1 := congrArg norm h1
  have n2 := congrArg norm h2
  rw [norm_pow, norm_one] at n1 n2
  exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp n1,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp n2⟩

/-- The diagonal element `diag(x, y)` of `G(A)` for `(x, y) ∈ A`. -/
theorem exists_diag_mem {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) {p : ℍˣ × ℍˣ} (hp : p ∈ A) :
    ∃ g ∈ pairGroup J e₁ e₂ A hA, g e₁ = J.qsmul (p.1 : ℍ) e₁ ∧ g e₂ = J.qsmul (p.2 : ℍ) e₂ := by
  obtain ⟨n1, n2⟩ := norm_eq_one_of_mem_pairs hfin hp
  have hd : ∀ i, ‖(![(p.1 : ℍ), (p.2 : ℍ)] i)‖ = 1 := fun i => by fin_cases i <;> simpa
  have hf := hfr.qsmul_perm 1 hd
  have h1 : hfr.map hf e₁ = J.qsmul (p.1 : ℍ) e₁ := by simpa using hfr.map_apply hf 0
  have h2 : hfr.map hf e₂ = J.qsmul (p.2 : ℍ) e₂ := by simpa using hfr.map_apply hf 1
  exact ⟨hfr.map hf, ⟨hfr.map_comm hf, p, hp, Or.inl ⟨h1, h2⟩⟩, h1, h2⟩

/-- The pair of a diagonal element of `G(A)`. -/
theorem mem_of_diag_mem {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A} {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ pairGroup J e₁ e₂ A hA) {x y : ℍ} (hx : x ≠ 0) (h1 : g e₁ = J.qsmul x e₁)
    (h2 : g e₂ = J.qsmul y e₂) : ∃ p ∈ A, (p.1 : ℍ) = x ∧ (p.2 : ℍ) = y := by
  obtain ⟨-, p, hp, h | h⟩ := hg
  · refine ⟨p, hp, ?_, ?_⟩
    · exact hfr.qsmul_left_injective 0 (by simpa using h.1.symm.trans h1)
    · exact hfr.qsmul_left_injective 1 (by simpa using h.2.symm.trans h2)
  · exfalso
    have := congrArg (J.frameCoeff ![e₁, e₂] 0) (h1.symm.trans h.1)
    have e0 := hfr.coeff_qsmul 0 0 x
    have e1 := hfr.coeff_qsmul 0 1 (p.2 : ℍ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Fin.zero_eq_one_iff] at e0 e1
    rw [e0, e1] at this
    exact hx this

theorem eq_qsmul_add_qsmul (v : V) :
    v = J.qsmul (J.frameCoeff ![e₁, e₂] 0 v) e₁ + J.qsmul (J.frameCoeff ![e₁, e₂] 1 v) e₂ := by
  have := hfr.sum_coeff_qsmul v
  rw [Fin.sum_univ_two] at this
  simpa using this.symm

/-- **Monomial conjugation** [Coh80, Lemma 2.4(iii), first case]. If `g` commutes with `J`,
maps `e₁` into its quaternionic line and conjugates `G(A)` to `G(A')`, then
`A' = {(r x r⁻¹, s y s⁻¹) : (x, y) ∈ A}` for some unit quaternions `r, s`. -/
theorem exists_eq_map_of_conj_diag {A A' : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {hA' : ∀ p ∈ A', p.swap ∈ A'} (hfin : ∀ p ∈ A, IsOfFinOrder p)
    (hfin' : ∀ p ∈ A', IsOfFinOrder p) {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    {a : ℍ} (ha : a ≠ 0) (hg1 : g e₁ = J.qsmul a e₁)
    (hconj : ∀ k, g * k * g⁻¹ ∈ pairGroup J e₁ e₂ A' hA' ↔ k ∈ pairGroup J e₁ e₂ A hA) :
    ∃ r s : ℍˣ, A' = A.map (conjPair r s) := by
  have hc0 : J.frameCoeff ![e₁, e₂] 0 (g e₂) = 0 :=
    coeff_eq_zero_of_apply hfr hgJ (i := 0) (j := 1) (k := 0) (by decide) ha (by simpa using hg1)
  set b := J.frameCoeff ![e₁, e₂] 1 (g e₂)
  have hg2 : g e₂ = J.qsmul b e₂ := by
    conv_lhs => rw [eq_qsmul_add_qsmul hfr (g e₂)]
    rw [hc0, J.zero_qsmul, zero_add]
  have hb : b ≠ 0 := fun h => by
    have h' := congrArg norm hg2
    rw [h, J.zero_qsmul, norm_zero, LinearIsometryEquiv.norm_map] at h'
    have : ‖e₂‖ = 1 := by simpa using hfr.norm_eq 1
    rw [this] at h'; exact one_ne_zero h'
  have hgJ' : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
    change J (g.symm x) = g.symm (J x)
    apply g.injective
    rw [← hgJ, g.apply_symm_apply, g.apply_symm_apply]
  have hginv : ∀ (c : ℍ) (v : V), c ≠ 0 → g v = J.qsmul c v → g⁻¹ v = J.qsmul c⁻¹ v := by
    intro c v hc h
    apply g.injective
    rw [show g (g⁻¹ v) = v from g.apply_symm_apply v, J.map_qsmul g hgJ, h, ← J.mul_qsmul,
      inv_mul_cancel₀ hc, J.one_qsmul]
  have hgi1 := hginv a e₁ ha hg1
  have hgi2 := hginv b e₂ hb hg2
  refine ⟨(Units.mk0 a ha)⁻¹, (Units.mk0 b hb)⁻¹, ?_⟩
  ext ⟨x', y'⟩
  constructor
  · intro hp'
    obtain ⟨D', hD', hD'1, hD'2⟩ := exists_diag_mem hfr hA' hfin' hp'
    have hD'J := hD'.1
    have hk : g * (g⁻¹ * D' * g) * g⁻¹ = D' := by group
    have hkG : g⁻¹ * D' * g ∈ pairGroup J e₁ e₂ A hA := (hconj _).mp (by rw [hk]; exact hD')
    have hk1 : (g⁻¹ * D' * g) e₁ = J.qsmul (a * x' * a⁻¹) e₁ := by
      change g⁻¹ (D' (g e₁)) = _
      rw [hg1, J.map_qsmul D' hD'J, hD'1, J.map_qsmul _ hgJ', J.map_qsmul _ hgJ', hgi1,
        ← J.mul_qsmul, ← J.mul_qsmul]
    have hk2 : (g⁻¹ * D' * g) e₂ = J.qsmul (b * y' * b⁻¹) e₂ := by
      change g⁻¹ (D' (g e₂)) = _
      rw [hg2, J.map_qsmul D' hD'J, hD'2, J.map_qsmul _ hgJ', J.map_qsmul _ hgJ', hgi2,
        ← J.mul_qsmul, ← J.mul_qsmul]
    obtain ⟨q, hq, hq1, hq2⟩ := mem_of_diag_mem hfr hkG
      (mul_ne_zero (mul_ne_zero ha (Units.ne_zero _)) (inv_ne_zero ha)) hk1 hk2
    refine ⟨q, hq, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · simp only [conjPair_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        hq1]
      simp [mul_assoc, ha]
    · simp only [conjPair_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
        hq2]
      simp [mul_assoc, hb]
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨D, hD, hD1, hD2⟩ := exists_diag_mem hfr hA hfin hq
    have hDJ := hD.1
    have hm := (hconj D).mpr hD
    have hm1 : (g * D * g⁻¹) e₁ = J.qsmul (a⁻¹ * q.1 * a) e₁ := by
      change g (D (g⁻¹ e₁)) = _
      rw [hgi1, J.map_qsmul D hDJ, hD1, J.map_qsmul g hgJ, J.map_qsmul g hgJ, hg1, ← J.mul_qsmul,
        ← J.mul_qsmul]
    have hm2 : (g * D * g⁻¹) e₂ = J.qsmul (b⁻¹ * q.2 * b) e₂ := by
      change g (D (g⁻¹ e₂)) = _
      rw [hgi2, J.map_qsmul D hDJ, hD2, J.map_qsmul g hgJ, J.map_qsmul g hgJ, hg2, ← J.mul_qsmul,
        ← J.mul_qsmul]
    obtain ⟨p', hp', hp'1, hp'2⟩ := mem_of_diag_mem hfr hm
      (mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (Units.ne_zero _)) ha) hm1 hm2
    have : p' = (x', y') := by
      rw [← hqp]
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · simp [conjPair_apply, Units.val_inv_eq_inv_val, hp'1]
      · simp [conjPair_apply, Units.val_inv_eq_inv_val, hp'2]
    rw [← this]; exact hp'

theorem coeffs_eq {u v u' v' : ℍ}
    (h : J.qsmul u e₁ + J.qsmul v e₂ = J.qsmul u' e₁ + J.qsmul v' e₂) : u = u' ∧ v = v' := by
  have h0 := congrArg (J.frameCoeff ![e₁, e₂] 0) h
  have h1 := congrArg (J.frameCoeff ![e₁, e₂] 1) h
  simp only [QuaternionicStructure.IsFrame.coeff_add, c00 hfr, c01 hfr, c10 hfr, c11 hfr, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- The swap `e₁ ↦ e₂, e₂ ↦ e₁` lies in `G(A)`. -/
theorem exists_swap_mem {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) :
    ∃ t ∈ pairGroup J e₁ e₂ A hA, t e₁ = e₂ ∧ t e₂ = e₁ := by
  have hd : ∀ i, ‖(![(1 : ℍ), (1 : ℍ)] i)‖ = 1 := fun i => by fin_cases i <;> simp
  have hf := hfr.qsmul_perm (Equiv.swap 0 1) hd
  have h1 : hfr.map hf e₁ = e₂ := by simpa using hfr.map_apply hf 0
  have h2 : hfr.map hf e₂ = e₁ := by simpa using hfr.map_apply hf 1
  exact ⟨hfr.map hf, ⟨hfr.map_comm hf, 1, A.one_mem, Or.inr ⟨by simpa using h1,
    by simpa using h2⟩⟩, h1, h2⟩

/-- **Conjugate groups `G(A)`** [Coh80, Lemmas 2.3 and 2.4(iii), corrected]. Let `g` commute
with `J` and conjugate `G(A)` to `G(A')`. Then `A' = {(r x r⁻¹, s y s⁻¹) : (x, y) ∈ A}` for some
unit quaternions `r, s` (in particular, the first projections `K` and `K'` are conjugate), or
`H = {h : (h, 1) ∈ A}` is contained in `{±1}`. -/
theorem conj_pairGroup_cases {A A' : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {hA' : ∀ p ∈ A', p.swap ∈ A'} (hfin : ∀ p ∈ A, IsOfFinOrder p)
    (hfin' : ∀ p ∈ A', IsOfFinOrder p) {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hconj : ∀ k, g * k * g⁻¹ ∈ pairGroup J e₁ e₂ A' hA' ↔ k ∈ pairGroup J e₁ e₂ A hA) :
    (∃ r s : ℍˣ, A' = A.map (conjPair r s)) ∨ ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1 := by
  set c₀ := J.frameCoeff ![e₁, e₂] 0 (g e₁)
  set c₁ := J.frameCoeff ![e₁, e₂] 1 (g e₁)
  set d₀ := J.frameCoeff ![e₁, e₂] 0 (g e₂)
  set d₁ := J.frameCoeff ![e₁, e₂] 1 (g e₂)
  have hge1 : g e₁ = J.qsmul c₀ e₁ + J.qsmul c₁ e₂ := eq_qsmul_add_qsmul hfr (g e₁)
  have hge2 : g e₂ = J.qsmul d₀ e₁ + J.qsmul d₁ e₂ := eq_qsmul_add_qsmul hfr (g e₂)
  have hne : ∀ (v : V), ‖v‖ = 1 → ∀ (u w : ℍ), v = J.qsmul u e₁ + J.qsmul w e₂ → u = 0 → w ≠ 0 :=
    fun v hv u w h hu hw => by
      rw [hu, hw, J.zero_qsmul, J.zero_qsmul, add_zero] at h
      rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hne' : ∀ (v : V), ‖v‖ = 1 → ∀ (u w : ℍ), v = J.qsmul u e₁ + J.qsmul w e₂ → w = 0 →
      u ≠ 0 := fun v hv u w h hw hu => hne v hv u w h hu hw
  have hn1 : ‖g e₁‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simpa using hfr.norm_eq 0
  have hn2 : ‖g e₂‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simpa using hfr.norm_eq 1
  by_cases hc1 : c₁ = 0
  · left
    refine exists_eq_map_of_conj_diag hfr hfin hfin' hgJ (hne' _ hn1 _ _ hge1 hc1) ?_ hconj
    rw [hge1, hc1, J.zero_qsmul, add_zero]
  by_cases hc0 : c₀ = 0
  · left
    obtain ⟨t, ht, ht1, ht2⟩ := exists_swap_mem hfr hA'
    have htJ := ht.1
    have hg₂J : ∀ x, J ((t * g) x) = (t * g) (J x) := fun x => by
      change J (t (g x)) = t (g (J x)); rw [htJ, hgJ]
    refine exists_eq_map_of_conj_diag hfr (hA := hA) (hA' := hA') hfin hfin' hg₂J (a := c₁) hc1 ?_
      fun k => ?_
    · change t (g e₁) = _
      rw [hge1, hc0, J.zero_qsmul, zero_add, J.map_qsmul t htJ, ht2]
    · rw [← hconj k]
      constructor
      · intro h
        have := (pairGroup J e₁ e₂ A' hA').mul_mem
          ((pairGroup J e₁ e₂ A' hA').mul_mem ((pairGroup J e₁ e₂ A' hA').inv_mem ht) h) ht
        convert this using 1; group
      · intro h
        have := (pairGroup J e₁ e₂ A' hA').mul_mem
          ((pairGroup J e₁ e₂ A' hA').mul_mem ht h) ((pairGroup J e₁ e₂ A' hA').inv_mem ht)
        convert this using 1; group
  right
  intro h hh
  by_contra hpm
  rw [not_or] at hpm
  have hd₀ : d₀ ≠ 0 := fun hd₀ => by
    have hd₁ := hne _ hn2 _ _ hge2 hd₀
    apply hc1
    exact coeff_eq_zero_of_apply hfr hgJ (i := 1) (j := 0) (k := 1) (by decide) hd₁
      (by simpa [hd₀] using hge2)
  have hd₁ : d₁ ≠ 0 := fun hd₁ => by
    apply hc0
    exact coeff_eq_zero_of_apply hfr hgJ (i := 1) (j := 0) (k := 0) (by decide) hd₀
      (by simpa [hd₁] using hge2)
  -- `D = diag(h, 1)` and its conjugate `D'`.
  obtain ⟨D, hD, hD1, hD2⟩ := exists_diag_mem hfr hA hfin hh
  simp only [Units.val_one, J.one_qsmul] at hD2
  have hDJ := hD.1
  have hD' := (hconj D).mpr hD
  have hgi : g⁻¹ (g e₂) = e₂ := g.symm_apply_apply e₂
  have hD'g : (g * D * g⁻¹) (g e₂) = g e₂ := by
    change g (D (g⁻¹ (g e₂))) = _; rw [hgi, hD2]
  obtain ⟨hD'J, p', hp', hform⟩ := hD'
  set D' := g * D * g⁻¹
  -- `D' = 1` or `D'² = 1`; either way `D² = 1`.
  have hsq : D' * D' = 1 := by
    rcases hform with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hD'g
      rw [hge2, map_add, J.map_qsmul _ hD'J, J.map_qsmul _ hD'J, h1, h2, ← J.mul_qsmul,
        ← J.mul_qsmul] at this
      obtain ⟨e1, e2⟩ := coeffs_eq hfr this
      have hp1 : (p'.1 : ℍ) = 1 := by
        have := congrArg (d₀⁻¹ * ·) e1
        simpa [← mul_assoc, inv_mul_cancel₀ hd₀] using this
      have hp2 : (p'.2 : ℍ) = 1 := by
        have := congrArg (d₁⁻¹ * ·) e2
        simpa [← mul_assoc, inv_mul_cancel₀ hd₁] using this
      have hD'1 : D' = 1 := LinearIsometryEquiv.ext (hfr.ext_of_comm hD'J (fun _ => rfl)
        (fun i => by fin_cases i <;> simp [h1, h2, hp1, hp2]))
      rw [hD'1, one_mul]
    · have := hD'g
      rw [hge2, map_add, J.map_qsmul _ hD'J, J.map_qsmul _ hD'J, h1, h2, ← J.mul_qsmul,
        ← J.mul_qsmul, add_comm] at this
      obtain ⟨e1, e2⟩ := coeffs_eq hfr this
      have hxy : (p'.1 : ℍ) * p'.2 = 1 := by
        have := congrArg (d₁⁻¹ * ·) (show d₁ * (p'.1 * p'.2) = d₁ by
          rw [← mul_assoc, e1, e2])
        simpa [← mul_assoc, inv_mul_cancel₀ hd₁] using this
      have hyx : (p'.2 : ℍ) * p'.1 = 1 := by
        have hu : p'.1 * p'.2 = 1 := Units.ext (by rw [Units.val_mul]; exact hxy)
        have := congrArg Units.val (mul_eq_one_comm.mp hu)
        rwa [Units.val_mul] at this
      refine LinearIsometryEquiv.ext (hfr.ext_of_comm (fun x => ?_) (fun _ => rfl) fun i => ?_)
      · change J (D' (D' x)) = D' (D' (J x)); rw [hD'J, hD'J]
      · fin_cases i
        · change D' (D' e₁) = e₁
          rw [h1, J.map_qsmul _ hD'J, h2, ← J.mul_qsmul, hyx, J.one_qsmul]
        · change D' (D' e₂) = e₂
          rw [h2, J.map_qsmul _ hD'J, h1, ← J.mul_qsmul, hxy, J.one_qsmul]
  have hDsq : D * D = 1 := by
    have h1 : g * (D * D) * g⁻¹ = D' * D' := by simp only [D']; group
    rw [hsq] at h1
    have h2 := congrArg (fun k => g⁻¹ * k * g) h1
    simpa [mul_assoc] using h2
  have hh2 : (h : ℍ) * h = 1 := by
    have := congrArg (fun k : V ≃ₗᵢ[ℂ] V => J.frameCoeff ![e₁, e₂] 0 (k e₁)) hDsq
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hD1, J.map_qsmul D hDJ,
      ← J.mul_qsmul, LinearIsometryEquiv.coe_one, id_eq, c00 hfr, d00 hfr] at this
    exact this
  rcases eq_one_or_neg_of_mul_self hh2 with h1 | h1
  · exact hpm.1 (Units.ext h1)
  · exact hpm.2 (Units.ext (by simp [h1]))

omit hfr in
theorem isOfFinOrder_of_mem_cohenPairs {K H : Subgroup ℍˣ} [Finite K] [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} {p : ℍˣ × ℍˣ}
    (hp : p ∈ cohenPairs K H α) : IsOfFinOrder p := by
  obtain ⟨h1, h2, -⟩ := hp
  have o1 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.1, h1⟩ : K))
  have o2 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.2, h2⟩ : K))
  obtain ⟨m, hm, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp o1
  obtain ⟨n, hn, hpn⟩ := isOfFinOrder_iff_pow_eq_one.mp o2
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm hn, Prod.ext ?_ ?_⟩
  · change p.1 ^ (m * n) = 1; rw [pow_mul, show p.1 ^ m = 1 from hpm, one_pow]
  · change p.2 ^ (m * n) = 1; rw [mul_comm, pow_mul, show p.2 ^ n = 1 from hpn, one_pow]

/-- **Conjugate groups `G(K, H, α)`** [Coh80, Lemma 2.3, corrected]. If `G(K, H, α)` and
`G(K', H', β)` are conjugate by a transformation commuting with `J`, then `K'` is conjugate to `K`
or `H ⊆ {±1}`. Cohen's Lemma 2.3 claims that `K'` is always conjugate to `K`; Waldron gives a
counterexample, with `H ⊆ {±1}` [Wal25, Example 4.4]. -/
theorem conj_cohenGroup_cases {K H K' H' : Subgroup ℍˣ} [Finite K] [Finite K']
    [(H.subgroupOf K).Normal] [(H'.subgroupOf K').Normal] (hHK : H ≤ K)
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K} (hα : ∀ q, α (α q) = q)
    {β : K' ⧸ H'.subgroupOf K' →* K' ⧸ H'.subgroupOf K'} (hβ : ∀ q, β (β q) = q)
    {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hconj : ∀ k, g * k * g⁻¹ ∈ cohenGroup J K' H' e₁ e₂ β hβ ↔
      k ∈ cohenGroup J K H e₁ e₂ α hα) :
    (∃ r : ℍˣ, K' = K.map (MulAut.conj r).toMonoidHom) ∨ ∀ h ∈ H, h = 1 ∨ h = -1 := by
  rcases conj_pairGroup_cases hfr (fun _ hp => isOfFinOrder_of_mem_cohenPairs hp)
      (fun _ hp => isOfFinOrder_of_mem_cohenPairs hp) hgJ hconj with ⟨r, s, h⟩ | h
  · left
    refine ⟨r, ?_⟩
    have e1 := map_fst_cohenPairs (K := K') (H := H') (α := β)
    have e2 := map_fst_cohenPairs (K := K) (H := H) (α := α)
    rw [h, Subgroup.map_map] at e1
    rw [← e1]
    conv_rhs => rw [← e2]
    rw [Subgroup.map_map]
    rfl
  · right
    intro x hx
    refine h x ⟨hHK hx, K.one_mem, ?_⟩
    rw [show (⟨((x, 1) : ℍˣ × ℍˣ).2, K.one_mem⟩ : K) = 1 from rfl, QuotientGroup.mk_one,
      eq_comm, show (⟨((x, 1) : ℍˣ × ℍˣ).1, hHK hx⟩ : K) = ⟨x, hHK hx⟩ from rfl,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hx), map_one]

end FrameChange

/-! ### Abelian quotients and complex groups -/

section Abelian

omit [FiniteDimensional ℂ V]

/-- **Abelian quotients** [Coh80, Remark 2.5]. If `K / H` is abelian and `L_α` generates `K`, then
`α` is the inversion of `K / H`. -/
theorem eq_inv_of_comm {K H : Subgroup ℍˣ} [(H.subgroupOf K).Normal]
    {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hcomm : ∀ a b : K ⧸ H.subgroupOf K, a * b = b * a)
    (hgen : Subgroup.closure (reflSystem K H α) = ⊤) (q : K ⧸ H.subgroupOf K) : α q = q⁻¹ := by
  let S : Subgroup K :=
    { carrier := {x | α (QuotientGroup.mk x) = (QuotientGroup.mk x)⁻¹}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq, QuotientGroup.mk_mul, map_mul] at hx hy ⊢
        rw [hx, hy, mul_inv_rev, hcomm]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq, QuotientGroup.mk_inv, map_inv] at hx ⊢
        rw [hx] }
  have hLS : reflSystem K H α ⊆ S := fun x hx => by
    change α _ = _; rw [hx, QuotientGroup.mk_inv]
  have hS : S = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le _).mpr hLS)
  induction q using QuotientGroup.induction_on with
  | H x => exact (show x ∈ S by rw [hS]; trivial)

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **Groups with complex entries are complex.** If all pairs in `A` consist of complex numbers,
then `G(A)` leaves the complex span of `e₁, e₂` invariant, so it is complex. -/
theorem isComplex_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hC : ∀ p ∈ A, ∃ a b : ℂ, (p.1 : ℍ) = a ∧ (p.2 : ℍ) = b) :
    IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  set W := Submodule.span ℂ {e₁, e₂}
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨g, ⟨hgJ, p, hp, h⟩, rfl⟩
    obtain ⟨a, b, ha, hb⟩ := hC p hp
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    have h1 : ∀ c : ℂ, J.qsmul (c : ℍ) e₁ ∈ W := fun c => by
      rw [J.coe_qsmul]; exact W.smul_mem _ (Submodule.subset_span (by simp))
    have h2 : ∀ c : ℂ, J.qsmul (c : ℍ) e₂ ∈ W := fun c => by
      rw [J.coe_qsmul]; exact W.smul_mem _ (Submodule.subset_span (by simp))
    intro v hv
    rcases hv with hv | hv
    · rw [hv]; change g e₁ ∈ W
      rcases h with ⟨k1, -⟩ | ⟨k1, -⟩
      · rw [k1, ha]; exact h1 a
      · rw [k1, hb]; exact h2 b
    · rw [Set.mem_singleton_iff.mp hv]; change g e₂ ∈ W
      rcases h with ⟨-, k2⟩ | ⟨-, k2⟩
      · rw [k2, hb]; exact h2 b
      · rw [k2, ha]; exact h1 a
  · have hJW : J.mapSubmodule W = Submodule.span ℂ {J e₁, J e₂} := by
      rw [QuaternionicStructure.mapSubmodule, Submodule.map_span, Set.image_pair]
    rw [hJW]
    refine (Submodule.IsOrtho.disjoint ?_).eq_bot
    rw [Submodule.isOrtho_span]
    have hi : ∀ i j : Fin 2, ⟪![e₁, e₂] j, J (![e₁, e₂] i)⟫_ℂ = 0 := fun i j =>
      inner_eq_zero_symm.mp (hfr.inner_map i j)
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · simpa using hi 0 0
    · simpa using hi 1 0
    · simpa using hi 0 1
    · simpa using hi 1 1
  · refine eq_top_iff.mpr (le_trans hfr.span_eq (Submodule.span_le.mpr ?_))
    rintro _ ⟨k | k, rfl⟩ <;> fin_cases k
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp [QuaternionicStructure.frameVec]))
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp [QuaternionicStructure.frameVec]))
    · exact Submodule.mem_sup_right (J.map_mem_mapSubmodule (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_right (J.map_mem_mapSubmodule (Submodule.subset_span (by simp)))

end Abelian

end SymplecticReflectionGroup
