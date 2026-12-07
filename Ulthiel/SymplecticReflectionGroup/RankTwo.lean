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

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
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

end SymplecticReflectionGroup
