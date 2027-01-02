/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.TypeComparison
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.SymmetricCube
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RankTwoIsomorphism

/-!
# When irreducible symplectic reflection groups are isomorphic

Two irreducible symplectic reflection groups of the same type are isomorphic, also on different
spaces (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv`). By `TypeComparison.lean`, groups
of different types are not isomorphic except possibly for two pairs of types. We show that the
groups in both pairs are isomorphic:

* the binary tetrahedral group `T` of rank one and `G₄` of rank two
  (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_tet`): twisting the representation of
  `G₄` on `ℂ²` by the determinant gives a representation in `SL₂(ℂ)`;
* the binary icosahedral group `I` of rank one and `O₁` of rank two
  (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_ico`): the symmetric cube of `I` is a
  symplectic reflection representation (`SymmetricCube.lean`).

So two irreducible symplectic reflection groups are isomorphic if and only if they have the same
type or belong to one of these pairs (`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_iff`),
and in equal dimension if and only if they have the same type
(`SymplecticReflectionGroup.IsQRTypeOf.nonempty_mulEquiv_iff_eq`).

The result and its proof are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup

namespace SymplecticReflectionGroup

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
  {J : QuaternionicStructure V} {J' : QuaternionicStructure V'}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {G' : Subgroup (V' ≃ₗᵢ[ℂ] V')}

/-- A group with a symplectically irreducible symplectic reflection representation is isomorphic
to a group of some type in the same dimension. -/
theorem IsSymplecticReflectionRepresentation.exists_isQRTypeOf {Γ : Type*} [Group Γ] [Finite Γ]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    {ω : LinearMap.BilinForm ℂ W} {ρ : Representation ℂ Γ W}
    (hρ : IsSymplecticReflectionRepresentation ω ρ)
    (hirr : IsSymplecticallyIrreducibleRepresentation ω ρ) {n : ℕ} (hn : finrank ℂ W = n) :
    ∃ (J : QuaternionicStructure (EuclideanSpace ℂ (Fin n)))
      (H : Subgroup (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))) (τ : QRType),
      τ.Valid ∧ IsQRTypeOf J H τ ∧ Nonempty (Γ ≃* H) := by
  obtain ⟨e, he, J, hJ, hH⟩ := hρ.exists_unitaryRep hn
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := e.symm.toEquiv.nontrivial
  obtain ⟨τ, ⟨hτ, h⟩, -⟩ := cohen_compact.2.1 _ hH
    (isSymplecticallyIrreducible_unitaryRep he hJ hirr)
  exact ⟨J, _, τ, hτ, h, ⟨MonoidHom.ofInjective (injective_unitaryRep he hρ.injective)⟩⟩

/-- The groups of the types `T`, `O`, `I` in rank one are isomorphic to these groups of
quaternions. -/
theorem IsQRTypeOf.nonempty_mulEquiv_of_rank_one {κ : QPair} (hτ : (QRType.mono 1 κ).Valid)
    (hnc : κ.NonCyc) (h : IsQRTypeOf J G (.mono 1 κ)) : Nonempty (κ.K ≃* G) := by
  have : Finite κ.K := QPair.finite_K hτ.1
  obtain ⟨-, h⟩ := h
  rw [QRType.toCohen_mono hnc, ite_eq_left rfl] at h
  obtain ⟨hV, u, hu, rfl⟩ := h
  exact ⟨quatGroupEquiv hV hu κ.K⟩

/-- Two groups of the same type on two spaces are conjugate by an isometry which commutes with the
quaternionic structures. -/
theorem IsQRTypeOf.exists_transport_eq {τ : QRType} (hτ : τ.Valid) (h : IsQRTypeOf J G τ)
    (h' : IsQRTypeOf J' G' τ) :
    ∃ w : V ≃ₗᵢ[ℂ] V', (∀ x, J' (w x) = w (J x)) ∧ transport w G = G' := by
  have hpos : 0 < finrank ℂ V := by rw [h.1]; have := QRType.rank_pos hτ; omega
  have : Nontrivial V := finrank_pos_iff.mp hpos
  have : Nontrivial V' := finrank_pos_iff.mp (by rw [h'.1, ← h.1]; exact hpos)
  obtain ⟨w, hw⟩ := exists_linearIsometryEquiv_comm J J' (h.1.trans h'.1.symm)
  obtain ⟨hG, hirr⟩ := cohen_compact.1 _ _ hτ h
  obtain ⟨τ₁, ⟨hτ₁, h₁⟩, -⟩ := cohen_compact.2.1 _ (hG.transport hw)
    (isSymplecticallyIrreducible_transport hw hirr)
  have hr : τ.rank = τ₁.rank := by have := h'.1; have := h₁.1; omega
  have he : τ = τ₁ := by
    rcases h.eq_or_isExceptionalPair_of_mulEquiv hτ hτ₁ h₁ (transportEquiv w G) with
      he | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact he
    all_goals exact absurd hr (by decide)
  subst he
  obtain ⟨v, hv, hvG⟩ := (cohen_compact.2.2 _ _ _ _ hτ hτ h₁ h').mpr rfl
  refine ⟨w.trans v, fun x => by simp [hv, hw], ?_⟩
  rw [← hvG]
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, by ext x; simp [conjIso_apply, LinearIsometryEquiv.inv_def]⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, by ext x; simp [conjIso_apply, LinearIsometryEquiv.inv_def]⟩

/-- Two groups of the same type are isomorphic. -/
theorem IsQRTypeOf.nonempty_mulEquiv {τ : QRType} (hτ : τ.Valid) (h : IsQRTypeOf J G τ)
    (h' : IsQRTypeOf J' G' τ) : Nonempty (G ≃* G') := by
  obtain ⟨w, -, rfl⟩ := h.exists_transport_eq hτ h'
  exact ⟨transportEquiv w G⟩

/-! ### The binary icosahedral group -/

/-- **`I ≅ O₁`.** The binary icosahedral group `I`, acting on `ℍ`, is isomorphic to the group
`O₁`, acting on `ℍ²`. -/
theorem IsQRTypeOf.nonempty_mulEquiv_ico (h : IsQRTypeOf J G (.mono 1 .ico))
    (h' : IsQRTypeOf J' G' (.primitive (.four 0))) : Nonempty (G ≃* G') := by
  have hv : (QRType.mono 1 .ico).Valid := by simp [QRType.Valid, QPair.Valid, QPair.IsFull]
  have hv' : (QRType.primitive (.four 0)).Valid := trivial
  have : Finite cohenI := QPair.finite_K (κ := .ico) trivial
  obtain ⟨e⟩ := h.nonempty_mulEquiv_of_rank_one hv trivial
  obtain ⟨J₁, H, τ, hτ, h₁, ⟨f⟩⟩ :=
    SymmetricCube.isSymplecticReflectionRepresentation_cubeRep.exists_isQRTypeOf
      (isSymplecticallyIrreducibleRepresentation_of_isIrreducible
        SymmetricCube.isIrreducible_cubeRep) (n := 4) (by simp)
  have hr : τ.rank = 2 := by have := h₁.1; rw [finrank_euclideanSpace_fin] at this; omega
  have hτe : τ = .primitive (.four 0) := by
    rcases h.eq_or_isExceptionalPair_of_mulEquiv hv hτ h₁ (e.symm.trans f) with
      he | (⟨he, -⟩ | ⟨-, he⟩) | (⟨-, he⟩ | ⟨-, he⟩)
    · subst he; exact absurd hr (by decide)
    · cases he
    · exact he
    · cases he
    · cases he
  subst hτe
  obtain ⟨g⟩ := h₁.nonempty_mulEquiv hv' h'
  exact ⟨(e.symm.trans f).trans g⟩

/-! ### The binary tetrahedral group -/

section Tetrahedral

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {H : Subgroup (W ≃ₗᵢ[ℂ] W)}

/-- The determinant of the vectors `x`, `y` with respect to a basis of a space of dimension
two. -/
noncomputable def detForm (b : Basis (Fin 2) ℂ W) : LinearMap.BilinForm ℂ W :=
  LinearMap.mk₂ ℂ (fun x y => b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0)
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring) (fun x y y' => by simp; ring)
    (fun c x y => by simp; ring)

omit [FiniteDimensional ℂ W] in
/-- The form `detForm b` is the determinant of two vectors with respect to the basis `b`. -/
theorem detForm_apply (b : Basis (Fin 2) ℂ W) (x y : W) : detForm b x y = b.det ![x, y] := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [detForm, Basis.toMatrix_apply]
  ring

omit [FiniteDimensional ℂ W] in
/-- An endomorphism multiplies the form `detForm b` by its determinant. -/
theorem detForm_map_map (b : Basis (Fin 2) ℂ W) (f : End ℂ W) (x y : W) :
    detForm b (f x) (f y) = LinearMap.det f * detForm b x y := by
  rw [detForm_apply, detForm_apply, ← Basis.det_comp]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The representation `h ↦ det(h) h` of a unitary group. -/
noncomputable def detTwist (H : Subgroup (W ≃ₗᵢ[ℂ] W)) : Representation ℂ H W where
  toFun h := LinearMap.det (linMap h.1) • linMap h.1
  map_one' := by
    change LinearMap.det (1 : End ℂ W) • (1 : End ℂ W) = 1
    rw [map_one, one_smul]
  map_mul' g h := by
    change LinearMap.det (linMap g.1 * linMap h.1) • (linMap g.1 * linMap h.1) = _
    rw [map_mul, smul_mul_smul_comm]

/-- The determinants of the elements of `G₄` are cube roots of unity. -/
theorem det_pow_three_of_isOfClass_four (hH : IsOfClass H (.rankTwo 4)) {h : W ≃ₗᵢ[ℂ] W}
    (hh : h ∈ H) : LinearMap.det (linMap h) ^ 3 = 1 := by
  obtain ⟨hW, e₁, e₂, -, -, -, rfl⟩ := hH
  have hle : stGroup 4 e₁ e₂ ≤ ((powMonoidHom 3).comp (detUnit (V := W))).ker := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro r ⟨-, hr, ho, -⟩
    obtain ⟨ζ, hζ, hdet⟩ := exists_det_of_isReflection hW hr
    refine MonoidHom.mem_ker.mpr (Units.ext ?_)
    change (detUnit r : ℂ) ^ 3 = 1
    rw [coe_detUnit, hdet, ← ho, hζ.pow_eq_one]
  have h1 := congrArg Units.val (MonoidHom.mem_ker.mp (hle hh))
  change (detUnit h : ℂ) ^ 3 = 1 at h1
  rwa [coe_detUnit] at h1

/-- For `G₄` the representation `h ↦ det(h) h` is faithful. -/
theorem injective_detTwist (hH : IsOfClass H (.rankTwo 4)) :
    Function.Injective (detTwist H) := by
  rw [injective_iff_map_eq_one]
  intro h hh
  set c := LinearMap.det (linMap h.1) with hc
  have hc0 : c ≠ 0 := by rw [hc, ← coe_detUnit]; exact Units.ne_zero _
  have hx : ∀ x : W, c • h.1 x = x := fun x => LinearMap.congr_fun hh x
  have hx' : ∀ x : W, h.1 x = c⁻¹ • x := fun x => by
    rw [← hx (c⁻¹ • x), map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hz : h ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun g => Subtype.ext <|
    LinearIsometryEquiv.ext fun x => by
      change g.1 (h.1 x) = h.1 (g.1 x)
      rw [hx', hx', map_smul]
  have hz2 : h ^ 2 = 1 := by
    obtain ⟨hW, e₁, e₂, he₁, he₂, h₁₂, rfl⟩ := hH
    have hcard := card_center_stGroup hW he₁ he₂ h₁₂ (k := 4) le_rfl (by norm_num)
    have := pow_card_eq_one' (x := (⟨h, hz⟩ : Subgroup.center _))
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hdet : c ^ 2 = 1 := by
    have h1 := congrArg (fun g : H => (detUnit g.1 : ℂ)) hz2
    simpa [coe_detUnit, ← hc] using h1
  have hc1 : c = 1 := by
    have h1 : c * c ^ 2 = 1 := by
      rw [← pow_succ', hc]; exact det_pow_three_of_isOfClass_four hH h.2
    rwa [hdet, mul_one] at h1
  exact Subtype.ext (LinearIsometryEquiv.ext fun x => by rw [hx', hc1, inv_one, one_smul]; rfl)

/-- For a unitary reflection group of class `G₄` the twist by the determinant is a symplectic
reflection representation in dimension two. -/
theorem isSymplecticReflectionRepresentation_detTwist (hH : IsOfClass H (.rankTwo 4))
    (b : Basis (Fin 2) ℂ W) : IsSymplecticReflectionRepresentation (detForm b) (detTwist H) := by
  have hW : finrank ℂ W = 2 := hH.1
  have hform : ∀ (h : H) (x y : W),
      detForm b (detTwist H h x) (detTwist H h y) = detForm b x y := fun h x y => by
    rw [detForm_map_map]
    change LinearMap.det (LinearMap.det (linMap h.1) • linMap h.1) * _ = _
    rw [LinearMap.det_smul, hW, ← pow_succ, det_pow_three_of_isOfClass_four hH h.2, one_mul]
  have hinner : ∀ (h : H) (x y : W),
      inner ℂ (detTwist H h x) (detTwist H h y) = inner ℂ x y := fun h x y => by
    change inner ℂ (LinearMap.det (linMap h.1) • h.1 x) (LinearMap.det (linMap h.1) • h.1 y) = _
    have hn : ‖LinearMap.det (linMap h.1)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (det_pow_three_of_isOfClass_four hH h.2) (by norm_num)
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, LinearIsometryEquiv.inner_map_map]
    simp
  have hzero : ∀ v x : W, v ≠ 0 → detForm b x v = 0 → ∃ c : ℂ, x = c • v := fun v x hv hx => by
    have hx : b.repr x 0 * b.repr v 1 - b.repr x 1 * b.repr v 0 = 0 := hx
    by_cases h0 : b.repr v 0 = 0
    · have h1 : b.repr v 1 ≠ 0 := fun h1 => hv (b.repr.injective (Finsupp.ext fun i => by
        fin_cases i <;> simp [h0, h1]))
      refine ⟨b.repr x 1 / b.repr v 1, b.repr.injective (Finsupp.ext fun i => ?_)⟩
      fin_cases i
      · rw [h0, mul_zero, sub_zero] at hx
        simpa [h0] using (mul_eq_zero.mp hx).resolve_right h1
      · simp [h1]
    · refine ⟨b.repr x 0 / b.repr v 0, b.repr.injective (Finsupp.ext fun i => ?_)⟩
      fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -hx
  refine ⟨fun x => by
      change b.repr x 0 * b.repr x 1 - b.repr x 1 * b.repr x 0 = 0
      ring, ?_, hform, injective_detTwist hH, ?_⟩
  · have hnd : ∀ v : W, (∀ x, detForm b x v = 0) → v = 0 := fun v hv => by
      have h0 := hv (b 0)
      have h1 := hv (b 1)
      refine b.repr.injective (Finsupp.ext fun i => ?_)
      simp [detForm] at h0 h1
      fin_cases i <;> simp [h0, h1]
    have hs : ∀ x y, detForm b x y = -detForm b y x := fun x y => by
      change b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0 =
        -(b.repr y 0 * b.repr x 1 - b.repr y 1 * b.repr x 0)
      ring
    exact ⟨fun x hx => hnd x fun y => by rw [hs, hx, neg_zero], fun y hy => hnd y hy⟩
  · refine eq_top_iff.mpr fun h _ => ?_
    by_cases h1 : h = 1
    · rw [h1]; exact one_mem _
    refine Subgroup.subset_closure ?_
    have hinj : Function.Injective (1 - detTwist H h : End ℂ W) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      have hv' : detTwist H h v = v := by
        have : v - detTwist H h v = 0 := hv
        exact (sub_eq_zero.mp this).symm
      refine h1 (injective_detTwist hH (LinearMap.ext fun x => ?_))
      rw [map_one, one_apply_eq_self]
      obtain ⟨c, hc⟩ := hzero v (detTwist H h x - x) hv0 (by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        conv_lhs => rw [← hv']
        rw [hform])
      have hi : inner ℂ (detTwist H h x - x) v = 0 := by
        rw [inner_sub_left, sub_eq_zero]
        conv_lhs => rw [← hv']
        rw [hinner]
      have : detTwist H h x - x = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ)]
        conv_lhs => rw [show inner ℂ (detTwist H h x - x) (detTwist H h x - x) =
          inner ℂ (detTwist H h x - x) (c • v) by rw [← hc]]
        rw [inner_smul_right, hi, mul_zero]
      exact sub_eq_zero.mp this
    change finrank ℂ (LinearMap.range (1 - detTwist H h)) = 2
    rw [LinearMap.finrank_range_of_inj hinj, hW]

omit [FiniteDimensional ℂ W] in
/-- The twist by the determinant of an irreducible group is irreducible. -/
theorem isIrreducible_detTwist (hirr : IsIrreducible (linMaps (H : Set (W ≃ₗᵢ[ℂ] W)))) :
    IsIrreducible (Set.range (detTwist H)) := by
  intro E hE
  refine hirr E ?_
  rintro _ ⟨h, hh, rfl⟩ _ ⟨x, hx, rfl⟩
  have h1 := hE _ ⟨⟨h, hh⟩, rfl⟩ ⟨x, hx, rfl⟩
  have h2 : LinearMap.det (linMap h) ≠ 0 := by rw [← coe_detUnit]; exact Units.ne_zero _
  exact (Submodule.smul_mem_iff _ h2).mp h1

end Tetrahedral

/-- **`T ≅ G₄`.** The binary tetrahedral group `T`, acting on `ℍ`, is isomorphic to the unitary
reflection group `G₄`, acting on `ℂ²`. -/
theorem IsQRTypeOf.nonempty_mulEquiv_tet (h : IsQRTypeOf J G (.mono 1 (.tet true)))
    (h' : IsQRTypeOf J' G' (.complex (.rankTwo 4) 2)) : Nonempty (G ≃* G') := by
  have hv : (QRType.mono 1 (.tet true)).Valid := by simp [QRType.Valid, QPair.Valid, QPair.IsFull]
  have hc : (STClass.rankTwo 4).Valid := by simp [STClass.Valid]
  have hv' : (QRType.complex (.rankTwo 4) 2).Valid := by
    simp [QRType.Valid, STClass.Valid, STClass.Fits, STClass.IsExceptional]
  obtain ⟨W, H, hH, hW, ⟨e⟩⟩ := h'.exists_mulEquiv_complex
  obtain ⟨hHr, hHi⟩ := isOfClass_spec hc hH
  have : Finite H := hHr.1
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨J₁, K, τ, hτ, h₁, ⟨f⟩⟩ :=
    (isSymplecticReflectionRepresentation_detTwist hH
      (finBasisOfFinrankEq ℂ W hW)).exists_isQRTypeOf
      (isSymplecticallyIrreducibleRepresentation_of_isIrreducible (isIrreducible_detTwist hHi)) hW
  have hr : τ.rank = 1 := by have := h₁.1; rw [finrank_euclideanSpace_fin] at this; omega
  have hτe : τ = .mono 1 (.tet true) := by
    rcases h'.eq_or_isExceptionalPair_of_mulEquiv hv' hτ h₁ (e.trans f) with
      he | (⟨he, -⟩ | ⟨he, -⟩) | (⟨he, -⟩ | ⟨-, he⟩)
    · subst he; exact absurd hr (by decide)
    · cases he
    · cases he
    · exact he
    · cases he
  subst hτe
  obtain ⟨g⟩ := h.nonempty_mulEquiv hv h₁
  exact ⟨g.trans (e.trans f).symm⟩

/-! ### The main theorem -/

/-- **Isomorphic groups and types.** Two symplectically irreducible symplectic reflection groups,
possibly on different spaces, are isomorphic as abstract groups if and only if they have the same
type or their types are one of the two exceptional pairs: `T` in rank one and `G₄` in rank two,
`I` in rank one and `O₁` in rank two. -/
theorem IsQRTypeOf.nonempty_mulEquiv_iff {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') :
    Nonempty (G ≃* G') ↔ τ = τ' ∨ τ.IsExceptionalPair τ' ∨ τ'.IsExceptionalPair τ := by
  refine ⟨fun ⟨φ⟩ => h.eq_or_isExceptionalPair_of_mulEquiv hτ hτ' h' φ, ?_⟩
  rintro (rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
  · exact h.nonempty_mulEquiv hτ h'
  · exact h.nonempty_mulEquiv_tet h'
  · exact h.nonempty_mulEquiv_ico h'
  · exact (h'.nonempty_mulEquiv_tet h).map MulEquiv.symm
  · exact (h'.nonempty_mulEquiv_ico h).map MulEquiv.symm

/-- In equal dimension, symplectically irreducible symplectic reflection groups are isomorphic as
abstract groups if and only if they have the same type. -/
theorem IsQRTypeOf.nonempty_mulEquiv_iff_eq {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid)
    (h : IsQRTypeOf J G τ) (h' : IsQRTypeOf J' G' τ') (hd : finrank ℂ V = finrank ℂ V') :
    Nonempty (G ≃* G') ↔ τ = τ' := by
  rw [h.nonempty_mulEquiv_iff hτ hτ' h', or_iff_left_iff_imp]
  have hr : τ.rank = τ'.rank := by have := h.1; have := h'.1; omega
  rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
    exact absurd hr (by decide)

end SymplecticReflectionGroup
