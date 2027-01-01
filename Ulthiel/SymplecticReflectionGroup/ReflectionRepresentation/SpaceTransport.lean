/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenList

/-!
# Transport of symplectic reflection groups between spaces

Two quaternionic structures on spaces of the same dimension are isometric
(`SymplecticReflectionGroup.exists_linearIsometryEquiv_comm`). Such an isometry carries symplectic
reflection groups on the first space to symplectic reflection groups on the second
(`SymplecticReflectionGroup.transport`). So the classification, which compares groups on one space,
can be applied to groups on different spaces.

The proofs are our own.
-/

@[expose] public section

open Module End ComplexReflectionGroup UnitaryGroup QuaternionicStructure
open scoped ComplexConjugate InnerProductSpace Quaternion

namespace SymplecticReflectionGroup

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
  {J : QuaternionicStructure V} {J' : QuaternionicStructure V'}

/-! ### Frames -/

/-- In every space with a quaternionic structure `J` there is a subspace `W` with `J W = Wᗮ`. -/
theorem exists_mapSubmodule_eq_orthogonal [FiniteDimensional ℂ V] (J : QuaternionicStructure V) :
    ∃ W : Submodule ℂ V, J.mapSubmodule W = Wᗮ := by
  classical
  -- the isotropic subspaces for `⟪J x, y⟫`
  let P : ℕ → Prop := fun d => ∃ W : Submodule ℂ V, (∀ x ∈ W, ∀ y ∈ W, ⟪J x, y⟫_ℂ = 0) ∧
    finrank ℂ W = d
  have h0 : P 0 := ⟨⊥, fun x hx y _ => by rw [(Submodule.mem_bot ℂ).mp hx]; simp, finrank_bot ℂ V⟩
  obtain ⟨W, hW, hd⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (finrank ℂ V)) h0
  refine ⟨W, ?_⟩
  have hle : J.mapSubmodule W ≤ Wᗮ := fun y hy => by
    rw [Submodule.mem_orthogonal']
    intro x hx
    have h1 := hW _ (J.mem_mapSubmodule.mp hy) x hx
    rw [J.map_map, inner_neg_left, neg_eq_zero] at h1
    exact h1
  by_contra hne
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Wᗮ ⊓ (J.mapSubmodule W)ᗮ, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => hne ?_
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := Submodule.finrank_add_inf_finrank_orthogonal hle
    rw [inf_comm] at h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨hvW, hvJ⟩ := Submodule.mem_inf.mp hv
  have hw1 : ∀ x ∈ W, ⟪J x, v⟫_ℂ = 0 := fun x hx =>
    (Submodule.mem_orthogonal _ _).mp hvJ _ (J.map_mem_mapSubmodule hx)
  have hw2 : ∀ x ∈ W, ⟪J v, x⟫_ℂ = 0 := fun x hx => by
    rw [J.inner_map_swap, hw1 x hx, neg_zero]
  have hw3 : ⟪J v, v⟫_ℂ = 0 := J.symplecticForm_isAlt v
  have hiso : ∀ x ∈ W ⊔ ℂ ∙ v, ∀ y ∈ W ⊔ ℂ ∙ v, ⟪J x, y⟫_ℂ = 0 := by
    intro x hx y hy
    obtain ⟨x₁, hx₁, _, h2, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h2
    obtain ⟨y₁, hy₁, _, h3, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp h3
    rw [J.map_add, J.map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hW x₁ hx₁ y₁ hy₁,
      hw1 x₁ hx₁, hw2 y₁ hy₁, hw3]
    ring
  have hlt : W < W ⊔ ℂ ∙ v := by
    refine lt_of_le_of_ne le_sup_left fun h => hv0 ?_
    have hvW' : v ∈ W := by
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hvW v hvW')
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Nat.le_findGreatest (P := P) (Submodule.finrank_le (W ⊔ ℂ ∙ v)) ⟨_, hiso, rfl⟩
  omega

/-- Two spaces of the same dimension with quaternionic structures are related by an isometry
compatible with the quaternionic structures. -/
theorem exists_linearIsometryEquiv_comm [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    (J : QuaternionicStructure V) (J' : QuaternionicStructure V')
    (h : finrank ℂ V = finrank ℂ V') : ∃ w : V ≃ₗᵢ[ℂ] V', ∀ x, J' (w x) = w (J x) := by
  obtain ⟨W, hW⟩ := exists_mapSubmodule_eq_orthogonal J
  obtain ⟨W', hW'⟩ := exists_mapSubmodule_eq_orthogonal J'
  have hd : finrank ℂ W = finrank ℂ W' := by
    have h1 := Submodule.finrank_add_finrank_orthogonal W
    have h2 := Submodule.finrank_add_finrank_orthogonal W'
    rw [← hW, J.finrank_mapSubmodule] at h1
    rw [← hW', J'.finrank_mapSubmodule] at h2
    omega
  have he := isFrame_of_lagrangian hW (stdOrthonormalBasis ℂ W)
  have he' := isFrame_of_lagrangian hW' ((stdOrthonormalBasis ℂ W').reindex (finCongr hd.symm))
  let w : V ≃ₗᵢ[ℂ] V' := he.basis.equiv he'.basis (Equiv.refl _)
  refine ⟨w, fun x => ?_⟩
  have h1 : ∀ k, w (he.basis k) = he'.basis k := fun k =>
    he.basis.equiv_apply_basis he'.basis (Equiv.refl _) k
  let A : V →ₗ⋆[ℂ] V' := J'.toLinearMap.comp w.toLinearEquiv.toLinearMap
  let B : V →ₗ⋆[ℂ] V' := w.toLinearEquiv.toLinearMap.comp J.toLinearMap
  have : A = B := by
    refine he.basis.toBasis.ext fun k => ?_
    have e1 : ∀ i, w (he.basis (Sum.inl i)) = he'.basis (Sum.inl i) := fun i => h1 _
    have e2 : ∀ i, w (he.basis (Sum.inr i)) = he'.basis (Sum.inr i) := fun i => h1 _
    simp only [IsFrame.coe_basis, QuaternionicStructure.frameVec, Sum.elim_inl,
        Sum.elim_inr] at e1 e2
    rcases k with k | k
    · simp [A, B, OrthonormalBasis.coe_toBasis, IsFrame.coe_basis, QuaternionicStructure.frameVec,
          e1, e2]
    · simp [A, B, OrthonormalBasis.coe_toBasis, IsFrame.coe_basis, QuaternionicStructure.frameVec,
          e1, e2,
        J.map_map, J'.map_map]
  exact LinearMap.congr_fun this x

/-! ### Transport of groups -/

/-- Conjugation by an isometry `V ≃ V'`, as an isomorphism of the unitary groups. -/
noncomputable def conjIso (w : V ≃ₗᵢ[ℂ] V') : (V ≃ₗᵢ[ℂ] V) ≃* (V' ≃ₗᵢ[ℂ] V') where
  toFun g := (w.symm.trans g).trans w
  invFun g := (w.trans g).trans w.symm
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g h := by ext x; simp

theorem conjIso_apply (w : V ≃ₗᵢ[ℂ] V') (g : V ≃ₗᵢ[ℂ] V) (x : V') :
    conjIso w g x = w (g (w.symm x)) := rfl

variable {w : V ≃ₗᵢ[ℂ] V'} (hw : ∀ x, J' (w x) = w (J x)) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

/-- The group on `V'` corresponding to `G` under the isometry `w`. -/
noncomputable def transport (w : V ≃ₗᵢ[ℂ] V') (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Subgroup (V' ≃ₗᵢ[ℂ] V') := G.map (conjIso w).toMonoidHom

/-- The group on `V'` corresponding to `G` is isomorphic to `G`. -/
noncomputable def transportEquiv (w : V ≃ₗᵢ[ℂ] V') (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    G ≃* transport w G := (conjIso w).subgroupMap G

theorem linMap_conjIso (w : V ≃ₗᵢ[ℂ] V') (g : V ≃ₗᵢ[ℂ] V) : linMap (conjIso w g) =
    (w.toLinearEquiv : V →ₗ[ℂ] V') ∘ₗ linMap g ∘ₗ (w.toLinearEquiv.symm : V' →ₗ[ℂ] V) := by
  ext x; rfl

/-- Conjugation by an isometry maps symplectic reflections to symplectic reflections. -/
theorem isSymplecticReflection_conjIso {g : V ≃ₗᵢ[ℂ] V} (hg : IsSymplecticReflection (linMap g)) :
    IsSymplecticReflection (linMap (conjIso w g)) := by
  let c : End ℂ V →* End ℂ V' :=
    { toFun x := (w.toLinearEquiv : V →ₗ[ℂ] V') ∘ₗ x ∘ₗ (w.toLinearEquiv.symm : V' →ₗ[ℂ] V)
      map_one' := by ext v; simp
      map_mul' x y := by ext v; simp }
  have hc : linMap (conjIso w g) = c (linMap g) := linMap_conjIso w g
  refine ⟨hc ▸ c.isOfFinOrder hg.1, ?_⟩
  have h1 : 1 - c (linMap g) = (w.toLinearEquiv : V →ₗ[ℂ] V') ∘ₗ (1 - linMap g) ∘ₗ
      (w.toLinearEquiv.symm : V' →ₗ[ℂ] V) := by
    ext v; simp [c]
  rw [hc, h1, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]
  exact hg.2

include hw

/-- If `g` commutes with `J`, its conjugate commutes with `J'`. -/
theorem comm_conjIso {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (x : V') :
    J' (conjIso w g x) = conjIso w g (J' x) := by
  have h1 : w.symm (J' x) = J (w.symm x) := by
    rw [LinearIsometryEquiv.symm_apply_eq, ← hw, LinearIsometryEquiv.apply_symm_apply]
  rw [conjIso_apply, conjIso_apply, hw, hg, h1]

/-- The transport of a symplectic reflection group is a symplectic reflection group. -/
theorem IsSymplecticReflectionGroup.transport (hG : IsSymplecticReflectionGroup J G) :
    IsSymplecticReflectionGroup J' (transport w G) := by
  obtain ⟨hfin, hJ, hgen⟩ := hG
  refine ⟨Finite.of_equiv G (transportEquiv w G).toEquiv, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; exact comm_conjIso hw (hJ g hg)
  · exact (Subgroup.closure_le _).mpr fun g hg => hg.1
  · unfold SymplecticReflectionGroup.transport
    conv_lhs => rw [← hgen, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨g, ⟨hg, hr⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, isSymplecticReflection_conjIso hr⟩

/-- The transport of a symplectically irreducible group is symplectically irreducible. -/
theorem isSymplecticallyIrreducible_transport
    (hG : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsSymplecticallyIrreducible J'
      (linMaps (SymplecticReflectionGroup.transport w G : Set (V' ≃ₗᵢ[ℂ] V'))) := by
  intro E hEJ hE
  let E' : Submodule ℂ V := E.comap (w.toLinearEquiv : V →ₗ[ℂ] V')
  have hmem : ∀ x, x ∈ E' ↔ w x ∈ E := fun x => Iff.rfl
  have h1 : J.IsStable E' := fun x hx => by
    rw [hmem, ← hw]; exact hEJ _ hx
  have h2 : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), E'.map g ≤ E' := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    have h3 := hE _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ ⟨w x, hx, rfl⟩
    rw [hmem]
    simpa [conjIso_apply] using h3
  rcases hG E' h1 h2 with h | h
  · left
    refine eq_bot_iff.mpr fun y hy => ?_
    have h3 : w.symm y ∈ E' := by rw [hmem, w.apply_symm_apply]; exact hy
    rw [h, Submodule.mem_bot] at h3
    rw [Submodule.mem_bot, ← w.apply_symm_apply y, h3, _root_.map_zero]
  · right
    refine eq_top_iff.mpr fun y _ => ?_
    have h3 : w.symm y ∈ E' := h ▸ Submodule.mem_top
    rwa [hmem, w.apply_symm_apply] at h3

/-! ### Transport of the primitive groups of rank at least three -/

theorem qinner_map_isometry (x y : V) : J'.qinner (w x) (w y) = J.qinner x y := by
  apply Quaternion.ext <;> simp [QuaternionicStructure.qinner, hw]

theorem map_qsmul_isometry (q : ℍ[ℝ]) (x : V) : w (J.qsmul q x) = J'.qsmul q (w x) := by
  rw [qsmul_def, qsmul_def, _root_.map_add, _root_.map_smul, _root_.map_smul, hw]

theorem map_fcomb_isometry {k : ℕ} (f : Fin k → V) (u : Fin k → ℍ[ℝ]) :
    w (fcomb J f u) = fcomb J' (fun i => w (f i)) u := by
  rw [fcomb, fcomb, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => map_qsmul_isometry hw _ _

/-- An isometry maps spanning frames to spanning frames. -/
theorem IsSpanningFrame.transport {k : ℕ} {f : Fin k → V} (hf : IsSpanningFrame J f) :
    IsSpanningFrame J' fun i => w (f i) := by
  refine ⟨fun i j => by rw [qinner_map_isometry hw, hf.1], fun v => ?_⟩
  have h1 := congrArg w (hf.2 (w.symm v))
  rw [fproj, map_fcomb_isometry hw, w.apply_symm_apply] at h1
  rw [fproj]
  convert h1 using 2
  funext i
  rw [← qinner_map_isometry hw, w.apply_symm_apply]

/-- The transport of the group generated by the reflections in the vectors of `X` is generated by
the reflections in their images. -/
theorem transport_reflClosure (X : Set V) :
    SymplecticReflectionGroup.transport w (reflClosure J X) = reflClosure J' (w '' X) := by
  have key : ∀ (a x : V), w (qrefl J a x) = qrefl J' (w a) (w x) := fun a x => by
    rw [qrefl, qrefl, _root_.map_sub, map_qsmul_isometry hw, qinner_map_isometry hw]
  rw [reflClosure, SymplecticReflectionGroup.transport, MonoidHom.map_closure, reflClosure]
  congr 1
  ext g
  constructor
  · rintro ⟨r, ⟨a, ha, hr⟩, rfl⟩
    refine ⟨w a, ⟨a, ha, rfl⟩, fun v => ?_⟩
    change w (r (w.symm v)) = _
    rw [hr, key, w.apply_symm_apply]
  · rintro ⟨_, ⟨a, ha, rfl⟩, hg⟩
    refine ⟨(conjIso w).symm g, ⟨a, ha, fun v => ?_⟩, (conjIso w).apply_symm_apply g⟩
    change w.symm (g (w v)) = _
    rw [hg, ← key, w.symm_apply_apply]

/-- The transport of a group of type `S₁`, `S₂`, `S₃` or `T` has the same type. -/
theorem IsCohenPrimitiveOf.transport_eight [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {i : Fin 4} (h : IsCohenPrimitiveOf J G (.eight i)) :
    IsCohenPrimitiveOf J' (SymplecticReflectionGroup.transport w G) (.eight i) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨_, hf.transport hw, ?_⟩
  rw [transport_reflClosure hw, Set.image_image]
  simp only [map_fcomb_isometry hw]

end SymplecticReflectionGroup
