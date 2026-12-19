/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisPGroups
public import Ulthiel.SymplecticReflectionGroup.Classification.Classification

/-!
# A criterion for primitivity in dimension four

Let `V` have a quaternionic frame `(a, f)`, `dim_ℂ V = 4`, and let `G` be a symplectic reflection
group on `V`. If `ρ(G)` leaves no subspace of `ℝ⁵` invariant except `0` and `ℝ⁵`, then `G` acts
primitively (`IsQFrame.isPrimitive_of_irreducible`).

By the classification (`SymplecticReflectionGroup.classification`), a group that is not primitive
is reducible, complex, imprimitive with two quaternionic lines, or one of Cohen's groups `E(H)`.
Each case gives an invariant subspace of `ℝ⁵`:

* if `G` leaves a quaternionic line `ℍ v` invariant, or permutes `ℍ v` and its orthogonal line,
  then `ℝ x_v` is invariant, since the axis of a vector depends only on its quaternionic line and
  orthogonal lines have opposite axes;
* if `G` leaves a Lagrangian subspace `W` invariant, or maps it to `W` or `J W`, the span `E_W` of
  the axes of the vectors of `W` is invariant. In a frame `u₁, u₂` of `W` the coordinates of
  `w ∈ W` are complex, so the last two coordinates of its axis vanish and `E_W ≠ ℝ⁵`.

The criterion shows that the groups of the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`) are primitive (`AxisModels`,
`WittingExistence`). The argument is our own.
-/

@[expose] public section

open Module UnitaryGroup Quaternion QuaternionicStructure Submodule
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V}

/-! ### Axes of quaternionic multiples -/

theorem axis_lmul (q : ℍ) (w : Fin 2 → ℍ) : axis (fun k => q * w k) = normSq q • axis w := by
  funext i
  fin_cases i <;> simp [axis] <;> qexpand <;> ring

omit [FiniteDimensional ℂ V] in
theorem qcrd_qsmul (q : ℍ) (v : V) : qcrd J a f (J.qsmul q v) = fun k => q * qcrd J a f v k := by
  funext k; fin_cases k <;> simp [qcrd, qinner_qsmul_right]

omit [FiniteDimensional ℂ V] in
/-- The axis of `q v` is `|q|²` times the axis of `v`. -/
theorem axis_qsmul (q : ℍ) (v : V) :
    axis (qcrd J a f (J.qsmul q v)) = normSq q • axis (qcrd J a f v) := by
  rw [qcrd_qsmul, axis_lmul]

omit [FiniteDimensional ℂ V] in
theorem axis_J (v : V) : axis (qcrd J a f (J v)) = axis (qcrd J a f v) := by
  have e : J v = J.qsmul ⟨0, 0, 1, 0⟩ v := by
    simp only [qsmul_def, QuaternionicStructure.fst, QuaternionicStructure.snd]
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, show (⟨1, 0⟩ : ℂ) = 1 from rfl, zero_smul, one_smul,
      zero_add]
  rw [e, axis_qsmul]
  simp [normSq_def']

variable (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
/-- **Orthogonal quaternionic lines have opposite axes.** -/
theorem IsQFrame.axis_eq_neg {v v' : V} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hq : J.qinner v v' = 0) :
    axis (qcrd J a f v') = -axis (qcrd J a f v) := by
  set x := axis (qcrd J a f v)
  set x' := axis (qcrd J a f v')
  have hxx := h.dot_axis_self hV hv
  have hx'x' := h.dot_axis_self hV hv'
  have hxx' : dot x x' = -1 := by
    rw [h.dot_axis hV, hq, hv, hv']; simp
  have h0 : dot (x + x') (x + x') = 0 := by
    simp only [dot, Pi.add_apply] at hxx hx'x' hxx' ⊢
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have : ∑ i, x' i * x i = ∑ i, x i * x' i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  have : x + x' = 0 := by
    funext i
    simp only [dot, ← sq] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((x + x') j))).mp h0 i
      (Finset.mem_univ _)
    simpa using this
  exact eq_neg_of_add_eq_zero_right this

omit [FiniteDimensional ℂ V] in
/-- **Comparison of two frames.** For a second frame `u₁, u₂` there is a unitary map `g₀`
commuting with `J` such that the coordinates of `g₀ v` in `a, f` are those of `v` in `u₁, u₂`. -/
theorem IsQFrame.exists_map_frame {u₁ u₂ : V} (hu : IsQFrame J u₁ u₂) :
    ∃ g₀ : V ≃ₗᵢ[ℂ] V, (∀ x, J (g₀ x) = g₀ (J x)) ∧
      ∀ v, qcrd J a f (g₀ v) = qcrd J u₁ u₂ v := by
  set g₀ := (hu.basis hV).equiv (h.basis hV) (Equiv.refl _)
  have hb : ∀ i, g₀ (qframe J u₁ u₂ i) = qframe J a f i := fun i => by
    rw [← hu.basis_apply hV, OrthonormalBasis.equiv_apply_basis, h.basis_apply hV]; rfl
  have hJ : ∀ x, J (g₀ x) = g₀ (J x) := by
    let A : V →ₗ⋆[ℂ] V := J.toLinearMap.comp g₀.toLinearEquiv.toLinearMap
    let B : V →ₗ⋆[ℂ] V := g₀.toLinearEquiv.toLinearMap.comp J.toLinearMap
    have : A = B := by
      refine (hu.basis hV).toBasis.ext fun i => ?_
      simp only [A, B, OrthonormalBasis.coe_toBasis, hu.basis_apply hV, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      fin_cases i
      · have e0 := hb 0; have e1 := hb 1
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]
      · have e0 := hb 0; have e1 := hb 1
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]; exact J.map_map' _
      · have e0 := hb 2; have e1 := hb 3
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]
      · have e0 := hb 2; have e1 := hb 3
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]; exact J.map_map' _
    exact fun x => LinearMap.congr_fun this x
  refine ⟨g₀, hJ, fun v => ?_⟩
  have ha : g₀ u₁ = a := by simpa [qframe] using hb 0
  have hf : g₀ u₂ = f := by simpa [qframe] using hb 2
  funext k
  fin_cases k
  · simp only [qcrd]; rw [← ha]; exact qinner_map J hJ u₁ v
  · simp only [qcrd]; rw [← hf]; exact qinner_map J hJ u₂ v

/-- **The axes of a Lagrangian subspace do not span `ℝ⁵`.** -/
theorem IsQFrame.exists_perp_lagrangian {W : Submodule ℂ V} (hW : J.mapSubmodule W = Wᗮ) :
    ∃ n : Fin 5 → ℝ, dot n n = 1 ∧ ∀ w ∈ W, dot (axis (qcrd J a f w)) n = 0 := by
  have hdim : finrank ℂ W = 2 := by
    have h1 := W.finrank_add_finrank_orthogonal
    rw [← hW, finrank_mapSubmodule, hV] at h1
    omega
  set b := (stdOrthonormalBasis ℂ W).reindex (finCongr hdim)
  set u₁ : V := (b 0 : V)
  set u₂ : V := (b 1 : V)
  have hon := b.orthonormal
  have hu : IsQFrame J u₁ u₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hon.1 0
    · exact hon.1 1
    · exact hon.2 (show (0 : Fin 2) ≠ 1 by decide)
    · have hJ : J u₁ ∈ Wᗮ := hW ▸ J.map_mem_mapSubmodule (b 0).2
      exact (mem_orthogonal' W _).mp hJ _ (b 1).2
  obtain ⟨g₀, hg₀, e⟩ := h.exists_map_frame hV hu
  have hperp : ∀ w ∈ W, (qcrd J u₁ u₂ w 0).imJ = 0 ∧ (qcrd J u₁ u₂ w 0).imK = 0 ∧
      (qcrd J u₁ u₂ w 1).imJ = 0 ∧ (qcrd J u₁ u₂ w 1).imK = 0 := by
    intro w hw
    have z : ∀ u ∈ W, ⟪J u, w⟫_ℂ = 0 := fun u hu' => by
      have hJ : J u ∈ Wᗮ := hW ▸ J.map_mem_mapSubmodule hu'
      exact (mem_orthogonal' W _).mp hJ w hw
    have z1 := z u₁ (b 0).2
    have z2 := z u₂ (b 1).2
    simp only [qcrd, Matrix.cons_val_zero, Matrix.cons_val_one, qinner]
    exact ⟨by rw [z1]; rfl, by rw [z1]; rfl, by rw [z2]; rfl, by rw [z2]; rfl⟩
  refine ⟨rho (qmat J a f g₀.symm) (e5 3), ?_, fun w hw => ?_⟩
  · rw [h.dot_rho hV (symm_comm hg₀), dot_e5]; simp
  · rw [← h.dot_rho hV hg₀, ← h.axis_map hV hg₀, e,
      show rho (qmat J a f g₀) (rho (qmat J a f g₀.symm) (e5 3)) = e5 3 from by
        simpa using h.rho_symm_comp hV (symm_comm hg₀) (e5 3)]
    obtain ⟨h1, h2, h3, h4⟩ := hperp w hw
    simp only [dot, Fin.sum_univ_five, axis, e5]
    simp
    rw [h1, h2, h3, h4]; ring

omit h hV [FiniteDimensional ℂ V] in
/-- A unit vector `w` in the quaternionic line of a unit vector `v` has the same axis. -/
theorem axis_eq_of_mem_line {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hwv : w ∈ span ℂ {v, J v}) : axis (qcrd J a f w) = axis (qcrd J a f v) := by
  obtain ⟨c, d, e⟩ := Submodule.mem_span_pair.mp hwv
  set q : ℍ := ⟨c.re, c.im, d.re, d.im⟩
  have hq : w = J.qsmul q v := by
    rw [← e, qsmul_def]; rfl
  have hn : normSq q = 1 := by
    have := J.norm_qsmul q v
    rw [← hq, hw, hv, mul_one] at this
    rw [normSq_eq_norm_mul_self, ← this, one_mul]
  rw [hq, axis_qsmul, hn, one_smul]

omit h hV [FiniteDimensional ℂ V] in
/-- `ρ(g)` preserves a subspace for all `g` in a group generated by `S` if it does so for the
elements of `S`. -/
theorem rho_mem_closure {S : Set (V ≃ₗᵢ[ℂ] V)} (hSJ : ∀ s ∈ S, ∀ x, J (s x) = s (J x))
    {E : Submodule ℝ (Fin 5 → ℝ)} (hS : ∀ s ∈ S, ∀ y ∈ E, rho (qmat J a f s) y ∈ E)
    (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    ∀ g ∈ Subgroup.closure S, ∀ y ∈ E, rho (qmat J a f g) y ∈ E := by
  suffices key : ∀ g ∈ Subgroup.closure S, (∀ x, J (g x) = g (J x)) ∧
      ∀ y ∈ E, rho (qmat J a f g) y ∈ E from fun g hg => (key g hg).2
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact ⟨hSJ s hs, hS s hs⟩
  | one => exact ⟨fun _ => rfl, fun y hy => by rw [h.rho_one hV]; exact hy⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun v => by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]; rw [hx.1,
      hy.1], fun z hz => ?_⟩
    rw [h.rho_mul hV hx.1 hy.1, LinearMap.comp_apply]
    exact hx.2 _ (hy.2 z hz)
  | inv x _ hx =>
    have hxJ' : ∀ v, J (x⁻¹ v) = x⁻¹ (J v) := symm_comm hx.1
    refine ⟨hxJ', fun z hz => ?_⟩
    -- `ρ(x)` restricts to a bijection of `E`
    set T : E →ₗ[ℝ] E := (rho (qmat J a f x)).restrict hx.2
    have hinj : Function.Injective T := fun y y' e => by
      have e' := congrArg (fun u : E => rho (qmat J a f x.symm) (u : Fin 5 → ℝ)) e
      simp only [T, LinearMap.coe_restrict_apply, h.rho_symm_comp hV hx.1] at e'
      exact Subtype.ext e'
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨z, hz⟩
    have e : rho (qmat J a f ⇑(x⁻¹)) z = y := by
      have hy' : rho (qmat J a f x) y = z := congrArg Subtype.val hy
      rw [← hy']
      exact h.rho_symm_comp hV hx.1 y
    rw [e]; exact y.2

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.false_of_line {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hirr : ∀ U : Submodule ℝ (Fin 5 → ℝ), (∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U) →
      U = ⊥ ∨ U = ⊤)
    {v : V} (hv : ‖v‖ = 1) (hG : ∀ g ∈ G, rho (qmat J a f g) (axis (qcrd J a f v)) =
      axis (qcrd J a f v) ∨ rho (qmat J a f g) (axis (qcrd J a f v)) = -axis (qcrd J a f v)) :
    False := by
  set x := axis (qcrd J a f v)
  have hx : x ≠ 0 := fun e => by
    have := h.dot_axis_self hV hv
    rw [show axis (qcrd J a f v) = x from rfl, e] at this
    simp [dot] at this
  rcases hirr (span ℝ {x}) (fun g hg y hy => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
      rw [_root_.map_smul]
      rcases hG g hg with e | e <;> rw [e]
      · exact smul_mem _ _ (mem_span_singleton_self x)
      · exact smul_mem _ _ (neg_mem (mem_span_singleton_self x))) with e | e
  · exact hx (span_singleton_eq_bot.mp e)
  · have := finrank_span_singleton (K := ℝ) hx
    rw [e, finrank_top] at this
    simp at this

theorem IsQFrame.false_of_lagrangian {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hirr : ∀ U : Submodule ℝ (Fin 5 → ℝ), (∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U) →
      U = ⊥ ∨ U = ⊤)
    {W : Submodule ℂ V} (hW : J.mapSubmodule W = Wᗮ) {S : Set (V ≃ₗᵢ[ℂ] V)}
    (hSJ : ∀ s ∈ S, ∀ x, J (s x) = s (J x)) (hGS : Subgroup.closure S = G)
    (hS : ∀ s ∈ S, (∀ w ∈ W, s w ∈ W) ∨ ∀ w ∈ W, s w ∈ J.mapSubmodule W) : False := by
  set E : Submodule ℝ (Fin 5 → ℝ) := span ℝ ((fun w => axis (qcrd J a f w)) '' (W : Set V))
  have hinv : ∀ s ∈ S, ∀ y ∈ E, rho (qmat J a f s) y ∈ E := by
    intro s hs y hy
    refine span_induction (fun _ ⟨w, hw, e⟩ => ?_) (by simp) (fun _ _ _ _ h1 h2 => by
      rw [_root_.map_add]; exact add_mem h1 h2) (fun c _ _ h1 => by
      rw [_root_.map_smul]; exact smul_mem _ _ h1) hy
    rw [← e, ← h.axis_map hV (hSJ s hs)]
    rcases hS s hs with h1 | h1
    · exact subset_span ⟨s w, h1 w hw, rfl⟩
    · exact subset_span ⟨J (s w), J.mem_mapSubmodule.mp (h1 w hw), axis_J _⟩
  have hinvG := rho_mem_closure hSJ hinv h hV
  rw [hGS] at hinvG
  obtain ⟨n, hn, hperp⟩ := h.exists_perp_lagrangian hV hW
  have hdim : finrank ℂ W = 2 := by
    have h1 := W.finrank_add_finrank_orthogonal
    rw [← hW, finrank_mapSubmodule, hV] at h1
    omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ W)
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ W, ‖w‖ = 1 := by
    obtain ⟨w, hw⟩ := _root_.exists_ne (0 : W)
    refine ⟨(‖(w : V)‖⁻¹ : ℂ) • (w : V), smul_mem _ _ w.2, ?_⟩
    have : (w : V) ≠ 0 := fun e => hw (Subtype.ext e)
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr this)]
  rcases hirr E hinvG with e | e
  · have hx : axis (qcrd J a f w) ∈ E := subset_span ⟨w, hw, rfl⟩
    rw [e, mem_bot] at hx
    have := h.dot_axis_self hV hw1
    rw [hx] at this; simp [dot] at this
  · have hle : E ≤ LinearMap.ker (dotB.flip n) := span_le.mpr fun _ ⟨w, hw, e⟩ => by
      rw [← e]; exact hperp w hw
    have : n ∈ E := e ▸ mem_top
    have := hle this
    rw [LinearMap.mem_ker, LinearMap.flip_apply, dotB_apply, hn] at this
    exact one_ne_zero this

/-- **Primitivity criterion in dimension four.** A symplectic reflection group `G` with `ρ(G)`
irreducible on `ℝ⁵` acts primitively. -/
theorem IsQFrame.isPrimitive_of_irreducible {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hirr : ∀ U : Submodule ℝ (Fin 5 → ℝ), (∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U) →
      U = ⊥ ∨ U = ⊤) :
    Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ V)
  have hGJ := hG.2.1
  -- `G` is symplectically irreducible
  have hsirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
    intro E hE hinv
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := even_finrank_of_isStable hE
    have h0 : finrank ℂ E ≠ 0 := fun e => hne.1 (finrank_eq_zero.mp e)
    have h4 : finrank ℂ E ≠ 4 := fun e => hne.2 (eq_top_of_finrank_eq (by rw [e, hV]))
    have hle4 : finrank ℂ E ≤ 4 := hV ▸ E.finrank_le
    have h2 : finrank ℂ E = 2 := by omega
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ E)
    obtain ⟨v, hv, hv1⟩ : ∃ v ∈ E, ‖v‖ = 1 := by
      obtain ⟨w, hw⟩ := _root_.exists_ne (0 : E)
      refine ⟨(‖(w : V)‖⁻¹ : ℂ) • (w : V), smul_mem _ _ w.2, ?_⟩
      have : (w : V) ≠ 0 := fun e => hw (Subtype.ext e)
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr this)]
    have hEv : E = span ℂ {v, J v} := by
      have hle : span ℂ {v, J v} ≤ E := span_le.mpr (by
        rintro _ (rfl | rfl)
        · exact hv
        · exact hE v hv)
      refine (eq_of_le_of_finrank_eq hle ?_).symm
      have hon : Orthonormal ℂ ![v, J v] := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [inner_self_eq_norm_sq_to_K, hv1, norm_map_of_norm hv1, inner_self_map_eq_zero,
            inner_map_self]
      rw [h2, show ({v, J v} : Set V) = Set.range ![v, J v] by simp [Set.pair_comm],
        finrank_span_eq_card hon.linearIndependent]
      simp
    refine h.false_of_line hV hirr hv1 fun g hg => Or.inl ?_
    rw [← h.axis_map hV (hGJ g hg)]
    refine axis_eq_of_mem_line hv1 (by rw [LinearIsometryEquiv.norm_map, hv1]) ?_
    rw [← hEv]
    exact hinv _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  rcases classification hG hsirr with hcx | h2 | ⟨𝒲, _, -, -, h3, e, K, H, he, -⟩ |
      ⟨e₁, e₂, he, B, hB, -, w, hw, hiff⟩ |
      ⟨-, W, hW, f₁, f₂, -, -, -, u₁, u₂, hu₁, hu₂, hn₁, hn₂, h₁₂, s, hs, t, n, tw, -, -, hGe⟩ |
      hprim
  · exfalso
    obtain ⟨W, hWinv, hW⟩ := exists_lagrangian hGJ hsirr hcx
    exact h.false_of_lagrangian hV hirr hW hGJ (Subgroup.closure_eq G) fun g hg =>
      Or.inl fun w hw' => hWinv g hg ⟨w, hw', rfl⟩
  · omega
  · exfalso
    have := finrank_eq_card_basis he.basis.toBasis
    rw [hV, Fintype.card_sum] at this
    omega
  · exfalso
    have hwJ : ∀ x, J (w.symm x) = w.symm (J x) := symm_comm hw
    have hn1 : ‖e₁‖ = 1 := he.norm_eq 0
    have hn2 : ‖e₂‖ = 1 := he.norm_eq 1
    set v := w.symm e₁
    have hv1 : ‖v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hn1]
    have hv'1 : ‖w.symm e₂‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hn2]
    have hq : J.qinner v (w.symm e₂) = 0 := by
      rw [qinner_map J hwJ]
      have h01 : ⟪e₁, e₂⟫_ℂ = 0 := by
        simpa using he.inner_ne (i := (0 : Fin 2)) (j := 1) (by decide)
      have hJ01 : ⟪J e₁, e₂⟫_ℂ = 0 := by simpa using he.inner_map (0 : Fin 2) 1
      refine ext_fst_snd ?_ ?_
      · rw [fst_qinner, h01]; rfl
      · rw [snd_qinner, hJ01]; rfl
    refine h.false_of_line hV hirr hv1 fun g hg => ?_
    obtain ⟨-, p, -, hp⟩ := (hiff g).mpr hg
    have hgv : g v = w.symm ((w * g * w⁻¹) e₁) := by
      simp [v]
    rw [← h.axis_map hV (hGJ g hg), hgv]
    rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · left
      rw [h1, J.map_qsmul w.symm hwJ, axis_qsmul]
      have hn : normSq (p.1 : ℍ) = 1 := by
        have := J.norm_qsmul (p.1 : ℍ) e₁
        rw [← h1, LinearIsometryEquiv.norm_map, hn1, mul_one] at this
        rw [normSq_eq_norm_mul_self, ← this, one_mul]
      rw [hn, one_smul]
    · right
      rw [h1, J.map_qsmul w.symm hwJ, axis_qsmul]
      have hn : normSq (p.2 : ℍ) = 1 := by
        have := J.norm_qsmul (p.2 : ℍ) e₂
        rw [← h1, LinearIsometryEquiv.norm_map, hn1, hn2, mul_one] at this
        rw [normSq_eq_norm_mul_self, ← this, one_mul]
      rw [hn, one_smul, h.axis_eq_neg hV hv1 hv'1 hq]
  · exfalso
    have hdim : finrank ℂ W = 2 := by
      have h1 := W.finrank_add_finrank_orthogonal
      rw [← hW, finrank_mapSubmodule, hV] at h1
      omega
    set S : Set (V ≃ₗᵢ[ℂ] V) := ↑(extendGroup hW (cohenH f₁ f₂ t n tw)) ∪ {s}
    have hGS : Subgroup.closure S = G := by
      rw [hGe, cohenE, Subgroup.closure_union, Subgroup.closure_eq,
        ← Subgroup.zpowers_eq_closure]
    have hSJ : ∀ g ∈ S, ∀ x, J (g x) = g (J x) := by
      rintro g (⟨u, -, rfl⟩ | rfl) x
      · rw [extendHom_apply, extend_map_J]
      · exact hs.1 x
    refine h.false_of_lagrangian hV hirr hW hSJ hGS ?_
    rintro g (⟨u, -, rfl⟩ | rfl)
    · left
      intro x hx
      rw [extendHom_apply, extend_apply_of_mem hW hW u hx]
      exact Submodule.coe_mem _
    · right
      intro x hx
      obtain ⟨c₁, c₂, rfl⟩ := exists_eq_add_of_mem hdim hu₁ hu₂ hn₁ hn₂ h₁₂ hx
      rw [J.mem_mapSubmodule]
      simp only [_root_.map_add, _root_.map_smul, hs.2.1, hs.2.2, J.map_add, J.map_smul,
        J.map_neg, J.map_map, neg_neg]
      exact add_mem (smul_mem _ _ (neg_mem hu₂)) (smul_mem _ _ hu₁)
  · exact hprim

end OrderThree

end SymplecticReflectionGroup
