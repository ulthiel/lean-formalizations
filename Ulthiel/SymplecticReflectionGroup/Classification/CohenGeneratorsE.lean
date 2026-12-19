/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenGenerators

/-!
# Generating reflections of the models of `E(H)`

For each of Cohen's groups `H` [Coh80, Lemma 3.3] a finite set of reflections which generates `H`
together with the scalar `exp(2πi/2n)`, and the resulting finite set of generating reflections of
the model of `E(H)` on `ℂ⁴`. They describe the models of the groups `E(H)` by matrices
(`CohenGenerators`). The generating sets are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End UnitaryGroup ComplexReflectionGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

section CohenHGens

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (hV : finrank ℂ V = 2) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℂ = 0)

omit [FiniteDimensional ℂ V] in
theorem scalarIso_pow' (c : ℂ) (hc : ‖c‖ = 1) (k : ℕ) :
    (scalarIso c hc : V ≃ₗᵢ[ℂ] V) ^ k = scalarIso (c ^ k) (by rw [norm_pow, hc, one_pow]) := by
  induction k with
  | zero => ext v; simp [scalarIso_apply]
  | succ k ih =>
    ext v
    rw [pow_succ, ih]
    change (scalarIso (c ^ k) (by rw [norm_pow, hc, one_pow]) : V ≃ₗᵢ[ℂ] V) (scalarIso c hc v) = _
    simp only [scalarIso_apply, smul_smul, pow_succ]


theorem norm_c4 : ‖zetaT 8 ^ 3‖ = 1 := by rw [norm_pow, norm_zetaT, one_pow]

theorem norm_c22 : ‖Complex.I * zetaT 5‖ = 1 := by
  rw [norm_mul, Complex.norm_I, norm_zetaT, one_mul]

theorem norm_c20 : ‖-(zetaT 3 * zetaT 5 ^ 4)‖ = 1 := by
  rw [norm_neg, norm_mul, norm_pow, norm_zetaT, norm_zetaT, one_pow, one_mul]

open Classical in
/-- **Generating reflections of `H`**, in terms of the two generating reflections `ra`, `rb` of
the model group of type `t`: for `t = 4` and `χ = 1` or `n` odd three reflections of order `2`
(with roots at edges of the octahedron, generating `G₁₂`); for `t = 5` and `5 ∤ n` three
reflections of order `2` (`G₂₂`) if `2 ∣ n` and two of order `3` (`G₂₀`) otherwise; in the
remaining cases `ra` and `rb` (`G₄`, `G₈`, `G₁₆`). -/
noncomputable def eGens (t n : ℕ) (tw : Bool) (ra rb : V ≃ₗᵢ[ℂ] V) : Set (V ≃ₗᵢ[ℂ] V) :=
  if t = 4 ∧ (tw = false ∨ Odd n) then
    {scalarIso _ norm_c4 * (ra * ra * rb), scalarIso _ norm_c4 * (ra * rb * ra),
      scalarIso _ norm_c4 * (ra * rb * rb)}
  else if t = 5 ∧ ¬ 5 ∣ n ∧ 2 ∣ n then
    {scalarIso _ norm_c22 * (ra * ra * rb), scalarIso _ norm_c22 * (ra * rb * ra),
      scalarIso _ norm_c22 * (ra * rb * rb)}
  else if t = 5 ∧ ¬ 5 ∣ n then
    {scalarIso _ norm_c20 * (ra * rb), scalarIso _ norm_c20 * (rb * ra)}
  else {ra, rb}

theorem zetaT_eight_sq : zetaT 8 ^ 2 = zetaT 4 := by
  rw [zetaT, zetaT, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

include hV he₁ he₂ h₁₂

omit [FiniteDimensional ℂ V] in
/-- **A criterion for generators of `H`.** If `R ⊆ H` and the two generating reflections of the
model group lie in `⟨R⟩` up to scalars, then `R` and the scalar `exp(2πi/2n)` generate `H`. -/
theorem cohenH_eq_closure_of {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw)
    {ra rb : V ≃ₗᵢ[ℂ] V} (hra : ra ∈ reflSet e₁ (zetaT t))
    (hrb : rb ∈ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t)) {R : Set (V ≃ₗᵢ[ℂ] V)}
    (hR : R ⊆ cohenH e₁ e₂ t n tw) (hA : ra ∈ Subgroup.closure R ⊔ scalars)
    (hB : rb ∈ Subgroup.closure R ⊔ scalars) :
    cohenH e₁ e₂ t n tw = Subgroup.closure (R ∪ {scalarIso (zetaT (2 * n)) (norm_zetaT _)}) := by
  have htw := tw_imp_of_isCohenParam hpar
  have hn : 0 < 2 * n := by have := hpar.1; omega
  apply le_antisymm
  · intro x hx
    have hxM := ((mem_cohenH hV he₁ he₂ h₁₂ htw).mp hx).1
    have hM : modelGroup e₁ e₂ t ≤ Subgroup.closure R ⊔ scalars := by
      refine sup_le ((Subgroup.closure_le _).mpr ?_) le_sup_right
      rintro r (hr | hr)
      · rw [eq_of_mem_reflSet hr hra]; exact hA
      · rw [eq_of_mem_reflSet hr hrb]; exact hB
    obtain ⟨s, hs, g, hg, rfl⟩ := mem_sup_scalars_iff.mp (hM hxM)
    have hgH : g ∈ cohenH e₁ e₂ t n tw := (Subgroup.closure_le _).mpr hR hg
    have hsH : s ∈ cohenH e₁ e₂ t n tw := by
      have : s = s * g * g⁻¹ := by group
      rw [this]; exact Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hgH)
    refine Subgroup.mul_mem _ ?_ (Subgroup.closure_mono Set.subset_union_left hg)
    obtain ⟨c, hc⟩ := hs
    have hdet := ((mem_cohenH hV he₁ he₂ h₁₂ htw).mp hsH).2
    rw [cohenChar_of_mem_scalars hV he₁ he₂ h₁₂ ⟨c, hc⟩, det_of_mem_scalars hV hc,
      ← pow_mul] at hdet
    have : NeZero (2 * n) := ⟨hn.ne'⟩
    obtain ⟨k, -, hk⟩ := (zetaT_isPrimitiveRoot (t := 2 * n) hn.ne').eq_pow_of_pow_eq_one hdet
    have : s = (scalarIso (zetaT (2 * n)) (norm_zetaT _)) ^ k := by
      rw [scalarIso_pow']; ext v; rw [hc, scalarIso_apply, hk]
    rw [this]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_union_right _ rfl)) k
  · rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hR hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact scalarIso_mem_cohenH hV he₁ he₂ h₁₂ hpar _ (zetaT_isPrimitiveRoot hn.ne').pow_eq_one


omit [FiniteDimensional ℂ V] hV he₁ he₂ h₁₂ in
theorem mem_sup_of_smul_mem {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {s w : V ≃ₗᵢ[ℂ] V} (hs : s ∈ scalars)
    (h : s * w ∈ G) : w ∈ G ⊔ scalars := by
  have : w = s⁻¹ * (s * w) := by group
  rw [this]
  exact Subgroup.mul_mem _ (le_sup_right (a := G) (Subgroup.inv_mem _ hs)) (le_sup_left (b := scalars) h)

/-- An element `u` lies in `G S` if some `w ∈ G S` moves the first three vertex lines like `u`. -/
theorem mem_sup_of_vtx {t : ℕ} (ht : t = 3 ∨ t = 4 ∨ t = 5) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {u w : V ≃ₗᵢ[ℂ] V} (hw : w ∈ G ⊔ scalars)
    (h : ∀ i < 3, (ℂ ∙ ComplexReflectionGroup.vtx t e₁ e₂ i).map (linMap w) = (ℂ ∙ ComplexReflectionGroup.vtx t e₁ e₂ i).map (linMap u)) :
    u ∈ G ⊔ scalars := by
  have hfix : ∀ i < 3, (ℂ ∙ ComplexReflectionGroup.vtx t e₁ e₂ i).map (linMap (u⁻¹ * w)) = ℂ ∙ ComplexReflectionGroup.vtx t e₁ e₂ i := by
    intro i hi
    rw [map_linMap_mul, h i hi, ← map_linMap_mul, inv_mul_cancel, UnitaryGroup.map_linMap_one]
  have hr : ∀ i < 3, finrank ℂ (ℂ ∙ ComplexReflectionGroup.vtx t e₁ e₂ i) = 1 := fun i hi =>
    finrank_span_singleton (vtx_ne_zero he₁ he₂ h₁₂ ht i (by
      rcases ht with rfl | rfl | rfl <;> simp [nVtx] <;> omega))
  obtain ⟨h01, h02, h12⟩ := vtx_lines_ne he₁ he₂ h₁₂ ht
  have hs : u⁻¹ * w ∈ scalars := mem_scalars_of_fix_three hV (hr 0 (by norm_num))
    (hr 1 (by norm_num)) (hr 2 (by norm_num)) h01 h02 h12 (hfix 0 (by norm_num))
    (hfix 1 (by norm_num)) (hfix 2 (by norm_num))
  have : u = w * (u⁻¹ * w)⁻¹ := by group
  rw [this]
  exact Subgroup.mul_mem _ hw (le_sup_right (a := G) (Subgroup.inv_mem _ hs))


/-- The octahedral reflections `ra`, `rb` have sign `-1`. -/
theorem octSign_ra_rb {ra rb : V ≃ₗᵢ[ℂ] V} (hra : ra ∈ reflSet e₁ (zetaT 4))
    (hrb : rb ∈ reflSet (normRoot e₁ e₂ (cT 4)) (zetaT 4)) :
    octSign e₁ e₂ ra = -1 ∧ octSign e₁ e₂ rb = -1 := by
  have haM : ra ∈ modelGroup e₁ e₂ 4 :=
    le_sup_left (b := scalars) (Subgroup.subset_closure (Or.inl hra))
  have hbM : rb ∈ modelGroup e₁ e₂ 4 :=
    le_sup_left (b := scalars) (Subgroup.subset_closure (Or.inr hrb))
  have h4 : zetaT 4 ^ 4 = 1 := (zetaT_isPrimitiveRoot (by norm_num)).pow_eq_one
  have h2 : zetaT 4 ^ 2 ≠ 1 := by rw [zetaT_sq_four]; norm_num
  have hv0 : (ℂ ∙ e₁) ∈ vtxLines 4 e₁ e₂ := ⟨0, by simp [nVtx], by simp [vtx_four, vO]⟩
  have hv2 : (ℂ ∙ normRoot e₁ e₂ (cT 4)) ∈ vtxLines 4 e₁ e₂ :=
    ⟨2, by simp [nVtx], by rw [span_normRoot_four, vtx_four]⟩
  exact ⟨(octSign_of_mem_reflSet hV he₁ he₂ h₁₂ he₁ zetaT_four_ne.1 hra haM).1 hv0 h4 h2,
    (octSign_of_mem_reflSet hV he₁ he₂ h₁₂ (norm_normRoot he₁ he₂ h₁₂ (cT_nonneg 4)
      (cT_le_one 4)) zetaT_four_ne.1 hrb hbM).1 hv2 h4 h2⟩

set_option linter.unusedSimpArgs false in
/-- **Generators of Cohen's groups `H`**: the reflections `eGens` and the scalar `exp(2πi/2n)`. -/
theorem cohenH_eq_closure_eGens {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw)
    {ra rb : V ≃ₗᵢ[ℂ] V} (hra : ra ∈ reflSet e₁ (zetaT t))
    (hrb : rb ∈ reflSet (normRoot e₁ e₂ (cT t)) (zetaT t)) :
    cohenH e₁ e₂ t n tw = Subgroup.closure (eGens t n tw ra rb ∪
      {scalarIso (zetaT (2 * n)) (norm_zetaT _)}) := by
  have htw := tw_imp_of_isCohenParam hpar
  have haM : ra ∈ modelGroup e₁ e₂ t :=
    le_sup_left (b := scalars) (Subgroup.subset_closure (Or.inl hra))
  have hbM : rb ∈ modelGroup e₁ e₂ t :=
    le_sup_left (b := scalars) (Subgroup.subset_closure (Or.inr hrb))
  have hsM : ∀ c (hc : ‖c‖ = 1), (scalarIso c hc : V ≃ₗᵢ[ℂ] V) ∈ modelGroup e₁ e₂ t :=
    fun c hc => le_sup_right (a := Subgroup.closure _) (scalarIso_mem c hc)
  have hda : LinearMap.det (linMap ra) = zetaT t := det_of_mem_reflSet hV he₁ hra
  have hdb : LinearMap.det (linMap rb) = zetaT t :=
    det_of_mem_reflSet hV (norm_normRoot he₁ he₂ h₁₂ (cT_nonneg t) (cT_le_one t)) hrb
  have hds : ∀ c (hc : ‖c‖ = 1), LinearMap.det (linMap (scalarIso c hc : V ≃ₗᵢ[ℂ] V)) = c ^ 2 :=
    fun c hc => det_of_mem_scalars hV (scalarIso_apply c hc)
  have hmem : ∀ x, x ∈ modelGroup e₁ e₂ t →
      LinearMap.det (linMap x) ^ n = cohenChar e₁ e₂ tw x → x ∈ cohenH e₁ e₂ t n tw :=
    fun x hx h => (mem_cohenH hV he₁ he₂ h₁₂ htw).mpr ⟨hx, h⟩
  have hχ1 : tw = false → ∀ x, cohenChar e₁ e₂ tw x = 1 := fun h x => by simp [cohenChar, h]
  have hsub : ∀ {R : Set (V ≃ₗᵢ[ℂ] V)} {c : ℂ} (hc : ‖c‖ = 1) {w : V ≃ₗᵢ[ℂ] V},
      scalarIso c hc * w ∈ R → w ∈ Subgroup.closure R ⊔ scalars := fun hc _ h =>
    mem_sup_of_smul_mem (scalarIso_mem _ hc) (Subgroup.subset_closure h)
  have h5 : zetaT 5 ^ 5 = 1 := (zetaT_isPrimitiveRoot (by norm_num)).pow_eq_one
  unfold eGens
  split_ifs with h4 h22 h20
  · -- `t = 4`: three reflections of order `2` with roots at edges.
    obtain ⟨rfl, htwn⟩ := h4
    obtain ⟨hoa, hob⟩ := octSign_ra_rb hV he₁ he₂ h₁₂ hra hrb
    have hdet : (zetaT 8 ^ 3) ^ 2 * (zetaT 4 * zetaT 4 * zetaT 4) = -1 := by
      rw [show (zetaT 8 ^ 3) ^ 2 = (zetaT 8 ^ 2) ^ 3 by ring, zetaT_eight_sq]
      linear_combination (zetaT 4 ^ 4 - zetaT 4 ^ 2 + 1) * zetaT_sq_four
    have hn : (-1 : ℂ) ^ n = if tw then -1 else 1 := by
      rcases htwn with rfl | hodd
      · obtain ⟨j, hj⟩ := (hpar.2.resolve_left (by simp)).elim (fun h => h.2.1)
          (fun h => by rcases h with ⟨-, -, h⟩ | ⟨h, -, -⟩ <;> simp_all)
        simp [hj, pow_mul]
      · cases tw
        · obtain ⟨j, hj⟩ := (hpar.2.resolve_left (by simp)).elim (fun h => h.2.1)
            (fun h => by rcases h with ⟨-, -, h⟩ | ⟨h, -, -⟩ <;> simp_all)
          simp [hj, pow_mul]
        · simp [hodd.neg_one_pow]
    refine cohenH_eq_closure_of hV he₁ he₂ h₁₂ hpar hra hrb ?_ ?_ ?_
    · have hw : ∀ w, w ∈ modelGroup e₁ e₂ 4 → LinearMap.det (linMap w) = zetaT 4 ^ 3 →
          (tw = true → octSign e₁ e₂ w = -1) →
          scalarIso _ norm_c4 * w ∈ cohenH e₁ e₂ 4 n tw := by
        intro w hwM hdw hsw
        refine hmem _ (Subgroup.mul_mem _ (hsM _ _) hwM) ?_
        rw [linMap_mul, LinearMap.det_comp, hds, hdw,
          show (zetaT 8 ^ 3) ^ 2 * zetaT 4 ^ 3 = -1 by rw [← hdet]; ring, hn]
        cases tw
        · simp [cohenChar]
        · simp only [cohenChar, ite_true]
          rw [octSign_mul hV he₁ he₂ h₁₂ (hsM _ _) hwM,
            octSign_of_mem_scalars hV he₁ he₂ h₁₂ (scalarIso_mem _ _), hsw rfl]
          simp
      have hm := fun x y (hx : x ∈ modelGroup e₁ e₂ 4) (hy : y ∈ modelGroup e₁ e₂ 4) =>
        octSign_mul hV he₁ he₂ h₁₂ hx hy
      have hM := fun x y (hx : x ∈ modelGroup e₁ e₂ 4) (hy : y ∈ modelGroup e₁ e₂ 4) =>
        Subgroup.mul_mem _ hx hy
      rintro x (rfl | rfl | rfl)
      · refine hw _ (hM _ _ (hM _ _ haM haM) hbM) ?_ fun _ => ?_
        · simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring
        · rw [hm _ _ (hM _ _ haM haM) hbM, hm _ _ haM haM, hoa, hob]; rfl
      · refine hw _ (hM _ _ (hM _ _ haM hbM) haM) ?_ fun _ => ?_
        · simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring
        · rw [hm _ _ (hM _ _ haM hbM) haM, hm _ _ haM hbM, hoa, hob]; rfl
      · refine hw _ (hM _ _ (hM _ _ haM hbM) hbM) ?_ fun _ => ?_
        · simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring
        · rw [hm _ _ (hM _ _ haM hbM) hbM, hm _ _ haM hbM, hoa, hob]; rfl
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inl rfl)) (w := (ra * rb * ra) *
        (ra * rb * rb) * (ra * ra * rb)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (hsub norm_c4 (by simp)) (hsub norm_c4 (by simp))) (hsub norm_c4 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_four, map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ hra, lO_one_1 he₁ he₂ h₁₂ hra, lO_one_2 he₁ he₂ h₁₂ hra, lO_one_3 he₁ he₂ h₁₂ hra, lO_one_4 he₁ he₂ h₁₂ hra, lO_one_5 he₁ he₂ h₁₂ hra, lO_two_0 he₁ he₂ h₁₂ hrb, lO_two_1 he₁ he₂ h₁₂ hrb, lO_two_2 he₁ he₂ h₁₂ hrb, lO_two_3 he₁ he₂ h₁₂ hrb, lO_two_4 he₁ he₂ h₁₂ hrb, lO_two_5 he₁ he₂ h₁₂ hrb]
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inl rfl)) (w := (ra * rb * rb) *
        (ra * ra * rb) * (ra * rb * ra)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (hsub norm_c4 (by simp)) (hsub norm_c4 (by simp))) (hsub norm_c4 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_four, map_linMap_mul, lO_one_0 he₁ he₂ h₁₂ hra, lO_one_1 he₁ he₂ h₁₂ hra, lO_one_2 he₁ he₂ h₁₂ hra, lO_one_3 he₁ he₂ h₁₂ hra, lO_one_4 he₁ he₂ h₁₂ hra, lO_one_5 he₁ he₂ h₁₂ hra, lO_two_0 he₁ he₂ h₁₂ hrb, lO_two_1 he₁ he₂ h₁₂ hrb, lO_two_2 he₁ he₂ h₁₂ hrb, lO_two_3 he₁ he₂ h₁₂ hrb, lO_two_4 he₁ he₂ h₁₂ hrb, lO_two_5 he₁ he₂ h₁₂ hrb]
  · -- `t = 5`, `2 ∣ n`: three reflections of order `2`.
    obtain ⟨rfl, -, ⟨j, hj⟩⟩ := h22
    have htw' : tw = false := by
      by_contra h; exact absurd (htw (by simpa using h)) (by norm_num)
    have hw : ∀ w, w ∈ modelGroup e₁ e₂ 5 → LinearMap.det (linMap w) = zetaT 5 ^ 3 →
        scalarIso _ norm_c22 * w ∈ cohenH e₁ e₂ 5 n tw := by
      intro w hwM hdw
      refine hmem _ (Subgroup.mul_mem _ (hsM _ _) hwM) ?_
      rw [linMap_mul, LinearMap.det_comp, hds, hdw, hχ1 htw',
        show (Complex.I * zetaT 5) ^ 2 * zetaT 5 ^ 3 = -1 by
          linear_combination (-1 : ℂ) * h5 + zetaT 5 ^ 5 * Complex.I_sq, hj, pow_mul]
      norm_num
    have hM := fun x y (hx : x ∈ modelGroup e₁ e₂ 5) (hy : y ∈ modelGroup e₁ e₂ 5) =>
      Subgroup.mul_mem _ hx hy
    refine cohenH_eq_closure_of hV he₁ he₂ h₁₂ hpar hra hrb ?_ ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · exact hw _ (hM _ _ (hM _ _ haM haM) hbM) (by
          simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring)
      · exact hw _ (hM _ _ (hM _ _ haM hbM) haM) (by
          simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring)
      · exact hw _ (hM _ _ (hM _ _ haM hbM) hbM) (by
          simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring)
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inr rfl)) (w := (ra * rb * rb) *
        (ra * rb * ra) * (ra * ra * rb) * (ra * rb * rb)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (hsub norm_c22 (by simp)) (hsub norm_c22 (by simp)))
          (hsub norm_c22 (by simp))) (hsub norm_c22 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_five, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ hra, lI_one_1 he₁ he₂ h₁₂ hra, lI_one_2 he₁ he₂ h₁₂ hra, lI_one_3 he₁ he₂ h₁₂ hra, lI_one_4 he₁ he₂ h₁₂ hra, lI_one_5 he₁ he₂ h₁₂ hra, lI_one_6 he₁ he₂ h₁₂ hra, lI_one_7 he₁ he₂ h₁₂ hra, lI_one_8 he₁ he₂ h₁₂ hra, lI_one_9 he₁ he₂ h₁₂ hra, lI_one_10 he₁ he₂ h₁₂ hra, lI_one_11 he₁ he₂ h₁₂ hra, lI_two_0 he₁ he₂ h₁₂ hrb, lI_two_1 he₁ he₂ h₁₂ hrb, lI_two_2 he₁ he₂ h₁₂ hrb, lI_two_3 he₁ he₂ h₁₂ hrb, lI_two_4 he₁ he₂ h₁₂ hrb, lI_two_5 he₁ he₂ h₁₂ hrb, lI_two_6 he₁ he₂ h₁₂ hrb, lI_two_7 he₁ he₂ h₁₂ hrb, lI_two_8 he₁ he₂ h₁₂ hrb, lI_two_9 he₁ he₂ h₁₂ hrb, lI_two_10 he₁ he₂ h₁₂ hrb, lI_two_11 he₁ he₂ h₁₂ hrb]
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inr rfl)) (w := (ra * ra * rb) *
        (ra * rb * rb) * (ra * rb * ra) * (ra * ra * rb)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (hsub norm_c22 (by simp)) (hsub norm_c22 (by simp)))
          (hsub norm_c22 (by simp))) (hsub norm_c22 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_five, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ hra, lI_one_1 he₁ he₂ h₁₂ hra, lI_one_2 he₁ he₂ h₁₂ hra, lI_one_3 he₁ he₂ h₁₂ hra, lI_one_4 he₁ he₂ h₁₂ hra, lI_one_5 he₁ he₂ h₁₂ hra, lI_one_6 he₁ he₂ h₁₂ hra, lI_one_7 he₁ he₂ h₁₂ hra, lI_one_8 he₁ he₂ h₁₂ hra, lI_one_9 he₁ he₂ h₁₂ hra, lI_one_10 he₁ he₂ h₁₂ hra, lI_one_11 he₁ he₂ h₁₂ hra, lI_two_0 he₁ he₂ h₁₂ hrb, lI_two_1 he₁ he₂ h₁₂ hrb, lI_two_2 he₁ he₂ h₁₂ hrb, lI_two_3 he₁ he₂ h₁₂ hrb, lI_two_4 he₁ he₂ h₁₂ hrb, lI_two_5 he₁ he₂ h₁₂ hrb, lI_two_6 he₁ he₂ h₁₂ hrb, lI_two_7 he₁ he₂ h₁₂ hrb, lI_two_8 he₁ he₂ h₁₂ hrb, lI_two_9 he₁ he₂ h₁₂ hrb, lI_two_10 he₁ he₂ h₁₂ hrb, lI_two_11 he₁ he₂ h₁₂ hrb]
  · -- `t = 5`, `3 ∣ n`: two reflections of order `3`.
    obtain ⟨rfl, h5n⟩ := h20
    have htw' : tw = false := by
      by_contra h; exact absurd (htw (by simpa using h)) (by norm_num)
    have h3n : 3 ∣ n := by
      rcases hpar.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h | h, -⟩
      · omega
      · omega
      · omega
      · exact absurd ⟨rfl, h5n, h⟩ h22
      · exact h
      · exact absurd h h5n
    obtain ⟨j, hj⟩ := h3n
    have h3 : zetaT 3 ^ 3 = 1 := (zetaT_isPrimitiveRoot (by norm_num)).pow_eq_one
    have hw : ∀ w, w ∈ modelGroup e₁ e₂ 5 → LinearMap.det (linMap w) = zetaT 5 ^ 2 →
        scalarIso _ norm_c20 * w ∈ cohenH e₁ e₂ 5 n tw := by
      intro w hwM hdw
      refine hmem _ (Subgroup.mul_mem _ (hsM _ _) hwM) ?_
      rw [linMap_mul, LinearMap.det_comp, hds, hdw, hχ1 htw',
        show (-(zetaT 3 * zetaT 5 ^ 4)) ^ 2 * zetaT 5 ^ 2 = zetaT 3 ^ 2 by
          linear_combination zetaT 3 ^ 2 * (zetaT 5 ^ 5 + 1) * h5, hj, ← pow_mul,
        show 2 * (3 * j) = 3 * (2 * j) by ring, pow_mul, h3, one_pow]
    have hM := fun x y (hx : x ∈ modelGroup e₁ e₂ 5) (hy : y ∈ modelGroup e₁ e₂ 5) =>
      Subgroup.mul_mem _ hx hy
    refine cohenH_eq_closure_of hV he₁ he₂ h₁₂ hpar hra hrb ?_ ?_ ?_
    · rintro x (rfl | rfl)
      · exact hw _ (hM _ _ haM hbM) (by simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring)
      · exact hw _ (hM _ _ hbM haM) (by simp only [linMap_mul, LinearMap.det_comp, hda, hdb]; ring)
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inr rfl)) (w := (rb * ra) *
        (ra * rb) * (rb * ra) * (ra * rb)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (hsub norm_c20 (by simp)) (hsub norm_c20 (by simp)))
          (hsub norm_c20 (by simp))) (hsub norm_c20 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_five, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ hra, lI_one_1 he₁ he₂ h₁₂ hra, lI_one_2 he₁ he₂ h₁₂ hra, lI_one_3 he₁ he₂ h₁₂ hra, lI_one_4 he₁ he₂ h₁₂ hra, lI_one_5 he₁ he₂ h₁₂ hra, lI_one_6 he₁ he₂ h₁₂ hra, lI_one_7 he₁ he₂ h₁₂ hra, lI_one_8 he₁ he₂ h₁₂ hra, lI_one_9 he₁ he₂ h₁₂ hra, lI_one_10 he₁ he₂ h₁₂ hra, lI_one_11 he₁ he₂ h₁₂ hra, lI_two_0 he₁ he₂ h₁₂ hrb, lI_two_1 he₁ he₂ h₁₂ hrb, lI_two_2 he₁ he₂ h₁₂ hrb, lI_two_3 he₁ he₂ h₁₂ hrb, lI_two_4 he₁ he₂ h₁₂ hrb, lI_two_5 he₁ he₂ h₁₂ hrb, lI_two_6 he₁ he₂ h₁₂ hrb, lI_two_7 he₁ he₂ h₁₂ hrb, lI_two_8 he₁ he₂ h₁₂ hrb, lI_two_9 he₁ he₂ h₁₂ hrb, lI_two_10 he₁ he₂ h₁₂ hrb, lI_two_11 he₁ he₂ h₁₂ hrb]
    · refine mem_sup_of_vtx hV he₁ he₂ h₁₂ (Or.inr (Or.inr rfl)) (w := (ra * rb) *
        (rb * ra) * (ra * rb) * (rb * ra)) (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (hsub norm_c20 (by simp)) (hsub norm_c20 (by simp)))
          (hsub norm_c20 (by simp))) (hsub norm_c20 (by simp))) ?_
      intro i hi
      interval_cases i <;> simp only [vtx_five, map_linMap_mul, lI_one_0 he₁ he₂ h₁₂ hra, lI_one_1 he₁ he₂ h₁₂ hra, lI_one_2 he₁ he₂ h₁₂ hra, lI_one_3 he₁ he₂ h₁₂ hra, lI_one_4 he₁ he₂ h₁₂ hra, lI_one_5 he₁ he₂ h₁₂ hra, lI_one_6 he₁ he₂ h₁₂ hra, lI_one_7 he₁ he₂ h₁₂ hra, lI_one_8 he₁ he₂ h₁₂ hra, lI_one_9 he₁ he₂ h₁₂ hra, lI_one_10 he₁ he₂ h₁₂ hra, lI_one_11 he₁ he₂ h₁₂ hra, lI_two_0 he₁ he₂ h₁₂ hrb, lI_two_1 he₁ he₂ h₁₂ hrb, lI_two_2 he₁ he₂ h₁₂ hrb, lI_two_3 he₁ he₂ h₁₂ hrb, lI_two_4 he₁ he₂ h₁₂ hrb, lI_two_5 he₁ he₂ h₁₂ hrb, lI_two_6 he₁ he₂ h₁₂ hrb, lI_two_7 he₁ he₂ h₁₂ hrb, lI_two_8 he₁ he₂ h₁₂ hrb, lI_two_9 he₁ he₂ h₁₂ hrb, lI_two_10 he₁ he₂ h₁₂ hrb, lI_two_11 he₁ he₂ h₁₂ hrb]
  · -- the remaining cases: `ra` and `rb`.
    have hab : ∀ x ∈ ({ra, rb} : Set (V ≃ₗᵢ[ℂ] V)), x ∈ modelGroup e₁ e₂ t ∧
        LinearMap.det (linMap x) = zetaT t ∧ (t = 4 → octSign e₁ e₂ x = -1) := by
      rintro x (rfl | rfl)
      · exact ⟨haM, hda, fun h => by subst h; exact (octSign_ra_rb hV he₁ he₂ h₁₂ hra hrb).1⟩
      · exact ⟨hbM, hdb, fun h => by subst h; exact (octSign_ra_rb hV he₁ he₂ h₁₂ hra hrb).2⟩
    refine cohenH_eq_closure_of hV he₁ he₂ h₁₂ hpar hra hrb ?_
      (le_sup_left (b := scalars) (Subgroup.subset_closure (by simp)))
      (le_sup_left (b := scalars) (Subgroup.subset_closure (by simp)))
    intro x hx
    obtain ⟨hxM, hdx, hsx⟩ := hab x hx
    refine hmem x hxM ?_
    rw [hdx]
    rcases hpar with ⟨-, ⟨rfl, ⟨j, rfl⟩, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, h4n, rfl⟩ | ⟨rfl, h5n, rfl⟩⟩
    · rw [hχ1 rfl, pow_mul, (zetaT_isPrimitiveRoot (by norm_num)).pow_eq_one, one_pow]
    · exact absurd ⟨rfl, Or.inl rfl⟩ h4
    · have hev : Even n := by
        by_contra h; exact h4 ⟨rfl, Or.inr (Nat.not_even_iff_odd.mp h)⟩
      obtain ⟨j, rfl⟩ := hev
      have hj : Odd j := by
        by_contra h; obtain ⟨i, rfl⟩ := Nat.not_odd_iff_even.mp h; exact h4n ⟨i, by ring⟩
      simp only [cohenChar, ite_true, hsx rfl]
      rw [← two_mul, pow_mul, zetaT_sq_four, hj.neg_one_pow]; simp
    · have h5' : 5 ∣ n := by
        by_contra h
        rcases h5n with h' | h' | h'
        · exact h22 ⟨rfl, h, h'⟩
        · exact h20 ⟨rfl, h⟩
        · exact h h'
      obtain ⟨j, rfl⟩ := h5'
      rw [hχ1 rfl, pow_mul, h5, one_pow]

end CohenHGens

end SymplecticReflectionGroup

namespace SymplecticReflectionGroup

/-! ### The model of `E(H)` on `ℂ⁴` -/

section EModel

open Matrix

/-- The matrix `diag(ζ, 1)`, `ζ = exp(2πi/t)`, of the first generating reflection of the model
group of type `t`. -/
noncomputable def mA (t : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![zetaT t, 0; 0, 1]

/-- The matrix `1 + (ζ - 1) u u*` of the second generating reflection of the model group of type
`t`, with root `u = (√c, √(1 - c))`, `c = cT t`. Here `c = 1/3, 1/2, (5 + √5)/10` and
`√c √(1 - c) = √2/3, 1/2, √5/5` for `t = 3, 4, 5`. -/
noncomputable def mB (t : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + (zetaT t - 1) * cT t, (zetaT t - 1) * ((√(cT t) * √(1 - cT t) : ℝ) : ℂ);
    (zetaT t - 1) * ((√(cT t) * √(1 - cT t) : ℝ) : ℂ), 1 + (zetaT t - 1) * (1 - cT t)]

open Classical in
/-- The matrices of the generating reflections `eGens` of `H` in the standard basis. -/
noncomputable def eGenMats (t n : ℕ) (tw : Bool) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  if t = 4 ∧ (tw = false ∨ Odd n) then
    {(zetaT 8 ^ 3) • (mA t * mA t * mB t), (zetaT 8 ^ 3) • (mA t * mB t * mA t),
      (zetaT 8 ^ 3) • (mA t * mB t * mB t)}
  else if t = 5 ∧ ¬ 5 ∣ n ∧ 2 ∣ n then
    {(Complex.I * zetaT 5) • (mA t * mA t * mB t), (Complex.I * zetaT 5) • (mA t * mB t * mA t),
      (Complex.I * zetaT 5) • (mA t * mB t * mB t)}
  else if t = 5 ∧ ¬ 5 ∣ n then
    {(-(zetaT 3 * zetaT 5 ^ 4)) • (mA t * mB t), (-(zetaT 3 * zetaT 5 ^ 4)) • (mB t * mA t)}
  else {mA t, mB t}

/-- The matrix `diag(ζ, ζ, ζ̄, ζ̄) S` for `ζ = exp(2πi/2n)` and Cohen's reflection `S`. -/
noncomputable def scalSwap (n : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (zetaT (2 * n) • 1) 0 0 ((zetaT (2 * n) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map star) *
    swapMatrix

/-- **The generating reflections of the model of `E(H)`**: `diag(A, Ā)` for `A ∈ eGenMats`,
Cohen's reflection `S = swapMatrix` and `diag(ζ, ζ, ζ̄, ζ̄) S` for `ζ = exp(2πi/2n)`. -/
noncomputable def eReflMats (t n : ℕ) (tw : Bool) :
    Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
  {M | ∃ A ∈ eGenMats t n tw, M = fromBlocks A 0 0 (A.map star)} ∪ {swapMatrix, scalSwap n}

/-- The matrix of a map given in coordinates of the standard basis of `stdW 2`. -/
theorem wMatrix_of_apply {h : stdW 2 ≃ₗᵢ[ℂ] stdW 2} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ p q : ℂ, h (p • (isFrame_stdFrame 2).spanBasis 0 + q • (isFrame_stdFrame 2).spanBasis 1)
      = (M 0 0 * p + M 0 1 * q) • (isFrame_stdFrame 2).spanBasis 0 +
        (M 1 0 * p + M 1 1 * q) • (isFrame_stdFrame 2).spanBasis 1) :
    wMatrix h = M := by
  have hF : ∀ j, (⟨stdFrame 2 j, Submodule.subset_span (Set.mem_range_self j)⟩ : stdW 2) =
      (isFrame_stdFrame 2).spanBasis j := fun j =>
    Subtype.ext ((isFrame_stdFrame 2).coe_spanBasis j).symm
  have h0 : (isFrame_stdFrame 2).spanBasis 0 = (1 : ℂ) • (isFrame_stdFrame 2).spanBasis 0 +
      (0 : ℂ) • (isFrame_stdFrame 2).spanBasis 1 := by simp
  have h1 : (isFrame_stdFrame 2).spanBasis 1 = (0 : ℂ) • (isFrame_stdFrame 2).spanBasis 0 +
      (1 : ℂ) • (isFrame_stdFrame 2).spanBasis 1 := by simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, wMatrix_apply, hF]
  · rw [h0, hM]; simp [(isFrame_stdFrame 2).coe_spanBasis, stdFrame]
  · rw [h1, hM]; simp [(isFrame_stdFrame 2).coe_spanBasis, stdFrame]
  · rw [h0, hM]; simp [(isFrame_stdFrame 2).coe_spanBasis, stdFrame]
  · rw [h1, hM]; simp [(isFrame_stdFrame 2).coe_spanBasis, stdFrame]


theorem wMatrix_scalarIso (c : ℂ) (hc : ‖c‖ = 1) :
    wMatrix (scalarIso (V := stdW 2) c hc) = c • 1 :=
  wMatrix_of_apply fun p q => by rw [scalarIso_apply]; simp [smul_add, smul_smul]

section Std

variable (t : ℕ)

/-- The first generating reflection of the model group in the standard basis of `stdW 2`. -/
noncomputable abbrev stdRa : stdW 2 ≃ₗᵢ[ℂ] stdW 2 :=
  reflIso ((isFrame_stdFrame 2).spanBasis 0) (zetaT t)
    ((isFrame_stdFrame 2).spanBasis.orthonormal.1 0) (norm_zetaT t)

/-- The second generating reflection of the model group in the standard basis of `stdW 2`. -/
noncomputable abbrev stdRb : stdW 2 ≃ₗᵢ[ℂ] stdW 2 :=
  reflIso (normRoot ((isFrame_stdFrame 2).spanBasis 0) ((isFrame_stdFrame 2).spanBasis 1) (cT t))
    (zetaT t) (norm_normRoot ((isFrame_stdFrame 2).spanBasis.orthonormal.1 0)
      ((isFrame_stdFrame 2).spanBasis.orthonormal.1 1)
      ((isFrame_stdFrame 2).spanBasis.orthonormal.2 (by decide)) (cT_nonneg t) (cT_le_one t))
    (norm_zetaT t)

theorem wMatrix_stdRa : wMatrix (stdRa t) = mA t :=
  wMatrix_of_apply fun p q => by
    rw [reflSet_e₁_apply ((isFrame_stdFrame 2).spanBasis.orthonormal.1 0)
      ((isFrame_stdFrame 2).spanBasis.orthonormal.2 (by decide)) (reflIso_mem _ _ _ _)]
    simp [mA]

theorem wMatrix_stdRb : wMatrix (stdRb t) = mB t :=
  wMatrix_of_apply fun p q => by
    rw [reflSet_normRoot_apply ((isFrame_stdFrame 2).spanBasis.orthonormal.1 0)
      ((isFrame_stdFrame 2).spanBasis.orthonormal.1 1)
      ((isFrame_stdFrame 2).spanBasis.orthonormal.2 (by decide)) (cT_nonneg t) (cT_le_one t)
      (reflIso_mem _ _ _ _)]
    simp only [mB, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Fin.isValue]
    congr 1 <;> congr 1 <;> ring

theorem eGenMats_eq_image (n : ℕ) (tw : Bool) :
    eGenMats t n tw = wMatrix '' eGens (V := stdW 2) t n tw (stdRa t) (stdRb t) := by
  unfold eGenMats eGens
  split_ifs <;> simp only [Set.image_insert_eq, Set.image_singleton, wMatrix_mul,
    wMatrix_scalarIso, wMatrix_stdRa, wMatrix_stdRb, Matrix.smul_mul, one_mul]

end Std

/-- **Generating reflections of the model of `E(H)`.** The model of `E(H)` on `ℂ⁴` is generated
by the elements whose matrices in the standard basis lie in `eReflMats`. -/
theorem eModel_eq_closure {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw) :
    eModel t n tw = Subgroup.closure {g | eucMatrix g ∈ eReflMats t n tw} := by
  have hb := (isFrame_stdFrame 2).spanBasis.orthonormal
  have hH := cohenH_eq_closure_eGens (finrank_stdW 2) (hb.1 0) (hb.1 1) (hb.2 (by decide)) hpar
    (reflIso_mem _ _ _ _) (reflIso_mem _ _ _ _) (ra := stdRa t) (rb := stdRb t)
  set ζs := scalarIso (V := stdW 2) (zetaT (2 * n)) (norm_zetaT _)
  set E := extendHom (isLagrangian_stdW 2)
  have hT : ∀ g, eucMatrix g ∈ eReflMats t n tw ↔
      (∃ h ∈ eGens (V := stdW 2) t n tw (stdRa t) (stdRb t), E h = g) ∨ g = stdSwap ∨ g = E ζs * stdSwap := by
    intro g
    simp only [eReflMats, eGenMats_eq_image, Set.mem_union, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine or_congr ⟨?_, ?_⟩ (or_congr ?_ ?_)
    · rintro ⟨_, ⟨h, hh, rfl⟩, hg⟩
      exact ⟨h, hh, eucMatrix_injective (by rw [hg]; exact eucMatrix_extend h)⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, eucMatrix_extend h⟩
    · rw [← eucMatrix_stdSwap, eucMatrix_injective.eq_iff]
    · rw [scalSwap, ← wMatrix_scalarIso, ← eucMatrix_extend, ← eucMatrix_stdSwap, ← eucMatrix_mul,
        eucMatrix_injective.eq_iff]
      rfl
  rw [eModel, cohenE, hH, extendGroup, MonoidHom.map_closure, Subgroup.zpowers_eq_closure,
    ← Subgroup.closure_union]
  apply closure_eq_closure_of
  · rintro x (⟨h, hh | hh, rfl⟩ | hx)
    · exact Subgroup.subset_closure ((hT _).mpr (Or.inl ⟨h, hh, rfl⟩))
    · rw [Set.mem_singleton_iff.mp hh]
      have : E ζs = (E ζs * stdSwap) * stdSwap⁻¹ := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ((hT _).mpr (Or.inr (Or.inr rfl))))
        (Subgroup.inv_mem _ (Subgroup.subset_closure ((hT _).mpr (Or.inr (Or.inl rfl)))))
    · rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.subset_closure ((hT _).mpr (Or.inr (Or.inl rfl)))
  · intro g hg
    rcases (hT g).mp hg with ⟨h, hh, rfl⟩ | rfl | rfl
    · exact Subgroup.subset_closure (Or.inl ⟨h, Or.inl hh, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr rfl)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨ζs, Or.inr rfl, rfl⟩))
        (Subgroup.subset_closure (Or.inr rfl))

end EModel

end SymplecticReflectionGroup
