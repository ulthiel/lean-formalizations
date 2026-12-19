/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisImage
public import Ulthiel.SymplecticReflectionGroup.Classification.AxisSignedPerm
public import Ulthiel.SymplecticReflectionGroup.Classification.AxisPermFive

/-!
# The axes `A₁⁵` and `B₅`

Let `G` be a finite primitive group of unitary maps commuting with `J`, `dim_ℂ V = 4`, whose axes
in a frame `(a, f)` are `A₁⁵ = {±eₖ}` or `B₅ = {±eₖ, (±eᵢ ± eⱼ)/√2}`. Every `ρ(g)`, `g ∈ G`, is
a signed permutation `eₖ ↦ εₖ e_{σ k}` of determinant one, and `ρ(G)` contains all even sign
changes, the maps `ρ` of the reflections of order two with axes `eₖ`. Since `-1 ∈ G`, the group
`G` consists of all `g` with `ρ(g) = spm σ ε`, `σ ∈ T`, `∏ εₖ = sign σ`, where `T ≤ S₅` is the
group of permutations induced by `G` (`IsQFrame.mem_iff_spm`).

For `B₅` the reflections in the axes `(eᵢ - eⱼ)/√2` induce all transpositions, so `T = S₅`. For
`A₁⁵` the reflections induce the identity (order two) or an even involution with one fixed point
(order four); `T` is transitive since `ρ(G)` is irreducible, so `T` is `A₅` or conjugate to `D₅`
(`eq_alternatingGroup_or_conj_dihedral5`), and a change of frame makes it `D₅`.

The resulting groups are Cohen's `P₁`, `P₂` and `P₃` (`AxisModels`). This is the case of
reflections of order two with axes `A₁⁵` or `B₅` in the classification of the primitive groups of
rank two (`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module Equiv UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V}

/-- `G` consists of the `g` whose `ρ(g)` is a signed permutation `spm σ ε` with `σ ∈ T` and
determinant one. -/
def IsPModel (J : QuaternionicStructure V) (a f : V) (G : Subgroup (V ≃ₗᵢ[ℂ] V))
    (T : Subgroup (Perm (Fin 5))) : Prop :=
  ∀ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) →
    (g ∈ G ↔ ∃ σ ∈ T, ∃ ε, IsSigns ε ∧ (∏ k, ε k) * Perm.sign σ = 1 ∧
      rho (qmat J a f g) = spm σ ε)

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_mul {g g' : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hg' : ∀ x, J (g' x) = g' (J x)) :
    rho (qmat J a f (g * g')) = rho (qmat J a f g) ∘ₗ rho (qmat J a f g') :=
  LinearMap.ext fun y => h.rho_comp hV hg hg' y

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_one : rho (qmat J a f (1 : V ≃ₗᵢ[ℂ] V)) = LinearMap.id :=
  h.rho_refl hV

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_inv_mul {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    rho (qmat J a f ⇑(g⁻¹)) ∘ₗ rho (qmat J a f g) = LinearMap.id :=
  LinearMap.ext fun y => h.rho_symm_comp hV hg y

theorem IsQFrame.det_spm_eq {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) {σ : Perm (Fin 5)}
    {ε : Fin 5 → ℝ} (e : rho (qmat J a f g) = spm σ ε) : (∏ k, ε k) * Perm.sign σ = 1 := by
  rw [← det_spm, ← e, h.det_rho hV hg]

section Group

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
  (hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5)
include hGJ hY

omit h hV hGJ [FiniteDimensional ℂ V] in
theorem e5_mem_axisSet (k : Fin 5) : e5 k ∈ axisSet J a f G := by
  rcases hY with e | e <;> rw [e]
  · exact ⟨k, 1, by norm_num, by rw [one_smul]⟩
  · exact Or.inl ⟨k, 1, by norm_num, by rw [one_smul]⟩

omit h hV hGJ [FiniteDimensional ℂ V] in
theorem neg_mem_axisSet_e5 {y : Fin 5 → ℝ} (hy : y ∈ axisSet J a f G) :
    -y ∈ axisSet J a f G := by
  rcases hY with e | e <;> rw [e] at hy ⊢
  · exact neg_mem_a1Set hy
  · exact neg_mem_b5Set hy

omit [FiniteDimensional ℂ V] in
/-- **`ρ(g)` is a signed permutation.** -/
theorem IsQFrame.exists_spm {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) :
    ∃ σ ε, IsSigns ε ∧ rho (qmat J a f g) = spm σ ε :=
  exists_eq_spm (h.dot_rho hV (hGJ g hg)) (h.rho_e5_mem hV hGJ hg hY)

/-- **`ρ(G)` contains the even sign changes.** -/
theorem IsQFrame.exists_sign_change {δ : Fin 5 → ℝ} (hδ : IsSigns δ) (h1 : ∏ k, δ k = 1) :
    ∃ k ∈ G, rho (qmat J a f k) = spm 1 δ := by
  obtain ⟨l, hl⟩ := exists_prod_negRefl hδ h1
  rw [← hl]
  clear hl
  induction l with
  | nil => exact ⟨1, G.one_mem, by rw [h.rho_one hV]; rfl⟩
  | cons m l ih =>
    obtain ⟨k, hk, ek⟩ := ih
    obtain ⟨b, ⟨r, hrG, hq⟩, hb⟩ := e5_mem_axisSet hY m
    refine ⟨r * k, G.mul_mem hrG hk, ?_⟩
    have hb' : axis (qcrd J a f b) = e5 m := hb
    rw [h.rho_mul hV (hGJ r hrG) (hGJ k hk), ek, h.rho_of_isQRoot hV hq, hb', List.map_cons,
      List.prod_cons, Module.End.mul_eq_comp]

/-- **`G` contains `-1`.** -/
theorem IsQFrame.neg_one_mem_e5 : LinearIsometryEquiv.neg ℂ ∈ G :=
  h.neg_one_mem hV hGJ (fun _ hy => neg_mem_axisSet_e5 hY hy) (e5_mem_axisSet hY 0)

/-- The permutations of the coordinate axes induced by `G`. -/
def permSet (J : QuaternionicStructure V) (a f : V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Set (Perm (Fin 5)) :=
  {σ | ∃ g ∈ G, ∃ ε, IsSigns ε ∧ rho (qmat J a f g) = spm σ ε}

omit [FiniteDimensional ℂ V] hGJ hY in
theorem IsQFrame.one_mem_permSet : (1 : Perm (Fin 5)) ∈ permSet J a f G :=
  ⟨1, G.one_mem, fun _ => 1, fun _ => Or.inl rfl, by rw [h.rho_one hV, spm_one_one]⟩

omit [FiniteDimensional ℂ V] hY in
theorem IsQFrame.mul_mem_permSet {σ τ : Perm (Fin 5)} (hσ : σ ∈ permSet J a f G)
    (hτ : τ ∈ permSet J a f G) : σ * τ ∈ permSet J a f G := by
  obtain ⟨g, hg, ε, hε, e⟩ := hσ
  obtain ⟨k, hk, δ, hδ, e'⟩ := hτ
  refine ⟨g * k, G.mul_mem hg hk, _, fun l => ?_, by
    rw [h.rho_mul hV (hGJ g hg) (hGJ k hk), e, e', spm_comp]⟩
  rcases hε (τ l) with h1 | h1 <;> rcases hδ l with h2 | h2 <;> simp [h1, h2]

omit [FiniteDimensional ℂ V] hY in
theorem IsQFrame.perm_inv {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {σ τ : Perm (Fin 5)} {ε δ : Fin 5 → ℝ}
    (hε : IsSigns ε) (e : rho (qmat J a f g) = spm σ ε) (e' : rho (qmat J a f ⇑(g⁻¹)) = spm τ δ)
    (hδ : IsSigns δ) : τ = σ⁻¹ := by
  have := h.rho_inv_mul hV (hGJ g hg)
  rw [e, e', spm_comp, ← spm_one_one] at this
  have hτσ := perm_eq_of_spm_eq (fun l => by
    rcases hδ (σ l) with h1 | h1 <;> rcases hε l with h2 | h2 <;> simp [h1, h2]) this
  exact eq_inv_of_mul_eq_one_left hτσ

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.inv_mem_permSet {σ : Perm (Fin 5)} (hσ : σ ∈ permSet J a f G) :
    σ⁻¹ ∈ permSet J a f G := by
  obtain ⟨g, hg, ε, hε, e⟩ := hσ
  obtain ⟨τ, δ, hδ, e'⟩ := h.exists_spm hV hGJ hY (G.inv_mem hg)
  rw [← h.perm_inv hV hGJ hg hε e e' hδ]
  exact ⟨g⁻¹, G.inv_mem hg, δ, hδ, e'⟩

/-- **Description of `G` by `ρ(G)`.** `g ∈ G` if and only if `ρ(g)` is a signed permutation of
determinant one whose permutation is induced by `G`. -/
theorem IsQFrame.mem_iff_spm {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    g ∈ G ↔ ∃ σ ∈ permSet J a f G, ∃ ε, IsSigns ε ∧ (∏ k, ε k) * Perm.sign σ = 1 ∧
      rho (qmat J a f g) = spm σ ε := by
  constructor
  · intro hgG
    obtain ⟨σ, ε, hε, e⟩ := h.exists_spm hV hGJ hY hgG
    exact ⟨σ, ⟨g, hgG, ε, hε, e⟩, ε, hε, h.det_spm_eq hV hg e, e⟩
  · rintro ⟨σ, ⟨k, hk, ε', hε', ek⟩, ε, hε, hdet, e⟩
    have hdet' := h.det_spm_eq hV (hGJ k hk) ek
    -- the sign change `δ = ε ε'`
    set δ : Fin 5 → ℝ := fun l => ε' l * ε l
    have hδ : IsSigns δ := fun l => by
      rcases hε l with h1 | h1 <;> rcases hε' l with h2 | h2 <;> simp [δ, h1, h2]
    have hδ1 : ∏ l, δ l = 1 := by
      have hs : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with e1 | e1 <;> rw [e1] <;> norm_num
      simp only [δ, Finset.prod_mul_distrib]
      linear_combination ((∏ l, ε l) * ((Perm.sign σ : ℤ) : ℝ)) * hdet' + hdet -
        (∏ l, ε' l) * (∏ l, ε l) * hs
    obtain ⟨k', hk', ek'⟩ := h.exists_sign_change hV hGJ hY hδ hδ1
    have hkk : rho (qmat J a f g) = rho (qmat J a f (k * k')) := by
      rw [h.rho_mul hV (hGJ k hk) (hGJ k' hk'), ek, ek', spm_comp, e]
      congr 1
      funext l
      simp only [Perm.one_apply, δ]
      rw [← mul_assoc, hε'.mul_self, one_mul]
    exact h.mem_of_rho_eq hV hGJ (h.neg_one_mem_e5 hV hGJ hY) hg (G.mul_mem hk hk')
      fun y => by rw [hkk]

/-- The permutations induced by the symplectic reflections of `G`. -/
def reflPerms (J : QuaternionicStructure V) (a f : V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Set (Perm (Fin 5)) :=
  {σ | ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ ∃ ε, IsSigns ε ∧
    rho (qmat J a f r) = spm σ ε}

omit [FiniteDimensional ℂ V] in
/-- **The induced permutations form the group generated by those of the reflections.** -/
theorem IsQFrame.mem_permSet_iff
    (hgen : Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} = G)
    {σ : Perm (Fin 5)} : σ ∈ permSet J a f G ↔ σ ∈ Subgroup.closure (reflPerms J a f G) := by
  constructor
  · rintro ⟨g, hg, ε, hε, e⟩
    have hg' : g ∈ Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} := by
      rw [hgen]; exact hg
    have hmem : ∀ x, x ∈ Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} →
        x ∈ G := fun x hx => by rwa [hgen] at hx
    clear hg
    suffices key : ∀ x ∈ Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)},
        ∀ (σ : Perm (Fin 5)) (ε : Fin 5 → ℝ), IsSigns ε → rho (qmat J a f x) = spm σ ε →
          σ ∈ Subgroup.closure (reflPerms J a f G) from key g hg' σ ε hε e
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact fun σ ε hε e => Subgroup.subset_closure ⟨x, hx.1, hx.2, ε, hε, e⟩
    | one =>
      intro σ ε hε e
      rw [h.rho_one hV, ← spm_one_one] at e
      rw [← perm_eq_of_spm_eq (fun _ => one_ne_zero) e]
      exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy =>
      intro σ ε hε e
      obtain ⟨σx, εx, hεx, ex⟩ := h.exists_spm hV hGJ hY (hmem x hx)
      obtain ⟨σy, εy, hεy, ey⟩ := h.exists_spm hV hGJ hY (hmem y hy)
      rw [h.rho_mul hV (hGJ x (hmem x hx)) (hGJ y (hmem y hy)), ex, ey, spm_comp] at e
      rw [← perm_eq_of_spm_eq (fun l => mul_ne_zero (hεx.ne_zero _) (hεy.ne_zero _)) e]
      exact Subgroup.mul_mem _ (ihx σx εx hεx ex) (ihy σy εy hεy ey)
    | inv x hx ihx =>
      intro σ ε hε e
      obtain ⟨σx, εx, hεx, ex⟩ := h.exists_spm hV hGJ hY (hmem x hx)
      rw [h.perm_inv hV hGJ (hmem x hx) hεx ex e hε]
      exact Subgroup.inv_mem _ (ihx σx εx hεx ex)
  · intro hσ
    induction hσ using Subgroup.closure_induction with
    | mem τ hτ =>
      obtain ⟨r, hr, -, ε, hε, e⟩ := hτ
      exact ⟨r, hr, ε, hε, e⟩
    | one => exact h.one_mem_permSet hV
    | mul x y _ _ hx hy => exact h.mul_mem_permSet hV hGJ hx hy
    | inv x _ hx => exact h.inv_mem_permSet hV hGJ hY hx

omit hY in
/-- **For the axes `B₅` every permutation is induced.** -/
theorem IsQFrame.mem_permSet_of_b5 (hB : axisSet J a f G = b5Set e5) (σ : Perm (Fin 5)) :
    σ ∈ permSet J a f G := by
  have hY' : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5 := Or.inr hB
  have hsw : ∀ i j, i ≠ j → Equiv.swap i j ∈ permSet J a f G := by
    intro i j hij
    set s := Real.sqrt (1 / 2)
    have hs : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hz : s • e5 i + (-s) • e5 j ∈ axisSet J a f G := by
      rw [hB]; exact Or.inr ⟨i, j, hij, s, -s, hs, by rw [neg_sq, hs], rfl⟩
    obtain ⟨b, ⟨r, hrG, hq⟩, hb⟩ := hz
    have hb' : axis (qcrd J a f b) = s • e5 i + (-s) • e5 j := hb
    refine ⟨r, hrG, fun _ => -1, fun _ => Or.inr rfl, ?_⟩
    rw [h.rho_of_isQRoot hV hq, hb', negRefl_short hij hs]
  have hS : Subgroup.closure {τ : Perm (Fin 5) | τ.IsSwap} ≤
      Subgroup.closure (permSet J a f G) := by
    rw [Subgroup.closure_le]
    rintro τ ⟨i, j, hij, rfl⟩
    exact Subgroup.subset_closure (hsw i j hij)
  rw [Perm.closure_isSwap] at hS
  have hσ := hS (Subgroup.mem_top σ)
  induction hσ using Subgroup.closure_induction with
  | mem τ hτ => exact hτ
  | one => exact h.one_mem_permSet hV
  | mul x y _ _ hx hy => exact h.mul_mem_permSet hV hGJ hx hy
  | inv x _ hx => exact h.inv_mem_permSet hV hGJ hY' hx

end Group

section Primitive

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
  (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
  (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
include hprim hGJ

/-- **For the axes `A₁⁵` the reflections induce even involutions.** A reflection of order two
induces the identity, one of order four an involution with exactly one fixed point. -/
theorem IsQFrame.reflPerms_a1 (hA : axisSet J a f G = a1Set e5) {σ : Perm (Fin 5)}
    (hσ : σ ∈ reflPerms J a f G) : σ * σ = 1 ∧ σ ∈ alternatingGroup (Fin 5) := by
  obtain ⟨r, hrG, hr, ε, hε, e⟩ := hσ
  have hrJ := hGJ r hrG
  obtain ⟨b, ζ, hq, hζ⟩ := exists_isQRoot_of_dim_four hprim hV hGJ hrG hr
  have hχ : ∀ m : Fin 5, ∀ l, (if l = m then (1 : ℝ) else -1) ≠ 0 := fun m l => by
    split_ifs <;> norm_num
  rcases hζ with rfl | hζ | hζ
  · -- order two: the identity
    have hz : axis (qcrd J a f b) ∈ a1Set e5 := hA ▸ ⟨b, ⟨r, hrG, hq⟩, rfl⟩
    obtain ⟨m, s, hs, hzm⟩ := hz
    rw [h.rho_of_isQRoot hV hq, hzm, negRefl_smul hs, negRefl_e5] at e
    rw [← perm_eq_of_spm_eq (hχ m) e]
    exact ⟨one_mul 1, Subgroup.one_mem _⟩
  · exact (h.false_of_e5 hV hGJ (Or.inl hA) hrG hq hζ).elim
  · -- order four
    have hq2 := hq.pow 2
    rw [zeta_sq_of_re_zero hq.2.1 hζ] at hq2
    have hz : axis (qcrd J a f b) ∈ a1Set e5 :=
      hA ▸ ⟨b, ⟨r ^ 2, G.pow_mem hrG 2, hq2⟩, rfl⟩
    obtain ⟨m, s, hs, hzm⟩ := hz
    have e2 := h.rho_of_isQRoot hV hq2
    rw [hzm, negRefl_smul hs, negRefl_e5, pow_two, h.rho_mul hV hrJ hrJ, e, spm_comp] at e2
    have hσσ := perm_eq_of_spm_eq (fun l => mul_ne_zero (hε.ne_zero _) (hε.ne_zero _)) e2
    rw [hσσ]
    refine ⟨rfl, ?_⟩
    have hfix : ∀ k, σ k = k ↔ k = m := by
      intro k
      have ek := h.dot_rho_isQRoot hV hrJ hq (e5 k)
      rw [hζ, zero_mul, add_zero, e, spm_e5, hzm, dot_smul_left, dot_e5, dot_smul_left,
        dot_e5] at ek
      constructor
      · intro hk
        rw [hk, if_pos_rfl', mul_one] at ek
        by_contra hkm
        rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hkm), mul_zero] at ek
        exact hε.ne_zero k (by simpa using ek)
      · rintro rfl
        rw [if_pos_rfl', mul_one, hs] at ek
        by_contra hk
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk), mul_zero] at ek
        norm_num at ek
    exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_involution hσσ hfix)

omit [FiniteDimensional ℂ V] [Finite G] in
/-- **The induced permutations are transitive**, since `ρ(G)` is irreducible. -/
theorem IsQFrame.permSet_transitive
    (hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5) (i j : Fin 5) :
    ∃ σ ∈ permSet J a f G, σ i = j := by
  set O : Set (Fin 5) := {j | ∃ σ ∈ permSet J a f G, σ 0 = j}
  set U : Submodule ℝ (Fin 5 → ℝ) :=
    { carrier := {y | ∀ j, j ∉ O → y j = 0}
      add_mem' := fun hy hy' j hj => by simp [hy j hj, hy' j hj]
      zero_mem' := fun j _ => rfl
      smul_mem' := fun c y hy j hj => by simp [hy j hj] }
  have hU : ∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U := by
    intro g hg y hy l hl
    obtain ⟨σ, ε, hε, e⟩ := h.exists_spm hV hGJ hY hg
    rw [e, spm_apply]
    have : σ.symm l ∉ O := by
      rintro ⟨τ, hτ, hτl⟩
      exact hl ⟨σ * τ, h.mul_mem_permSet hV hGJ ⟨g, hg, ε, hε, e⟩ hτ, by
        rw [Perm.mul_apply, hτl, Equiv.apply_symm_apply]⟩
    rw [hy _ this, mul_zero]
  have h0 : (0 : Fin 5) ∈ O := ⟨1, h.one_mem_permSet hV, rfl⟩
  have hall : ∀ l, l ∈ O := by
    rcases h.eq_bot_or_eq_top hV hprim hGJ U hU with e | e
    · exfalso
      have : e5 0 ∈ U := fun l hl => by
        simp [e5, show l ≠ 0 from fun h => hl (h ▸ h0)]
      rw [e] at this
      have := congrFun ((Submodule.mem_bot ℝ).mp this) 0
      simp [e5] at this
    · intro l
      by_contra hl
      have : e5 l ∈ U := e ▸ Submodule.mem_top
      have := this l hl
      simp [e5] at this
  obtain ⟨σi, hσi, ei⟩ := hall i
  obtain ⟨σj, hσj, ej⟩ := hall j
  refine ⟨σj * σi⁻¹, h.mul_mem_permSet hV hGJ hσj (h.inv_mem_permSet hV hGJ hY hσi), ?_⟩
  rw [Perm.mul_apply, ← ei]; simp [ej]

end Primitive

omit [FiniteDimensional ℂ V] in
/-- **Change of frame by a permutation matrix.** If `ρ(g₀) = ±spm π 1`, the frame
`(g₀⁻¹a, g₀⁻¹f)` replaces the induced permutations `T` by `π T π⁻¹`. -/
theorem IsQFrame.isPModel_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {T T' : Subgroup (Perm (Fin 5))}
    (hT : IsPModel J a f G T) {π : Perm (Fin 5)} (hTT : ∀ σ, σ ∈ T ↔ π * σ * π⁻¹ ∈ T')
    {g₀ : V ≃ₗᵢ[ℂ] V} (hg₀ : ∀ x, J (g₀ x) = g₀ (J x)) {c : ℝ} (hc : c * c = 1)
    (e₀ : rho (qmat J a f g₀) = c • spm π (fun _ => 1)) :
    IsPModel J (g₀.symm a) (g₀.symm f) G T' := by
  intro g hg
  have hrel : rho (qmat J (g₀.symm a) (g₀.symm f) g) ∘ₗ (c • spm π (fun _ => 1)) =
      (c • spm π (fun _ => 1)) ∘ₗ rho (qmat J a f g) := by
    rw [← e₀]; exact LinearMap.ext fun y => h.rho_symm hV hg₀ hg y
  have hPQ : (c • spm π (fun _ => 1)) ∘ₗ (c • spm π⁻¹ (fun _ => 1)) = LinearMap.id := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hc, one_smul, spm_comp,
      mul_inv_cancel]
    simpa using spm_one_one
  have hQP : (c • spm π⁻¹ (fun _ => 1)) ∘ₗ (c • spm π (fun _ => 1)) = LinearMap.id := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hc, one_smul, spm_comp,
      inv_mul_cancel]
    simpa using spm_one_one
  have hrel' : rho (qmat J a f g) ∘ₗ (c • spm π⁻¹ (fun _ => 1)) =
      (c • spm π⁻¹ (fun _ => 1)) ∘ₗ rho (qmat J (g₀.symm a) (g₀.symm f) g) := by
    refine LinearMap.ext fun y => ?_
    have h1 := congrArg (fun T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) => T ((c • spm π⁻¹ (fun _ => 1)) y))
      hrel
    have h2 := LinearMap.congr_fun hPQ y
    have h3 := LinearMap.congr_fun hQP
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 h3
    rw [h2] at h1
    simp only [LinearMap.comp_apply]
    rw [h1, h3]
  have hsign : ∀ π σ : Perm (Fin 5), Perm.sign (π * σ * π⁻¹) = Perm.sign σ := fun π σ => by
    simp only [map_mul, map_inv]
    rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hT g hg]
  constructor
  · rintro ⟨σ, hσ, ε, hε, hdet, e⟩
    refine ⟨π * σ * π⁻¹, (hTT σ).mp hσ, fun l => ε (π⁻¹ l), fun l => hε _, ?_,
      eq_spm_of_comp hc hrel e⟩
    rw [hsign, ← hdet, Equiv.prod_comp π⁻¹ ε]
  · rintro ⟨σ', hσ', ε', hε', hdet, e⟩
    have e' := eq_spm_of_comp hc hrel' e
    refine ⟨π⁻¹ * σ' * π⁻¹⁻¹, (hTT _).mpr (by simpa [mul_assoc] using hσ'),
      fun l => ε' (π⁻¹⁻¹ l), fun l => hε' _, ?_, e'⟩
    rw [hsign π⁻¹ σ', ← hdet,
      Equiv.prod_comp π⁻¹⁻¹ ε']

/-- **The groups with axes `A₁⁵` or `B₅`.** In a suitable frame, `G` consists of the `g` with
`ρ(g) = spm σ ε` of determinant one and `σ ∈ T`, where `T = S₅` (axes `B₅`) or `T = A₅` or
`T = D₅` (axes `A₁⁵`). -/
theorem IsQFrame.pGroups {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hgen : Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} = G)
    (hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5) :
    ∃ a' f' : V, IsQFrame J a' f' ∧
      ((axisSet J a' f' G = b5Set e5 ∧ IsPModel J a' f' G ⊤) ∨
        (axisSet J a' f' G = a1Set e5 ∧ IsPModel J a' f' G (alternatingGroup (Fin 5))) ∨
        (axisSet J a' f' G = a1Set e5 ∧ IsPModel J a' f' G dihedral5)) := by
  have model : ∀ T : Subgroup (Perm (Fin 5)), (∀ σ, σ ∈ permSet J a f G ↔ σ ∈ T) →
      IsPModel J a f G T := fun T hT g hg => by
    rw [h.mem_iff_spm hV hGJ hY hg]
    simp only [hT]
  rcases hY with hA | hB
  · have hY : axisSet J a f G = a1Set e5 ∨ axisSet J a f G = b5Set e5 := Or.inl hA
    have hiff := fun σ => h.mem_permSet_iff hV hGJ hY hgen (σ := σ)
    have hle : Subgroup.closure (reflPerms J a f G) ≤ alternatingGroup (Fin 5) := by
      rw [Subgroup.closure_le]
      exact fun σ hσ => (h.reflPerms_a1 hV hprim hGJ hA hσ).2
    have htr : ∀ i j, ∃ σ ∈ Subgroup.closure (reflPerms J a f G), σ i = j := fun i j => by
      obtain ⟨σ, hσ, e⟩ := h.permSet_transitive hV hprim hGJ hY i j
      exact ⟨σ, (hiff σ).mp hσ, e⟩
    rcases eq_alternatingGroup_or_conj_dihedral5 hle htr rfl
      (fun σ hσ => (h.reflPerms_a1 hV hprim hGJ hA hσ).1) with e | ⟨π, hπ⟩
    · exact ⟨a, f, h, Or.inr (Or.inl ⟨hA, model _ fun σ => by rw [hiff, e]⟩)⟩
    · -- change the frame by a permutation matrix
      obtain ⟨g₀, hg₀, -, c, hc, e₀⟩ := h.exists_rho_eq hV (spm π (fun _ => 1))
        (dot_spm (fun _ => Or.inl rfl))
      have hc' : c * c = 1 := by rw [← sq]; exact hc
      have e₀' : rho (qmat J a f g₀) = c • spm π (fun _ => 1) := LinearMap.ext fun y => by
        rw [LinearMap.smul_apply, e₀, smul_smul, hc', one_smul]
      refine ⟨g₀.symm a, g₀.symm f, h.map_symm hg₀, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [h.axisSet_symm hV hg₀, hA, e₀', image_a1Set, a1Set_smul_spm hc']
      · exact h.isPModel_conj hV (model _ hiff) hπ hg₀ hc' e₀'
  · refine ⟨a, f, h, Or.inl ⟨hB, model ⊤ fun σ => ?_⟩⟩
    simp only [Subgroup.mem_top, iff_true]
    exact h.mem_permSet_of_b5 hV hGJ hB σ

end OrderThree

end SymplecticReflectionGroup
