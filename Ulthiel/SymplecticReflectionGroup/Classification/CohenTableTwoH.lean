/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoKW
public import Ulthiel.SymplecticReflectionGroup.Classification.ClassificationHigh

/-!
# The groups `H_a` of Cohen's Table II

For a root `a`, Cohen's group `H_a = {λ : s_{a,λ} ∈ G}` [Coh80, Notation 1.7] consists of the unit
quaternions `λ` such that the reflection with root `a` and eigenvalue `λ` lies in `G`. In our
convention (left scalars) these are the `λ` with `g a = λ a` for an element `g ∈ G` fixing the
quaternionic orthogonal complement of `a` pointwise; so `H_a` is the group `K_a` of the subgroup
of such elements.

* For a group of rank at least three which is primitive over `ℂ` every reflection has order `2`,
  so `H_a = {±1}` for every root (`Q`, `R`, `S₁`, `S₂`, `S₃`, `T`, `U`).
* For `O₁`, `O₂`, `H_a ⊆ K_a ≅ D₃` contains `ω`, and `-1 ∉ H_a` because the reflection
  `v ↦ v - 2 P_a v` does not preserve the lattice `L`; hence `H_a = C₃`.
* In rank two, Cohen's system `Σ(P, K, H)` contains the reflections `s_{x,η}`, `η ∈ H`, so
  `H ≤ H_x`. An element fixing `a^⊥` with `g a = λ a` has the matrix `diag(λ, 1)`; in the models
  `P(T)` its image under `ρ` is a signed permutation, which forces `λ̄ = ±1, ±i, ±j, ±k`, and only
  `±1, ±j` for `πD₅π⁻¹` (`P₁`: `⟨j⟩`, `P₂`: `D₂`). At the long roots of `P(S₅)` and in the simplex
  model of `O₃` only `λ = ±1` remains (`P₃`, `O₃`: `C₂`).

This checks the column `H` of Cohen's table (`CohenTableTwo`). The computations are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure ComplexReflectionGroup UnitaryGroup
open scoped ComplexConjugate InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Definition and invariance -/

variable (J) in
/-- The elements of `G` fixing the quaternionic orthogonal complement of `a` pointwise. -/
def fixOrth (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a : V) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | g ∈ G ∧ ∀ x, J.qinner a x = 0 → g x = x}
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨G.mul_mem hg.1 hh.1, fun x hx => by
    show g (h x) = x
    rw [hh.2 x hx, hg.2 x hx]⟩
  inv_mem' := fun {g} hg => ⟨G.inv_mem hg.1, fun x hx => by
    conv_lhs => rw [← hg.2 x hx]
    show (g⁻¹ * g) x = x
    rw [inv_mul_cancel]; rfl⟩

variable (J) in
/-- Cohen's group `H_a = {λ : s_{a,λ} ∈ G}` [Coh80, Notation 1.7], in our convention: the units `λ`
with `g a = λ a` for some `g ∈ G` commuting with `J` and fixing the quaternionic orthogonal
complement of `a` pointwise. -/
noncomputable def reflStab (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a : V) : Subgroup ℍˣ :=
  unitStab J (fixOrth J G a) a

theorem reflStab_le_unitStab (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (a : V) :
    reflStab J G a ≤ unitStab J G a := fun _ ⟨g, hg, hgJ, hga⟩ => ⟨g, hg.1, hgJ, hga⟩

theorem fixOrth_qsmul (G : Subgroup (V ≃ₗᵢ[ℂ] V)) {m : ℍ} (hm : m ≠ 0) (a : V) :
    fixOrth J G (J.qsmul m a) = fixOrth J G a := by
  have key : ∀ x, J.qinner (J.qsmul m a) x = 0 ↔ J.qinner a x = 0 := fun x => by
    rw [qinner_qsmul_left]
    constructor
    · intro h0
      exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hm)
    · intro h0; rw [h0, zero_mul]
  ext g
  simp only [fixOrth, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
    key]

/-- [Coh80, Corollary 1.8 (iii)] in our convention: `H_{λa} = λ H_a λ⁻¹`. -/
theorem reflStab_qsmul (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (m : ℍˣ) (a : V) :
    reflStab J G (J.qsmul (m : ℍ) a) = (reflStab J G a).map (MulAut.conj m).toMonoidHom := by
  rw [reflStab, fixOrth_qsmul G m.ne_zero, unitStab_qsmul]; rfl

theorem reflStab_le_map {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hgJ : ∀ x, J (g x) = g (J x)) (a : V) : reflStab J G a ≤ reflStab J G (g a) := by
  rintro u ⟨h, ⟨hhG, hfix⟩, hhJ, hha⟩
  have h1 : ∀ y, g (g⁻¹ y) = y := fun y => by
    show (g * g⁻¹) y = y; rw [mul_inv_cancel]; rfl
  have h2 : ∀ y, g⁻¹ (g y) = y := fun y => by
    show (g⁻¹ * g) y = y; rw [inv_mul_cancel]; rfl
  refine ⟨g * h * g⁻¹, ⟨G.mul_mem (G.mul_mem hg hhG) (G.inv_mem hg), fun x hx => ?_⟩,
    commJ_mul (commJ_mul hgJ hhJ) (commJ_inv hgJ), ?_⟩
  · have : J.qinner a (g⁻¹ x) = 0 := by
      rw [← J.qinner_map hgJ, h1]; exact hx
    show g (h (g⁻¹ x)) = x
    rw [hfix _ this, h1]
  · show g (h (g⁻¹ (g a))) = _
    rw [h2, hha, J.map_qsmul g hgJ]

/-- [Coh80, Corollary 1.8 (ii)]: `H_{ga} = H_a`. -/
theorem reflStab_map {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hgJ : ∀ x, J (g x) = g (J x)) (a : V) : reflStab J G (g a) = reflStab J G a := by
  refine le_antisymm ?_ (reflStab_le_map hg hgJ a)
  have := reflStab_le_map (G.inv_mem hg) (commJ_inv hgJ) (g a)
  have h2 : g⁻¹ (g a) = a := by show (g⁻¹ * g) a = a; rw [inv_mul_cancel]; rfl
  rwa [h2] at this

/-- `H` is the same, up to conjugacy, along the orbit of a line. -/
theorem LineOrbit.reflStab {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {e v : V} (h : LineOrbit J G e v)
    (hv : v ≠ 0) : ∃ m : ℍˣ, reflStab J G v = (reflStab J G e).map (MulAut.conj m).toMonoidHom := by
  obtain ⟨g, hg, hgJ, μ, rfl⟩ := h
  have hμ : μ ≠ 0 := fun h0 => hv (by rw [h0, zero_qsmul])
  refine ⟨Units.mk0 μ hμ, ?_⟩
  have := reflStab_qsmul (J := J) G (Units.mk0 μ hμ) (g e)
  rw [Units.val_mk0] at this
  rw [this, reflStab_map hg hgJ]

/-! ### Elements of `H_a` are reflections -/

theorem qinner_sub_qproj {a : V} (ha : ‖a‖ = 1) (v : V) : J.qinner a (v - qproj J a v) = 0 := by
  rw [qproj_eq_qsmul, qinner_sub_right, qinner_qsmul_right, qinner_self, ha]
  simp

theorem eq_of_qsmul_eq_self {a : V} (ha : a ≠ 0) {p q : ℍ} (h : J.qsmul p a = J.qsmul q a) :
    p = q := by
  have h0 : J.qsmul (p - q) a = 0 := by rw [sub_qsmul, h, sub_self]
  have := congrArg norm h0
  rw [norm_qsmul, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
    (norm_ne_zero_iff.mpr ha)))

theorem finrank_span_a_Ja {a : V} (ha : ‖a‖ = 1) : finrank ℂ (Submodule.span ℂ {a, J a}) = 2 := by
  have hJa : ‖J a‖ = 1 := norm_map_of_norm ha
  have hon : Orthonormal ℂ ![a, J a] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : ⟪a, J a⟫_ℂ = 0 := inner_self_map_eq_zero a
    have h2 : ⟪J a, a⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, _root_.map_zero]
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, inner_self_eq_norm_sq_to_K, ha, hJa]
  have := finrank_span_eq_card hon.linearIndependent
  rwa [show Set.range ![a, J a] = {a, J a} by
    ext x; simp [eq_comm, or_comm], Fintype.card_fin] at this

/-- A unitary map commuting with `J`, of finite order, fixing the quaternionic orthogonal complement
of a unit vector `a` and mapping `a` to `λ a` with `λ ≠ 1`, is a symplectic reflection. -/
theorem isSymplecticReflection_of_fixOrth [FiniteDimensional ℂ V] {a : V} (ha : ‖a‖ = 1)
    {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (hfin : IsOfFinOrder g)
    (hfix : ∀ x, J.qinner a x = 0 → g x = x) {u : ℍ} (hga : g a = J.qsmul u a) (hu : u ≠ 1) :
    IsSymplecticReflection (linMap g) := by
  refine ⟨(ComplexReflectionGroup.isOfFinOrder_linMap_iff _).mpr hfin, ?_⟩
  have hq : ∀ q : ℍ, J.qsmul q a - g (J.qsmul q a) = J.qsmul (q * (1 - u)) a := fun q => by
    rw [J.map_qsmul g hgJ, hga, ← mul_qsmul, ← sub_qsmul, mul_sub, mul_one]
  have hgv : ∀ v, v - g v = J.qsmul (J.qinner a v * (1 - u)) a := fun v => by
    have e := hfix _ (qinner_sub_qproj ha v)
    rw [_root_.map_sub, sub_eq_iff_eq_add] at e
    rw [← hq, e, qproj_eq_qsmul]; abel
  have hu1 : (1 - u) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hmem : ∀ q : ℍ, J.qsmul q a ∈ LinearMap.range (1 - linMap g) := fun q =>
    ⟨J.qsmul (q * (1 - u)⁻¹) a, by
      show J.qsmul (q * (1 - u)⁻¹) a - g (J.qsmul (q * (1 - u)⁻¹) a) = J.qsmul q a
      rw [hq, mul_assoc, inv_mul_cancel₀ hu1, mul_one]⟩
  have hrange : LinearMap.range (1 - linMap g) = Submodule.span ℂ {a, J a} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show v - g v ∈ _
      rw [hgv]
      exact qsmul_mem_span_pair _ a
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · simpa using hmem 1
      · have := hmem (Witting.jq 1)
        rwa [qsmul_def, Witting.fst_jq, Witting.snd_jq, zero_smul, zero_add, one_smul] at this
  rw [hrange, finrank_span_a_Ja ha]

theorem neg_one_or_one_of_mul_self {u : ℍ} (h : u * u = 1) (hu : u ≠ 1) : u = -1 := by
  have e : (u + 1) * (u - 1) = 0 := by noncomm_ring; rw [h]; abel
  rcases mul_eq_zero.mp e with e | e
  · exact eq_neg_of_add_eq_zero_left e
  · exact absurd (sub_eq_zero.mp e) hu

/-! ### Rank at least three: `H = C₂` -/

/-- **`H = C₂` in rank at least three** [Coh80, Table II, rows `Q`, `R`, `S₁`, `S₂`, `S₃`, `T`,
`U`]: in a finite group of rank at least three which is primitive over `ℂ`, `H_a = {±1}` for every
root `a`. -/
theorem reflStab_eq_cyclicQ_two [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {a : V} (ha : a ∈ roots2 J G) :
    reflStab J G a = cyclicQ 2 := by
  obtain ⟨ha1, r, hrG, hr⟩ := ha
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha1
  have hqa : qproj J a a = a := by rw [qproj_eq_qsmul, qinner_self, ha1]; simp
  apply le_antisymm
  · rintro u ⟨g, ⟨hgG, hfix⟩, hgJ, hga⟩
    by_cases hu : (u : ℍ) = 1
    · exact ⟨1, one_pow _, by rw [hu]; simp⟩
    have hfin : IsOfFinOrder g := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hgG⟩ : G))
    have h2 := orderOf_isSymplecticReflection_eq_two hG hV hGJ hgG
      (isSymplecticReflection_of_fixOrth ha1 hgJ hfin hfix hga hu)
    have hgg : g (g a) = a := by
      have := pow_orderOf_eq_one g
      rw [h2, pow_two] at this
      exact congrArg (fun k : V ≃ₗᵢ[ℂ] V => k a) this
    have huu : (u : ℍ) * u = 1 := by
      apply eq_of_qsmul_eq_self ha0
      rw [one_qsmul, mul_qsmul, ← hga, ← J.map_qsmul g hgJ, ← hga, hgg]
    refine ⟨-1, by norm_num, ?_⟩
    rw [neg_one_or_one_of_mul_self huu hu]
    ext <;> simp
  · rintro u ⟨c, hc, hu⟩
    rcases mul_self_eq_one_iff.mp (show c * c = 1 by rw [← sq]; exact hc) with rfl | rfl
    · rw [show u = 1 from Units.ext (by rw [hu]; simp)]; exact Subgroup.one_mem _
    · refine ⟨r, ⟨hrG, fun x hx => ?_⟩, hGJ r hrG, ?_⟩
      · rw [hr, qproj_eq_qsmul, hx, zero_qsmul, smul_zero, sub_zero]
      · rw [hr, hqa, hu, coe_qsmul]; module

/-! ### `O₁` and `O₂`: `H = C₃` -/

namespace Witting

theorem sq_norm_eisenstein (a b : ℤ) : ‖(a : ℂ) + b * omega‖ ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [omega]
  linear_combination (b : ℝ) ^ 2 * h3 / 4

/-- `(0, -2, 0, 0) ∉ L`: `2` is not divisible by `θ`. -/
theorem not_mem_wLat : (![0, -2, 0, 0] : Fin 4 → ℂ) ∉ wLat := by
  rintro ⟨c₁, -, c₂, -, y, hy, e⟩
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e3 := congrFun e 3
  simp [tg₁, tg₂] at e0 e1 e3
  have hz : (-2 : ℂ) = θ * (y 3 - y 0 + y 1) := by linear_combination e1 - e0 + e3
  obtain ⟨m, n, hmn⟩ := add_mem (sub_mem (hy 3) (hy 0)) (hy 1)
  have := congrArg (fun z : ℂ => ‖z‖ ^ 2) hz
  simp only [norm_mul, mul_pow, sq_norm_θ'] at this
  rw [hmn, sq_norm_eisenstein] at this
  norm_num at this
  have h' : (4 : ℤ) = 3 * (m ^ 2 - m * n + n ^ 2) := by exact_mod_cast this
  omega

theorem cube_roots {c : ℂ} (hc : c ^ 3 = 1) : c = 1 ∨ c = ω ∨ c = ω ^ 2 := by
  have e : (c - 1) * ((c - ω) * (c - ω ^ 2)) = 0 := by
    linear_combination hc + (c - c ^ 2) * ω_sq + (c - 1) * ω_cube
  rcases mul_eq_zero.mp e with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  rcases mul_eq_zero.mp e with e | e
  · exact Or.inr (Or.inl (sub_eq_zero.mp e))
  · exact Or.inr (Or.inr (sub_eq_zero.mp e))

end Witting

namespace OrderThree

open Witting

variable [FiniteDimensional ℂ V] {a f : V}

theorem IsQFrame.neg_one_not_mem_reflStab (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : S ⊆ o2Set) : (-1 : ℍˣ) ∉ reflStab J (wGroup J a f S) a := by
  rintro ⟨g, ⟨hgG, hfix⟩, -, hga⟩
  set v := vOf J a f tg₁
  have hv : crd J a f v = tg₁ := h.crd_vOf _
  have hgv : g v = v + (-2 : ℂ) • qproj J a v := by
    have e := hfix _ (qinner_sub_qproj h.norm_a v)
    rw [_root_.map_sub, sub_eq_iff_eq_add] at e
    rw [e, qproj_eq_qsmul, J.map_qsmul g (wGroup_comm hgG), hga, ← mul_qsmul]
    simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_qsmul]
    module
  have hqv : crd J a f (qproj J a v) = ![0, 1, 0, 0] := by
    have h0 : ⟪a, v⟫_ℂ = 0 := by
      have := congrFun hv 0; simpa [crd, qframe, tg₁] using this
    have h1 : ⟪J a, v⟫_ℂ = 1 := by
      have := congrFun hv 1; simpa [crd, qframe, tg₁] using this
    rw [qproj_apply, crd_add, crd_smul, crd_smul, crd_J, h.crd_a, h0, h1]
    funext i; fin_cases i <;> simp [cJ]
  have hst := h.wGroup_le_setStab hV hS hgG
  have hm : crd J a f (g v) ∈ wLat := (hst v).mp (by show crd J a f v ∈ wLat; rw [hv]; exact
    ⟨1, one_mem _, 0, zero_mem _, 0, fun _ => zero_mem _, by simp⟩)
  have hd : crd J a f (g v) + (-1 : ℂ) • crd J a f v ∈ wLat :=
    add_mem_wLat hm (smul_mem_wLat (neg_mem (one_mem _)) (by rw [hv]; exact
      ⟨1, one_mem _, 0, zero_mem _, 0, fun _ => zero_mem _, by simp⟩))
  apply not_mem_wLat
  convert hd using 1
  rw [hgv, crd_add, crd_smul, hqv, hv]
  funext i; fin_cases i <;> simp [tg₁]

theorem IsQFrame.ωU_mem_reflStab (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : o1Set ⊆ S) : ωU ∈ reflStab J (wGroup J a f S) a := by
  have hq := isQRoot_zreflIso (J := J) h.norm_a norm_ω
  have hr : zreflIso J h.norm_a norm_ω ∈ wGroup J a f S :=
    Subgroup.subset_closure ⟨a, h.norm_a, by rw [h.crd_a]; exact hS e0_mem_o1Set, rfl⟩
  refine ⟨_, ⟨hr, fun x hx => ?_⟩, wGroup_comm hr, h.crd_injective hV ?_⟩
  · have h1 : ⟪a, x⟫_ℂ = 0 := by rw [← fst_qinner, hx]; apply Complex.ext <;> simp [fst]
    have h2 : ⟪J a, x⟫_ℂ = 0 := by rw [← snd_qinner, hx]; apply Complex.ext <;> simp [snd]
    rw [hq.2.2, h1, h2]; simp
  · rw [h.crd_refl hV hq, h.crd_a, h.crd_qsmul_a]
    funext i; fin_cases i <;> simp [ωU, Witting.crefl, Witting.cinner, cJ, Fin.sum_univ_four]

/-- `H_a = C₃` at the root `a = (1, 0, 0, 0)` of `O₁` and `O₂`. -/
theorem IsQFrame.reflStab_wGroup_a (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : S = o1Set ∨ S = o2Set) :
    reflStab J (wGroup J a f S) a = cyclicQ 3 := by
  have h1 : o1Set ⊆ S := by rcases hS with rfl | rfl; exacts [le_rfl, Set.subset_union_left]
  have h2 : S ⊆ o2Set := by rcases hS with rfl | rfl; exacts [Set.subset_union_left, le_rfl]
  have hneg := h.neg_one_not_mem_reflStab hV h2
  apply le_antisymm
  · intro u hu
    obtain ⟨c, hc, e | e⟩ := h.unitStab_cases hV h2 (reflStab_le_unitStab _ _ hu)
    · have hc3 : (c ^ 3) * (c ^ 3) = 1 := by rw [← pow_add, hc]
      rcases mul_self_eq_one_iff.mp hc3 with e3 | e3
      · exact ⟨c, e3, e⟩
      · exact absurd (show u ^ 3 = -1 from Units.ext (by
          rw [Units.val_pow_eq_pow_val, e, ← coe_complex_pow, e3]; ext <;> simp)) (fun e' =>
          hneg (e' ▸ Subgroup.pow_mem _ hu 3))
    · have hn : ‖c‖ = 1 := by
        have := congrArg norm hc
        rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
      have hcc : c * conj c = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      refine absurd (show u ^ 2 = -1 from Units.ext ?_) (fun e' =>
        hneg (e' ▸ Subgroup.pow_mem _ hu 2))
      rw [Units.val_pow_eq_pow_val, e, sq]
      refine quat_ext_fst_snd ?_ ?_
      · rw [fst_mul, fst_jq, snd_jq, hcc]; apply Complex.ext <;> simp [fst]
      · rw [snd_mul, fst_jq, snd_jq]; apply Complex.ext <;> simp [snd]
  · rintro u ⟨c, hc, hu⟩
    have hω := h.ωU_mem_reflStab hV h1
    rcases cube_roots hc with rfl | rfl | rfl
    · rw [show u = 1 from Units.ext (by rw [hu]; simp)]; exact Subgroup.one_mem _
    · rwa [show u = ωU from Units.ext (by rw [hu]; rfl)]
    · rw [show u = ωU ^ 2 from Units.ext (by
        rw [hu, Units.val_pow_eq_pow_val, ωU, Units.val_mk0, coe_complex_pow])]
      exact Subgroup.pow_mem _ hω 2

/-- **Table II, `O₁` and `O₂`: `H = C₃`.** For every root `v` of `wGroup J a f o1Set` or
`wGroup J a f o2Set`, `H_v` is conjugate to `C₃` [Coh80, Table II]. -/
theorem IsQFrame.reflStab_wGroup (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {S : Set (Fin 4 → ℂ)} (hS : S = o1Set ∨ S = o2Set) {v : V} (hv : crd J a f v ∈ S) :
    ∃ r : ℍˣ, (reflStab J (wGroup J a f S) v).map (MulAut.conj r).toMonoidHom = cyclicQ 3 := by
  obtain ⟨ho, hv0⟩ := h.lineOrbit_wGroup hV hS hv
  obtain ⟨m, hm⟩ := ho.reflStab hv0
  exact exists_map_conj_eq (r := 1) hm (by rw [h.reflStab_wGroup_a hV hS]; ext; simp)

end OrderThree

/-! ### Rank two: Cohen's reflections give the lower bound -/

open Matrix Equiv

theorem vecMul_cmat (u w : Fin 2 → ℍ) (η : ℍ) :
    w ᵥ* cmat u η = fun k => w k - ((nsq u)⁻¹ • cinner u w) * (1 - star η) * u k := by
  funext k
  simp only [cmat, vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, lmat, of_apply, cinner]
  fin_cases k <;>
  · simp only [Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc, add_mul, smul_add, sub_mul, smul_sub,
      mul_assoc, mul_one]
    simp
    abel

theorem star_inv_of_normSq {η : ℍˣ} (hη : normSq (η : ℍ) = 1) : star ((η⁻¹ : ℍˣ) : ℍ) = η := by
  rw [Units.val_inv_eq_inv_val, Quaternion.inv_def, hη, inv_one, one_smul, star_star]

namespace OrderThree

variable [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- **Lower bound.** For a root `x` of Cohen's system `Σ(P, K, H)` and `v` with coordinates `x̄`,
`H ≤ H_v`: the reflections `s_{x,η}`, `η ∈ H`, lie in the group by construction. -/
theorem le_reflStab_cohenRefls {P : Set (Fin 2 → ℍ)} {K H : Subgroup ℍˣ}
    (hH : ∀ η ∈ H, normSq (η : ℍ) = 1) {x : Fin 2 → ℍ} (hx : x ∈ P) (hN : nsq (cconj x) ≠ 0)
    {v : V} (hv : qcrd J a f v = cconj x) :
    H ≤ reflStab J (Subgroup.closure (cohenRefls J a f (cohenSigma P K H))) v := by
  intro η hη
  have hη' : η⁻¹ ∈ H := H.inv_mem hη
  have hM := cmat_unitary hN (hH _ hη')
  set g := ofMat h hV _ hM
  have hgJ : ∀ x, J (g x) = g (J x) := h.ofMat_comm hV _
  have hmem : g ∈ cohenRefls J a f (cohenSigma P K H) :=
    ⟨hgJ, _, ⟨x, hx, 1, K.one_mem, η⁻¹, hη', rfl⟩, by rw [h.qmat_ofMat hV]; simp⟩
  have hc : cinner (cconj x) (cconj x) = (nsq (cconj x) : ℍ) := by
    rw [← sum_mul_star]; simp [cinner, Fin.sum_univ_two]
  refine ⟨g, ⟨Subgroup.subset_closure hmem, fun w hw => ?_⟩, hgJ, ?_⟩
  · conv_rhs => rw [← h.fcomb_qcrd hV w]
    rw [← h.fcomb_qcrd hV (g w), h.qcrd_ofMat hV, vecMul_cmat, ← hv, ← h.qinner_eq_cinner hV, hw]
    simp
  · rw [← h.fcomb_qcrd hV (g v), ← h.fcomb_qcrd hV (J.qsmul (η : ℍ) v), h.qcrd_ofMat hV,
      vecMul_cmat, qcrd_qsmul, hv, hc, star_inv_of_normSq (hH _ hη)]
    congr 1
    funext k
    rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ hN]
    simp only [Quaternion.coe_one, one_mul]
    noncomm_ring

omit [FiniteDimensional ℂ V] in
/-- In rank two an element fixing `a^⊥` with `g a = λ a` has the matrix `diag(λ, 1)`. -/
theorem IsQFrame.qmat_eq_diagQ_one {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hfix : ∀ x, J.qinner a x = 0 → g x = x) {l : ℍ} (hga : g a = J.qsmul l a) :
    qmat J a f g = diagQ l 1 ∧ normSq l = 1 := by
  obtain ⟨e, hl, -⟩ := h.qmat_eq_dmat hV hgJ hga
  have hf : g f = f := hfix f (by simpa using h.qinner_frame 0 1)
  have h11 : qmat J a f g 1 1 = 1 := by
    show J.qinner f (g f) = 1
    rw [hf]; simpa using h.qinner_frame 1 1
  exact ⟨by rw [e, h11], hl⟩

omit [FiniteDimensional ℂ V] in
/-- **Upper bound for `pModel T`.** For `λ ∈ H_a`, `λ̄ = ±q_n` for the coordinate quaternion
`q_n = σ(1)` of a permutation `σ ∈ T` fixing `0`. -/
theorem IsQFrame.exists_of_mem_reflStab_pModel {T : Subgroup (Perm (Fin 5))} {u : ℍˣ}
    (hu : u ∈ reflStab J (pModel h hV T) a) :
    ∃ σ ∈ T, σ 0 = 0 ∧ ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ star (u : ℍ) = (c : ℍ) * qb (σ 1) := by
  obtain ⟨g, ⟨⟨-, σ, hσ, ε, hε, -, hA⟩, hfix⟩, hgJ, hga⟩ := hu
  obtain ⟨e, hl⟩ := h.qmat_eq_diagQ_one hV hgJ hfix hga
  rw [e] at hA
  obtain ⟨hσ0, -, hk⟩ := spm_of_rho_diagQ hl (by simp) hA
  refine ⟨σ, hσ, hσ0, ε 1, hε 1, ?_⟩
  have := hk 1 (by decide)
  rwa [show qb 1 = 1 from rfl, mul_one, mul_one] at this

end OrderThree

theorem ju_mem_dicyclicQ_two : ju ∈ dicyclicQ 2 :=
  ⟨-Complex.I, by rw [pow_mul, neg_sq, Complex.I_sq]; norm_num, Or.inr (by rw [val_ju]; ext <;> simp [qk])⟩

theorem normSq_of_mem_dicyclicQ_two {η : ℍˣ} (hη : η ∈ dicyclicQ 2) : normSq (η : ℍ) = 1 := by
  have := finite_dicyclicQ (m := 2) (by norm_num)
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_of_finite (⟨η, hη⟩ : dicyclicQ 2)).exists_pow_eq_one
  have e' : η ^ n = 1 := by simpa using congrArg Subtype.val e
  have : normSq (η : ℍ) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, e', Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg (normSq_nonneg) hn.ne').mp this

theorem normSq_of_mem_cyclicQ_two {η : ℍˣ} (hη : η ∈ cyclicQ 2) : normSq (η : ℍ) = 1 := by
  obtain ⟨c, hc, e⟩ := hη
  rcases mul_self_eq_one_iff.mp (show c * c = 1 by rw [← sq]; exact hc) with rfl | rfl <;>
    rw [e] <;> norm_num [normSq_def']

/-- `λ̄ = ±q_n` with `n ≠ 0` puts `λ` into `Q₈ = D₂`. -/
theorem mem_dicyclicQ_two_of_star {u : ℍˣ} {c : ℝ} (hc : c = 1 ∨ c = -1) {n : Fin 5} (hn : n ≠ 0)
    (e : star (u : ℍ) = (c : ℍ) * qb n) : u ∈ dicyclicQ 2 := by
  have e0 := congrArg QuaternionAlgebra.re e
  have e1 := congrArg QuaternionAlgebra.imI e
  have e2 := congrArg QuaternionAlgebra.imJ e
  have e3 := congrArg QuaternionAlgebra.imK e
  fin_cases n
  · exact absurd rfl hn
  · simp [qb, qI, qJ, qK] at e0 e1 e2 e3
    exact ⟨c, by rcases hc with rfl | rfl <;> norm_num, Or.inl (by ext <;> simp <;> linarith)⟩
  · simp [qb, qI, qJ, qK] at e0 e1 e2 e3
    exact ⟨-c * Complex.I, by rcases hc with rfl | rfl <;> ring_nf <;> norm_num,
      Or.inl (by ext <;> simp <;> linarith)⟩
  · simp [qb, qI, qJ, qK] at e0 e1 e2 e3
    exact ⟨c * Complex.I, by rcases hc with rfl | rfl <;> ring_nf <;> norm_num,
      Or.inr (by ext <;> simp [qk] <;> linarith)⟩
  · simp [qb, qI, qJ, qK] at e0 e1 e2 e3
    exact ⟨-c, by rcases hc with rfl | rfl <;> norm_num, Or.inr (by ext <;> simp [qk] <;> linarith)⟩

theorem ju_sq : ((ju ^ 2 : ℍˣ) : ℍ) = -1 := by
  rw [Units.val_pow_eq_pow_val, val_ju, sq]; ext <;> simp

/-- `λ̄ = ±1` or `λ̄ = ±j` puts `λ` into `⟨j⟩`. -/
theorem mem_zpowers_ju_of_star {u : ℍˣ} {c : ℝ} (hc : c = 1 ∨ c = -1) {n : Fin 5}
    (hn : n = 1 ∨ n = 3) (e : star (u : ℍ) = (c : ℍ) * qb n) : u ∈ Subgroup.zpowers ju := by
  have e' : (u : ℍ) = star ((c : ℍ) * qb n) := by rw [← e, star_star]
  have hz := Subgroup.mem_zpowers ju
  rcases hn with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [show u = 1 from Units.ext (by rw [e']; simp [qb])]; exact Subgroup.one_mem _
  · rw [show u = ju ^ 2 from Units.ext (by rw [e', ju_sq]; simp [qb])]
    exact Subgroup.pow_mem _ hz 2
  · rw [show u = ju ^ 3 from Units.ext (by
      rw [e', Units.val_pow_eq_pow_val, val_ju]; ext <;> simp [qb, qJ, pow_succ])]
    exact Subgroup.pow_mem _ hz 3
  · rw [show u = ju from Units.ext (by rw [e', val_ju]; ext <;> simp [qb, qJ])]; exact hz

namespace OrderThree

variable [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- `H_a = D₂` for `pModel A₅`. -/
theorem IsQFrame.reflStab_pModel_A5 :
    reflStab J (pModel h hV (alternatingGroup (Fin 5))) a = dicyclicQ 2 := by
  apply le_antisymm
  · intro u hu
    obtain ⟨σ, -, hσ0, c, hc, e⟩ := h.exists_of_mem_reflStab_pModel hV hu
    exact mem_dicyclicQ_two_of_star hc
      (fun e1 => absurd (σ.injective (e1.trans hσ0.symm)) (by decide)) e
  · rw [← reflClosure_cohenP2 h hV]
    exact le_reflStab_cohenRefls h hV (fun η hη => normSq_of_mem_dicyclicQ_two hη)
      (show ![(1 : ℍ), 0] ∈ cohenP2 by simp [cohenP2]) (by simp [nsq, cconj])
      (by rw [h.qcrd_a]; funext i; fin_cases i <;> simp [cconj])

/-- `H_a = ⟨j⟩` for `pModel (πD₅π⁻¹)`. -/
theorem IsQFrame.reflStab_pModel_D5 :
    reflStab J (pModel h hV dihedral5') a = Subgroup.zpowers ju := by
  apply le_antisymm
  · intro u hu
    obtain ⟨σ, hσ, hσ0, c, hc, e⟩ := h.exists_of_mem_reflStab_pModel hV hu
    refine mem_zpowers_ju_of_star hc ?_ e
    rcases eq_of_mem_dihedral5' hσ hσ0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by decide)
  · rw [← reflClosure_cohenP1 h hV]
    exact le_reflStab_cohenRefls h hV (fun η hη => normSq_of_mem_dicyclicQ_two
        (Subgroup.zpowers_le.mpr ju_mem_dicyclicQ_two hη))
      (show ![(1 : ℍ), 0] ∈ cohenP1 by simp [cohenP1]) (by simp [nsq, cconj])
      (by rw [h.qcrd_a]; funext i; fin_cases i <;> simp [cconj])

/-- **Table II, `P₁`: `H = ⟨j⟩`.** For every root `x` of `P₁` and every `v` with coordinates
`x̄`, `H_v` is conjugate to `⟨j⟩` [Coh80, Table II]. -/
theorem reflStab_cohenP1 {x : Fin 2 → ℍ} (hx : x ∈ cohenP1) {v : V}
    (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (reflStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP1 (dicyclicQ 2) (Subgroup.zpowers ju)))) v).map
        (MulAut.conj s).toMonoidHom = Subgroup.zpowers ju := by
  rw [reflClosure_cohenP1 h hV]
  obtain ⟨m, c, hc, hax⟩ := axis_cohenP1 hx
  obtain ⟨σ, hσ, hσ0⟩ := exists_dihedral5' m
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hO := h.lineOrbit_pModel hV hσ hσ0 hc (by rw [hv, hn, hax])
  have hv0 : v ≠ 0 := fun e => by
    rw [e, norm_zero, nsqP1 hx] at hn; norm_num at hn
  obtain ⟨n, hn'⟩ := hO.reflStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [h.reflStab_pModel_D5 hV]; ext; simp)

/-- **Table II, `P₂`: `H = D₂`.** For every root `x` of `P₂` and every `v` with coordinates
`x̄`, `H_v` is conjugate to `D₂` [Coh80, Table II]. -/
theorem reflStab_cohenP2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) {v : V}
    (hv : qcrd J a f v = cconj x) :
    ∃ s : ℍˣ, (reflStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP2 cohenT (dicyclicQ 2)))) v).map
        (MulAut.conj s).toMonoidHom = dicyclicQ 2 := by
  rw [reflClosure_cohenP2 h hV]
  obtain ⟨m, c, hc, hax⟩ := axis_cohenP2 hx
  obtain ⟨σ, hσ, hσ0⟩ := exists_dihedral5' m
  have hn : ‖v‖ ^ 2 = nsq (cconj x) := by rw [← h.normSq_qcrd hV, hv]; rfl
  have hO := h.lineOrbit_pModel hV (dihedral5'_le_alternatingGroup hσ) hσ0 hc
    (by rw [hv, hn, hax])
  have hv0 : v ≠ 0 := fun e => by
    rw [e, norm_zero] at hn; exact (goodSub_P2 hx).1 (by rw [← hn]; norm_num)
  obtain ⟨n, hn'⟩ := hO.reflStab hv0
  exact exists_map_conj_eq (r := 1) hn' (by rw [h.reflStab_pModel_A5 hV]; ext; simp)

end OrderThree

/-! ### `P₃` and `O₃`: `H = C₂` -/

theorem mem_cyclicQ_two_of_conj {t : ℍˣ} (ht : (t : ℍ) = 1 ∨ (t : ℍ) = -1) (m : ℍˣ) :
    (MulAut.conj m).toMonoidHom t ∈ cyclicQ 2 := by
  rcases ht with ht | ht
  · exact ⟨1, one_pow _, by simp [MulAut.conj_apply, ht]⟩
  · exact ⟨-1, by norm_num, by simp [MulAut.conj_apply, ht]; ext <;> simp⟩

theorem rot45_injective : Function.Injective rot45 := by
  intro y y' e
  have hs : s2 ≠ 0 := by simp [s2]
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  have e4 := congrFun e 4
  simp only [rot45_apply, Matrix.cons_val] at e0 e1 e2 e3 e4
  funext l
  fin_cases l
  · show y 0 = y' 0; exact mul_left_cancel₀ hs (by linarith)
  · show y 1 = y' 1; exact mul_left_cancel₀ hs (by linarith)
  · exact e2
  · exact e3
  · exact e4

/-- A signed permutation fixing `e₀ + e₁` permutes `e₀`, `e₁` without signs. -/
theorem spm_fix_e01 {σ : Perm (Fin 5)} {ε : Fin 5 → ℝ} (hε : IsSigns ε)
    (E : spm σ ε (e5 0 + e5 1) = e5 0 + e5 1) :
    ε 0 = 1 ∧ ε 1 = 1 ∧ ((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) := by
  rw [_root_.map_add, spm_e5, spm_e5] at E
  have hpq : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have E0 := congrFun E 0
  have E1 := congrFun E 1
  have E2 := congrFun E 2
  have E3 := congrFun E 3
  have E4 := congrFun E 4
  generalize σ 0 = p at hpq E0 E1 E2 E3 E4 ⊢
  generalize σ 1 = q at hpq E0 E1 E2 E3 E4 ⊢
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;>
    fin_cases p <;> fin_cases q <;> simp_all [e5]

namespace OrderThree

variable [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
/-- **`H = C₂` at the long root `ua` of `pModel S₅`**, where `ρ(u)` is `±` the rotation by
`π/4` in the plane `(e₀, e₁)`. -/
theorem IsQFrame.reflStab_long_le {u : V ≃ₗᵢ[ℂ] V} (huJ : ∀ x, J (u x) = u (J x)) {c : ℝ}
    (hc : c = 1 ∨ c = -1) (hu : ∀ y, rho (qmat J a f u) y = c • rot45 y) {l : ℍˣ}
    (hl : l ∈ reflStab J (pModel h hV ⊤) (u a)) : (l : ℍ) = 1 ∨ (l : ℍ) = -1 := by
  obtain ⟨g, ⟨⟨-, σ, -, ε, hε, -, hA⟩, hfix⟩, hgJ, hga⟩ := hl
  have huJ' := commJ_inv huJ
  have hmul : ∀ x, u⁻¹ (u x) = x := fun x => by show (u⁻¹ * u) x = x; rw [inv_mul_cancel]; rfl
  have hmul' : ∀ x, u (u⁻¹ x) = x := fun x => by show (u * u⁻¹) x = x; rw [mul_inv_cancel]; rfl
  have hg'J : ∀ x, J ((u⁻¹ * g * u) x) = (u⁻¹ * g * u) (J x) :=
    commJ_mul (commJ_mul huJ' hgJ) huJ
  have hfix' : ∀ x, J.qinner a x = 0 → (u⁻¹ * g * u) x = x := fun x hx => by
    show u⁻¹ (g (u x)) = x
    rw [hfix (u x) (by rw [J.qinner_map huJ]; exact hx), hmul]
  have hga' : (u⁻¹ * g * u) a = J.qsmul l a := by
    show u⁻¹ (g (u a)) = _
    rw [hga, J.map_qsmul _ huJ', hmul]
  obtain ⟨e, hl⟩ := h.qmat_eq_diagQ_one hV hg'J hfix' hga'
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have key : ∀ y, rot45 (rho (diagQ l 1) y) = spm σ ε (rot45 y) := fun y => by
    have e1 := congrArg (fun F => rho (qmat J a f F) y)
      (show (⇑u ∘ ⇑(u⁻¹ * g * u) : V → V) = ⇑g ∘ ⇑u from funext fun x => hmul' _)
    rw [h.rho_comp hV huJ hg'J, h.rho_comp hV hgJ huJ, e, hu, hu, hA, _root_.map_smul] at e1
    exact smul_right_injective _ hc0 e1
  have hs : s2 ≠ 0 := by simp [s2]
  have d0 : rho (diagQ l 1) (e5 0) = e5 0 := by
    rw [rho_dmat_e5 hl (by simp), e5_eq]; simp [qb]
  have d1 : rho (diagQ l 1) (e5 1) = mk5 0 (star (l : ℍ)) := by
    rw [rho_dmat_e5 hl (by simp)]; simp [qb]
  have k0 := key (e5 0)
  rw [d0, rot45_e5_zero, _root_.map_smul] at k0
  obtain ⟨h0, h1, hσ⟩ := spm_fix_e01 hε (smul_right_injective _ hs k0).symm
  have r1 : rot45 (e5 1) = s2 • (e5 1 - e5 0) := by
    funext l; fin_cases l <;> simp [rot45_apply, e5]
  have k1 := key (e5 1)
  rw [d1, r1, _root_.map_smul, _root_.map_sub, spm_e5, spm_e5, h0, h1, one_smul, one_smul] at k1
  have hst : star (l : ℍ) = 1 ∨ star (l : ℍ) = -1 := by
    rcases hσ with ⟨p0, p1⟩ | ⟨p0, p1⟩
    · rw [p0, p1, ← r1, e5_eq] at k1
      left; simpa [qb] using (mk5_inj (rot45_injective k1)).2
    · rw [p0, p1, show s2 • (e5 0 - e5 1) = rot45 (mk5 0 (-1)) by
        funext l; fin_cases l <;> simp [rot45_apply, e5, mk5]] at k1
      right; exact (mk5_inj (rot45_injective k1)).2
  rcases hst with e' | e'
  · left; simpa using congrArg star e'
  · right; simpa using congrArg star e'

/-- **Table II, `P₃`: `H = C₂`.** For every root `x` of `P₃` and every `v` with coordinates
`x̄`, `H_v = {±1}` [Coh80, Table II]. -/
theorem reflStab_cohenP3 {x : Fin 2 → ℍ} (hx : x ∈ cohenP3) {v : V}
    (hv : qcrd J a f v = cconj x) :
    reflStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenP3 cohenO (cyclicQ 2)))) v = cyclicQ 2 := by
  apply le_antisymm
  · rw [reflClosure_cohenP3 h hV]
    obtain ⟨u, huJ, -, c, hc, e⟩ := h.exists_rho_eq hV rot45 dot_rot45
    have hc' : c = 1 ∨ c = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact hc)
    have hu : ∀ y, rho (qmat J a f u) y = c • rot45 y := fun y => by
      rw [e, smul_smul, ← sq, hc, one_smul]
    have hbax : axis (qcrd J a f (u a)) = c • s2 • (e5 0 + e5 1) := by
      rw [h.axis_map hV huJ, h.qcrd_a,
        show axis ![(1 : ℍ), 0] = e5 0 by
          funext l; fin_cases l <;> norm_num [axis, e5, Pi.single_apply, normSq_def'],
        hu, rot45_e5_zero]
    obtain ⟨hO, hv0⟩ := lineOrbit_cohenP3 h hV (by rw [LinearIsometryEquiv.norm_map, h.norm_a])
      hc' hbax hx hv
    obtain ⟨m, hm⟩ := hO.reflStab hv0
    rw [hm]
    rintro _ ⟨t, ht, rfl⟩
    exact mem_cyclicQ_two_of_conj (h.reflStab_long_le hV huJ hc' hu ht) m
  · exact le_reflStab_cohenRefls h hV (fun η hη => normSq_of_mem_cyclicQ_two hη) hx
      (nsq_ne_zero_of_isLong (isLong_of_mem hx)) hv

omit h hV [FiniteDimensional ℂ V] in
/-- Conjugation by `u` carries `H_a(G')` to `H_{ua}(G)` if it maps `G'` onto `G`. -/
theorem reflStab_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {u : V ≃ₗᵢ[ℂ] V}
    (huJ : ∀ x, J (u x) = u (J x)) (h1 : ∀ g ∈ G, u⁻¹ * g * u ∈ G')
    (h2 : ∀ g ∈ G', u * g * u⁻¹ ∈ G) (a : V) : reflStab J G (u a) = reflStab J G' a := by
  have hmul : ∀ x, u⁻¹ (u x) = x := fun x => by show (u⁻¹ * u) x = x; rw [inv_mul_cancel]; rfl
  have hmul' : ∀ x, u (u⁻¹ x) = x := fun x => by show (u * u⁻¹) x = x; rw [mul_inv_cancel]; rfl
  refine unitStab_conj (G := fixOrth J G (u a)) (G' := fixOrth J G' a) huJ (fun g hg => ⟨h1 g hg.1, fun x hx => ?_⟩)
    (fun g hg => ⟨h2 g hg.1, fun x hx => ?_⟩) a
  · show u⁻¹ (g (u x)) = x
    rw [hg.2 (u x) (by rw [J.qinner_map huJ]; exact hx), hmul]
  · show u (g (u⁻¹ x)) = x
    rw [hg.2 (u⁻¹ x) (by rw [← J.qinner_map huJ, hmul']; exact hx), hmul']

omit [FiniteDimensional ℂ V] in
/-- **`H = C₂` at `a` for `o3Model o3w`.** The matrix `diag(λ, 1)` forces `1 = ±λ`. -/
theorem IsQFrame.reflStab_o3w_le {l : ℍˣ} (hl : l ∈ reflStab J (o3Model h hV o3w_gram) a) :
    (l : ℍ) = 1 ∨ (l : ℍ) = -1 := by
  obtain ⟨g, ⟨hg, hfix⟩, hgJ, hga⟩ := hl
  obtain ⟨e, hl1⟩ := h.qmat_eq_diagQ_one hV hgJ hfix hga
  obtain ⟨π, hπ⟩ := (mem_o3Model h hV o3w_gram hgJ).mp hg
  rw [e] at hπ
  have hC : ∀ y, rho (diagQ l 1) y = ((Perm.sign π : ℤ) : ℝ) • pmat o3w_gram π y := fun y => by
    rw [hπ]; rfl
  set c₀ : ℝ := -(Real.sqrt 2 * Real.sqrt 3)
  have hc₀ : c₀ ≠ 0 := by
    have : 0 < Real.sqrt 2 * Real.sqrt 3 := by positivity
    simp only [c₀]; linarith
  have he0 : uvec o3w 1 - uvec o3w 0 =
      ((Perm.sign π : ℤ) : ℝ) • (uvec o3w (π 1) - uvec o3w (π 0)) := by
    rw [← pmat_sub o3w_gram, ← hC, uvec_zero, sub_zero, uvec_o3w_one, rho_dmat hl1 (by simp),
      mul_zero, zero_mul]
  have hS : mk5 3 (star (l : ℍ) * (c₀ : ℍ) * 1) =
      ((Perm.sign π : ℤ) : ℝ) • (mk5 3 (c₀ : ℍ) - (6 : ℝ) • uvec o3w (π 0)) := by
    rw [← rho_dmat hl1 (by simp), ← sum_uvec_o3w, hC, pmat_sum_uvec o3w_gram]
  have h10 : (1 : Fin 6) ≠ 0 := by decide
  rcases Int.units_eq_one_or (Perm.sign π) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_smul] at he0 hS
    obtain ⟨-, h0⟩ := eq_of_uvec_sub_eq o3w_gram h10 (fun e => h10 (π.injective e)) he0
    rw [← h0, uvec_zero] at hS
    simp only [smul_zero, sub_zero] at hS
    have hμ : (1 : ℍ) = ((1 : ℝ) : ℍ) * l :=
      eq_of_conj_real hl1 hc₀ (by rw [one_mul]; exact (mk5_inj hS).2)
    left; simpa using hμ.symm
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]
      at he0 hS
    obtain ⟨h1, -⟩ := eq_of_uvec_sub_eq o3w_gram h10 (fun e => h10 (π.injective e.symm)) he0
    rw [← h1, uvec_o3w_one] at hS
    have e6 : (6 : ℝ) • mk5 1 0 - mk5 3 (c₀ : ℍ) = mk5 3 (((-1) * c₀ : ℝ) : ℍ) := by
      funext l; fin_cases l <;> simp [mk5]; norm_num
    rw [e6] at hS
    have hμ : (1 : ℍ) = ((-1 : ℝ) : ℍ) * l := eq_of_conj_real hl1 hc₀ (mk5_inj hS).2
    push_cast at hμ
    rw [neg_one_mul] at hμ
    right; rw [← neg_neg (l : ℍ), ← hμ]

/-- **Table II, `O₃`: `H = C₂`.** For every root `x` of `O₃` and every `v` with coordinates
`x̄`, `H_v = {±1}` [Coh80, Table II]. -/
theorem reflStab_cohenO3 {x : Fin 2 → ℍ} (hx : x ∈ cohenO3) {v : V}
    (hv : qcrd J a f v = cconj x) :
    reflStab J (Subgroup.closure (cohenRefls J a f
      (cohenSigma cohenO3 cohenT (cyclicQ 2)))) v = cyclicQ 2 := by
  apply le_antisymm
  · rw [reflClosure_cohenO3 h hV]
    obtain ⟨u, huJ, ⟨c, hc, hax⟩, h1, h2⟩ := h.exists_conj_o3Model hV o3v_gram o3w_gram
      (by funext l; fin_cases l <;> simp [o3w, mk5, e5])
    obtain ⟨hO, hv0⟩ := lineOrbit_cohenO3 h hV (by rw [LinearIsometryEquiv.norm_map, h.norm_a])
      hc hax hx hv
    obtain ⟨m, hm⟩ := hO.reflStab hv0
    rw [hm, reflStab_conj huJ h1 h2 a]
    rintro _ ⟨t, ht, rfl⟩
    exact mem_cyclicQ_two_of_conj (h.reflStab_o3w_le hV ht) m
  · exact le_reflStab_cohenRefls h hV (fun η hη => normSq_of_mem_cyclicQ_two hη) hx
      (nsq_ne_zero_of_o3 hx) hv

end OrderThree

end SymplecticReflectionGroup
