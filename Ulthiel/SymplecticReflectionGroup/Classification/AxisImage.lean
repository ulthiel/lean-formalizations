/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisOrders

/-!
# The image of `ρ`

Let `V` have a quaternionic frame `(a, f)`, `dim_ℂ V = 4`. The map `g ↦ ρ(g)` sends the unitary
maps commuting with `J` to orthogonal maps of `ℝ⁵` with kernel `±1`
(`IsQFrame.eq_or_eq_neg_of_rho`). This file shows:

* `-1` is not of the form `ρ(g)` (`IsQFrame.not_rho_eq_neg`): otherwise `g` would map every
  vector to a vector orthogonal to it;
* hence `det ρ(g) = 1` (`IsQFrame.det_rho`): by the Cartan–Dieudonné theorem `ρ(g) = ±ρ(g')` for
  a product `g'` of reflections of order two, and `det ρ(g') = 1`;
* if a finite group `G` has a reflection of order two, it contains `-1`
  (`IsQFrame.neg_one_mem`), so `g ∈ G` as soon as `ρ(g) ∈ ρ(G)` (`IsQFrame.mem_of_rho_eq`);
* changing the frame by `g⁻¹` conjugates `ρ` by `ρ(g)` (`IsQFrame.rho_symm`).

These facts serve the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are our own.
-/

@[expose] public section

open Module UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
/-- **`-1` is not in the image of `ρ`.** -/
theorem IsQFrame.not_rho_eq_neg {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (h1 : ∀ y, rho (qmat J a f g) y = -y) : False := by
  have key : ∀ x, ⟪(g : V →ₗ[ℂ] V) x, x⟫_ℂ = 0 := by
    intro x
    have e1 := h.dot_axis hV (g x) x
    have e2 := h.dot_axis hV x x
    rw [h.axis_map hV hg, h1, dot_comm, dot_neg_right, e2, qinner_self,
      LinearIsometryEquiv.norm_map, Quaternion.normSq_coe] at e1
    have hq : Quaternion.normSq (J.qinner (g x) x) = 0 := by nlinarith
    rw [Quaternion.normSq_eq_zero] at hq
    have := congrArg fst hq
    rw [fst_qinner] at this
    simpa using this
  have h0 := (inner_map_self_eq_zero _).mp key
  have hV0 : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : V)
  have := LinearMap.congr_fun h0 v
  simp only [LinearMap.zero_apply] at this
  exact hv (by simpa using congrArg g.symm this)

omit [FiniteDimensional ℂ V] in
theorem IsQFrame.rho_symm_comp {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (y : Fin 5 → ℝ) :
    rho (qmat J a f g.symm) (rho (qmat J a f g) y) = y := by
  have c : (⇑g.symm ∘ ⇑g : V → V) = ⇑(LinearIsometryEquiv.refl ℂ V) := by
    funext x; simp
  rw [← h.rho_comp hV (symm_comm hg) hg, c, h.rho_refl hV]; rfl

/-- **`ρ(g)` lies in `SO(5)`.** -/
theorem IsQFrame.det_rho {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    LinearMap.det (rho (qmat J a f g)) = 1 := by
  obtain ⟨g', hg', hd, ε, hε, e⟩ := h.exists_rho_eq hV (rho (qmat J a f g)) (h.dot_rho hV hg)
  have hε' : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hε' with rfl | rfl
  · rw [show rho (qmat J a f g) = rho (qmat J a f g') from LinearMap.ext fun y => by
      rw [e, one_smul], hd]
  · exfalso
    refine h.not_rho_eq_neg hV (g := g'.symm * g) (fun x => by simp [hg, symm_comm hg']) fun y => ?_
    rw [LinearIsometryEquiv.coe_mul, h.rho_comp hV (symm_comm hg') hg, e, neg_one_smul,
      _root_.map_neg, h.rho_symm_comp hV hg']

omit [FiniteDimensional ℂ V] in
/-- **Change of frame.** In the frame `(g⁻¹a, g⁻¹f)`, `ρ` is conjugated by `ρ(g)`. -/
theorem IsQFrame.rho_symm {g k : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hk : ∀ x, J (k x) = k (J x)) (y : Fin 5 → ℝ) :
    rho (qmat J (g.symm a) (g.symm f) k) (rho (qmat J a f g) y) =
      rho (qmat J a f g) (rho (qmat J a f k) y) := by
  have h' := h.map_symm hg
  have hax : ∀ v, axis (qcrd J (g.symm a) (g.symm f) v) = rho (qmat J a f g) (axis (qcrd J a f v)) :=
    fun v => by rw [qcrd_symm hg, h.axis_map hV hg]
  have key : ∀ w, rho (qmat J (g.symm a) (g.symm f) k) (rho (qmat J a f g) (axis w)) =
      rho (qmat J a f g) (rho (qmat J a f k) (axis w)) := by
    intro w
    obtain ⟨v, rfl⟩ : ∃ v, qcrd J a f v = w := ⟨fcomb J ![a, f] w, h.qcrd_fcomb w⟩
    rw [← hax, ← h'.axis_map hV hk, hax, h.axis_map hV hk]
  have := ext_axis (T := rho (qmat J (g.symm a) (g.symm f) k) ∘ₗ rho (qmat J a f g))
    (T' := rho (qmat J a f g) ∘ₗ rho (qmat J a f k)) key
  exact LinearMap.congr_fun this y

section Group

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
include hGJ

omit hGJ in
/-- A reflection of order two in `G` with root `b` has `ρ = -σ_z`, `z` the axis of `b`. -/
theorem IsQFrame.rho_of_isQRoot {r : V ≃ₗᵢ[ℂ] V} {b : V} (hq : IsQRoot J r b (-1)) :
    rho (qmat J a f r) = negRefl (axis (qcrd J a f b)) := by
  have e : ⇑r = ⇑(qreflIso J hq.1) := funext fun v => by
    rw [apply_of_isQRoot_neg_one hq, qreflIso_apply, qrefl_eq_sub_qproj]
  rw [e, h.rho_qreflIso hV hq.1]

/-- The axes are symmetric under `y ↦ -y`. -/
theorem IsQFrame.neg_mem_axisSet [Finite G]
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {y : Fin 5 → ℝ}
    (hy : y ∈ axisSet J a f G) : -y ∈ axisSet J a f G := by
  rcases h.axisSet_normal hV hprim hGJ with e | ⟨x, -, e⟩ | ⟨v, -, e⟩ | ⟨x, -, e⟩ <;>
    rw [e] at hy ⊢
  · exact hy
  · exact neg_mem_a1Set hy
  · exact neg_mem_a5Set hy
  · exact neg_mem_b5Set hy

/-- **A group with a reflection of order two contains `-1`**: the product of the reflections of
order two in a line and in its orthogonal line. -/
theorem IsQFrame.neg_one_mem (hneg : ∀ y ∈ axisSet J a f G, -y ∈ axisSet J a f G)
    {y : Fin 5 → ℝ} (hy : y ∈ axisSet J a f G) : LinearIsometryEquiv.neg ℂ ∈ G := by
  obtain ⟨b, ⟨r, hrG, hq⟩, rfl⟩ := hy
  obtain ⟨c', hc', hc'b, hax⟩ := h.exists_compl hV hq.1
  obtain ⟨r', hr'G, hq'⟩ : c' ∈ roots J G (-1) := (h.mem_roots_iff hV hGJ).mpr
    ⟨hc', by rw [hax]; exact hneg _ ⟨b, ⟨r, hrG, hq⟩, rfl⟩⟩
  convert G.mul_mem hrG hr'G using 1
  ext v
  have e1 : r' v = qrefl J c' v := by rw [apply_of_isQRoot_neg_one hq', qrefl_eq_sub_qproj]
  have e2 : ∀ w, r w = qrefl J b w := fun w => by
    rw [apply_of_isQRoot_neg_one hq, qrefl_eq_sub_qproj]
  rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, e1, hc'b, _root_.map_neg, e2,
    qrefl_qrefl hq.1]
  simp

omit [FiniteDimensional ℂ V] in
/-- **`G` is the full preimage of `ρ(G)`** as soon as `-1 ∈ G`. -/
theorem IsQFrame.mem_of_rho_eq (h1 : LinearIsometryEquiv.neg ℂ ∈ G) {g k : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x))
    (hk : k ∈ G) (e : ∀ y, rho (qmat J a f g) y = rho (qmat J a f k) y) : g ∈ G := by
  have hkJ := hGJ k hk
  have hm : ∀ y, rho (qmat J a f (k.symm * g)) y = y := fun y => by
    rw [LinearIsometryEquiv.coe_mul, h.rho_comp hV (symm_comm hkJ) hg, e, h.rho_symm_comp hV hkJ]
  have hkg : k.symm * g ∈ G := by
    rcases h.eq_or_eq_neg_of_rho hV (g := k.symm * g) (fun x => by simp [hg, symm_comm hkJ]) hm
      with e1 | e1
    · convert G.one_mem using 1; ext v; exact e1 v
    · convert h1 using 1; ext v; simpa using e1 v
  have := G.mul_mem hk hkg
  rwa [← mul_assoc, show k * k.symm = 1 by ext; simp, one_mul] at this

end Group

end OrderThree

end SymplecticReflectionGroup
