/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionicInner
public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexPrimitive
public import Ulthiel.LinearAlgebra.DefiniteQuaternionAlgebra

/-!
# The algebra spanned by a symplectic reflection group

Let `J` be a quaternionic structure on `V`, let `G` be a group of unitary transformations commuting
with `J`, and let `K` be a subfield of `ℂ` which consists of real numbers and contains the traces of
the elements of `G`. To find a basis of `V` in which `G` has its matrix entries in a small ring, we
use the `K`-algebra of endomorphisms spanned by `G` (`SymplecticReflectionGroup.spanAlg`). Its
elements have their traces in `K`, commute with `J`, and have their adjoints in the algebra.

If `G` contains a symplectic reflection, then the algebra contains the projection
`v ↦ ⟨a, v⟩ a` onto the quaternionic line of a unit vector `a`
(`SymplecticReflectionGroup.exists_qrankOne_mem_spanAlg`). Here `⟨a, v⟩` is the quaternionic inner
product (`QuaternionicStructure.qinner`). This is the only point at which reflections enter the
results on the field of definition, in `EntryRing.lean` and `FieldOfDefinitionComplex.lean`.

The projection is `1 - (1/m) ∑ rⁱ` for a symplectic reflection `r` of order `m`. The proofs
are our own.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion DefiniteQuaternionAlgebra
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ}

/-- The `K`-algebra of endomorphisms of `V` spanned by `G`. -/
noncomputable def spanAlg (K : Subfield ℂ) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Subalgebra K (End ℂ V) :=
  Algebra.adjoin K (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))

theorem linMap_mem_spanAlg {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) : linMap g ∈ spanAlg K G :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

/-- As a vector space over `K`, the algebra is spanned by the elements of `G`. -/
theorem toSubmodule_spanAlg : Subalgebra.toSubmodule (spanAlg K G) =
    Submodule.span K (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  refine Algebra.adjoin_eq_span_of_subset _ (le_trans ?_ Submodule.subset_span)
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, G.one_mem, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨h, hh, rfl⟩ := hy
    exact ⟨g * h, G.mul_mem hg hh, rfl⟩

theorem algebraMap_apply_eq (c : K) (v : V) : algebraMap K (End ℂ V) c v = (c : ℂ) • v := rfl

/-- The trace of an element of the algebra lies in `K`. -/
theorem trace_mem_of_mem_spanAlg (htr : ∀ g ∈ G, LinearMap.trace ℂ V (linMap g) ∈ K)
    {x : End ℂ V} (hx : x ∈ spanAlg K G) : LinearMap.trace ℂ V x ∈ K := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_spanAlg] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact htr g hg
  | zero => simp [K.zero_mem]
  | add x y _ _ hx hy => rw [map_add]; exact K.add_mem hx hy
  | smul c x _ hx =>
    have : LinearMap.trace ℂ V (c • x) = (c : ℂ) * LinearMap.trace ℂ V x :=
      (LinearMap.trace ℂ V).map_smul (c : ℂ) x
    rw [this]; exact K.mul_mem c.2 hx

/-- The elements of the algebra commute with `J`, if `K` consists of real numbers. -/
theorem map_comm_of_mem_spanAlg (hK : ∀ x ∈ K, x.im = 0)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {x : End ℂ V} (hx : x ∈ spanAlg K G) (v : V) :
    J (x v) = x (J v) := by
  induction hx using Algebra.adjoin_induction generalizing v with
  | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hGJ g hg v
  | algebraMap c =>
    rw [algebraMap_apply_eq, algebraMap_apply_eq, J.map_smul, Complex.conj_eq_iff_im.mpr (hK _ c.2)]
  | add x y _ _ hx hy => rw [LinearMap.add_apply, J.map_add, hx, hy, LinearMap.add_apply]
  | mul x y _ _ hx hy => rw [mul_apply_eq_comp, hx, hy, mul_apply_eq_comp]

/-- The algebra contains the adjoints of its elements, if `K` consists of real numbers. -/
theorem exists_adjoint_mem_spanAlg (hK : ∀ x ∈ K, x.im = 0) {x : End ℂ V}
    (hx : x ∈ spanAlg K G) : ∃ y ∈ spanAlg K G, ∀ u v, ⟪x u, v⟫_ℂ = ⟪u, y v⟫_ℂ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨linMap g⁻¹, linMap_mem_spanAlg (G.inv_mem hg), fun u v => ?_⟩
    rw [linMap_apply, linMap_apply, ← LinearIsometryEquiv.inner_map_map g u]
    congr 1
    exact (g.apply_symm_apply v).symm
  | algebraMap c =>
    refine ⟨_, Subalgebra.algebraMap_mem _ c, fun u v => ?_⟩
    rw [algebraMap_apply_eq, algebraMap_apply_eq, inner_smul_left, inner_smul_right,
      Complex.conj_eq_iff_im.mpr (hK _ c.2)]
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hx⟩ := hx
    obtain ⟨y', hy', hy⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', fun u v => by
      rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hx, hy]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', hx⟩ := hx
    obtain ⟨y', hy', hy⟩ := hy
    exact ⟨y' * x', mul_mem hy' hx', fun u v => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]⟩

/-- Adjoint maps commuting with `J` are adjoint for the quaternionic inner product. -/
theorem qinner_adjoint {x y : End ℂ V} (hxJ : ∀ v, J (x v) = x (J v))
    (hxy : ∀ u v, ⟪x u, v⟫_ℂ = ⟪u, y v⟫_ℂ) (u v : V) :
    J.qinner (x u) v = J.qinner u (y v) :=
  ext_fst_snd (by rw [fst_qinner, fst_qinner, hxy]) (by rw [snd_qinner, snd_qinner, hxJ, hxy])

/-- The map `v ↦ ⟨a, v⟩ w`, which is linear over the quaternions. For `w = a` and `‖a‖ = 1` it is
the orthogonal projection onto the quaternionic line of `a`. -/
noncomputable def qrankOne (J : QuaternionicStructure V) (a w : V) : End ℂ V :=
  (innerSL ℂ a).toLinearMap.smulRight w + (innerSL ℂ (J a)).toLinearMap.smulRight (J w)

theorem qrankOne_apply (a w v : V) : qrankOne J a w v = J.qsmul (J.qinner a v) w := by
  rw [qsmul_def, fst_qinner, snd_qinner]; rfl

/-- The projection onto a quaternionic line does not depend on the choice of the unit vector. -/
theorem qrankOne_qsmul_self {q : ℍ} (hq : normSq q = 1) (a : V) :
    qrankOne J (J.qsmul q a) (J.qsmul q a) = qrankOne J a a := by
  ext v
  rw [qrankOne_apply, qrankOne_apply, qinner_qsmul_left, ← mul_qsmul, mul_assoc, star_mul_self, hq,
    Quaternion.coe_one, mul_one]

/-- The complex trace of `v ↦ ⟨a, v⟩ w` is twice the real part of `⟨a, w⟩`. -/
theorem trace_qrankOne [FiniteDimensional ℂ V] (a w : V) :
    LinearMap.trace ℂ V (qrankOne J a w) = ((2 * (J.qinner a w).re : ℝ) : ℂ) := by
  rw [qrankOne, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change ⟪a, w⟫_ℂ + ⟪J a, J w⟫_ℂ = _
  rw [J.inner_map_map, ← inner_conj_symm w a, Complex.add_conj]
  rfl

/-- If `x` commutes with `J`, then `x ∘ ⟨a, ·⟩ w = ⟨a, ·⟩ x w`. -/
theorem mul_qrankOne {x : End ℂ V} (hxJ : ∀ v, J (x v) = x (J v)) (a w : V) :
    x * qrankOne J a w = qrankOne J a (x w) := by
  ext v
  rw [mul_apply_eq_comp, qrankOne_apply, qrankOne_apply, map_qsmul J x hxJ]

/-- **The projection onto the line of a root.** Let `r ∈ G` be a symplectic reflection. Then there
is a unit vector `a` such that `r` fixes the vectors orthogonal to `a` and `J a`, and the projection
`v ↦ ⟨a, v⟩ a` lies in the algebra spanned by `G` over any subfield of `ℂ`. -/
theorem exists_qrankOne_mem_spanAlg [FiniteDimensional ℂ V] {r : V ≃ₗᵢ[ℂ] V} (hr : r ∈ G)
    (hrJ : ∀ x, J (r x) = r (J x)) (hs : IsSymplecticReflection (linMap r)) :
    ∃ a : V, ‖a‖ = 1 ∧ (∀ v, ⟪a, v⟫_ℂ = 0 → ⟪J a, v⟫_ℂ = 0 → r v = v) ∧
      ∀ K : Subfield ℂ, qrankOne J a a ∈ spanAlg K G := by
  obtain ⟨a, ha, ζ, hζ1, hζ, hra, hrJa, hfix⟩ := exists_root_of_isSymplecticReflection hrJ hs
  refine ⟨a, ha, hfix, fun K => ?_⟩
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hs.1
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set R := linMap r
  -- The average of the powers of `r` is the projection onto the fixed space.
  set T : End ℂ V := ∑ i ∈ Finset.range m, R ^ i with hT
  have hTfix : ∀ v, R (T v) = T v := fun v => by
    have h1 : R * T = T := by
      have := mul_geom_sum R m
      rw [hpow, sub_self, sub_mul, one_mul, sub_eq_zero] at this
      exact this
    exact LinearMap.congr_fun h1 v
  have haa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hJaJa : ⟪J a, J a⟫_ℂ = 1 := by rw [J.inner_map_map, haa]
  have hker : ∀ (c : ℂ) (u : V), c ≠ 1 → R u = c • u → T u = 0 := fun c u hc hu => by
    have h1 : ∀ i, (R ^ i) u = c ^ i • u := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hu, smul_smul, pow_succ]
    have h2 : R (T u) = c • T u := by
      have hc : Commute R T := Commute.sum_right _ _ _ fun i _ => (Commute.refl R).pow_right i
      have := LinearMap.congr_fun hc.eq u
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hu, map_smul] at this
      exact this
    rw [hTfix] at h2
    have h3 : (1 - c) • T u = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hc))
  have hTa : T a = 0 := hker ζ a hζ1 hra
  have hTJa : T (J a) = 0 := hker (conj ζ) (J a) (fun h => hζ1 (by
    simpa using congrArg conj h)) hrJa
  have hTfixed : ∀ v, R v = v → T v = (m : ℂ) • v := fun v hv => by
    have h1 : ∀ i, (R ^ i) v = v := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hv]
    rw [hT, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hm' : (m : ℂ)⁻¹ ∈ K := K.inv_mem (natCast_mem K m)
  have hmem : 1 - (⟨_, hm'⟩ : K) • T ∈ spanAlg K G :=
    sub_mem (one_mem _) (Subalgebra.smul_mem _ (sum_mem fun i _ =>
      pow_mem (linMap_mem_spanAlg hr) i) _)
  convert hmem using 1
  ext v
  set w := v - qrankOne J a a v with hw
  have hv : v = w + qrankOne J a a v := by rw [hw]; abel
  have haJ : ⟪a, J a⟫_ℂ = 0 := J.inner_self_map a
  have hJaa : ⟪J a, a⟫_ℂ = 0 := by rw [← inner_conj_symm, haJ, map_zero]
  have hdef : qrankOne J a a v = ⟪a, v⟫_ℂ • a + ⟪J a, v⟫_ℂ • J a := rfl
  have hwf : R w = w := hfix w
    (by rw [hw, hdef, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, haa,
      haJ]; ring)
    (by rw [hw, hdef, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hJaJa,
      hJaa]; ring)
  have hTv : T v = (m : ℂ) • w := by
    conv_lhs => rw [hv]
    rw [map_add, hTfixed w hwf, hdef, map_add, map_smul, map_smul, hTa, hTJa, smul_zero, smul_zero,
      add_zero, add_zero]
  change _ = v - (m : ℂ)⁻¹ • T v
  rw [hTv, smul_smul, inv_mul_cancel₀ hm0, one_smul, hw]
  abel

end SymplecticReflectionGroup
