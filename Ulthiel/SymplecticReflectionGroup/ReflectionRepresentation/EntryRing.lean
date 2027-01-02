/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CharacterAlgebra

/-!
# The ring of entries of a proper symplectic reflection group

Let `G` be a group of unitary transformations of `V` which commutes with a quaternionic structure
`J` and acts irreducibly on `V`, and let `K` be a subfield of `ℂ` which consists of real numbers
and contains the traces of the elements of `G`. Suppose that the algebra spanned by `G` over `K`
contains the projection `v ↦ ⟨a, v⟩ a` onto the line of a unit vector `a`; this holds if `G`
contains a symplectic reflection (`CharacterAlgebra.lean`). The *ring of entries*
(`SymplecticReflectionGroup.entryRing`) consists of the quaternions `⟨a, x a⟩` for `x` in this
algebra. We show:

* it is a quaternion algebra over `K` (`SymplecticReflectionGroup.isQuaternionForm_entryRing`);
* if `G` is finite, then every embedding of `K` into `ℝ` maps the norms of its nonzero elements to
  positive numbers (`SymplecticReflectionGroup.normSq_pos_of_mem_entryRing`);
* `V` has a basis over `ℍ` in which the elements of `G` have their matrix entries in the ring of
  entries (`SymplecticReflectionGroup.exists_basis_repr_mem_entryRing`).

The proofs are our own. The real part of `⟨a, x a⟩` is half the trace of `x` times the projection,
so it lies in `K`. If the ring were commutative, then a multiple `b` of `a` would satisfy
`⟪J b, g b⟫ = 0` for all `g ∈ G`, which contradicts irreducibility. By Schur's relations
(`SymplecticReflectionGroup.sum_trace_sq`) the norms are positive rational multiples of sums of
squares in `K`. The basis is chosen in the orbit of `a`; the coordinates of a vector of the orbit
are fixed by the projection of `ℍ` onto the ring of entries, since the forms `v ↦ ⟨a, g v⟩` separate
the points of `V`.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion DefiniteQuaternionAlgebra
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ}

/-! ### Schur's relations -/

section Schur

variable [FiniteDimensional ℂ V] [Nontrivial V]

/-- For an irreducible finite group `G`, `∑ k, k⁻¹ b k` is the scalar `|G| tr(b) / dim V`. -/
theorem sum_conj_eq_smul [Fintype G] (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (b : End ℂ V) (v : V) : ∑ k : G, linMap (k⁻¹ : G).1 (b (linMap k.1 v)) =
      ((Fintype.card G : ℂ) * LinearMap.trace ℂ V b / finrank ℂ V) • v := by
  set S : End ℂ V := ∑ k : G, linMap (k⁻¹ : G).1 * b * linMap k.1 with hS
  have hSv : ∀ v, ∑ k : G, linMap (k⁻¹ : G).1 (b (linMap k.1 v)) = S v := fun v => by
    rw [hS, LinearMap.sum_apply]; rfl
  have hcomm : ∀ g ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute S g := by
    rintro _ ⟨g, hg, rfl⟩
    change S * linMap g = linMap g * S
    rw [hS, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ fun k => ?_
    ext v
    change (k⁻¹ : G).1 (b (k.1 (g v))) = g ((k * ⟨g, hg⟩ : G)⁻¹.1 (b (k.1 (g v))))
    rw [mul_inv_rev]
    exact (g.apply_symm_apply _).symm
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr hcomm
  have hSc : S = c • (1 : End ℂ V) := LinearMap.ext hc
  have h1 : LinearMap.trace ℂ V S = (Fintype.card G : ℂ) * LinearMap.trace ℂ V b := by
    rw [hS, map_sum, Finset.sum_congr rfl fun k _ => ?_, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [LinearMap.trace_mul_comm, ← mul_assoc]
    have : linMap k.1 * linMap (k⁻¹ : G).1 = 1 := LinearMap.ext fun v => k.1.apply_symm_apply v
    rw [this, one_mul]
  have hn : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [hSc, map_smul, LinearMap.trace_one, smul_eq_mul] at h1
  rw [hSv, hc, ← h1, mul_div_assoc, div_self hn, mul_one]

/-- For an irreducible finite group `G`, every endomorphism `y` is
`(dim V / |G|) ∑ k, tr(y k) k⁻¹`. -/
theorem sum_trace_smul [Fintype G] (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (y : End ℂ V) : ∑ k : G, LinearMap.trace ℂ V (y * linMap k.1) • linMap (k⁻¹ : G).1 =
      ((Fintype.card G : ℂ) / finrank ℂ V) • y := by
  have key : ∀ (φ : Dual ℂ V) (u : V), ∑ k : G, LinearMap.trace ℂ V (φ.smulRight u *
      linMap k.1) • linMap (k⁻¹ : G).1 = ((Fintype.card G : ℂ) / finrank ℂ V) • φ.smulRight u := by
    intro φ u
    ext v
    have h1 := sum_conj_eq_smul hirr (φ.smulRight v) u
    rw [LinearMap.trace_smulRight] at h1
    have h2 : ∀ k : G, LinearMap.trace ℂ V (φ.smulRight u * linMap k.1) = φ (linMap k.1 u) :=
      fun k => by
        have : φ.smulRight u * linMap k.1 = (φ ∘ₗ linMap k.1).smulRight u := rfl
        rw [this, LinearMap.trace_smulRight]; rfl
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, h2, LinearMap.smulRight_apply, map_smul] at h1 ⊢
    rw [h1, smul_smul]
    congr 1
    ring
  have hy : y = ∑ i, ((Module.finBasis ℂ V).coord i).smulRight (y (Module.finBasis ℂ V i)) := by
    ext v
    conv_lhs => rw [← (Module.finBasis ℂ V).sum_repr v, map_sum]
    simp
  rw [hy]
  simp only [Finset.sum_mul, map_sum, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => key _ _

/-- **Burnside's theorem** for an irreducible finite group of unitary transformations: its elements
span the space of endomorphisms. -/
theorem span_linMaps_eq_top [Finite G] (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    Submodule.span ℂ (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) = ⊤ := by
  have := Fintype.ofFinite G
  have hc : (Fintype.card G : ℂ) / finrank ℂ V ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr finrank_pos.ne')
  refine eq_top_iff.mpr fun y _ => ?_
  rw [← inv_smul_smul₀ hc y, ← sum_trace_smul hirr]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (k⁻¹ : G).2, rfl⟩))

/-- Let `G` be irreducible and finite, and let `y` and `z` be endomorphisms such that
`tr(k⁻¹ z) = tr(y k)` for all `k ∈ G`. Then `tr(y z)` is a positive rational multiple of the sum
of the squares of the `tr(y k)`. -/
theorem sum_trace_sq [Fintype G] (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    {y z : End ℂ V} (hyz : ∀ k : G, LinearMap.trace ℂ V (linMap (k⁻¹ : G).1 * z) =
      LinearMap.trace ℂ V (y * linMap k.1)) :
    (finrank ℂ V : ℂ) * ∑ k : G, LinearMap.trace ℂ V (y * linMap k.1) ^ 2 =
      Fintype.card G * LinearMap.trace ℂ V (y * z) := by
  have h1 := congrArg (fun x => LinearMap.trace ℂ V (x * z)) (sum_trace_smul hirr y)
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, hyz, smul_eq_mul] at h1
  have hn : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  simp only [pow_two]
  rw [h1]
  field_simp

end Schur

/-! ### The ring of entries -/

section EntryRing

variable {a : V}

/-- The product of two entries `⟨a, y a⟩` and `⟨a, x a⟩` is an entry. -/
theorem qinner_apply_apply (hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v)) {x y : End ℂ V}
    (hx : x ∈ spanAlg K G) :
    J.qinner a (x (qrankOne J a a (y a))) = J.qinner a (y a) * J.qinner a (x a) := by
  rw [qrankOne_apply, map_qsmul J x (hxJ x hx), qinner_qsmul_right]

/-- The *ring of entries*: the quaternions `⟨a, x a⟩` for `x` in the algebra spanned by `G` over
`K`. -/
noncomputable def entryRing (ha : ‖a‖ = 1) (hf : qrankOne J a a ∈ spanAlg K G)
    (hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v)) : Subring ℍ where
  carrier := {q | ∃ x ∈ spanAlg K G, J.qinner a (x a) = q}
  one_mem' := ⟨1, one_mem _, by rw [one_apply_eq_self, qinner_self, ha]; simp⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, by rw [LinearMap.add_apply, qinner_add_right]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, neg_mem hx, by rw [LinearMap.neg_apply, qinner_neg_right]⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨y * (qrankOne J a a * x), mul_mem hy (mul_mem hf hx), qinner_apply_apply hxJ hy⟩

theorem mem_entryRing {ha : ‖a‖ = 1} {hf : qrankOne J a a ∈ spanAlg K G}
    {hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v)} {q : ℍ} :
    q ∈ entryRing ha hf hxJ ↔ ∃ x ∈ spanAlg K G, J.qinner a (x a) = q := Iff.rfl

/-- The orbit of a nonzero vector under an irreducible group spans `V`. -/
theorem span_orbit_eq_top (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {v : V}
    (hv : v ≠ 0) : Submodule.span ℂ {w | ∃ g ∈ G, w = g v} = ⊤ := by
  refine (hirr _ ?_).resolve_left fun h => hv ?_
  · rintro _ ⟨g, hg, rfl⟩
    rw [Submodule.map_span_le]
    rintro _ ⟨h, hh, rfl⟩
    exact Submodule.subset_span ⟨g * h, G.mul_mem hg hh, rfl⟩
  · have : v ∈ Submodule.span ℂ {w | ∃ g ∈ G, w = g v} :=
      Submodule.subset_span ⟨1, G.one_mem, rfl⟩
    rwa [h, Submodule.mem_bot] at this

/-- For an irreducible group `G` and `v ≠ 0` there is a `g ∈ G` with `⟪J v, g v⟫ ≠ 0`. -/
theorem exists_inner_map_ne_zero (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) {v : V}
    (hv : v ≠ 0) : ∃ g ∈ G, ⟪J v, g v⟫_ℂ ≠ 0 := by
  by_contra! h
  have h1 : ∀ w ∈ Submodule.span ℂ {w | ∃ g ∈ G, w = g v}, ⟪J v, w⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨g, hg, rfl⟩ := hw; exact h g hg
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h2 := h1 (J v) (span_orbit_eq_top hirr hv ▸ Submodule.mem_top)
  rw [J.inner_map_map, inner_self_eq_zero] at h2
  exact hv h2

/-- For a quaternion `u ≠ 0` with real part zero there is a quaternion `q ≠ 0` such that `q d q̄` is
a complex number for every quaternion `d` commuting with `u`. -/
theorem _root_.DefiniteQuaternionAlgebra.exists_conj_snd_eq_zero {u : ℍ} (hu0 : u ≠ 0)
    (hure : u.re = 0) :
    ∃ q : ℍ, q ≠ 0 ∧ ∀ d, d * u = u * d → snd (q * d * star q) = 0 := by
  let I : ℍ := ⟨0, 1, 0, 0⟩
  have hsnd : ∀ p : ℍ, I * p = p * I → snd p = 0 := fun p hp => by
    have h1 := congrArg (·.imJ) hp
    have h2 := congrArg (·.imK) hp
    simp [I] at h1 h2
    apply Complex.ext
    · change p.imJ = 0; linarith
    · change p.imK = 0; linarith
  have hI : I * I = -1 := by ext <;> simp [I]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have huu : u * u = -((‖u‖ : ℍ) * (‖u‖ : ℍ)) := by
    have h1 : star u = -u := by ext <;> simp [hure]
    have h2 := self_mul_star u
    rw [h1, mul_neg, normSq_eq_norm_mul_self] at h2
    rw [← Quaternion.coe_mul, ← h2, neg_neg]
  have hcomm : ∀ p : ℍ, (‖u‖ : ℍ) * p = p * ‖u‖ := fun p => coe_commutes _ _
  by_cases hq : (‖u‖ : ℍ) - I * u = 0
  · refine ⟨1, one_ne_zero, fun d hd => ?_⟩
    rw [one_mul, star_one, mul_one]
    refine hsnd d ?_
    have h1 : u = -((‖u‖ : ℍ) * I) := by
      have h2 : I * (I * u) = I * ‖u‖ := by rw [← sub_eq_zero.mp hq]
      rw [← mul_assoc, hI, neg_one_mul, ← hcomm] at h2
      rw [← h2, neg_neg]
    rw [h1, mul_neg, neg_mul, neg_inj, ← mul_assoc, ← hcomm, mul_assoc, mul_assoc] at hd
    exact (mul_left_cancel₀ (fun h => hn (coe_injective h)) hd).symm
  · set q := (‖u‖ : ℍ) - I * u with hqdef
    have hqu : q * u = (‖u‖ : ℍ) * (I * q) := by
      have h1 : I * q = ‖u‖ * I + u := by
        rw [hqdef, mul_sub, ← mul_assoc, hI, ← hcomm]; noncomm_ring
      rw [h1, hqdef, sub_mul, mul_assoc, huu, mul_add, mul_neg, sub_neg_eq_add, ← mul_assoc I,
        ← hcomm, ← hcomm I]
      abel
    have hqs : star q * I = (‖u‖ : ℍ)⁻¹ * (u * star q) := by
      have h1 := congrArg star hqu
      have h3 : star u = -u := by ext <;> simp [hure]
      have h4 : star I = -I := by ext <;> simp [I]
      rw [star_mul, star_mul, star_mul, h3, h4, star_coe, ← hcomm, neg_mul, mul_neg, mul_neg,
        neg_inj] at h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (fun h => hn (coe_injective h)), one_mul]
    have hIq : I * q = (‖u‖ : ℍ)⁻¹ * (q * u) := by
      rw [hqu, ← mul_assoc, inv_mul_cancel₀ (fun h => hn (coe_injective h)), one_mul]
    have hcomm' : ∀ p : ℍ, (‖u‖ : ℍ)⁻¹ * p = p * (‖u‖ : ℍ)⁻¹ := fun p => by
      rw [← coe_inv]; exact coe_commutes _ _
    refine ⟨q, hq, fun d hd => hsnd _ ?_⟩
    rw [mul_assoc q d, mul_assoc q, mul_assoc d, hqs, ← mul_assoc I, hIq, ← mul_assoc d,
      ← hcomm', mul_assoc _ d, ← mul_assoc d, hd, ← mul_assoc q, ← hcomm']
    noncomm_ring

/-- For a quaternion `u ≠ 0` with real part zero there is a unit quaternion `q` such that `q d q̄`
is a complex number for every quaternion `d` commuting with `u`. -/
theorem _root_.DefiniteQuaternionAlgebra.exists_unit_conj_snd_eq_zero {u : ℍ} (hu0 : u ≠ 0)
    (hure : u.re = 0) :
    ∃ q : ℍ, normSq q = 1 ∧ ∀ d, d * u = u * d → snd (q * d * star q) = 0 := by
  obtain ⟨q, hq, h⟩ := exists_conj_snd_eq_zero hu0 hure
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hsnd : ∀ (r : ℝ) (p : ℍ), snd p = 0 → snd (r • p) = 0 := fun r p hp => by
    have h1 : p.imJ = 0 := congrArg Complex.re hp
    have h2 : p.imK = 0 := congrArg Complex.im hp
    apply Complex.ext
    · change (r • p).imJ = 0; simp [h1]
    · change (r • p).imK = 0; simp [h2]
  refine ⟨‖q‖⁻¹ • q, ?_, fun d hd => ?_⟩
  · rw [normSq_eq_norm_mul_self, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, mul_one]
  · rw [Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    exact hsnd _ _ (hsnd _ _ (h d hd))

/-- **The ring of entries is a quaternion algebra.** If `G` acts irreducibly on `V`, then the ring
of entries satisfies the conditions of `DefiniteQuaternionAlgebra.IsQuaternionForm`. -/
theorem isQuaternionForm_entryRing [FiniteDimensional ℂ V] (hK : ∀ x ∈ K, x.im = 0)
    (htr : ∀ g ∈ G, LinearMap.trace ℂ V (linMap g) ∈ K)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (ha : ‖a‖ = 1)
    (hf : qrankOne J a a ∈ spanAlg K G) (hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v)) :
    IsQuaternionForm K (entryRing ha hf hxJ) where
  im_eq_zero := hK
  coe_mem c hc := ⟨algebraMap K _ ⟨c, hc⟩, Subalgebra.algebraMap_mem _ _, by
    rw [algebraMap_apply_eq]
    refine ext_fst_snd ?_ ?_
    · rw [fst_qinner, fst_ofReal, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]
      apply Complex.ext <;> simp [hK c hc]
    · rw [snd_qinner, snd_ofReal, inner_smul_right, ← inner_conj_symm, J.inner_self_map]; simp⟩
  star_mem := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_adjoint_mem_spanAlg hK hx
    exact ⟨y, hy, by rw [← qinner_adjoint (hxJ x hx) hxy, qinner_comm]⟩
  re_mem := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := trace_mem_of_mem_spanAlg htr (mul_mem hx hf)
    rw [mul_qrankOne (hxJ x hx), trace_qrankOne] at h1
    have h2 := K.mul_mem (K.inv_mem (natCast_mem K 2)) h1
    convert h2 using 1
    push_cast
    ring
  exists_not_commute := by
    by_contra! h
    obtain ⟨u, hu0, hure, hu⟩ : ∃ u : ℍ, u ≠ 0 ∧ u.re = 0 ∧
        ∀ d ∈ entryRing ha hf hxJ, d * u = u * d := by
      by_cases hr : ∀ d ∈ entryRing ha hf hxJ, d = (d.re : ℍ)
      · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => one_ne_zero (congrArg (·.imI) h0 : (1 : ℝ) = 0), rfl,
          fun d hd => ?_⟩
        rw [hr d hd]; exact coe_commutes _ _
      · push Not at hr
        obtain ⟨d₀, hd₀, hne⟩ := hr
        refine ⟨d₀ - (d₀.re : ℍ), sub_ne_zero.mpr hne, by simp, fun d hd => ?_⟩
        rw [mul_sub, sub_mul, h d hd d₀ hd₀, coe_commutes]
    obtain ⟨q, hq0, hq⟩ := exists_conj_snd_eq_zero hu0 hure
    have hne : J.qsmul q a ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_qsmul, ha, mul_one]; exact norm_ne_zero_iff.mpr hq0
    obtain ⟨g, hg, hgne⟩ := exists_inner_map_ne_zero (J := J) hirr hne
    refine hgne ?_
    have hgJ : ∀ v, J (g v) = g (J v) := hxJ _ (linMap_mem_spanAlg hg)
    rw [← snd_qinner, map_qsmul J g hgJ, qinner_qsmul_left, qinner_qsmul_right]
    exact hq _ (hu _ ⟨_, linMap_mem_spanAlg hg, rfl⟩)

/-- **The norm form is totally positive.** If `G` is finite and irreducible, then every embedding of
`K` into `ℝ` maps the norms of the nonzero entries to positive numbers. -/
theorem normSq_pos_of_mem_entryRing [FiniteDimensional ℂ V] [Finite G]
    (htr : ∀ g ∈ G, LinearMap.trace ℂ V (linMap g) ∈ K)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (ha : ‖a‖ = 1)
    (hf : qrankOne J a a ∈ spanAlg K G) (hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v))
    (σ : K →+* ℝ) {q : ℍ} (hq : q ∈ entryRing ha hf hxJ) (hq0 : q ≠ 0)
    (hqK : ((normSq q : ℝ) : ℂ) ∈ K) : 0 < σ ⟨_, hqK⟩ := by
  have := Fintype.ofFinite G
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have : Nontrivial V := ⟨a, 0, ha0⟩
  obtain ⟨x, hx, rfl⟩ := hq
  set q := J.qinner a (x a) with hqdef
  -- `y v = ⟨a, v⟩ q a` with adjoint `z v = ⟨q a, v⟩ a`.
  have hy : qrankOne J a (J.qsmul q a) ∈ spanAlg K G := by
    have h1 := mul_mem hf (mul_mem hx hf)
    rwa [mul_qrankOne (hxJ x hx), mul_qrankOne (hxJ _ hf), qrankOne_apply] at h1
  set w := J.qsmul q a with hw
  have hww : J.qinner w w = ((normSq q : ℝ) : ℍ) := by
    rw [qinner_self, hw, norm_qsmul, ha, mul_one, normSq_eq_norm_mul_self, pow_two]
  have hkJ : ∀ k : G, ∀ v, J (linMap k.1 v) = linMap k.1 (J v) := fun k =>
    hxJ _ (linMap_mem_spanAlg k.2)
  have hyk : ∀ k : G, LinearMap.trace ℂ V (qrankOne J a w * linMap k.1) =
      ((2 * (J.qinner a (k.1 w)).re : ℝ) : ℂ) := fun k => by
    rw [LinearMap.trace_mul_comm, mul_qrankOne (hkJ k), trace_qrankOne]; rfl
  have hsq := sum_trace_sq hirr (y := qrankOne J a w) (z := qrankOne J w a) fun k => by
    rw [hyk, mul_qrankOne (hkJ k⁻¹), trace_qrankOne, J.qinner_comm]
    have h1 : J.qinner (linMap (k⁻¹ : G).1 a) w = J.qinner a (k.1 w) := by
      rw [← J.qinner_map (hkJ k)]
      congr 1
      exact k.1.apply_symm_apply a
    rw [h1, re_star]
  rw [mul_qrankOne (hxJ _ hy), qrankOne_apply, J.qinner_self, ha, trace_qrankOne] at hsq
  have h1q : J.qsmul ((1 ^ 2 : ℝ) : ℍ) w = w := by simp
  rw [h1q, hww, re_coe] at hsq
  -- All terms lie in `K`.
  have htK : ∀ k : G, LinearMap.trace ℂ V (qrankOne J a w * linMap k.1) ∈ K := fun k =>
    trace_mem_of_mem_spanAlg htr (mul_mem hy (linMap_mem_spanAlg k.2))
  have hsqK : ((finrank ℂ V : ℕ) : K) * ∑ k : G, (⟨_, htK k⟩ : K) ^ 2 =
      (Fintype.card G : K) * (2 * ⟨_, hqK⟩) := by
    apply Subtype.ext
    push_cast
    rw [hsq, show ((2 : K) : ℂ) = 2 from rfl]
    push_cast
    ring
  have h2 := congrArg σ hsqK
  simp only [map_mul, map_natCast, map_sum, map_pow, map_ofNat] at h2
  have h3 : 0 ≤ (finrank ℂ V : ℝ) * ∑ k : G, σ ⟨_, htK k⟩ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rw [h2] at h3
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have h4 : 0 ≤ σ ⟨_, hqK⟩ := by
    have := nonneg_of_mul_nonneg_right h3 hG
    linarith
  refine lt_of_le_of_ne h4 (Ne.symm fun h => hq0 ?_)
  have h5 := (map_eq_zero_iff σ σ.injective).mp h
  have h6 := congrArg Subtype.val h5
  exact normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp h6)

/-- **A basis with entries in the quaternion algebra.** If `G` acts irreducibly on `V` and
`dim_ℂ V = 2n`, then `V` has a basis over `ℍ` with `n` elements in which every element of the
algebra spanned by `G` has its matrix entries in the ring of entries. -/
theorem exists_basis_repr_mem_entryRing [FiniteDimensional ℂ V] (hK : ∀ x ∈ K, x.im = 0)
    (htr : ∀ g ∈ G, LinearMap.trace ℂ V (linMap g) ∈ K)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (ha : ‖a‖ = 1)
    (hf : qrankOne J a a ∈ spanAlg K G) (hxJ : ∀ x ∈ spanAlg K G, ∀ v, J (x v) = x (J v)) {n : ℕ}
    (hn : finrank ℂ V = 2 * n) :
    letI := J.toModule
    ∃ b : Basis (Fin n) ℍ V, ∀ x ∈ spanAlg K G, ∀ i j,
      b.repr (x (b j)) i ∈ entryRing ha hf hxJ := by
  let _ := J.toModule
  have hsmul : ∀ (q : ℍ) (v : V), q • v = J.qsmul q v := fun q v => rfl
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hspan : Submodule.span ℍ {w | ∃ g ∈ G, w = g a} = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v ∈ Submodule.span ℂ {w | ∃ g ∈ G, w = g a} :=
      span_orbit_eq_top hirr ha0 ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span hw
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul c x _ hx => rw [← J.coe_smul]; exact Submodule.smul_mem _ _ (hx trivial)
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℍ {w | ∃ g ∈ G, w = g a}
  let b₀ : Basis B ℍ V := Basis.mk hBli (by rw [Subtype.range_coe, hBspan, hspan])
  have hfinH : Module.Finite ℍ V := by
    let _ := QuaternionicStructure.complexModule
    have _ := J.isScalarTower
    exact Module.Finite.of_restrictScalars_finite ℂ ℍ V
  have : Finite B := Module.Finite.finite_basis b₀
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = n := by
    have h1 := J.finrank_eq
    rw [hn, finrank_eq_card_basis b₀] at h1
    omega
  let b := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  have hb : ∀ j, ∃ g ∈ G, b j = g a := fun j => by
    have : b j = ((Fintype.equivFinOfCardEq hcard).symm j : V) := by
      simp [b, b₀]
    rw [this]; exact hBsub (Subtype.coe_prop _)
  refine ⟨b, fun x hx i j => ?_⟩
  obtain ⟨l, hlD, hlid, hlmul⟩ :=
    (isQuaternionForm_entryRing hK htr hirr ha hf hxJ).exists_projection
  obtain ⟨g, hg, hgj⟩ := hb j
  set v := x (b j) with hv
  have hφv : ∀ h ∈ G, J.qinner a (h v) ∈ entryRing ha hf hxJ := fun h hh =>
    ⟨linMap h * (x * linMap g), mul_mem (linMap_mem_spanAlg hh) (mul_mem hx
      (linMap_mem_spanAlg hg)), by rw [hv, hgj]; rfl⟩
  have hφb : ∀ h ∈ G, ∀ i, J.qinner a (h (b i)) ∈ entryRing ha hf hxJ := fun h hh i => by
    obtain ⟨g', hg', hi⟩ := hb i
    exact ⟨linMap h * linMap g', mul_mem (linMap_mem_spanAlg hh) (linMap_mem_spanAlg hg'), by
      rw [hi]; rfl⟩
  have hsum : ∀ h ∈ G, ∀ c : Fin n → ℍ, J.qinner a (h (∑ i, c i • b i)) =
      ∑ i, c i * J.qinner a (h (b i)) := fun h hh c => by
    have hhJ : ∀ v, J (h v) = h (J v) := hxJ _ (linMap_mem_spanAlg hh)
    let F : V →+ ℍ := { toFun := fun v => J.qinner a (h v), map_zero' := by simp,
                        map_add' := fun u v => by rw [map_add, qinner_add_right] }
    change F _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change J.qinner a (h (c i • b i)) = _
    rw [hsmul, map_qsmul J h hhJ, qinner_qsmul_right]
  -- The coefficients of `v` are fixed by the projection onto the ring of entries.
  have h0 : v = ∑ i, l (b.repr v i) • b i := by
    rw [← sub_eq_zero]
    set u := v - ∑ i, l (b.repr v i) • b i with hu
    have hu0 : ∀ h ∈ G, J.qinner a (h u) = 0 := fun h hh => by
      rw [hu, map_sub, qinner_sub_right, hsum h hh, sub_eq_zero, ← hlid _ (hφv h hh)]
      conv_lhs => rw [← b.sum_repr v, hsum h hh, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hlmul _ (hφb h hh i) _).1
    have h1 : ∀ w ∈ Submodule.span ℂ {w | ∃ g ∈ G, w = g a}, ⟪w, u⟫_ℂ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨h, hh, rfl⟩ := hw
        have h2 := congrArg fst (hu0 h⁻¹ (G.inv_mem hh))
        rw [fst_qinner, fst_zero, ← h.inner_map_map] at h2
        rw [← h2]
        congr 1
        exact (h.apply_symm_apply u).symm
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (h1 u (span_orbit_eq_top hirr ha0 ▸ Submodule.mem_top))
  have h1 := congrArg (fun w => b.repr w i) h0
  simp only [b.repr_sum_self] at h1
  rw [h1]
  exact hlD _

end EntryRing

end SymplecticReflectionGroup
