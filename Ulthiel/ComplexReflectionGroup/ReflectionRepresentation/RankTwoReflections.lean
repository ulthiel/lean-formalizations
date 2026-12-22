/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.RankTwoGroups
public import Ulthiel.ComplexReflectionGroup.InvariantTheory.UnitarySteinberg
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# The number of reflections in a primitive group of rank two

Let `G` be a finite group of unitary transformations of `V` and `ℓ` a line in `V`. The elements of
`G` fixing `ℓᗮ` pointwise form a cyclic group `F_ℓ` (`ComplexReflectionGroup.fixer`), and its
elements different from `1` are the reflections in `G` with root line `ℓ`
(`ComplexReflectionGroup.mem_fixer_iff`).

Now let `V` have dimension `2` and `G` be primitive, with `|G| = N |Z|` as in
`UnitaryGroup.poleOrbits`. Root lines of reflections are poles. If the stabilizer of the pole `ℓ`
has order `d |Z|`, then `|F_ℓ|` divides `d`, and `|F_ℓ|` is constant on the orbit of `ℓ`, which has
`N / d` elements. Hence the number of reflections in `G` is `∑ (N / d) (|F_ℓ| - 1)`, summed over the
three orbits of poles (`ComplexReflectionGroup.ncard_reflections_eq`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### The pointwise stabilizer of a hyperplane -/

section Fixer

variable (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (ℓ : Submodule ℂ V)

/-- The elements of `G` fixing `ℓᗮ` pointwise. -/
def fixer : Subgroup G where
  carrier := {g | ∀ x ∈ ℓᗮ, (g : V ≃ₗᵢ[ℂ] V) x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh x hx => by
    change (g : V ≃ₗᵢ[ℂ] V) ((h : V ≃ₗᵢ[ℂ] V) x) = x
    rw [hh x hx, hg x hx]
  inv_mem' := fun {g} hg x hx => by
    change (g : V ≃ₗᵢ[ℂ] V).symm x = x
    conv_lhs => rw [← hg x hx]
    exact (g : V ≃ₗᵢ[ℂ] V).symm_apply_apply x

variable {G ℓ}

omit [FiniteDimensional ℂ V] in
theorem mem_fixer {g : G} : g ∈ fixer G ℓ ↔ ∀ x ∈ ℓᗮ, (g : V ≃ₗᵢ[ℂ] V) x = x := Iff.rfl

omit [FiniteDimensional ℂ V] in
theorem inner_apply_eq_zero {g : G} (hg : g ∈ fixer G ℓ) {u : V} (hu : u ∈ ℓᗮ) (y : V) :
    inner ℂ u ((g : V ≃ₗᵢ[ℂ] V) y) = inner ℂ u y := by
  conv_lhs => rw [← hg u hu]
  exact (g : V ≃ₗᵢ[ℂ] V).inner_map_map u y

theorem apply_mem_of_mem_fixer {g : G} (hg : g ∈ fixer G ℓ) {a : V} (ha : a ∈ ℓ) :
    (g : V ≃ₗᵢ[ℂ] V) a ∈ ℓ := by
  rw [← Submodule.orthogonal_orthogonal ℓ, Submodule.mem_orthogonal]
  intro u hu
  rw [inner_apply_eq_zero hg hu, Submodule.inner_left_of_mem_orthogonal ha hu]

theorem range_le_of_mem_fixer {g : G} (hg : g ∈ fixer G ℓ) :
    LinearMap.range (1 - linMap (g : V ≃ₗᵢ[ℂ] V)) ≤ ℓ := by
  rintro _ ⟨y, rfl⟩
  rw [← Submodule.orthogonal_orthogonal ℓ, Submodule.mem_orthogonal]
  intro u hu
  simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, inner_sub_right,
    inner_apply_eq_zero hg hu, sub_self]

/-- A line is spanned by a unit vector. -/
theorem exists_unit_of_finrank_eq_one (hℓ : finrank ℂ ℓ = 1) : ∃ a : V, ‖a‖ = 1 ∧ ℓ = ℂ ∙ a := by
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.mp hℓ
  have hv0 : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  have hn : (‖(v : V)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
  refine ⟨(‖(v : V)‖ : ℂ)⁻¹ • (v : V), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · have ha0 : (‖(v : V)‖ : ℂ)⁻¹ • (v : V) ≠ 0 := smul_ne_zero (inv_ne_zero hn) hv0
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ℓ.smul_mem _ v.2
    · rw [finrank_span_singleton ha0, hℓ]

/-- **The elements of the fixer are the reflections with root line `ℓ`.** -/
theorem mem_fixer_iff [Finite G] (hℓ : finrank ℂ ℓ = 1) {g : G} (hg1 : g ≠ 1) :
    g ∈ fixer G ℓ ↔
      IsReflection (linMap (g : V ≃ₗᵢ[ℂ] V)) ∧ LinearMap.range (1 - linMap (g : V ≃ₗᵢ[ℂ] V)) = ℓ := by
  obtain ⟨a, ha, rfl⟩ := exists_unit_of_finrank_eq_one hℓ
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  constructor
  · intro hg
    have hfin : IsOfFinOrder (g : V ≃ₗᵢ[ℂ] V) := by
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card G, Nat.card_pos, ?_⟩
      exact congrArg Subtype.val (pow_card_eq_one' (G := G) (x := g))
    have hr : IsReflection (linMap (g : V ≃ₗᵢ[ℂ] V)) := by
      refine isReflection_of_fix_ker (f := innerₛₗ ℂ a) (w := a) hfin
        (fun h => hg1 (Subtype.ext h)) ?_ fun x hx => hg x ?_
      · simp [ha]
      · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx
    refine ⟨hr, Submodule.eq_of_le_of_finrank_eq (range_le_of_mem_fixer hg) ?_⟩
    rw [hr.2, hℓ]
  · rintro ⟨hr, hrange⟩ x hx
    obtain ⟨b, hb, ζ, hζ, hrb, hfix⟩ := exists_root _ hr
    have hb' : b ∈ ℂ ∙ a := by
      rw [← hrange]
      refine ⟨(1 - ζ)⁻¹ • b, ?_⟩
      simp only [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, map_smul, hrb]
      rw [show b - ζ • b = (1 - ζ) • b by rw [sub_smul, one_smul], smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hζ.symm), one_smul]
    exact hfix x (Submodule.inner_right_of_mem_orthogonal hb' hx)

/-- A reflection with root line `ℓ` lies in the fixer. -/
theorem mem_fixer_of_isReflection [Finite G] (hℓ : finrank ℂ ℓ = 1) {g : G}
    (hr : IsReflection (linMap (g : V ≃ₗᵢ[ℂ] V)))
    (hrange : LinearMap.range (1 - linMap (g : V ≃ₗᵢ[ℂ] V)) = ℓ) : g ∈ fixer G ℓ := by
  by_cases hg1 : g = 1
  · rw [hg1]; exact (fixer G ℓ).one_mem
  · exact (mem_fixer_iff hℓ hg1).mpr ⟨hr, hrange⟩

/-- **The fixer is cyclic.** It acts faithfully on `ℓ` by scalars. -/
theorem isCyclic_fixer [Finite G] (hℓ : finrank ℂ ℓ = 1) : IsCyclic (fixer G ℓ) := by
  obtain ⟨a, ha, rfl⟩ := exists_unit_of_finrank_eq_one hℓ
  have haa : inner ℂ a a = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hga : ∀ g : fixer G (ℂ ∙ a), ((g : G) : V ≃ₗᵢ[ℂ] V) a =
      inner ℂ a (((g : G) : V ≃ₗᵢ[ℂ] V) a) • a := fun g => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (apply_mem_of_mem_fixer g.2 (Submodule.mem_span_singleton_self a))
    rw [← hc, inner_smul_right, haa, mul_one]
  let χ : fixer G (ℂ ∙ a) →* ℂ :=
    { toFun := fun g => inner ℂ a (((g : G) : V ≃ₗᵢ[ℂ] V) a)
      map_one' := haa
      map_mul' := fun g h => by
        change inner ℂ a (((g : G) : V ≃ₗᵢ[ℂ] V) (((h : G) : V ≃ₗᵢ[ℂ] V) a)) = _
        conv_lhs => rw [hga h]
        rw [map_smul, inner_smul_right, mul_comm] }
  refine isCyclic_of_injective_ringHom χ ((injective_iff_map_eq_one χ).mpr fun g hg => ?_)
  have hg' : ((g : G) : V ≃ₗᵢ[ℂ] V) a = a := by
    rw [hga g]; change χ g • a = a; rw [hg, one_smul]
  apply Subtype.ext; apply Subtype.ext
  ext v
  have hw : v - inner ℂ a v • a ∈ (ℂ ∙ a)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      haa, mul_one, sub_self]
  have := g.2 _ hw
  rw [map_sub, map_smul, hg'] at this
  simpa using this

omit [FiniteDimensional ℂ V] in
/-- Conjugation maps fixers to fixers. -/
theorem conj_mem_fixer {g x : G} (hx : x ∈ fixer G ℓ) :
    g * x * g⁻¹ ∈ fixer G (ℓ.map (linMap (g : V ≃ₗᵢ[ℂ] V))) := by
  intro y hy
  have hy' : (g⁻¹ : G).1 y ∈ ℓᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := (Submodule.mem_orthogonal _ _).mp hy ((g : V ≃ₗᵢ[ℂ] V) u) ⟨u, hu, rfl⟩
    rw [← (g : V ≃ₗᵢ[ℂ] V).inner_map_map]
    change inner ℂ ((g : V ≃ₗᵢ[ℂ] V) u) ((g : V ≃ₗᵢ[ℂ] V) ((g : V ≃ₗᵢ[ℂ] V).symm y)) = 0
    rwa [LinearIsometryEquiv.apply_symm_apply]
  change (g : V ≃ₗᵢ[ℂ] V) ((x : V ≃ₗᵢ[ℂ] V) ((g⁻¹ : G).1 y)) = y
  rw [hx _ hy']
  exact (g : V ≃ₗᵢ[ℂ] V).apply_symm_apply y

omit [FiniteDimensional ℂ V] in
theorem card_fixer_map (g : G) :
    Nat.card (fixer G (ℓ.map (linMap (g : V ≃ₗᵢ[ℂ] V)))) = Nat.card (fixer G ℓ) := by
  have hle : (fixer G ℓ).map (MulAut.conj g).toMonoidHom ≤
      fixer G (ℓ.map (linMap (g : V ≃ₗᵢ[ℂ] V))) := by
    rintro _ ⟨x, hx, rfl⟩; exact conj_mem_fixer hx
  have hge : fixer G (ℓ.map (linMap (g : V ≃ₗᵢ[ℂ] V))) ≤
      (fixer G ℓ).map (MulAut.conj g).toMonoidHom := by
    intro y hy
    refine ⟨g⁻¹ * y * g, ?_, by simp [mul_assoc]⟩
    have := conj_mem_fixer (g := g⁻¹) hy
    rwa [inv_inv, ← map_linMap_mul, show ((g⁻¹ : G) : V ≃ₗᵢ[ℂ] V) * g = 1 by
      rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one], map_linMap_one] at this
  rw [← le_antisymm hle hge]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

end Fixer

/-! ### Rank two -/

section RankTwo

variable (hV : finrank ℂ V = 2) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
include hV

theorem eq_one_of_mem_fixer_of_mem_scalars {ℓ : Submodule ℂ V} (hℓ : finrank ℂ ℓ = 1) {g : G}
    (hg : g ∈ fixer G ℓ) (hs : (g : V ≃ₗᵢ[ℂ] V) ∈ scalars) : g = 1 := by
  obtain ⟨c, hc⟩ := hs
  have h1 : finrank ℂ ℓᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal ℓ
    omega
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.mp h1
  have hx0 : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
  have hc1 : c = 1 := by
    have := hg x x.2
    rw [hc] at this
    have h0 : (c - 1) • (x : V) = 0 := by rw [sub_smul, this, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx0)
  apply Subtype.ext
  ext v
  rw [hc, hc1, one_smul]; rfl

omit hV in
theorem fixer_le_stabilizer (ℓ : poles G) :
    fixer G ℓ ≤ MulAction.stabilizer G ℓ := by
  intro g hg
  apply Subtype.ext
  rw [coe_smul_poles]
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.1.toLinearEquiv _)
  rintro _ ⟨a, ha, rfl⟩
  exact apply_mem_of_mem_fixer hg ha

/-- **The order of the fixer divides `d`** if the stabilizer of the pole has order `d |Z|`. -/
theorem card_fixer_dvd [Finite G] (ℓ : poles G) {d : ℕ}
    (hd : Nat.card (MulAction.stabilizer G ℓ) = d * Nat.card (scalars.subgroupOf G)) :
    Nat.card (fixer G ℓ) ∣ d := by
  have hℓ : finrank ℂ (ℓ : Submodule ℂ V) = 1 := ℓ.2.1
  set F := fixer G ℓ
  set Z := scalars.subgroupOf G
  have hcomm : ∀ (f : F) (z : Z), Commute (F.subtype f) (Z.subtype z) := fun f z =>
    Subtype.ext (commute_of_mem_scalars z.2 _).symm.eq
  let φ := MonoidHom.noncommCoprod F.subtype Z.subtype hcomm
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).mpr fun ⟨f, z⟩ h => ?_
    change (f : G) * (z : G) = 1 at h
    have hf : (f : G) = (z : G)⁻¹ := eq_inv_of_mul_eq_one_left h
    have hfs : ((f : G) : V ≃ₗᵢ[ℂ] V) ∈ scalars := by
      rw [hf]; exact scalars.inv_mem z.2
    have hf1 : f = 1 := Subtype.ext (eq_one_of_mem_fixer_of_mem_scalars hV hℓ f.2 hfs)
    have hz1 : z = 1 := by
      rw [hf1, OneMemClass.coe_one, one_mul] at h
      exact Subtype.ext h
    rw [hf1, hz1]; rfl
  have hle : φ.range ≤ MulAction.stabilizer G ℓ := by
    rintro _ ⟨⟨f, z⟩, rfl⟩
    exact Subgroup.mul_mem _ (fixer_le_stabilizer ℓ f.2) (scalars_le_stabilizer hV G ℓ z.2)
  have h := Subgroup.card_dvd_of_le hle
  rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod, hd] at h
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos h

omit hV in
/-- A generator of the fixer: a reflection whose order is the order of the fixer. -/
theorem exists_isReflection_orderOf [Finite G] (ℓ : poles G) (h1 : 1 < Nat.card (fixer G ℓ)) :
    ∃ r ∈ G, IsReflection (linMap r) ∧ LinearMap.range (1 - linMap r) = ℓ ∧
      orderOf r = Nat.card (fixer G ℓ) := by
  have hℓ : finrank ℂ (ℓ : Submodule ℂ V) = 1 := ℓ.2.1
  have := isCyclic_fixer (G := G) hℓ
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := fixer G ℓ)
  have hg1 : (g : G) ≠ 1 := by
    intro h
    have : g = 1 := Subtype.ext h
    rw [this, orderOf_one] at hg
    omega
  obtain ⟨hr, hrange⟩ := (mem_fixer_iff hℓ hg1).mp g.2
  refine ⟨(g : G), (g : G).2, hr, hrange, ?_⟩
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg]

omit hV in
/-- The order of a reflection with root line `ℓ` divides the order of the fixer. -/
theorem orderOf_dvd_card_fixer [Finite G] {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsReflection (linMap r)) {ℓ : Submodule ℂ V}
    (hrange : LinearMap.range (1 - linMap r) = ℓ) : orderOf r ∣ Nat.card (fixer G ℓ) := by
  have hℓ : finrank ℂ ℓ = 1 := hrange ▸ hr.2
  have hmem := mem_fixer_of_isReflection hℓ (g := ⟨r, hrG⟩) hr hrange
  have := orderOf_dvd_natCard (⟨⟨r, hrG⟩, hmem⟩ : fixer G ℓ)
  rwa [Subgroup.orderOf_mk, Subgroup.orderOf_mk] at this

omit hV [FiniteDimensional ℂ V] in
theorem ne_one_of_isReflection {g : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap g)) : g ≠ 1 := by
  rintro rfl
  have h := hr.2
  rw [show (1 : End ℂ V) - linMap 1 = 0 by ext; simp, LinearMap.range_zero, finrank_bot] at h
  exact zero_ne_one h

/-- **The number of reflections as a sum over the poles.** -/
theorem ncard_reflections_eq_sum [Finite G] [Fintype (poles G)] :
    {g | g ∈ G ∧ IsReflection (linMap g)}.ncard =
      ∑ ℓ : poles G, (Nat.card (fixer G ℓ) - 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set s : Finset G := Finset.univ.filter fun g => IsReflection (linMap (g : V ≃ₗᵢ[ℂ] V))
  have hR : {g | g ∈ G ∧ IsReflection (linMap g)} = Subtype.val '' (s : Set G) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, s]
    exact ⟨fun ⟨hg, hr⟩ => ⟨⟨g, hg⟩, hr, rfl⟩, fun ⟨x, hx, hxg⟩ => hxg ▸ ⟨x.2, hx⟩⟩
  rw [hR, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := fun g : G => LinearMap.range (1 - linMap (g : V ≃ₗᵢ[ℂ] V)))
      (t := Finset.univ.image fun ℓ : poles G => (ℓ : Submodule ℂ V)) ?_,
    Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hℓ : finrank ℂ (ℓ : Submodule ℂ V) = 1 := ℓ.2.1
    have hfib : s.filter (fun g : G => LinearMap.range (1 - linMap (g : V ≃ₗᵢ[ℂ] V)) = ℓ) =
        (Finset.univ.filter fun g : G => g ∈ fixer G ℓ).erase 1 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s]
      constructor
      · rintro ⟨hr, hrange⟩
        have hg1 : g ≠ 1 := fun h => ne_one_of_isReflection hr (congrArg Subtype.val h)
        exact ⟨hg1, (mem_fixer_iff hℓ hg1).mpr ⟨hr, hrange⟩⟩
      · rintro ⟨hg1, hg⟩
        exact (mem_fixer_iff hℓ hg1).mp hg
    rw [hfib, Finset.card_erase_of_mem (by simp),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro g hg
    exact Finset.mem_image.mpr ⟨⟨_, rootLine_mem_poles hV (Subgroup.mem_sup_left g.2)
      (Finset.mem_filter.mp hg).2⟩,
      Finset.mem_univ _, rfl⟩

/-- **The number of reflections in a primitive group of rank two.** With the three orbits of poles
of `UnitaryGroup.poleOrbits`, the number of reflections is `∑ |O| (|F_ℓ| - 1)`, where `ℓ` is a pole
in the orbit `O`. -/
theorem ncard_reflections_eq [Finite G]
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    ∃ t : ℕ, (t = 3 ∨ t = 4 ∨ t = 5) ∧
      Nat.card G = (if t = 3 then 12 else if t = 4 then 24 else 60) *
        Nat.card (scalars.subgroupOf G) ∧
      ∃ p₂ p₃ pₜ : poles G,
        Nat.card (MulAction.stabilizer G p₂) = 2 * Nat.card (scalars.subgroupOf G) ∧
        Nat.card (MulAction.stabilizer G p₃) = 3 * Nat.card (scalars.subgroupOf G) ∧
        Nat.card (MulAction.stabilizer G pₜ) = t * Nat.card (scalars.subgroupOf G) ∧
        (∀ ℓ : poles G, ℓ ∈ MulAction.orbit G p₂ ∨ ℓ ∈ MulAction.orbit G p₃ ∨
          ℓ ∈ MulAction.orbit G pₜ) ∧
        pₜ ∉ MulAction.orbit G p₃ ∧
        {g | g ∈ G ∧ IsReflection (linMap g)}.ncard =
          (MulAction.orbit G p₂).ncard * (Nat.card (fixer G p₂) - 1) +
          (MulAction.orbit G p₃).ncard * (Nat.card (fixer G p₃) - 1) +
          (MulAction.orbit G pₜ).ncard * (Nat.card (fixer G pₜ) - 1) := by
  classical
  obtain ⟨t, ht, hcard, p₂, p₃, pₜ, h₂, h₃, hₜ, hall, hnot⟩ := poleOrbits hV hG
  refine ⟨t, ht, hcard, p₂, p₃, pₜ, h₂, h₃, hₜ, hall, hnot, ?_⟩
  have : Finite (poles G) := (poles_finite hV G).to_subtype
  let _ : Fintype (poles G) := Fintype.ofFinite _
  have hz : 0 < Nat.card (scalars.subgroupOf G) := Nat.card_pos
  set φ : poles G → ℕ := fun ℓ => Nat.card (fixer G ℓ) - 1
  have hconst : ∀ {ℓ p : poles G}, ℓ ∈ MulAction.orbit G p → φ ℓ = φ p := by
    rintro ℓ p ⟨g, rfl⟩
    simp only [φ, coe_smul_poles, card_fixer_map]
  have hst : ∀ {ℓ p : poles G}, ℓ ∈ MulAction.orbit G p →
      Nat.card (MulAction.stabilizer G ℓ) = Nat.card (MulAction.stabilizer G p) :=
    fun h => card_stabilizer_of_mem_orbit h
  have hpt : ∀ ℓ : poles G, φ ℓ =
      (if ℓ ∈ MulAction.orbit G p₂ then φ p₂ else 0) +
      (if ℓ ∈ MulAction.orbit G p₃ then φ p₃ else 0) +
      (if ℓ ∈ MulAction.orbit G pₜ then φ pₜ else 0) := by
    intro ℓ
    rcases hall ℓ with h | h | h
    · have n3 : ℓ ∉ MulAction.orbit G p₃ := fun h' => by
        have := (hst h).symm.trans (hst h'); rw [h₂, h₃] at this
        have := Nat.eq_of_mul_eq_mul_right hz this; omega
      have nt : ℓ ∉ MulAction.orbit G pₜ := fun h' => by
        have := (hst h).symm.trans (hst h'); rw [h₂, hₜ] at this
        have := Nat.eq_of_mul_eq_mul_right hz this; omega
      simp only [h, n3, nt, ↓reduceIte, add_zero]; exact hconst h
    · have n2 : ℓ ∉ MulAction.orbit G p₂ := fun h' => by
        have := (hst h).symm.trans (hst h'); rw [h₂, h₃] at this
        have := Nat.eq_of_mul_eq_mul_right hz this; omega
      have nt : ℓ ∉ MulAction.orbit G pₜ := fun h' => hnot (by
        rw [← MulAction.orbit_eq_iff.mpr h]; exact MulAction.mem_orbit_symm.mp h')
      simp only [h, n2, nt, ↓reduceIte, add_zero, zero_add]; exact hconst h
    · have n2 : ℓ ∉ MulAction.orbit G p₂ := fun h' => by
        have := (hst h).symm.trans (hst h'); rw [h₂, hₜ] at this
        have := Nat.eq_of_mul_eq_mul_right hz this; omega
      have n3 : ℓ ∉ MulAction.orbit G p₃ := fun h' => hnot (by
        rw [← MulAction.orbit_eq_iff.mpr h']; exact MulAction.mem_orbit_symm.mp h)
      simp only [h, n2, n3, ↓reduceIte, zero_add]; exact hconst h
  have hsum : ∀ (O : Set (poles G)) (c : ℕ),
      ∑ ℓ : poles G, (if ℓ ∈ O then c else 0) = O.ncard * c := by
    intro O c
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
    congr 2
    ext; simp
  rw [ncard_reflections_eq_sum hV, Finset.sum_congr rfl fun ℓ _ => hpt ℓ, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hsum, hsum, hsum]

end RankTwo

end ComplexReflectionGroup
