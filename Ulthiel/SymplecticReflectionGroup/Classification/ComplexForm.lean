/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ReflectionOrders
public import Ulthiel.LinearAlgebra.UnitaryGroup.RankTwo

/-!
# Complex forms of root sets

Let `J` be a quaternionic structure on the unitary space `V`. A *complex form* of a set `R` of
vectors is a subspace `W` with `⟪J x, y⟫ = 0` for all `x, y ∈ W` which contains `a` or `J a`
for every `a ∈ R`. If `R` spans `V`, then `J W = Wᗮ`, so `W` is a Lagrangian subspace
(`SymplecticReflectionGroup.IsForm.mapSubmodule_eq`).

Let `G` be a group of unitary maps commuting with `J` and `R` a nonempty `G`-stable set of
nonzero vectors with a complex form `W`. Then `G` is imprimitive
(`SymplecticReflectionGroup.isImprimitive_of_isForm`). The translates `g W`, `g ∈ G`, are again
complex forms of `R`. If two complex forms agree on `a ∈ R` (they both contain `a`, or both
contain `J a`) and disagree on `d ∈ R`, then `a` and `d` are orthogonal as quaternionic vectors
(`SymplecticReflectionGroup.IsForm.qorth`). Group the vectors of `R` by their pattern of
agreement among the translates of `W`. If there is a single class, then every translate is `W`
or `Wᗮ`, and `G` permutes `{W, Wᗮ}`. Otherwise the spans of the classes, together with their
images under `J`, are mutually orthogonal and permuted by `G`.

Applied to the roots of the quaternionic reflections of `G` with a fixed eigenvalue, this shows
that these roots have no complex form if `G` acts primitively
(`SymplecticReflectionGroup.false_of_isForm_roots`). In the classification of the primitive
quaternionic reflection groups this disposes of the case in which the reflections of order
three can be chosen with complex angles only.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- A *complex form* of a set `R` of vectors: a subspace `W` with `⟪J x, y⟫ = 0` for `x, y ∈ W`
which contains `a` or `J a` for every `a ∈ R`. -/
def IsForm (J : QuaternionicStructure V) (R : Set V) (W : Submodule ℂ V) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, ⟪J x, y⟫_ℂ = 0) ∧ ∀ a ∈ R, a ∈ W ∨ J a ∈ W

/-- `a` and `d` are orthogonal as quaternionic vectors. -/
def QOrth (J : QuaternionicStructure V) (a d : V) : Prop := ⟪a, d⟫_ℂ = 0 ∧ ⟪J a, d⟫_ℂ = 0

theorem QOrth.symm {a d : V} (h : QOrth J a d) : QOrth J d a := by
  refine ⟨by rw [← inner_conj_symm, h.1, map_zero], ?_⟩
  have e := QuaternionicStructure.inner_map_map J d (J a)
  rwa [QuaternionicStructure.map_map, inner_neg_right, h.2, neg_eq_zero] at e

theorem QOrth.inner_map_right {a d : V} (h : QOrth J a d) : ⟪a, J d⟫_ℂ = 0 := by
  have := h.symm.2
  rw [← inner_conj_symm, this, map_zero]

theorem QOrth.inner_map_map {a d : V} (h : QOrth J a d) : ⟪J a, J d⟫_ℂ = 0 := by
  rw [QuaternionicStructure.inner_map_map, h.symm.1]

theorem map_ne_zero {a : V} (ha : a ≠ 0) : J a ≠ 0 := fun h => ha (by
  have := congrArg J h
  rw [QuaternionicStructure.map_map, J.toLinearMap.map_zero] at this
  exact neg_eq_zero.mp this)

theorem mem_map_iff (g : V ≃ₗᵢ[ℂ] V) {U : Submodule ℂ V} {x : V} :
    x ∈ U.map (linMap g) ↔ g.symm x ∈ U :=
  ⟨fun ⟨y, hy, h⟩ => by rw [← h]; simpa using hy, fun h => ⟨g.symm x, h, by simp⟩⟩

theorem mem_map_mul (g h : V ≃ₗᵢ[ℂ] V) (U : Submodule ℂ V) (e : V) :
    g e ∈ U.map (linMap h) ↔ e ∈ U.map (linMap (g⁻¹ * h)) := by
  rw [mem_map_iff, mem_map_iff]
  have : (g⁻¹ * h).symm e = h.symm (g e) := by
    rw [← LinearIsometryEquiv.coe_inv, mul_inv_rev, inv_inv, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, LinearIsometryEquiv.coe_inv]
  rw [this]

namespace IsForm

variable {R : Set V} {W : Submodule ℂ V}

theorem not_both (hW : IsForm J R W) {a : V} (ha0 : a ≠ 0) (ha : a ∈ W) (hJa : J a ∈ W) :
    False := by
  have := hW.1 a ha (J a) hJa
  rw [QuaternionicStructure.inner_map_map, inner_self_eq_zero] at this
  exact ha0 this

theorem mem_mapSubmodule (hW : IsForm J R W) {a : V} (ha : a ∈ R) (haW : a ∉ W) :
    a ∈ J.mapSubmodule W :=
  J.mem_mapSubmodule.mpr ((hW.2 a ha).resolve_left haW)

/-- An element `x` with `J x ∈ W` is orthogonal to `W`. -/
theorem inner_eq_zero (hW : IsForm J R W) {x w : V} (hx : J x ∈ W) (hw : w ∈ W) :
    ⟪w, x⟫_ℂ = 0 := by
  have h := hW.1 w hw (J x) hx
  rw [QuaternionicStructure.inner_map_map] at h
  rw [← inner_conj_symm, h, map_zero]

theorem inner_eq_zero' (hW : IsForm J R W) {x w : V} (hx : J x ∈ W) (hw : w ∈ W) :
    ⟪x, w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, hW.inner_eq_zero hx hw, map_zero]

/-- Two complex forms: a vector of `R` on which they agree is quaternionically orthogonal to a
vector of `R` on which they disagree. -/
theorem qorth {W₂ : Submodule ℂ V} (h₁ : IsForm J R W) (h₂ : IsForm J R W₂) {a d : V}
    (ha : a ∈ R) (hd : d ∈ R) (hag : a ∈ W ↔ a ∈ W₂) (hdg : ¬ (d ∈ W ↔ d ∈ W₂)) :
    QOrth J a d := by
  by_cases ha1 : a ∈ W
  · have ha2 := hag.mp ha1
    by_cases hd1 : d ∈ W
    · have hd2 : J d ∈ W₂ := (h₂.2 d hd).resolve_left fun h => hdg ⟨fun _ => h, fun _ => hd1⟩
      exact ⟨h₂.inner_eq_zero hd2 ha2, h₁.1 a ha1 d hd1⟩
    · have hd1' : J d ∈ W := (h₁.2 d hd).resolve_left hd1
      have hd2 : d ∈ W₂ := by_contra fun h => hdg ⟨fun h' => absurd h' hd1, fun h' => absurd h' h⟩
      exact ⟨h₁.inner_eq_zero hd1' ha1, h₂.1 a ha2 d hd2⟩
  · have ha1' : J a ∈ W := (h₁.2 a ha).resolve_left ha1
    have ha2' : J a ∈ W₂ := (h₂.2 a ha).resolve_left fun h => ha1 (hag.mpr h)
    by_cases hd1 : d ∈ W
    · have hd2 : J d ∈ W₂ := (h₂.2 d hd).resolve_left fun h => hdg ⟨fun _ => h, fun _ => hd1⟩
      exact ⟨h₁.inner_eq_zero' ha1' hd1, h₂.inner_eq_zero hd2 ha2'⟩
    · have hd1' : J d ∈ W := (h₁.2 d hd).resolve_left hd1
      have hd2 : d ∈ W₂ := by_contra fun h => hdg ⟨fun h' => absurd h' hd1, fun h' => absurd h' h⟩
      exact ⟨h₂.inner_eq_zero' ha2' hd2, h₁.inner_eq_zero hd1' ha1'⟩

/-- The image of a complex form under a unitary map commuting with `J` and preserving `R`. -/
theorem map (hW : IsForm J R W) {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x))
    (hgR : ∀ a ∈ R, g.symm a ∈ R) : IsForm J R (W.map (linMap g)) := by
  have hJs : ∀ x, J (g.symm x) = g.symm (J x) := fun x => g.injective (by
    rw [← hgJ, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply])
  refine ⟨fun x hx y hy => ?_, fun a ha => ?_⟩
  · rw [mem_map_iff] at hx hy
    have := hW.1 _ hx _ hy
    rwa [hJs, LinearIsometryEquiv.inner_map_map] at this
  · rw [mem_map_iff, mem_map_iff, ← hJs]
    exact hW.2 _ (hgR a ha)

variable [FiniteDimensional ℂ V]

theorem mapSubmodule_eq (hW : IsForm J R W) (hR : span ℂ R = ⊤) : J.mapSubmodule W = Wᗮ := by
  have hle : J.mapSubmodule W ≤ Wᗮ := fun x hx => by
    rw [Submodule.mem_orthogonal]
    exact fun w hw => hW.inner_eq_zero (J.mem_mapSubmodule.mp hx) hw
  have hsup : W ⊔ J.mapSubmodule W = ⊤ := by
    rw [eq_top_iff, ← hR, span_le]
    intro a ha
    by_cases haW : a ∈ W
    · exact mem_sup_left haW
    · exact mem_sup_right (hW.mem_mapSubmodule ha haW)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
  have h2 := W.finrank_add_finrank_orthogonal
  rw [hsup, finrank_top, QuaternionicStructure.finrank_mapSubmodule] at h1
  rw [QuaternionicStructure.finrank_mapSubmodule]
  omega

theorem finrank_orthogonal (hW : IsForm J R W) (hR : span ℂ R = ⊤) :
    finrank ℂ Wᗮ = finrank ℂ W := by
  rw [← hW.mapSubmodule_eq hR, QuaternionicStructure.finrank_mapSubmodule]

theorem eq_span (hW : IsForm J R W) (hR : span ℂ R = ⊤) : span ℂ {a | a ∈ R ∧ a ∈ W} = W := by
  have hle : span ℂ {a | a ∈ R ∧ a ∈ W} ≤ W := span_le.mpr fun a ha => ha.2
  have hsup : span ℂ {a | a ∈ R ∧ a ∈ W} ⊔ J.mapSubmodule W = ⊤ := by
    rw [eq_top_iff, ← hR, span_le]
    intro a ha
    by_cases haW : a ∈ W
    · exact mem_sup_left (subset_span ⟨ha, haW⟩)
    · exact mem_sup_right (hW.mem_mapSubmodule ha haW)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (span ℂ {a | a ∈ R ∧ a ∈ W})
    (J.mapSubmodule W)
  rw [hsup, finrank_top, hW.mapSubmodule_eq hR] at h1
  have h2 := W.finrank_add_finrank_orthogonal
  omega

end IsForm

variable [FiniteDimensional ℂ V]

/-- `a` and `d` have the same agreement pattern with respect to the translates `g W`, `g ∈ G`:
for all `g, h ∈ G`, the forms `g W` and `h W` agree on `a` if and only if they agree on `d`. -/
def PatRel (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (W : Submodule ℂ V) (a d : V) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, ((a ∈ W.map (linMap g) ↔ a ∈ W.map (linMap h)) ↔
    (d ∈ W.map (linMap g) ↔ d ∈ W.map (linMap h)))

/-- The span of the vectors `e`, `J e` with `e ∈ R` in the pattern class of `a`. -/
noncomputable def patSpan (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V))
    (W : Submodule ℂ V) (R : Set V) (a : V) : Submodule ℂ V :=
  span ℂ {v | ∃ e ∈ R, PatRel G W e a ∧ (e = v ∨ J e = v)}

/-- **Complex forms and imprimitivity.** Let `G` be a group of unitary maps commuting with `J`
and `R` a nonempty `G`-stable set of nonzero vectors. If `R` has a complex form, then `G` is
imprimitive. -/
theorem isImprimitive_of_isForm {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {R : Set V} (hR0 : ∀ a ∈ R, a ≠ 0)
    (hRne : R.Nonempty) (hRG : ∀ g ∈ G, ∀ a ∈ R, g a ∈ R) {W : Submodule ℂ V}
    (hW : IsForm J R W) : IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨a₀, ha₀⟩ := hRne
  have hsymm : ∀ g ∈ G, ∀ a ∈ R, g.symm a ∈ R := fun g hg a ha => by
    rw [← LinearIsometryEquiv.coe_inv]
    exact hRG _ (G.inv_mem hg) a ha
  -- `R` spans `V`.
  by_cases hspan : span ℂ R = ⊤
  swap
  · refine isImprimitive_of_map_eq (span ℂ R) ?_ hspan fun g hg => ?_
    · exact fun h => hR0 a₀ ha₀ ((span_eq_bot.mp h) a₀ ha₀)
    · rw [Submodule.map_span]
      congr 1
      ext v
      refine ⟨?_, fun hv => ⟨g.symm v, hsymm g hg v hv, g.apply_symm_apply v⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hRG g hg w hw
  have hforms : ∀ g ∈ G, IsForm J R (W.map (linMap g)) := fun g hg =>
    hW.map (hGJ g hg) (hsymm g hg)
  have hs1 : ∀ a, a ∈ W.map (linMap 1) ↔ a ∈ W := fun a => by
    rw [mem_map_iff]
    rfl
  have hrefl : ∀ a, PatRel G W a a := fun a g _ h _ => Iff.rfl
  have hsymmr : ∀ a d, PatRel G W a d → PatRel G W d a := fun a d h g hg k hk =>
    (h g hg k hk).symm
  have htrans : ∀ a d e, PatRel G W a d → PatRel G W d e → PatRel G W a e :=
    fun a d e h1 h2 g hg k hk => (h1 g hg k hk).trans (h2 g hg k hk)
  have hqorth : ∀ a ∈ R, ∀ d ∈ R, ¬ PatRel G W a d → QOrth J a d := fun a ha d hd hn => by
    simp only [PatRel, not_forall] at hn
    obtain ⟨g, hg, k, hk, hgk⟩ := hn
    by_cases hA : a ∈ W.map (linMap g) ↔ a ∈ W.map (linMap k)
    · exact (hforms g hg).qorth (hforms k hk) ha hd hA fun h => hgk (iff_of_true hA h)
    · have hD : d ∈ W.map (linMap g) ↔ d ∈ W.map (linMap k) := by tauto
      exact ((hforms g hg).qorth (hforms k hk) hd ha hD hA).symm
  have hrelg : ∀ g ∈ G, ∀ e a, PatRel G W (g e) (g a) ↔ PatRel G W e a := fun g hg e a => by
    constructor
    · intro h k hk k' hk'
      have := h (g * k) (G.mul_mem hg hk) (g * k') (G.mul_mem hg hk')
      simpa only [mem_map_mul, inv_mul_cancel_left] using this
    · intro h k hk k' hk'
      have := h (g⁻¹ * k) (G.mul_mem (G.inv_mem hg) hk) (g⁻¹ * k')
        (G.mul_mem (G.inv_mem hg) hk')
      simpa only [mem_map_mul] using this
  by_cases hall : ∀ a ∈ R, ∀ d ∈ R, PatRel G W a d
  · -- One pattern class: `G` permutes `{W, Wᗮ}`.
    have hWbot : W ≠ ⊥ := fun h => by
      rcases hW.2 a₀ ha₀ with h' | h'
      · exact hR0 a₀ ha₀ ((Submodule.mem_bot ℂ).mp (h ▸ h'))
      · exact map_ne_zero (hR0 a₀ ha₀) ((Submodule.mem_bot ℂ).mp (h ▸ h'))
    have hWtop : W ≠ ⊤ := fun h =>
      hW.not_both (hR0 a₀ ha₀) (h ▸ mem_top) (h ▸ mem_top)
    refine isImprimitive_of_pair W hWbot hWtop fun g hg => ?_
    by_cases hA : a₀ ∈ W.map (linMap 1) ↔ a₀ ∈ W.map (linMap g)
    · left
      have hd : ∀ d ∈ R, (d ∈ W ↔ d ∈ W.map (linMap g)) := fun d hd => by
        have := (hall a₀ ha₀ d hd 1 G.one_mem g hg).mp hA
        rwa [hs1] at this
      have e1 := (hforms g hg).eq_span hspan
      have e2 := hW.eq_span hspan
      rw [← e1]
      conv_rhs => rw [← e2]
      congr 1
      ext d
      exact ⟨fun h => ⟨h.1, (hd d h.1).mpr h.2⟩, fun h => ⟨h.1, (hd d h.1).mp h.2⟩⟩
    · right
      have hd : ∀ d ∈ R, ¬ (d ∈ W ↔ d ∈ W.map (linMap g)) := fun d hd h => by
        apply hA
        rw [hall a₀ ha₀ d hd 1 G.one_mem g hg, hs1]
        exact h
      have hle : W.map (linMap g) ≤ Wᗮ := by
        rw [← (hforms g hg).eq_span hspan, span_le, ← hW.mapSubmodule_eq hspan]
        rintro d ⟨hdR, hdg⟩
        exact hW.mem_mapSubmodule hdR fun h => hd d hdR (iff_of_true h hdg)
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [LinearEquiv.finrank_map_eq, hW.finrank_orthogonal hspan]
  · -- Several pattern classes: their spans form a system of imprimitivity.
    simp only [not_forall] at hall
    obtain ⟨a, ha, d, hd, had⟩ := hall
    have hmem : ∀ a ∈ R, a ∈ patSpan J G W R a := fun a ha =>
      subset_span ⟨a, ha, hrefl a, Or.inl rfl⟩
    have horth : ∀ a ∈ R, ∀ d ∈ R, ¬ PatRel G W a d →
        patSpan J G W R a ≤ (patSpan J G W R d)ᗮ := fun a ha d hd hn => by
      refine Submodule.isOrtho_span.mpr ?_
      rintro _ ⟨e, he, hea, rfl | rfl⟩ _ ⟨f, hf, hfd, rfl | rfl⟩ <;>
      · have hq : QOrth J e f := hqorth e he f hf fun h =>
          hn (htrans _ _ _ (hsymmr _ _ hea) (htrans _ _ _ h hfd))
        first
        | exact hq.1
        | exact hq.inner_map_right
        | exact hq.2
        | exact hq.inner_map_map
    have hcls_eq : ∀ a d, PatRel G W a d → patSpan J G W R a = patSpan J G W R d :=
      fun a d h => by
        unfold patSpan
        congr 1
        ext v
        exact ⟨fun ⟨e, he, hea, hv⟩ => ⟨e, he, htrans _ _ _ hea h, hv⟩,
          fun ⟨e, he, hed, hv⟩ => ⟨e, he, htrans _ _ _ hed (hsymmr _ _ h), hv⟩⟩
    have hcls_map : ∀ g ∈ G, ∀ a,
        (patSpan J G W R a).map (linMap g) = patSpan J G W R (g a) := fun g hg a => by
      unfold patSpan
      rw [Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨w, ⟨e, he, hea, rfl | rfl⟩, rfl⟩
        · exact ⟨g e, hRG g hg e he, (hrelg g hg e a).mpr hea, Or.inl rfl⟩
        · exact ⟨g e, hRG g hg e he, (hrelg g hg e a).mpr hea, Or.inr (hGJ g hg e)⟩
      · rintro ⟨f, hf, hfa, rfl | rfl⟩
        · refine ⟨g.symm f, ⟨g.symm f, hsymm g hg f hf, ?_, Or.inl rfl⟩, g.apply_symm_apply f⟩
          rw [← hrelg g hg, g.apply_symm_apply]
          exact hfa
        · refine ⟨J (g.symm f), ⟨g.symm f, hsymm g hg f hf, ?_, Or.inr rfl⟩, ?_⟩
          · rw [← hrelg g hg, g.apply_symm_apply]
            exact hfa
          · rw [linMap_apply, ← hGJ g hg, g.apply_symm_apply]
    have hne0 : ∀ a ∈ R, patSpan J G W R a ≠ ⊥ := fun a ha h =>
      hR0 a ha ((Submodule.mem_bot ℂ).mp (h ▸ hmem a ha))
    refine ⟨{U | ∃ a ∈ R, patSpan J G W R a = U}, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨patSpan J G W R a, ⟨a, ha, rfl⟩, patSpan J G W R d, ⟨d, hd, rfl⟩, fun h => ?_⟩
      have h1 := horth a ha d hd had (hmem a ha)
      rw [← h, Submodule.mem_orthogonal'] at h1
      exact hR0 a ha (inner_self_eq_zero.mp (h1 a (hmem a ha)))
    · rintro ⟨b, hb, h⟩
      exact hne0 b hb h
    · rintro _ ⟨b, hb, rfl⟩
      refine Disjoint.mono_right ?_ (patSpan J G W R b).orthogonal_disjoint
      refine sSup_le ?_
      rintro _ ⟨⟨c, hc, rfl⟩, hcb⟩
      exact horth c hc b hb fun h => hcb (hcls_eq c b h)
    · rw [eq_top_iff, ← hspan, span_le]
      intro b hb
      exact (le_sSup (s := {U | ∃ a ∈ R, patSpan J G W R a = U}) ⟨b, hb, rfl⟩) (hmem b hb)
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨g b, hRG g hg b hb, (hcls_map g hg b).symm⟩

/-- **Roots with a complex form.** Let `G` be a group of unitary maps commuting with `J` which
acts primitively on `V` and contains a quaternionic reflection with root `a` and eigenvalue `ζ`.
Then the roots of the reflections of `G` with eigenvalue `ζ` have no complex form. -/
theorem false_of_isForm_roots {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V} {ζ : ℂ}
    (hpa : IsQRoot J p a ζ) {W : Submodule ℂ V}
    (hW : IsForm J {b | ∃ q ∈ G, IsQRoot J q b ζ} W) : False := by
  refine hG (isImprimitive_of_isForm (R := {b | ∃ q ∈ G, IsQRoot J q b ζ}) hGJ ?_
    ⟨a, p, hp, hpa⟩ ?_ hW)
  · rintro b ⟨q, -, hqb⟩ hb
    have := hqb.1
    rw [hb, norm_zero] at this
    exact zero_ne_one this
  · rintro g hg b ⟨q, hq, hqb⟩
    refine ⟨g * q * g⁻¹, G.mul_mem (G.mul_mem hg hq) (G.inv_mem hg), ?_⟩
    have h := hqb.conj (hGJ g hg)
    have e : (⇑(g * q * g⁻¹) : V → V) = fun v => g (q (g.symm v)) := by
      funext v
      rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv]
      rfl
    rw [e]
    exact h

end SymplecticReflectionGroup
