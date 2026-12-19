/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.FrameRoots

/-!
# Roots in coordinates

Let `G` be a primitive symplectic reflection group on `V` with `dim_ℂ V > 4` and two roots at
angle `1/2`. By `SymplecticReflectionGroup.exists_bFrame_of_half` the roots contain a `B`-frame
`f₀, …, f_{k-1}`, `k ∈ {3, 4}`, which spans `V`. Every vector is then `∑ wᵢ fᵢ` for a unique
coordinate vector `w ∈ ℍᵏ`, and the roots become a set `S ⊆ ℍᵏ` with the following properties
(`SymplecticReflectionGroup.IsCoordSystem`): its elements have norm `1`; it is stable under left
multiplication by units and under the reflections `b ↦ b - 2 ⟨a, b⟩ a` with
`⟨a, b⟩ = ∑ bᵢ āᵢ`; the values `|⟨a, b⟩|²` are angles; it contains the unit vectors `eᵢ` and
the vectors `(eₗ + eₘ)/√2`; and it is not *complex*: there are no units `dᵢ` such that every
element of `S` has, up to a unit on the left, coordinates `wᵢ dᵢ` in `ℂ = ℝ + ℝi`
(`SymplecticReflectionGroup.exists_isCoordSystem_of_half`).

The last property comes from irreducibility. If the roots had complex coordinates with respect
to an orthonormal basis `g`, the span of the `gᵢ` over `ℂ` would be a proper subspace stable
under all reflections in roots (`SymplecticReflectionGroup.false_of_complex`).

Used for the case of two roots at angle `1/2` in the classification of the primitive groups with
`dim_ℂ V > 4` (`SymplecticReflectionGroup.classification_high`). The arguments are our own.
-/

@[expose] public section

open Module End Quaternion QuaternionicStructure Submodule UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Coordinate systems -/

/-- The quaternionic inner product `⟨a, b⟩ = ∑ bᵢ āᵢ` of coordinate vectors. -/
noncomputable def cinner {k : ℕ} (a b : Fin k → ℍ) : ℍ := ∑ i, b i * star (a i)

/-- The `i`-th unit vector of `ℍᵏ`. -/
def cbasis {k : ℕ} (i : Fin k) : Fin k → ℍ := fun j => if j = i then 1 else 0

/-- A quaternion lies in `ℂ = ℝ + ℝ i`. -/
def IsCx (q : ℍ) : Prop := q.imJ = 0 ∧ q.imK = 0

/-- The axioms of the coordinate vectors of the roots with respect to a spanning `B`-frame. -/
structure IsCoordSystem (k : ℕ) (S : Set (Fin k → ℍ)) : Prop where
  norm_eq : ∀ w ∈ S, ∑ i, normSq (w i) = 1
  smul_mem : ∀ w ∈ S, ∀ q : ℍ, normSq q = 1 → (fun i => q * w i) ∈ S
  refl_mem : ∀ a ∈ S, ∀ b ∈ S, (fun i => b i - 2 * cinner a b * a i) ∈ S
  angle : ∀ a ∈ S, ∀ b ∈ S, IsAngle (normSq (cinner a b))
  basis_mem : ∀ i, cbasis i ∈ S
  plus_mem : ∀ l m, l ≠ m → (fun j => isq * (cbasis l j + cbasis m j)) ∈ S
  not_complex : ¬ ∃ d : Fin k → ℍ, (∀ i, normSq (d i) = 1) ∧
    ∀ w ∈ S, ∃ q : ℍ, normSq q = 1 ∧ ∀ i, IsCx (q * w i * d i)
  support : ∀ w ∈ S, (∀ i, w i ≠ 0) ∨ (∃ l, normSq (w l) = 1 ∧ ∀ i, i ≠ l → w i = 0) ∨
    ∃ l m, l ≠ m ∧ normSq (w l) = 1 / 2 ∧ normSq (w m) = 1 / 2 ∧ ∀ i, i ≠ l → i ≠ m → w i = 0
  full_mem : ∃ w ∈ S, ∀ i, w i ≠ 0

/-! ### Complex coordinates give a stable subspace -/

theorem snd_eq_zero_iff (q : ℍ) : snd q = 0 ↔ IsCx q := by
  constructor
  · intro h
    exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  · rintro ⟨h1, h2⟩
    exact Complex.ext h1 h2

theorem IsCx.mul {p q : ℍ} (hp : IsCx p) (hq : IsCx q) : IsCx (p * q) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  constructor <;> simp [hp1, hp2, hq1, hq2]

theorem IsCx.add {p q : ℍ} (hp : IsCx p) (hq : IsCx q) : IsCx (p + q) :=
  ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩

theorem IsCx.star {q : ℍ} (hq : IsCx q) : IsCx (star q) := by
  obtain ⟨h1, h2⟩ := hq
  constructor <;> simp [h1, h2]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem qsmul_of_isCx {c : ℍ} (hc : IsCx c) (v : V) : J.qsmul c v = fst c • v := by
  rw [qsmul_def, (snd_eq_zero_iff c).mpr hc, zero_smul, add_zero]

/-- **Complex coordinates.** Let `G` act primitively with `dim_ℂ V > 4`, and let `g` be an
orthonormal basis. Not every root can have, up to a unit, coordinates in `ℂ` with respect to
`g`. -/
theorem false_of_complex [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {k : ℕ} [NeZero k] {g : Fin k → V}
    (hg : ∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J g v = v)
    (hroot : ∀ x ∈ roots2 J G, ∃ q : ℍ, normSq q = 1 ∧ ∀ i, IsCx (J.qinner (g i) (J.qsmul q x))) :
    False := by
  obtain ⟨hfin, hGJ, hgen⟩ := hG
  set Y : Submodule ℂ V := (span ℂ (Set.range fun i => J (g i)))ᗮ
  have hY : ∀ y, y ∈ Y ↔ ∀ i, IsCx (J.qinner (g i) y) := fun y => by
    simp only [Y, Submodule.mem_orthogonal]
    constructor
    · intro h i
      rw [← snd_eq_zero_iff, snd_qinner]
      exact h _ (subset_span ⟨i, rfl⟩)
    · intro h u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        rw [← snd_qinner, snd_eq_zero_iff]; exact h i
      · exact inner_zero_left _
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  -- inner products of vectors of `Y` lie in `ℂ`
  have hYY : ∀ b ∈ Y, ∀ y ∈ Y, IsCx (J.qinner b y) := by
    intro b hb y hy
    rw [← hspan b, fproj, qinner_fcomb_left]
    have : ∀ s : Finset (Fin k), IsCx (∑ i ∈ s, J.qinner (g i) y * star (J.qinner (g i) b)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [IsCx]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (((hY y).mp hy i).mul ((hY b).mp hb i).star).add ih
    exact this _
  have hYsmul : ∀ c : ℍ, IsCx c → ∀ b ∈ Y, J.qsmul c b ∈ Y := fun c hc b hb => by
    rw [qsmul_of_isCx hc]; exact Y.smul_mem _ hb
  -- the reflections preserve `Y`
  set S := {g | g ∈ G ∧ IsSymplecticReflection (linMap g)}
  have hSY : ∀ r ∈ S, ∀ y ∈ Y, r y ∈ Y := by
    rintro r ⟨hrG, hr⟩ y hy
    have h2 := orderOf_isSymplecticReflection_eq_two hprim hV hGJ hrG hr
    obtain ⟨a, ha, hra⟩ := exists_qproj_of_orderOf_eq_two (hGJ r hrG) hr h2
    obtain ⟨q, hq, hqa⟩ := hroot a ⟨ha, r, hrG, hra⟩
    have hbY : J.qsmul q a ∈ Y := (hY _).mpr hqa
    have hP : qproj J a y = J.qsmul (J.qinner (J.qsmul q a) y) (J.qsmul q a) := by
      rw [qproj_eq_qsmul, qinner_qsmul_left, ← mul_qsmul, mul_assoc, Quaternion.star_mul_self, hq,
        Quaternion.coe_one, mul_one]
    rw [hra, hP]
    refine Y.sub_mem hy (Y.smul_mem _ (hYsmul _ (hYY _ hbY y hy) _ hbY))
  obtain ⟨i₀⟩ : Nonempty (Fin k) := inferInstance
  have hg0 : g i₀ ∈ Y := (hY _).mpr fun i => by rw [hg]; split_ifs <;> simp [IsCx]
  have hJg0 : J (g i₀) ∉ Y := fun h => by
    have := (Submodule.mem_orthogonal _ _).mp h (J (g i₀)) (subset_span ⟨i₀, rfl⟩)
    rw [inner_self_eq_zero] at this
    exact frame_ne_zero hg i₀ (by simpa using congrArg J this)
  apply hprim
  refine isImprimitive_of_map_eq Y (fun h => frame_ne_zero hg i₀ ?_) (fun h => hJg0 ?_)
    (map_eq_of_closure hgen Y hSY)
  · rwa [h, Submodule.mem_bot] at hg0
  · rw [h]; exact Submodule.mem_top

/-! ### The coordinate system of the roots -/

section Transfer

variable {k : ℕ} {f : Fin k → V}

theorem fcomb_sub (u v : Fin k → ℍ) :
    fcomb J f (fun i => u i - v i) = fcomb J f u - fcomb J f v := by
  simp only [fcomb, sub_qsmul, Finset.sum_sub_distrib]

theorem fcomb_add (u v : Fin k → ℍ) :
    fcomb J f (fun i => u i + v i) = fcomb J f u + fcomb J f v := by
  simp only [fcomb, add_qsmul, Finset.sum_add_distrib]

theorem fcomb_cbasis (i : Fin k) : fcomb J f (cbasis i) = f i := by
  simp only [fcomb, cbasis]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_qsmul]) (by simp), ite_eq_left rfl,
    one_qsmul]

theorem qinner_fcomb_fcomb (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
    (a b : Fin k → ℍ) : J.qinner (fcomb J f a) (fcomb J f b) = cinner a b := by
  rw [qinner_fcomb_left, cinner]
  simp only [qinner_fcomb hf]

/-- **The roots in coordinates.** If `G` acts primitively with `dim_ℂ V > 4` and two roots have
angle `1/2`, then the roots contain a spanning `B`-frame `f` of three or four vectors, and the
coordinate vectors of the roots with respect to `f` form a coordinate system. -/
theorem exists_isCoordSystem_of_half [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hprim : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    {a b : V} (ha : a ∈ roots2 J G) (hb : b ∈ roots2 J G)
    (hab : normSq (J.qinner a b) = 1 / 2) :
    ∃ k, (k = 3 ∨ k = 4) ∧ ∃ f : Fin k → V,
      (∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) ∧ (∀ v, fproj J f v = v) ∧
      IsCoordSystem k {w | fcomb J f w ∈ roots2 J G} := by
  obtain ⟨k, hk, f, hf, hfR, hmax, hspan⟩ := exists_bFrame_of_half hG hprim hV ha hb hab
  have hR := isRootSystem_roots2 hG hprim hV
  have : NeZero k := ⟨by omega⟩
  have hcoord : ∀ x, x = fcomb J f fun i => J.qinner (f i) x := fun x => (hspan x).symm
  -- the coordinates of a root have full support, or the root is monomial
  have hsupp : ∀ x ∈ roots2 J G, (∀ i, J.qinner (f i) x ≠ 0) ∨
      ((∃ l, normSq (J.qinner (f l) x) = 1 ∧ ∀ i, i ≠ l → J.qinner (f i) x = 0) ∨
        ∃ l m, l ≠ m ∧ normSq (J.qinner (f l) x) = 1 / 2 ∧ normSq (J.qinner (f m) x) = 1 / 2 ∧
          ∀ i, i ≠ l → i ≠ m → J.qinner (f i) x = 0) := by
    intro x hx
    by_cases hs : ∀ l, normSq (J.qinner (f l) x) = 0 ∨ normSq (J.qinner (f l) x) = 1 / 2 ∨
        normSq (J.qinner (f l) x) = 1
    · right
      rcases hf.small_cases hR hfR (by omega) hmax hx hs with h | ⟨-, h⟩
      · have h0 : x = 0 := by
          rw [← hspan x, fproj, fcomb]
          exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_qsmul]
        have := hR.norm_eq x hx
        rw [h0, norm_zero] at this
        exact absurd this zero_ne_one
      · exact h
    · obtain ⟨l, hl⟩ := not_forall.mp hs
      exact Or.inl (hf.full hR hfR hx hl).1
  refine ⟨k, hk, f, hf.orth, hspan, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    have := sum_eq_of_fproj hf.orth hR hw (hspan _)
    simpa only [qinner_fcomb hf.orth] using this
  · intro w hw q hq
    simp only [Set.mem_ofPred_eq, ← qsmul_fcomb]
    exact hR.qsmul_mem _ hw q hq
  · intro a ha b hb
    simp only [Set.mem_ofPred_eq]
    rw [fcomb_sub, ← qsmul_fcomb, ← qinner_fcomb_fcomb hf.orth]
    exact hR.qrefl_mem _ ha _ hb
  · intro a ha b hb
    rw [← qinner_fcomb_fcomb hf.orth]
    exact hR.angle _ ha _ hb
  · intro i
    simp only [Set.mem_ofPred_eq, fcomb_cbasis]
    exact hfR i
  · intro l m hlm
    simp only [Set.mem_ofPred_eq]
    rw [← qsmul_fcomb, fcomb_add, fcomb_cbasis, fcomb_cbasis]
    exact hf.plus hlm
  · rintro ⟨d, hd, hcx⟩
    set g : Fin k → V := fun i => J.qsmul (star (d i)) (f i)
    have hgq : ∀ i y, J.qinner (g i) y = J.qinner (f i) y * d i := fun i y => by
      simp only [g, qinner_qsmul_left, star_star]
    have hdd : ∀ i, d i * star (d i) = 1 := fun i => by
      rw [Quaternion.self_mul_star, hd, Quaternion.coe_one]
    have hg : ∀ i j, J.qinner (g i) (g j) = if i = j then 1 else 0 := fun i j => by
      rw [hgq, qinner_qsmul_right, hf.orth]
      split_ifs with h
      · subst h; rw [mul_one, Quaternion.star_mul_self, hd, Quaternion.coe_one]
      · rw [mul_zero, zero_mul]
    refine false_of_complex hG hprim hV hg (fun v => ?_) (fun x hx => ?_)
    · rw [fproj, fcomb]
      simp only [hgq, g, ← mul_qsmul, mul_assoc, hdd, mul_one]
      exact hspan v
    · obtain ⟨q, hq, hqw⟩ := hcx (fun i => J.qinner (f i) x) (by rw [Set.mem_ofPred_eq, ← hcoord]; exact hx)
      refine ⟨q, hq, fun i => ?_⟩
      rw [hgq, qinner_qsmul_right]
      exact hqw i
  · intro w hw
    have h := hsupp _ hw
    simp only [qinner_fcomb hf.orth] at h
    exact h
  · by_contra hcon
    push Not at hcon
    refine false_of_monomial_roots hG hprim hV (K := k) (by omega) hf.orth fun x hx => Or.inr ⟨hspan x, ?_⟩
    rcases hsupp x hx with h | h
    · obtain ⟨i, hi⟩ := hcon (fun i => J.qinner (f i) x) (by rw [Set.mem_ofPred_eq, ← hcoord]; exact hx)
      exact absurd hi (h i)
    · exact h

end Transfer

end SymplecticReflectionGroup
