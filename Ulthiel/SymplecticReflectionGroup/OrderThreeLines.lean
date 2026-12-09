module

public import Ulthiel.SymplecticReflectionGroup.OrderThree
public import Ulthiel.LinearAlgebra.UnitaryGroup.Connected

/-!
# Roots of order-three reflections: a pair at angles `(1/3, 1/3)`

Let `G` be a finite group of unitary maps commuting with the quaternionic structure `J`, acting
primitively on `V` with `dim_ℂ V > 4`, and let `ζ` be a primitive third root of unity. Let `R`
be the set of roots of the reflections of `G` with eigenvalue `ζ`. By
`SymplecticReflectionGroup.OrderThree.pair_mem`, two roots `x, y ∈ R` with `⟪x, y⟫ ≠ 0` satisfy
`‖⟪x, y⟫‖² = 1/3`, or `y` is a multiple of `x`. If `x` is a root of `q`, then `J x` is a root
of `q⁻¹` with eigenvalue `ζ`, so `R` is stable under `J`.

Join two roots if they are not orthogonal. Since `G` is primitive, `R` is connected
(`UnitaryGroup.reflTransGen_of_isPrimitive`), so some root `a` is joined to `J a` by a path
`a = a₀, a₁, …, a_k = J a`. Choose `k` minimal among all roots. Then non-consecutive vertices
are orthogonal, and so is `a_i` to `J a_j` whenever this would give a shorter path from a root
to its image under `J`. Let `q` be the reflection with root `a₁`.

* `k ≥ 4`: the vectors `a₀, q a₂, a₃, …, a_k` form a shorter path, a contradiction.
* `k = 3`: `‖⟪a₀, q a₂⟫‖² = ‖⟪J a₀, q a₂⟫‖² = 1/3`.
* `k = 2`: `‖⟪a₀, a₁⟫‖² = ‖⟪J a₀, a₁⟫‖² = 1/3`.

In each case there is a pair of roots at angles `(1/3, 1/3)`
(`SymplecticReflectionGroup.OrderThree.exists_pair_third_third`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- The roots of the reflections in `G` with eigenvalue `ζ`. -/
def roots (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (ζ : ℂ) : Set V :=
  {b | ∃ q ∈ G, IsQRoot J q b ζ}

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ζ : ℂ}

theorem norm_of_mem_roots {b : V} (hb : b ∈ roots J G ζ) : ‖b‖ = 1 := by
  obtain ⟨q, -, hq⟩ := hb
  exact hq.1

theorem ne_zero_of_mem_roots {b : V} (hb : b ∈ roots J G ζ) : b ≠ 0 := fun h => by
  have := norm_of_mem_roots hb
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem map_mem_roots (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    {b : V} (hb : b ∈ roots J G ζ) : g b ∈ roots J G ζ := by
  obtain ⟨q, hq, hqb⟩ := hb
  refine ⟨g * q * g⁻¹, G.mul_mem (G.mul_mem hg hq) (G.inv_mem hg), ?_⟩
  have h := hqb.conj (hGJ g hg)
  have e : (⇑(g * q * g⁻¹) : V → V) = fun v => g (q (g.symm v)) := by
    funext v
    rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv]
    rfl
  rw [e]
  exact h

theorem J_mem_roots {b : V} (hb : b ∈ roots J G ζ) :
    J b ∈ roots J G ζ := by
  obtain ⟨q, hq, hqb⟩ := hb
  refine ⟨q.symm, ?_, ?_⟩
  · exact G.inv_mem hq
  · have := hqb.symm.map_root
    rwa [Complex.conj_conj] at this

/-- Unit vectors with `‖⟪a, b⟫‖² = 1` are proportional. -/
theorem eq_smul_of_sq_norm_inner {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖⟪a, b⟫_ℂ‖ ^ 2 = 1) : b = ⟪a, b⟫_ℂ • a := by
  have h1 : ⟪b, ⟪a, b⟫_ℂ • a⟫_ℂ = ((‖⟪a, b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm a b, Complex.norm_conj, mul_comm, Complex.mul_conj']
    push_cast
    rfl
  have key : ‖b - ⟪a, b⟫_ℂ • a‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, h1, norm_smul, ha, hb]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, mul_one]
    rw [h]
    norm_num
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp key

/-- A path of length `k` in `R` from a vector `f 0` to `J (f 0)`, consecutive vectors being
non-orthogonal. -/
def HasPath (J : QuaternionicStructure V) (R : Set V) (k : ℕ) : Prop :=
  ∃ f : ℕ → V, f k = J (f 0) ∧ (∀ i ≤ k, f i ∈ R) ∧ ∀ i < k, ⟪f i, f (i + 1)⟫_ℂ ≠ 0

theorem exists_chain {R : Set V} {x y : V} (h : Relation.ReflTransGen (Adj R) x y) :
    ∃ n, ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ (∀ i, 0 < i → i ≤ n → f i ∈ R) ∧
      ∀ i < n, ⟪f i, f (i + 1)⟫_ℂ ≠ 0 := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i h0 h => by omega, fun i h => by omega⟩
  | tail _ hyz ih =>
    rename_i y z _
    obtain ⟨n, f, h0, hn, hR, hinner⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else z, by simp [h0], by simp, ?_, ?_⟩
    · intro i hi0 hi
      by_cases h : i ≤ n
      · simp only [h, ite_true]
        exact hR i hi0 h
      · simp only [h, ite_false]
        exact hyz.2.1
    · intro i hi
      by_cases h : i + 1 ≤ n
      · simp only [h, ite_true, show i ≤ n by omega]
        exact hinner i (by omega)
      · have hin : i = n := by omega
        subst hin
        simp only [le_refl, ite_true, h, ite_false, hn]
        exact hyz.2.2

theorem hasPath_two {R : Set V} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hJx : J x ∈ R)
    (h1 : ⟪x, y⟫_ℂ ≠ 0) (h2 : ⟪y, J x⟫_ℂ ≠ 0) : HasPath J R 2 := by
  refine ⟨fun i => if i = 0 then x else if i = 1 then y else J x, by simp, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simpa
  · intro i hi
    interval_cases i <;> simpa

theorem hasPath_three {R : Set V} {x y z : V} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hJx : J x ∈ R) (h1 : ⟪x, y⟫_ℂ ≠ 0) (h2 : ⟪y, z⟫_ℂ ≠ 0) (h3 : ⟪z, J x⟫_ℂ ≠ 0) :
    HasPath J R 3 := by
  refine ⟨fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else J x,
    by simp, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simpa
  · intro i hi
    interval_cases i <;> simpa

/-- Skipping a vertex: if `f i` and `f (i + 2)` are not orthogonal, the path shortens. -/
theorem hasPath_skip {R : Set V} {k : ℕ} {f : ℕ → V} (hfk : f k = J (f 0))
    (hfR : ∀ i ≤ k, f i ∈ R) (hf : ∀ i < k, ⟪f i, f (i + 1)⟫_ℂ ≠ 0) {i : ℕ} (hi : i + 2 ≤ k)
    (h : ⟪f i, f (i + 2)⟫_ℂ ≠ 0) : HasPath J R (k - 1) := by
  refine ⟨fun m => if m ≤ i then f m else f (m + 1), ?_, ?_, ?_⟩
  · simp only [show ¬ k - 1 ≤ i by omega, ite_false, zero_le, ite_true,
      show k - 1 + 1 = k by omega, hfk]
  · intro m hm
    by_cases hmi : m ≤ i
    · simp only [hmi, ite_true]; exact hfR m (by omega)
    · simp only [hmi, ite_false]; exact hfR (m + 1) (by omega)
  · intro m hm
    by_cases hmi : m + 1 ≤ i
    · simp only [hmi, ite_true, show m ≤ i by omega]; exact hf m (by omega)
    · by_cases hmi' : m = i
      · subst hmi'
        simp only [le_refl, ite_true, hmi, ite_false]
        exact h
      · simp only [show ¬ m ≤ i by omega, hmi, ite_false]
        exact hf (m + 1) (by omega)

theorem norm_sub_one_sq (hζ1 : ‖ζ‖ = 1) (hζ : ζ.re = -1 / 2) : ‖ζ - 1‖ ^ 2 = 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at *
  have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have := congrArg (· ^ 2) hζ1
    simp only [one_pow] at this
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    exact this
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith [h1, hζ]

theorem ne_one_of_re (hζ : ζ.re = -1 / 2) : ζ - 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [hζ] at this
  norm_num at this

/-- **A pair at angles `(1/3, 1/3)`.** Let `G` be a finite group of unitary maps commuting with
`J` which acts primitively on `V`, `dim_ℂ V > 4`, and contains a reflection with eigenvalue `ζ`,
`Re ζ = -1/2`. Then there are roots `x, y` of reflections of `G` with eigenvalue `ζ` such that
`‖⟪x, y⟫‖² = ‖⟪J x, y⟫‖² = 1/3`. -/
theorem exists_pair_third_third [FiniteDimensional ℂ V] [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : 4 < finrank ℂ V)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a : V}
    (hpa : IsQRoot J p a ζ) (hζ : ζ.re = -1 / 2) :
    ∃ x ∈ roots J G ζ, ∃ y ∈ roots J G ζ,
      ‖⟪x, y⟫_ℂ‖ ^ 2 = 1 / 3 ∧ ‖⟪J x, y⟫_ℂ‖ ^ 2 = 1 / 3 := by
  classical
  set R := roots J G ζ with hR
  have ha : a ∈ R := ⟨p, hp, hpa⟩
  have hR0 : ∀ x ∈ R, x ≠ 0 := fun x hx => ne_zero_of_mem_roots hx
  have hJR : ∀ x ∈ R, J x ∈ R := fun x hx => J_mem_roots hx
  have hJJ : ∀ x y : V, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := fun x y =>
    QuaternionicStructure.inner_map_map J x y
  have hsw : ∀ x y : V, ⟪x, y⟫_ℂ ≠ 0 → ⟪y, x⟫_ℂ ≠ 0 := fun x y h h' =>
    h (by rw [← inner_conj_symm, h', map_zero])
  have hxJx : ∀ x : V, ⟪x, J x⟫_ℂ = 0 := fun x => inner_self_map_eq_zero x
  -- Values of inner products of roots.
  have hval : ∀ x ∈ R, ∀ y ∈ R, ⟪x, y⟫_ℂ ≠ 0 →
      ‖⟪x, y⟫_ℂ‖ ^ 2 = 1 / 3 ∨ y = ⟪x, y⟫_ℂ • x := fun x hx y hy hxy => by
    obtain ⟨q, hq, hqx⟩ := hx
    obtain ⟨q', hq', hqy⟩ := hy
    have h0 : ‖⟪x, y⟫_ℂ‖ ^ 2 ≠ 0 := by positivity
    have hm := pair_mem hG hV hGJ hq hq' hqx hqy hζ
    rcases hm with h | h | h | h | h | h
    · exact absurd h.1 h0
    · exact Or.inl h.1
    · exact absurd h.1 h0
    · exact Or.inl h.1
    · exact Or.inr (eq_smul_of_sq_norm_inner hqx.1 hqy.1 h.1)
    · exact absurd h.1 h0
  -- A shortest path from a root to its image under `J`.
  have hex : ∃ k, HasPath J R k := by
    have hrt := reflTransGen_of_isPrimitive hG hR0 (fun g hg x hx => map_mem_roots hGJ hg hx)
      ha (hJR a ha)
    obtain ⟨n, f, h0, hn, hfR, hf⟩ := exists_chain hrt
    refine ⟨n, f, by rw [hn, h0], fun i hi => ?_, hf⟩
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]; exact ha
    · exact hfR i h hi
  set k := Nat.find hex with hk
  have hmin : ∀ m < k, ¬ HasPath J R m := fun m hm => Nat.find_min hex hm
  obtain ⟨f, hfk, hfR, hf⟩ := Nat.find_spec hex
  rw [← hk] at hfk hfR hf
  have hskip : ∀ i, i + 2 ≤ k → ⟪f i, f (i + 2)⟫_ℂ = 0 := fun i hi => by
    by_contra h
    exact hmin (k - 1) (by omega) (hasPath_skip hfk hfR hf hi h)
  have hk2 : 2 ≤ k := by
    by_contra hk2
    interval_cases hkk : k
    · have h0 := hxJx (f 0)
      rw [← hfk] at h0
      exact hR0 _ (hfR 0 le_rfl) (inner_self_eq_zero.mp h0)
    · have := hf 0 (by omega)
      rw [hfk] at this
      exact this (hxJx _)
  have hf01 : ⟪f 0, f 1⟫_ℂ ≠ 0 := hf 0 (by omega)
  have hf12 : ⟪f 1, f 2⟫_ℂ ≠ 0 := hf 1 (by omega)
  have hJ01 : 3 ≤ k → ⟪f 0, J (f 1)⟫_ℂ = 0 := fun h3 => by
    by_contra h
    refine hmin 2 (by omega) (hasPath_two (hfR 0 (by omega)) (hJR _ (hfR 1 (by omega)))
      (hJR _ (hfR 0 (by omega))) h ?_)
    rw [hJJ]
    exact hf01
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with h | h | h
  · -- `k = 2`: `f 0, f 1` is the pair.
    have e2 : f 2 = J (f 0) := by rw [← hfk, h]
    have hf12' : ⟪f 1, J (f 0)⟫_ℂ ≠ 0 := e2 ▸ hf12
    refine ⟨f 0, hfR 0 (by omega), f 1, hfR 1 (by omega), ?_, ?_⟩
    · rcases hval _ (hfR 0 (by omega)) _ (hfR 1 (by omega)) hf01 with h1 | h1
      · exact h1
      · exfalso
        rw [h1, inner_smul_left, hxJx, mul_zero] at hf12'
        exact hf12' rfl
    · rw [← e2, ← inner_conj_symm, Complex.norm_conj]
      rcases hval _ (hfR 1 (by omega)) _ (hfR 2 (by omega)) hf12 with h1 | h1
      · exact h1
      · exfalso
        have h0 := hxJx (f 0)
        rw [← e2, h1, inner_smul_right] at h0
        exact mul_ne_zero hf12 hf01 h0
  · -- `k = 3`: `f 0` and the image of `f 2` under the reflection with root `f 1`.
    have e3 : f 3 = J (f 0) := by rw [← hfk, h]
    have hf23 : ⟪f 2, f 3⟫_ℂ ≠ 0 := hf 2 (by omega)
    obtain ⟨q, hq, hq1⟩ := hfR 1 (by omega)
    have h02 : ⟪f 0, f 2⟫_ℂ = 0 := hskip 0 (by omega)
    have h13 : ⟪f 1, f 3⟫_ℂ = 0 := hskip 1 (by omega)
    have hJ01' := hJ01 (by omega)
    have hJ12 : ⟪J (f 1), f 2⟫_ℂ = 0 := by
      by_contra h'
      exact hmin 2 (by omega) (hasPath_two (hfR 1 (by omega)) (hfR 2 (by omega))
        (hJR _ (hfR 1 (by omega))) hf12 (hsw _ _ h'))
    have hJ0_1 : ⟪J (f 0), f 1⟫_ℂ = 0 := by rw [← e3, ← inner_conj_symm, h13, map_zero]
    have n01 : ‖⟪f 0, f 1⟫_ℂ‖ ^ 2 = 1 / 3 :=
      (hval _ (hfR 0 (by omega)) _ (hfR 1 (by omega)) hf01).resolve_right fun h1 =>
        hf12 (by rw [h1, inner_smul_left, h02, mul_zero])
    have n12 : ‖⟪f 1, f 2⟫_ℂ‖ ^ 2 = 1 / 3 :=
      (hval _ (hfR 1 (by omega)) _ (hfR 2 (by omega)) hf12).resolve_right fun h1 => by
        rw [h1, inner_smul_right] at h02
        exact mul_ne_zero hf12 hf01 h02
    have n23 : ‖⟪f 2, f 3⟫_ℂ‖ ^ 2 = 1 / 3 :=
      (hval _ (hfR 2 (by omega)) _ (hfR 3 (by omega)) hf23).resolve_right fun h1 => by
        rw [h1, inner_smul_right] at h13
        exact mul_ne_zero hf23 hf12 h13
    refine ⟨f 0, hfR 0 (by omega), q (f 2), map_mem_roots hGJ hq (hfR 2 (by omega)), ?_, ?_⟩
    · have e : ⟪f 0, q (f 2)⟫_ℂ = (ζ - 1) * ⟪f 1, f 2⟫_ℂ * ⟪f 0, f 1⟫_ℂ := by
        rw [inner_apply_of_isQRoot hq1, h02, hJ01']
        ring
      rw [e, norm_mul, norm_mul, mul_pow, mul_pow, norm_sub_one_sq hq1.2.1 hζ, n12, n01]
      norm_num
    · have e : ⟪J (f 0), q (f 2)⟫_ℂ = ⟪J (f 0), f 2⟫_ℂ := by
        rw [inner_apply_of_isQRoot hq1, hJ0_1, hJ12]
        ring
      rw [e, ← e3, ← inner_conj_symm, Complex.norm_conj]
      exact n23
  · -- `k ≥ 4`: replacing `f 1, f 2` by the image of `f 2` gives a shorter path.
    exfalso
    have hf23 : ⟪f 2, f 3⟫_ℂ ≠ 0 := hf 2 (by omega)
    obtain ⟨q, hq, hq1⟩ := hfR 1 (by omega)
    have h02 : ⟪f 0, f 2⟫_ℂ = 0 := hskip 0 (by omega)
    have h13 : ⟪f 1, f 3⟫_ℂ = 0 := hskip 1 (by omega)
    have hJ01' := hJ01 (by omega)
    have hJ13 : ⟪J (f 1), f 3⟫_ℂ = 0 := by
      by_contra h'
      exact hmin 3 (by omega) (hasPath_three (hfR 1 (by omega)) (hfR 2 (by omega))
        (hfR 3 (by omega)) (hJR _ (hfR 1 (by omega))) hf12 hf23 (hsw _ _ h'))
    refine hmin (k - 1) (by omega)
      ⟨fun m => if m = 0 then f 0 else if m = 1 then q (f 2) else f (m + 1), ?_, ?_, ?_⟩
    · simp only [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, ite_false, ite_true,
        show k - 1 + 1 = k by omega, hfk]
    · intro m hm
      rcases m with _ | _ | m
      · simpa using hfR 0 (by omega)
      · simpa using map_mem_roots hGJ hq (hfR 2 (by omega))
      · simpa using hfR (m + 3) (by omega)
    · intro m hm
      rcases m with _ | _ | m
      · simp only [ite_true, zero_add, one_ne_zero, ite_false]
        rw [inner_apply_of_isQRoot hq1, h02, hJ01']
        simp only [zero_add, mul_zero, add_zero]
        exact mul_ne_zero (mul_ne_zero (ne_one_of_re hζ) hf12) hf01
      · show ⟪q (f 2), f 3⟫_ℂ ≠ 0
        rw [LinearIsometryEquiv.inner_map_eq_flip]
        have e : q.symm (f 3) = f 3 := by
          rw [hq1.symm.2.2, h13, hJ13]
          simp
        rw [e]
        exact hf23
      · simpa [show m + 1 + 1 + 1 = m + 3 by omega] using hf (m + 3) (by omega)

end OrderThree

end SymplecticReflectionGroup
