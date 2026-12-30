/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoK
public import Ulthiel.SymplecticReflectionGroup.Classification.SGroup
public import Ulthiel.SymplecticReflectionGroup.Classification.S2Group
public import Ulthiel.SymplecticReflectionGroup.Classification.S3Group
public import Ulthiel.SymplecticReflectionGroup.Classification.UGroup
public import Ulthiel.SymplecticReflectionGroup.Classification.QuaternionNormal

/-!
# The rows of Cohen's Table II with `K = T`

For the systems `S₁`, `S₂`, `S₃` and `U` the group `K_a` of a root `a` [Coh80, Notation 1.7] is the
binary tetrahedral group `T`.

* Upper bound: the group maps the integral unit vectors (`intUnits`) into themselves, so for
  `λ ∈ K_{e₀}` the vector `λ e₀` is integral and `2λ` is a Hurwitz quaternion; a unit quaternion
  with this property lies in `T`.
* Lower bound: for unit roots `a, b` with `|⟨a, b⟩|² = 1/4` the product `s_b s_a` maps `b` to
  `-2⟨a, b⟩ a`. Closed walks along such pairs, starting at `e₀`, give `i`, `j` and `ω` in `K_{e₀}`.
* All roots: the same pairs connect every root line to the line of `e₀`, and by
  [Coh80, Corollary 1.8] `K` is constant up to conjugacy along an orbit.

This checks four entries of the column `K` of Cohen's table (`CohenTableTwoK`). The computations
are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Hurwitz quaternions -/

theorem sq_mod_sixteen (n : ℤ) : (n % 2 = 1 → n ^ 2 % 8 = 1) ∧ (n % 4 = 2 → n ^ 2 % 16 = 4) ∧
    (n % 4 = 0 → n ^ 2 % 16 = 0) := by
  obtain ⟨q, r, hr0, hr4, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have e : (4 * q + r) ^ 2 = 16 * (q * q) + 8 * (q * r) + r * r := by ring
  rw [e]
  generalize q * q = Q
  interval_cases r <;> omega

/-- A unit quaternion `u` with `2u` Hurwitz is Hurwitz. -/
theorem isHurwitz_of_two_mul {u : ℍ} (h : IsHurwitz (2 * u)) (hu : normSq u = 1) : IsHurwitz u := by
  obtain ⟨e, a, b, c, d, h2⟩ := h
  have c0 := congrArg QuaternionAlgebra.re h2
  have c1 := congrArg QuaternionAlgebra.imI h2
  have c2 := congrArg QuaternionAlgebra.imJ h2
  have c3 := congrArg QuaternionAlgebra.imK h2
  simp only [two_coe, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] at c0 c1 c2 c3
  have par : (2 * a + e) % 2 = (2 * b + e) % 2 ∧ (2 * a + e) % 2 = (2 * c + e) % 2 ∧
      (2 * a + e) % 2 = (2 * d + e) % 2 := by omega
  generalize 2 * a + e = n0 at c0 par
  generalize 2 * b + e = n1 at c1 par
  generalize 2 * c + e = n2 at c2 par
  generalize 2 * d + e = n3 at c3 par
  have hs : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 16 := by
    rw [normSq_def'] at hu
    have : ((n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 : ℤ) : ℝ) = 16 := by
      push_cast
      have e0 : (n0 : ℝ) = 4 * u.re := by linarith
      have e1 : (n1 : ℝ) = 4 * u.imI := by linarith
      have e2 : (n2 : ℝ) = 4 * u.imJ := by linarith
      have e3 : (n3 : ℝ) = 4 * u.imK := by linarith
      rw [e0, e1, e2, e3]; linear_combination 16 * hu
    exact_mod_cast this
  have q0 := sq_mod_sixteen n0
  have q1 := sq_mod_sixteen n1
  have q2 := sq_mod_sixteen n2
  have q3 := sq_mod_sixteen n3
  have hpar : n0 % 4 = n1 % 4 ∧ n0 % 4 = n2 % 4 ∧ n0 % 4 = n3 % 4 ∧ n0 % 2 = 0 := by
    generalize n0 ^ 2 = s0 at q0 hs
    generalize n1 ^ 2 = s1 at q1 hs
    generalize n2 ^ 2 = s2 at q2 hs
    generalize n3 ^ 2 = s3 at q3 hs
    have ev : n0 % 2 = 0 := by
      by_contra hne
      have := q0.1 (by omega); have := q1.1 (by omega); have := q2.1 (by omega)
      have := q3.1 (by omega)
      omega
    have t : ∀ {n s : ℤ}, n % 2 = 0 → s = s → ((n % 2 = 1 → s % 8 = 1) ∧ (n % 4 = 2 → s % 16 = 4) ∧
        (n % 4 = 0 → s % 16 = 0)) → (n % 4 = 0 ∧ s % 16 = 0) ∨ (n % 4 = 2 ∧ s % 16 = 4) :=
      fun {n s} hn _ h => by
        rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h' | h'
        · exact Or.inl ⟨h', h.2.2 h'⟩
        · exact Or.inr ⟨h', h.2.1 h'⟩
    have t0 := t ev rfl q0
    have t1 := t (by omega) rfl q1
    have t2 := t (by omega) rfl q2
    have t3 := t (by omega) rfl q3
    omega
  obtain ⟨m0, rfl⟩ : ∃ m, n0 = 2 * m := ⟨n0 / 2, by omega⟩
  obtain ⟨m1, rfl⟩ : ∃ m, n1 = 2 * m := ⟨n1 / 2, by omega⟩
  obtain ⟨m2, rfl⟩ : ∃ m, n2 = 2 * m := ⟨n2 / 2, by omega⟩
  obtain ⟨m3, rfl⟩ : ∃ m, n3 = 2 * m := ⟨n3 / 2, by omega⟩
  refine ⟨m0 % 2, (m0 - m0 % 2) / 2, (m1 - m0 % 2) / 2, (m2 - m0 % 2) / 2, (m3 - m0 % 2) / 2, ?_⟩
  have e0 : 2 * ((m0 - m0 % 2) / 2) + m0 % 2 = m0 := by omega
  have e1 : 2 * ((m1 - m0 % 2) / 2) + m0 % 2 = m1 := by omega
  have e2 : 2 * ((m2 - m0 % 2) / 2) + m0 % 2 = m2 := by omega
  have e3 : 2 * ((m3 - m0 % 2) / 2) + m0 % 2 = m3 := by omega
  rw [e0, e1, e2, e3]
  push_cast at c0 c1 c2 c3
  ext <;> simp <;> linarith

theorem mem_cohenT_of_two_mul {u : ℍˣ} (h : IsHurwitz (2 * (u : ℍ))) (hu : normSq (u : ℍ) = 1) :
    u ∈ cohenT := by
  rw [cohenT_eq_hurwitzUnits]
  refine ⟨isHurwitz_of_two_mul h hu, ?_⟩
  exact norm_eq_one_of_normSq hu

/-! ### Moving vectors by the group -/

/-- `g v = c w` for an element `g ∈ G` commuting with `J`. -/
def Moves (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (v w : V) (c : ℍ) : Prop :=
  ∃ g ∈ G, (∀ x, J (g x) = g (J x)) ∧ g v = J.qsmul c w

theorem Moves.trans {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {v w x : V} {c d : ℍ} (h₁ : Moves J G v w c)
    (h₂ : Moves J G w x d) : Moves J G v x (c * d) := by
  obtain ⟨g, hg, hgJ, hgv⟩ := h₁
  obtain ⟨h, hh, hhJ, hhw⟩ := h₂
  refine ⟨h * g, G.mul_mem hh hg, commJ_mul hhJ hgJ, ?_⟩
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hgv, J.map_qsmul h hhJ, hhw,
    mul_qsmul]

theorem Moves.mem_unitStab {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {v : V} {c : ℍ} (h : Moves J G v v c)
    {u : ℍˣ} (hu : (u : ℍ) = c) : u ∈ unitStab J G v := by
  obtain ⟨g, hg, hgJ, hgv⟩ := h
  exact ⟨g, hg, hgJ, by rw [hgv, hu]⟩

theorem LineOrbit.of_moves {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {e v w : V} {c : ℍ}
    (h : LineOrbit J G e v) (hm : Moves J G v w c) (hc : c ≠ 0) : LineOrbit J G e w := by
  obtain ⟨g, hg, hgJ, hgv⟩ := hm
  refine LineOrbit.of_qsmul hc ?_
  rw [← hgv]
  exact h.map hg hgJ

/-- For unit vectors `a, b` with `|⟨a, b⟩|² = 1/4`, `s_b s_a b = -2 ⟨a, b⟩ a`. -/
theorem crefl_crefl_adj {k : ℕ} {a b : Fin k → ℍ} (hb : ∑ i, normSq (b i) = 1)
    (ht : normSq (cinner a b) = 1 / 4) :
    crefl b (crefl a b) = fun j => (-2 * cinner a b) * a j := by
  have hc : cinner b (crefl a b) = ((1 / 2 : ℝ) : ℍ) := by
    have e1 : cinner b (crefl a b) = cinner b b - 2 * cinner a b * cinner b a := by
      show ∑ i, (b i - 2 * cinner a b * a i) * star (b i) =
        ∑ i, b i * star (b i) - 2 * cinner a b * ∑ i, a i * star (b i)
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [e1, cinner_self_eq_one hb, cinner_comm b a, mul_assoc, Quaternion.self_mul_star, ht,
      two_coe, ← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_sub]
    norm_num
  funext j
  show crefl a b j - 2 * cinner b (crefl a b) * b j = _
  rw [hc, show (2 : ℍ) * ((1 / 2 : ℝ) : ℍ) = 1 by rw [two_coe, ← Quaternion.coe_mul]; norm_num]
  show b j - 2 * cinner a b * a j - 1 * b j = _
  noncomm_ring

section Adj

variable [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

/-- Two roots `a, b` with `|⟨a, b⟩|² = 1/4`: `s_b s_a` maps `b` to `-2⟨a, b⟩ a`. -/
theorem moves_adj {X : Set (Fin k → ℍ)} {a b : Fin k → ℍ} (ha : a ∈ X) (hb : b ∈ X)
    (na : ∑ i, normSq (a i) = 1) (nb : ∑ i, normSq (b i) = 1)
    (ht : normSq (cinner a b) = 1 / 4) :
    Moves J (reflClosure J (fcomb J f '' X)) (fcomb J f b) (fcomb J f a) (-2 * cinner a b) := by
  have n₁ := norm_fcomb_of_sum hf na
  have n₂ := norm_fcomb_of_sum hf nb
  have m : ∀ {w} (hw : w ∈ X) (n : ‖fcomb J f w‖ = 1),
      qreflIso J n ∈ reflClosure J (fcomb J f '' X) := fun hw n =>
    Subgroup.subset_closure ⟨_, ⟨_, hw, rfl⟩, qreflIso_apply n⟩
  refine ⟨qreflIso J n₂ * qreflIso J n₁, mul_mem (m hb n₂) (m ha n₁), fun v => ?_, ?_⟩
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_map]
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, qreflIso_apply, qrefl_fcomb hf,
      crefl_crefl_adj nb ht, qsmul_fcomb]

theorem lineOrbit_adj {X : Set (Fin k → ℍ)} {e : V} {a b : Fin k → ℍ} (ha : a ∈ X) (hb : b ∈ X)
    (na : ∑ i, normSq (a i) = 1) (nb : ∑ i, normSq (b i) = 1)
    (ht : normSq (cinner a b) = 1 / 4)
    (h : LineOrbit J (reflClosure J (fcomb J f '' X)) e (fcomb J f b)) :
    LineOrbit J (reflClosure J (fcomb J f '' X)) e (fcomb J f a) := by
  refine h.of_moves (moves_adj hf ha hb na nb ht) ?_
  intro h0
  have : normSq (-2 * cinner a b) = 1 := by
    rw [map_mul, normSq_neg, ht, two_coe, normSq_coe]; norm_num
  rw [h0, normSq.map_zero] at this
  exact zero_ne_one this

/-! ### The upper bound -/

omit [FiniteDimensional ℂ V] in
theorem reflClosure_mapsTo_intUnits {O : Subring ℍ} {B X : Set (Fin k → ℍ)}
    (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1) (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O)
    (hX : ∀ w ∈ X, ReflGen B w) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ reflClosure J (fcomb J f '' X)) :
    ∀ y ∈ intUnits O B, ∃ y' ∈ intUnits O B, g (fcomb J f y) = fcomb J f y' := by
  have gen : ∀ x ∈ {g : V ≃ₗᵢ[ℂ] V | ∃ a ∈ fcomb J f '' X, ∀ v, g v = qrefl J a v},
      ∃ w ∈ X, ∑ i, normSq (w i) = 1 ∧ ∀ v, x v = qrefl J (fcomb J f w) v := by
    rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, hw, ((hX w hw).mapsTo hBnorm hBO).1, hx⟩
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨w, hw, -, hxw⟩ := gen x hx
    intro y hy
    exact ⟨_, ((hX w hw).mapsTo hBnorm hBO).2 y hy, by rw [hxw, qrefl_fcomb hf]⟩
  | inv_mem x hx =>
    obtain ⟨w, hw, nw, hxw⟩ := gen x hx
    have hinv : ∀ v, x⁻¹ v = qrefl J (fcomb J f w) v := fun v => by
      apply x.injective
      rw [show x (x⁻¹ v) = v by show (x * x⁻¹) v = v; rw [mul_inv_cancel]; rfl, hxw,
        qrefl_qrefl (norm_fcomb_of_sum hf nw)]
    intro y hy
    exact ⟨_, ((hX w hw).mapsTo hBnorm hBO).2 y hy, by rw [hinv, qrefl_fcomb hf]⟩
  | one => exact fun y hy => ⟨y, hy, rfl⟩
  | mul x z _ _ ihx ihz =>
    intro y hy
    obtain ⟨y₁, hy₁, e₁⟩ := ihz y hy
    obtain ⟨y₂, hy₂, e₂⟩ := ihx y₁ hy₁
    exact ⟨y₂, hy₂, by simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, e₁, e₂]⟩

omit [FiniteDimensional ℂ V] in
/-- If the roots are integral over `O` and `e_i` is among the base vectors, then `λ e_i` is an
integral unit vector for every `λ ∈ K_{e_i}`. -/
theorem mem_intUnits_of_unitStab {O : Subring ℍ} {B X : Set (Fin k → ℍ)}
    (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1) (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O)
    (hX : ∀ w ∈ X, ReflGen B w) {i : Fin k} (hi : cbasis i ∈ B) {u : ℍˣ}
    (hu : u ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i))) :
    (fun j => (u : ℍ) * cbasis i j) ∈ intUnits O B := by
  obtain ⟨g, hg, -, hgu⟩ := hu
  obtain ⟨y, hy, hgy⟩ := reflClosure_mapsTo_intUnits hf hBnorm hBO hX hg (cbasis i)
    ⟨hBnorm _ hi, fun c hc => hBO _ hi c hc⟩
  rw [hgu, qsmul_fcomb] at hgy
  have hy' : y = fun j => (u : ℍ) * cbasis i j := by
    funext l; rw [← qinner_fcomb hf y l, ← hgy, qinner_fcomb hf]
  rwa [← hy']

omit [FiniteDimensional ℂ V] in
theorem normSq_of_unitStab {O : Subring ℍ} {B X : Set (Fin k → ℍ)}
    (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1) (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ O)
    (hX : ∀ w ∈ X, ReflGen B w) {i : Fin k} (hi : cbasis i ∈ B) {u : ℍˣ}
    (hu : u ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i))) :
    normSq (u : ℍ) = 1 := by
  have := (mem_intUnits_of_unitStab hf hBnorm hBO hX hi hu).1
  simpa [cbasis, apply_ite normSq, Finset.sum_ite_eq'] using this

omit [FiniteDimensional ℂ V] in
/-- **Upper bound.** If the roots are integral over the Hurwitz order and `e_i` is among the
base vectors, then `K_{e_i} ≤ T`. -/
theorem unitStab_le_cohenT {B X : Set (Fin k → ℍ)} (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ hurwitzRing) (hX : ∀ w ∈ X, ReflGen B w)
    {i : Fin k} (hi : cbasis i ∈ B) :
    unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i)) ≤ cohenT := by
  intro u hu
  have h2 := (mem_intUnits_of_unitStab hf hBnorm hBO hX hi hu).2 _ hi
  rw [cinner_cbasis] at h2
  simp only [cbasis, ite_true, mul_one] at h2
  exact mem_cohenT_of_two_mul h2 (normSq_of_unitStab hf hBnorm hBO hX hi hu)

omit [FiniteDimensional ℂ V] hf in
theorem normSq_cinner_comm {k : ℕ} (a b : Fin k → ℍ) : normSq (cinner a b) = normSq (cinner b a) := by
  rw [cinner_comm a b, normSq_star]

/-- A closed walk `e → b → a → e` along pairs with `|⟨·, ·⟩|² = 1/4` gives an element of `K_e`. -/
theorem mem_unitStab_walk3 {X : Set (Fin k → ℍ)} {e a b : Fin k → ℍ} (he : e ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (ne : ∑ i, normSq (e i) = 1) (na : ∑ i, normSq (a i) = 1)
    (nb : ∑ i, normSq (b i) = 1) (h₁ : normSq (cinner b e) = 1 / 4)
    (h₂ : normSq (cinner a b) = 1 / 4) (h₃ : normSq (cinner e a) = 1 / 4) {u : ℍˣ}
    (hu : (u : ℍ) = (-2 * cinner b e) * (-2 * cinner a b) * (-2 * cinner e a)) :
    u ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f e) :=
  (((moves_adj hf hb he nb ne h₁).trans (moves_adj hf ha hb na nb h₂)).trans
    (moves_adj hf he ha ne na h₃)).mem_unitStab hu

/-- A closed walk `e → b → c → a → e`. -/
theorem mem_unitStab_walk4 {X : Set (Fin k → ℍ)} {e a b c : Fin k → ℍ} (he : e ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (hc : c ∈ X) (ne : ∑ i, normSq (e i) = 1) (na : ∑ i, normSq (a i) = 1)
    (nb : ∑ i, normSq (b i) = 1) (nc : ∑ i, normSq (c i) = 1) (h₁ : normSq (cinner b e) = 1 / 4)
    (h₂ : normSq (cinner c b) = 1 / 4) (h₃ : normSq (cinner a c) = 1 / 4)
    (h₄ : normSq (cinner e a) = 1 / 4) {u : ℍˣ}
    (hu : (u : ℍ) = (-2 * cinner b e) * (-2 * cinner c b) * (-2 * cinner a c) * (-2 * cinner e a)) :
    u ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f e) :=
  ((((moves_adj hf hb he nb ne h₁).trans (moves_adj hf hc hb nc nb h₂)).trans
    (moves_adj hf ha hc na nc h₃)).trans (moves_adj hf he ha ne na h₄)).mem_unitStab hu

omit [FiniteDimensional ℂ V] hf in
theorem cohenT_le {K : Subgroup ℍˣ} (hi : iu ∈ K) (hj : ju ∈ K) (hω : ωu ∈ K) : cohenT ≤ K :=
  (Subgroup.closure_le K).2 (Set.union_subset (dicyclicQ_two_le hi hj) (Set.singleton_subset_iff.2 hω))

omit [FiniteDimensional ℂ V] in
/-- **`K = T` for a whole system.** If the roots are integral over the Hurwitz order, the base
contains `e_i`, the walks give `i, j, ω ∈ K_{e_i}` and all root lines form one orbit, then
`K_a` is conjugate to `T` for every root `a`. -/
theorem unitStab_conj_cohenT {B X : Set (Fin k → ℍ)} (hBnorm : ∀ b ∈ B, ∑ i, normSq (b i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, 2 * cinner c a ∈ hurwitzRing) (hX : ∀ w ∈ X, ReflGen B w)
    {i : Fin k} (hB : cbasis i ∈ B)
    (hi : iu ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i)))
    (hj : ju ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i)))
    (hω : ωu ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i)))
    (horb : ∀ w ∈ X, LineOrbit J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis i))
      (fcomb J f w)) {w : Fin k → ℍ} (hw : w ∈ X) :
    ∃ s : ℍˣ, (unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = cohenT := by
  have hK := le_antisymm (unitStab_le_cohenT hf hBnorm hBO hX hB) (cohenT_le hi hj hω)
  have h0 : fcomb J f w ≠ 0 := fun h => by
    have := norm_fcomb_of_sum hf ((hX w hw).mapsTo hBnorm hBO).1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨m, hm⟩ := (horb w hw).unitStab h0
  refine exists_map_conj_eq hm (r := 1) ?_
  rw [hK]
  ext x
  simp

end Adj

/-! ### The systems `S₂` and `S₃` -/

/-- `(1, i, j, k)/2`. -/
noncomputable def dvI : Fin 4 → ℍ := dv ![1, qI, qJ, qK]
/-- `(1, j, k, i)/2 = (1, c i c̄, c j c̄, c k c̄)/2` with `c = (1 + i + j + k)/2`. -/
noncomputable def dvW : Fin 4 → ℍ := dv ![1, qJ, qK, qI]
/-- `(1, 1, 1, 1)/2`. -/
noncomputable def dvR : Fin 4 → ℍ := dv ![1, 1, 1, 1]

theorem dvI_mem_s2Set : dvI ∈ s2Set := by
  refine ⟨1, normSq.map_one, Or.inr (Or.inr (Or.inr ⟨![1, qI, qJ, qK], 1, one_mem_octa, rfl,
    fun l => Or.inl ?_, ?_⟩))⟩
  · fin_cases l <;> simp [qbasis]
  · funext j; simp [dvI]

theorem dvW_mem_s2Set : dvW ∈ s2Set := by
  set c : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
  have hc : c ∈ octa := Or.inr (Or.inr fun e => by fin_cases e <;> simp [qcomp, c] <;> norm_num)
  refine ⟨1, normSq.map_one, Or.inr (Or.inr (Or.inr ⟨![1, qJ, qK, qI], c, hc, rfl,
    fun l => Or.inl ?_, ?_⟩))⟩
  · fin_cases l <;> ext <;> simp [qbasis, c, qI, qJ, qK] <;> norm_num
  · funext j; simp [dvW]

theorem dvR_mem_s2Set : dvR ∈ s2Set := by
  refine ⟨1, normSq.map_one, Or.inr (Or.inr (Or.inl ⟨![1, 1, 1, 1], rfl, fun i => ?_, ?_⟩))⟩
  · fin_cases i <;> simp [phC2]
  · funext j; simp [dvR]

theorem sum_normSq_dv {β : Fin 4 → ℍ} (hβ : ∀ i, normSq (β i) = 1) :
    ∑ i, normSq (dv β i) = 1 := by
  simp only [dv, map_mul, normSq_coe, hβ, Fin.sum_univ_four]; norm_num

theorem sum_normSq_dvI : ∑ i, normSq (dvI i) = 1 :=
  sum_normSq_dv fun i => by fin_cases i <;> simp [qI, qJ, qK, normSq_def']
theorem sum_normSq_dvW : ∑ i, normSq (dvW i) = 1 :=
  sum_normSq_dv fun i => by fin_cases i <;> simp [qI, qJ, qK, normSq_def']
theorem sum_normSq_dvR : ∑ i, normSq (dvR i) = 1 :=
  sum_normSq_dv fun i => by fin_cases i <;> simp
theorem sum_normSq_cbasis4 (i : Fin 4) : ∑ j, normSq (cbasis i j) = 1 := by
  fin_cases i <;> simp [cbasis]

theorem dvI_eq : dvI = ![⟨1 / 2, 0, 0, 0⟩, ⟨0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩] := by
  funext i; fin_cases i <;> ext <;> simp [dvI, dv, qI, qJ, qK, -Quaternion.coe_inv]
theorem dvW_eq : dvW = ![⟨1 / 2, 0, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩, ⟨0, 1 / 2, 0, 0⟩] := by
  funext i; fin_cases i <;> ext <;> simp [dvW, dv, qI, qJ, qK, -Quaternion.coe_inv]
theorem dvR_eq : dvR = ![⟨1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩] := by
  funext i; fin_cases i <;> ext <;> simp [dvR, dv, -Quaternion.coe_inv]

theorem cinner_dvW_dvI : cinner dvW dvI = ⟨1 / 4, -1 / 4, -1 / 4, -1 / 4⟩ := by
  rw [dvW_eq, dvI_eq]
  ext <;> simp [cinner, Fin.sum_univ_four] <;> norm_num

section WalkS2

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

/-- The units `i, j, ω` lie in `K_{e₀}` once the six vertices of the walks are roots. -/
theorem mem_unitStab_of_S2 {X : Set (Fin 4 → ℍ)} (h0 : cbasis 0 ∈ X) (h1 : cbasis 1 ∈ X)
    (h2 : cbasis 2 ∈ X) (hI : dvI ∈ X) (hW : dvW ∈ X) (hR : dvR ∈ X) :
    iu ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) ∧
    ju ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) ∧
    ωu ∈ unitStab J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) := by
  have a01 : normSq (cinner dvI (cbasis 0)) = 1 / 4 := by
    rw [cinner_cbasis_right4]; simp [dvI_eq, normSq_def']; norm_num
  have a12 : normSq (cinner (cbasis 1) dvI) = 1 / 4 := by
    rw [cinner_cbasis]; simp [dvI_eq, normSq_def']; norm_num
  have a22 : normSq (cinner (cbasis 2) dvI) = 1 / 4 := by
    rw [cinner_cbasis]; simp [dvI_eq, normSq_def']; norm_num
  have a1R : normSq (cinner dvR (cbasis 1)) = 1 / 4 := by
    rw [cinner_cbasis_right4]; simp [dvR_eq, normSq_def']; norm_num
  have a2R : normSq (cinner dvR (cbasis 2)) = 1 / 4 := by
    rw [cinner_cbasis_right4]; simp [dvR_eq, normSq_def']; norm_num
  have aR0 : normSq (cinner (cbasis 0) dvR) = 1 / 4 := by
    rw [cinner_cbasis]; simp [dvR_eq, normSq_def']; norm_num
  have aWI : normSq (cinner dvW dvI) = 1 / 4 := by
    rw [cinner_dvW_dvI, normSq_def']; norm_num
  have aW0 : normSq (cinner (cbasis 0) dvW) = 1 / 4 := by
    rw [cinner_cbasis]; simp [dvW_eq, normSq_def']; norm_num
  have n0 := sum_normSq_cbasis4 0
  have n1 := sum_normSq_cbasis4 1
  have n2 := sum_normSq_cbasis4 2
  have m01 := moves_adj hf hI h0 sum_normSq_dvI n0 a01
  refine ⟨?_, ?_, ?_⟩
  · refine (((m01.trans (moves_adj hf h1 hI n1 sum_normSq_dvI a12)).trans
      (moves_adj hf hR h1 sum_normSq_dvR n1 a1R)).trans
      (moves_adj hf h0 hR n0 sum_normSq_dvR aR0)).mem_unitStab ?_
    rw [cinner_cbasis_right4, cinner_cbasis, cinner_cbasis_right4, cinner_cbasis, val_iu']
    rw [dvI_eq, dvR_eq, two_coe]; ext <;> simp [qI]
  · refine (((m01.trans (moves_adj hf h2 hI n2 sum_normSq_dvI a22)).trans
      (moves_adj hf hR h2 sum_normSq_dvR n2 a2R)).trans
      (moves_adj hf h0 hR n0 sum_normSq_dvR aR0)).mem_unitStab ?_
    rw [cinner_cbasis_right4, cinner_cbasis, cinner_cbasis_right4, cinner_cbasis, val_ju']
    rw [dvI_eq, dvR_eq, two_coe]; ext <;> simp [qJ]
  · refine ((m01.trans (moves_adj hf hW hI sum_normSq_dvW sum_normSq_dvI aWI)).trans
      (moves_adj hf h0 hW n0 sum_normSq_dvW aW0)).mem_unitStab ?_
    rw [cinner_cbasis_right4, cinner_dvW_dvI, cinner_cbasis, val_ωu]
    rw [dvI_eq, dvW_eq, two_coe]; ext <;> simp <;> norm_num

end WalkS2

/-! ### The system `S₁` -/

/-- Four sign changes of the types of `S₁`. -/
noncomputable def zA : Fin 4 → ℍ := ![⟨-1/2, 0, 0, 0⟩, ⟨-1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 0, 1/2⟩]
noncomputable def zB : Fin 4 → ℍ := ![⟨-1/2, 0, 0, 0⟩, ⟨0, 1/2, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, 1/2, 0, 0⟩]
noncomputable def zC : Fin 4 → ℍ := ![⟨-1/2, 0, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, -1/2, 0, 0⟩, ⟨0, 1/2, 0, 0⟩]
noncomputable def zD : Fin 4 → ℍ := ![⟨-1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 0, -1/2⟩, ⟨1/2, 0, 0, 0⟩]

theorem isSChange_zA : IsSChange 0 zA := fun i => by
  fin_cases i <;> exact Or.inl rfl
theorem isSChange_zB : IsSChange 1 zB := fun i => by
  fin_cases i <;> first | exact Or.inl rfl | (right; ext <;> simp [zB, sType]; norm_num)
theorem isSChange_zC : IsSChange 1 zC := fun i => by
  fin_cases i <;> exact Or.inl rfl
theorem isSChange_zD : IsSChange 3 zD := fun i => by
  fin_cases i <;> exact Or.inl rfl

theorem normSq_of_isSChange {t : Fin 4} {z : Fin 4 → ℍ} (hz : IsSChange t z) (i : Fin 4) :
    normSq (z i) = 1 / 4 := by
  rcases hz i with h | h <;> rw [h] <;> simp [sType_normSq]

theorem normSq_cinner_cbasis {k : ℕ} (i : Fin k) (w : Fin k → ℍ) :
    normSq (cinner (cbasis i) w) = normSq (w i) := by rw [cinner_cbasis]
theorem normSq_cinner_cbasis' {k : ℕ} (i : Fin k) (w : Fin k → ℍ) :
    normSq (cinner w (cbasis i)) = normSq (w i) := by rw [normSq_cinner_comm, cinner_cbasis]

/-- The values of `-2⟨a, b⟩` along the walks of `S₁`. -/
theorem sWalk_ω : (ωu : ℍ) = (-2 * cinner zA (cbasis 0)) * (-2 * cinner zC zA) *
    (-2 * cinner (cbasis 0) zC) := by
  rw [cinner_cbasis, cinner_cbasis_right4, val_ωu, two_coe]
  ext <;> simp [cinner, Fin.sum_univ_four, zA, zC] <;> norm_num

theorem sWalk_i : (iu : ℍ) = (-2 * cinner zA (cbasis 0)) * (-2 * cinner (cbasis 1) zA) *
    (-2 * cinner zB (cbasis 1)) * (-2 * cinner (cbasis 0) zB) := by
  rw [cinner_cbasis, cinner_cbasis, cinner_cbasis_right4, cinner_cbasis_right4, val_iu', two_coe]
  ext <;> simp [zA, zB, qI]; norm_num

theorem sWalk_j : (ju : ℍ) = (-2 * cinner zA (cbasis 0)) * (-2 * cinner (cbasis 1) zA) *
    (-2 * cinner zD (cbasis 1)) * (-2 * cinner (cbasis 0) zD) := by
  rw [cinner_cbasis, cinner_cbasis, cinner_cbasis_right4, cinner_cbasis_right4, val_ju', two_coe]
  ext <;> simp [zA, zD, qJ]; norm_num

theorem normSq_cinner_zA_zC : normSq (cinner zC zA) = 1 / 4 := by
  simp [cinner, Fin.sum_univ_four, zA, zC, normSq_def']; norm_num

theorem sum_normSq_zA : ∑ i, normSq (zA i) = 1 := by
  simp [normSq_of_isSChange isSChange_zA]

theorem normSq_cinner_sChange {t : Fin 4} {z : Fin 4 → ℍ} (hz : IsSChange t z) (i : Fin 4) :
    normSq (cinner z (cbasis i)) = 1 / 4 ∧ normSq (cinner (cbasis i) z) = 1 / 4 := by
  rw [normSq_cinner_cbasis', normSq_cinner_cbasis]; exact ⟨normSq_of_isSChange hz i, normSq_of_isSChange hz i⟩

section S1

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem lineOrbit_sSet {w : Fin 4 → ℍ} (hw : w ∈ sSet) :
    LineOrbit J (reflClosure J (fcomb J f '' sSet)) (fcomb J f (cbasis 0)) (fcomb J f w) := by
  have mem : ∀ b ∈ sBase, b ∈ sSet := fun b hb => ⟨1, normSq.map_one, b, hb, by simp⟩
  have hA : zA ∈ sBase := Or.inr ⟨0, isSChange_zA⟩
  have hzA := lineOrbit_adj hf (mem _ hA) (mem _ (Or.inl ⟨0, rfl⟩)) sum_normSq_zA
    (sum_normSq_cbasis4 0) (normSq_cinner_sChange isSChange_zA 0).1 (LineOrbit.self _)
  have base : ∀ b ∈ sBase, LineOrbit J (reflClosure J (fcomb J f '' sSet)) (fcomb J f (cbasis 0))
      (fcomb J f b) := by
    rintro b (⟨i, rfl⟩ | ⟨t, hz⟩)
    · exact lineOrbit_adj hf (mem _ (Or.inl ⟨i, rfl⟩)) (mem _ hA) (sum_normSq_cbasis4 i)
        sum_normSq_zA (normSq_cinner_sChange isSChange_zA i).2 hzA
    · exact lineOrbit_adj hf (mem _ (Or.inr ⟨t, hz⟩)) (mem _ (Or.inl ⟨0, rfl⟩))
        (sum_normSq_sBase (Or.inr ⟨t, hz⟩)) (sum_normSq_cbasis4 0)
        (normSq_cinner_sChange hz 0).1 (LineOrbit.self _)
  obtain ⟨q, -, b, hb, rfl⟩ := hw
  exact lineOrbit_lsmul (base b hb) q

/-- **Table II, row `S₁`.** For every root `a`, `K_a` is conjugate to `T`. -/
theorem unitStab_sSet_conj {w : Fin 4 → ℍ} (hw : w ∈ sSet) : ∃ s : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' sSet)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = cohenT := by
  have mem : ∀ b ∈ sBase, b ∈ sSet := fun b hb => ⟨1, normSq.map_one, b, hb, by simp⟩
  have e0 := mem _ (Or.inl ⟨0, rfl⟩)
  have e1 := mem _ (Or.inl ⟨1, rfl⟩)
  have n0 := sum_normSq_cbasis4 0
  have n1 := sum_normSq_cbasis4 1
  have nS : ∀ {t z}, IsSChange t z → ∑ i, normSq (z i) = 1 := fun hz =>
    sum_normSq_sBase (Or.inr ⟨_, hz⟩)
  have A := normSq_cinner_sChange isSChange_zA
  have B := normSq_cinner_sChange isSChange_zB
  have C := normSq_cinner_sChange isSChange_zC
  have D := normSq_cinner_sChange isSChange_zD
  have mA := mem _ (Or.inr ⟨_, isSChange_zA⟩)
  refine unitStab_conj_cohenT hf (B := sBase) (fun _ hb => sum_normSq_sBase hb)
    (fun _ ha _ hc => isHurwitz_sBase ha hc) (fun w hw => ?_) (Or.inl ⟨0, rfl⟩) ?_ ?_ ?_
    (fun w hw => lineOrbit_sSet hf hw) hw
  · obtain ⟨q, hq, b, hb, rfl⟩ := hw
    exact ReflGen.lsmul q hq (ReflGen.base hb)
  · exact mem_unitStab_walk4 hf e0 (mem _ (Or.inr ⟨_, isSChange_zB⟩)) mA e1 n0
      (nS isSChange_zB) (nS isSChange_zA) n1 (A 0).1 (A 1).2 (B 1).1 (B 0).2 sWalk_i
  · exact mem_unitStab_walk4 hf e0 (mem _ (Or.inr ⟨_, isSChange_zD⟩)) mA e1 n0
      (nS isSChange_zD) (nS isSChange_zA) n1 (A 0).1 (A 1).2 (D 1).1 (D 0).2 sWalk_j
  · exact mem_unitStab_walk3 hf e0 (mem _ (Or.inr ⟨_, isSChange_zC⟩)) mA n0
      (nS isSChange_zC) (nS isSChange_zA) (A 0).1 normSq_cinner_zA_zC (C 0).2 sWalk_ω

end S1

/-! ### The system `U` -/

theorem cbasis_castSucc (i : Fin 4) : (cbasis (Fin.castSucc i) : Fin 5 → ℍ) = ext5 (cbasis i) 0 := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [ext5_last]; exact ite_eq_right_iff.2 fun h => absurd h.symm (Fin.castSucc_ne_last i)
  | cast j => simp [cbasis, Fin.castSucc_inj]

theorem cinner_ext5_zero (a b : Fin 4 → ℍ) : cinner (ext5 a 0) (ext5 b 0) = cinner a b := by
  rw [cinner_ext5]; simp

section U

variable [FiniteDimensional ℂ V] {f : Fin 5 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

theorem lineOrbit_uSet {w : Fin 5 → ℍ} (hw : w ∈ uSet) :
    LineOrbit J (reflClosure J (fcomb J f '' uSet)) (fcomb J f (cbasis (Fin.castSucc 0)))
      (fcomb J f w) := by
  set G := reflClosure J (fcomb J f '' uSet)
  set e := fcomb J f (cbasis (Fin.castSucc (0 : Fin 4)))
  have nU : ∀ w ∈ uSet, ∑ i, normSq (w i) = 1 := fun w hw =>
    ((reflGen_of_mem_uSet hw).mapsTo (O := hurwitzRing) (fun _ hb => sum_normSq_uBase hb)
      (fun _ ha _ hc => isHurwitz_uBase ha hc)).1
  have mC : ∀ i : Fin 5, cbasis i ∈ uSet := fun i => ⟨1, normSq.map_one, Or.inl ⟨i, by simp⟩⟩
  have mS : ∀ {t z}, IsSChange t z → ext5 z 0 ∈ uSet := fun {t z} hz =>
    ⟨1, normSq.map_one, Or.inr (Or.inl ⟨t, z, hz, by simp⟩)⟩
  have mU : ∀ {l t z}, IsUChange l t z → ext5 z half ∈ uSet := fun {l t z} hz =>
    ⟨1, normSq.map_one, Or.inr (Or.inr ⟨l, t, z, hz, by simp⟩)⟩
  have adj : ∀ {a b}, a ∈ uSet → b ∈ uSet → normSq (cinner a b) = 1 / 4 →
      LineOrbit J G e (fcomb J f b) → LineOrbit J G e (fcomb J f a) := fun ha hb ht h =>
    lineOrbit_adj hf ha hb (nU _ ha) (nU _ hb) ht h
  have hS : ∀ {t z}, IsSChange t z → LineOrbit J G e (fcomb J f (ext5 z 0)) := fun hz =>
    adj (mS hz) (mC _) (by rw [normSq_cinner_cbasis', ext5_castSucc]; exact normSq_of_isSChange hz 0)
      (LineOrbit.self _)
  have hC : ∀ i : Fin 4, LineOrbit J G e (fcomb J f (cbasis (Fin.castSucc i))) := fun i =>
    adj (mC _) (mS isSChange_zA)
      (by rw [normSq_cinner_cbasis, ext5_castSucc]; exact normSq_of_isSChange isSChange_zA i)
      (hS isSChange_zA)
  have hU0 : IsUChange 0 0 (uD 0 0) := fun i => Or.inl rfl
  have hY : LineOrbit J G e (fcomb J f (ext5 (uD 0 0) half)) :=
    adj (mU hU0) (mC _) (by rw [normSq_cinner_cbasis', ext5_castSucc]; exact uD_normSq 0 0 1 (by decide))
      (hC 1)
  have hL : LineOrbit J G e (fcomb J f (cbasis (Fin.last 4))) :=
    adj (mC _) (mU hU0) (by rw [normSq_cinner_cbasis, ext5_last, half, normSq_coe]; norm_num) hY
  have hUc : ∀ {l t z}, IsUChange l t z → LineOrbit J G e (fcomb J f (ext5 z half)) := fun hz =>
    adj (mU hz) (mC _) (by rw [normSq_cinner_cbasis', ext5_last, half, normSq_coe]; norm_num) hL
  obtain ⟨q, -, ⟨i, rfl⟩ | ⟨t, z, hz, rfl⟩ | ⟨l, t, z, hz, rfl⟩⟩ := hw
  · refine lineOrbit_lsmul ?_ q
    induction i using Fin.lastCases with
    | last => exact hL
    | cast i => exact hC i
  · exact lineOrbit_lsmul (hS hz) q
  · exact lineOrbit_lsmul (hUc hz) q

/-- **Table II, row `U`.** For every root `a`, `K_a` is conjugate to `T`. -/
theorem unitStab_uSet_conj {w : Fin 5 → ℍ} (hw : w ∈ uSet) : ∃ s : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' uSet)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = cohenT := by
  have nU : ∀ w ∈ uSet, ∑ i, normSq (w i) = 1 := fun w hw =>
    ((reflGen_of_mem_uSet hw).mapsTo (O := hurwitzRing) (fun _ hb => sum_normSq_uBase hb)
      (fun _ ha _ hc => isHurwitz_uBase ha hc)).1
  have mC : ∀ i : Fin 5, cbasis i ∈ uSet := fun i => ⟨1, normSq.map_one, Or.inl ⟨i, by simp⟩⟩
  have mS : ∀ {t z}, IsSChange t z → ext5 z 0 ∈ uSet := fun {t z} hz =>
    ⟨1, normSq.map_one, Or.inr (Or.inl ⟨t, z, hz, by simp⟩)⟩
  have e0 := mC (Fin.castSucc 0)
  have e1 := mC (Fin.castSucc 1)
  have A := normSq_cinner_sChange isSChange_zA
  have B := normSq_cinner_sChange isSChange_zB
  have C := normSq_cinner_sChange isSChange_zC
  have D := normSq_cinner_sChange isSChange_zD
  simp only [cbasis_castSucc] at e0 e1 ⊢
  have c := cinner_ext5_zero
  refine unitStab_conj_cohenT hf (B := uBase) (fun _ hb => sum_normSq_uBase hb)
    (fun _ ha _ hc => isHurwitz_uBase ha hc) (fun _ hw => reflGen_of_mem_uSet hw)
    (cbasis_mem_uBase (Fin.castSucc 0)) ?_ ?_ ?_ (fun w hw => ?_) hw
  · rw [cbasis_castSucc]
    refine mem_unitStab_walk4 hf e0 (mS isSChange_zB) (mS isSChange_zA) e1 (nU _ e0)
      (nU _ (mS isSChange_zB)) (nU _ (mS isSChange_zA)) (nU _ e1) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [c] <;> first | exact sWalk_i | exact (A 0).1 | exact (A 1).2 | exact (B 1).1 |
        exact (B 0).2
  · rw [cbasis_castSucc]
    refine mem_unitStab_walk4 hf e0 (mS isSChange_zD) (mS isSChange_zA) e1 (nU _ e0)
      (nU _ (mS isSChange_zD)) (nU _ (mS isSChange_zA)) (nU _ e1) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [c] <;> first | exact sWalk_j | exact (A 0).1 | exact (A 1).2 | exact (D 1).1 |
        exact (D 0).2
  · rw [cbasis_castSucc]
    refine mem_unitStab_walk3 hf e0 (mS isSChange_zC) (mS isSChange_zA) (nU _ e0)
      (nU _ (mS isSChange_zC)) (nU _ (mS isSChange_zA)) ?_ ?_ ?_ ?_ <;>
      simp only [c] <;> first | exact sWalk_ω | exact (A 0).1 | exact normSq_cinner_zA_zC |
        exact (C 0).2
  · exact lineOrbit_uSet hf hw

end U

/-! ### Orbits in `S₂` and `S₃` -/

theorem normSq_dvR (i : Fin 4) : normSq (dvR i) = 1 / 4 := by
  rw [dvR_eq]; fin_cases i <;> simp [normSq_def'] <;> norm_num

theorem normSq_dv_zero {β : Fin 4 → ℍ} (h : β 0 = 1) : normSq (dv β 0) = 1 / 4 := by
  simp [dv, h, normSq_coe]; norm_num

/-- `(e₀ + u e₁)/√2` meets `(1, i, j, k)/2` or `(1, 1, 1, 1)/2` with `|⟨·, ·⟩|² = 1/4`. -/
theorem normSq_cinner_pv01 {u : ℍ} (hu : u ∈ phQ8) :
    normSq (cinner (pv 0 1 u) dvI) = 1 / 4 ∨ normSq (cinner (pv 0 1 u) dvR) = 1 / 4 := by
  simp only [cinner_pv (0 : Fin 4) 1 (by decide), map_mul, normSq_isq, dvI_eq, dvR_eq]
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp [normSq_def']; norm_num
  · left; simp [normSq_def']; norm_num
  · right; simp [normSq_def', qI]; norm_num
  · right; simp [normSq_def', qI]; norm_num
  · right; simp [normSq_def', qJ]; norm_num
  · right; simp [normSq_def', qJ]; norm_num
  · right; simp [normSq_def', qK]; norm_num
  · right; simp [normSq_def', qK]; norm_num

/-- A permutation `σ` of `Fin 4` with `σ l = 0` and `σ m = 1`. -/
theorem exists_perm_zero_one {l m : Fin 4} (hlm : l ≠ m) :
    ∃ σ : Equiv.Perm (Fin 4), σ l = 0 ∧ σ m = 1 := by
  set τ := Equiv.swap (0 : Fin 4) l
  have hτl : τ l = 0 := Equiv.swap_apply_right _ _
  have hτm : τ m ≠ 0 := fun h => hlm (τ.injective (h.trans hτl.symm)).symm
  refine ⟨Equiv.swap 1 (τ m) * τ, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hτl]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hτm.symm
  · simp only [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_right _ _

theorem pv_eq_comp {l m : Fin 4} {σ : Equiv.Perm (Fin 4)} (hl : σ l = 0) (hm : σ m = 1) (u : ℍ) :
    pv l m u = fun j => pv 0 1 u (σ j) := by
  have h0 : ∀ j, σ j = 0 ↔ j = l := fun j => ⟨fun h => σ.injective (h.trans hl.symm), fun h => h ▸ hl⟩
  have h1 : ∀ j, σ j = 1 ↔ j = m := fun j => ⟨fun h => σ.injective (h.trans hm.symm), fun h => h ▸ hm⟩
  funext j
  simp only [pv, cbasis, h0, h1]

section OrbitS

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
  {X : Set (Fin 4 → ℍ)} (hn : ∀ w ∈ X, ∑ i, normSq (w i) = 1)
  (hpv : ∀ x y : Fin 4, x ≠ y → pv x y (-1) ∈ X)
include hf hn hpv

theorem lineOrbit_perm4 {e : V} {w : Fin 4 → ℍ} (σ : Equiv.Perm (Fin 4))
    (h : LineOrbit J (reflClosure J (fcomb J f '' X)) e (fcomb J f w)) :
    LineOrbit J (reflClosure J (fcomb J f '' X)) e (fcomb J f fun j => w (σ j)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => exact h
  | swap_mul g x y hxy ih =>
    have := lineOrbit_crefl hf (hpv x y hxy) (norm_fcomb_of_sum hf (hn _ (hpv x y hxy))) h
    rw [crefl_pv_neg_one hxy] at this
    exact ih this

omit hpv in
theorem lineOrbit_dv (h0 : cbasis 0 ∈ X) {β : Fin 4 → ℍ} (hβ : dv β ∈ X) (hβ0 : β 0 = 1) :
    LineOrbit J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) (fcomb J f (dv β)) :=
  lineOrbit_adj hf hβ h0 (hn _ hβ) (hn _ h0)
    (by rw [normSq_cinner_cbasis']; exact normSq_dv_zero hβ0) (LineOrbit.self _)

omit hpv in
theorem lineOrbit_cbasisS (h0 : cbasis 0 ∈ X) (hR : dvR ∈ X) (hc : ∀ i, cbasis i ∈ X) (i : Fin 4) :
    LineOrbit J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) (fcomb J f (cbasis i)) :=
  lineOrbit_adj hf (hc i) hR (hn _ (hc i)) (hn _ hR)
    (by rw [normSq_cinner_cbasis]; exact normSq_dvR i) (lineOrbit_dv hf hn h0 hR rfl)

theorem lineOrbit_pvS (h0 : cbasis 0 ∈ X) (hI : dvI ∈ X) (hR : dvR ∈ X) {u : ℍ} (hu : u ∈ phQ8)
    (h01 : pv 0 1 u ∈ X) {l m : Fin 4} (hlm : l ≠ m) :
    LineOrbit J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0)) (fcomb J f (pv l m u)) := by
  have h : LineOrbit J (reflClosure J (fcomb J f '' X)) (fcomb J f (cbasis 0))
      (fcomb J f (pv 0 1 u)) := by
    rcases normSq_cinner_pv01 hu with h | h
    · exact lineOrbit_adj hf h01 hI (hn _ h01) (hn _ hI) h (lineOrbit_dv hf hn h0 hI rfl)
    · exact lineOrbit_adj hf h01 hR (hn _ h01) (hn _ hR) h (lineOrbit_dv hf hn h0 hR rfl)
  obtain ⟨σ, hl, hm⟩ := exists_perm_zero_one hlm
  rw [pv_eq_comp hl hm]
  exact lineOrbit_perm4 hf hn hpv σ h

end OrbitS

theorem reflGen_of_mem_s3Set {w : Fin 4 → ℍ} (hw : w ∈ s3Set) : ReflGen s3Base w := by
  obtain ⟨q, hq, h⟩ := exists_unit_mem_s3Base hw; exact ReflGen.of_lsmul_mem hq h

theorem sum_normSq_of_mem_s3Set {w : Fin 4 → ℍ} (hw : w ∈ s3Set) : ∑ i, normSq (w i) = 1 :=
  ((reflGen_of_mem_s3Set hw).mapsTo (O := hurwitzRing) (fun _ hb => sum_normSq_s3Base hb)
    (fun _ ha _ hc => isHurwitz_s3Base ha hc)).1

section S23

variable [FiniteDimensional ℂ V] {f : Fin 4 → V}
  (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0)
include hf

/-- **Table II, row `S₃`.** For every root `a`, `K_a` is conjugate to `T`. -/
theorem unitStab_s3Set_conj {w : Fin 4 → ℍ} (hw : w ∈ s3Set) : ∃ s : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' s3Set)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = cohenT := by
  have hn := fun w (hw : w ∈ s3Set) => sum_normSq_of_mem_s3Set hw
  have hpv : ∀ x y : Fin 4, x ≠ y → pv x y (-1) ∈ s3Set := fun x y hxy =>
    pv_mem_s3Set hxy (by simp [phQ8])
  have h0 := cbasis_mem_s3Set 0
  have hI := s2Set_subset_s3Set dvI_mem_s2Set
  have hR := s2Set_subset_s3Set dvR_mem_s2Set
  obtain ⟨hi, hj, hω⟩ := mem_unitStab_of_S2 hf h0 (cbasis_mem_s3Set 1) (cbasis_mem_s3Set 2) hI
    (s2Set_subset_s3Set dvW_mem_s2Set) hR
  refine unitStab_conj_cohenT hf (B := s3Base) (fun _ hb => sum_normSq_s3Base hb)
    (fun _ ha _ hc => isHurwitz_s3Base ha hc) (fun _ hw => reflGen_of_mem_s3Set hw)
    (Or.inl ⟨0, rfl⟩) hi hj hω (fun w hw => ?_) hw
  obtain ⟨q, -, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, h3, rfl⟩⟩ := hw
  · exact lineOrbit_lsmul (lineOrbit_cbasisS hf hn h0 hR cbasis_mem_s3Set i) q
  · exact lineOrbit_lsmul (lineOrbit_pvS hf hn hpv h0 hI hR hu
      (pv_mem_s3Set (by decide) hu) hlm) q
  · exact lineOrbit_lsmul (lineOrbit_dv hf hn h0 (dv_mem_s3Set hβ0 hβ h3) hβ0) q

/-- **Table II, row `S₂`.** For every root `a`, `K_a` is conjugate to `T`. -/
theorem unitStab_s2Set_conj {w : Fin 4 → ℍ} (hw : w ∈ s2Set) : ∃ s : ℍˣ,
    (unitStab J (reflClosure J (fcomb J f '' s2Set)) (fcomb J f w)).map
      (MulAut.conj s).toMonoidHom = cohenT := by
  have hn := fun w (hw : w ∈ s2Set) => sum_normSq_of_mem_s3Set (s2Set_subset_s3Set hw)
  have mpv : ∀ {x y : Fin 4} {u : ℍ}, x ≠ y → u ∈ phC2 → pv x y u ∈ s2Set := fun hxy hu =>
    ⟨1, normSq.map_one, Or.inr (Or.inl ⟨_, _, _, hxy, hu, by simp⟩)⟩
  have hpv : ∀ x y : Fin 4, x ≠ y → pv x y (-1) ∈ s2Set := fun x y hxy =>
    mpv hxy (by simp [phC2])
  have h0 := cbasis_mem_s2Set 0
  obtain ⟨hi, hj, hω⟩ := mem_unitStab_of_S2 hf h0 (cbasis_mem_s2Set 1) (cbasis_mem_s2Set 2)
    dvI_mem_s2Set dvW_mem_s2Set dvR_mem_s2Set
  refine unitStab_conj_cohenT hf (B := s3Base) (fun _ hb => sum_normSq_s3Base hb)
    (fun _ ha _ hc => isHurwitz_s3Base ha hc)
    (fun _ hw => reflGen_of_mem_s3Set (s2Set_subset_s3Set hw))
    (Or.inl ⟨0, rfl⟩) hi hj hω (fun w hw => ?_) hw
  obtain ⟨q, -, ⟨i, rfl⟩ | ⟨l, m, u, hlm, hu, rfl⟩ | ⟨β, hβ0, hβ, rfl⟩ |
    ⟨β, c, hc, hβ0, hβ, rfl⟩⟩ := hw
  · exact lineOrbit_lsmul (lineOrbit_cbasisS hf hn h0 dvR_mem_s2Set cbasis_mem_s2Set i) q
  · have hu8 : u ∈ phQ8 := by rcases hu with rfl | rfl <;> simp [phQ8]
    exact lineOrbit_lsmul (lineOrbit_pvS hf hn hpv h0 dvI_mem_s2Set dvR_mem_s2Set hu8
      (mpv (by decide) hu) hlm) q
  · exact lineOrbit_lsmul (lineOrbit_dv hf hn h0
      ⟨1, normSq.map_one, Or.inr (Or.inr (Or.inl ⟨β, hβ0, hβ, by simp⟩))⟩ hβ0) q
  · exact lineOrbit_lsmul (lineOrbit_dv hf hn h0
      ⟨1, normSq.map_one, Or.inr (Or.inr (Or.inr ⟨β, c, hc, hβ0, hβ, by simp⟩))⟩ hβ0) q

end S23

end SymplecticReflectionGroup
