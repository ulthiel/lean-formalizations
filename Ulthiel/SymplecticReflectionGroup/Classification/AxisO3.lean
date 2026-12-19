/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisPGroups

/-!
# The axes `A₅`

Let `v₁, …, v₅ ∈ ℝ⁵` have Gram matrix `(1 + δᵢⱼ)/2` and `u = (0, v₁, …, v₅)`. The points
`u₀, …, u₅` are the vertices of a regular simplex with edges of length one, and the axes `A₅` are
the differences `uᵢ - uⱼ`. A permutation `π` of `{0, …, 5}` acts linearly by
`P_π(uᵢ - uⱼ) = u_{πᵢ} - u_{πⱼ}` (`pmat`), with `det P_π = sign π` (`det_pmat`); a transposition
acts as the reflection in `uᵢ - uⱼ`.

An isometry mapping the axes into themselves is `±P_π` (`eq_smul_pmat`): the five axes
`uᵢ - uⱼ`, `j ≠ i`, have pairwise inner products `1/2`, and such a set of five axes consists of
the axes starting at one vertex or of those ending at one vertex.

For a finite primitive group `G` with axes `A₅`, `ρ(G)` consists of the maps `sign(π) P_π`
(`IsQFrame.mem_iff_pmat`): `ρ(g) = ±P_π` has determinant one, and conversely `sign(π) P_π` is a
product of the maps `-σ_z = ρ(s_z)` for transpositions.

This settles the axes `A₅`, which give the group `O₃`, in the classification of the primitive
groups of rank two (`SymplecticReflectionGroup.OrderThree.classification_four`). The arguments are
our own.
-/

@[expose] public section

open Module Equiv UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

section Simplex

variable {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)

/-- The vertices `u = (0, v₁, …, v₅)` of the simplex. -/
def uvec (v : Fin 5 → Fin 5 → ℝ) (i : Fin 6) : Fin 5 → ℝ := (Fin.cons 0 v : Fin 6 → Fin 5 → ℝ) i

theorem uvec_zero : uvec v 0 = 0 := rfl

theorem uvec_succ (k : Fin 5) : uvec v k.succ = v k := rfl

include hv

theorem dot_uvec (i j : Fin 6) : dot (uvec v i) (uvec v j) =
    ((if i = 0 then 0 else 1) + (if j = 0 then 0 else 1) - 1 + (if i = j then 1 else 0)) / 2 := by
  rw [uvec, uvec, dot_cons hv]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;> simp_all

/-- **Inner products of the axes `A₅`.** -/
theorem dot_uvec_sub (i j k l : Fin 6) : dot (uvec v i - uvec v j) (uvec v k - uvec v l) =
    ((if i = k then 1 else 0) - (if i = l then 1 else 0) - (if j = k then 1 else 0) +
      (if j = l then 1 else 0)) / 2 := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_uvec hv, dot_uvec hv, dot_uvec hv,
    dot_uvec hv]
  ring

theorem dot_uvec_sub_self {i j : Fin 6} (hij : i ≠ j) :
    dot (uvec v i - uvec v j) (uvec v i - uvec v j) = 1 := by
  rw [dot_uvec_sub hv]; simp [hij, Ne.symm hij]

/-- Two axes `uᵢ - uⱼ`, `uₖ - uₗ` are equal only if `i = k` and `j = l`. -/
theorem eq_of_uvec_sub_eq {i j k l : Fin 6} (hij : i ≠ j) (hkl : k ≠ l)
    (e : uvec v i - uvec v j = uvec v k - uvec v l) : i = k ∧ j = l := by
  have := dot_uvec_sub_self hv hij
  rw [congrArg (dot (uvec v i - uvec v j)) e, dot_uvec_sub hv] at this
  by_contra hne
  rw [not_and_or] at hne
  rcases hne with h1 | h1 <;> by_cases h2 : i = l <;> by_cases h3 : j = k <;> by_cases h4 : j = l <;>
    by_cases h5 : i = k <;> simp_all <;> norm_num at this

/-- The vectors `v` form a basis. -/
noncomputable def vbasis : Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_gramA hv) (by simp)

theorem vbasis_apply (k : Fin 5) : vbasis hv k = v k := by
  simp [vbasis]

/-- The linear map `P_π` induced by a permutation of the vertices. -/
noncomputable def pmat (π : Perm (Fin 6)) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  (vbasis hv).constr ℝ fun k => uvec v (π k.succ) - uvec v (π 0)

theorem pmat_uvec (π : Perm (Fin 6)) (i : Fin 6) :
    pmat hv π (uvec v i) = uvec v (π i) - uvec v (π 0) := by
  cases i using Fin.cases with
  | zero => rw [uvec_zero, _root_.map_zero, sub_self]
  | succ k => rw [uvec_succ, ← vbasis_apply hv, pmat, Basis.constr_basis]

theorem pmat_sub (π : Perm (Fin 6)) (i j : Fin 6) :
    pmat hv π (uvec v i - uvec v j) = uvec v (π i) - uvec v (π j) := by
  rw [_root_.map_sub, pmat_uvec, pmat_uvec]; abel

theorem pmat_ext {T T' : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (h : ∀ k, T (v k) = T' (v k)) : T = T' :=
  (vbasis hv).ext fun k => by rw [vbasis_apply]; exact h k

theorem pmat_mul (π τ : Perm (Fin 6)) : pmat hv (π * τ) = pmat hv π ∘ₗ pmat hv τ :=
  pmat_ext hv fun k => by
    rw [LinearMap.comp_apply, ← uvec_succ (v := v) k, pmat_uvec, pmat_uvec, pmat_sub]; rfl

theorem pmat_one : pmat hv 1 = LinearMap.id :=
  pmat_ext hv fun k => by
    rw [← uvec_succ (v := v) k, pmat_uvec]; simp [uvec_zero]

/-- **A transposition acts as the reflection in `uᵢ - uⱼ`.** -/
theorem pmat_swap {i j : Fin 6} (hij : i ≠ j) :
    pmat hv (Equiv.swap i j) = -negRefl (uvec v i - uvec v j) :=
  pmat_ext hv fun k => by
    rw [← uvec_succ (v := v) k, pmat_uvec, LinearMap.neg_apply, negRefl_apply]
    have e : uvec v k.succ = uvec v k.succ - uvec v 0 := by rw [uvec_zero, sub_zero]
    rw [e, dot_uvec_sub hv]
    have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
    by_cases hi : i = 0
    · subst hi
      by_cases hjk : j = k.succ
      · subst hjk; simp [hij, uvec_zero]; module
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 (Ne.symm hjk)]
        simp [Ne.symm hij, hjk, Ne.symm hk0, uvec_zero]; module
    by_cases hj : j = 0
    · subst hj
      by_cases hik : i = k.succ
      · subst hik; simp [hij, Ne.symm hij, uvec_zero]; module
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) hk0]
        simp [hij, hik, Ne.symm hk0, uvec_zero]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
    by_cases hik : i = k.succ
    · subst hik; simp [Ne.symm hij, hi, hj, uvec_zero]
    by_cases hjk : j = k.succ
    · subst hjk
      simp [hij, hi, hj, uvec_zero]; module
    simp [hik, hjk, hi, hj, uvec_zero,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)]

/-- **`det P_π = sign π`.** -/
theorem det_pmat (π : Perm (Fin 6)) : LinearMap.det (pmat hv π) = Perm.sign π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [pmat_one, LinearMap.det_id]; simp
  | swap_mul τ i j hij ih =>
    rw [pmat_mul, LinearMap.det_comp, ih, pmat_swap hv hij, ← neg_one_smul ℝ (negRefl _),
      LinearMap.det_smul, det_negRefl (dot_uvec_sub_self hv hij), map_mul,
      Perm.sign_swap hij]
    norm_num

omit hv in
theorem share_of_dot {p q p' q' : Fin 6} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (h : ((if p = p' then 1 else 0) - (if p = q' then 1 else 0) - (if q = p' then 1 else 0) +
      (if q = q' then 1 else 0)) / 2 = (1 / 2 : ℝ)) : (p = p' ∧ q ≠ q') ∨ (p ≠ p' ∧ q = q') := by
  by_cases h1 : p = p' <;> by_cases h2 : q = q' <;> by_cases h3 : p = q' <;>
    by_cases h4 : q = p' <;> simp_all <;> norm_num at h

/-- **Isometries preserving the axes `A₅` are `±P_π`.** -/
theorem eq_smul_pmat {T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} (hT : ∀ y y', dot (T y) (T y') = dot y y')
    (hTY : ∀ y ∈ a5Set v, T y ∈ a5Set v) :
    ∃ π : Perm (Fin 6), ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ T = c • pmat hv π := by
  have himg : ∀ i j, i ≠ j → ∃ p q, p ≠ q ∧ T (uvec v i - uvec v j) = uvec v p - uvec v q :=
    fun i j hij => hTY _ ⟨i, j, hij, rfl⟩
  have hneg : ∀ i j, T (uvec v j - uvec v i) = -T (uvec v i - uvec v j) := fun i j => by
    rw [← _root_.map_neg, neg_sub]
  -- the images of a star share their first or their last vertex
  have sh : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → ∀ p q p' q', p ≠ q → p' ≠ q' →
      T (uvec v i - uvec v j) = uvec v p - uvec v q →
      T (uvec v i - uvec v k) = uvec v p' - uvec v q' → (p = p' ∧ q ≠ q') ∨ (p ≠ p' ∧ q = q') := by
    intro i j k hj hk hjk p q p' q' hpq hpq' ej ek
    have := hT (uvec v i - uvec v j) (uvec v i - uvec v k)
    rw [ej, ek, dot_uvec_sub hv, dot_uvec_sub hv] at this
    exact share_of_dot hpq hpq' (by rw [this]; simp [Ne.symm hk, hj, hjk])
  have star : ∀ i, ∃ c : ℝ, ∃ a : Fin 6, (c = 1 ∨ c = -1) ∧
      ∀ j, j ≠ i → ∃ x, x ≠ a ∧ T (uvec v i - uvec v j) = c • (uvec v a - uvec v x) := by
    intro i
    obtain ⟨j1, j2, h12, h1i, -, h2i, -⟩ := exists_two_ne i i
    obtain ⟨p1, q1, hpq1, e1⟩ := himg i j1 (Ne.symm h1i)
    obtain ⟨p2, q2, hpq2, e2⟩ := himg i j2 (Ne.symm h2i)
    rcases sh i j1 j2 h1i h2i h12 _ _ _ _ hpq1 hpq2 e1 e2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · refine ⟨1, p1, Or.inl rfl, fun j hj => ?_⟩
      obtain ⟨p, q, hpq, e⟩ := himg i j (Ne.symm hj)
      have hp1 : p = p1 := by
        by_cases hj1 : j = j1
        · subst hj1; rw [e1] at e; exact (eq_of_uvec_sub_eq hv hpq1 hpq e).1.symm
        rcases sh i j j1 hj h1i hj1 p q p1 q1 hpq hpq1 e e1 with ⟨h', -⟩ | ⟨h', hq'⟩
        · exact h'
        exfalso
        by_cases hj2 : j = j2
        · subst hj2; rw [e2] at e
          exact h' ((eq_of_uvec_sub_eq hv hpq2 hpq e).1.symm.trans hp.symm)
        rcases sh i j j2 hj h2i hj2 p q p2 q2 hpq hpq2 e e2 with ⟨h'', -⟩ | ⟨-, h''⟩
        · exact h' (h''.trans hp.symm)
        · exact hq (hq'.symm.trans h'')
      exact ⟨q, by rw [← hp1]; exact Ne.symm hpq, by rw [e, hp1, one_smul]⟩
    · refine ⟨-1, q1, Or.inr rfl, fun j hj => ?_⟩
      obtain ⟨p, q, hpq, e⟩ := himg i j (Ne.symm hj)
      have hq1 : q = q1 := by
        by_cases hj1 : j = j1
        · subst hj1; rw [e1] at e; exact (eq_of_uvec_sub_eq hv hpq1 hpq e).2.symm
        rcases sh i j j1 hj h1i hj1 p q p1 q1 hpq hpq1 e e1 with ⟨hp', hq'⟩ | ⟨-, h'⟩
        · exfalso
          by_cases hj2 : j = j2
          · subst hj2; rw [e2] at e
            exact hq' ((eq_of_uvec_sub_eq hv hpq2 hpq e).2.symm.trans hq.symm)
          rcases sh i j j2 hj h2i hj2 p q p2 q2 hpq hpq2 e e2 with ⟨h'', -⟩ | ⟨-, h''⟩
          · exact hp (hp'.symm.trans h'')
          · exact hq' (h''.trans hq.symm)
        · exact h'
      exact ⟨p, by rw [← hq1]; exact hpq, by rw [e, hq1]; module⟩
  choose c a hc hstar using star
  have hc0 : ∀ i, c i ≠ 0 := fun i => by rcases hc i with h | h <;> rw [h] <;> norm_num
  -- pairs with equal and with different signs
  have pair : ∀ i j, i ≠ j → ∃ x x', x ≠ a i ∧ x' ≠ a j ∧
      T (uvec v i - uvec v j) = c i • (uvec v (a i) - uvec v x) ∧
      c j • (uvec v (a j) - uvec v x') = -(c i • (uvec v (a i) - uvec v x)) := by
    intro i j hij
    obtain ⟨x, hx, e⟩ := hstar i j (Ne.symm hij)
    obtain ⟨x', hx', e'⟩ := hstar j i hij
    exact ⟨x, x', hx, hx', e, by rw [← e', ← e, hneg]⟩
  have P1 : ∀ i j, i ≠ j → c i = c j →
      T (uvec v i - uvec v j) = c i • (uvec v (a i) - uvec v (a j)) ∧ a i ≠ a j := by
    intro i j hij hcij
    obtain ⟨x, x', hx, hx', e, e'⟩ := pair i j hij
    rw [hcij, ← smul_neg, neg_sub] at e'
    have := eq_of_uvec_sub_eq hv hx'.symm hx (smul_right_injective _ (hc0 j) e')
    rw [e, ← this.1, hcij]
    exact ⟨rfl, fun h => hx (by rw [← this.1, h])⟩
  have P2 : ∀ i j, i ≠ j → c i ≠ c j → a i = a j := by
    intro i j hij hcij
    obtain ⟨x, x', hx, hx', -, e'⟩ := pair i j hij
    have hcj : c j = -c i := by
      rcases hc i with h1 | h1 <;> rcases hc j with h2 | h2 <;> rw [h1, h2] at hcij ⊢ <;>
        first | exact absurd rfl hcij | norm_num
    rw [hcj, neg_smul, neg_inj] at e'
    exact (eq_of_uvec_sub_eq hv hx'.symm hx.symm (smul_right_injective _ (hc0 i) e')).1.symm
  -- the signs agree
  have hconst : ∀ i j, c i = c j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    by_contra hcij
    obtain ⟨k, -, -, hki, hkj, -, -⟩ := exists_two_ne i j
    have hk : c k = c i ∨ c k = c j := by
      by_contra hne
      push Not at hne
      rcases hc i with h1 | h1 <;> rcases hc j with h2 | h2 <;> rcases hc k with h3 | h3 <;>
        (rw [h1, h2] at hcij; rw [h1, h2, h3] at hne) <;>
        first | exact absurd rfl hcij | norm_num at hne
    rcases hk with hk | hk
    · have h1 := (P1 i k (Ne.symm hki) hk.symm).2
      have h2 := P2 j k (Ne.symm hkj) (by rw [hk]; exact Ne.symm hcij)
      exact h1 ((P2 i j hij hcij).trans h2)
    · have h1 := (P1 j k (Ne.symm hkj) hk.symm).2
      have h2 := P2 i k (Ne.symm hki) (by rw [hk]; exact hcij)
      exact h1 ((P2 i j hij hcij).symm.trans h2)
  have hinj : Function.Injective a := fun i j e => by
    by_contra hij
    exact (P1 i j hij (hconst i j)).2 e
  set π := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, c 0, hc 0, pmat_ext hv fun k => ?_⟩
  rw [← uvec_succ (v := v) k, LinearMap.smul_apply, pmat_uvec]
  have e := (P1 k.succ 0 (Fin.succ_ne_zero k) (hconst _ _)).1
  rw [uvec_zero, sub_zero] at e
  rw [e, hconst k.succ 0]; rfl

end Simplex

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
  {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
  (hA : axisSet J a f G = a5Set v)
include h hV hGJ hA

/-- `ρ(G)` contains every `sign(π) P_π`: a transposition gives `-σ_z = ρ(s_z)` for an axis
`z = uᵢ - uⱼ`. -/
theorem IsQFrame.exists_rho_pmat (π : Perm (Fin 6)) :
    ∃ k ∈ G, rho (qmat J a f k) = ((Perm.sign π : ℤ) : ℝ) • pmat hv π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, G.one_mem, by rw [h.rho_one hV, pmat_one]; simp⟩
  | swap_mul τ i j hij ih =>
    obtain ⟨k, hk, ek⟩ := ih
    have hz : uvec v i - uvec v j ∈ axisSet J a f G := hA ▸ ⟨i, j, hij, rfl⟩
    obtain ⟨b, ⟨r, hrG, hq⟩, hb⟩ := hz
    have hb' : axis (qcrd J a f b) = uvec v i - uvec v j := hb
    refine ⟨r * k, G.mul_mem hrG hk, ?_⟩
    rw [h.rho_mul hV (hGJ r hrG) (hGJ k hk), ek, h.rho_of_isQRoot hV hq, hb', pmat_mul,
      pmat_swap hv hij, map_mul, Perm.sign_swap hij]
    refine LinearMap.ext fun y => ?_
    simp

/-- **The groups with axes `A₅`.** `G` consists of the `g` with `ρ(g) = sign(π) P_π`. -/
theorem IsQFrame.mem_iff_pmat {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) :
    g ∈ G ↔ ∃ π : Perm (Fin 6), rho (qmat J a f g) = ((Perm.sign π : ℤ) : ℝ) • pmat hv π := by
  constructor
  · intro hgG
    obtain ⟨π, c, hc, e⟩ := eq_smul_pmat hv (h.dot_rho hV hg)
      (fun y hy => hA ▸ h.rho_mem_axisSet hV hgG hGJ (hA ▸ hy))
    refine ⟨π, ?_⟩
    have hdet := h.det_rho hV hg
    rw [e, LinearMap.det_smul, det_pmat, Module.finrank_fin_fun] at hdet
    rw [e]
    congr 1
    rcases hc with rfl | rfl <;> rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;>
      rw [hs] at hdet ⊢ <;> norm_num at hdet <;> norm_num
  · rintro ⟨π, e⟩
    obtain ⟨k, hk, ek⟩ := h.exists_rho_pmat hV hv hGJ hA π
    have hneg : ∀ y ∈ axisSet J a f G, -y ∈ axisSet J a f G := fun y hy => by
      rw [hA] at hy ⊢; exact neg_mem_a5Set hy
    have hy : uvec v 0 - uvec v 1 ∈ axisSet J a f G := hA ▸ ⟨0, 1, by decide, rfl⟩
    exact h.mem_of_rho_eq hV hGJ (h.neg_one_mem hV hGJ hneg hy) hg hk
      (fun y => by rw [e, ek])

end OrderThree

end SymplecticReflectionGroup
