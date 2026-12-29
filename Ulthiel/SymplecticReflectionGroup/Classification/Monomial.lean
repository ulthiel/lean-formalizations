/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Frame
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The quaternionic monomial groups `G_n(K, H)`

Let `e` be a quaternionic frame of `V` indexed by `ι`, and let `H ≤ K` be finite groups of unit
quaternions. The group `G(K, H)` [Coh80, Notation 2.8] consists of the unitary transformations `g`
commuting with `J` such that `g (e i) = d i • e (π i)` for a permutation `π` of `ι` and `d i ∈ K`
whose product lies in `H`. If `[K, K] ≤ H`, the product does not depend on the order of the
factors; we express the condition through the abelianization of `K`: the product of the images of
the `d i` lies in the image of `H`.

If `K` is finite and `[K, K] ≤ H ≤ K`, then `G(K, H)` is a symplectic reflection group, generated
by the symplectic reflections `diag(1, …, h, …, 1)` with `h ∈ H` and those interchanging two frame
vectors (`SymplecticReflectionGroup.isSymplecticReflectionGroup_monomialGroup`); the lines of the
frame form a system of imprimitivity; and for `K ≠ 1` and at least three lines, `G(K, H)` is
symplectically irreducible (`SymplecticReflectionGroup.isSymplecticallyIrreducible_monomialGroup`).
Conversely, a group containing all permutations of the frame and the elements `diag(k⁻¹, …, k, …)`
and `diag(h, 1, …, 1)` contains `G(K, H)` (`SymplecticReflectionGroup.monomialGroup_le`).

Used for the imprimitive groups of rank at least three
(`SymplecticReflectionGroup.eq_monomialGroup`) and for the monomial groups in the list of all groups
(`SymplecticReflectionGroup.cohen_classification`).

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module Quaternion Submodule
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (J : QuaternionicStructure V)
variable {ι : Type*} [Fintype ι]

/-- The image of `H ∩ K` in the abelianization of `K`. -/
def abelImage (K H : Subgroup ℍˣ) : Subgroup (Group.Abelianization K) :=
  (H.subgroupOf K).map Group.Abelianization.of

/-- The quaternionic monomial group `G(K, H)` with respect to `e` [Coh80, Notation 2.8]: the unitary
transformations commuting with `J` which map `e i` to `d i • e (π i)` for a permutation `π` and
`d i ∈ K` with product in `H`. -/
def monomialGroup (e : ι → V) (K H : Subgroup ℍˣ) : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | (∀ x, J (g x) = g (J x)) ∧ ∃ (π : Equiv.Perm ι) (d : ι → K),
    (∏ i, Group.Abelianization.of (d i)) ∈ abelImage K H ∧
      ∀ i, g (e i) = J.qsmul (((d i : ℍˣ) : ℍ)) (e (π i))}
  one_mem' := ⟨fun _ => rfl, 1, fun _ => 1, by simp [abelImage], fun i => by simp⟩
  mul_mem' := by
    rintro g h ⟨hgJ, π, d, hd, hg⟩ ⟨hhJ, τ, c, hc, hh⟩
    refine ⟨fun x => by change J (g (h x)) = g (h (J x)); rw [hgJ, hhJ], π * τ,
      fun i => c i * d (τ i), ?_, fun i => ?_⟩
    · simp only [map_mul, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp τ (fun i => Group.Abelianization.of (d i))]
      exact (abelImage K H).mul_mem hc hd
    · change g (h (e i)) = _
      rw [hh, J.map_qsmul g hgJ, hg, ← J.mul_qsmul]
      rfl
  inv_mem' := by
    rintro g ⟨hgJ, π, d, hd, hg⟩
    have hg' : ∀ x, J (g⁻¹ x) = g⁻¹ (J x) := fun x => by
      apply g.injective
      rw [← hgJ]
      simp [LinearIsometryEquiv.coe_inv]
    refine ⟨hg', π⁻¹, fun i => (d (π⁻¹ i))⁻¹, ?_, fun i => ?_⟩
    · simp only [map_inv, Finset.prod_inv_distrib]
      rw [Equiv.prod_comp π⁻¹ (fun i => Group.Abelianization.of (d i))]
      exact (abelImage K H).inv_mem hd
    · apply g.injective
      have := hg (π⁻¹ i)
      rw [show π (π⁻¹ i) = i from π.apply_symm_apply i] at this
      rw [show g (g⁻¹ (e i)) = e i by simp [LinearIsometryEquiv.coe_inv], J.map_qsmul g hgJ]
      rw [show g (e (π⁻¹ i)) = _ from hg (π⁻¹ i), show π (π⁻¹ i) = i from π.apply_symm_apply i,
        ← J.mul_qsmul]
      simp

theorem mem_monomialGroup {e : ι → V} {K H : Subgroup ℍˣ} {g : V ≃ₗᵢ[ℂ] V} :
    g ∈ monomialGroup J e K H ↔ (∀ x, J (g x) = g (J x)) ∧ ∃ (π : Equiv.Perm ι) (d : ι → K),
      (∏ i, Group.Abelianization.of (d i)) ∈ abelImage K H ∧
        ∀ i, g (e i) = J.qsmul (((d i : ℍˣ) : ℍ)) (e (π i)) :=
  Iff.rfl

/-- If `[K, K] ≤ H`, an element of `K` maps into the image of `H` exactly if it lies in `H`. -/
theorem of_mem_abelImage_iff {K H : Subgroup ℍˣ} (hKH : ⁅K, K⁆ ≤ H) (k : K) :
    Group.Abelianization.of k ∈ abelImage K H ↔ (k : ℍˣ) ∈ H := by
  constructor
  · rintro ⟨h, hh, he⟩
    have h1 : Group.Abelianization.of (h⁻¹ * k) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have h2 : h⁻¹ * k ∈ commutator K := by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]; exact h1
    have h3 : ((h⁻¹ * k : K) : ℍˣ) ∈ ⁅K, K⁆ := by
      have := Subgroup.mem_map_of_mem K.subtype h2
      rwa [commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
        at this
    have h4 := hKH h3
    have : (k : ℍˣ) = (h : ℍˣ) * ((h⁻¹ * k : K) : ℍˣ) := by simp
    rw [this]
    exact H.mul_mem hh h4
  · intro hk
    exact ⟨k, hk, rfl⟩

/-! ### Diagonal elements -/

/-- `g` acts diagonally on `e` with entries `d`: `g (e i) = d i • e i`. -/
def IsDiag (e : ι → V) (g : V ≃ₗᵢ[ℂ] V) (d : ι → ℍ) : Prop := ∀ i, g (e i) = J.qsmul (d i) (e i)

variable {J}

omit [Fintype ι] in
theorem IsDiag.mul {e : ι → V} {g g' : V ≃ₗᵢ[ℂ] V} {d d' : ι → ℍ} (hgJ : ∀ x, J (g x) = g (J x))
    (hg : IsDiag J e g d) (hg' : IsDiag J e g' d') : IsDiag J e (g * g') (fun i => d' i * d i) :=
  fun i => by
    change g (g' (e i)) = _
    rw [hg', J.map_qsmul g hgJ, hg, ← J.mul_qsmul]

omit [Fintype ι] in
theorem IsDiag.inv {e : ι → V} {g : V ≃ₗᵢ[ℂ] V} {d : ι → ℍ} (hgJ : ∀ x, J (g x) = g (J x))
    (hg : IsDiag J e g d) (hd : ∀ i, d i ≠ 0) : IsDiag J e g⁻¹ (fun i => (d i)⁻¹) := fun i => by
  apply g.injective
  rw [show g (g⁻¹ (e i)) = e i by simp [LinearIsometryEquiv.coe_inv], J.map_qsmul g hgJ, hg,
    ← J.mul_qsmul, inv_mul_cancel₀ (hd i), J.one_qsmul]

omit [Fintype ι] in
/-- Conjugating a diagonal element by an element permuting `e` permutes the entries. -/
theorem IsDiag.conj {e : ι → V} {g P : V ≃ₗᵢ[ℂ] V} {d : ι → ℍ} {σ : Equiv.Perm ι}
    (hPJ : ∀ x, J (P x) = P (J x)) (hP : ∀ i, P (e i) = e (σ i)) (hg : IsDiag J e g d) :
    IsDiag J e (P * g * P⁻¹) (fun i => d (σ.symm i)) := fun i => by
  have hPinv : P⁻¹ (e i) = e (σ.symm i) := by
    apply P.injective
    rw [show P (P⁻¹ (e i)) = e i by simp [LinearIsometryEquiv.coe_inv], hP, σ.apply_symm_apply]
  change P (g (P⁻¹ (e i))) = _
  rw [hPinv, hg, J.map_qsmul P hPJ, hP, σ.apply_symm_apply]

omit [Fintype ι] in
/-- The entries of a diagonal unitary transformation have norm `1`. -/
theorem IsDiag.norm_eq_one {e : ι → V} (he : J.IsFrame e) {g : V ≃ₗᵢ[ℂ] V} {d : ι → ℍ}
    (hg : IsDiag J e g d) (i : ι) : ‖d i‖ = 1 := by
  have := congrArg norm (hg i)
  rw [LinearIsometryEquiv.norm_map, J.norm_qsmul, he.norm_eq, mul_one] at this
  exact this.symm

omit [Fintype ι] in
theorem IsDiag.ne_zero {e : ι → V} (he : J.IsFrame e) {g : V ≃ₗᵢ[ℂ] V} {d : ι → ℍ}
    (hg : IsDiag J e g d) (i : ι) : d i ≠ 0 := fun h => by
  have := hg.norm_eq_one he i
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The diagonal entries `a, b, c` at `W₁, W₂, W₃` and `1` elsewhere. -/
def tri [DecidableEq ι] (W₁ W₂ W₃ : ι) (a b c : ℍ) : ι → ℍ :=
  fun U => if U = W₁ then a else if U = W₂ then b else if U = W₃ then c else 1

section Tri

variable [DecidableEq ι] {W₁ W₂ W₃ : ι} (h12 : W₁ ≠ W₂) (h13 : W₁ ≠ W₃) (h23 : W₂ ≠ W₃)
include h12 h13 h23

omit [Fintype ι] h12 h13 h23 in
theorem tri_mul (a b c a' b' c' : ℍ) :
    (fun U => tri W₁ W₂ W₃ a' b' c' U * tri W₁ W₂ W₃ a b c U) =
      tri W₁ W₂ W₃ (a' * a) (b' * b) (c' * c) := by
  funext U; simp only [tri]; split_ifs <;> simp

omit [Fintype ι] in
theorem tri_swap12 (a b c : ℍ) :
    (fun U => tri W₁ W₂ W₃ a b c ((Equiv.swap W₁ W₂).symm U)) = tri W₁ W₂ W₃ b a c := by
  funext U
  simp only [tri, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all

omit [Fintype ι] in
theorem tri_swap23 (a b c : ℍ) :
    (fun U => tri W₁ W₂ W₃ a b c ((Equiv.swap W₂ W₃).symm U)) = tri W₁ W₂ W₃ a c b := by
  funext U
  simp only [tri, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all

omit [Fintype ι] in
theorem tri_swap13 (a b c : ℍ) :
    (fun U => tri W₁ W₂ W₃ a b c ((Equiv.swap W₁ W₃).symm U)) = tri W₁ W₂ W₃ c b a := by
  funext U
  simp only [tri, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all

end Tri

/-! ### Permuting entries -/

section PermEntries

variable [DecidableEq ι]

omit [Fintype ι] in
theorem single_swap (U₀ W₁ : ι) (h : ℍ) :
    (fun X => if (Equiv.swap U₀ W₁).symm X = U₀ then h else 1) =
      fun X => if X = W₁ then h else 1 := by
  funext X
  simp only [Equiv.symm_swap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

omit [Fintype ι] in
theorem pair_perm {U U' W₁ W₂ : ι} (σ : Equiv.Perm ι) (h1 : σ U = W₁) (h2 : σ U' = W₂)
    (W₃ : ι) (a b : ℍ) (h12 : W₁ ≠ W₂) :
    (fun X => if σ.symm X = U then a else if σ.symm X = U' then b else 1) =
      tri W₁ W₂ W₃ a b 1 := by
  funext X
  have e1 : σ.symm X = U ↔ X = W₁ := by
    rw [← h1]; exact ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by
      rw [h, σ.symm_apply_apply]⟩
  have e2 : σ.symm X = U' ↔ X = W₂ := by
    rw [← h2]; exact ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by
      rw [h, σ.symm_apply_apply]⟩
  simp only [tri, e1, e2]
  by_cases hX1 : X = W₁
  · simp [hX1]
  · by_cases hX2 : X = W₂
    · simp [hX2, Ne.symm h12]
    · simp [hX1, hX2]

omit [Fintype ι] in
theorem tri_swap_second {W₁ W₂ W₃ U : ι} (h12 : W₁ ≠ W₂) (h1U : W₁ ≠ U) (a b : ℍ) :
    (fun X => tri W₁ W₂ W₃ a b 1 ((Equiv.swap W₂ U).symm X)) =
      fun X => if X = W₁ then a else if X = U then b else 1 := by
  funext X
  rw [Equiv.symm_swap]
  have k1 : Equiv.swap W₂ U X = W₁ ↔ X = W₁ := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne h12 h1U]
  have k2 : Equiv.swap W₂ U X = W₂ ↔ X = U := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp only [tri, k1, k2]
  split_ifs <;> rfl

end PermEntries

/-! ### Generators -/

/-- **Generators of `G(K, H)`.** Let `[K, K] ≤ H`, and let `G` be a group of unitary
transformations commuting with `J` which contains all permutations of a frame `e`, the elements
`diag(k⁻¹, …, k, …)` with `k⁻¹` at a fixed index `i₀`, and the elements `diag(h, 1, …, 1)` with
`h ∈ H` at `i₀`. Then `G(K, H) ≤ G`. -/
theorem monomialGroup_le [DecidableEq ι] {e : ι → V} (he : J.IsFrame e) {K H : Subgroup ℍˣ}
    (hKH : ⁅K, K⁆ ≤ H) {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (i₀ : ι)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hperm : ∀ σ : Equiv.Perm ι, ∃ P ∈ G, ∀ i, P (e i) = e (σ i))
    (hK : ∀ (k : K) (U : ι), U ≠ i₀ → ∃ g ∈ G, IsDiag J e g
      (fun X => if X = i₀ then (((k⁻¹ : K) : ℍˣ) : ℍ) else if X = U then ((k : ℍˣ) : ℍ) else 1))
    (hH : ∀ h : ℍˣ, h ∈ H → ∃ g ∈ G, IsDiag J e g (fun X => if X = i₀ then (h : ℍ) else 1)) :
    monomialGroup J e K H ≤ G := by
  -- Diagonal elements of `G(K, H)` lie in `G`.
  have hdiagG : ∀ c : ι → K, (∏ X, Group.Abelianization.of (c X)) ∈ abelImage K H →
      ∀ δ : V ≃ₗᵢ[ℂ] V, (∀ x, J (δ x) = δ (J x)) →
        IsDiag J e δ (fun X => ((c X : ℍˣ) : ℍ)) → δ ∈ G := by
    intro c hc δ hδJ hδ
    have hind : ∀ s : Finset ι, i₀ ∉ s → ∃ k : K,
        Group.Abelianization.of k = ∏ X ∈ s, (Group.Abelianization.of (c X))⁻¹ ∧
        ∃ g ∈ G, IsDiag J e g (fun X => if X = i₀ then ((k : ℍˣ) : ℍ)
          else if X ∈ s then ((c X : ℍˣ) : ℍ) else 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨1, by simp, 1, G.one_mem, fun X => by simp⟩
      | insert U s hUs ih =>
        intro hW
        have hUW : U ≠ i₀ := fun h => hW (h ▸ Finset.mem_insert_self _ _)
        obtain ⟨k, hk, g, hg, hgd⟩ := ih (fun h => hW (Finset.mem_insert_of_mem h))
        obtain ⟨gE, hgE, hgEd⟩ := hK (c U) U hUW
        refine ⟨(c U)⁻¹ * k, ?_, g * gE, G.mul_mem hg hgE, ?_⟩
        · rw [map_mul, hk, Finset.prod_insert hUs, map_inv]
        · have := hgd.mul (hGJ g hg) hgEd
          convert this using 1
          funext X
          by_cases hX1 : X = i₀
          · subst hX1; simp
          by_cases hXU : X = U
          · subst hXU; simp [hX1, hUs]
          · by_cases hXs : X ∈ s
            · simp [hX1, hXU, hXs]
            · simp [hX1, hXU, hXs]
    obtain ⟨k, hk, g, hg, hgd⟩ := hind (Finset.univ.erase i₀) (Finset.notMem_erase _ _)
    have hh : ((k⁻¹ * c i₀ : K) : ℍˣ) ∈ H := by
      rw [← of_mem_abelImage_iff hKH, map_mul, map_inv, hk, Finset.prod_inv_distrib, inv_inv,
        Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
      exact hc
    obtain ⟨gH, hgH, hgHd⟩ := hH _ hh
    have hfin := hgHd.mul (hGJ gH hgH) hgd
    have : δ = gH * g := by
      refine LinearIsometryEquiv.ext fun v => he.ext_of_comm hδJ (fun x => ?_) (fun X => ?_) v
      · change J (gH (g x)) = gH (g (J x)); rw [hGJ gH hgH, hGJ g hg]
      · rw [hδ X, hfin X]
        congr 1
        by_cases hX1 : X = i₀
        · subst hX1; simp
        · simp [hX1]
    rw [this]
    exact G.mul_mem hgH hg
  intro g hg
  obtain ⟨hgJ, π, c, hc, hge⟩ := (mem_monomialGroup J).mp hg
  obtain ⟨P, hP, hPe⟩ := hperm π
  have hPinv : ∀ X, P⁻¹ (e X) = e (π.symm X) := fun X => by
    apply P.injective
    rw [show P (P⁻¹ (e X)) = e X by simp [LinearIsometryEquiv.coe_inv], hPe, π.apply_symm_apply]
  have hδ : IsDiag J e (g * P⁻¹) (fun X => ((c (π.symm X) : ℍˣ) : ℍ)) := fun X => by
    change g (P⁻¹ (e X)) = _
    rw [hPinv, hge, π.apply_symm_apply]
  have hPJ' : ∀ x, J (P⁻¹ x) = P⁻¹ (J x) := fun x => by
    apply P.injective
    rw [← hGJ P hP]
    simp [LinearIsometryEquiv.coe_inv]
  have hδG : g * P⁻¹ ∈ G := by
    refine hdiagG (fun X => c (π.symm X)) ?_ _ (fun x => ?_) hδ
    · rw [Equiv.prod_comp π.symm (fun X => Group.Abelianization.of (c X))]
      exact hc
    · change J (g (P⁻¹ x)) = g (P⁻¹ (J x)); rw [hgJ, hPJ']
  have : g = (g * P⁻¹) * P := by group
  rw [this]
  exact G.mul_mem hδG hP

/-! ### Elements of `G(K, H)` -/

section Elements

variable [DecidableEq ι] {e : ι → V} (he : J.IsFrame e) {K H : Subgroup ℍˣ}

omit [Fintype ι] [DecidableEq ι] he in
/-- The elements of a finite group of quaternions have norm `1`. -/
theorem norm_eq_one_of_mem [Finite K] (k : K) : ‖((k : ℍˣ) : ℍ)‖ = 1 := by
  have hpow : k ^ Nat.card K = 1 := pow_card_eq_one'
  have h1 : ((k : ℍˣ) : ℍ) ^ Nat.card K = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hpow]
    rfl
  have h2 : ‖((k : ℍˣ) : ℍ)‖ ^ Nat.card K = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').mp h2

omit [DecidableEq ι] in
include he in
/-- Every permutation `π` and family `d` in `K` with product in `H` is realized in `G(K, H)`. -/
theorem exists_mem_monomialGroup [Finite K] (π : Equiv.Perm ι) (d : ι → K)
    (hd : (∏ i, Group.Abelianization.of (d i)) ∈ abelImage K H) :
    ∃ g ∈ monomialGroup J e K H, ∀ i, g (e i) = J.qsmul ((d i : ℍˣ) : ℍ) (e (π i)) := by
  have hf := he.qsmul_perm π (d := fun i => ((d i : ℍˣ) : ℍ)) (fun i => norm_eq_one_of_mem _)
  exact ⟨he.map hf, ⟨he.map_comm hf, π, d, hd, he.map_apply hf⟩, he.map_apply hf⟩

omit [DecidableEq ι] in
include he in
/-- `G(K, H)` is finite if `K` is finite. -/
theorem finite_monomialGroup [Finite K] : Finite (monomialGroup J e K H) := by
  classical
  let F : Equiv.Perm ι × (ι → K) → V ≃ₗᵢ[ℂ] V := fun p =>
    he.map (he.qsmul_perm p.1 (d := fun i => ((p.2 i : ℍˣ) : ℍ)) (fun i => norm_eq_one_of_mem _))
  have hsub : (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V)) ⊆ Set.range F := by
    rintro g ⟨hgJ, π, d, -, hg⟩
    refine ⟨(π, d), LinearIsometryEquiv.ext fun v => ?_⟩
    refine he.ext_of_comm (he.map_comm _) hgJ (fun i => ?_) v
    rw [he.map_apply, hg]
  exact ((Set.finite_range F).subset hsub).to_subtype

omit [DecidableEq ι] in
theorem qsmul_mem_span_pair (q : ℍ) (f : V) : J.qsmul q f ∈ span ℂ {f, J f} := by
  rw [J.qsmul_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

omit [DecidableEq ι] in
include he in
/-- A unitary transformation commuting with `J`, of finite order, with `e k - g (e k) ∈ ℍ f` for
all `k` and `f ≠ 0` in the image of `1 - g`, is a symplectic reflection. -/
theorem isSymplecticReflection_of [FiniteDimensional ℂ V] {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) (hfin : IsOfFinOrder g) {f : V} (hf0 : f ≠ 0)
    (hf : ∀ k, ∃ q : ℍ, e k - g (e k) = J.qsmul q f)
    (hfR : f ∈ LinearMap.range (1 - UnitaryGroup.linMap g)) :
    IsSymplecticReflection (UnitaryGroup.linMap g) := by
  classical
  refine ⟨(ComplexReflectionGroup.isOfFinOrder_linMap_iff _).mpr hfin, ?_⟩
  set R := LinearMap.range (1 - UnitaryGroup.linMap g)
  have hle : R ≤ span ℂ {f, J f} := by
    rintro _ ⟨v, rfl⟩
    rw [← he.sum_coeff_qsmul v, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    obtain ⟨q, hq⟩ := hf k
    have : (1 - UnitaryGroup.linMap g) (J.qsmul (J.frameCoeff e k v) (e k)) =
        J.qsmul (J.frameCoeff e k v * q) f := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, UnitaryGroup.linMap_apply]
      rw [J.map_qsmul g hgJ, ← J.qsmul_sub, hq, J.mul_qsmul]
    rw [this]
    exact qsmul_mem_span_pair _ _
  have h1 : finrank ℂ R ≤ 2 := by
    refine (Submodule.finrank_mono hle).trans ?_
    have := finrank_span_finset_le_card (R := ℂ) ({f, J f} : Finset V)
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  have h2 : 2 ≤ finrank ℂ R := J.two_le_finrank (isStable_range hgJ) (fun h => by
    rw [h, Submodule.mem_bot] at hfR; exact hf0 hfR)
  exact le_antisymm h1 h2

include he in
/-- The element of `G(K, H)` interchanging the lines of `e i` and `e j`: `e i ↦ x e j`,
`e j ↦ x⁻¹ e i`, fixing all other `e k`. It is a symplectic reflection. -/
theorem exists_swap [Finite K] [FiniteDimensional ℂ V] {i j : ι} (hij : i ≠ j) (x : K) :
    ∃ s ∈ monomialGroup J e K H, s (e i) = J.qsmul ((x : ℍˣ) : ℍ) (e j) ∧
      s (e j) = J.qsmul ((x⁻¹ : K) : ℍˣ) (e i) ∧ (∀ k, k ≠ i → k ≠ j → s (e k) = e k) ∧
      IsSymplecticReflection (UnitaryGroup.linMap s) := by
  let d : ι → K := fun k => if k = i then x else if k = j then x⁻¹ else 1
  have hd : (∏ k, Group.Abelianization.of (d k)) ∈ abelImage K H := by
    rw [Finset.prod_eq_mul i j hij (fun k _ hk => by simp [d, hk.1, hk.2]) (by simp) (by simp)]
    simp only [d, ↓reduceIte, (Ne.symm hij : j ≠ i), ← map_mul, mul_inv_cancel, map_one]
    exact (abelImage K H).one_mem
  obtain ⟨s, hs, hse⟩ := exists_mem_monomialGroup he (Equiv.swap i j) d hd
  have hsi : s (e i) = J.qsmul ((x : ℍˣ) : ℍ) (e j) := by simp [hse, d]
  have hsj : s (e j) = J.qsmul ((x⁻¹ : K) : ℍˣ) (e i) := by simp [hse, d, Ne.symm hij]
  have hsk : ∀ k, k ≠ i → k ≠ j → s (e k) = e k := fun k h1 h2 => by
    simp [hse, d, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨s, hs, hsi, hsj, hsk, ?_⟩
  have : Finite (monomialGroup J e K H) := finite_monomialGroup he
  have hfin : IsOfFinOrder s := (monomialGroup J e K H).subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨s, hs⟩ : monomialGroup J e K H))
  set f := e i - J.qsmul ((x : ℍˣ) : ℍ) (e j)
  have hx0 : ((x : ℍˣ) : ℍ) ≠ 0 := Units.ne_zero _
  refine isSymplecticReflection_of he hs.1 hfin (f := f) ?_ (fun k => ?_) ⟨e i, ?_⟩
  · intro h
    have := congrArg (J.frameCoeff e i) h
    simp only [f, QuaternionicStructure.IsFrame.coeff_sub, he.coeff_qsmul, he.coeff_frame,
      QuaternionicStructure.IsFrame.coeff_zero, ↓reduceIte, hij] at this
    simp at this
  · by_cases hki : k = i
    · subst hki; exact ⟨1, by rw [hsi, J.one_qsmul]⟩
    by_cases hkj : k = j
    · subst hkj
      refine ⟨-((x⁻¹ : K) : ℍˣ), ?_⟩
      rw [hsj, J.neg_qsmul, J.qsmul_sub, ← J.mul_qsmul]
      have : ((x⁻¹ : K) : ℍˣ) * ((x : ℍˣ) : ℍ) = 1 := by simp
      rw [this, J.one_qsmul]
      abel
    · exact ⟨0, by rw [hsk k hki hkj, sub_self, J.zero_qsmul]⟩
  · simp [f, hsi]

include he in
/-- The element `diag(1, …, h, …, 1)` of `G(K, H)` for `h ∈ H`, `h` at `i`. For `h ≠ 1` it is a
symplectic reflection. -/
theorem exists_diag [Finite K] [FiniteDimensional ℂ V] (hHK : H ≤ K) (i : ι) {h : ℍˣ}
    (hh : h ∈ H) :
    ∃ t ∈ monomialGroup J e K H, t (e i) = J.qsmul (h : ℍ) (e i) ∧
      (∀ k, k ≠ i → t (e k) = e k) ∧ (h ≠ 1 → IsSymplecticReflection (UnitaryGroup.linMap t)) := by
  let d : ι → K := fun k => if k = i then ⟨h, hHK hh⟩ else 1
  have hd : (∏ k, Group.Abelianization.of (d k)) ∈ abelImage K H := by
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [d, hk]) (by simp)]
    simp only [d, ↓reduceIte]
    exact ⟨⟨h, hHK hh⟩, hh, rfl⟩
  obtain ⟨t, ht, hte⟩ := exists_mem_monomialGroup he 1 d hd
  have hti : t (e i) = J.qsmul (h : ℍ) (e i) := by simp [hte, d]
  have htk : ∀ k, k ≠ i → t (e k) = e k := fun k hk => by simp [hte, d, hk]
  refine ⟨t, ht, hti, htk, fun hh1 => ?_⟩
  have : Finite (monomialGroup J e K H) := finite_monomialGroup he
  have hfin : IsOfFinOrder t := (monomialGroup J e K H).subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨t, ht⟩ : monomialGroup J e K H))
  have hh1' : (h : ℍ) ≠ 1 := fun h' => hh1 (Units.ext h')
  refine isSymplecticReflection_of he ht.1 hfin (f := e i - J.qsmul (h : ℍ) (e i)) ?_
    (fun k => ?_) ⟨e i, by simp [hti]⟩
  · intro h0
    have := congrArg (J.frameCoeff e i) h0
    simp only [QuaternionicStructure.IsFrame.coeff_sub, he.coeff_qsmul, he.coeff_frame,
      ↓reduceIte, QuaternionicStructure.IsFrame.coeff_zero] at this
    exact hh1' (sub_eq_zero.mp this).symm
  · by_cases hki : k = i
    · subst hki; exact ⟨1, by rw [hti, J.one_qsmul]⟩
    · exact ⟨0, by rw [htk k hki, sub_self, J.zero_qsmul]⟩

/-- A group containing, for any two frame vectors, an element interchanging them and fixing the
others realizes every permutation of the frame. -/
theorem exists_perm_of_swaps {C : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hC : ∀ i j, i ≠ j → ∃ s ∈ C, s (e i) = e j ∧ s (e j) = e i ∧ ∀ k, k ≠ i → k ≠ j →
      s (e k) = e k) (σ : Equiv.Perm ι) : ∃ P ∈ C, ∀ i, P (e i) = e (σ i) := by
  let S : Subgroup (Equiv.Perm ι) :=
    { carrier := {σ | ∃ P ∈ C, ∀ i, P (e i) = e (σ i)}
      one_mem' := ⟨1, C.one_mem, fun i => rfl⟩
      mul_mem' := by
        rintro σ τ ⟨P, hP, hPσ⟩ ⟨Q, hQ, hQτ⟩
        exact ⟨P * Q, C.mul_mem hP hQ, fun i => by
          change P (Q (e i)) = _; rw [hQτ, hPσ]; rfl⟩
      inv_mem' := by
        rintro σ ⟨P, hP, hPσ⟩
        refine ⟨P⁻¹, C.inv_mem hP, fun i => ?_⟩
        have := hPσ (σ⁻¹ i)
        rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
        rw [← this, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply] }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, rfl⟩
    obtain ⟨s, hs, hsi, hsj, hsk⟩ := hC i j hij
    refine ⟨s, hs, fun k => ?_⟩
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, hsi]
    by_cases hkj : k = j
    · subst hkj; rw [Equiv.swap_apply_right, hsj]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hsk k hki hkj]
  exact (htop ▸ Subgroup.mem_top σ : σ ∈ S)

include he in
/-- **`G(K, H)` is a symplectic reflection group** [Coh80, Notation 2.8]: it is generated by the
symplectic reflections `diag(1, …, h, …, 1)` with `h ∈ H` and those interchanging two frame
vectors. -/
theorem isSymplecticReflectionGroup_monomialGroup [Finite K] [FiniteDimensional ℂ V]
    [Nonempty ι] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) :
    IsSymplecticReflectionGroup J (monomialGroup J e K H) := by
  set M := monomialGroup J e K H
  set C := Subgroup.closure {g | g ∈ M ∧ IsSymplecticReflection (UnitaryGroup.linMap g)}
  have hCM : C ≤ M := (Subgroup.closure_le _).mpr fun g hg => hg.1
  have hmem : ∀ g ∈ M, IsSymplecticReflection (UnitaryGroup.linMap g) → g ∈ C :=
    fun g hg hgr => Subgroup.subset_closure ⟨hg, hgr⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hswap1 : ∀ i j, i ≠ j → ∃ s ∈ C, s (e i) = e j ∧ s (e j) = e i ∧ ∀ k, k ≠ i → k ≠ j →
      s (e k) = e k := by
    intro i j hij
    obtain ⟨s, hs, hsi, hsj, hsk, hsr⟩ := exists_swap (K := K) (H := H) he hij 1
    exact ⟨s, hmem s hs hsr, by simpa using hsi, by simpa using hsj, hsk⟩
  refine ⟨finite_monomialGroup (K := K) (H := H) he, fun g hg => hg.1, le_antisymm hCM ?_⟩
  refine monomialGroup_le he hKH i₀ (fun g hg => (hCM hg).1)
    (exists_perm_of_swaps hswap1) (fun k U hU => ?_) (fun h hh => ?_)
  · obtain ⟨s, hs, hsi, hsj, hsk, hsr⟩ := exists_swap (K := K) (H := H) he (Ne.symm hU) k
    obtain ⟨s₁, hs₁, hs₁i, hs₁j, hs₁k⟩ := hswap1 i₀ U (Ne.symm hU)
    refine ⟨s * s₁, C.mul_mem (hmem s hs hsr) hs₁, fun X => ?_⟩
    change s (s₁ (e X)) = _
    by_cases hX : X = i₀
    · subst hX; simp [hs₁i, hsj]
    by_cases hXU : X = U
    · subst hXU; simp [hX, hs₁j, hsi]
    · simp [hX, hXU, hs₁k X hX hXU, hsk X hX hXU]
  · by_cases h1 : h = 1
    · subst h1; exact ⟨1, C.one_mem, fun X => by simp⟩
    · obtain ⟨t, ht, hti, htk, htr⟩ := exists_diag he hHK i₀ hh
      refine ⟨t, hmem t ht (htr h1), fun X => ?_⟩
      by_cases hX : X = i₀
      · subst hX; simp [hti]
      · simp [hX, htk X hX]

omit [DecidableEq ι] in
include he in
/-- The `i`-th coordinate of `g v` for a diagonal `g`. -/
theorem coeff_diag [DecidableEq ι] {g : V ≃ₗᵢ[ℂ] V} {d : ι → ℍ}
    (hgJ : ∀ x, J (g x) = g (J x)) (hg : IsDiag J e g d) (v : V) (i : ι) :
    J.frameCoeff e i (g v) = J.frameCoeff e i v * d i := by
  conv_lhs => rw [← he.sum_coeff_qsmul v, map_sum]
  have : ∀ k, g (J.qsmul (J.frameCoeff e k v) (e k)) = J.qsmul (J.frameCoeff e k v * d k) (e k) :=
    fun k => by rw [J.map_qsmul g hgJ, hg, ← J.mul_qsmul]
  simp only [this]
  exact he.coeff_sum _ i

omit [Fintype ι] [DecidableEq ι] in
theorem quaternion_ext_fst_snd {p q : ℍ}
    (h1 : QuaternionicStructure.fst p = QuaternionicStructure.fst q)
    (h2 : QuaternionicStructure.snd p = QuaternionicStructure.snd q) : p = q := by
  ext
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2

include he in
/-- **`G(K, H)` is symplectically irreducible** for `K ≠ 1` and at least three lines. -/
theorem isSymplecticallyIrreducible_monomialGroup [Finite K] [FiniteDimensional ℂ V]
    (hn : 3 ≤ Fintype.card ι) {x : K} (hx : x ≠ 1) :
    IsSymplecticallyIrreducible J
      (UnitaryGroup.linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) := by
  set M := monomialGroup J e K H
  obtain ⟨i, j, l, hij, hil, hjl⟩ : ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    Fintype.two_lt_card_iff.mp (by omega)
  intro E hEJ hE
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  right
  have hEinv : ∀ g ∈ M, ∀ v ∈ E, g v ∈ E := fun g hg v hv =>
    hE _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  have hEq : ∀ (q : ℍ) v, v ∈ E → J.qsmul q v ∈ E := fun q v hv => by
    rw [J.qsmul_def]; exact E.add_mem (E.smul_mem _ hv) (E.smul_mem _ (hEJ v hv))
  -- The diagonal element `diag(x⁻¹, x, 1, …)` at `a, b`.
  have hdiag : ∀ a b, a ≠ b → ∃ g ∈ M, IsDiag J e g
      (fun k => if k = a then (((x⁻¹ : K) : ℍˣ) : ℍ) else if k = b then ((x : ℍˣ) : ℍ) else 1) := by
    intro a b hab
    let d : ι → K := fun k => if k = a then x⁻¹ else if k = b then x else 1
    have hd : (∏ k, Group.Abelianization.of (d k)) ∈ abelImage K H := by
      rw [Finset.prod_eq_mul a b hab (fun k _ hk => by simp [d, hk.1, hk.2]) (by simp) (by simp)]
      simp only [d, ↓reduceIte, (Ne.symm hab : b ≠ a), ← map_mul, inv_mul_cancel, map_one]
      exact (abelImage K H).one_mem
    obtain ⟨g, hg, hge⟩ := exists_mem_monomialGroup he 1 d hd
    refine ⟨g, hg, fun k => ?_⟩
    rw [hge]
    by_cases hka : k = a
    · subst hka; simp [d]
    · by_cases hkb : k = b
      · subst hkb; simp [d, hka]
      · simp [d, hka, hkb]
  have hx' : (((x⁻¹ : K) : ℍˣ) : ℍ) ≠ 1 := fun h => hx (by
    have : (x⁻¹ : K) = 1 := Subtype.ext (Units.ext h)
    simpa using this)
  -- Step 1: the root plane of some pure transposition lies in `E`.
  obtain ⟨a, b, hab, hfab⟩ : ∃ a b, a ≠ b ∧ e a - e b ∈ E := by
    by_contra! hall
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    -- All root planes of transpositions are orthogonal to `E`, so the coordinates of
    -- vectors of `E` are equal.
    have hcoord : ∀ w ∈ E, ∀ a b, J.frameCoeff e a w = J.frameCoeff e b w := by
      intro w hw a b
      by_cases hab : a = b
      · rw [hab]
      obtain ⟨s, hs, hsa, hsb, hsk, hsr⟩ := exists_swap (K := K) (H := H) he hab 1
      have hsa' : s (e a) = e b := by simpa using hsa
      have hsb' : s (e b) = e a := by simpa using hsb
      have hR : e a - e b ∈ LinearMap.range (1 - UnitaryGroup.linMap s) := ⟨e a, by simp [hsa']⟩
      have hRJ := isStable_range hs.1
      rcases le_or_isOrtho_of_map_le hsr hs.1 hEJ (fun _ ⟨y, hy, hyy⟩ => hyy ▸ hEinv s hs y hy)
        with hle | hle
      · exact absurd (hle hR) (hall a b hab)
      · have h1 := Submodule.isOrtho_iff_inner_eq.mp hle _ hR w hw
        have h2 := Submodule.isOrtho_iff_inner_eq.mp hle _ (hRJ _ hR) w hw
        rw [inner_sub_left, sub_eq_zero] at h1
        rw [J.toLinearMap.map_sub, inner_sub_left, sub_eq_zero] at h2
        refine quaternion_ext_fst_snd ?_ ?_
        · rw [QuaternionicStructure.IsFrame.fst_coeff, QuaternionicStructure.IsFrame.fst_coeff,
            h1]
        · rw [QuaternionicStructure.IsFrame.snd_coeff, QuaternionicStructure.IsFrame.snd_coeff,
            h2]
    obtain ⟨g, hg, hgd⟩ := hdiag i j hij
    have h1 := hcoord _ (hEinv g hg v hv) i l
    rw [coeff_diag he (hg.1) hgd, coeff_diag he (hg.1) hgd] at h1
    simp only [↓reduceIte, (Ne.symm hil : l ≠ i), (Ne.symm hjl : l ≠ j), mul_one] at h1
    rw [hcoord v hv l i] at h1
    -- `c x⁻¹ = c` with `c ≠ 0`.
    have hc0 : J.frameCoeff e i v ≠ 0 := by
      intro hc
      apply hv0
      rw [← he.sum_coeff_qsmul v]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hcoord v hv k i, hc, J.zero_qsmul]
    exact hx' (mul_left_cancel₀ hc0 (h1.trans (mul_one _).symm))
  -- Step 2: `e c - e d ∈ E` for all `c ≠ d`.
  have hdiff : ∀ c d, c ≠ d → e c - e d ∈ E := by
    intro c d hcd
    obtain ⟨σ, hσ1, hσ2⟩ := ComplexReflectionGroup.exists_perm_apply_eq_apply_eq hab hcd
    obtain ⟨P, hP, hPe⟩ := exists_mem_monomialGroup (K := K) (H := H) he σ (fun _ => 1)
      (by simp only [map_one, Finset.prod_const_one]; exact (abelImage K H).one_mem)
    have := hEinv P hP _ hfab
    simpa [hPe, hσ1, hσ2] using this
  -- Step 3: every `e c` lies in `E`.
  have hall : ∀ c, e c ∈ E := by
    intro c
    obtain ⟨c', hc'⟩ : ∃ c', c' ≠ c := by
      by_cases h : c = i
      · exact ⟨j, by rw [h]; exact Ne.symm hij⟩
      · exact ⟨i, Ne.symm h⟩
    obtain ⟨c'', hc''1, hc''2⟩ : ∃ c'', c'' ≠ c ∧ c'' ≠ c' := by
      by_contra! h
      have hsub : (Finset.univ : Finset ι) ⊆ {c, c'} := fun k _ => by
        by_cases hk : k = c
        · simp [hk]
        · simp [h k hk]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      have := this.trans (Finset.card_le_two)
      omega
    obtain ⟨g, hg, hgd⟩ := hdiag c c' (Ne.symm hc')
    have h1 := hEinv g hg _ (hdiff c c'' (Ne.symm hc''1))
    rw [map_sub, hgd, hgd] at h1
    simp only [↓reduceIte, hc''1, hc''2, J.one_qsmul] at h1
    have h2 : J.qsmul ((((x⁻¹ : K) : ℍˣ) : ℍ) - 1) (e c) ∈ E := by
      have := E.sub_mem h1 (hdiff c c'' (Ne.symm hc''1))
      rw [J.sub_qsmul, J.one_qsmul]
      convert this using 1
      abel
    have hne : (((x⁻¹ : K) : ℍˣ) : ℍ) - 1 ≠ 0 := sub_ne_zero.mpr hx'
    have := hEq ((((x⁻¹ : K) : ℍˣ) : ℍ) - 1)⁻¹ _ h2
    rwa [← J.mul_qsmul, inv_mul_cancel₀ hne, J.one_qsmul] at this
  rw [eq_top_iff]
  refine le_trans he.span_eq (Submodule.span_le.mpr ?_)
  rintro _ ⟨k | k, rfl⟩
  · exact hall k
  · exact hEJ _ (hall k)

omit [DecidableEq ι] in
include he in
/-- **The lines of the frame form a system of imprimitivity for `G(K, H)`.** -/
theorem isSystemOfImprimitivity_monomialGroup [FiniteDimensional ℂ V]
    (hn : 2 ≤ Fintype.card ι) :
    Module.End.IsSystemOfImprimitivity
      (UnitaryGroup.linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V)))
      (Set.range fun i => span ℂ {e i, J (e i)}) := by
  classical
  have hmem : ∀ i, e i ∈ span ℂ {e i, J (e i)} := fun i => Submodule.subset_span (by simp)
  have hne0 : ∀ i, e i ≠ 0 := fun i h => by
    have := he.norm_eq i; rw [h, norm_zero] at this; simp at this
  have hinj : Function.Injective fun i => span ℂ {e i, J (e i)} := by
    intro i j h
    by_contra hij
    have hj : e i ∈ span ℂ {e j, J (e j)} := by
      have := hmem i; simp only at h; rwa [h] at this
    have := Submodule.isOrtho_iff_inner_eq.mp (he.isOrtho_line hij) _ (hmem i) _ hj
    exact hne0 i (inner_self_eq_zero.mp this)
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, i ≠ j := Fintype.one_lt_card_iff_nontrivial.mp (by omega) |>
    fun h => h.exists_pair_ne
  refine ⟨⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, fun h => hij (hinj h)⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have := hmem k
    simp only at hk
    rw [hk, Submodule.mem_bot] at this
    exact hne0 k this
  · refine iSupIndep.sSupIndep_range (OrthogonalFamily.independent ?_)
    rw [orthogonalFamily_iff_pairwise]
    intro a b hab
    exact (he.isOrtho_line hab).le
  · rw [eq_top_iff]
    refine le_trans he.span_eq (Submodule.span_le.mpr ?_)
    rintro _ ⟨k | k, rfl⟩
    · exact (le_sSup (Set.mem_range_self (f := fun i => span ℂ {e i, J (e i)}) k) :
        span ℂ {e k, J (e k)} ≤ _) (hmem k)
    · exact (le_sSup (Set.mem_range_self (f := fun i => span ℂ {e i, J (e i)}) k) :
        span ℂ {e k, J (e k)} ≤ _)
        (Submodule.subset_span (by simp [QuaternionicStructure.frameVec]))
  · rintro _ ⟨g, ⟨hgJ, π, d, -, hg⟩, rfl⟩ _ ⟨k, rfl⟩
    refine ⟨π k, ?_⟩
    simp only
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rcases hv with rfl | rfl
      · rw [UnitaryGroup.linMap_apply, hg]
        exact QuaternionicStructure.IsFrame.qsmul_mem_line (J := J) (e := e) _ _
      · rw [UnitaryGroup.linMap_apply, ← hgJ, hg]
        exact QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := e)
          (QuaternionicStructure.IsFrame.qsmul_mem_line (J := J) (e := e) _ _)
    · rw [he.finrank_line, show UnitaryGroup.linMap g = (g.toLinearEquiv : V →ₗ[ℂ] V) from rfl,
        LinearEquiv.finrank_map_eq, he.finrank_line]

end Elements

end SymplecticReflectionGroup
