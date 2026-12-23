/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersL
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersH4
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersE
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersJ
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersN
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.TypeOrdersO
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RankTwoIsomorphism
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.AbstractIsomorphism

/-!
# Isomorphic irreducible reflection groups have the same type

Two irreducible finite unitary reflection groups which are isomorphic as abstract groups have the
same type in the Shephard–Todd list (`ComplexReflectionGroup.stClass_eq_of_mulEquiv`), and two
such groups in the same space are isomorphic if and only if they are conjugate
(`ComplexReflectionGroup.nonempty_mulEquiv_iff_conj`). This is [Thi14, Theorem 15.54] over `ℂ`.
The case in which one of the groups is cyclic or of type `G(m, p, n)` is
`ComplexReflectionGroup.stClass_eq_of_mulEquiv_of_isCyclicOrMonomial`; the groups `G₄, …, G₂₂` are
pairwise non-isomorphic by `ComplexReflectionGroup.eq_of_mulEquiv_stGroup`. Here we treat the
remaining pairs of primitive groups.

As in the proof of [Thi14, Theorem 15.54], we compare the orders and the centers. The orders of
the primitive groups of rank at least `3` are computed in the files `TypeOrders*`
(`ComplexReflectionGroup.card_of_isPrimGroup`, `ComplexReflectionGroup.card_of_isPrimGroup_a`).
Apart from the pairs within `G₄, …, G₂₂`, the only coincidences of orders are
`|W(A₄)| = |W(H₃)| = 120`, `|W(A₅)| = |G₂₁| = 720` and `|W(E₆)| = |W(K₅)| = 51840`. The center
of an irreducible group consists of the scalars it contains
(`ComplexReflectionGroup.center_eq_scalars`), and the centers separate these pairs:

* the center of `W(A_n)` is trivial, since a scalar in `W(A_n)` permutes the vertices of the
  simplex (`ComplexReflectionGroup.card_center_of_isPrimGroup_a`);
* the center of `W(E₆)` is trivial, since `W(E₆)` acts trivially on the discriminant group of the
  lattice `E₆` and `-1` does not (`ComplexReflectionGroup.card_center_of_isPrimGroup_e6`);
* `-1` lies in `W(H₃)` and in `W(K₅)`, as the product of the reflections in a maximal set of
  pairwise orthogonal roots (`ComplexReflectionGroup.one_lt_card_center_of_isPrimGroup_h3`,
  `ComplexReflectionGroup.one_lt_card_center_of_isPrimGroup_k5`);
* the centers of `G₄, …, G₂₂` are nontrivial [LT, Tables 6.1–6.3]
  (`ComplexReflectionGroup.card_center_stGroup`).

The thesis takes the orders and centers of the exceptional groups from the literature and
compares the symmetric groups with the exceptional groups within the family `G(m, p, n)`, by a
computer calculation. The arguments for the centers here are our own.

## References

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
* [Thi14] U. Thiel, *On restricted rational Cherednik algebras*, PhD thesis, TU Kaiserslautern,
  2014.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Center

/-- A primitive group of unitary transformations acts irreducibly. -/
theorem isIrreducible_of_isPrimitive_unitary {G : Set (V ≃ₗᵢ[ℂ] V)}
    (hG : Module.End.IsPrimitive (linMaps G)) :
    Module.End.IsIrreducible (linMaps G) := by
  intro E hE
  by_contra hne
  push Not at hne
  refine hG (isImprimitive_of_pair E hne.1 hne.2 fun g hg => Or.inl ?_)
  exact Submodule.eq_of_le_of_finrank_eq (hE _ ⟨g, hg, rfl⟩)
    (LinearEquiv.finrank_map_eq g.toLinearEquiv E)

/-- **`-1` as a product of reflections.** If the lines of pairwise orthogonal vectors `x i`
spanning `V` belong to `L`, then `-1 ∈ W(L)`. -/
theorem exists_neg_mem_of_pairwise {L : Set (Submodule ℂ V)} {n : ℕ} (x : Fin n → V)
    (hL : ∀ i, ℂ ∙ x i ∈ L) (horth : Pairwise fun i j => inner ℂ (x i) (x j) = 0)
    (hspan : span ℂ (Set.range x) = ⊤) :
    ∃ P ∈ lineReflectionGroup L, ∀ v, P v = -v := by
  classical
  have key : ∀ S : Finset (Fin n), ∃ P ∈ lineReflectionGroup L,
      ∀ i, P (x i) = if i ∈ S then -x i else x i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, fun i => by simp⟩
    | insert a S ha ih =>
      obtain ⟨P, hP, hPx⟩ := ih
      refine ⟨lineReflection (ℂ ∙ x a) * P,
        mul_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ (hL a))) hP, fun i => ?_⟩
      have hfix : ∀ j, j ≠ a → lineReflection (ℂ ∙ x a) (x j) = x j := fun j hj =>
        reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth (Ne.symm hj)))
      have hneg : lineReflection (ℂ ∙ x a) (x a) = -x a :=
        lineReflection_apply_of_mem (Submodule.mem_span_singleton_self _)
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hPx]
      by_cases hia : i = a
      · subst hia; simp [ha, hneg]
      · by_cases hiS : i ∈ S
        · simp [hiS, hia, map_neg, hfix i hia]
        · simp [hiS, hia, hfix i hia]
  obtain ⟨P, hP, hPx⟩ := key Finset.univ
  refine ⟨P, hP, fun v => ?_⟩
  have hv : v ∈ span ℂ (Set.range x) := hspan ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; simpa using hPx i
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, neg_add]
  | smul c y _ hy => rw [map_smul, hy, smul_neg]

/-- **The discriminant group.** If `x` has integral inner products with the lattice `Λ`, then
every element `g` of `W(L)` of the line system of `Λ` satisfies `g x - x ∈ Λ`. -/
theorem sub_mem_of_mem_lineReflectionGroup_latticeLines {O : Subring ℂ} {Λ : Set V}
    (hΛ : IsIntegralLattice O Λ) (h0 : (0 : V) ∈ Λ) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ lineReflectionGroup (latticeLines Λ)) {x : V}
    (hx : ∀ u ∈ Λ, inner ℂ u x ∈ O) : g x - x ∈ Λ := by
  have hgen : ∀ ℓ ∈ latticeLines Λ, ∀ x : V, (∀ u ∈ Λ, inner ℂ u x ∈ O) →
      lineReflection ℓ x - x ∈ Λ := by
    rintro _ ⟨r, ⟨hrΛ, hrr⟩, rfl⟩ x hx
    rw [lineReflection_apply_of_inner_self_eq_two hrr, sub_sub_cancel_left, ← neg_smul]
    exact hΛ.smul_mem _ (O.neg_mem (hx r hrΛ)) _ hrΛ
  induction hg using Subgroup.closure_induction'' generalizing x with
  | mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; exact hgen ℓ hℓ x hx
  | inv_mem g hg =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hg; rw [lineReflection_inv]; exact hgen ℓ hℓ x hx
  | one => simpa using h0
  | mul g h _ _ hg hh =>
    have hhx := hh hx
    have hx' : ∀ u ∈ Λ, inner ℂ u (h x) ∈ O := fun u hu => by
      rw [show h x = x + (h x - x) by abel, inner_add_right]
      exact O.add_mem (hx u hu) (hΛ.inner_mem _ hu _ hhx)
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply,
      show g (h x) - x = (g (h x) - h x) + (h x - x) by abel]
    exact hΛ.add_mem _ (hg hx') _ hhx

omit [FiniteDimensional ℂ V] in
/-- A subgroup containing `-1` has a nontrivial center. -/
theorem one_lt_card_center_of_neg_mem {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G] [Nontrivial V]
    {P : V ≃ₗᵢ[ℂ] V} (hP : P ∈ G) (hPv : ∀ v, P v = -v) : 1 < Nat.card (Subgroup.center G) := by
  rw [Finite.one_lt_card_iff_nontrivial]
  refine ⟨⟨⟨P, hP⟩, Subgroup.mem_center_iff.mpr fun h => Subtype.ext ?_⟩, 1, fun h => ?_⟩
  · ext v; simp [hPv, map_neg]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := congrArg (fun g : Subgroup.center G => ((g : G) : V ≃ₗᵢ[ℂ] V) v) h
    simp only [OneMemClass.coe_one, LinearIsometryEquiv.coe_one, id_eq, hPv] at this
    exact hv (by linear_combination (norm := module) (-(1 / 2 : ℂ)) • this)

/-- The center of a primitive group whose only scalar is `1` is trivial. -/
theorem card_center_eq_one {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Nontrivial V]
    (hG : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h1 : ∀ g ∈ G, ∀ c : ℂ, (∀ v, g v = c • v) → c = 1) : Nat.card (Subgroup.center G) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
  have hmem : ∀ x : G, x ∈ Subgroup.center G → x = 1 := fun x hx => by
    rw [center_eq_scalars (isIrreducible_of_isPrimitive_unitary hG), Subgroup.mem_subgroupOf] at hx
    obtain ⟨c, hc⟩ := hx
    have := h1 _ x.2 c hc
    subst this
    exact Subtype.ext (LinearIsometryEquiv.ext fun v => by simpa using hc v)
  exact Subtype.ext ((hmem a a.2).trans (hmem b b.2).symm)

end Center

section Types

/-- A pairwise orthogonal family of at least `finrank ℂ V` nonzero vectors spans `V`. -/
theorem span_eq_top_of_pairwise {n : ℕ} {x : Fin n → V} (hx0 : ∀ i, x i ≠ 0)
    (horth : Pairwise fun i j => inner ℂ (x i) (x j) = 0) (hn : finrank ℂ V ≤ n) :
    span ℂ (Set.range x) = ⊤ := by
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hx0 horth
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_le (span ℂ (Set.range x))
  rw [Fintype.card_fin] at h1
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **The center of `W(H₃)` is nontrivial**: `-1` is the product of the reflections in the three
pairwise orthogonal roots `e₀ - e₁`, `z_A(0)` and `z_B(0)`. -/
theorem one_lt_card_center_of_isPrimGroup_h3 {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimGroup G .H3) : 1 < Nat.card (Subgroup.center G) := by
  have hcard := card_of_isPrimGroup_h3 hG
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨h3, e0, e1, u, hst, h0, rfl⟩ := hG
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  set x : Fin 3 → V := ![e0 - zeta5 ^ 0 • e1, zA e0 e1 u 0, zB e0 e1 u 0]
  have hxL : ∀ i, ℂ ∙ x i ∈ h3Lines e0 e1 u := fun i => by
    fin_cases i
    · exact sig_mem_h3 0
    · exact zA_mem_h3 0
    · exact zB_mem_h3 0
  have hxx : ∀ i, inner ℂ (x i) (x i) = (2 : ℂ) := fun i => by
    fin_cases i
    · exact inner_starRoot_self hst 0
    · exact inner_zA_self hst h0 0
    · exact inner_zB_self hst h0 0
  have hσA : inner ℂ (zA e0 e1 u 0) (e0 - zeta5 ^ 0 • e1) = 0 := by
    have : ℂ ∙ zA e0 e1 u 0 ∈ orthLines (h3Lines e0 e1 u) (e0 - zeta5 ^ 0 • e1) := by
      rw [orthLines_h3Lines hst h0]; exact Or.inl rfl
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp this.2
  have hσB : inner ℂ (zB e0 e1 u 0) (e0 - zeta5 ^ 0 • e1) = 0 := by
    have : ℂ ∙ zB e0 e1 u 0 ∈ orthLines (h3Lines e0 e1 u) (e0 - zeta5 ^ 0 • e1) := by
      rw [orthLines_h3Lines hst h0]; exact Or.inr rfl
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp this.2
  have hAB := inner_zA_zB_zero hst h0
  have horth : Pairwise fun i j => inner ℂ (x i) (x j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [x, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hij ⊢
    all_goals first
      | exact absurd rfl hij
      | assumption
      | exact inner_eq_zero_symm.mp hσA
      | exact inner_eq_zero_symm.mp hσB
      | exact inner_eq_zero_symm.mp hAB
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hxx i; rw [h, inner_zero_left] at this; norm_num at this
  obtain ⟨P, hP, hPv⟩ :=
    exists_neg_mem_of_pairwise x hxL horth (span_eq_top_of_pairwise hx0 horth h3.le)
  exact one_lt_card_center_of_neg_mem hP hPv

/-- **The center of `W(K₅)` is nontrivial**: `-1` is the product of the reflections in the root
`h = θ⁻¹ ∑ fᵢ + w` and in the four pairwise orthogonal roots `g₀ ∓ g₁`, `g₂ ∓ g₃` of the
subsystem `D₄` orthogonal to `h`. -/
theorem one_lt_card_center_of_isPrimGroup_k5 {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hG : IsPrimGroup G .K5) : 1 < Nat.card (Subgroup.center G) := by
  have hcard := card_of_isPrimGroup_k5 hG
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  set g := k5Frame f w
  set h := dOmegaCoset f w fun _ => 1
  have hgo := orthonormal_iff_ite.mp (orthonormal_k5Frame hf hfw hw)
  have hgh : ∀ i, inner ℂ (g i) h = 0 := inner_k5Frame_h hf hfw hw
  have hhg : ∀ i, inner ℂ h (g i) = 0 := fun i => by
    rw [← inner_conj_symm, hgh, map_zero]
  have hh2 : inner ℂ h h = (2 : ℂ) :=
    inner_dOmegaCoset_self_k5 hf hfw hw (ζ := fun _ => 1) fun _ => one_pow 3
  have hD : ∀ a b : Fin 4, a ≠ b → ∀ ε : ℂ, ε ^ 2 = 1 →
      ℂ ∙ (g a - ε • g b) ∈ latticeLines (dOmegaLattice f w) := fun a b hab ε hε => by
    have : ℂ ∙ (g a - ε • g b) ∈ orthLines (latticeLines (dOmegaLattice f w)) h := by
      rw [orthLines_k5 hf hfw hw]; exact ⟨a, b, hab, ε, hε, rfl⟩
    exact this.1
  set x : Fin 5 → V := ![h, g 0 - (1 : ℂ) • g 1, g 0 - (-1 : ℂ) • g 1, g 2 - (1 : ℂ) • g 3,
    g 2 - (-1 : ℂ) • g 3]
  have hxL : ∀ i, ℂ ∙ x i ∈ latticeLines (dOmegaLattice f w) := fun i => by
    fin_cases i
    · exact seeds_subset_latticeLines_dOmegaLattice hf hfw (k5_hw hw) (Or.inr rfl)
    · exact hD 0 1 (by decide) 1 (by norm_num)
    · exact hD 0 1 (by decide) (-1) (by norm_num)
    · exact hD 2 3 (by decide) 1 (by norm_num)
    · exact hD 2 3 (by decide) (-1) (by norm_num)
  have horth : Pairwise fun i j => inner ℂ (x i) (x j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [x, g, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hgo, hgh, hhg,
        (orthonormal_k5Frame hf hfw hw).1] at hij ⊢
  have hx0 : ∀ i, x i ≠ 0 := fun i h0 => by
    fin_cases i
    · have := congrArg (inner ℂ h) h0
      simp only [x, Fin.zero_eta, Matrix.cons_val_zero, inner_zero_right] at this
      rw [hh2] at this; norm_num at this
    · have := congrArg (inner ℂ (g 0)) h0
      simp [x, g, inner_sub_right, hgo, (orthonormal_k5Frame hf hfw hw).1] at this
    · have := congrArg (inner ℂ (g 0)) h0
      simp [x, g, inner_add_right, hgo, (orthonormal_k5Frame hf hfw hw).1] at this
    · have := congrArg (inner ℂ (g 2)) h0
      simp [x, g, inner_sub_right, hgo, (orthonormal_k5Frame hf hfw hw).1] at this
    · have := congrArg (inner ℂ (g 2)) h0
      simp [x, g, inner_add_right, hgo, (orthonormal_k5Frame hf hfw hw).1] at this
  have h5 : finrank ℂ V ≤ 5 := by
    have hr : Set.range f ∪ {w} = Set.range (Fin.cons w f : Fin 5 → V) := by
      rw [Fin.range_cons, Set.union_comm, Set.singleton_union]
    rw [← finrank_top ℂ V, ← hspan, hr]
    exact (finrank_range_le_card _).trans (by simp)
  obtain ⟨P, hP, hPv⟩ :=
    exists_neg_mem_of_pairwise x hxL horth (span_eq_top_of_pairwise hx0 horth h5)
  exact one_lt_card_center_of_neg_mem hP hPv

/-- **The center of `W(E₆)` is trivial.** The vector `x = (4/3) w` has integral inner products
with the lattice `Λ = D₅ + ℤ (½ ∑ fᵢ + w)` of `E₆`, so `g x - x ∈ Λ` for every `g ∈ W(E₆)`. For a
scalar `g = c` this gives `c = 1 + 3k/4` with an integer `k`; since `|c| = 1`, `c = 1`. -/
theorem card_center_of_isPrimGroup_e6 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .E6) :
    Nat.card (Subgroup.center G) = 1 := by
  have hprim := isPrimitive_of_isPrimGroup hG (fun h => by cases h)
  obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
  have : Nontrivial V := ⟨⟨f 0, 0, hf.ne_zero 0⟩⟩
  refine card_center_eq_one hprim fun g hg c hc => ?_
  have hΛ := isIntegralLattice_dPlusLattice hf hfw (inner_dPlusVector_self_e6 hf hfw hw)
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw, map_zero]
  have hwΛ : ∀ u ∈ dPlusLattice f w, ∃ k : ℤ, inner ℂ w u = (k : ℂ) * (3 / 4) := by
    rintro _ ⟨m, ⟨y, -, -, rfl⟩, c', hc', rfl⟩
    obtain ⟨k, rfl⟩ := Subring.mem_bot.mp hc'
    refine ⟨k, ?_⟩
    simp only [dPlusVector, inner_add_right, inner_sum, inner_smul_right, hwf, hw, mul_zero,
      Finset.sum_const_zero, zero_add]
  have h0 : (0 : V) ∈ dPlusLattice f w :=
    ⟨0, ⟨0, fun _ => zero_mem _, ⟨0, zero_mem _, by simp⟩, by simp⟩, 0, zero_mem _, by simp⟩
  have hdual : ∀ u ∈ dPlusLattice f w, inner ℂ u ((4 / 3 : ℂ) • w) ∈ (⊥ : Subring ℂ) := by
    intro u hu
    obtain ⟨k, hk⟩ := hwΛ u hu
    rw [inner_smul_right, ← inner_conj_symm, hk]
    refine Subring.mem_bot.mpr ⟨k, ?_⟩
    simp only [map_mul, map_intCast, map_div₀, map_ofNat]
    ring
  have hsub := sub_mem_of_mem_lineReflectionGroup_latticeLines hΛ h0 hg hdual
  rw [hc] at hsub
  obtain ⟨k, hk⟩ := hwΛ _ hsub
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hw] at hk
  have hc1 : c = ((1 + k * (3 / 4) : ℝ) : ℂ) := by push_cast; linear_combination hk
  have hn : ‖c‖ = 1 := by
    have hw0 : w ≠ 0 := fun h => by rw [h, inner_zero_left] at hw; norm_num at hw
    have := g.norm_map w
    rw [hc, norm_smul] at this
    exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hw0)).mp this
  rw [hc1, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).mp hn with h | h
  · have hk0 : (k : ℝ) = 0 := by linarith
    rw [hc1, hk0]; norm_num
  · have : (3 * k : ℝ) = -8 := by linarith
    have : 3 * k = -8 := by exact_mod_cast this
    omega

/-- **The center of `W(A_n)` is trivial** for `n ≥ 2`. A scalar `c` in `W(A_n)` maps `b₀` to some
`bₖ`; the inner products of the simplex force `c = 1`. -/
theorem card_center_of_isPrimGroup_a {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .A)
    (hA : 4 ≤ finrank ℂ V) : Nat.card (Subgroup.center G) = 1 := by
  have hprim := isPrimitive_of_isPrimGroup hG (fun _ => hA)
  obtain ⟨n, hn, b, hb, hspan, rfl⟩ := hG
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  refine card_center_eq_one hprim fun g hg c hc => ?_
  obtain ⟨k, hk⟩ := exists_apply_eq_of_mem_aGroup hb hg 0
  rw [hc] at hk
  have hval : ∀ i j, inner ℂ (b i) (b j) = (if i = j then 1 else 0) - 1 / ((n : ℂ) + 1) :=
    fun i j => by rw [hb i j, Fintype.card_fin]; push_cast; rfl
  have e1 := congrArg (inner ℂ (b 0)) hk
  have e2 := congrArg (fun v => inner ℂ v v) hk
  simp only [inner_smul_right, inner_smul_left, hval, ↓reduceIte] at e1 e2
  have hn1 : (n : ℂ) + 1 ≠ 0 := by norm_cast
  have hn0 : (n : ℂ) ≠ 0 := by norm_cast; omega
  by_cases h : (0 : Fin (n + 1)) = k
  · simp only [h, ↓reduceIte] at e1
    field_simp at e1
    exact mul_left_cancel₀ hn0 (by linear_combination e1)
  · simp only [h, ↓reduceIte] at e1
    field_simp at e1 e2
    have hcn : c * n = -1 := by linear_combination e1
    have hcc : starRingEnd ℂ c * c = 1 := mul_left_cancel₀ hn0 (by linear_combination e2)
    have hcn' : starRingEnd ℂ c * n = -1 := by
      simpa using congrArg (starRingEnd ℂ) hcn
    have : (n : ℂ) ^ 2 = 1 := by
      linear_combination (starRingEnd ℂ c * n) * hcn - hcn' - n ^ 2 * hcc
    have : n ^ 2 = 1 := by exact_mod_cast this
    nlinarith

end Types

section Isomorphism

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The orders of the primitive reflection groups of rank at least `3` other than `W(A_n)`, as
computed in `ComplexReflectionGroup.card_of_isPrimGroup`. -/
def primCard : PrimType → ℕ
  | .A => 0
  | .E6 => 51840
  | .E7 => 2903040
  | .E8 => 696729600
  | .K5 => 51840
  | .K6 => 39191040
  | .J34 => 336
  | .F4 => 1152
  | .N4 => 7680
  | .O4 => 46080
  | .H3 => 120
  | .J35 => 2160
  | .H4 => 14400
  | .L3 => 648
  | .M3 => 1296
  | .L4 => 155520

/-- **The orders of the primitive groups of rank at least `3`** other than `W(A_n)`. -/
theorem card_of_isPrimGroup {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {t : PrimType} (hG : IsPrimGroup G t)
    (ht : t ≠ .A) : Nat.card G = primCard t := by
  cases t
  · exact absurd rfl ht
  · exact card_of_isPrimGroup_e6 hG
  · exact card_of_isPrimGroup_e7 hG
  · exact card_of_isPrimGroup_e8 hG
  · exact card_of_isPrimGroup_k5 hG
  · exact card_of_isPrimGroup_k6 hG
  · exact card_of_isPrimGroup_j34 hG
  · exact card_of_isPrimGroup_f4 hG
  · exact card_of_isPrimGroup_n4 hG
  · exact card_of_isPrimGroup_o4 hG
  · exact card_of_isPrimGroup_h3 hG
  · exact card_of_isPrimGroup_j35 hG
  · exact card_of_isPrimGroup_h4 hG
  · exact card_of_isPrimGroup_l3 hG
  · exact card_of_isPrimGroup_m3 hG
  · exact card_of_isPrimGroup_l4 hG

/-- **The order of `W(A_n)`** is `(n + 1)!` [LT, §2.2]. -/
theorem card_of_isPrimGroup_a {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .A) :
    ∃ n, 2 ≤ n ∧ Nat.card G = (n + 1).factorial := by
  obtain ⟨n, hn, b, hb, -, rfl⟩ := hG
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact ⟨n, hn, by rw [card_aGroup hb, Fintype.card_fin]⟩

/-- Distinct types other than `A` have distinct orders, except `E₆` and `K₅`. -/
theorem eq_of_primCard_eq {t t' : PrimType} (ht : t ≠ .A) (ht' : t' ≠ .A)
    (h : primCard t = primCard t') : t = t' ∨ (t = .E6 ∧ t' = .K5) ∨ (t = .K5 ∧ t' = .E6) := by
  cases t <;> cases t' <;> simp_all [primCard]

/-- The only type other than `A` whose order is a factorial `(n + 1)!` is `H₃`. -/
theorem eq_h3_of_factorial_eq {n : ℕ} {t : PrimType} (ht : t ≠ .A)
    (h : (n + 1).factorial = primCard t) : t = .H3 := by
  have hle : primCard t ≤ 696729600 := by cases t <;> simp [primCard]
  have hn : n + 1 < 13 := by
    by_contra hn
    have h13 := Nat.factorial_le (show 13 ≤ n + 1 by omega)
    have : (13 : ℕ).factorial = 6227020800 := by decide
    omega
  have hn' : n < 12 := by omega
  interval_cases n <;> cases t <;> simp_all [primCard, Nat.factorial]

/-- The orders of `G₄, …, G₂₂` [LT, Tables 6.1–6.3] are at most `3600` and differ from the orders
of the primitive groups of rank at least `3` other than `W(A_n)`. -/
theorem stGroup_card_ne : ∀ k ∈ Finset.range 23, 4 ≤ k →
    typeCard (stType k) * stZ k ≤ 3600 ∧ typeCard (stType k) * stZ k ≠ 120 ∧
      typeCard (stType k) * stZ k ≠ 336 ∧ typeCard (stType k) * stZ k ≠ 648 ∧
      typeCard (stType k) * stZ k ≠ 1152 ∧ typeCard (stType k) * stZ k ≠ 1296 ∧
      typeCard (stType k) * stZ k ≠ 2160 := by
  decide +kernel

/-- The centers of `G₄, …, G₂₂` are nontrivial [LT, Tables 6.1–6.3]. -/
theorem stZ_ne_one : ∀ k ∈ Finset.range 23, 4 ≤ k → stZ k ≠ 1 := by
  decide +kernel

section RankTwo

variable {e₁ e₂ : V} {e₁' e₂' : W}

/-- The order of `G_k` is `typeCard (stType k) · stZ k`. -/
theorem card_stGroup (hV : finrank ℂ V = 2) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) :
    Nat.card (stGroup k e₁ e₂) = typeCard (stType k) * stZ k := by
  rw [(stGroup_card hV he₁ he₂ h₁₂ hk4 hk22).1, card_scalars_stGroup hV he₁ he₂ h₁₂ hk4 hk22]

/-- **The groups `G₄, …, G₂₂` are pairwise non-isomorphic**, also in different spaces. -/
theorem eq_of_mulEquiv_stGroup' (hV : finrank ℂ V = 2) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) (hW : finrank ℂ W = 2) (he₁' : ‖e₁'‖ = 1) (he₂' : ‖e₂'‖ = 1)
    (h₁₂' : inner ℂ e₁' e₂' = 0) {k k' : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22) (hk4' : 4 ≤ k')
    (hk22' : k' ≤ 22) (e : stGroup k e₁ e₂ ≃* stGroup k' e₁' e₂') : k = k' := by
  have hcard := Nat.card_congr e.toEquiv
  have hcen := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  rw [card_center_stGroup hV he₁ he₂ h₁₂ hk4 hk22,
    card_center_stGroup hW he₁' he₂' h₁₂' hk4' hk22'] at hcen
  rw [card_stGroup hV he₁ he₂ h₁₂ hk4 hk22, card_stGroup hW he₁' he₂' h₁₂' hk4' hk22'] at hcard
  rcases stZ_pairs k (Finset.mem_range.mpr (by omega)) k' (Finset.mem_range.mpr (by omega)) hk4
      hk4' hcard hcen with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd ((hasCharFour_stGroup hV he₁ he₂ h₁₂ (Or.inl rfl)).of_mulEquiv e)
      (not_hasCharFour_stGroup hW he₁' he₂' h₁₂' (Or.inl rfl))
  · exact absurd ((hasCharFour_stGroup hW he₁' he₂' h₁₂' (Or.inl rfl)).of_mulEquiv e.symm)
      (not_hasCharFour_stGroup hV he₁ he₂ h₁₂ (Or.inl rfl))
  · exact absurd ((hasCharFour_stGroup hV he₁ he₂ h₁₂ (Or.inr rfl)).of_mulEquiv e)
      (not_hasCharFour_stGroup hW he₁' he₂' h₁₂' (Or.inr rfl))
  · exact absurd ((hasCharFour_stGroup hW he₁' he₂' h₁₂' (Or.inr rfl)).of_mulEquiv e.symm)
      (not_hasCharFour_stGroup hV he₁ he₂ h₁₂ (Or.inr rfl))

/-- A group `G_k` is not isomorphic to a primitive group of rank at least `3`: `W(A_n)` has a
trivial center, and the other types have orders different from those of `G₄, …, G₂₂`. -/
theorem not_mulEquiv_stGroup_prim (hV : finrank ℂ V = 2) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℂ e₁ e₂ = 0) {k : ℕ} (hk4 : 4 ≤ k) (hk22 : k ≤ 22)
    {H : Subgroup (W ≃ₗᵢ[ℂ] W)} {t : PrimType} (hH : IsOfClass H (.prim t))
    (e : stGroup k e₁ e₂ ≃* H) : False := by
  obtain ⟨hHt, hA⟩ := hH
  have hcard := Nat.card_congr e.toEquiv
  have hcen := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  rw [card_center_stGroup hV he₁ he₂ h₁₂ hk4 hk22] at hcen
  rw [card_stGroup hV he₁ he₂ h₁₂ hk4 hk22] at hcard
  have hk := Finset.mem_range.mpr (show k < 23 by omega)
  by_cases ht : t = .A
  · subst ht
    rw [card_center_of_isPrimGroup_a hHt (hA rfl)] at hcen
    exact stZ_ne_one k hk hk4 hcen
  · rw [card_of_isPrimGroup hHt ht] at hcard
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stGroup_card_ne k hk hk4
    cases t <;> simp only [primCard] at hcard <;> first | exact absurd rfl ht | omega

end RankTwo

/-- `W(A_n)` is not isomorphic to a primitive group of rank at least `3` of another type. The
only candidate by the orders is `W(H₃) ≅ W(A₄)`, whose center is nontrivial. -/
theorem not_mulEquiv_a_prim {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    {t : PrimType} (hG : IsOfClass G (.prim .A)) (hH : IsOfClass H (.prim t)) (ht : t ≠ .A)
    (e : G ≃* H) : False := by
  obtain ⟨hGt, hA⟩ := hG
  obtain ⟨hHt, -⟩ := hH
  have hcard := Nat.card_congr e.toEquiv
  have hcen := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  obtain ⟨n, -, hn⟩ := card_of_isPrimGroup_a hGt
  rw [hn, card_of_isPrimGroup hHt ht] at hcard
  obtain rfl := eq_h3_of_factorial_eq ht hcard
  rw [card_center_of_isPrimGroup_a hGt (hA rfl)] at hcen
  exact absurd hcen (one_lt_card_center_of_isPrimGroup_h3 hHt).ne

/-- **Isomorphic primitive groups of rank at least `3` have the same type.** -/
theorem eq_of_mulEquiv_prim {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    {t t' : PrimType} (hG : IsOfClass G (.prim t)) (hH : IsOfClass H (.prim t'))
    (e : G ≃* H) : t = t' := by
  by_cases ht : t = .A
  · subst ht
    by_contra ht'
    exact not_mulEquiv_a_prim hG hH (Ne.symm ht') e
  by_cases ht' : t' = .A
  · subst ht'
    exact (not_mulEquiv_a_prim hH hG ht e.symm).elim
  have hcard := Nat.card_congr e.toEquiv
  have hcen := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  rw [card_of_isPrimGroup hG.1 ht, card_of_isPrimGroup hH.1 ht'] at hcard
  rcases eq_of_primCard_eq ht ht' hcard with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [card_center_of_isPrimGroup_e6 hG.1] at hcen
    exact absurd hcen (one_lt_card_center_of_isPrimGroup_k5 hH.1).ne
  · rw [card_center_of_isPrimGroup_e6 hH.1] at hcen
    exact absurd hcen.symm (one_lt_card_center_of_isPrimGroup_k5 hG.1).ne

/-- **Isomorphic irreducible reflection groups have the same type** [Thi14, Theorem 15.54]. Let
`G` and `H` be irreducible finite unitary reflection groups of classes `c` and `c'` of the
Shephard–Todd list, in possibly different spaces. If `G` and `H` are isomorphic as abstract
groups, then `c = c'`. -/
theorem stClass_eq_of_mulEquiv {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {H : Subgroup (W ≃ₗᵢ[ℂ] W)}
    {c c' : STClass} (hc : c.Valid) (hc' : c'.Valid) (hG : IsOfClass G c) (hH : IsOfClass H c')
    (e : G ≃* H) : c = c' := by
  by_cases himp : c.IsCyclicOrMonomial ∨ c'.IsCyclicOrMonomial
  · exact stClass_eq_of_mulEquiv_of_isCyclicOrMonomial hc hc' hG hH e himp
  push Not at himp
  obtain ⟨himp, himp'⟩ := himp
  cases c with
  | cyclic m => exact absurd trivial himp
  | monomial m p n => exact absurd trivial himp
  | rankTwo k =>
    obtain ⟨hV, e₁, e₂, he₁, he₂, h₁₂, rfl⟩ := hG
    cases c' with
    | cyclic m => exact absurd trivial himp'
    | monomial m p n => exact absurd trivial himp'
    | rankTwo k' =>
      obtain ⟨hW, e₁', e₂', he₁', he₂', h₁₂', rfl⟩ := hH
      rw [eq_of_mulEquiv_stGroup' hV he₁ he₂ h₁₂ hW he₁' he₂' h₁₂' hc.1 hc.2 hc'.1 hc'.2 e]
    | prim t => exact (not_mulEquiv_stGroup_prim hV he₁ he₂ h₁₂ hc.1 hc.2 hH e).elim
  | prim t =>
    cases c' with
    | cyclic m => exact absurd trivial himp'
    | monomial m p n => exact absurd trivial himp'
    | rankTwo k' =>
      obtain ⟨hW, e₁', e₂', he₁', he₂', h₁₂', rfl⟩ := hH
      exact (not_mulEquiv_stGroup_prim hW he₁' he₂' h₁₂' hc'.1 hc'.2 hG e.symm).elim
    | prim t' => rw [eq_of_mulEquiv_prim hG hH e]

/-- **Isomorphism and conjugacy.** Let `G` be a group of a class of the Shephard–Todd list and
`H` an irreducible finite unitary reflection group in the same space. Then `G` and `H` are
isomorphic as abstract groups if and only if they are conjugate. -/
theorem nonempty_mulEquiv_iff_conj {G H : Subgroup (V ≃ₗᵢ[ℂ] V)} {c : STClass} (hc : c.Valid)
    (hG : IsOfClass G c) (hH : IsUnitaryReflectionGroup H)
    (hHirr : IsIrreducible (UnitaryGroup.linMaps (H : Set (V ≃ₗᵢ[ℂ] V)))) :
    Nonempty (G ≃* H) ↔ ∃ u : V ≃ₗᵢ[ℂ] V, G.map (MulAut.conj u).toMonoidHom = H := by
  constructor
  · rintro ⟨e⟩
    have hV : 0 < finrank ℂ V := by
      have := fits_of_isOfClass hG
      cases c with
      | cyclic m => simp only [STClass.Fits] at this; omega
      | monomial m p n => simp only [STClass.Fits] at this; have := hc.2.2.1; omega
      | rankTwo k => rw [hG.1]; norm_num
      | prim t => have := three_le_finrank_of_isPrimGroup hG.1 hG.2; omega
    obtain ⟨c', ⟨hc', hHc'⟩, -⟩ := existsUnique_stClass hH hHirr hV
    exact (conj_iff_stClass_eq hc hc' hG hHc').mpr (stClass_eq_of_mulEquiv hc hc' hG hHc' e)
  · rintro ⟨u, rfl⟩
    exact ⟨G.equivMapOfInjective _ (MulAut.conj u).injective⟩

end Isomorphism

end ComplexReflectionGroup
