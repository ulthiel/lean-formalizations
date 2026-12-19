/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Distinctness

/-!
# Transport of the models of the primitive groups

A unitary map `U` carries the line systems of the classification, built from a frame `F`, to the
same line systems built from the frame `U ∘ F`, and conjugation by `U` carries the group of a
model to the group of the transported model. Two frames with the same Gram matrix differ by a
unitary map. Hence the groups of one type of `ComplexReflectionGroup.IsPrimGroup` are conjugate
to each other, and conjugates of such groups are again of that type.

For `J₃^{(4)}` the two models with `λ` and `λ̄` give the same line system in different frames
(`j3Model_j3Swap`); [LT, §7.6.2] give this equivalence by a unitary matrix.

These results show that a class of `shephardTodd_classification` (`ShephardTodd`) is a single
conjugacy class (`exists_conj_of_isPrimGroup`). The arguments are our own.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Groups

/-! ### Conjugation of the groups of line systems -/

variable (U : V ≃ₗᵢ[ℂ] V)

theorem map_conj_lineReflectionGroup (L : Set (Submodule ℂ V)) :
    (lineReflectionGroup L).map (MulAut.conj U).toMonoidHom =
      lineReflectionGroup (mapLines U L) := by
  unfold lineReflectionGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext r; constructor
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨_, ⟨ℓ, hℓ, rfl⟩, by rw [lineReflection_map]; rfl⟩
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨_, ⟨ℓ, hℓ, rfl⟩, by rw [lineReflection_map]; rfl⟩

theorem map_conj_reflGroup (T D : Set (Submodule ℂ V)) :
    (reflGroup T D).map (MulAut.conj U).toMonoidHom = reflGroup (mapLines U T) (mapLines U D) := by
  unfold reflGroup
  rw [MonoidHom.map_closure, Set.image_union]
  congr 1
  congr 1
  · ext r; constructor
    · rintro ⟨s, ⟨hs, hs3, hsT⟩, rfl⟩
      refine ⟨by rw [conj_toMonoidHom_apply]; exact isReflection_conj U hs, ?_, ?_⟩
      · exact (MulEquiv.orderOf_eq (MulAut.conj U) s).trans hs3
      · rw [conj_toMonoidHom_apply, range_one_sub_conj]; exact ⟨_, hsT, rfl⟩
    · rintro ⟨hr, hr3, ℓ, hℓ, hrℓ⟩
      refine ⟨U⁻¹ * r * U, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa using isReflection_conj U⁻¹ hr
      · have := MulEquiv.orderOf_eq (MulAut.conj U⁻¹) r
        rw [MulAut.conj_apply, inv_inv] at this
        rw [this, hr3]
      · have := range_one_sub_conj U⁻¹ r
        rw [inv_inv] at this
        rw [this, ← hrℓ]
        convert hℓ using 1
        exact map_map_symm U ℓ
      · rw [conj_toMonoidHom_apply]; group
  · ext r; constructor
    · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
      exact ⟨_, ⟨ℓ, hℓ, rfl⟩, by rw [lineReflection_map]; rfl⟩
    · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
      exact ⟨_, ⟨ℓ, hℓ, rfl⟩, by rw [lineReflection_map]; rfl⟩

end Groups

section Models

/-! ### Transport of the line systems -/

variable (U : V ≃ₗᵢ[ℂ] V)

theorem mapLines_dLines {ι : Type*} (e : ι → V) (m : ℕ) :
    mapLines U (dLines e m) = dLines (fun i => U (e i)) m := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨h, j, hhj, ζ, hζ, rfl⟩, rfl⟩
    exact ⟨h, j, hhj, ζ, hζ, by dsimp only; rw [map_span_singleton, map_sub, map_smul]⟩
  · rintro ⟨h, j, hhj, ζ, hζ, rfl⟩
    exact ⟨_, ⟨h, j, hhj, ζ, hζ, rfl⟩, by dsimp only; rw [map_span_singleton, map_sub, map_smul]⟩

theorem mapLines_range {ι : Type*} (v : ι → V) :
    mapLines U (Set.range fun i => ℂ ∙ v i) = Set.range fun i => ℂ ∙ U (v i) := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (map_span_singleton U _).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, map_span_singleton U _⟩

theorem mapLines_setOf {α : Type*} (P : α → Prop) (v : α → V) :
    mapLines U {ℓ | ∃ a, P a ∧ ℓ = ℂ ∙ v a} = {ℓ | ∃ a, P a ∧ ℓ = ℂ ∙ U (v a)} := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, map_span_singleton U _⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, map_span_singleton U _⟩

theorem mapLines_bLines {ι : Type*} (e : ι → V) (k : ℕ) :
    mapLines U (bLines e k) = bLines (fun i => U (e i)) k := by
  rw [bLines, mapLines_union, mapLines_dLines, mapLines_range, bLines]

omit [FiniteDimensional ℂ V] in
theorem map_patternVec {ι : Type*} [Fintype ι] (f : ι → V) (ζ : ι → ℂ) :
    U (patternVec f ζ) = patternVec (fun i => U (f i)) ζ := by
  simp [patternVec, map_sum, map_smul]

theorem mapLines_j3Model (f : Fin 3 → V) (μ : ℂ) :
    mapLines U (j3Model f μ) = j3Model (fun i => U (f i)) μ := by
  rw [j3Model, mapLines_union, mapLines_bLines, mapLines_setOf, j3Model]
  simp only [map_patternVec]

theorem mapLines_f4Model (f : Fin 4 → V) :
    mapLines U (f4Model f) = f4Model (fun i => U (f i)) := by
  rw [f4Model, mapLines_union, mapLines_bLines, mapLines_setOf, f4Model]
  simp only [map_patternVec]

theorem mapLines_patternLines (f : Fin 4 → V) (P : ℂ → Prop) :
    mapLines U (patternLines f P) = patternLines (fun i => U (f i)) P := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨ζ, h1, h2, rfl⟩, rfl⟩; exact ⟨ζ, h1, h2, by dsimp only; rw [map_span_singleton, map_patternVec]⟩
  · rintro ⟨ζ, h1, h2, rfl⟩
    exact ⟨_, ⟨ζ, h1, h2, rfl⟩, by dsimp only; rw [map_span_singleton, map_patternVec]⟩

theorem mapLines_n4Model (f : Fin 4 → V) (c : ℂ) :
    mapLines U (n4Model f c) = n4Model (fun i => U (f i)) c := by
  rw [n4Model, mapLines_union, mapLines_dLines, mapLines_patternLines, n4Model]

theorem mapLines_o4Model (f : Fin 4 → V) (ε : ℂ) :
    mapLines U (o4Model f ε) = o4Model (fun i => U (f i)) ε := by
  rw [o4Model, mapLines_union, mapLines_bLines, mapLines_patternLines, o4Model]

theorem mapLines_l3Lines (f : Fin 3 → V) :
    mapLines U (l3Lines f) = l3Lines (fun i => U (f i)) := by
  rw [l3Lines, mapLines_union, mapLines_range, mapLines_range, l3Lines]
  simp only [map_add, map_smul]

theorem mapLines_l4Lines (f : Fin 4 → V) :
    mapLines U (l4Lines f) = l4Lines (fun i => U (f i)) := by
  have h : ∀ a b c : V, (fun i => U (![a, b, c] i)) = ![U a, U b, U c] := fun a b c => by
    ext i; fin_cases i <;> rfl
  rw [l4Lines, mapLines_union, mapLines_union, mapLines_union, mapLines_l3Lines,
    mapLines_l3Lines, mapLines_l3Lines, mapLines_l3Lines, h, h, h, h, l4Lines]
  simp only [map_neg]

omit [FiniteDimensional ℂ V] in
theorem image_glue {O : Subring ℂ} (M : Set V) (h : V) (φ : V ≃ₗ[ℂ] V) :
    φ '' glue O M h = glue O (φ '' M) (φ h) := by
  ext v; constructor
  · rintro ⟨_, ⟨m, hm, c, hc, rfl⟩, rfl⟩
    exact ⟨φ m, ⟨m, hm, rfl⟩, c, hc, by simp⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, c, hc, rfl⟩
    exact ⟨m + c • h, ⟨m, hm, c, hc, rfl⟩, by simp⟩

omit [FiniteDimensional ℂ V] in
theorem image_dLattice {ι : Type*} [Fintype ι] {O : Subring ℂ} (π : ℂ) (e : ι → V)
    (φ : V ≃ₗ[ℂ] V) : φ '' dLattice O π e = dLattice O π (fun i => φ (e i)) := by
  ext v; constructor
  · rintro ⟨_, ⟨x, hx, hs, rfl⟩, rfl⟩
    exact ⟨x, hx, hs, by simp [map_sum, map_smul]⟩
  · rintro ⟨x, hx, hs, rfl⟩
    exact ⟨_, ⟨x, hx, hs, rfl⟩, by simp [map_sum, map_smul]⟩

omit [FiniteDimensional ℂ V] in
theorem image_dPlusLattice {ι : Type*} [Fintype ι] (f : ι → V) (v : V) :
    U '' dPlusLattice f v = dPlusLattice (fun i => U (f i)) (U v) := by
  have := image_glue (O := ⊥) (dLattice ⊥ 2 f) (dPlusVector f v) U.toLinearEquiv
  have h2 := image_dLattice (O := ⊥) 2 f U.toLinearEquiv
  simp only [LinearIsometryEquiv.coe_toLinearEquiv] at this h2
  rw [dPlusLattice, this, h2, dPlusLattice]
  simp [dPlusVector, map_sum, map_smul]

omit [FiniteDimensional ℂ V] in
theorem image_dOmegaLattice {ι : Type*} [Fintype ι] (f : ι → V) (w : V) :
    U '' dOmegaLattice f w = dOmegaLattice (fun i => U (f i)) (U w) := by
  have := image_glue (O := eisenstein) (dLattice eisenstein theta f) (dOmegaCoset f w fun _ => 1)
    U.toLinearEquiv
  have h2 := image_dLattice (O := eisenstein) theta f U.toLinearEquiv
  simp only [LinearIsometryEquiv.coe_toLinearEquiv] at this h2
  rw [dOmegaLattice, this, h2, dOmegaLattice]
  simp [dOmegaCoset, map_sum, map_smul]

theorem mapLines_dPlusLines {ι : Type*} [Fintype ι] (f : ι → V) (v : V) :
    mapLines U (latticeLines (dPlusLattice f v)) =
      latticeLines (dPlusLattice (fun i => U (f i)) (U v)) := by
  rw [mapLines_latticeLines, image_dPlusLattice]

theorem mapLines_dOmegaLines {ι : Type*} [Fintype ι] (f : ι → V) (w : V) :
    mapLines U (latticeLines (dOmegaLattice f w)) =
      latticeLines (dOmegaLattice (fun i => U (f i)) (U w)) := by
  rw [mapLines_latticeLines, image_dOmegaLattice]

end Models

section J3Swap

set_option hygiene false in
/-- Close an identity in `μ` using `hsq : μ ^ 2 = -μ - 2`. -/
local macro "lam_ring" : tactic => `(tactic| first
  | ring1
  | linear_combination (1 / 2 : ℂ) * hsq
  | linear_combination (-1 / 2 : ℂ) * hsq
  | linear_combination (1 / 4 : ℂ) * hsq
  | linear_combination (-1 / 4 : ℂ) * hsq)

/-! ### The two models of `J₃^{(4)}`

For `μ ∈ {λ, λ̄}` put `T_μ(g)_i = g_i + (μ/2) ∑_{j ≠ i} g_j`. The lines of `J₃^{(4)}(T_μ g, μ̄)`
are lines of `J₃^{(4)}(g, μ)`, and `T_μ̄ (T_μ g) = 2 g`; hence the two systems coincide. If `g` is
orthonormal, so is `T_μ(g) / √2`. -/

/-- The frame `T_μ(g)`. -/
noncomputable def j3Swap (μ : ℂ) (g : Fin 3 → V) : Fin 3 → V :=
  fun j => patternVec g fun m => if j = m then 1 else μ / 2

omit [FiniteDimensional ℂ V] in
theorem patternVec_patternVec {ι : Type*} [Fintype ι] (g : ι → V) (a : ι → ι → ℂ) (y : ι → ℂ) :
    patternVec (fun j => patternVec g (a j)) y = patternVec g fun m => ∑ j, y j * a j m := by
  simp only [patternVec, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (m : Fin 3) :
    m = a ∨ m = b ∨ m = c := by omega

theorem fin3_sum {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 3 → ℂ) :
    ∑ j, f j = f a + f b + f c := by
  have : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin3_cover hab hac hbc m
  rw [this, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

theorem fin3_third (a b : Fin 3) (hab : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c := by
  have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  refine ⟨⟨3 - a - b, by omega⟩, ?_, ?_⟩ <;> intro h <;> rw [Fin.ext_iff] at h <;>
    simp only at h <;> omega

variable {μ : ℂ} (hL : IsLamRoot μ) {g : Fin 3 → V}

omit [FiniteDimensional ℂ V] in
theorem patternVec_smul_mem_j3Model {x y : Fin 3 → ℂ} {k : ℂ} (hk : k ≠ 0)
    (hx : ∀ m, x m = k * y m) (hy : ℂ ∙ patternVec g y ∈ j3Model g μ) :
    ℂ ∙ patternVec g x ∈ j3Model g μ := by
  have : patternVec g x = k • patternVec g y := by
    simp only [patternVec, Finset.smul_sum, smul_smul, hx]
  rwa [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk)]

omit [FiniteDimensional ℂ V] in
theorem mem_j3Model_coord (i : Fin 3) : ℂ ∙ patternVec g (fun m => if i = m then 1 else 0) ∈
    j3Model g μ := by
  have : patternVec g (fun m => if i = m then 1 else 0) = g i := by
    simp [patternVec]
  rw [this]; exact Or.inl (Or.inr ⟨i, rfl⟩)

omit [FiniteDimensional ℂ V] in
theorem mem_j3Model_d {h j : Fin 3} (hhj : h ≠ j) {ζ : ℂ} (hζ : ζ ^ 2 = 1) :
    ℂ ∙ patternVec g (fun m => (if h = m then 1 else 0) - ζ * if j = m then 1 else 0) ∈
      j3Model g μ := by
  have : patternVec g (fun m => (if h = m then 1 else 0) - ζ * if j = m then 1 else 0) =
      g h - ζ • g j := by
    simp [patternVec, sub_smul, Finset.sum_sub_distrib]
  rw [this]; exact Or.inl (Or.inl ⟨h, j, hhj, ζ, hζ, rfl⟩)

omit [FiniteDimensional ℂ V] in
theorem mem_j3Model_pattern {ζ : Fin 3 → ℂ} (hζ : IsJ3Pattern μ ζ) :
    ℂ ∙ patternVec g ζ ∈ j3Model g μ := Or.inr ⟨ζ, hζ, rfl⟩

include hL

omit [FiniteDimensional ℂ V] in
/-- **`J₃^{(4)}(T_μ g, μ̄) ⊆ J₃^{(4)}(g, μ)`.** -/
theorem j3Model_j3Swap_subset (g : Fin 3 → V) : j3Model (j3Swap μ g) (-1 - μ) ⊆ j3Model g μ := by
  have hsq := hL.sq
  have hμ0 : μ ≠ 0 := hL.ne_zero
  have hμ1 : 1 + μ ≠ 0 := fun h => by
    have : μ = -1 := by linear_combination h
    rw [this] at hsq; norm_num at hsq
  have hμ2 : 1 - μ / 2 ≠ 0 := fun h => by
    have : μ = 2 := by linear_combination -2 * h
    rw [this] at hsq; norm_num at hsq
  rintro ℓ ((⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩) | ⟨ζ, ⟨c, hc, hζ⟩, rfl⟩)
  · -- the lines `T h - ζ T j`
    have e : j3Swap μ g h - ζ • j3Swap μ g j = patternVec g fun m =>
        (if h = m then 1 else μ / 2) - ζ * (if j = m then 1 else μ / 2) := by
      simp only [j3Swap, patternVec, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib,
        sub_smul]
    rw [e]
    obtain ⟨l, hhl, hjl⟩ := fin3_third h j hhj
    have hcov := fin3_cover hhj hhl hjl
    have hζ' : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp hζ' with h1 | h1
    · obtain rfl : ζ = 1 := by linear_combination h1
      refine patternVec_smul_mem_j3Model (k := 1 - μ / 2) hμ2 (fun m => ?_)
        (mem_j3Model_d hhj (one_pow 2))
      rcases hcov m with rfl | rfl | rfl <;> simp [hhj, hhl, hjl, Ne.symm hhj]
    · obtain rfl : ζ = -1 := by linear_combination h1
      refine patternVec_smul_mem_j3Model (k := μ) hμ0 (y := fun m => if l = m then 1 else -(μ / 2))
        (fun m => ?_) (mem_j3Model_pattern ⟨l, by simp, fun m hm => Or.inr (by simp [Ne.symm hm])⟩)
      rcases hcov m with rfl | rfl | rfl <;> simp [hhj, hhl, hjl, Ne.symm hhj, Ne.symm hhl,
        Ne.symm hjl] <;> linear_combination (1 / 2 : ℂ) * hsq
  · -- the lines `T i`
    exact mem_j3Model_pattern ⟨i, by simp, fun m hm => Or.inl (by simp [Ne.symm hm])⟩
  · -- the pattern lines of `T` with `μ̄`
    unfold j3Swap
    rw [patternVec_patternVec]
    obtain ⟨a, b, hab, hca, hcb⟩ : ∃ a b : Fin 3, a ≠ b ∧ c ≠ a ∧ c ≠ b := by
      fin_cases c
      exacts [⟨1, 2, by simp, by simp, by simp⟩, ⟨0, 2, by simp, by simp, by simp⟩,
        ⟨0, 1, by simp, by simp, by simp⟩]
    have hcov := fin3_cover hca hcb hab
    have hsum := fin3_sum hca hcb hab
    rcases hζ a (Ne.symm hca) with ha | ha <;> rcases hζ b (Ne.symm hcb) with hb | hb
    · -- `++`: the coordinate line of `g c`
      refine patternVec_smul_mem_j3Model (k := 2) two_ne_zero (fun m => ?_)
        (mem_j3Model_coord c)
      rw [hsum]
      rcases hcov m with rfl | rfl | rfl <;>
        simp [hc, ha, hb, hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb] <;> lam_ring
    · -- `+-`: a pattern line centred at `b`
      refine patternVec_smul_mem_j3Model (k := 1 + μ) hμ1
        (y := fun m => if b = m then 1 else if a = m then μ / 2 else -(μ / 2)) (fun m => ?_)
        (mem_j3Model_pattern ⟨b, by simp, fun m hm => ?_⟩)
      · rw [hsum]
        rcases hcov m with rfl | rfl | rfl <;>
          simp [hc, ha, hb, hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb] <;>
          lam_ring
      · simp only [Ne.symm hm, ite_false]; split_ifs <;> simp
    · -- `-+`: a pattern line centred at `a`
      refine patternVec_smul_mem_j3Model (k := 1 + μ) hμ1
        (y := fun m => if a = m then 1 else if b = m then μ / 2 else -(μ / 2)) (fun m => ?_)
        (mem_j3Model_pattern ⟨a, by simp, fun m hm => ?_⟩)
      · rw [hsum]
        rcases hcov m with rfl | rfl | rfl <;>
          simp [hc, ha, hb, hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb] <;>
          lam_ring
      · simp only [Ne.symm hm, ite_false]; split_ifs <;> simp
    · -- `--`: the line of `g a + g b`
      refine patternVec_smul_mem_j3Model (k := μ) hμ0 (fun m => ?_)
        (mem_j3Model_d hab (ζ := -1) (by norm_num))
      rw [hsum]
      rcases hcov m with rfl | rfl | rfl <;>
        simp [hc, ha, hb, hab, hca, hcb, Ne.symm hab, Ne.symm hca, Ne.symm hcb] <;>
        lam_ring

omit [FiniteDimensional ℂ V] in
/-- `T_μ̄ (T_μ g) = 2 g`. -/
theorem j3Swap_j3Swap (g : Fin 3 → V) :
    j3Swap (-1 - μ) (j3Swap μ g) = fun i => (2 : ℂ) • g i := by
  have hsq := hL.sq
  ext i
  have e : (2 : ℂ) • g i = patternVec g fun m => if i = m then 2 else 0 := by simp [patternVec]
  rw [e]
  change patternVec (fun j => patternVec g fun m => if j = m then 1 else μ / 2) _ = _
  rw [patternVec_patternVec]
  congr 1; ext m
  fin_cases i <;> fin_cases m <;> simp [Fin.sum_univ_three] <;> lam_ring

omit [FiniteDimensional ℂ V] hL in
theorem j3Model_smul (g : Fin 3 → V) {c : ℂ} (hc : c ≠ 0) :
    j3Model (fun i => c • g i) μ = j3Model g μ := by
  have hu := IsUnit.mk0 c hc
  have hd : ∀ x : V, ℂ ∙ (c • x) = ℂ ∙ x := fun x => Submodule.span_singleton_smul_eq hu x
  have hp : ∀ ζ, patternVec (fun i => c • g i) ζ = c • patternVec g ζ := fun ζ => by
    simp only [patternVec, Finset.smul_sum, smul_smul, mul_comm]
  ext ℓ; constructor
  · rintro ((⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩) | ⟨ζ, hζ, rfl⟩)
    · rw [smul_comm, ← smul_sub, hd]; exact Or.inl (Or.inl ⟨h, j, hhj, ζ, hζ, rfl⟩)
    · dsimp only; rw [hd]; exact Or.inl (Or.inr ⟨i, rfl⟩)
    · rw [hp, hd]; exact Or.inr ⟨ζ, hζ, rfl⟩
  · rintro ((⟨h, j, hhj, ζ, hζ, rfl⟩ | ⟨i, rfl⟩) | ⟨ζ, hζ, rfl⟩)
    · refine Or.inl (Or.inl ⟨h, j, hhj, ζ, hζ, ?_⟩)
      rw [smul_comm, ← smul_sub, hd]
    · exact Or.inl (Or.inr ⟨i, by dsimp only; rw [hd]⟩)
    · exact Or.inr ⟨ζ, hζ, by rw [hp, hd]⟩

omit [FiniteDimensional ℂ V] in
/-- **The two models of `J₃^{(4)}` coincide**: `J₃^{(4)}(g, μ) = J₃^{(4)}(T_μ g, μ̄)`
[LT, §7.6.2]. -/
theorem j3Model_j3Swap (g : Fin 3 → V) : j3Model (j3Swap μ g) (-1 - μ) = j3Model g μ := by
  refine le_antisymm (j3Model_j3Swap_subset hL g) ?_
  have hL' : IsLamRoot (-1 - μ) :=
    ⟨by linear_combination hL.sq, by rw [map_sub, hL.conj]; simp,
      Subring.sub_mem _ (Subring.neg_mem _ (Subring.one_mem _)) hL.mem⟩
  have := j3Model_j3Swap_subset hL' (j3Swap μ g)
  rw [j3Swap_j3Swap hL, show -1 - (-1 - μ) = μ by ring, j3Model_smul g two_ne_zero] at this
  exact this

omit [FiniteDimensional ℂ V] in
theorem orthonormal_j3Swap {g : Fin 3 → V} (hg : Orthonormal ℂ g) :
    Orthonormal ℂ fun i => ((√2)⁻¹ : ℂ) • j3Swap μ g i := by
  have hsq := hL.sq
  have hc := hL.conj
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  have hgg := orthonormal_iff_ite.mp hg
  simp only [inner_smul_left, inner_smul_right, j3Swap, patternVec, Fin.sum_univ_three, map_inv₀,
    Complex.conj_ofReal]
  have hc2 : starRingEnd ℂ (μ / 2) = (-1 - μ) / 2 := by rw [map_div₀, hc, map_ofNat]
  have key : ∀ x : ℂ, (((√2 : ℝ) : ℂ))⁻¹ * ((((√2 : ℝ) : ℂ))⁻¹ * x) = x / 2 := fun x => by
    rw [← mul_assoc, ← mul_inv, h2]; ring
  fin_cases i <;> fin_cases j <;>
    simp [hc2, key, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hgg,
      -inner_self_eq_norm_sq_to_K, -Complex.ofReal_ofNat] <;> lam_ring

include hL in
/-- In the frame `T_μ(g) / √2`, `J₃^{(4)}(g, μ)` is the model with `μ̄`. -/
theorem exists_j3_frame {g : Fin 3 → V} (hg : Orthonormal ℂ g)
    (hspan : Submodule.span ℂ (Set.range g) = ⊤) :
    ∃ h : Fin 3 → V, Orthonormal ℂ h ∧ Submodule.span ℂ (Set.range h) = ⊤ ∧
      j3Model g μ = j3Model h (-1 - μ) := by
  have h3 : finrank ℂ V = 3 := by
    exact finrank_of_frame hg hspan
  have ho := orthonormal_j3Swap hL hg
  refine ⟨_, ho, ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [h3]), ?_⟩
  rw [j3Model_smul _ (inv_ne_zero (by simp)), j3Model_j3Swap hL]

end J3Swap

section PrimGroups

/-! ### The groups of one type -/

variable {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem three_le_finrank_of_isPrimGroup {t : PrimType} (hG : IsPrimGroup G t)
    (hA : t = .A → 4 ≤ finrank ℂ V) : 3 ≤ finrank ℂ V := by
  have hd := (realizes_of_isPrimGroup hG).dim
  cases t
  case A => exact le_trans (by norm_num) (hA rfl)
  all_goals (have := hd _ rfl; omega)

omit [FiniteDimensional ℂ V] in
theorem span_image_eq_top (U : V ≃ₗᵢ[ℂ] V) {S : Set V} (h : Submodule.span ℂ S = ⊤) :
    Submodule.span ℂ (U '' S) = ⊤ := by
  have := Submodule.span_image (R := ℂ) (s := S) U.toLinearEquiv.toLinearMap
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at this
  rw [this, h, Submodule.map_top, LinearMap.range_eq_top]
  exact U.surjective

omit [FiniteDimensional ℂ V] in
theorem span_range_map {ι : Type*} (U : V ≃ₗᵢ[ℂ] V) {f : ι → V}
    (h : Submodule.span ℂ (Set.range f) = ⊤) :
    Submodule.span ℂ (Set.range fun i => U (f i)) = ⊤ := by
  rw [Set.range_comp' U f]; exact span_image_eq_top U h

omit [FiniteDimensional ℂ V] in
theorem span_range_union_map {ι : Type*} (U : V ≃ₗᵢ[ℂ] V) {f : ι → V} {w : V}
    (h : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    Submodule.span ℂ (Set.range (fun i => U (f i)) ∪ {U w}) = ⊤ := by
  have := span_image_eq_top U h
  rwa [Set.image_union, Set.image_singleton, ← Set.range_comp'] at this

omit [FiniteDimensional ℂ V] in
theorem IsStarFrame.map (U : V ≃ₗᵢ[ℂ] V) {e0 e1 : V} (h : IsStarFrame e0 e1) :
    IsStarFrame (U e0) (U e1) :=
  ⟨by rw [LinearIsometryEquiv.inner_map_map]; exact h.e00,
    by rw [LinearIsometryEquiv.inner_map_map]; exact h.e11,
    by rw [LinearIsometryEquiv.inner_map_map]; exact h.e01⟩

omit [FiniteDimensional ℂ V] in
theorem IsStarDir.map (U : V ≃ₗᵢ[ℂ] V) {e0 e1 u : V} (h : IsStarDir e0 e1 u) :
    IsStarDir (U e0) (U e1) (U u) :=
  ⟨by rw [LinearIsometryEquiv.inner_map_map]; exact h.uu,
    by rw [LinearIsometryEquiv.inner_map_map]; exact h.e0u,
    by rw [LinearIsometryEquiv.inner_map_map]; exact h.e1u⟩

/-- **Conjugates of a group of type `t` are of type `t`.** -/
theorem isPrimGroup_map_conj {t : PrimType} (hG : IsPrimGroup G t) (U : V ≃ₗᵢ[ℂ] V) :
    IsPrimGroup (G.map (MulAut.conj U).toMonoidHom) t := by
  have im := fun (a b : V) => LinearIsometryEquiv.inner_map_map U a b
  cases t
  · obtain ⟨n, hn, b, hb, hspan, rfl⟩ := hG
    refine ⟨n, hn, fun i => U (b i), fun i j => by rw [im]; exact hb i j, span_range_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dLines]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, U w, fun i => by rw [im]; exact hfw i,
      by rw [im]; exact hw, span_range_union_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, U w, fun i => by rw [im]; exact hfw i,
      by rw [im]; exact hw, span_range_union_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines, map_zero]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, U w, fun i => by rw [im]; exact hfw i,
      by rw [im]; exact hw, span_range_union_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dOmegaLines]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_dOmegaLines, map_zero]⟩
  · obtain ⟨g, hg, hspan, μ, hμ, rfl⟩ := hG
    exact ⟨fun i => U (g i), hg.comp_linearIsometryEquiv U, span_range_map U hspan, μ, hμ,
      by rw [map_conj_lineReflectionGroup, mapLines_j3Model]⟩
  · obtain ⟨g, hg, hspan, rfl⟩ := hG
    exact ⟨fun i => U (g i), hg.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_lineReflectionGroup, mapLines_f4Model]⟩
  · obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
    exact ⟨fun i => U (g i), hg.comp_linearIsometryEquiv U, span_range_map U hspan, c, hc,
      by rw [map_conj_lineReflectionGroup, mapLines_n4Model]⟩
  · obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
    exact ⟨fun i => U (g i), hg.comp_linearIsometryEquiv U, span_range_map U hspan, ε, hε,
      by rw [map_conj_lineReflectionGroup, mapLines_o4Model]⟩
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    exact ⟨h3, _, _, _, hst.map U, hu.map U,
      by rw [map_conj_lineReflectionGroup, mapLines_h3Lines]⟩
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    exact ⟨h3, _, _, _, hst.map U, hu.map U,
      by rw [map_conj_lineReflectionGroup, mapLines_j3Lines]⟩
  · obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
    exact ⟨h4, _, _, _, _, hst.map U, h0.map U, h2.map U, by rw [im]; exact hκ,
      by rw [map_conj_lineReflectionGroup, mapLines_h4Lines]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_reflGroup, mapLines_l3Lines, mapLines, Set.image_empty]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_reflGroup, mapLines_l3Lines, mapLines_dLines]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, span_range_map U hspan,
      by rw [map_conj_reflGroup, mapLines_l4Lines, mapLines, Set.image_empty]⟩

/-- Two orthonormal families spanning `V` differ by a unitary map. -/
theorem exists_unitary_of_orthonormal {n : ℕ} {f f' : Fin n → V} (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (f i) = f' i :=
  exists_unitary_of_gram hf.linearIndependent
    (by rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent,
      Fintype.card_fin])
    (fun i j => by rw [orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf'])

/-- Two frames `(f, w)` with `f` orthonormal, `w ⊥ f`, `w ≠ 0` and the same norm of `w`, spanning
`V`, differ by a unitary map. -/
theorem exists_unitary_of_frame_add {n : ℕ} {f f' : Fin n → V} (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') {w w' : V} (hfw : ∀ i, inner ℂ (f i) w = 0)
    (hfw' : ∀ i, inner ℂ (f' i) w' = 0) (hww : inner ℂ w' w' = inner ℂ w w) (hw : w ≠ 0)
    (hspan : Submodule.span ℂ (Set.range f ∪ {w}) = ⊤) :
    ∃ U : V ≃ₗᵢ[ℂ] V, (∀ i, U (f i) = f' i) ∧ U w = w' := by
  have hwf : ∀ i, inner ℂ w (f i) = 0 := fun i => by rw [← inner_conj_symm, hfw i, map_zero]
  have hwf' : ∀ i, inner ℂ w' (f' i) = 0 := fun i => by rw [← inner_conj_symm, hfw' i, map_zero]
  have hli : LinearIndependent ℂ (Fin.cons w f : Fin (n + 1) → V) := by
    refine linearIndependent_finCons.mpr ⟨hf.linearIndependent, fun hmem => hw ?_⟩
    have hle : Submodule.span ℂ (Set.range f) ≤ (ℂ ∙ w)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (hwf i)
    have := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hmem)
    exact inner_self_eq_zero.mp this
  obtain ⟨U, hU⟩ := exists_unitary_of_gram (x := Fin.cons w f) (y := Fin.cons w' f') hli
    (finrank_frame_add hf hfw hw hspan).symm (fun i j => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [hww, hfw, hfw', hwf, hwf', orthonormal_iff_ite.mp hf, orthonormal_iff_ite.mp hf',
          -inner_self_eq_norm_sq_to_K])
  exact ⟨U, fun i => by simpa using hU i.succ, by simpa using hU 0⟩

theorem isLamRoot_of {μ : ℂ} (hμ : μ = lam ∨ μ = starRingEnd ℂ lam) : IsLamRoot μ := by
  rcases hμ with rfl | rfl; exacts [isLamRoot_lam, isLamRoot_conj_lam]

/-- **Two groups of the same type are conjugate.** -/
theorem exists_conj_of_isPrimGroup {t : PrimType} (hG : IsPrimGroup G t)
    (hG' : IsPrimGroup G' t) : ∃ U : V ≃ₗᵢ[ℂ] V, G.map (MulAut.conj U).toMonoidHom = G' := by
  have im := fun (U : V ≃ₗᵢ[ℂ] V) (a b : V) => LinearIsometryEquiv.inner_map_map U a b
  cases t
  · obtain ⟨n, hn, b, hb, hspan, rfl⟩ := hG
    obtain ⟨n', hn', b', hb', hspan', rfl⟩ := hG'
    obtain rfl : n = n' := (finrank_of_simplex hb hspan).symm.trans (finrank_of_simplex hb' hspan')
    obtain ⟨U, hU⟩ := exists_unitary_of_gram (x := fun i : Fin n => b i.castSucc)
      (y := fun i : Fin n => b' i.castSucc) hb.linearIndependent_castSucc
      (finrank_of_simplex hb hspan).symm (fun i j => by rw [hb, hb'])
    have hlast : ∀ {c : Fin (n + 1) → V}, IsSimplex c → c (Fin.last n) = -∑ i : Fin n, c i.castSucc :=
      fun hc => by
        have := hc.sum_eq_zero
        rw [Fin.sum_univ_castSucc] at this
        exact eq_neg_of_add_eq_zero_right this
    have hUb : (fun k => U (b k)) = b' := by
      ext k
      refine Fin.lastCases ?_ (fun i => hU i) k
      rw [hlast hb, hlast hb', map_neg, map_sum]
      simp only [hU]
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dLines, hUb]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    obtain ⟨f', hf', w', hfw', hw', -, rfl⟩ := hG'
    obtain ⟨U, hU, hUw⟩ := exists_unitary_of_frame_add hf hf' hfw hfw' (hw'.trans hw.symm)
      (fun h => by rw [h, inner_zero_left] at hw; norm_num at hw) hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines, hUw]; simp only [hU]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    obtain ⟨f', hf', w', hfw', hw', -, rfl⟩ := hG'
    obtain ⟨U, hU, hUw⟩ := exists_unitary_of_frame_add hf hf' hfw hfw' (hw'.trans hw.symm)
      (fun h => by rw [h, inner_zero_left] at hw; norm_num at hw) hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines, hUw]; simp only [hU]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    obtain ⟨f', hf', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dPlusLines, map_zero]; simp only [hU]⟩
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    obtain ⟨f', hf', w', hfw', hw', -, rfl⟩ := hG'
    obtain ⟨U, hU, hUw⟩ := exists_unitary_of_frame_add hf hf' hfw hfw' (hw'.trans hw.symm)
      (fun h => by rw [h, inner_zero_left] at hw; norm_num at hw) hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dOmegaLines, hUw]; simp only [hU]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    obtain ⟨f', hf', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_dOmegaLines, map_zero]; simp only [hU]⟩
  · obtain ⟨g, hg, hspan, μ, hμ, rfl⟩ := hG
    obtain ⟨g', hg', hspan', μ', hμ', rfl⟩ := hG'
    -- Bring the second model to the parameter `μ`.
    obtain ⟨h, hh, -, hmodel⟩ : ∃ h : Fin 3 → V, Orthonormal ℂ h ∧
        Submodule.span ℂ (Set.range h) = ⊤ ∧ j3Model g' μ' = j3Model h μ := by
      by_cases e : μ' = μ
      · exact ⟨g', hg', hspan', by rw [e]⟩
      · obtain ⟨h, hh, hs, hm⟩ := exists_j3_frame (isLamRoot_of hμ') hg' hspan'
        refine ⟨h, hh, hs, hm.trans ?_⟩
        have hc := isLamRoot_lam.conj
        congr 1
        rcases hμ with rfl | rfl <;> rcases hμ' with rfl | rfl
        · exact absurd rfl e
        · linear_combination -hc
        · linear_combination -hc
        · exact absurd rfl e
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hg hh hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_j3Model, hmodel]; simp only [hU]⟩
  · obtain ⟨g, hg, hspan, rfl⟩ := hG
    obtain ⟨g', hg', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hg hg' hspan
    exact ⟨U, by rw [map_conj_lineReflectionGroup, mapLines_f4Model]; simp only [hU]⟩
  · obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
    obtain ⟨g', hg', hspan', c', hc', rfl⟩ := hG'
    obtain ⟨f, hf, hfs, hm⟩ := exists_n4_frame hg hspan hc
    obtain ⟨f', hf', -, hm'⟩ := exists_n4_frame hg' hspan' hc'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hfs
    exact ⟨U, by rw [hm, hm', map_conj_lineReflectionGroup, mapLines_n4Model]; simp only [hU]⟩
  · obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
    obtain ⟨g', hg', hspan', ε', hε', rfl⟩ := hG'
    obtain ⟨f, hf, hfs, hm⟩ := exists_o4_frame hg hspan hε
    obtain ⟨f', hf', -, hm'⟩ := exists_o4_frame hg' hspan' hε'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hfs
    refine ⟨U, ?_⟩
    rw [hm, hm', ← o4Model_eq_latticeLines hf, ← o4Model_eq_latticeLines hf',
      map_conj_lineReflectionGroup, mapLines_o4Model]
    simp only [hU]
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    obtain ⟨-, e0', e1', u', hst', hu', rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal (h3_basis_orthonormal hst hu)
      (h3_basis_orthonormal hst' hu')
      ((h3_basis_orthonormal hst hu).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, h3]))
    refine ⟨U, ?_⟩
    rw [map_conj_lineReflectionGroup, mapLines_h3Lines, show U e0 = e0' from hU 0,
      show U e1 = e1' from hU 1, show U u = u' from hU 2]
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    obtain ⟨-, e0', e1', u', hst', hu', rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal (h3_basis_orthonormal hst hu)
      (h3_basis_orthonormal hst' hu')
      ((h3_basis_orthonormal hst hu).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, h3]))
    refine ⟨U, ?_⟩
    rw [map_conj_lineReflectionGroup, mapLines_j3Lines, show U e0 = e0' from hU 0,
      show U e1 = e1' from hU 1, show U u = u' from hU 2]
  · obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
    obtain ⟨-, e0', e1', p0', p2', hst', h0', h2', hκ', rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_gram (x := ![e0, e1, p0, p2]) (y := ![e0', e1', p0', p2'])
      (h4_params_linearIndependent hst h0 h2 hκ) h4.symm (fun i j => by
        rw [h4_gram hst h0 h2 hκ, h4_gram hst' h0' h2' hκ'])
    refine ⟨U, ?_⟩
    rw [map_conj_lineReflectionGroup, mapLines_h4Lines, show U e0 = e0' from hU 0,
      show U e1 = e1' from hU 1, show U p0 = p0' from hU 2, show U p2 = p2' from hU 3]
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    obtain ⟨f', hf', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hspan
    refine ⟨U, ?_⟩
    rw [map_conj_reflGroup, mapLines_l3Lines, mapLines, Set.image_empty]
    simp only [hU]
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    obtain ⟨f', hf', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hspan
    exact ⟨U, by rw [map_conj_reflGroup, mapLines_l3Lines, mapLines_dLines]; simp only [hU]⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    obtain ⟨f', hf', -, rfl⟩ := hG'
    obtain ⟨U, hU⟩ := exists_unitary_of_orthonormal hf hf' hspan
    refine ⟨U, ?_⟩
    rw [map_conj_reflGroup, mapLines_l4Lines, mapLines, Set.image_empty]
    simp only [hU]

/-- `W(L)` for a finite indecomposable `k`-system spanning `V` is an irreducible finite unitary
reflection group. -/
theorem spec_of_isKSystem [Nontrivial V] {L : Set (Submodule ℂ V)} {k : ℕ} (hfin : L.Finite)
    (hK : IsKSystem k L) (hind : ¬ IsDecomposable L) (hspan : sSup L = ⊤) :
    IsUnitaryReflectionGroup (lineReflectionGroup L) ∧
      IsIrreducible (linMaps (lineReflectionGroup L : Set (V ≃ₗᵢ[ℂ] V))) :=
  let h := lineReflectionGroup_spec hfin hK.1 hK.2.1 hind hspan
  ⟨h.1, h.2.1⟩

/-- `W(L)` for a finite indecomposable star-closed line system of a lattice frame model. -/
theorem spec_of_isFrameModel [Nontrivial V] {n k : ℕ} {O : Subring ℂ} {Λ : Set V} {f : Fin n → V}
    {w : V} {α : ℂ} (hM : IsFrameModel O Λ f w k α) :
    IsUnitaryReflectionGroup (lineReflectionGroup (latticeLines Λ)) ∧
      IsIrreducible (linMaps (lineReflectionGroup (latticeLines Λ) : Set (V ≃ₗᵢ[ℂ] V))) :=
  let h := lineReflectionGroup_spec hM.finite isLineSystem_latticeLines
    (isStarClosed_latticeLines hM.integral) hM.not_isDecomposable hM.sSup_eq_top
  ⟨h.1, h.2.1⟩

/-- **The groups of each type are irreducible finite unitary reflection groups.** -/
theorem isPrimGroup_spec {t : PrimType} (hG : IsPrimGroup G t) (hA : t = .A → 4 ≤ finrank ℂ V) :
    IsUnitaryReflectionGroup G ∧ IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos
    (lt_of_lt_of_le (by norm_num) (three_le_finrank_of_isPrimGroup hG hA))
  cases t
  · obtain ⟨n, hn, b, hb, hspan, rfl⟩ := hG
    exact spec_of_isKSystem (finite_aLines (b := b)) (isKSystem_aLines hb hn)
      (not_isDecomposable_aLines hb (by omega)) (sSup_aLines hb hspan)
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact spec_of_isFrameModel (isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num)
      (by norm_num) (by norm_num) hspan)
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact spec_of_isFrameModel (isFrameModel_dPlusLattice hf hfw (by rw [hw]; push_cast; norm_num)
      (by norm_num) (by norm_num) hspan)
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact spec_of_isFrameModel (isFrameModel_dPlusLattice hf (fun _ => inner_zero_right _)
      (by simp) (by norm_num) (by norm_num)
      (by rw [Set.union_singleton, Submodule.span_insert_zero, hspan]))
  · obtain ⟨f, hf, w, hfw, hw, hspan, rfl⟩ := hG
    exact spec_of_isFrameModel (isFrameModel_dOmegaLattice hf hfw
      (by rw [hw]; push_cast; norm_num) (by norm_num) (by norm_num) hspan)
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact spec_of_isFrameModel (isFrameModel_dOmegaLattice hf (fun _ => inner_zero_right _)
      (by simp) (by norm_num) (by norm_num)
      (by rw [Set.union_singleton, Submodule.span_insert_zero, hspan]))
  · obtain ⟨g, hg, hspan, μ, hμ, rfl⟩ := hG
    have hL := isLamRoot_of hμ
    rw [j3Model_eq_latticeLines hL hg]
    exact spec_of_isKSystem (finite_j3 hL hg) (isKSystem_j3Lines hL hg) (not_isDecomposable_j3 hL hg)
      (sSup_j3 hL hg hspan)
  · obtain ⟨g, hg, hspan, rfl⟩ := hG
    let h := lineReflectionGroup_spec (finite_f4Model hg) (isLineSystem_f4Model hg)
      (isStarClosed_f4Model hg) (not_isDecomposable_f4Model hg) (sSup_f4Model hg hspan)
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨g, hg, hspan, c, hc, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_n4_frame hg hspan hc
    rw [hmodel]
    exact spec_of_isKSystem (finite_n4Model hf') (isKSystem_n4Model hf')
      (not_isDecomposable_n4Model hf') (sSup_n4Model hf' hspan')
  · obtain ⟨g, hg, hspan, ε, hε, rfl⟩ := hG
    obtain ⟨f', hf', hspan', hmodel⟩ := exists_o4_frame hg hspan hε
    rw [hmodel]
    exact spec_of_isKSystem (finite_o4 hf') (isKSystem_o4Lines hf') (not_isDecomposable_o4 hf')
      (sSup_o4 hf' hspan')
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    have hspan := (h3_basis_orthonormal hst hu).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, h3])
    let h := lineReflectionGroup_spec (finite_h3Lines hst hu) (isLineSystem_h3Lines hst hu)
      (isStarClosed_h3Lines hst hu h3) (not_isDecomposable_h3Lines hst hu)
      (sSup_h3Lines hst hu hspan)
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
    obtain ⟨hfin, hK, hind, hspan, -⟩ := spec_j3Lines h3 hst hu
    exact spec_of_isKSystem hfin hK hind hspan
  · obtain ⟨h4, e0, e1, p0, p2, hst, h0, h2, hκ, rfl⟩ := hG
    obtain ⟨hfin, hsys, hstar, hind, hspan, -⟩ := spec_h4Lines h4 hst h0 h2 hκ
    let h := lineReflectionGroup_spec hfin hsys hstar hind hspan
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨(spec_l3 hf hspan).1, (spec_l3 hf hspan).2.1⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨(spec_m3 hf hspan).1, (spec_m3 hf hspan).2.1⟩
  · obtain ⟨f, hf, hspan, rfl⟩ := hG
    exact ⟨(spec_l4 hf hspan).1, (spec_l4 hf hspan).2.1⟩

end PrimGroups

end ComplexReflectionGroup
