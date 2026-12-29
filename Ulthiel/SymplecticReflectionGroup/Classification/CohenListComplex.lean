/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenListPairs

/-!
# The monomial groups with cyclic `K`

For a frame `e` the span `W` of `e` is a Lagrangian subspace, and the monomial group
`G_n(C_m, C_{m/p})` leaves `W` invariant and restricts to the imprimitive unitary reflection
group `G(m, p, n)` on `W`. So `G_n(C_m, C_{m/p})` is the scalar extension of `G(m, p, n)`.

This is a statement of [Coh80, Notation 2.8], which misprints `G_n(C_{mr}, C_m)` as `G(m, r, n)`
instead of `G(mr, r, n)`. It places the complex monomial groups in the list (`CohenList`). The
arguments are our own.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion ComplexReflectionGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### The character of `C_m` -/

/-- The complex number representing an element of `C_m`. -/
noncomputable def cval {m : ℕ} (x : cyclicQ m) : ℂ := Classical.choose x.2

theorem cval_spec {m : ℕ} (x : cyclicQ m) : cval x ^ m = 1 ∧ ((x : ℍˣ) : ℍ) = cval x :=
  Classical.choose_spec x.2

theorem cval_eq {m : ℕ} (x : cyclicQ m) {c : ℂ} (h : ((x : ℍˣ) : ℍ) = c) : cval x = c :=
  coeComplex_inj ((cval_spec x).2.symm.trans h)

theorem cval_ne_zero {m : ℕ} (x : cyclicQ m) : cval x ≠ 0 := by
  intro h
  have := (cval_spec x).2
  rw [h] at this
  exact (x : ℍˣ).ne_zero (by rw [this]; simp)

/-- The character `C_m → ℂˣ`. -/
noncomputable def cchar (m : ℕ) : cyclicQ m →* ℂˣ where
  toFun x := Units.mk0 (cval x) (cval_ne_zero x)
  map_one' := Units.ext (cval_eq 1 (by simp))
  map_mul' x y := Units.ext (by
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
    refine cval_eq _ ?_
    rw [Subgroup.coe_mul, Units.val_mul, (cval_spec x).2, (cval_spec y).2, coeComplex_mul])

theorem cyclicQ_commutator_le (m : ℕ) (H : Subgroup ℍˣ) : ⁅cyclicQ m, cyclicQ m⁆ ≤ H := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def, QGroup.comm_cyclicQ m x hx y hy,
    show y * x * x⁻¹ * y⁻¹ = 1 by group]
  exact one_mem _

theorem mem_cyclicQ_iff_cval {m k : ℕ} (x : cyclicQ m) :
    (x : ℍˣ) ∈ cyclicQ k ↔ cval x ^ k = 1 := by
  constructor
  · rintro ⟨c, hc, hx⟩
    rw [cval_eq x hx]; exact hc
  · intro h
    exact ⟨cval x, h, (cval_spec x).2⟩

/-- The product condition of `G_n(C_m, C_k)` in terms of complex numbers. -/
theorem prod_mem_abelImage_iff {m k n : ℕ} (d : Fin n → cyclicQ m) :
    (∏ i, (Group.Abelianization.of (d i) : Group.Abelianization (cyclicQ m))) ∈
      abelImage (cyclicQ m) (cyclicQ k) ↔ (∏ i, cval (d i)) ^ k = 1 := by
  obtain ⟨x, hx'⟩ : ∃ x, Group.Abelianization.of x =
      (∏ i, (Group.Abelianization.of (d i) : Group.Abelianization (cyclicQ m))) :=
    QuotientGroup.mk_surjective _
  have hval : cval x = ∏ i, cval (d i) := by
    have := congrArg (fun a => ((Group.Abelianization.lift (cchar m) a : ℂˣ) : ℂ)) hx'
    simpa [Group.Abelianization.lift_apply_of, map_prod, cchar] using this
  rw [← hx', of_mem_abelImage_iff (cyclicQ_commutator_le m _), mem_cyclicQ_iff_cval, hval]

/-! ### The Lagrangian subspace spanned by a frame -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {n : ℕ} {e : Fin n → V}

theorem _root_.QuaternionicStructure.IsFrame.orthonormal_left (he : J.IsFrame e) :
    Orthonormal ℂ e :=
  he.orthonormal.comp Sum.inl Sum.inl_injective

theorem _root_.QuaternionicStructure.IsFrame.inner_map_mem (he : J.IsFrame e) (i : Fin n) {x : V}
    (hx : x ∈ span ℂ (Set.range e)) : ⟪e i, J x⟫_ℂ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← inner_conj_symm, he.inner_map, map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [J.map_add, inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [J.map_smul, inner_smul_right, hx, mul_zero]

theorem _root_.QuaternionicStructure.IsFrame.finrank_span (he : J.IsFrame e) :
    finrank ℂ (span ℂ (Set.range e)) = n := by
  rw [finrank_span_eq_card he.orthonormal_left.linearIndependent, Fintype.card_fin]

variable [FiniteDimensional ℂ V]

/-- **The span of a frame is Lagrangian.** -/
theorem _root_.QuaternionicStructure.IsFrame.isLagrangian (he : J.IsFrame e) :
    IsLagrangian J (span ℂ (Set.range e)) := by
  have hV : finrank ℂ V = 2 * n := by
    rw [Module.finrank_eq_card_basis he.basis.toBasis]; simp; ring
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_orthogonal']
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      rw [← inner_conj_symm, he.inner_map_mem i hx, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  · have h1 := Submodule.finrank_add_finrank_orthogonal (span ℂ (Set.range e))
    rw [J.finrank_mapSubmodule, he.finrank_span]
    rw [he.finrank_span] at h1
    omega

omit [FiniteDimensional ℂ V] in
/-- The frame `e` as an orthonormal basis of its span. -/
noncomputable def _root_.QuaternionicStructure.IsFrame.spanBasis (he : J.IsFrame e) :
    OrthonormalBasis (Fin n) ℂ (span ℂ (Set.range e)) :=
  have hv : Orthonormal ℂ (fun i => (⟨e i, subset_span ⟨i, rfl⟩⟩ : span ℂ (Set.range e))) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp he.orthonormal_left i j
  OrthonormalBasis.mk hv (by
    rw [top_le_iff]
    apply Submodule.map_injective_of_injective (span ℂ (Set.range e)).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl)

omit [FiniteDimensional ℂ V] in
theorem _root_.QuaternionicStructure.IsFrame.coe_spanBasis (he : J.IsFrame e) (i : Fin n) :
    (he.spanBasis i : V) = e i := by
  simp [QuaternionicStructure.IsFrame.spanBasis]

omit [FiniteDimensional ℂ V] in
/-- The monomial group `G_n(C_m, C_k)` leaves the span of the frame invariant. -/
theorem monomialGroup_cyclic_invariant (m k : ℕ) :
    ∀ g ∈ monomialGroup J e (cyclicQ m) (cyclicQ k),
      (span ℂ (Set.range e)).map (linMap g) ≤ span ℂ (Set.range e) := by
  rintro g ⟨-, π, d, -, hd⟩
  rw [Submodule.map_span_le]
  rintro _ ⟨i, rfl⟩
  change g (e i) ∈ _
  rw [hd i, (cval_spec (d i)).2, J.coe_qsmul]
  exact Submodule.smul_mem _ _ (subset_span ⟨π i, rfl⟩)

/-- **`G_n(C_m, C_{m/p})` restricts to `G(m, p, n)`** on the span of the frame. -/
theorem restrictGroup_monomialGroup_cyclic (he : J.IsFrame e) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    restrictGroup (monomialGroup J e (cyclicQ m) (cyclicQ (m / p))) (span ℂ (Set.range e)) =
      ComplexReflectionGroup.monomialGroup he.spanBasis m p := by
  have hinv := monomialGroup_cyclic_invariant (J := J) (e := e) m (m / p)
  have hW := he.isLagrangian
  ext h
  rw [mem_restrictGroup_iff hinv]
  constructor
  · rintro ⟨g, ⟨-, π, d, hprod, hd⟩, hgh⟩
    refine ⟨π, fun i => cval (d i), fun i => (cval_spec _).1, (prod_mem_abelImage_iff d).mp hprod,
      fun i => Subtype.ext ?_⟩
    rw [hgh, he.coe_spanBasis, hd i, (cval_spec (d i)).2, J.coe_qsmul, Submodule.coe_smul,
      he.coe_spanBasis]
  · rintro ⟨σ, θ, hθ, hprod, hu⟩
    have hθ0 : ∀ i, ((θ i : ℂ) : ℍ) ≠ 0 := fun i h0 => by
      have : θ i = 0 := coeComplex_inj (by rw [h0]; simp)
      have := hθ i
      rw [‹θ i = 0›, zero_pow hm.ne'] at this
      exact zero_ne_one this
    let d : Fin n → cyclicQ m := fun i => ⟨Units.mk0 _ (hθ0 i), θ i, hθ i, rfl⟩
    have hd : ∀ i, cval (d i) = θ i := fun i => cval_eq _ rfl
    refine ⟨extend hW hW h, ⟨extend_map_J hW hW h, σ, d, ?_, fun i => ?_⟩, fun x => ?_⟩
    · rw [prod_mem_abelImage_iff]
      simpa [hd] using hprod
    · rw [extend_apply_of_mem hW hW h (subset_span ⟨i, rfl⟩)]
      have := congrArg Subtype.val (hu i)
      simp only [he.coe_spanBasis, Submodule.coe_smul] at this
      rw [show (⟨e i, subset_span ⟨i, rfl⟩⟩ : span ℂ (Set.range e)) = he.spanBasis i from
        Subtype.ext (he.coe_spanBasis i).symm, this]
      change _ = J.qsmul ((θ i : ℂ) : ℍ) (e (σ i))
      rw [J.coe_qsmul]
    · rw [extend_apply_of_mem hW hW h x.2]

/-! ### Complex groups of a class -/

/-- **The scalar extension of a group of class `c` is a complex group of class `c`.** -/
theorem isCohenOf_extendGroup {W : Submodule ℂ V} (hW : IsLagrangian J W) {c : STClass}
    (hc : c.Valid) {H : Subgroup (W ≃ₗᵢ[ℂ] W)} (hH : IsOfClass H c) :
    IsCohenOf J (extendGroup hW H) (.complex c) := by
  obtain ⟨hrefl, hirr⟩ := isOfClass_spec hc hH
  obtain ⟨h1, h2, h3⟩ := isSymplecticReflectionGroup_extendGroup hW hrefl
  refine ⟨h1, isSymplecticallyIrreducible_extendGroup hW hrefl hirr, W, ⟨h2, hW⟩, ?_⟩
  rw [h3]; exact hH

/-- **`G_n(C_m, C_{m/p})` is the complex group `G(m, p, n)`** ([Coh80, Notation 2.8], corrected). -/
theorem isCohenOf_monomialGroup_cyclic (he : J.IsFrame e) {m p : ℕ} (hm : 0 < m)
    (hc : (STClass.monomial m p n).Valid) :
    IsCohenOf J (monomialGroup J e (cyclicQ m) (cyclicQ (m / p))) (.complex (.monomial m p n)) := by
  have hn : Nonempty (Fin n) := ⟨⟨0, by have := hc.2.2.1; omega⟩⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  have hG := isSymplecticReflectionGroup_monomialGroup (H := cyclicQ (m / p)) he
    (QPair.cyclicQ_le_of_dvd (Nat.div_dvd_of_dvd hc.2.1)) (cyclicQ_commutator_le m _)
  rw [← extendGroup_restrictGroup he.isLagrangian hG (monomialGroup_cyclic_invariant m (m / p)),
    restrictGroup_monomialGroup_cyclic he hm p]
  exact isCohenOf_extendGroup he.isLagrangian hc ⟨he.spanBasis, rfl⟩

/-- **`G_1(C_m, C_m)` is the complex group `G(m, 1, 1)`.** -/
theorem isCohenOf_monomialGroup_cyclic_one {e : Fin 1 → V} (he : J.IsFrame e) {m : ℕ}
    (hm : 0 < m) :
    IsCohenOf J (monomialGroup J e (cyclicQ m) (cyclicQ (m / 1))) (.complex (.cyclic m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Finite (cyclicQ m) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; omega)
  have hG := isSymplecticReflectionGroup_monomialGroup (H := cyclicQ (m / 1)) he
    (QPair.cyclicQ_le_of_dvd (Nat.div_dvd_of_dvd (one_dvd m))) (cyclicQ_commutator_le m _)
  rw [← extendGroup_restrictGroup he.isLagrangian hG (monomialGroup_cyclic_invariant m (m / 1)),
    restrictGroup_monomialGroup_cyclic he hm 1]
  exact isCohenOf_extendGroup he.isLagrangian (c := .cyclic m) hm ⟨he.spanBasis, rfl⟩

end SymplecticReflectionGroup
