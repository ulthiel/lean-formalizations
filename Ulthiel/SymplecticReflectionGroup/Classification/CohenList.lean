/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenListComplex
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenSoundness
public import Ulthiel.SymplecticReflectionGroup.Classification.StandardModel
public import Ulthiel.ComplexReflectionGroup.Classification.MatrixModels

/-!
# The compact list of the finite quaternionic reflection groups

The list `QRType` of the symplectically irreducible symplectic reflection groups, up to conjugacy:

1. the monomial groups `G_n(K, H)` for the pairs `(K, H)` of `QPair`; they contain the scalar
   extensions of the imprimitive unitary reflection groups `G(m, p, n)` (`K` cyclic) and the
   groups of rank one (`n = 1`, `H = K`);
2. Waldron's groups `G_m(a, b, r)` with `(a, b) ≠ (1, 1)`;
3. six groups `G(A)` of rank two;
4. Cohen's groups `E(H)`;
5. the scalar extensions of the primitive unitary reflection groups;
6. the thirteen groups primitive over `ℂ`.

Every type has a model on the standard space `ℂ²ⁿ` with the standard quaternionic structure. The
classification in this form is `SymplecticReflectionGroup.cohen_compact`, and the models are
described by `SymplecticReflectionGroup.QRType.model_spec`.

The list is Cohen's [Coh80] with the corrections found by Yamagishi [Yam18], Waldron
[Wal25, Wal26b], Taylor [Tay26] and in this formalization.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Yam18] R. Yamagishi, *On smoothness of minimal models of quotient singularities by finite
  subgroups of SL_n(C)*, Glasgow Math. J. 60 (2018), 603–634.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
* [Tay26] D. E. Taylor, *Systems of imprimitivity for rank two quaternionic reflection groups*,
  J. London Math. Soc. 114 (2026), e70751; arXiv:2510.22134.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion ComplexReflectionGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-! ### Groups of pairs -/

/-- The six groups of pairs of rank two which are not monomial: `(T, C₂, α)`, `(O, C₂, 1)`,
`(O, D₂, 1)`, `(I, C₁, α)`, `(I, C₂, 1)`, `(I, C₂, α)`. -/
noncomputable def sporadicPairs : Fin 6 → Subgroup (ℍˣ × ℍˣ) :=
  ![signedGraph o₀u, signedGraphK cohenO 1, dPairs, galPairs, signedGraphK cohenI 1, galPairsC2]

theorem isCohenRankTwoCanon_sporadicPairs (i : Fin 6) : IsCohenRankTwoCanon (sporadicPairs i) := by
  fin_cases i
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl))))))))))))

theorem swap_mem_sporadicPairs (i : Fin 6) :
    ∀ p ∈ sporadicPairs i, p.swap ∈ sporadicPairs i :=
  swap_mem_of_isCohenRankTwo (isCohenRankTwoCanon_sporadicPairs i).isCohenRankTwo

namespace QPair

theorem kh_normal {κ : QPair} (h : κ.Valid) : ∀ t ∈ κ.K, ∀ x ∈ κ.H, t * x * t⁻¹ ∈ κ.H :=
  normal_of_commutator_le (H_le_K h) (commutator_le_H h)

theorem kh_comm {κ : QPair} (h : κ.Valid) : ∀ x ∈ κ.K, ∀ y ∈ κ.K, x * y * x⁻¹ * y⁻¹ ∈ κ.H :=
  fun _ hx _ hy => commutator_le_H h (by
    rw [← commutatorElement_def]; exact Subgroup.commutator_mem_commutator hx hy)

open Classical in
/-- The pairs `(x, y) ∈ K × K` with `x y ∈ H`. -/
noncomputable def kh (κ : QPair) : Subgroup (ℍˣ × ℍˣ) :=
  if h : κ.Valid then khPairs κ.K κ.H (kh_normal h) (kh_comm h) else ⊥

theorem kh_eq {κ : QPair} (h : κ.Valid) : κ.kh = khPairs κ.K κ.H (kh_normal h) (kh_comm h) := by
  rw [kh, dite_eq_left_of_eq_true (eq_true h)]

/-- The group of pairs `A` with `G(A) = G_2(K, H)`, in the form of the list of rank two. -/
noncomputable def pairs : QPair → Subgroup (ℍˣ × ℍˣ)
  | dic m .cm => dicPairs m 1 1 2
  | dic m .c2m => dicPairs m 1 1 1
  | tet false => tD2Pairs
  | tet true => tTPairs
  | κ => κ.kh

/-- `K` is not cyclic. -/
def NonCyc : QPair → Prop
  | cyc _ _ => False
  | _ => True

theorem isCohenRankTwoCanon_pairs {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc) :
    IsCohenRankTwoCanon κ.pairs := by
  cases κ with
  | cyc m p => exact hnc.elim
  | dic m h =>
    obtain ⟨hm, hhalf, hc2⟩ := hκ
    cases h with
    | cm =>
      refine Or.inl ⟨m, 1, 1, 2, ⟨hm, one_pos, le_rfl, one_dvd m, one_dvd m,
        Nat.coprime_one_left 1, Or.inl rfl, by omega, by omega, by omega⟩, rfl⟩
    | c2m =>
      have := hc2 rfl
      refine Or.inl ⟨m, 1, 1, 1, ⟨hm, one_pos, le_rfl, one_dvd m, one_dvd m,
        Nat.coprime_one_left 1, Or.inr ⟨rfl, odd_one⟩, by omega, by omega, by omega⟩, rfl⟩
    | half =>
      have hv : (dic m .half).Valid := ⟨hm, hhalf, hc2⟩
      exact Or.inr (Or.inr (Or.inl ⟨m, kh_normal hv, kh_comm hv, hm, hhalf rfl, kh_eq hv⟩))
    | full =>
      have hv : (dic m .full).Valid := ⟨hm, hhalf, hc2⟩
      exact Or.inr (Or.inl ⟨m, kh_normal hv, kh_comm hv, hm, kh_eq hv⟩)
  | tet b => cases b with
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | true => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | oct b => cases b with
    | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨kh_normal (κ := oct false) trivial, kh_comm (κ := oct false) trivial,
          kh_eq (κ := oct false) trivial⟩))))))))
    | true => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨kh_normal (κ := oct true) trivial, kh_comm (κ := oct true) trivial,
          kh_eq (κ := oct true) trivial⟩)))))))))
  | ico => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨kh_normal (κ := ico) trivial, kh_comm (κ := ico) trivial,
        kh_eq (κ := ico) trivial⟩))))))))))))

theorem pairs_eq_kh {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc)
    (hd : ∀ m, κ ≠ dic m .cm ∧ κ ≠ dic m .c2m) : κ.pairs = κ.kh := by
  cases κ with
  | cyc m p => exact hnc.elim
  | dic m h =>
    cases h with
    | cm => exact absurd rfl (hd m).1
    | c2m => exact absurd rfl (hd m).2
    | half => rfl
    | full => rfl
  | tet b =>
    rw [kh_eq hκ]
    cases b with
    | false => ext p; exact Iff.rfl
    | true =>
      ext p
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, cohenT.mul_mem h1 h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  | oct b => rfl
  | ico => rfl

theorem not_comm_K {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc) :
    ¬ ∀ a ∈ κ.K, ∀ b ∈ κ.K, a * b = b * a :=
  QGroup.not_comm (qgroup_valid hκ) (by cases κ <;> simp_all [NonCyc, qgroup, QGroup.IsCyc])

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- **`G(A) = G_2(K, H)`** for the group of pairs `A` attached to `(K, H)`. -/
theorem pairGroup_pairs [FiniteDimensional ℂ V] {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
    {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc) (hB : ∀ p ∈ κ.pairs, p.swap ∈ κ.pairs) :
    pairGroup J e₁ e₂ κ.pairs hB = monomialGroup J ![e₁, e₂] κ.K κ.H := by
  by_cases hd : ∃ m, κ = dic m .cm ∨ κ = dic m .c2m
  · obtain ⟨m, rfl | rfl⟩ := hd
    · have hm : 0 < m := by have := hκ.1; omega
      have := pairGroup_dicPairs_one_one hfr hm (r := 2) (Or.inr rfl)
      rw [zpowers_ωD_sq hm] at this
      exact this
    · have hm : 0 < m := by have := hκ.1; omega
      have := pairGroup_dicPairs_one_one hfr hm (r := 1) (Or.inl rfl)
      rw [zpowers_ωD hm] at this
      exact this
  · push Not at hd
    have heq := (pairs_eq_kh hκ hnc fun m => hd m).trans (kh_eq hκ)
    rw [pairGroup_congr (hA' := swap_mem_khPairs) heq]
    exact pairGroup_khPairs e₁ e₂ (commutator_le_H hκ) _ _ _

end QPair

/-! ### The standard space -/

theorem _root_.QuaternionicStructure.IsFrame.isSpanningFrame {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {J : QuaternionicStructure V} {k : ℕ}
    {f : Fin k → V} (hf : J.IsFrame f) : IsSpanningFrame J f :=
  ⟨fun i j => hf.coeff_frame i j, fun v => hf.sum_coeff_qsmul v⟩

/-- The coordinate subspace `ℂⁿ × 0` of `ℂ²ⁿ`, spanned by the standard frame. -/
noncomputable abbrev stdW (n : ℕ) : Submodule ℂ (QSpace n) := span ℂ (Set.range (stdFrame n))

theorem isLagrangian_stdW (n : ℕ) : IsLagrangian (stdJ n) (stdW n) :=
  (isFrame_stdFrame n).isLagrangian

theorem finrank_qspace (n : ℕ) : finrank ℂ (QSpace n) = 2 * n :=
  finrank_of_isFrame (isFrame_stdFrame n)

theorem finrank_stdW (n : ℕ) : finrank ℂ (stdW n) = n := (isFrame_stdFrame n).finrank_span

theorem stdFrame_two : ![stdFrame 2 0, stdFrame 2 1] = stdFrame 2 := by
  funext i; fin_cases i <;> rfl

theorem isFrame_stdFrame_two : (stdJ 2).IsFrame ![stdFrame 2 0, stdFrame 2 1] := by
  rw [stdFrame_two]; exact isFrame_stdFrame 2

theorem isQFrame_std : OrderThree.IsQFrame (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) :=
  ⟨(isFrame_stdFrame 2).norm_eq 0, (isFrame_stdFrame 2).norm_eq 1,
    (isFrame_stdFrame 2).inner_ne (by decide), (isFrame_stdFrame 2).inner_map 0 1⟩

/-- The matrix of Cohen's reflection `s` for the standard frame of `ℂ⁴`:
`(x₁, x₂, y₁, y₂) ↦ (y₂, -y₁, -x₂, x₁)`. -/
def swapMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 !![0, 1; -1, 0] !![0, -1; 1, 0] 0

theorem swapMatrix_mem_unitaryGroup : swapMatrix ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, swapMatrix,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> exact Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem swapMatrix_mem_symplecticGroup : swapMatrix ∈ Matrix.symplecticGroup (Fin 2) ℂ := by
  rw [SymplecticGroup.mem_iff, swapMatrix, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> exact Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail, Function.swap]

/-- Cohen's reflection `s` for the standard frame of `ℂ⁴`, given by `swapMatrix`. -/
noncomputable def stdSwap : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2 :=
  toUnitary.symm ⟨swapMatrix, swapMatrix_mem_unitaryGroup⟩

theorem eucMatrix_stdSwap : eucMatrix stdSwap = swapMatrix := by
  have := congrArg Subtype.val
    (toUnitary.apply_symm_apply (⟨swapMatrix, swapMatrix_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ))
  rwa [coe_toUnitary] at this

theorem isCohenSwap_stdSwap : IsCohenSwap (stdJ 2) stdSwap (stdFrame 2 0) (stdFrame 2 1) := by
  refine ⟨(comm_stdJ_iff _).mpr (eucMatrix_stdSwap ▸ swapMatrix_mem_symplecticGroup), ?_, ?_⟩
  all_goals
    ext k
    rw [apply_eq_mulVec, eucMatrix_stdSwap]
    rcases k with i | i <;> fin_cases i <;>
      simp [swapMatrix, stdFrame, Matrix.mulVec, dotProduct]

/-- The model of `E(H)` on `ℂ⁴`. -/
noncomputable def eModel (t n : ℕ) (tw : Bool) : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2) :=
  cohenE (isLagrangian_stdW 2)
    (cohenH ((isFrame_stdFrame 2).spanBasis 0) ((isFrame_stdFrame 2).spanBasis 1) t n tw) stdSwap

theorem stdW_apply_inr {n : ℕ} {w : QSpace n} (hw : w ∈ stdW n) (i : Fin n) :
    w (Sum.inr i) = 0 := by
  induction hw using span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [stdFrame]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The matrix of a unitary map of `stdW n = ℂⁿ × 0` in the standard basis. -/
noncomputable abbrev wMatrix {n : ℕ} (h : stdW n ≃ₗᵢ[ℂ] stdW n) : Matrix (Fin n) (Fin n) ℂ :=
  basisMatrix (isFrame_stdFrame n).spanBasis h

theorem wMatrix_apply {n : ℕ} (h : stdW n ≃ₗᵢ[ℂ] stdW n) (i j : Fin n) :
    wMatrix h i j =
      (h ⟨stdFrame n j, subset_span (Set.mem_range_self j)⟩ : QSpace n) (Sum.inl i) := by
  rw [wMatrix, basisMatrix_apply, OrthonormalBasis.repr_apply_apply,
    show (isFrame_stdFrame n).spanBasis j = ⟨stdFrame n j, subset_span (Set.mem_range_self j)⟩ from
      Subtype.ext ((isFrame_stdFrame n).coe_spanBasis j), Submodule.coe_inner,
    (isFrame_stdFrame n).coe_spanBasis]
  simp [stdFrame, EuclideanSpace.inner_single_left]

theorem wMatrix_mul {n : ℕ} (h h' : stdW n ≃ₗᵢ[ℂ] stdW n) :
    wMatrix (h * h') = wMatrix h * wMatrix h' := by
  simp only [wMatrix, basisMatrix_mul]

/-- **The matrix of a scalar extension** `h_ℍ` is `diag(A, Ā)` for the matrix `A` of `h`. -/
theorem eucMatrix_extend {n : ℕ} (h : stdW n ≃ₗᵢ[ℂ] stdW n) :
    eucMatrix (extend (isLagrangian_stdW n) (isLagrangian_stdW n) h) =
      Matrix.fromBlocks (wMatrix h) 0 0 ((wMatrix h).map star) := by
  refine Matrix.ext fun k l => ?_
  rw [eucMatrix_apply]
  rcases l with j | j
  · rw [show EuclideanSpace.single (Sum.inl j) (1 : ℂ) = stdFrame n j from rfl,
      extend_apply_of_mem _ _ _ (subset_span (Set.mem_range_self j))]
    rcases k with i | i
    · rw [Matrix.fromBlocks_apply₁₁, wMatrix_apply]
    · simp [stdW_apply_inr (h _).2]
  · rw [← stdJ_stdFrame, ← extend_map_J,
      extend_apply_of_mem _ _ _ (subset_span (Set.mem_range_self j))]
    rcases k with i | i
    · simp [stdW_apply_inr (h _).2]
    · simp [wMatrix_apply]

/-- **The matrices of the model of `E(H)`**: the elements are those with matrix `diag(A, Ā)` or
`diag(A, Ā) S`, for `S = swapMatrix` and `A` the matrix of an element of `H` in the standard basis
of `ℂ²`. -/
theorem mem_eModel_iff {t n : ℕ} {tw : Bool} (hpar : IsCohenParam t n tw)
    (g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2) :
    g ∈ eModel t n tw ↔ ∃ h ∈ cohenH ((isFrame_stdFrame 2).spanBasis 0)
      ((isFrame_stdFrame 2).spanBasis 1) t n tw,
      eucMatrix g = Matrix.fromBlocks (wMatrix h) 0 0 ((wMatrix h).map star) ∨
      eucMatrix g = Matrix.fromBlocks (wMatrix h) 0 0 ((wMatrix h).map star) * swapMatrix := by
  have hb := (isFrame_stdFrame 2).spanBasis.orthonormal
  have hdet := fun (h : stdW 2 ≃ₗᵢ[ℂ] stdW 2) (hh : h ∈ cohenH ((isFrame_stdFrame 2).spanBasis 0)
      ((isFrame_stdFrame 2).spanBasis 1) t n tw) =>
    exists_det_mem_cohenH (V := stdW 2)
      (by rw [finrank_eq_card_basis (isFrame_stdFrame 2).spanBasis.toBasis, Fintype.card_fin])
      (hb.1 0) (hb.1 1) (hb.2 (show (0 : Fin 2) ≠ 1 by decide)) hpar hh
  rw [eModel, isCohenSwap_stdSwap.mem_cohenE (isLagrangian_stdW 2) (finrank_stdW 2)
    (subset_span (Set.mem_range_self 0)) (subset_span (Set.mem_range_self 1))
    ((isFrame_stdFrame 2).norm_eq 0) ((isFrame_stdFrame 2).norm_eq 1)
    ((isFrame_stdFrame 2).inner_ne (by decide)) hdet]
  refine exists_congr fun h => and_congr_right fun _ => or_congr ?_ ?_
  · rw [← eucMatrix_extend, eucMatrix_injective.eq_iff]
  · rw [← eucMatrix_extend, ← eucMatrix_stdSwap, ← eucMatrix_mul, eucMatrix_injective.eq_iff]

/-- The isometry `ℂⁿ ≅ stdW n` mapping the standard basis to the standard frame. -/
noncomputable def eucToW (n : ℕ) :=
  (isFrame_stdFrame n).spanBasis.repr.symm

/-- The group generated by the matrices `stMats c n`, on `stdW n ≅ ℂⁿ`. -/
noncomputable def complexModelW (c : STClass) (n : ℕ) :=
  (Subgroup.closure {g | eucMatrix g ∈ stMats c n}).map (semiConj (eucToW n)).toMonoidHom

/-- The model of the scalar extension of a unitary reflection group of class `c` on `ℂⁿ`: the
scalar extension of the group generated by the matrices `stMats c n` on `stdW n ≅ ℂⁿ`. -/
noncomputable def complexModel (c : STClass) (n : ℕ) : Subgroup (QSpace n ≃ₗᵢ[ℂ] QSpace n) :=
  extendGroup (isLagrangian_stdW n) (complexModelW c n)

theorem isOfClass_complexModelW {c : STClass} {n : ℕ} (hc : c.Valid) (hf : c.Fits n) :
    IsOfClass (complexModelW c n) c :=
  isOfClass_map_semiConj (eucToW n) (Or.inl rfl) hc (isOfClass_stMats hc hf)

theorem isCohenOf_complexModel {c : STClass} {n : ℕ} (hc : c.Valid) (hf : c.Fits n) :
    IsCohenOf (stdJ n) (complexModel c n) (.complex c) :=
  isCohenOf_extendGroup (isLagrangian_stdW n) hc (isOfClass_complexModelW hc hf)

/-! ### The list -/

/-- Exceptional classes of Shephard and Todd: the primitive groups. -/
def _root_.ComplexReflectionGroup.STClass.IsExceptional : STClass → Prop
  | .rankTwo _ => True
  | .prim _ => True
  | _ => False

/-- **The types of the compact list.** -/
inductive QRType
  /-- The monomial group `G_n(K, H)`. -/
  | mono (n : ℕ) (κ : QPair)
  /-- Waldron's group `G_m(a, b, r)`. -/
  | dic (m a b r : ℕ)
  /-- One of the six groups `G(A)` of rank two of `sporadicPairs`. -/
  | pairs (i : Fin 6)
  /-- Cohen's group `E(H)`. -/
  | groupE (t n : ℕ) (tw : Bool)
  /-- The scalar extension of a primitive unitary reflection group of class `c` in dimension
  `n`. -/
  | complex (c : STClass) (n : ℕ)
  /-- One of the thirteen groups primitive over `ℂ`. -/
  | primitive (t : CohenPrimType)

namespace QRType

/-- The admissible parameters. -/
def Valid : QRType → Prop
  | mono n κ => κ.Valid ∧ 1 ≤ n ∧ (n = 1 → κ.IsFull) ∧ (2 ≤ n → κ ≠ .cyc 1 1) ∧
      ¬ (n = 2 ∧ (κ = .cyc 2 2 ∨ κ = .cyc 4 4))
  | dic m a b r => DicCanon m a b r ∧ ¬ (a = 1 ∧ b = 1)
  | pairs _ => True
  | groupE t n tw => IsCohenParam t n tw ∧ ¬ IsCohenExcluded n tw
  | complex c n => c.Valid ∧ c.IsExceptional ∧ c.Fits n
  | primitive _ => True

/-- The rank: the group acts on `ℍⁿ = ℂ²ⁿ`. -/
@[reducible] def rank : QRType → ℕ
  | mono n _ => n
  | dic .. => 2
  | pairs _ => 2
  | groupE .. => 2
  | complex _ n => n
  | primitive (.four _) => 2
  | primitive (.six _) => 3
  | primitive (.eight _) => 4
  | primitive .ten => 5

/-- The type in Cohen's list. -/
noncomputable def toCohen : QRType → CohenType
  | mono n (.cyc m p) => if n = 1 then .complex (.cyclic m) else .complex (.monomial m p n)
  | mono n κ => if n = 1 then .rankOne κ.K else if n = 2 then .pairs κ.pairs
      else .monomial n κ.K κ.H
  | dic m a b r => .pairs (dicPairs m a b r)
  | pairs i => .pairs (sporadicPairs i)
  | groupE t n tw => .groupE t n tw
  | complex c _ => .complex c
  | primitive t => .primitive t

theorem toCohen_mono_cyc (n m p : ℕ) :
    (mono n (.cyc m p)).toCohen =
      if n = 1 then .complex (.cyclic m) else .complex (.monomial m p n) := rfl

theorem toCohen_mono {n : ℕ} {κ : QPair} (hnc : κ.NonCyc) :
    (mono n κ).toCohen = if n = 1 then .rankOne κ.K else if n = 2 then .pairs κ.pairs
      else .monomial n κ.K κ.H := by
  cases κ with
  | cyc => exact hnc.elim
  | _ => rfl

/-- The types of the list are types of Cohen's list. -/
theorem valid_toCohen {τ : QRType} (hτ : τ.Valid) : τ.toCohen.Valid := by
  cases τ with
  | mono n κ =>
    obtain ⟨hκ, hn, h1, h2, h22⟩ := hτ
    by_cases hc : κ.NonCyc
    · rw [toCohen_mono hc]
      have := QPair.finite_K hκ
      split_ifs with hn1 hn2
      · exact ⟨this, QPair.not_comm_K hκ hc⟩
      · exact QPair.isCohenRankTwoCanon_pairs hκ hc
      · exact ⟨by omega, this, QPair.H_le_K hκ, QPair.commutator_le_H hκ, QPair.not_comm_K hκ hc⟩
    · cases κ with
      | cyc m p =>
        obtain ⟨hm, hpm⟩ := hκ
        rw [toCohen_mono_cyc]
        split_ifs with hn1
        · exact hm
        · have hm2 : 2 ≤ m := by
            by_contra hlt
            obtain rfl : m = 1 := by omega
            obtain rfl : p = 1 := Nat.dvd_one.mp hpm
            exact h2 (by omega) rfl
          refine ⟨hm2, hpm, by omega, fun h => h22 ⟨h.1, Or.inl ?_⟩, fun h => h22 ⟨h.1, Or.inr ?_⟩⟩
          · rw [h.2.1, h.2.2]
          · rw [h.2.1, h.2.2]
      | _ => exact (hc trivial).elim
  | dic m a b r => exact Or.inl ⟨m, a, b, r, hτ.1, rfl⟩
  | pairs i => exact isCohenRankTwoCanon_sporadicPairs i
  | groupE t n tw => exact hτ
  | complex c n => exact hτ.1
  | primitive t => trivial

/-- **The model** of the type on `ℂ²ⁿ`, `n` the rank, with the standard quaternionic
structure. -/
noncomputable def model : (τ : QRType) → Subgroup (QSpace τ.rank ≃ₗᵢ[ℂ] QSpace τ.rank)
  | mono n κ => monomialGroup (stdJ n) (stdFrame n) κ.K κ.H
  | dic m a b r => pairGroup (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) (dicPairs m a b r)
      (swap_mem_dicPairs m a b r)
  | pairs i => pairGroup (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) (sporadicPairs i)
      (swap_mem_sporadicPairs i)
  | groupE t n tw => eModel t n tw
  | complex c n => complexModel c n
  | primitive (.four i) => OrderThree.cohenFour isQFrame_std (finrank_qspace 2) i
  | primitive (.six i) => reflClosure (stdJ 3) (fcomb (stdJ 3) (stdFrame 3) '' sixSets i)
  | primitive (.eight i) => reflClosure (stdJ 4) (fcomb (stdJ 4) (stdFrame 4) '' eightSets i)
  | primitive .ten => reflClosure (stdJ 5) (fcomb (stdJ 5) (stdFrame 5) '' uSet)

theorem H_eq_K {κ : QPair} (h : κ.IsFull) : κ.H = κ.K := by
  cases κ with
  | cyc m p => obtain rfl : p = 1 := h; simp [QPair.H, QPair.K, QPair.qgroup, QGroup.sub]
  | dic m d => obtain rfl : d = .full := h; rfl
  | tet b => obtain rfl : b = true := h; rfl
  | oct b => obtain rfl : b = true := h; rfl
  | ico => rfl

/-- **The model has the type.** -/
theorem isCohenOf_model {τ : QRType} (hτ : τ.Valid) :
    IsCohenOf (stdJ τ.rank) τ.model τ.toCohen := by
  cases τ with
  | mono n κ =>
    have hv := valid_toCohen hτ
    obtain ⟨hκ, hn, h1, h2, h22⟩ := hτ
    change IsCohenOf (stdJ n) (monomialGroup (stdJ n) (stdFrame n) κ.K κ.H) _
    by_cases hc : κ.NonCyc
    · rw [toCohen_mono hc] at hv ⊢
      split_ifs with hn1 hn2
      · subst hn1
        refine ⟨finrank_qspace 1, stdFrame 1 0, (isFrame_stdFrame 1).norm_eq 0, ?_⟩
        rw [H_eq_K (h1 rfl), monomialGroup_fin_one]
      · subst hn2
        refine ⟨stdFrame 2 0, stdFrame 2 1, isFrame_stdFrame_two,
          swap_mem_of_isCohenRankTwo (QPair.isCohenRankTwoCanon_pairs hκ hc).isCohenRankTwo, ?_⟩
        rw [QPair.pairGroup_pairs isFrame_stdFrame_two hκ hc, stdFrame_two]
      · exact ⟨stdFrame n, isFrame_stdFrame n, rfl⟩
    · cases κ with
      | cyc m p =>
        rw [toCohen_mono_cyc] at hv ⊢
        have hm : 0 < m := hκ.1
        split_ifs at hv ⊢ with hn1
        · subst hn1
          obtain rfl : p = 1 := h1 rfl
          exact isCohenOf_monomialGroup_cyclic_one (isFrame_stdFrame 1) hm
        · exact isCohenOf_monomialGroup_cyclic (isFrame_stdFrame n) hm hv
      | _ => exact (hc trivial).elim
  | dic m a b r =>
    exact ⟨stdFrame 2 0, stdFrame 2 1, isFrame_stdFrame_two, swap_mem_dicPairs m a b r, rfl⟩
  | pairs i =>
    exact ⟨stdFrame 2 0, stdFrame 2 1, isFrame_stdFrame_two, swap_mem_sporadicPairs i, rfl⟩
  | groupE t n tw =>
    have hb := (isFrame_stdFrame 2).spanBasis.orthonormal
    exact ⟨stdW 2, isLagrangian_stdW 2, finrank_stdW 2, _, _, hb.1 0, hb.1 1,
      hb.2 (by decide), stdFrame 2 0, stdFrame 2 1, subset_span ⟨0, rfl⟩, subset_span ⟨1, rfl⟩,
      (isFrame_stdFrame 2).norm_eq 0, (isFrame_stdFrame 2).norm_eq 1,
      (isFrame_stdFrame 2).inner_ne (by decide), stdSwap, isCohenSwap_stdSwap, hτ.1, hτ.2, rfl⟩
  | complex c n => exact isCohenOf_complexModel hτ.1 hτ.2.2
  | primitive t =>
    cases t with
    | four i => exact ⟨finrank_qspace 2, _, _, isQFrame_std, rfl⟩
    | six i => exact ⟨stdFrame 3, (isFrame_stdFrame 3).isSpanningFrame, rfl⟩
    | eight i => exact ⟨stdFrame 4, (isFrame_stdFrame 4).isSpanningFrame, rfl⟩
    | ten => exact ⟨stdFrame 5, (isFrame_stdFrame 5).isSpanningFrame, rfl⟩

/-- **The models are irreducible symplectic reflection groups.** -/
theorem model_sound {τ : QRType} (hτ : τ.Valid) :
    IsSymplecticReflectionGroup (stdJ τ.rank) τ.model ∧
      IsSymplecticallyIrreducible (stdJ τ.rank)
        (linMaps (τ.model : Set (QSpace τ.rank ≃ₗᵢ[ℂ] QSpace τ.rank))) :=
  (isCohenOf_model hτ).sound (valid_toCohen hτ)

/-! ### The groups of pairs of rank two are distinct -/

theorem dicCanon_cm {m : ℕ} (hm : 2 ≤ m) : DicCanon m 1 1 2 :=
  ⟨hm, one_pos, le_rfl, one_dvd m, one_dvd m, Nat.coprime_one_left 1, Or.inl rfl, by omega,
    by omega, by omega⟩

theorem dicCanon_c2m {m : ℕ} (hm : 2 ≤ m) (h2 : m ≠ 2) : DicCanon m 1 1 1 :=
  ⟨hm, one_pos, le_rfl, one_dvd m, one_dvd m, Nat.coprime_one_left 1, Or.inr ⟨rfl, odd_one⟩,
    by omega, by omega, by omega⟩

theorem prof_unique {B : Subgroup (ℍˣ × ℍˣ)} {a b a' b' : ℕ} {P P' : Prop} (h : Prof B a b P)
    (h' : Prof B a' b' P') : a = a' ∧ b = b' ∧ (P ↔ P') :=
  ⟨h.1.symm.trans h'.1, h.2.1.symm.trans h'.2.1, h.2.2.symm.trans h'.2.2⟩

theorem map_conjPair_one (B : Subgroup (ℍˣ × ℍˣ)) : B.map (conjPair 1 1) = B := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩; simpa [conjPair_apply] using hq
  · intro hp; exact ⟨p, hp, by simp [conjPair_apply]⟩

/-- **Waldron's groups of pairs are determined by their parameters.** -/
theorem dicPairs_inj {m a b r m' a' b' r' : ℕ} (h : DicCanon m a b r) (h' : DicCanon m' a' b' r')
    (heq : dicPairs m a b r = dicPairs m' a' b' r') : m = m' ∧ a = a' ∧ b = b' ∧ r = r' := by
  have p := prof_dicPairs h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have p' := prof_dicPairs h'.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1
  rw [heq] at p
  obtain ⟨q1, q2, -⟩ := prof_unique p p'
  obtain rfl : m = m' := by omega
  have hr := h.r_dvd
  have hr' := h'.r_dvd
  obtain rfl : r = r' := by
    rw [← Nat.div_div_self hr.2 (by have := h.1; omega),
      ← Nat.div_div_self hr'.2 (by have := h.1; omega), q2]
  rcases Nat.eq_or_lt_of_le h.1 with h2 | hm3
  · subst h2
    obtain ⟨rfl, rfl, -⟩ := h.two
    obtain ⟨rfl, rfl, -⟩ := h'.two
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := dicPairs_params_of_map hm3 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1
      h'.2.2.2.2.2.2.1 (q := 1) (s := 1) (by rw [map_conjPair_one, heq])
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem signedGraphK_cohenI_ne_galPairsC2 : signedGraphK cohenI 1 ≠ galPairsC2 := by
  intro h
  have h1 := hasScalarSum_signedGraphK_cohenI (J := stdJ 2) isFrame_stdFrame_two
  rw [pairGroup_congr (hA' := swap_mem_galPairsC2) h] at h1
  exact not_hasScalarSum_galPairsC2 isFrame_stdFrame_two h1

/-- The types whose group is a group of pairs `G(A)` of rank two. -/
def IsPairType : QRType → Prop
  | mono n κ => n = 2 ∧ κ.NonCyc
  | dic .. => True
  | pairs _ => True
  | _ => False

/-- The group of pairs `A` of a type of rank two. -/
noncomputable def pairB : QRType → Subgroup (ℍˣ × ℍˣ)
  | mono _ κ => κ.pairs
  | dic m a b r => dicPairs m a b r
  | pairs i => sporadicPairs i
  | _ => ⊥

/-- The profile `(|K|, |H|, K has an element of order |K|/2)` of the group of pairs. -/
def profVals : QRType → ℕ × ℕ × Prop
  | mono _ (.dic m .cm) => (4 * m, m, True)
  | mono _ (.dic m .c2m) => (4 * m, 2 * m, True)
  | mono _ (.dic m .half) => (4 * m, 2 * m, True)
  | mono _ (.dic m .full) => (4 * m, 4 * m, True)
  | mono _ (.tet false) => (24, 8, False)
  | mono _ (.tet true) => (24, 24, False)
  | mono _ (.oct false) => (48, 24, False)
  | mono _ (.oct true) => (48, 48, False)
  | mono _ .ico => (120, 120, False)
  | dic m _ _ r => (4 * m, 2 * m / r, True)
  | pairs i => ![(24, 2, False), (48, 2, False), (48, 8, False), (120, 1, False),
      (120, 2, False), (120, 2, False)] i
  | _ => (0, 0, False)

theorem prof_pairB {τ : QRType} (hτ : τ.Valid) (hp : τ.IsPairType) :
    Prof τ.pairB τ.profVals.1 τ.profVals.2.1 τ.profVals.2.2 := by
  cases τ with
  | mono n κ =>
    obtain ⟨hκ, -⟩ := hτ
    cases κ with
    | cyc => exact hp.2.elim
    | dic m h =>
      have hm := hκ.1
      cases h with
      | cm =>
        have := prof_dicPairs (r := 2) hm (one_dvd m) (one_dvd m) (Nat.coprime_one_left 1)
          (Or.inl rfl)
        rwa [Nat.mul_div_cancel_left m two_pos] at this
      | c2m =>
        have := prof_dicPairs (r := 1) hm (one_dvd m) (one_dvd m) (Nat.coprime_one_left 1)
          (Or.inr ⟨rfl, odd_one⟩)
        rwa [Nat.div_one] at this
      | half =>
        change Prof (QPair.kh _) _ _ _
        rw [QPair.kh_eq hκ]
        exact prof_khDQ hm (hκ.2.1 rfl)
      | full =>
        change Prof (QPair.kh _) _ _ _
        rw [QPair.kh_eq hκ]
        exact prof_khDD hm
    | tet b => cases b with
      | false => exact prof_tD2Pairs
      | true => exact prof_tTPairs
    | oct b => cases b with
      | false => change Prof (QPair.kh _) _ _ _; rw [QPair.kh_eq hκ]; exact prof_khOT
      | true => change Prof (QPair.kh _) _ _ _; rw [QPair.kh_eq hκ]; exact prof_khOO
    | ico => change Prof (QPair.kh _) _ _ _; rw [QPair.kh_eq hκ]; exact prof_khII
  | dic m a b r =>
    have h := hτ.1
    exact prof_dicPairs h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  | pairs i =>
    fin_cases i
    · exact prof_signedGraph
    · exact prof_signedGraphK_cohenO
    · exact prof_dPairs
    · exact prof_galPairs
    · exact prof_signedGraphK_cohenI
    · exact prof_galPairsC2
  | groupE => exact hp.elim
  | complex => exact hp.elim
  | primitive => exact hp.elim

theorem half_ne_dic {m m' a b r : ℕ} (hm : 2 ≤ m) (he : Even m) (h : DicCanon m' a b r)
    (heq : (QPair.dic m .half).pairs = dicPairs m' a b r) : False := by
  have hv : (QPair.dic m .half).Valid := ⟨hm, fun _ => he, by simp⟩
  have p := prof_pairB (τ := mono 2 (.dic m .half)) ⟨hv, by omega, by simp, by simp, by simp⟩
    ⟨rfl, trivial⟩
  have p' := prof_dicPairs h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  change Prof (QPair.dic m .half).pairs _ _ _ at p
  rw [heq] at p
  obtain ⟨q1, q2, -⟩ := prof_unique p p'
  change (QPair.dic m .half).kh = _ at heq
  rw [QPair.kh_eq hv] at heq
  exact dic_not_map_khDQ h hm he (q := 1) (s := 1) (by rw [map_conjPair_one]; exact heq)
    (by simp only [profVals] at q1; omega) (by simp only [profVals] at q2; omega)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Distinct types of rank two have distinct groups of pairs.** -/
theorem pairB_inj {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid) (hp : τ.IsPairType)
    (hp' : τ'.IsPairType) (h : τ.pairB = τ'.pairB) : τ = τ' := by
  have p := prof_pairB hτ hp
  have p' := prof_pairB hτ' hp'
  rw [h] at p
  obtain ⟨q1, q2, q3⟩ := prof_unique p p'
  rcases τ with ⟨n, κ⟩ | ⟨m, a, b, r⟩ | i | ⟨t, n, tw⟩ | ⟨c, n⟩ | t <;>
  rcases τ' with ⟨n', κ'⟩ | ⟨m', a', b', r'⟩ | i' | ⟨t', n', tw'⟩ | ⟨c', n'⟩ | t' <;>
  simp only [IsPairType] at hp hp'
  · obtain ⟨rfl, hc⟩ := hp
    obtain ⟨rfl, hc'⟩ := hp'
    rcases κ with ⟨m, p⟩ | ⟨m, _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    rcases κ' with ⟨m', p'⟩ | ⟨m', _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    (try exact hc.elim) <;> (try exact hc'.elim) <;>
    (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
    · have hmm : m = m' := by simp only [profVals] at q1; omega
      subst hmm; rfl
    · have hmm : m = m' := by simp only [profVals] at q1; omega
      subst hmm; rfl
    · exact (half_ne_dic hτ'.1.1 (hτ'.1.2.1 rfl) (dicCanon_c2m hτ.1.1 (hτ.1.2.2 rfl))
        h.symm).elim
    · exact (half_ne_dic hτ.1.1 (hτ.1.2.1 rfl) (dicCanon_c2m hτ'.1.1 (hτ'.1.2.2 rfl)) h).elim
    · have hmm : m = m' := by simp only [profVals] at q1; omega
      subst hmm; rfl
    · have hmm : m = m' := by simp only [profVals] at q1; omega
      subst hmm; rfl
  · obtain ⟨rfl, hc⟩ := hp
    rcases κ with ⟨m, p⟩ | ⟨m, _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    (try exact hc.elim) <;>
    (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
    · exfalso
      change dicPairs m 1 1 2 = dicPairs m' a' b' r' at h
      obtain ⟨-, rfl, rfl, -⟩ := dicPairs_inj (dicCanon_cm hτ.1.1) hτ'.1 h
      exact hτ'.2 ⟨rfl, rfl⟩
    · exfalso
      change dicPairs m 1 1 1 = dicPairs m' a' b' r' at h
      obtain ⟨-, rfl, rfl, -⟩ := dicPairs_inj (dicCanon_c2m hτ.1.1 (hτ.1.2.2 rfl)) hτ'.1 h
      exact hτ'.2 ⟨rfl, rfl⟩
    · exact (half_ne_dic hτ.1.1 (hτ.1.2.1 rfl) hτ'.1 h).elim
    · exfalso; simp only [profVals] at q1 q2; have := Nat.div_le_self (2 * m') r'
      have := hτ.1.1; omega
  · obtain ⟨rfl, hc⟩ := hp
    rcases κ with ⟨m, p⟩ | ⟨m, _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    (try exact hc.elim) <;> fin_cases i' <;>
    (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
  · obtain ⟨rfl, hc'⟩ := hp'
    rcases κ' with ⟨m', p'⟩ | ⟨m', _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    (try exact hc'.elim) <;>
    (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
    · exfalso
      change dicPairs m a b r = dicPairs m' 1 1 2 at h
      obtain ⟨-, rfl, rfl, -⟩ := dicPairs_inj hτ.1 (dicCanon_cm hτ'.1.1) h
      exact hτ.2 ⟨rfl, rfl⟩
    · exfalso
      change dicPairs m a b r = dicPairs m' 1 1 1 at h
      obtain ⟨-, rfl, rfl, -⟩ := dicPairs_inj hτ.1 (dicCanon_c2m hτ'.1.1 (hτ'.1.2.2 rfl)) h
      exact hτ.2 ⟨rfl, rfl⟩
    · exact (half_ne_dic hτ'.1.1 (hτ'.1.2.1 rfl) hτ.1 h.symm).elim
    · exfalso; simp only [profVals] at q1 q2; have := Nat.div_le_self (2 * m) r
      have := hτ'.1.1; omega
  · (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
    change dicPairs m a b r = dicPairs m' a' b' r' at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dicPairs_inj hτ.1 hτ'.1 h; rfl
  · fin_cases i' <;> (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
  · obtain ⟨rfl, hc'⟩ := hp'
    rcases κ' with ⟨m', p'⟩ | ⟨m', _ | _ | _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;>
    (try exact hc'.elim) <;> fin_cases i <;>
    (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
  · fin_cases i <;> (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
  · fin_cases i <;> fin_cases i' <;> (try first
    | rfl
    | (exfalso; simp [profVals] at q3; done)
    | (exfalso; simp [profVals] at q1; done)
    | (exfalso; simp [profVals] at q2; done)
    | (exfalso; simp only [profVals] at q1 q2; have := hτ.1.1; omega))
    · exact (signedGraphK_cohenI_ne_galPairsC2 h).elim
    · exact (signedGraphK_cohenI_ne_galPairsC2 h.symm).elim

theorem toCohen_pairs {τ : QRType} (hp : τ.IsPairType) : τ.toCohen = .pairs τ.pairB := by
  cases τ with
  | mono n κ =>
    obtain ⟨rfl, hc⟩ := hp
    rw [toCohen_mono hc]
    rfl
  | dic => rfl
  | pairs => rfl
  | groupE => exact hp.elim
  | complex => exact hp.elim
  | primitive => exact hp.elim

theorem code_toCohen {τ : QRType} (hp : ¬ τ.IsPairType) : τ.toCohen.code ≠ 3 := by
  cases τ with
  | mono n κ =>
    by_cases hc : κ.NonCyc
    · rw [toCohen_mono hc]
      have : n ≠ 2 := fun h => hp ⟨h, hc⟩
      split_ifs <;> simp [CohenType.code]
    · cases κ with
      | cyc m p => rw [toCohen_mono_cyc]; split_ifs <;> simp [CohenType.code]
      | _ => exact (hc trivial).elim
  | dic => exact (hp trivial).elim
  | pairs => exact (hp trivial).elim
  | groupE => simp [toCohen, CohenType.code]
  | complex => simp [toCohen, CohenType.code]
  | primitive => simp [toCohen, CohenType.code]

end QRType

theorem CohenType.Equiv.code_eq {σ σ' : CohenType} (h : σ.Equiv σ') : σ.code = σ'.code := by
  cases σ <;> cases σ' <;> first | rfl | exact h.elim

namespace QRType

theorem mono_cases {n : ℕ} {κ : QPair} (hτ : (mono n κ).Valid) (hp : ¬ (n = 2 ∧ κ.NonCyc)) :
    (∃ m p, κ = .cyc m p ∧
      (mono n κ).toCohen = .complex (if n = 1 then .cyclic m else .monomial m p n)) ∨
    (n = 1 ∧ κ.NonCyc ∧ (mono n κ).toCohen = .rankOne κ.K) ∨
    (3 ≤ n ∧ κ.NonCyc ∧ (mono n κ).toCohen = .monomial n κ.K κ.H) := by
  by_cases hc : κ.NonCyc
  · rw [toCohen_mono hc]
    have h1 := hτ.2.1
    have : n ≠ 2 := fun h => hp ⟨h, hc⟩
    by_cases hn : n = 1
    · exact Or.inr (Or.inl ⟨hn, hc, by rw [ite_eq_left hn]⟩)
    · exact Or.inr (Or.inr ⟨by omega, hc, by rw [ite_eq_right hn, ite_eq_right this]⟩)
  · cases κ with
    | cyc m p =>
      refine Or.inl ⟨m, p, rfl, ?_⟩
      rw [toCohen_mono_cyc]
      split_ifs <;> rfl
    | _ => exact (hc trivial).elim

theorem not_exceptional_cyclic (m : ℕ) : ¬ (STClass.cyclic m).IsExceptional := id

theorem not_exceptional_monomial (m p n : ℕ) : ¬ (STClass.monomial m p n).IsExceptional := id

/-- **The compact list is irredundant:** distinct types of the same rank have inequivalent
types in Cohen's list. -/
theorem toCohen_inj {τ τ' : QRType} (hτ : τ.Valid) (hτ' : τ'.Valid) (hr : τ.rank = τ'.rank)
    (h : τ.toCohen.Equiv τ'.toCohen) : τ = τ' := by
  by_cases hp : τ.IsPairType <;> by_cases hp' : τ'.IsPairType
  · rw [toCohen_pairs hp, toCohen_pairs hp'] at h
    exact pairB_inj hτ hτ' hp hp' h
  · have := h.code_eq
    rw [toCohen_pairs hp] at this
    exact (code_toCohen hp' this.symm).elim
  · have := h.code_eq
    rw [toCohen_pairs hp'] at this
    exact (code_toCohen hp this).elim
  rcases τ with ⟨n, κ⟩ | ⟨m, a, b, r⟩ | i | ⟨t, n, tw⟩ | ⟨c, n⟩ | t <;>
  rcases τ' with ⟨n', κ'⟩ | ⟨m', a', b', r'⟩ | i' | ⟨t', n', tw'⟩ | ⟨c', n'⟩ | t' <;>
  simp only [IsPairType, not_true_eq_false] at hp hp' <;> simp only [rank] at hr
  · rcases mono_cases hτ hp with ⟨m, p, rfl, e⟩ | ⟨rfl, hc, e⟩ | ⟨hn, hc, e⟩ <;>
    rcases mono_cases hτ' hp' with ⟨m', p', rfl, e'⟩ | ⟨hn1', hc', e'⟩ | ⟨hn', hc', e'⟩ <;>
    rw [e, e'] at h <;> simp only [CohenType.Equiv] at h
    · subst hr
      by_cases hn : n = 1
      · subst hn
        simp only [ite_true, STClass.cyclic.injEq] at h
        obtain rfl : p = 1 := hτ.2.2.1 rfl
        obtain rfl : p' = 1 := hτ'.2.2.1 rfl
        rw [h]
      · simp only [ite_eq_right hn, STClass.monomial.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        rfl
    · obtain ⟨r, hK⟩ := h
      subst hn1'
      rw [QPair.eq_of_conj hτ.1 hτ'.1 hK
        (by rw [H_eq_K (hτ.2.2.1 rfl), H_eq_K (hτ'.2.2.1 rfl)]; exact hK)]
    · obtain ⟨rfl, r, hK, hH⟩ := h
      rw [QPair.eq_of_conj hτ.1 hτ'.1 hK hH]
  · rcases mono_cases hτ hp with ⟨m, p, rfl, e⟩ | ⟨rfl, hc, e⟩ | ⟨hn, hc, e⟩ <;>
    rw [e] at h <;> simp [toCohen, CohenType.Equiv] at h
  · rcases mono_cases hτ hp with ⟨m, p, rfl, e⟩ | ⟨rfl, hc, e⟩ | ⟨hn, hc, e⟩ <;>
    rw [e] at h <;> simp only [toCohen, CohenType.Equiv] at h
    have hx := hτ'.2.1
    rw [← h] at hx
    split_ifs at hx with hn
    · exact (not_exceptional_cyclic m hx).elim
    · exact (not_exceptional_monomial m p n hx).elim
  · rcases mono_cases hτ hp with ⟨m, p, rfl, e⟩ | ⟨rfl, hc, e⟩ | ⟨hn, hc, e⟩ <;>
    rw [e] at h <;> simp [toCohen, CohenType.Equiv] at h
  all_goals try (rcases mono_cases hτ' hp' with ⟨m, p, rfl, e⟩ | ⟨rfl, hc, e⟩ | ⟨hn, hc, e⟩ <;>
    rw [e] at h)
  all_goals simp only [toCohen, CohenType.Equiv] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · have hx := hτ.2.1
    rw [h] at hx
    split_ifs at hx with hn
    · exact (not_exceptional_cyclic m hx).elim
    · exact (not_exceptional_monomial m p n' hx).elim
  · rw [h, hr]
  · rw [h]

end QRType

/-! ### Equivalent types -/

section Equiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem CohenType.equiv_refl (σ : CohenType) : σ.Equiv σ := by
  cases σ with
  | complex => rfl
  | rankOne K => exact ⟨1, map_conj_one K⟩
  | monomial n K H => exact ⟨rfl, 1, map_conj_one K, map_conj_one H⟩
  | pairs => rfl
  | groupE => exact ⟨rfl, rfl, rfl⟩
  | primitive => rfl

theorem IsMonomialOf.of_conj [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {n : ℕ}
    {K H : Subgroup ℍˣ} (hG : IsMonomialOf J G n K H) (r : ℍˣ) :
    IsMonomialOf J G n (K.map (MulAut.conj r).toMonoidHom) (H.map (MulAut.conj r).toMonoidHom) := by
  obtain ⟨e, he, rfl⟩ := hG
  obtain ⟨r₁, hr₁, hconj⟩ := exists_conj_eq_norm_one r
  rw [← hconj]
  refine ⟨fun i => J.qsmul (r₁ : ℍ) (e i), ?_, (monomialGroup_qsmul e K H r₁).symm⟩
  simpa only [Equiv.Perm.one_apply] using he.qsmul_perm 1 (d := fun _ => (r₁ : ℍ)) fun _ => hr₁

theorem IsQuatOf.of_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subgroup ℍˣ} (hG : IsQuatOf J G K)
    (r : ℍˣ) : IsQuatOf J G (K.map (MulAut.conj r).toMonoidHom) := by
  obtain ⟨u, hu, rfl⟩ := hG
  obtain ⟨r₁, hr₁, hconj⟩ := exists_conj_eq_norm_one r
  rw [← hconj]
  refine ⟨J.qsmul (r₁ : ℍ) u, by rw [J.norm_qsmul, hr₁, hu, one_mul], ?_⟩
  rw [quatGroup_eq_monomialGroup, quatGroup_eq_monomialGroup]
  exact (monomialGroup_qsmul (fun _ : Unit => u) K K r₁).symm

/-- A group of type `σ` has every type equivalent to `σ`. -/
theorem IsCohenOf.of_equiv [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {σ σ' : CohenType} (h : IsCohenOf J G σ) (he : σ.Equiv σ') : IsCohenOf J G σ' := by
  cases σ <;> cases σ' <;> simp only [CohenType.Equiv] at he
  · exact he ▸ h
  · obtain ⟨r, rfl⟩ := he
    exact ⟨h.1, h.2.of_conj r⟩
  · obtain ⟨rfl, r, rfl, rfl⟩ := he
    exact IsMonomialOf.of_conj h r
  · exact he ▸ h
  · obtain ⟨rfl, rfl, rfl⟩ := he
    exact h
  · exact he ▸ h

theorem QPair.nonCyc_of_conj {K : Subgroup ℍˣ} (hK : ¬ ∀ a ∈ K, ∀ b ∈ K, a * b = b * a)
    {κ : QPair} {r : ℍˣ} (h : K.map (MulAut.conj r).toMonoidHom = κ.K) : κ.NonCyc := by
  cases κ with
  | cyc m p =>
    refine hK ((QGroup.comm_map_conj r).mp ?_)
    rw [h]
    exact QGroup.comm_cyclicQ m
  | _ => trivial

theorem QPair.isFull_of_H_eq_K {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc) (h : κ.H = κ.K) :
    κ.IsFull := by
  have h1 := card_H hκ
  have h2 := QGroup.card_sub (qgroup_valid hκ)
  rw [h] at h1
  change Nat.card κ.K = _ at h2
  rw [h1] at h2
  cases κ with
  | cyc => exact hnc.elim
  | dic m d =>
    have hm := hκ.1
    cases d <;> simp only [cardH, qgroup, QGroup.card] at h2 <;> first | rfl | omega
  | tet b => cases b <;> simp only [cardH, qgroup, QGroup.card] at h2 <;> first | rfl | omega
  | oct b => cases b <;> simp only [cardH, qgroup, QGroup.card] at h2 <;> first | rfl | omega
  | ico => trivial

theorem QRType.rank_of_isPairType {τ : QRType} (hp : τ.IsPairType) : τ.rank = 2 := by
  cases τ with
  | mono n κ => exact hp.1
  | dic => rfl
  | pairs => rfl
  | groupE => exact hp.elim
  | complex => exact hp.elim
  | primitive => exact hp.elim

theorem QRType.valid_mono_two {κ : QPair} (hκ : κ.Valid) (hnc : κ.NonCyc) :
    (QRType.mono 2 κ).Valid :=
  ⟨hκ, by omega, fun h => absurd h (by omega),
    fun _ h => by rw [h] at hnc; exact hnc,
    fun ⟨_, h⟩ => by rcases h with h | h <;> rw [h] at hnc <;> exact hnc⟩

/-- Every group of pairs of the irredundant list of rank two is that of a type of the
compact list. -/
theorem QRType.exists_pairType {B : Subgroup (ℍˣ × ℍˣ)} (hB : IsCohenRankTwoCanon B) :
    ∃ τ : QRType, τ.Valid ∧ τ.IsPairType ∧ τ.pairB = B := by
  rcases hB with ⟨m, a, b, r, hD, rfl⟩ | ⟨m, hn, hc, hm, rfl⟩ | ⟨m, hn, hc, hm, he, rfl⟩ | rfl |
    rfl | rfl | rfl | rfl | ⟨hn, hc, rfl⟩ | ⟨hn, hc, rfl⟩ | rfl | rfl | rfl | ⟨hn, hc, rfl⟩
  · by_cases hab : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := hab
      rcases hD.2.2.2.2.2.2.1 with hr | ⟨hr, -⟩
      · obtain rfl : r = 2 := by simpa using hr
        exact ⟨mono 2 (.dic m .cm), valid_mono_two ⟨hD.1, by simp, by simp⟩ trivial, ⟨rfl, trivial⟩,
          rfl⟩
      · obtain rfl : r = 1 := by simpa using hr
        have h2 : m ≠ 2 := fun h => hD.2.2.2.2.2.2.2.2.1 ⟨h, rfl⟩
        exact ⟨mono 2 (.dic m .c2m), valid_mono_two ⟨hD.1, by simp, fun _ => h2⟩ trivial,
          ⟨rfl, trivial⟩, rfl⟩
    · exact ⟨dic m a b r, ⟨hD, hab⟩, trivial, rfl⟩
  · have hκ : (QPair.dic m .full).Valid := ⟨hm, by simp, by simp⟩
    refine ⟨mono 2 (.dic m .full), valid_mono_two hκ trivial, ⟨rfl, trivial⟩, ?_⟩
    change QPair.kh _ = _
    rw [QPair.kh_eq hκ]
    rfl
  · have hκ : (QPair.dic m .half).Valid := ⟨hm, fun _ => he, by simp⟩
    refine ⟨mono 2 (.dic m .half), valid_mono_two hκ trivial, ⟨rfl, trivial⟩, ?_⟩
    change QPair.kh _ = _
    rw [QPair.kh_eq hκ]
    rfl
  · exact ⟨pairs 0, trivial, trivial, rfl⟩
  · exact ⟨mono 2 (.tet false), valid_mono_two trivial trivial, ⟨rfl, trivial⟩, rfl⟩
  · exact ⟨mono 2 (.tet true), valid_mono_two trivial trivial, ⟨rfl, trivial⟩, rfl⟩
  · exact ⟨pairs 1, trivial, trivial, rfl⟩
  · exact ⟨pairs 2, trivial, trivial, rfl⟩
  · refine ⟨mono 2 (.oct false), valid_mono_two trivial trivial, ⟨rfl, trivial⟩, ?_⟩
    change QPair.kh _ = _
    rw [QPair.kh_eq (κ := .oct false) trivial]
    rfl
  · refine ⟨mono 2 (.oct true), valid_mono_two trivial trivial, ⟨rfl, trivial⟩, ?_⟩
    change QPair.kh _ = _
    rw [QPair.kh_eq (κ := .oct true) trivial]
    rfl
  · exact ⟨pairs 3, trivial, trivial, rfl⟩
  · exact ⟨pairs 4, trivial, trivial, rfl⟩
  · exact ⟨pairs 5, trivial, trivial, rfl⟩
  · refine ⟨mono 2 .ico, valid_mono_two trivial trivial, ⟨rfl, trivial⟩, ?_⟩
    change QPair.kh _ = _
    rw [QPair.kh_eq (κ := .ico) trivial]
    rfl

theorem commutator_le_self' (K : Subgroup ℍˣ) : ⁅K, K⁆ ≤ K := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy)

/-- **Every group of Cohen's list has a type of the compact list.** -/
theorem IsCohenOf.exists_qrType [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    {σ : CohenType} (hσ : σ.Valid) (h : IsCohenOf J G σ) :
    ∃ τ : QRType, τ.Valid ∧ σ.Equiv τ.toCohen ∧ finrank ℂ V = 2 * τ.rank := by
  cases σ with
  | complex c =>
    obtain ⟨-, -, W, hW, hc⟩ := h
    have hfits := fits_of_isOfClass hc
    have hdim := hW.finrank_eq
    cases c with
    | cyclic m =>
      refine ⟨.mono 1 (.cyc m 1), ⟨⟨hσ, one_dvd m⟩, le_rfl, fun _ => rfl,
        fun h => absurd h (by omega), fun h => absurd h.1 (by omega)⟩, ?_, ?_⟩
      · simp [QRType.toCohen_mono_cyc, CohenType.Equiv]
      · rw [hdim, show finrank ℂ W = 1 from hfits]
    | monomial m p n =>
      obtain ⟨hm, hpm, hn, h222, h444⟩ := hσ
      refine ⟨.mono n (.cyc m p), ⟨⟨by omega, hpm⟩, by omega, fun h => absurd h (by omega),
        fun _ h => ?_, ?_⟩, ?_, ?_⟩
      · simp only [QPair.cyc.injEq] at h; omega
      · rintro ⟨rfl, h | h⟩ <;> simp only [QPair.cyc.injEq] at h
        · exact h222 ⟨rfl, h.1, h.2⟩
        · exact h444 ⟨rfl, h.1, h.2⟩
      · simp [QRType.toCohen_mono_cyc, CohenType.Equiv, show n ≠ 1 by omega]
      · rw [hdim, show finrank ℂ W = n from hfits]
    | rankTwo k =>
      exact ⟨.complex (.rankTwo k) (finrank ℂ W), ⟨hσ, trivial, hfits⟩, rfl, hdim⟩
    | prim t => exact ⟨.complex (.prim t) (finrank ℂ W), ⟨hσ, trivial, hfits⟩, rfl, hdim⟩
  | rankOne K =>
    obtain ⟨hfin, hnc⟩ := hσ
    obtain ⟨κ, hκ, r, hK, hH⟩ := QPair.exists_conj (K := K) (H := K) le_rfl (commutator_le_self' K)
    have hc := QPair.nonCyc_of_conj hnc hK
    have hfull := QPair.isFull_of_H_eq_K hκ hc (hH.symm.trans hK)
    refine ⟨.mono 1 κ, ⟨hκ, le_rfl, fun _ => hfull, fun h => absurd h (by omega),
      fun h => absurd h.1 (by omega)⟩, ?_, h.1⟩
    rw [QRType.toCohen_mono hc, ite_eq_left rfl]
    exact ⟨r, hK⟩
  | monomial n K H =>
    obtain ⟨hn, hfin, hHK, hKH, hnc⟩ := hσ
    obtain ⟨κ, hκ, r, hK, hH⟩ := QPair.exists_conj hHK hKH
    have hc := QPair.nonCyc_of_conj hnc hK
    obtain ⟨e, he, -⟩ := h
    refine ⟨.mono n κ, ⟨hκ, by omega, fun h => absurd h (by omega),
      fun _ h => by rw [h] at hc; exact hc, fun h => absurd h.1 (by omega)⟩, ?_,
      finrank_of_isFrame he⟩
    rw [QRType.toCohen_mono hc, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, r, hK, hH⟩
  | pairs B =>
    obtain ⟨τ, hτ, hp, rfl⟩ := QRType.exists_pairType hσ
    obtain ⟨e₁, e₂, he, -⟩ := h
    refine ⟨τ, hτ, ?_, ?_⟩
    · rw [QRType.toCohen_pairs hp]; rfl
    · rw [QRType.rank_of_isPairType hp]; exact finrank_of_isFrame he
  | groupE t n tw =>
    obtain ⟨W, hW, hW2, -⟩ := h
    exact ⟨.groupE t n tw, hσ, ⟨rfl, rfl, rfl⟩, hW.finrank_eq hW2⟩
  | primitive t =>
    refine ⟨.primitive t, trivial, rfl, ?_⟩
    rw [h.finrank_eq]
    cases t <;> rfl

/-- `G` has the type `τ` of the compact list. -/
def IsQRTypeOf [FiniteDimensional ℂ V] (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V))
    (τ : QRType) : Prop :=
  finrank ℂ V = 2 * τ.rank ∧ IsCohenOf J G τ.toCohen

/-- **The classification of the finite quaternionic reflection groups, compact form**
([Coh80, Table II], corrected), as an irredundant list `QRType`.

1. Every group with a type is a symplectically irreducible symplectic reflection group.
2. Every symplectically irreducible symplectic reflection group has exactly one type.
3. Two groups with types are conjugate by a unitary transformation commuting with `J` if and
   only if their types are equal. -/
theorem cohen_compact [FiniteDimensional ℂ V] [Nontrivial V] :
    (∀ (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ : QRType), τ.Valid → IsQRTypeOf J G τ →
      IsSymplecticReflectionGroup J G ∧
        IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) ∧
    (∀ G : Subgroup (V ≃ₗᵢ[ℂ] V), IsSymplecticReflectionGroup J G →
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) →
      ∃! τ : QRType, τ.Valid ∧ IsQRTypeOf J G τ) ∧
    (∀ (G G' : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ τ' : QRType), τ.Valid → τ'.Valid →
      IsQRTypeOf J G τ → IsQRTypeOf J G' τ' →
      ((∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G') ↔
        τ = τ')) := by
  have conj : ∀ (G G' : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ τ' : QRType), τ.Valid → τ'.Valid →
      IsQRTypeOf J G τ → IsQRTypeOf J G' τ' →
      ((∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G') ↔
        τ = τ') := fun G G' τ τ' hτ hτ' h h' => by
    rw [(cohen_classification (J := J)).2 G G' _ _ (QRType.valid_toCohen hτ)
      (QRType.valid_toCohen hτ') h.2 h'.2]
    refine ⟨QRType.toCohen_inj hτ hτ' (by have := h.1; have := h'.1; omega), ?_⟩
    rintro rfl
    exact CohenType.equiv_refl _
  refine ⟨fun G τ hτ h => h.2.sound (QRType.valid_toCohen hτ), fun G hG hirr => ?_, conj⟩
  obtain ⟨σ, hσ, h⟩ := (cohen_classification (J := J)).1 G hG hirr
  obtain ⟨τ, hτ, he, hdim⟩ := h.exists_qrType hσ
  refine ⟨τ, ⟨hτ, hdim, h.of_equiv he⟩, fun τ' ⟨hτ', h'⟩ => ?_⟩
  exact ((conj G G τ' τ hτ' hτ h' ⟨hdim, h.of_equiv he⟩).mp
    ⟨1, fun _ => rfl, by ext; simp⟩)

end Equiv

namespace QRType

theorem rank_pos {τ : QRType} (hτ : τ.Valid) : 0 < τ.rank := by
  cases τ with
  | mono n κ => exact hτ.2.1
  | complex c n =>
    obtain ⟨-, hx, hf⟩ := hτ
    cases c with
    | cyclic => exact hx.elim
    | monomial => exact hx.elim
    | rankTwo => change n = 2 at hf; simp [rank, hf]
    | prim t =>
      by_contra h0
      obtain rfl : n = 0 := by simp only [rank] at h0; omega
      cases t <;> simp_all [STClass.Fits, sig]
  | primitive t => cases t <;> simp [rank]
  | _ => simp [rank]

instance nontrivial_qspace {τ : QRType} [Fact τ.Valid] : Nontrivial (QSpace τ.rank) :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by
    rw [finrank_qspace]; have := rank_pos (Fact.out (p := τ.Valid)); omega)

/-- **The models.** The model of a type `τ` of rank `n` is a symplectically irreducible symplectic
reflection group on `ℂ²ⁿ` of type `τ`, with respect to the standard quaternionic structure. In
the standard basis its elements are unitary and symplectic matrices. -/
theorem model_spec {τ : QRType} (hτ : τ.Valid) :
    IsQRTypeOf (stdJ τ.rank) τ.model τ ∧
      IsSymplecticReflectionGroup (stdJ τ.rank) τ.model ∧
      IsSymplecticallyIrreducible (stdJ τ.rank)
        (linMaps (τ.model : Set (QSpace τ.rank ≃ₗᵢ[ℂ] QSpace τ.rank))) ∧
      ∀ g ∈ τ.model, eucMatrix g ∈ Matrix.unitaryGroup (Fin τ.rank ⊕ Fin τ.rank) ℂ ∧
        eucMatrix g ∈ Matrix.symplecticGroup (Fin τ.rank) ℂ := by
  obtain ⟨hG, hirr⟩ := model_sound hτ
  exact ⟨⟨finrank_qspace _, isCohenOf_model hτ⟩, hG, hirr, fun g hg =>
    ⟨eucMatrix_mem_unitaryGroup g, (comm_stdJ_iff g).mp (hG.2.1 g hg)⟩⟩

/-- **Every group of type `τ` on `ℂ²ⁿ` with the standard quaternionic structure is conjugate to the
model of `τ`**, by a unitary transformation commuting with `J`, that is, by a unitary symplectic
matrix. -/
theorem exists_conj_model {n : ℕ} {G : Subgroup (QSpace n ≃ₗᵢ[ℂ] QSpace n)} {τ : QRType}
    (hτ : τ.Valid) (h : IsQRTypeOf (stdJ n) G τ) :
    ∃ hn : τ.rank = n, ∃ w : QSpace n ≃ₗᵢ[ℂ] QSpace n, (∀ x, stdJ n (w x) = w (stdJ n x)) ∧
      (hn ▸ τ.model).map (MulAut.conj w).toMonoidHom = G := by
  have hn : τ.rank = n := by have := h.1; rw [finrank_qspace] at this; omega
  subst hn
  have : Fact τ.Valid := ⟨hτ⟩
  exact ⟨rfl, ((cohen_compact (J := stdJ τ.rank)).2.2 _ _ τ τ hτ hτ (model_spec hτ).1 h).mpr rfl⟩

end QRType

end SymplecticReflectionGroup
