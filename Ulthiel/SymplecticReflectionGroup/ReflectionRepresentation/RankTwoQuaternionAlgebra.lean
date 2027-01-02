/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.PrimitiveQuaternionAlgebra
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CohenEQuaternionAlgebra
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.ExceptionalIsomorphisms
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenGeneratorsP
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoKO3

/-!
# The quaternion algebras of the primitive groups of rank two

There are six symplectic reflection groups of rank two which are primitive over `ℂ`, the groups
`O₁`, `O₂`, `O₃`, `P₁`, `P₂` and `P₃` [Coh80, Table III]. We determine the trace field and the
quaternion algebra of all of them except `O₃`, which is treated in
`GroupOThreeQuaternionAlgebra.lean`:

* `ℚ` and `(-1, -3)` for `O₁` and `O₂`;
* `ℚ` and `(-1, -1)` for `P₁` and `P₂`;
* `ℚ(√2)` and `(-1, -1)` for `P₃`.

For `O₂`, `P₂` and `P₃` the algebras are given in [Neb98, Example 5.2]. Two groups of the same type
are conjugate, so that it suffices to consider the matrix models. Their generators are explicit
`2 × 2` matrices over `ℍ`, and we check that the entries lie in the quaternion algebra.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, Journal of Algebra 64 (1980),
  293–324.
* [Neb98] G. Nebe, *Finite quaternionic matrix groups*, Representation Theory 2 (1998), 106–223.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion Matrix
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ} {α β : K} {u v : ℍ}
  {n : ℕ}

/-! ### Transport to the models -/

theorem isQRTypeOf_model {τ : QRType} (hτ : τ.Valid) : IsQRTypeOf (stdJ τ.rank) τ.model τ :=
  ⟨finrank_qspace _, QRType.isCohenOf_model hτ⟩

/-- The trace field and the quaternion algebra of a group of type `τ` are those of the model. -/
theorem IsQRTypeOf.hasQuaternionAlgebra_of_model {τ : QRType} (hτ : τ.Valid) (h : IsQRTypeOf J G τ)
    (h' : HasQuaternionAlgebra τ.model n K α β) : HasQuaternionAlgebra G n K α β := by
  obtain ⟨w, -, hw⟩ := h.exists_transport_eq hτ (isQRTypeOf_model hτ)
  exact HasQuaternionAlgebra.of_transport w (hw ▸ h')

/-- The matrix of `g` in the standard frame of `ℂ⁴`. -/
noncomputable abbrev stdQmat (g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2) : Matrix (Fin 2) (Fin 2) ℍ :=
  OrderThree.qmat (stdJ 2) (stdFrame 2 0) (stdFrame 2 1) g

theorem frameCoeff_stdFrame (g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2) (j k : Fin 2) :
    (stdJ 2).frameCoeff (stdFrame 2) k (g (stdFrame 2 j)) = stdQmat g j k := by
  rw [stdQmat, OrderThree.qmat, of_apply, frame_std_apply, frame_std_apply]; rfl

/-- The criterion for the models of rank two: the generators have their matrix entries in
`K + K u + K v + K u v` in the standard frame, and `K` is contained in the trace field. -/
theorem hasQuaternionAlgebra_model_four {i : Fin 6} {S : Set (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)}
    (hS : (QRType.primitive (.four i)).model = Subgroup.closure S)
    (h : IsQuatPair α β u v) (hK : ∀ x ∈ K, x.im = 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hent : ∀ g ∈ S, (∀ x, stdJ 2 (g x) = g (stdJ 2 x)) → ∀ j k, stdQmat g j k ∈ h.ring hK)
    (hgen : K ≤ traceField (QRType.primitive (.four i)).model) :
    HasQuaternionAlgebra (QRType.primitive (.four i)).model 2 K α β := by
  have hτ : (QRType.primitive (.four i)).Valid := trivial
  have hm := isQRTypeOf_model hτ
  have := hm.nontrivial hτ
  have := hm.finite hτ
  have hGJ := (hm.2.sound (QRType.valid_toCohen hτ)).1.2.1
  have hSG : S ⊆ (QRType.primitive (.four i)).model := by rw [hS]; exact Subgroup.subset_closure
  refine hasQuaternionAlgebra_of_frame hGJ (hm.isIrreducible hτ trivial) (isFrame_stdFrame 2)
    hK h hα hβ hS.le hSG (fun g hg j k => ?_) hgen
  rw [frameCoeff_stdFrame]
  exact hent g hg (hGJ g (hSG hg)) j k

/-! ### The groups `P₁`, `P₂`, `P₃` -/

theorem stdQmat_eq_of_mem_qGens {Ms : Set (Matrix (Fin 2) (Fin 2) ℍ)}
    (hMs : ∀ M ∈ Ms, M * Mᴴ = 1) {g : QSpace 2 ≃ₗᵢ[ℂ] QSpace 2} (hg : g ∈ qGens Ms) :
    stdQmat g ∈ Ms := by
  obtain ⟨M, hM, rfl⟩ := eq_stdOfMat hMs hg
  rwa [stdQmat, OrderThree.IsQFrame.qmat_ofMat isQFrame_std (finrank_qspace 2)]

theorem smul_mem_ring (h : IsQuatPair α β u v) (hK : ∀ x ∈ K, x.im = 0) {r : ℝ} {q : ℍ}
    (hr : r ∈ realField K) (hq : q ∈ h.ring hK) : r • q ∈ h.ring hK := by
  rw [← Quaternion.coe_mul_eq_smul]; exact mul_mem (coe_mem_ring h hK hr) hq

theorem cmat_mem_ring (h : IsQuatPair α β u v) (hK : ∀ x ∈ K, x.im = 0) {w : Fin 2 → ℍ} {η : ℍ}
    (hw : ∀ i, w i ∈ h.ring hK) (hη : η ∈ h.ring hK) (hn : nsq w ∈ realField K)
    (j k : Fin 2) : cmat w η j k ∈ h.ring hK := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℍ) j k ∈ h.ring hK := by
    by_cases hjk : j = k
    · subst hjk; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne hjk]; exact zero_mem _
  change (1 : Matrix (Fin 2) (Fin 2) ℍ) j k - lmat w (1 - star η) j k ∈ _
  exact sub_mem h1 (smul_mem_ring h hK (inv_mem hn) (mul_mem (mul_mem (h.star_mem hK (hw j))
    (sub_mem (one_mem _) (h.star_mem hK hη))) (hw k)))

theorem qroot_mem_ring (hK : ∀ x ∈ K, x.im = 0) (k : Fin 5) (i : Fin 2) :
    qroot k i ∈ (isQuatPair_I_J (K := K)).ring hK := by
  by_cases h0 : qroot k i = 0
  · rw [h0]; exact zero_mem _
  · refine phQ8_subset_ring hK ?_
    fin_cases k <;> fin_cases i <;> simp_all [qroot, phQ8]

theorem nsq_qroot_mem (k : Fin 5) : nsq (qroot k) ∈ realField K := by
  have h1 : (1 : ℝ) ∈ realField K := one_mem _
  have h2 : (2 : ℝ) ∈ realField K := ofNat_mem _ 2
  have e : nsq (qroot k) = if k = 0 then 1 else 2 := by
    fin_cases k <;> norm_num [qroot, nsq, normSq_def', qI, qJ, qK]
  rw [e]; split_ifs
  exacts [h1, h2]

/-- **The group `P₁`** has the trace field `ℚ` and the quaternion algebra `(-1, -1)`. -/
theorem IsQRTypeOf.hasQuaternionAlgebra_P₁ (h : IsQRTypeOf J G (.primitive (.four 5))) :
    HasQuaternionAlgebra G 2 ⊥ (-1) (-1) := by
  refine h.hasQuaternionAlgebra_of_model (by trivial)
    (hasQuaternionAlgebra_model_four (S := qGens p1Mats) model_four_five_eq_closure isQuatPair_I_J
      im_eq_zero_of_mem_bot neg_one_ne_zero' neg_one_ne_zero' (fun g hg _ j k => ?_) bot_le)
  have h1 := stdQmat_eq_of_mem_qGens (Ms := p1Mats) (by
    rintro M (rfl | rfl)
    · exact cmat_qroot_unitary _ normSq_qK
    · exact cmat_qroot_unitary _ normSq_qI) hg
  rcases h1 with e | e <;> rw [e]
  · exact cmat_mem_ring _ _ (qroot_mem_ring _ _) (phQ8_subset_ring _ (x := qK) (by simp [phQ8]))
      (nsq_qroot_mem _) j k
  · exact cmat_mem_ring _ _ (qroot_mem_ring _ _) (phQ8_subset_ring _ (x := qI) (by simp [phQ8]))
      (nsq_qroot_mem _) j k

/-- **The group `P₂`** has the trace field `ℚ` and the quaternion algebra `(-1, -1)`
[Neb98, Example 5.2]. -/
theorem IsQRTypeOf.hasQuaternionAlgebra_P₂ (h : IsQRTypeOf J G (.primitive (.four 4))) :
    HasQuaternionAlgebra G 2 ⊥ (-1) (-1) := by
  refine h.hasQuaternionAlgebra_of_model (by trivial)
    (hasQuaternionAlgebra_model_four (S := qGens p2Mats) model_four_four_eq_closure isQuatPair_I_J
      im_eq_zero_of_mem_bot neg_one_ne_zero' neg_one_ne_zero' (fun g hg _ j k => ?_) bot_le)
  have h1 := stdQmat_eq_of_mem_qGens (Ms := p2Mats) (by
    rintro M (rfl | rfl | rfl)
    · exact cmat_qroot_unitary _ normSq_qI
    · exact cmat_qroot_unitary _ normSq_qJ
    · exact cmat_qroot_unitary _ normSq_qI) hg
  have hI := phQ8_subset_ring (K := ⊥) im_eq_zero_of_mem_bot (x := qI) (by simp [phQ8])
  have hJ := phQ8_subset_ring (K := ⊥) im_eq_zero_of_mem_bot (x := qJ) (by simp [phQ8])
  rcases h1 with e | e | e <;> rw [e]
  exacts [cmat_mem_ring _ _ (qroot_mem_ring _ _) hI (nsq_qroot_mem _) j k,
    cmat_mem_ring _ _ (qroot_mem_ring _ _) hJ (nsq_qroot_mem _) j k,
    cmat_mem_ring _ _ (qroot_mem_ring _ _) hI (nsq_qroot_mem _) j k]

theorem axisRefl_mem_ring (hK : ∀ x ∈ K, x.im = 0) {z : Fin 5 → ℝ} (hz : ∀ l, z l ∈ realField K)
    (j k : Fin 2) : axisRefl z j k ∈ (isQuatPair_I_J (K := K)).ring hK := by
  have h0 := coe_mem_ring (isQuatPair_I_J (K := K)) hK (hz 0)
  have h1 : zq z ∈ (isQuatPair_I_J (K := K)).ring hK :=
    (mem_ring_I_J_iff hK).mpr ⟨hz 1, hz 2, hz 3, hz 4⟩
  fin_cases j <;> fin_cases k
  exacts [neg_mem h0, neg_mem h1, neg_mem ((isQuatPair_I_J (K := K)).star_mem hK h1), h0]

theorem p3Axes_mem (h2 : √2 ∈ realField K) {z : Fin 5 → ℝ} (hz : z ∈ p3Axes) (l : Fin 5) :
    z l ∈ realField K := by
  have he : ∀ m, e5 m l ∈ realField K := fun m => by
    rw [e5, Pi.single_apply]; split_ifs
    exacts [one_mem _, zero_mem _]
  have h3 : √2 / 2 ∈ realField K := div_mem h2 (ofNat_mem _ 2)
  have hs : ∀ m, shortAxis m l ∈ realField K := fun m =>
    add_mem (mul_mem h3 (he 0)) (mul_mem (neg_mem h3) (he m))
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exacts [he 0, hs 1, hs 2, hs 3, hs 4]

/-- The trace of a map with a given quaternionic matrix. -/
theorem re_add_re_mem_traceField {G : Subgroup (QSpace 2 ≃ₗᵢ[ℂ] QSpace 2)}
    {M : Matrix (Fin 2) (Fin 2) ℍ} (hM : M * Mᴴ = 1) (hG : stdOfMat M hM ∈ G) :
    2 * ((M 0 0).re + (M 1 1).re) ∈ realField (traceField G) := by
  have h1 := trace_mem_traceField hG
  rw [trace_eq_two_mul_sum_re (isFrame_stdFrame 2)
    (OrderThree.IsQFrame.ofMat_comm isQFrame_std (finrank_qspace 2) hM)] at h1
  simp only [frameCoeff_stdFrame, Fin.sum_univ_two, stdQmat,
    OrderThree.IsQFrame.qmat_ofMat isQFrame_std (finrank_qspace 2)] at h1
  exact h1

/-- **The group `P₃`** has the trace field `K = ℚ(√2)` and the quaternion algebra `(-1, -1)`
[Neb98, Example 5.2]. -/
theorem IsQRTypeOf.hasQuaternionAlgebra_P₃ (h : IsQRTypeOf J G (.primitive (.four 3)))
    (hK : ∀ x ∈ K, x.im = 0) (h2 : √2 ∈ realField K)
    (hgen : ∀ F : Subfield ℂ, √2 ∈ realField F → K ≤ F) :
    HasQuaternionAlgebra G 2 K (-1) (-1) := by
  have hMs : ∀ M ∈ axisRefl '' p3Axes, M * Mᴴ = 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact axisRefl_unitary (dot_of_mem_p3Axes hz)
  have hS : (QRType.primitive (.four 3)).model = Subgroup.closure (qGens (axisRefl '' p3Axes)) :=
    model_four_three_eq_closure
  refine h.hasQuaternionAlgebra_of_model (by trivial)
    (hasQuaternionAlgebra_model_four hS isQuatPair_I_J
      hK neg_one_ne_zero' neg_one_ne_zero' (fun g hg _ j k => ?_) (hgen _ ?_))
  · obtain ⟨z, hz, e⟩ := stdQmat_eq_of_mem_qGens hMs hg
    rw [← e]; exact axisRefl_mem_ring hK (p3Axes_mem h2 hz) j k
  · have m1 : axisRefl (e5 0) ∈ axisRefl '' p3Axes := ⟨_, Or.inl rfl, rfl⟩
    have m2 : axisRefl (shortAxis 1) ∈ axisRefl '' p3Axes := ⟨_, Or.inr (Or.inl rfl), rfl⟩
    have hu := unitary_mul (hMs _ m1) (hMs _ m2)
    have h3 := re_add_re_mem_traceField hu (G := (QRType.primitive (.four 3)).model) (by
      rw [hS]
      exact (memC_of_mem m2).mul (memC_of_mem m1) (hMs _ m2) (hMs _ m1) hu)
    have e : √2 = 2 * (((axisRefl (e5 0) * axisRefl (shortAxis 1)) 0 0).re +
        ((axisRefl (e5 0) * axisRefl (shortAxis 1)) 1 1).re) / 2 := by
      have e1 : shortAxis 1 0 = √2 / 2 := by simp [shortAxis, e5]
      have e2 : (e5 0 : Fin 5 → ℝ) 0 = 1 := by simp [e5]
      have e3 : zq (e5 0) = 0 := by ext <;> simp [zq, e5]
      generalize hr : shortAxis 1 0 = r at e1
      simp [axisRefl, e2, e3, hr, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e1]; ring
    rw [e]; exact div_mem h3 (ofNat_mem _ 2)

/-! ### The groups `O₁` and `O₂` -/

open Witting hiding cinner crefl

/-- `√3 i`. -/
noncomputable def sqrtThreeI : ℍ := ⟨0, √3, 0, 0⟩

/-- The quaternions `j` and `√3 i` anticommute and have the squares `-1` and `-3`. -/
theorem isQuatPair_J_sqrtThreeI : IsQuatPair (K := K) (-1) (-3) qJ sqrtThreeI := by
  have h6 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : toQuat (-3 : K) = ((-3 : ℝ) : ℍ) := by
    have : ((3 : K) : ℂ) = 3 := rfl
    simp [toQuat, this]
  have h1 : toQuat (-1 : K) = -1 := by ext <;> simp [toQuat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; ext <;> simp [qJ]
  · rw [h3]
    generalize hr : (-3 : ℝ) = r
    ext <;> simp [sqrtThreeI]
    exact hr
  all_goals ext <;> simp [sqrtThreeI, qJ]

/-- The complex numbers in the quaternion algebra of a pair. -/
noncomputable def complexRing (h : IsQuatPair α β u v) (hK : ∀ x ∈ K, x.im = 0) : Subring ℂ :=
  (h.ring hK).comap (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ).toRingHom

theorem mem_complexRing {h : IsQuatPair α β u v} {hK : ∀ x ∈ K, x.im = 0} {z : ℂ} :
    z ∈ complexRing h hK ↔ (z : ℍ) ∈ h.ring hK := Iff.rfl

theorem conj_mem_complexRing {h : IsQuatPair α β u v} {hK : ∀ x ∈ K, x.im = 0} {z : ℂ}
    (hz : z ∈ complexRing h hK) : conj z ∈ complexRing h hK := by
  rw [mem_complexRing] at hz ⊢
  convert h.star_mem hK hz using 1
  ext <;> simp

/-- The complex numbers in the algebra spanned by `1, j, √3 i, √3 k`. -/
noncomputable abbrev eisRing (hK : ∀ x ∈ K, x.im = 0) : Subring ℂ :=
  complexRing (isQuatPair_J_sqrtThreeI (K := K)) hK

theorem ω_mem_eisRing (hK : ∀ x ∈ K, x.im = 0) : ω ∈ eisRing hK := by
  have e : (ω : ℍ) = ((1 / 2 : ℝ) : ℍ) * (-1 + sqrtThreeI) := by
    generalize hr : (1 / 2 : ℝ) = r
    ext <;> simp [ω, sqrtThreeI] <;> rw [← hr] <;> ring
  rw [eisRing, mem_complexRing, e]
  exact mul_mem (half_mem_ring _ hK) (add_mem (neg_mem (one_mem _))
    ((isQuatPair_J_sqrtThreeI (K := K)).right_mem hK))

theorem line_mem_eisRing (hK : ∀ x ∈ K, x.im = 0) (T : Fin 10) (i : Fin 4) :
    line T i ∈ eisRing hK := by
  have hω := ω_mem_eisRing hK
  fin_cases T <;> fin_cases i <;>
    simp only [line, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    apply_rules [sub_mem, neg_mem, pow_mem, zero_mem, one_mem]

theorem eline_mem_eisRing (hK : ∀ x ∈ K, x.im = 0) (T : Fin 10) (i : Fin 4) :
    eline T i ∈ eisRing hK := by
  have hω := ω_mem_eisRing hK
  have hθ : θ ∈ eisRing hK := add_mem (one_mem _) (mul_mem (ofNat_mem _ 2) hω)
  fin_cases T <;> fin_cases i <;>
    simp only [eline, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    apply_rules [sub_mem, add_mem, neg_mem, pow_mem, zero_mem, one_mem]

theorem cJ_mem_eisRing {hK : ∀ x ∈ K, x.im = 0} {x : Fin 4 → ℂ} (hx : ∀ i, x i ∈ eisRing hK)
    (i : Fin 4) : cJ x i ∈ eisRing hK := by
  have hc : ∀ i, conj (x i) ∈ eisRing hK := fun i => conj_mem_complexRing (hx i)
  fin_cases i
  exacts [neg_mem (hc 1), hc 0, neg_mem (hc 3), hc 2]

/-- The products of the coordinates of a root of `O₂` lie in the quaternion algebra. -/
theorem mul_conj_mem_eisRing (hK : ∀ x ∈ K, x.im = 0) {z : Fin 4 → ℂ} (hz : z ∈ o2Set)
    (k l : Fin 4) : z k * conj (z l) ∈ eisRing hK := by
  have key : ∀ {c : ℂ} {x : Fin 4 → ℂ}, ‖c‖ = 1 → (∀ i, x i ∈ eisRing hK) →
      ((c * (θ / 3)) • x) k * conj (((c * (θ / 3)) • x) l) ∈ eisRing hK := fun {c x} hc hx => by
    have h1 : (c * (θ / 3)) * conj (c * (θ / 3)) = ((1 / 3 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, hc, one_pow, one_mul,
        sq_norm_θ3]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      show c * (θ / 3) * x k * (conj (c * (θ / 3)) * conj (x l)) =
        (c * (θ / 3) * conj (c * (θ / 3))) * (x k * conj (x l)) by ring, h1]
    refine mul_mem ?_ (mul_mem (hx k) (conj_mem_complexRing (hx l)))
    rw [eisRing, mem_complexRing]
    exact coe_mem_ring _ hK (div_mem (one_mem _) (ofNat_mem _ 3))
  rcases hz with ⟨T, c, hc, rfl | rfl⟩ | ⟨T, c, hc, rfl | rfl⟩
  exacts [key hc (line_mem_eisRing hK T), key hc (cJ_mem_eisRing (line_mem_eisRing hK T)),
    key hc (eline_mem_eisRing hK T), key hc (cJ_mem_eisRing (eline_mem_eisRing hK T))]

theorem zreflMatrix_mem_eisRing (hK : ∀ x ∈ K, x.im = 0) {z : Fin 4 → ℂ} (hz : z ∈ o2Set)
    (k l : Fin 2 ⊕ Fin 2) : zreflMatrix ω (qcoords z) k l ∈ eisRing hK := by
  have hω := ω_mem_eisRing hK
  have h1 : ∀ k l, qcoords z k * conj (qcoords z l) ∈ eisRing hK := fun k l => by
    have h2 : ∀ k, ∃ i, qcoords z k = z i := by
      rintro (i | i) <;> fin_cases i
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
    obtain ⟨i, hi⟩ := h2 k
    obtain ⟨j, hj⟩ := h2 l
    rw [hi, hj]; exact mul_conj_mem_eisRing hK hz i j
  have h3 : ∀ k l, stdJFun (qcoords z) k * conj (stdJFun (qcoords z) l) ∈ eisRing hK := by
    have h4 : ∀ k l, conj (qcoords z k) * qcoords z l ∈ eisRing hK := fun k l => by
      rw [mul_comm]; exact h1 l k
    rintro (i | i) (j | j) <;> simp only [stdJFun, Sum.elim_inl, Sum.elim_inr, map_neg,
      Complex.conj_conj, neg_mul, mul_neg]
    exacts [by rw [neg_neg]; exact h4 _ _, neg_mem (h4 _ _), neg_mem (h4 _ _), h4 _ _]
  have h5 : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) k l ∈ eisRing hK := by
    by_cases hkl : k = l
    · subst hkl; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne hkl]; exact zero_mem _
  exact add_mem (add_mem h5 (mul_mem (sub_mem hω (one_mem _)) (h1 k l)))
    (mul_mem (sub_mem (conj_mem_complexRing hω) (one_mem _)) (h3 k l))

theorem mem_ring_of_fst_snd (hK : ∀ x ∈ K, x.im = 0) {q : ℍ} (h1 : fst q ∈ eisRing hK)
    (h2 : snd q ∈ eisRing hK) : q ∈ (isQuatPair_J_sqrtThreeI (K := K)).ring hK := by
  have e : q = (fst q : ℍ) + (snd q : ℍ) * qJ := by ext <;> simp [fst, snd, qJ]
  rw [e]
  exact add_mem h1 (mul_mem h2 ((isQuatPair_J_sqrtThreeI (K := K)).left_mem hK))

/-- **The groups `O₁` and `O₂`** have the trace field `ℚ` and the quaternion algebra `(-1, -3)`. For
`O₂` this is a part of [Neb98, Example 5.2]. -/
theorem IsQRTypeOf.hasQuaternionAlgebra_O₁_O₂ {i : Fin 6} (hi : i = 0 ∨ i = 1)
    (h : IsQRTypeOf J G (.primitive (.four i))) : HasQuaternionAlgebra G 2 ⊥ (-1) (-3) := by
  obtain ⟨S, hS, hS2⟩ : ∃ S : Set (Fin 4 → ℂ), (QRType.primitive (.four i)).model =
      Subgroup.closure {g | ∃ z ∈ S, ∑ i, ‖z i‖ ^ 2 = 1 ∧
        eucMatrix g = zreflMatrix ω (qcoords z)} ∧ S ⊆ o2Set := by
    rcases hi with rfl | rfl
    exacts [⟨_, model_four_zero_eq_closure, Set.subset_union_left⟩,
      ⟨_, model_four_one_eq_closure, subset_rfl⟩]
  refine h.hasQuaternionAlgebra_of_model (by trivial) (hasQuaternionAlgebra_model_four hS
    isQuatPair_J_sqrtThreeI im_eq_zero_of_mem_bot neg_one_ne_zero' neg_three_ne_zero' ?_ bot_le)
  rintro g ⟨z, hz, -, hg⟩ hgJ j k
  have h1 := eucMatrix_eq_qToC hgJ
  rw [hg] at h1
  have h2 := fun a b => zreflMatrix_mem_eisRing (K := ⊥) im_eq_zero_of_mem_bot (hS2 hz) a b
  simp only [h1] at h2
  exact mem_ring_of_fst_snd _ (h2 (.inl k) (.inl j)) (h2 (.inr k) (.inl j))

end SymplecticReflectionGroup
