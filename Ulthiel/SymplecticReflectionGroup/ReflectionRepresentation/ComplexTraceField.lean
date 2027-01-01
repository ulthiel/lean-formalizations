/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.QuaternionForms
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.FieldOfDefinitionComplex
public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacyComplex
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RingOfDefinition
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.UnitaryModel
public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexImprimitiveType

/-!
# The trace field of a complex symplectic reflection group

A symplectically irreducible symplectic reflection group `G` on `V` is *complex* if `V = W ⊕ J W`
for an invariant subspace `W`. We may choose `W` with `J W = Wᗮ`; then `G` acts on `W` as an
irreducible unitary reflection group. The trace of `g ∈ G` on `V` is twice the real part of its
trace on `W`. We show that the trace field of `G` on `V` consists of the real numbers in the field
of definition of the unitary reflection group on `W`
(`SymplecticReflectionGroup.IsInvLagrangian.mem_traceField_iff`).

The proof is our own. Let `K` be the trace field of `G` on `V`. By Schur's lemma, the sum over the
conjugates of `g ∈ G` acts on `W` by a scalar, which is a rational multiple of the trace of `g` on
`W`. Therefore every element `c` of the field of definition is the scalar by which some element `x`
of the `K`-algebra spanned by `G` acts on `W`. If `c` is real, the trace of `x` on `V` is
`c dim V`, and it lies in `K`.
-/

@[expose] public section

open Module End UnitaryGroup ComplexReflectionGroup
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}

/-- An orthonormal basis of a Lagrangian subspace is a quaternionic frame. -/
theorem IsInvLagrangian.isFrame (hW : IsInvLagrangian J G W) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ W) : J.IsFrame fun i => (b i : V) := by
  have h1 : ∀ i j, ⟪(b i : V), b j⟫_ℂ = if i = j then 1 else 0 := fun i j =>
    (orthonormal_iff_ite.mp b.orthonormal) i j
  have h2 : ∀ v ∈ W, ∀ w ∈ W, ⟪v, J w⟫_ℂ = 0 := fun v hv w hw => by
    have : J w ∈ Wᗮ := hW.2 ▸ J.map_mem_mapSubmodule hw
    exact Submodule.mem_orthogonal W _ |>.mp this v hv
  refine ⟨orthonormal_iff_ite.mpr ?_, ?_⟩
  · rintro (i | i) (j | j)
    · show ⟪(b i : V), b j⟫_ℂ = _
      rw [h1]; simp
    · show ⟪(b i : V), J (b j)⟫_ℂ = _
      rw [h2 _ (b i).2 _ (b j).2]; simp
    · show ⟪J (b i : V), b j⟫_ℂ = _
      rw [← inner_conj_symm, h2 _ (b j).2 _ (b i).2]; simp
    · show ⟪J (b i : V), J (b j)⟫_ℂ = _
      rw [J.inner_map_map, h1]; simp [eq_comm]
  · have hb : W = Submodule.span ℂ (Set.range fun i => (b i : V)) := by
      have h3 := congrArg (Submodule.map W.subtype) b.toBasis.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h3
      refine h3.symm.trans ?_
      rfl
    have h4 : W ≤ Submodule.span ℂ (Set.range (J.frameVec fun i => (b i : V))) := by
      conv_lhs => rw [hb]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    rw [← hW.sup, sup_le_iff]
    refine ⟨h4, fun v hv => ?_⟩
    have h5 : J v ∈ W := J.mem_mapSubmodule.mp hv
    rw [hb] at h5
    have h6 : ∀ u ∈ Submodule.span ℂ (Set.range fun i => (b i : V)),
        J u ∈ Submodule.span ℂ (Set.range (J.frameVec fun i => (b i : V))) := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      | zero => rw [J.map_zero]; exact zero_mem _
      | add u w _ _ hu hw => rw [J.map_add]; exact add_mem hu hw
      | smul c u _ hu => rw [J.map_smul]; exact Submodule.smul_mem _ _ hu
    have h7 := h6 _ h5
    rw [J.map_map] at h7
    simpa using neg_mem h7

/-- The trace on `V` of a map which commutes with `J` and maps the Lagrangian subspace `W` into
itself is the sum of its trace on `W` and the complex conjugate of this trace. -/
theorem IsInvLagrangian.trace_eq (hW : IsInvLagrangian J G W) {x : End ℂ V}
    (hxJ : ∀ v, J (x v) = x (J v)) (hxW : ∀ v ∈ W, x v ∈ W) :
    LinearMap.trace ℂ V x = LinearMap.trace ℂ W (x.restrict hxW) +
      conj (LinearMap.trace ℂ W (x.restrict hxW)) := by
  have hb := hW.isFrame (stdOrthonormalBasis ℂ W)
  rw [LinearMap.trace_eq_sum_inner _ hb.basis, Fintype.sum_sum_type,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ W), map_sum]
  simp only [hb.coe_basis, QuaternionicStructure.frameVec, Sum.elim_inl, Sum.elim_inr,
    ← hxJ, J.inner_map_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_conj_symm]; rfl

/-- The trace of `g ∈ G` on `V` is the sum of its trace on `W` and the complex conjugate of this
trace. -/
theorem IsInvLagrangian.trace_linMap (hW : IsInvLagrangian J G W)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {g : stab W} (hg : g.1 ∈ G) :
    LinearMap.trace ℂ V (linMap g.1) = LinearMap.trace ℂ W (linMap (restrictHom W g)) +
      conj (LinearMap.trace ℂ W (linMap (restrictHom W g))) := by
  rw [hW.trace_eq (x := linMap g.1) (hGJ g.1 hg) fun v hv => hW.1 g.1 hg ⟨v, hv, rfl⟩]
  have : (linMap g.1).restrict (fun v hv => hW.1 g.1 hg ⟨v, hv, rfl⟩) =
      linMap (restrictHom W g) := LinearMap.ext fun v => Subtype.ext (coe_restrictHom W g v).symm
  rw [this]

/-- The traces of `G` on `V` are real. -/
theorem IsInvLagrangian.im_eq_zero_of_mem_traceField (hW : IsInvLagrangian J G W)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) : ∀ x ∈ traceField G, x.im = 0 := by
  refine im_eq_zero_of_mem_closure ?_
  rintro _ ⟨g, hg, rfl⟩
  have hs : g ∈ stab W := mem_stab_of_forall_mem fun v hv => hW.1 g hg ⟨v, hv, rfl⟩
  rw [hW.trace_linMap hGJ (g := ⟨g, hs⟩) hg, Complex.add_conj]
  simp

/-- For every `c` in the field of definition of the restriction of `G` to `W`, the algebra spanned
by `G` over its trace field contains an element which acts on `W` as the scalar `c`. -/
theorem IsInvLagrangian.exists_mem_spanAlg_eq_smul [Finite G] [Nontrivial V]
    (hW : IsInvLagrangian J G W)
    (hirr : IsIrreducible (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W)))) {c : ℂ}
    (hc : c ∈ fieldOfDefinition (restrictGroup G W)) :
    ∃ x ∈ spanAlg (traceField G) G, ∀ v ∈ W, x v = c • v := by
  have hn : finrank ℂ W ≠ 0 := by
    have h1 := hW.finrank_eq
    have h2 := finrank_pos (R := ℂ) (M := V)
    omega
  have : Nontrivial W := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have hs : ∀ g ∈ G, g ∈ stab W := fun g hg =>
    mem_stab_of_forall_mem fun v hv => hW.1 g hg ⟨v, hv, rfl⟩
  have := Fintype.ofFinite G
  have hA : ∀ {x : End ℂ V}, x ∈ spanAlg (traceField G) G → ∀ v ∈ W, x v ∈ W :=
    fun hx _ hv => apply_mem_of_mem_spanAlg hW.1 hx hv
  let A : Subalgebra (traceField G) ℂ :=
    { carrier := {c | ∃ x ∈ spanAlg (traceField G) G, ∀ v ∈ W, x v = c • v}
      mul_mem' := by
        rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
        exact ⟨x * y, mul_mem hx hy, fun v hv => by
          rw [mul_apply_eq_comp, hyb v hv, map_smul, hxa v hv, smul_smul, mul_comm]⟩
      add_mem' := by
        rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
        exact ⟨x + y, add_mem hx hy, fun v hv => by
          rw [LinearMap.add_apply, hxa v hv, hyb v hv, add_smul]⟩
      algebraMap_mem' := fun r => ⟨_, Subalgebra.algebraMap_mem _ r, fun v _ => rfl⟩ }
  have htc : ∀ a b : W ≃ₗᵢ[ℂ] W, LinearMap.trace ℂ W (linMap (a * b * a⁻¹)) =
      LinearMap.trace ℂ W (linMap b) := fun a b => LinearMap.trace_conj' (linMap b) a.toLinearEquiv
  -- the sum over the conjugates of `g`
  have key : ∀ g : stab W, g.1 ∈ G →
      LinearMap.trace ℂ W (linMap (restrictHom W g)) ∈ A := fun g hg => by
    set z : End ℂ V := ∑ h : G, linMap (h.1 * g.1 * h.1⁻¹)
    have hz : z ∈ spanAlg (traceField G) G := sum_mem fun h _ =>
      linMap_mem_spanAlg (G.mul_mem (G.mul_mem h.2 hg) (G.inv_mem h.2))
    have hzW : ∀ v ∈ W, z v ∈ W := hA hz
    obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr (f := z.restrict hzW) (by
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨k, hkG, rfl⟩ := mem_restrictGroup.mp hk
      refine LinearMap.ext fun v => Subtype.ext ?_
      show z (restrictHom W k v : V) = ((restrictHom W k (z.restrict hzW v) : W) : V)
      rw [coe_restrictHom, coe_restrictHom]
      show z (k.1 v) = k.1 (z v)
      simp only [z, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨k.1, hkG⟩ : G)⁻¹) _ _ fun h => ?_
      have e : h.1 * g.1 * h.1⁻¹ * k.1 =
          k.1 * ((k.1⁻¹ * h.1) * g.1 * (k.1⁻¹ * h.1)⁻¹) := by group
      exact congrArg (fun f : V ≃ₗᵢ[ℂ] V => f v) e)
    have h1 : LinearMap.trace ℂ W (z.restrict hzW) = c * finrank ℂ W := by
      rw [show z.restrict hzW = c • LinearMap.id from LinearMap.ext hc, map_smul,
        LinearMap.trace_id, smul_eq_mul]
    have h2 : LinearMap.trace ℂ W (z.restrict hzW) =
        Fintype.card G * LinearMap.trace ℂ W (linMap (restrictHom W g)) := by
      have : z.restrict hzW = ∑ h : G, linMap (restrictHom W ⟨h.1, hs _ h.2⟩ * restrictHom W g *
          (restrictHom W ⟨h.1, hs _ h.2⟩)⁻¹) := by
        refine LinearMap.ext fun v => Subtype.ext ?_
        rw [LinearMap.sum_apply, Submodule.coe_sum]
        show z v = _
        simp only [z, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [linMap_apply, linMap_apply, ← map_inv, ← map_mul, ← map_mul, coe_restrictHom]; rfl
      rw [this, map_sum, Finset.sum_congr rfl fun h _ => htc _ _,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcA : c ∈ A := ⟨z, hz, fun v hv => congrArg Subtype.val (hc ⟨v, hv⟩)⟩
    have h3 : LinearMap.trace ℂ W (linMap (restrictHom W g)) =
        ((finrank ℂ W : ℂ) * (Fintype.card G : ℂ)⁻¹) * c := by
      have : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have h4 := h2.symm.trans h1
      field_simp
      linear_combination h4
    rw [h3]
    refine mul_mem ?_ hcA
    have h4 : ((finrank ℂ W : ℂ) * (Fintype.card G : ℂ)⁻¹) ∈ traceField G :=
      mul_mem (natCast_mem _ _) (inv_mem (natCast_mem _ _))
    exact A.algebraMap_mem ⟨_, h4⟩
  show c ∈ A
  induction hc using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := mem_restrictGroup.mp hk
    exact key g hg
  | one => exact one_mem A
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | inv x hx' hx =>
    have h1 : IsAlgebraic ℚ x :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp (isAlgebraic_of_mem_fieldOfDefinition hx')
    have h2 : IsAlgebraic (traceField G) x := h1.tower_top (traceField G)
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) h2
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- **The trace field of a complex group.** Let `G` be a finite group of unitary transformations of
`V ≠ 0` which commute with `J`. Let `W` be an invariant subspace with `J W = Wᗮ` on which `G` acts
irreducibly. The trace field of `G` on `V` consists of the real numbers in the field of definition
of the restriction of `G` to `W`. -/
theorem IsInvLagrangian.mem_traceField_iff [Finite G] [Nontrivial V] (hW : IsInvLagrangian J G W)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsIrreducible (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W)))) {c : ℂ} :
    c ∈ traceField G ↔ c ∈ fieldOfDefinition (restrictGroup G W) ∧ c.im = 0 := by
  have hre := hW.im_eq_zero_of_mem_traceField hGJ
  constructor
  · refine fun hc => ⟨?_, hre c hc⟩
    refine (Subfield.closure_le.mpr ?_ : traceField G ≤ _) hc
    rintro _ ⟨g, hg, rfl⟩
    have hs : g ∈ stab W := mem_stab_of_forall_mem fun v hv => hW.1 g hg ⟨v, hv, rfl⟩
    have h1 := trace_mem_fieldOfDefinition (mem_restrictGroup.mpr ⟨⟨g, hs⟩, hg, rfl⟩ :
      restrictHom W ⟨g, hs⟩ ∈ restrictGroup G W)
    rw [hW.trace_linMap hGJ (g := ⟨g, hs⟩) hg]
    exact add_mem h1 (star_mem_fieldOfDefinition h1)
  · rintro ⟨hc, him⟩
    obtain ⟨x, hx, hxc⟩ := hW.exists_mem_spanAlg_eq_smul hirr hc
    have h1 := trace_mem_of_mem_spanAlg (fun g hg => trace_mem_traceField hg) hx
    have hxW : ∀ v ∈ W, x v ∈ W := fun v hv => by rw [hxc v hv]; exact W.smul_mem _ hv
    rw [hW.trace_eq (fun v => map_comm_of_mem_spanAlg hre hGJ hx v) hxW,
      show x.restrict hxW = c • LinearMap.id from
        LinearMap.ext fun v => Subtype.ext (hxc v v.2), map_smul, LinearMap.trace_id, smul_eq_mul,
      map_mul, Complex.conj_eq_iff_im.mpr him, Complex.conj_natCast] at h1
    have hn : (finrank ℂ W : ℂ) ≠ 0 := by
      have h1 := hW.finrank_eq
      have h2 := finrank_pos (R := ℂ) (M := V)
      exact_mod_cast (by omega : finrank ℂ W ≠ 0)
    have h2 : c = (c * finrank ℂ W + c * finrank ℂ W) / (2 * finrank ℂ W) := by field_simp; ring
    rw [h2]
    exact div_mem h1 (mul_mem (ofNat_mem _ 2) (natCast_mem _ _))

end SymplecticReflectionGroup
