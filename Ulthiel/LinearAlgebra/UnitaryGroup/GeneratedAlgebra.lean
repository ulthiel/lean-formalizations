/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Density

/-!
# The generated algebra

Let `G` be a closed group of families of unitary block matrices which spans the space of all such families
and whose Lie algebra contains the block diagonal matrices of trace zero for a set of blocks. If every
family has such a block for which the generators have a nonzero diagonal block, then the commutators of
elements of the complexified Lie algebra generate all families of matrices (`derivedAlgebra_eq_top`). This
is [Thi26, Lemma 2.2] for four strands; the case of more strands is
`TensorCategory.BraidingUniversality.BraidTower.derivedAlgebra_eq_top`.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator Pointwise

namespace UnitaryGroup

set_option linter.unusedSectionVars false

/-- The derived algebra is stable under conjugation. -/
theorem conj_mem_derivedAlgebra {𝔸 : Type*} [CStarAlgebra 𝔸] (G : ClosedUnitaryGroup 𝔸) {g Z : 𝔸}
    (hg : g ∈ G.carrier) (hZ : Z ∈ derivedAlgebra G.lieAlgebraC) :
    g * Z * star g ∈ derivedAlgebra G.lieAlgebraC := by
  have hu := G.mem_unitary hg
  have hgg : star g * g = 1 := Unitary.star_mul_self_of_mem hu
  have hgg' : g * star g = 1 := Unitary.mul_star_self_of_mem hu
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨_, G.conj_mem_lieAlgebraC hg hX, _,
      G.conj_mem_lieAlgebraC hg hY, ?_⟩
    calc g * (X * Y - Y * X) * star g = g * X * 1 * Y * star g - g * Y * 1 * X * star g := by
          noncomm_ring
      _ = _ := by rw [← hgg]; noncomm_ring
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hgg']
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) r
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have : g * (x * y) * star g = (g * x * star g) * (g * y * star g) := by
      calc g * (x * y) * star g = g * x * 1 * y * star g := by noncomm_ring
        _ = _ := by rw [← hgg]; noncomm_ring
    rw [this]; exact Subalgebra.mul_mem _ hx hy

theorem star_mem_derivedAlgebra {𝔸 : Type*} [CStarAlgebra 𝔸] (G : ClosedUnitaryGroup 𝔸) {Z : 𝔸}
    (hZ : Z ∈ derivedAlgebra G.lieAlgebraC) : star Z ∈ derivedAlgebra G.lieAlgebraC := by
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨_, star_mem_lieAlgebraC G hY, _, star_mem_lieAlgebraC G hX, ?_⟩
    rw [star_sub, star_mul, star_mul]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add x y _ _ hx hy => rw [star_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [star_mul]; exact Subalgebra.mul_mem _ hy hx

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {adj : ι → ι → Prop} [∀ S T, Decidable (adj S T)]
  {k : ι → Type*} [∀ S, Fintype (k S)] [∀ S, DecidableEq (k S)]

theorem blockMap_mem_derivedAlgebra (G : ClosedUnitaryGroup (Fam (Blocks adj k)))
    (h3 : ∀ S, 3 ≤ Fintype.card (k S))
    (hL : ∀ S, ∀ a b : k S, a ≠ b → unit adj k ⟨S, a⟩ ⟨S, b⟩ ∈ G.lieAlgebraC) (Z : Fam k) :
    blockMap adj k Z ∈ derivedAlgebra G.lieAlgebraC := by
  rw [blockMap_eq_sum]
  exact Subalgebra.sum_mem _ fun S _ => Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.sum_mem _ fun b _ => Subalgebra.smul_mem _
      ((corner G (h3 S) (hL S)).e_mem_derivedAlgebra a b) _

/-- The element of the index set of a block. -/
abbrev mk {S T : ι} (h : adj S T) (a : k S) : Blocks adj k T := ⟨⟨S, h⟩, a⟩

theorem pos_mk {S T : ι} (h : adj S T) (a : k S) : pos (mk h a) = ⟨S, a⟩ := rfl

section Intertwiners

variable {𝓔 : Set (Fam (Blocks adj k))} {S : ι}
  (hu : ∀ a b : k S, unit adj k ⟨S, a⟩ ⟨S, b⟩ ∈ 𝓔) {T R : ι}
  {f : Matrix (Blocks adj k T) (Blocks adj k R) ℂ} (hf : Intertwines 𝓔 T R f)
include hu hf

theorem unit_mul_matrix (a b : k S) (x : Blocks adj k T) (y : Blocks adj k R) (hT : adj S T) :
    (unit adj k ⟨S, a⟩ ⟨S, b⟩ T * f) x y = if pos x = ⟨S, a⟩ then f (mk hT b) y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (mk hT b)]
  · rw [unit_apply]
    by_cases h : pos x = ⟨S, a⟩
    · rw [ite_eq_left h, ite_eq_left ⟨h, rfl⟩, one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1), zero_mul]
  · intro v _ hv
    rw [unit_apply, ite_eq_right, zero_mul]
    exact fun h => hv (pos_injective h.2)
  · simp

theorem matrix_mul_unit (a b : k S) (x : Blocks adj k T) (y : Blocks adj k R) (hR : adj S R) :
    (f * unit adj k ⟨S, a⟩ ⟨S, b⟩ R) x y = if pos y = ⟨S, b⟩ then f x (mk hR a) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (mk hR a)]
  · rw [unit_apply]
    by_cases h : pos y = ⟨S, b⟩
    · rw [ite_eq_left h, ite_eq_left ⟨rfl, h⟩, mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), mul_zero]
  · intro v _ hv
    rw [unit_apply, ite_eq_right, mul_zero]
    exact fun h => hv (pos_injective h.1)
  · simp

/-- An intertwiner maps the block of `S` to the block of `S`. -/
theorem col_eq_zero (hR : adj S R) (b : k S) (x : Blocks adj k T) (hx : pos x ≠ ⟨S, b⟩) :
    f x (mk hR b) = 0 := by
  have h := congrFun (congrFun (hf _ (hu b b)) x) (mk hR b)
  rw [matrix_mul_unit hu hf b b x _ hR, pos_mk, ite_eq_left rfl] at h
  rw [← h, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [unit_apply, ite_eq_right (fun h' => hx h'.1), zero_mul]

theorem row_eq_zero (hT : adj S T) (b : k S) (y : Blocks adj k R) (hy : pos y ≠ ⟨S, b⟩) :
    f (mk hT b) y = 0 := by
  have h := congrFun (congrFun (hf _ (hu b b)) (mk hT b)) y
  rw [unit_mul_matrix hu hf b b _ y hT, pos_mk, ite_eq_left rfl] at h
  rw [h, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [unit_apply, ite_eq_right (fun h' => hy h'.2), mul_zero]

/-- An intertwiner acts by a scalar on the block of `S`. -/
theorem diag_eq (hT : adj S T) (hR : adj S R) (a b : k S) :
    f (mk hT a) (mk hR a) = f (mk hT b) (mk hR b) := by
  have h := congrFun (congrFun (hf _ (hu a b)) (mk hT a)) (mk hR b)
  rw [unit_mul_matrix hu hf a b _ _ hT, matrix_mul_unit hu hf a b _ _ hR,
    pos_mk, pos_mk, ite_eq_left rfl, ite_eq_left rfl] at h
  exact h.symm

end Intertwiners

theorem Intertwines.conj (G : ClosedUnitaryGroup (Fam (Blocks adj k))) {T R : ι}
    {f : Matrix (Blocks adj k T) (Blocks adj k R) ℂ}
    (hf : Intertwines (derivedAlgebra G.lieAlgebraC : Set (Fam (Blocks adj k))) T R f)
    {g : Fam (Blocks adj k)} (hg : g ∈ G.carrier) :
    Intertwines (derivedAlgebra G.lieAlgebraC : Set (Fam (Blocks adj k))) T R
      (g T * f * star (g R)) := by
  intro E hE
  have hu := G.mem_unitary hg
  have hT : ∀ Q, g Q * star (g Q) = 1 := fun Q => congrFun (Unitary.mul_star_self_of_mem hu) Q
  have h := conj_mem_derivedAlgebra G (G.star_mem hg) hE
  rw [star_star] at h
  have h1 := hf _ h
  change star (g T) * E T * g T * f = f * (star (g R) * E R * g R) at h1
  calc E T * (g T * f * star (g R)) = (g T * star (g T)) * E T * g T * f * star (g R) := by
        rw [hT]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = g T * (star (g T) * E T * g T * f) * star (g R) := by simp only [Matrix.mul_assoc]
    _ = g T * f * star (g R) * E R * (g R * star (g R)) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT, Matrix.mul_one]

theorem Intertwines.star (G : ClosedUnitaryGroup (Fam (Blocks adj k))) {T R : ι}
    {f : Matrix (Blocks adj k T) (Blocks adj k R) ℂ}
    (hf : Intertwines (derivedAlgebra G.lieAlgebraC : Set (Fam (Blocks adj k))) T R f) :
    Intertwines (derivedAlgebra G.lieAlgebraC : Set (Fam (Blocks adj k))) R T fᴴ := by
  intro E hE
  have h := congrArg conjTranspose (hf _ (star_mem_derivedAlgebra G hE))
  rw [conjTranspose_mul, conjTranspose_mul] at h
  simp only [Pi.star_apply, star_eq_conjTranspose, conjTranspose_conjTranspose] at h
  exact h.symm

theorem Intertwines.mul {𝓔 : Set (Fam (Blocks adj k))} {T R Q : ι}
    {f : Matrix (Blocks adj k T) (Blocks adj k R) ℂ} {g : Matrix (Blocks adj k R) (Blocks adj k Q) ℂ}
    (hf : Intertwines 𝓔 T R f) (hg : Intertwines 𝓔 R Q g) : Intertwines 𝓔 T Q (f * g) := by
  intro E hE
  rw [← Matrix.mul_assoc, hf E hE, Matrix.mul_assoc, hg E hE, Matrix.mul_assoc]

theorem Intertwines.sub {𝓔 : Set (Fam (Blocks adj k))} {T R : ι}
    {f g : Matrix (Blocks adj k T) (Blocks adj k R) ℂ}
    (hf : Intertwines 𝓔 T R f) (hg : Intertwines 𝓔 T R g) : Intertwines 𝓔 T R (f - g) := by
  intro E hE
  rw [Matrix.mul_sub, Matrix.sub_mul, hf E hE, hg E hE]

theorem Intertwines.smul_one {𝓔 : Set (Fam (Blocks adj k))} {T : ι} (c : ℂ) :
    Intertwines 𝓔 T T (c • (1 : Matrix (Blocks adj k T) (Blocks adj k T) ℂ)) := by
  intro E _
  simp

open scoped ComplexOrder in
/-- **The generated algebra.** This gives [Thi26, Lemma 2.2] for four strands. -/
theorem derivedAlgebra_eq_top (G : ClosedUnitaryGroup (Fam (Blocks adj k)))
    (gens : Set (Fam (Blocks adj k))) (hgens : gens ⊆ G.carrier)
    (hgen : G.carrier ⊆ closure (Submonoid.closure (gens ∪ star gens) : Set (Fam (Blocks adj k))))
    (hspan : Submodule.span ℂ G.carrier = ⊤) (s₁ : Fam k)
    (hs₁ : blockMap adj k s₁ ∈ G.carrier)
    (hconj : ∀ s ∈ gens, ∃ g ∈ G.carrier, s = g * blockMap adj k s₁ * star g) (𝒮 : Set ι)
    (h3 : ∀ S ∈ 𝒮, 3 ≤ Fintype.card (k S))
    (hL : ∀ S ∈ 𝒮, ∀ a b : k S, a ≠ b → unit adj k ⟨S, a⟩ ⟨S, b⟩ ∈ G.lieAlgebraC)
    (hover : ∀ T, ∃ S ∈ 𝒮, ∃ hST : adj S T, ∀ s ∈ gens, ∃ a b : k S, s T (mk hST a) (mk hST b) ≠ 0) :
    derivedAlgebra G.lieAlgebraC = ⊤ := by
  set 𝓔 : Set (Fam (Blocks adj k)) := (derivedAlgebra G.lieAlgebraC : Set (Fam (Blocks adj k))) with h𝓔
  have hu : ∀ S ∈ 𝒮, ∀ a b : k S, unit adj k ⟨S, a⟩ ⟨S, b⟩ ∈ 𝓔 := fun S hS a b =>
    (corner G (h3 S hS) (hL S hS)).e_mem_derivedAlgebra a b
  have hSS : ∀ g ∈ G.carrier, ∀ Q, star (g Q) * g Q = 1 := fun g hg Q =>
    congrFun (Unitary.star_mul_self_of_mem (G.mem_unitary hg)) Q
  have hSS' : ∀ g ∈ G.carrier, ∀ Q, g Q * star (g Q) = 1 := fun g hg Q =>
    congrFun (Unitary.mul_star_self_of_mem (G.mem_unitary hg)) Q
  have hmonG : ∀ g ∈ Submonoid.closure (gens ∪ star gens), g ∈ G.carrier := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hgens hy
      · have := G.star_mem (hgens hy); rwa [star_star] at this
    | one => exact G.one_mem
    | mul _ _ _ _ h1 h2 => exact G.mul_mem h1 h2
  -- a closed condition on the group holds for all families
  have hlin : ∀ W : Submodule ℂ (Fam (Blocks adj k)),
      (∀ g ∈ Submonoid.closure (gens ∪ star gens), g ∈ W) → ∀ Y, Y ∈ W := by
    intro W hW Y
    have hcl : IsClosed (W : Set (Fam (Blocks adj k))) := W.isClosed_of_finiteDimensional
    have h1 : G.carrier ⊆ W := hgen.trans (closure_minimal hW hcl)
    have h2 : Submodule.span ℂ G.carrier ≤ W := Submodule.span_le.mpr h1
    rw [hspan] at h2
    exact h2 Submodule.mem_top
  -- endomorphisms are scalars
  have hdiag : ∀ T f, Intertwines 𝓔 T T f → ∃ c : ℂ, f = c • 1 := by
    intro T f hf
    obtain ⟨S, hS, hST, hov⟩ := hover T
    obtain ⟨a₀⟩ : Nonempty (k S) := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h3 S hS))
    let lam : Matrix (Blocks adj k T) (Blocks adj k T) ℂ → ℂ := fun f => f (mk hST a₀) (mk hST a₀)
    -- the scalar does not change under conjugation with generators
    have hgenlam : ∀ s ∈ gens, ∀ f, Intertwines 𝓔 T T f → lam (s T * f * star (s T)) = lam f := by
      intro s hs f hf
      obtain ⟨a, b, hab⟩ := hov s hs
      have hf' := hf.conj G (hgens hs)
      have e1 : (s T * f * star (s T)) * s T = s T * f := by
        rw [Matrix.mul_assoc, hSS s (hgens hs), Matrix.mul_one]
      have h := congrFun (congrFun e1 (mk hST a)) (mk hST b)
      rw [Matrix.mul_apply, Finset.sum_eq_single (mk hST a), Matrix.mul_apply (M := s T),
        Finset.sum_eq_single (mk hST b)] at h
      · rw [diag_eq (hu S hS) hf' hST hST a a₀, diag_eq (hu S hS) hf hST hST b a₀, mul_comm] at h
        exact mul_left_cancel₀ hab h
      · intro v _ hv
        rw [col_eq_zero (hu S hS) hf hST b v (fun h' => hv (pos_injective h')), mul_zero]
      · simp
      · intro v _ hv
        rw [row_eq_zero (hu S hS) hf' hST a v (fun h' => hv (pos_injective h')), zero_mul]
      · simp
    have hlam : ∀ g ∈ Submonoid.closure (gens ∪ star gens), ∀ f, Intertwines 𝓔 T T f →
        lam (g T * f * star (g T)) = lam f := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with hy | hy
        · exact hgenlam y hy
        · intro f hf
          have hy' : star y ∈ gens := hy
          have hyG := hgens hy'
          have hf' := hf.conj G (G.star_mem hyG)
          rw [star_star] at hf'
          have h := hgenlam (star y) hy' _ hf'
          rw [← h]
          congr 1
          have h1 := hSS _ hyG T
          simp only [Pi.star_apply, star_star] at h1 ⊢
          have h2 := hSS y (by have := G.star_mem hyG; rwa [star_star] at this) T
          calc star (y T) * (y T * f * star (y T)) * y T =
                (star (y T) * y T) * f * (star (y T) * y T) := by noncomm_ring
            _ = f := by rw [h2]; simp
      | one => intro f _; simp
      | mul x y hx hy h1 h2 =>
        intro f hf
        have e : (x * y) T * f * star ((x * y) T) = x T * (y T * f * star (y T)) * star (x T) := by
          rw [Pi.mul_apply, star_mul]; noncomm_ring
        rw [e, h1 _ (hf.conj G (hmonG y hy)), h2 f hf]
    refine ⟨lam f, ?_⟩
    let f₀ := f - lam f • (1 : Matrix (Blocks adj k T) (Blocks adj k T) ℂ)
    have hf₀ : Intertwines 𝓔 T T f₀ := hf.sub (Intertwines.smul_one _)
    have hlam0 : lam f₀ = 0 := by simp [lam, f₀]
    -- `f₀` vanishes on all translates of the block
    let W : Submodule ℂ (Fam (Blocks adj k)) :=
      { carrier := {Y | ∀ x b, (f₀ * Y T) x (mk hST b) = 0}
        add_mem' := by
          intro Y Z hY hZ x b
          rw [Pi.add_apply, Matrix.mul_add, Matrix.add_apply, hY, hZ, add_zero]
        zero_mem' := by intro x b; simp
        smul_mem' := by
          intro c Y hY x b
          rw [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_apply, hY, smul_zero] }
    have hW : ∀ Y, Y ∈ W := by
      refine hlin W fun g hg x b => ?_
      have hgG := hmonG g hg
      have hf' := hf₀.conj G (G.star_mem hgG)
      simp only [Pi.star_apply, star_star] at hf'
      change Intertwines 𝓔 T T (star (g T) * f₀ * g T) at hf'
      have h0 : lam (star (g T) * f₀ * g T) = 0 := by
        rw [← hlam g hg _ hf', ← hlam0]
        congr 1
        calc g T * (star (g T) * f₀ * g T) * star (g T) =
              (g T * star (g T)) * f₀ * (g T * star (g T)) := by noncomm_ring
          _ = f₀ := by rw [hSS' g hgG]; simp
      have e : f₀ * g T = g T * (star (g T) * f₀ * g T) := by
        calc f₀ * g T = (g T * star (g T)) * f₀ * g T := by rw [hSS' g hgG]; simp
          _ = _ := by noncomm_ring
      rw [e, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : pos v = ⟨S, b⟩
      · have : v = mk hST b := pos_injective hv
        rw [this, diag_eq (hu S hS) hf' hST hST b a₀]
        change _ * lam _ = 0
        rw [h0, mul_zero]
      · rw [col_eq_zero (hu S hS) hf' hST b v hv, mul_zero]
    have hf0 : f₀ = 0 := by
      ext x y
      have h := hW (Pi.single T (Matrix.single y (mk hST a₀) 1)) x a₀
      rw [Pi.single_eq_same, Matrix.mul_apply, Finset.sum_eq_single y] at h
      · simpa using h
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    exact sub_eq_zero.mp hf0
  -- an intertwiner which vanishes on the block is zero
  have hzero : ∀ T R f, Intertwines 𝓔 T R f → ∀ S ∈ 𝒮, ∀ hR : adj S R,
      (∀ x b, f x (mk hR b) = 0) → f = 0 := by
    intro T R f hf S hS hR h0
    obtain ⟨a₀⟩ : Nonempty (k S) := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h3 S hS))
    obtain ⟨c, hc⟩ := hdiag R (fᴴ * f) ((hf.star G).mul hf)
    have h := congrFun (congrFun hc (mk hR a₀)) (mk hR a₀)
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun v _ => by rw [h0, mul_zero])] at h
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    rw [← h, zero_smul] at hc
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hc
  refine eq_top_of_intertwines _ (fun E hE => star_mem_derivedAlgebra G hE) hdiag ?_
  intro T R f hTR hf
  -- intertwiners commute with the first generator
  have hcomm : ∀ f, Intertwines 𝓔 T R f →
      blockMap adj k s₁ T * f = f * blockMap adj k s₁ R := by
    intro f hf
    obtain ⟨S, hS, hSR, -⟩ := hover R
    have hf' := (hf.conj G hs₁).sub hf
    have h0 : blockMap adj k s₁ T * f * star (blockMap adj k s₁ R) - f = 0 := by
      refine hzero T R _ hf' S hS hSR fun x b => ?_
      -- the block diagonal matrix of the block of `S`
      let p : Fam (Blocks adj k) := blockMap adj k (Pi.single S 1)
      let q : Fam (Blocks adj k) := blockMap adj k (Pi.single S (s₁ S))
      have hspan : ∀ M : Matrix (k S) (k S) ℂ, blockMap adj k (Pi.single S M) ∈ 𝓔 := by
        intro M
        have e : (Pi.single S M : Fam k) = ∑ a, ∑ b, Pi.single S (Matrix.single a b (M a b)) := by
          conv_lhs => rw [matrix_eq_sum_single M]
          change AddMonoidHom.single (fun S => Matrix (k S) (k S) ℂ) S _ = _
          simp only [map_sum]
          rfl
        rw [e]
        simp only [map_sum, blockMap_single]
        exact Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ =>
          Subalgebra.smul_mem _ (hu S hS a b) _
      have hq : q = blockMap adj k s₁ * p := by
        have e0 : (Pi.single S (s₁ S) : Fam k) = s₁ * Pi.single S 1 := by
          funext Q
          by_cases hQ : Q = S
          · subst hQ; simp
          · simp [Pi.single_eq_of_ne hQ]
        change blockMap adj k _ = _
        rw [e0, map_mul]
      have hq' : q = p * blockMap adj k s₁ := by
        have e0 : (Pi.single S (s₁ S) : Fam k) = Pi.single S 1 * s₁ := by
          funext Q
          by_cases hQ : Q = S
          · subst hQ; simp
          · simp [Pi.single_eq_of_ne hQ]
        change blockMap adj k _ = _
        rw [e0, map_mul]
      have hstarp : star p = p := by
        funext Q
        change star (blockMap adj k _ Q) = blockMap adj k _ Q
        rw [blockMap_apply, star_eq_conjTranspose, blockDiagonal'_conjTranspose]
        congr 1
        funext S'
        by_cases hQ : S'.1 = S
        · obtain ⟨S', hS'⟩ := S'
          simp only at hQ
          subst hQ
          simp
        · simp [Pi.single_eq_of_ne hQ]
      have hp := hf p (hspan 1)
      have hqf := hf q (hspan (s₁ S))
      have hsp : star (blockMap adj k s₁) * p = star q := by
        rw [hq', star_mul, hstarp]
      have e : (blockMap adj k s₁ T * f * star (blockMap adj k s₁ R) - f) * p R = 0 := by
        have h1 : star (blockMap adj k s₁ R) * p R = p R * star (blockMap adj k s₁ R) := by
          have h2 := congrFun hsp R
          have h3 : star q = p * star (blockMap adj k s₁) := by rw [hq, star_mul, hstarp]
          rw [h3] at h2
          exact h2
        have h4 : blockMap adj k s₁ T * p T = q T := (congrFun hq T).symm
        have h5 : p R * blockMap adj k s₁ R = q R := (congrFun hq' R).symm
        have h6 : blockMap adj k s₁ R * star (blockMap adj k s₁ R) = 1 := hSS' _ hs₁ R
        calc _ = blockMap adj k s₁ T * f * (star (blockMap adj k s₁ R) * p R) - f * p R := by
              rw [Matrix.sub_mul, Matrix.mul_assoc (blockMap adj k s₁ T * f)]
          _ = blockMap adj k s₁ T * (f * p R) * star (blockMap adj k s₁ R) - f * p R := by
              rw [h1]; simp only [Matrix.mul_assoc]
          _ = (blockMap adj k s₁ T * p T) * f * star (blockMap adj k s₁ R) - f * p R := by
              rw [← hp]; simp only [Matrix.mul_assoc]
          _ = f * (p R * blockMap adj k s₁ R) * star (blockMap adj k s₁ R) - f * p R := by
              rw [h4, hqf, h5]
          _ = f * p R * (blockMap adj k s₁ R * star (blockMap adj k s₁ R)) - f * p R := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h6, Matrix.mul_one, sub_self]
      have h := congrFun (congrFun e x) (mk hSR b)
      have hpb : p R = ∑ a, unit adj k ⟨S, a⟩ ⟨S, a⟩ R := by
        have e1 : (Pi.single S (1 : Matrix (k S) (k S) ℂ) : Fam k) =
            ∑ a, Pi.single S (Matrix.single a a 1) := by
          have : (1 : Matrix (k S) (k S) ℂ) = ∑ a, Matrix.single a a 1 := by
            rw [Matrix.sum_single_one]
          conv_lhs => rw [this]
          change AddMonoidHom.single (fun S => Matrix (k S) (k S) ℂ) S _ = _
          simp only [map_sum]
          rfl
        change blockMap adj k _ R = _
        rw [e1, map_sum, Finset.sum_apply]
        simp only [blockMap_single, one_smul]
      rw [hpb, Matrix.mul_sum, Matrix.sum_apply, Finset.sum_eq_single b] at h
      · rwa [matrix_mul_unit (hu S hS) hf' b b x _ hSR, pos_mk, ite_eq_left rfl] at h
      · intro a _ ha
        rw [matrix_mul_unit (hu S hS) hf' a a x _ hSR, ite_eq_right]
        intro h'
        exact ha (eq_of_heq (Sigma.mk.inj h').2).symm
      · simp
    have h1 := sub_eq_zero.mp h0
    calc blockMap adj k s₁ T * f = blockMap adj k s₁ T * f *
          (star (blockMap adj k s₁ R) * blockMap adj k s₁ R) := by
          rw [hSS _ hs₁, Matrix.mul_one]
      _ = (blockMap adj k s₁ T * f * star (blockMap adj k s₁ R)) * blockMap adj k s₁ R := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  -- intertwiners commute with all generators
  have hgencomm : ∀ s ∈ gens, s T * f = f * s R := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := hconj s hs
    have hf' := hf.conj G (G.star_mem hg)
    simp only [Pi.star_apply, star_star] at hf'
    change Intertwines 𝓔 T R (star (g T) * f * g R) at hf'
    have h := hcomm _ hf'
    change g T * blockMap adj k s₁ T * star (g T) * f = f * (g R * blockMap adj k s₁ R * star (g R))
    calc _ = g T * (blockMap adj k s₁ T * (star (g T) * f * g R)) * star (g R) := by
          have := hSS' g hg R
          calc _ = g T * blockMap adj k s₁ T * star (g T) * f * (g R * star (g R)) := by
                rw [this, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = (g T * star (g T)) * f * (g R * blockMap adj k s₁ R * star (g R)) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSS' g hg, Matrix.one_mul]
  let W : Submodule ℂ (Fam (Blocks adj k)) :=
    { carrier := {Y | Y T * f = f * Y R}
      add_mem' := by
        intro Y Z hY hZ
        change (Y T + Z T) * f = f * (Y R + Z R)
        rw [Matrix.add_mul, Matrix.mul_add, hY, hZ]
      zero_mem' := by simp
      smul_mem' := by
        intro c Y hY
        change (c • Y T) * f = f * (c • Y R)
        rw [Matrix.smul_mul, Matrix.mul_smul, hY] }
  have hW : ∀ Y, Y ∈ W := by
    refine hlin W fun g hg => ?_
    change g T * f = f * g R
    induction hg using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hgencomm y hy
      · have hy' : star y ∈ gens := hy
        have h := hgencomm _ hy'
        have hyG : y ∈ G.carrier := by have := G.star_mem (hgens hy'); rwa [star_star] at this
        change star (y T) * f = f * star (y R) at h
        calc y T * f = y T * f * (star (y R) * y R) := by rw [hSS y hyG, Matrix.mul_one]
          _ = y T * (f * star (y R)) * y R := by simp only [Matrix.mul_assoc]
          _ = (y T * star (y T)) * f * y R := by rw [← h]; simp only [Matrix.mul_assoc]
          _ = f * y R := by rw [hSS' y hyG, Matrix.one_mul]
    | one => simp
    | mul x y _ _ h1 h2 =>
      change x T * y T * f = f * (x R * y R)
      rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have h := hW (Pi.single T 1)
  change (Pi.single T 1 : Fam (Blocks adj k)) T * f = f * (Pi.single T 1 : Fam (Blocks adj k)) R at h
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hTR), Matrix.one_mul, Matrix.mul_zero] at h
  exact h

end

end UnitaryGroup
