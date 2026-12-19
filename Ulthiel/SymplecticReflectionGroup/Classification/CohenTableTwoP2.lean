/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenTableTwoP

/-!
# Comparison with Cohen's Table II: the row `P₂`

Cohen's root system `P₂` [Coh80, Table II] consists of the vectors `(1, 0)`, `(0, 1)` and
`(1, p)(1 - i)/2` for `p ∈ D₂`, with `H = D₂` and `K = T`. In every quaternionic frame its
reflections generate `pModel A₅`. The reflections with eigenvalues `i, j, k` in the roots of one
axis induce the three involutions with this fixed point, and conjugation by `T` preserves `D₂`.

This is the row `P₂` of the comparison with Cohen's table (`CohenTableTwo`). The verification is
our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/
@[expose] public section

open Module Equiv Quaternion QuaternionicStructure Matrix

namespace SymplecticReflectionGroup

/-- Cohen's vectors `P` of the row `P₂` [Coh80, Table II]: `(1, 0)`, `(0, 1)` and `(1, p)(1 - i)/2`
for `p ∈ D₂`; here `H = D₂` and `K = T`. -/
noncomputable def cohenP2 : Set (Fin 2 → ℍ) :=
  {![1, 0], ![0, 1], cvec 1 cIm, cvec (-1) cIm, cvec qI cIm, cvec (-qI) cIm, cvec qJ cIm,
    cvec (-qJ) cIm, cvec qK cIm, cvec (-qK) cIm}

theorem rhoP2_a_I : rho (cmat (cconj (![1, 0])) qI) =
    spm (inv5 ![0, 2, 1, 4, 3] (by decide)) ![1, 1, -1, 1, -1] := by rho_calc
theorem rhoP2_a_J : rho (cmat (cconj (![1, 0])) qJ) =
    spm (inv5 ![0, 3, 4, 1, 2] (by decide)) ![1, 1, -1, -1, 1] := by rho_calc
theorem rhoP2_a_K : rho (cmat (cconj (![1, 0])) qK) =
    spm (inv5 ![0, 4, 3, 2, 1] (by decide)) ![1, 1, 1, -1, -1] := by rho_calc
theorem rhoP2_f_I : rho (cmat (cconj (![0, 1])) qI) =
    spm (inv5 ![0, 2, 1, 4, 3] (by decide)) ![1, -1, 1, 1, -1] := by rho_calc
theorem rhoP2_f_J : rho (cmat (cconj (![0, 1])) qJ) =
    spm (inv5 ![0, 3, 4, 1, 2] (by decide)) ![1, -1, -1, 1, 1] := by rho_calc
theorem rhoP2_1_I : rho (cmat (cconj (cvec 1 cIm)) qI) =
    spm (inv5 ![2, 1, 0, 4, 3] (by decide)) ![-1, 1, 1, 1, -1] := by rho_calc
theorem rhoP2_1_J : rho (cmat (cconj (cvec 1 cIm)) qJ) =
    spm (inv5 ![4, 1, 3, 2, 0] (by decide)) ![1, 1, -1, 1, -1] := by rho_calc
theorem rhoP2_1_K : rho (cmat (cconj (cvec 1 cIm)) qK) =
    spm (inv5 ![3, 1, 4, 0, 2] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc
theorem rhoP2_n1_I : rho (cmat (cconj (cvec (-1) cIm)) qI) =
    spm (inv5 ![2, 1, 0, 4, 3] (by decide)) ![1, 1, -1, 1, -1] := by rho_calc
theorem rhoP2_n1_J : rho (cmat (cconj (cvec (-1) cIm)) qJ) =
    spm (inv5 ![4, 1, 3, 2, 0] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc
theorem rhoP2_i_I : rho (cmat (cconj (cvec qI cIm)) qI) =
    spm (inv5 ![1, 0, 2, 4, 3] (by decide)) ![-1, 1, 1, 1, -1] := by rho_calc
theorem rhoP2_i_J : rho (cmat (cconj (cvec qI cIm)) qJ) =
    spm (inv5 ![3, 4, 2, 0, 1] (by decide)) ![-1, -1, 1, 1, 1] := by rho_calc
theorem rhoP2_i_K : rho (cmat (cconj (cvec qI cIm)) qK) =
    spm (inv5 ![4, 3, 2, 1, 0] (by decide)) ![-1, 1, 1, -1, 1] := by rho_calc
theorem rhoP2_ni_I : rho (cmat (cconj (cvec (-qI) cIm)) qI) =
    spm (inv5 ![1, 0, 2, 4, 3] (by decide)) ![1, -1, 1, 1, -1] := by rho_calc
theorem rhoP2_ni_J : rho (cmat (cconj (cvec (-qI) cIm)) qJ) =
    spm (inv5 ![3, 4, 2, 0, 1] (by decide)) ![1, -1, 1, -1, 1] := by rho_calc
theorem rhoP2_j_I : rho (cmat (cconj (cvec qJ cIm)) qI) =
    spm (inv5 ![4, 2, 1, 3, 0] (by decide)) ![1, 1, -1, 1, -1] := by rho_calc
theorem rhoP2_j_J : rho (cmat (cconj (cvec qJ cIm)) qJ) =
    spm (inv5 ![2, 4, 0, 3, 1] (by decide)) ![1, -1, -1, 1, 1] := by rho_calc
theorem rhoP2_j_K : rho (cmat (cconj (cvec qJ cIm)) qK) =
    spm (inv5 ![1, 0, 4, 3, 2] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc
theorem rhoP2_nj_I : rho (cmat (cconj (cvec (-qJ) cIm)) qI) =
    spm (inv5 ![4, 2, 1, 3, 0] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc
theorem rhoP2_nj_J : rho (cmat (cconj (cvec (-qJ) cIm)) qJ) =
    spm (inv5 ![2, 4, 0, 3, 1] (by decide)) ![-1, -1, 1, 1, 1] := by rho_calc
theorem rhoP2_k_I : rho (cmat (cconj (cvec qK cIm)) qI) =
    spm (inv5 ![3, 2, 1, 0, 4] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc
theorem rhoP2_k_J : rho (cmat (cconj (cvec qK cIm)) qJ) =
    spm (inv5 ![1, 0, 3, 2, 4] (by decide)) ![1, -1, -1, 1, 1] := by rho_calc
theorem rhoP2_k_K : rho (cmat (cconj (cvec qK cIm)) qK) =
    spm (inv5 ![2, 3, 0, 1, 4] (by decide)) ![1, 1, -1, -1, 1] := by rho_calc
theorem rhoP2_nk_I : rho (cmat (cconj (cvec (-qK) cIm)) qI) =
    spm (inv5 ![3, 2, 1, 0, 4] (by decide)) ![1, 1, -1, -1, 1] := by rho_calc
theorem rhoP2_nk_J : rho (cmat (cconj (cvec (-qK) cIm)) qJ) =
    spm (inv5 ![1, 0, 3, 2, 4] (by decide)) ![-1, 1, -1, 1, 1] := by rho_calc

/-- The unit `k`. -/
noncomputable def ku : ℍˣ := iu * ju

theorem val_iu' : (iu : ℍ) = qI := by rw [val_iu]; rfl
theorem val_ju' : (ju : ℍ) = qJ := rfl
theorem val_ku' : (ku : ℍ) = qK := by
  rw [ku, Units.val_mul, val_iu', val_ju']; ext <;> simp [qI, qJ, qK]

theorem normSq_iu : normSq (iu : ℍ) = 1 := by rw [val_iu']; norm_num [qI, normSq_def']
theorem normSq_ju : normSq (ju : ℍ) = 1 := by rw [val_ju']; norm_num [qJ, normSq_def']
theorem normSq_ku : normSq (ku : ℍ) = 1 := by rw [val_ku']; norm_num [qK, normSq_def']

theorem iu_mem_D2 : iu ∈ dicyclicQ 2 := iu_mem_dicyclicQ
theorem ju_mem_D2 : ju ∈ dicyclicQ 2 := ju_mem_dicyclicQ
theorem ku_mem_D2 : ku ∈ dicyclicQ 2 := (dicyclicQ 2).mul_mem iu_mem_D2 ju_mem_D2

/-- `D₂` is generated by `i` and `j`. -/
theorem dicyclicQ_two_le {G : Subgroup ℍˣ} (hi : iu ∈ G) (hj : ju ∈ G) : dicyclicQ 2 ≤ G := by
  rintro η ⟨c, hc, hη | hη⟩ <;> rcases eq_of_pow_four hc with rfl | rfl | rfl | rfl
  · exact (Units.ext (by rw [hη]; simp) : η = 1) ▸ G.one_mem
  · exact (Units.ext (by rw [hη, Units.val_mul, val_iu']; ext <;> simp [qI]) : η = iu * iu) ▸
      G.mul_mem hi hi
  · exact (Units.ext (by rw [hη, val_iu']; ext <;> simp [qI]) : η = iu) ▸ hi
  · exact (Units.ext (by rw [hη, Units.val_mul, Units.val_mul, val_iu']; ext <;> simp [qI]) :
      η = iu * iu * iu) ▸ G.mul_mem (G.mul_mem hi hi) hi
  · exact (Units.ext (by rw [hη, Units.val_mul, val_iu', val_ju']; ext <;> simp [qI, qJ, qk]) :
      η = iu * ju) ▸ G.mul_mem hi hj
  · exact (Units.ext (by rw [hη, Units.val_mul, val_iu', val_ju']; ext <;> simp [qI, qJ, qk]) :
      η = ju * iu) ▸ G.mul_mem hj hi
  · exact (Units.ext (by rw [hη, Units.val_mul, Units.val_mul, val_ju']; ext <;> simp [qJ, qk]) :
      η = ju * ju * ju) ▸ G.mul_mem (G.mul_mem hj hj) hj
  · exact (Units.ext (by rw [hη, val_ju']; ext <;> simp [qJ, qk]) : η = ju) ▸ hj

/-- `T` normalizes `D₂`. -/
theorem conj_mem_D2 {t η : ℍˣ} (ht : t ∈ cohenT) (hη : η ∈ dicyclicQ 2) :
    t * η * t⁻¹ ∈ dicyclicQ 2 := by
  have hc := commutator_mem_dicyclicQ_two ht (dicyclicQ_two_le_cohenT hη)
  have := (dicyclicQ 2).mul_mem hc hη
  rwa [inv_mul_cancel_right] at this

theorem goodP2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) :
    GoodM (alternatingGroup (Fin 5)) (cmat (cconj x) qI) ∧
      GoodM (alternatingGroup (Fin 5)) (cmat (cconj x) qJ) := by
  simp only [cohenP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_a_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_a_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_f_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_f_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_1_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_1_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_n1_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_n1_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_i_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_i_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_ni_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_ni_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_j_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_j_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_nj_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_nj_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_k_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_k_J⟩⟩
  · exact ⟨⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_nk_I⟩, ⟨_, Perm.mem_alternatingGroup.mpr (by decide), _, by signs, rhoP2_nk_J⟩⟩

theorem goodSub_P2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) :
    ∃ hu : nsq (cconj x) ≠ 0, ∀ t ∈ cohenT, ∀ η ∈ dicyclicQ 2,
      t * η * t⁻¹ ∈ goodSub (alternatingGroup (Fin 5)) hu := by
  have hu : nsq (cconj x) ≠ 0 := by
    simp only [cohenP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [nsq, normSq_def', cconj, cvec, cIm, qI, qJ, qK]
  refine ⟨hu, fun t ht η hη => dicyclicQ_two_le ?_ ?_ (conj_mem_D2 ht hη)⟩
  · exact ⟨normSq_iu, by rw [val_iu']; exact (goodP2 hx).1⟩
  · exact ⟨normSq_ju, by rw [val_ju']; exact (goodP2 hx).2⟩

set_option maxRecDepth 100000 in
/-- The involutions of `{0, …, 4}` with one fixed point. -/
theorem invOne_mem_list {σ : Perm (Fin 5)} (hσ : σ ∈ invOne) : σ ∈ [
  inv5 ![0, 2, 1, 4, 3] (by decide),
  inv5 ![0, 3, 4, 1, 2] (by decide),
  inv5 ![0, 4, 3, 2, 1] (by decide),
  inv5 ![2, 1, 0, 4, 3] (by decide),
  inv5 ![4, 1, 3, 2, 0] (by decide),
  inv5 ![3, 1, 4, 0, 2] (by decide),
  inv5 ![1, 0, 2, 4, 3] (by decide),
  inv5 ![3, 4, 2, 0, 1] (by decide),
  inv5 ![4, 3, 2, 1, 0] (by decide),
  inv5 ![4, 2, 1, 3, 0] (by decide),
  inv5 ![2, 4, 0, 3, 1] (by decide),
  inv5 ![1, 0, 4, 3, 2] (by decide),
  inv5 ![3, 2, 1, 0, 4] (by decide),
  inv5 ![1, 0, 3, 2, 4] (by decide),
  inv5 ![2, 3, 0, 1, 4] (by decide)] := by
  obtain ⟨h2, hm⟩ := hσ
  revert σ
  decide

theorem axisP2_1 : (nsq (cconj (cvec 1 cIm)))⁻¹ • axis (cconj (cvec 1 cIm)) = e5 1 := axisP1_1
theorem axisP2_2 : (nsq (cconj (cvec (-qI) cIm)))⁻¹ • axis (cconj (cvec (-qI) cIm)) = e5 2 := by
  funext l; fin_cases l <;>
    norm_num [axis, e5, Pi.single_apply, nsq, cconj, normSq_def', cvec, cIm, qI]
theorem axisP2_3 : (nsq (cconj (cvec (-qJ) cIm)))⁻¹ • axis (cconj (cvec (-qJ) cIm)) = e5 3 := by
  funext l; fin_cases l <;>
    norm_num [axis, e5, Pi.single_apply, nsq, cconj, normSq_def', cvec, cIm, qJ]
theorem axisP2_4 : (nsq (cconj (cvec (-qK) cIm)))⁻¹ • axis (cconj (cvec (-qK) cIm)) = e5 4 := by
  funext l; fin_cases l <;>
    norm_num [axis, e5, Pi.single_apply, nsq, cconj, normSq_def', cvec, cIm, qK]

namespace OrderThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V] {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

theorem exists_negRefl_P2 {x : Fin 2 → ℍ} (hx : x ∈ cohenP2) (hu : nsq (cconj x) ≠ 0) :
    ∃ g ∈ Subgroup.closure (cohenRefls J a f (cohenSigma cohenP2 cohenT (dicyclicQ 2))),
      rho (qmat J a f g) = negRefl ((nsq (cconj x))⁻¹ • axis (cconj x)) := by
  obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (K := cohenT) hx hu neg_one_mem_dicyclicQ_two
    (by simp)
  exact ⟨g, hg, by rw [e, val_neg_one_units, rho_cmat_neg_one hu]⟩

/-- **Cohen's `P₂`.** In every quaternionic frame, the reflections of Cohen's root system `P₂`
[Coh80, Table II] generate the group `pModel A₅`. -/
theorem reflClosure_cohenP2 :
    Subgroup.closure (cohenRefls J a f (cohenSigma cohenP2 cohenT (dicyclicQ 2))) =
      pModel h hV (alternatingGroup (Fin 5)) := by
  have h10 : ![(1 : ℍ), 0] ∈ cohenP2 := by simp [cohenP2]
  have h01 : ![(0 : ℍ), 1] ∈ cohenP2 := by simp [cohenP2]
  refine h.closure_eq_pModel hV (fun r (hr : r ∈ cohenRefls J a f _) => hr.1)
    (rho_cohenRefls fun x hx => goodSub_P2 hx)
    (neg_mem_of_axes h hV h10 h01 neg_one_mem_dicyclicQ_two) ?_ closure_invOne ?_
  · intro k
    fin_cases k
    · obtain ⟨g, hg, e⟩ := exists_negRefl_P2 h hV h10 (by norm_num [nsq, cconj])
      exact ⟨g, hg, by rw [e, axisP1_0]; rfl⟩
    · obtain ⟨g, hg, e⟩ := exists_negRefl_P2 h hV (x := cvec 1 cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, normSq_def'])
      exact ⟨g, hg, by rw [e, axisP2_1]; rfl⟩
    · obtain ⟨g, hg, e⟩ := exists_negRefl_P2 h hV (x := cvec (-qI) cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, normSq_def'])
      exact ⟨g, hg, by rw [e, axisP2_2]; rfl⟩
    · obtain ⟨g, hg, e⟩ := exists_negRefl_P2 h hV (x := cvec (-qJ) cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qJ, normSq_def'])
      exact ⟨g, hg, by rw [e, axisP2_3]; rfl⟩
    · obtain ⟨g, hg, e⟩ := exists_negRefl_P2 h hV (x := cvec (-qK) cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qK, normSq_def'])
      exact ⟨g, hg, by rw [e, axisP2_4]; rfl⟩
  · intro σ hσ
    have hl := invOne_mem_list hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := ![1, 0]) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := iu) iu_mem_D2 normSq_iu
      rw [val_iu'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_a_I]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := ![1, 0]) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ju) ju_mem_D2 normSq_ju
      rw [val_ju'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_a_J]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := ![1, 0]) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ku) ku_mem_D2 normSq_ku
      rw [val_ku'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_a_K]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec 1 cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := iu) iu_mem_D2 normSq_iu
      rw [val_iu'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_1_I]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec 1 cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ju) ju_mem_D2 normSq_ju
      rw [val_ju'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_1_J]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec 1 cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ku) ku_mem_D2 normSq_ku
      rw [val_ku'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_1_K]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qI cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := iu) iu_mem_D2 normSq_iu
      rw [val_iu'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_i_I]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qI cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ju) ju_mem_D2 normSq_ju
      rw [val_ju'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_i_J]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qI cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ku) ku_mem_D2 normSq_ku
      rw [val_ku'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_i_K]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qJ cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := iu) iu_mem_D2 normSq_iu
      rw [val_iu'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_j_I]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qJ cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ju) ju_mem_D2 normSq_ju
      rw [val_ju'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_j_J]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qJ cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ku) ku_mem_D2 normSq_ku
      rw [val_ku'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_j_K]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qK cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := iu) iu_mem_D2 normSq_iu
      rw [val_iu'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_k_I]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qK cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ju) ju_mem_D2 normSq_ju
      rw [val_ju'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_k_J]⟩; signs
    · obtain ⟨g, hg, e⟩ := exists_rho_of_mem h hV (P := cohenP2) (K := cohenT) (H := dicyclicQ 2) (x := cvec qK cIm) (by simp [cohenP2])
        (by norm_num [nsq, cconj, cvec, cIm, qI, qJ, qK, normSq_def']) (η := ku) ku_mem_D2 normSq_ku
      rw [val_ku'] at e
      refine ⟨g, hg, _, ?_, by rw [e, rhoP2_k_K]⟩; signs

end OrderThree

end SymplecticReflectionGroup
