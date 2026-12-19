/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Monomial
public import Ulthiel.ComplexReflectionGroup.Classification.Imprimitive

/-!
# Imprimitive symplectic reflection groups

Let `G` be a symplectically irreducible symplectic reflection group for a quaternionic structure
`J` on `V`, and let `𝒲` be a system of imprimitivity for `G` consisting of quaternionic, that is
`J`-stable, subspaces. If `𝒲` has at least three members, then `G = G(K, H)` with respect to a
quaternionic frame of unit vectors in the lines of `𝒲`, for groups `H ≤ K` of unit quaternions
with `[K, K] ≤ H` (`SymplecticReflectionGroup.eq_monomialGroup`) [Coh80, Theorem 2.9]. The proof
has the following steps:

1. `G` acts transitively on `𝒲`, and every `W ∈ 𝒲` is a quaternionic line: some symplectic
   reflection `r` moves `W`, so `W` meets the fixed space of `r`, of codimension `2`, trivially.
2. The lines are pairwise orthogonal. The sum `S` of the orthogonal projections onto the lines is
   symmetric and commutes with `G` and with `J`, so `S = c` by Schur's lemma for symplectically
   irreducible groups. For `x ∈ W`, `(c - 1) x = ∑_{U ≠ W} P_U x` lies in `W` and in the sum of
   the other lines, so it vanishes; hence `c = 1` and `P_U x = 0` for `U ≠ W`.
3. Unit vectors in the lines form a quaternionic frame.
4. A symplectic reflection either fixes every line and acts as `diag(1, …, h, …, 1)`, or it
   interchanges two lines `U, U'`, maps `e U ↦ x e U'`, `e U' ↦ x⁻¹ e U` and fixes the other
   lines pointwise. The root plane of `r` is the quaternionic line through `e U - r (e U)`;
   comparing coordinates in `(1 - r) (e U') ∈ ℍ (e U - r (e U))` gives the inverse.
5. After rescaling the frame, every permutation of the lines is realized by an element of `G`
   permuting the frame vectors, as for unitary reflection groups.
6. `H` consists of the `h` with `diag(h, 1, …, 1) ∈ G` and `K` of the `x` with
   `diag(x, y, 1, …, 1) ∈ G` for some `y`. Then `diag(x, x⁻¹, 1, …) ∈ G` for `x ∈ K`, and with a
   third line the commutator of `diag(a, a⁻¹, 1, …)` and `diag(b, 1, b⁻¹, …)` gives
   `[K, K] ≤ H`. Every symplectic reflection lies in `G(K, H)`, and every diagonal element of
   `G(K, H)` is a product of elements `diag(k⁻¹, …, k, …)` and `diag(h, 1, …, 1)` of `G`.

[Coh80] refers to the complex case [Coh76] for these steps. We cannot use Schur's lemma over `ℂ`,
since `G` need not act irreducibly on `V`; the symmetric operator `S` has a real eigenvalue, whose
eigenspace is `J`-stable.

Used for the imprimitive groups of rank at least three in the classification
(`SymplecticReflectionGroup.classification`).

## References

* [Coh76] A. M. Cohen, *Finite complex reflection groups*, Ann. Sci. École Norm. Sup. (4) 9
  (1976), 379–436.
* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- **Schur's lemma for symplectically irreducible groups.** A symmetric linear map commuting
with `J` and with a symplectically irreducible set of linear maps is a real scalar. -/
theorem exists_eq_smul_of_isSymplecticallyIrreducible [FiniteDimensional ℂ V] [Nontrivial V]
    {S : Set (End ℂ V)} (hirr : IsSymplecticallyIrreducible J S) {T : End ℂ V}
    (hT : T.IsSymmetric) (hTJ : ∀ x, T (J x) = J (T x)) (hTS : ∀ g ∈ S, Commute T g) :
    ∃ c : ℝ, ∀ v, T v = (c : ℂ) • v := by
  have hpos : 0 < finrank ℂ V := Module.finrank_pos
  set c := hT.eigenvalues rfl ⟨0, hpos⟩
  have hc := hT.hasEigenvalue_eigenvalues rfl ⟨0, hpos⟩
  set E := T.eigenspace (c : ℂ)
  have hEJ : J.IsStable E := by
    intro x hx
    rw [mem_eigenspace_iff] at hx ⊢
    rw [hTJ, hx, J.map_smul]
    simp
  have hES : ∀ g ∈ S, E.map g ≤ E := by
    rintro g hg _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff] at hx
    rw [mem_eigenspace_iff, ← mul_apply_eq_comp, (hTS g hg).eq, mul_apply_eq_comp, hx,
      map_smul]
  refine ⟨c, fun v => ?_⟩
  rcases hirr E hEJ hES with h | h
  · exact absurd h (hasEigenvalue_iff.mp (by simpa using hc))
  · exact mem_eigenspace_iff.mp (h ▸ Submodule.mem_top : v ∈ E)

/-- The orthogonal projection onto a `J`-stable subspace commutes with `J`. -/
theorem starProjection_map_J [FiniteDimensional ℂ V] {U : Submodule ℂ V} (hU : J.IsStable U)
    (x : V) : U.starProjection (J x) = J (U.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hU _ (U.starProjection_apply_mem x))
    fun u hu => ?_
  rw [← J.toLinearMap.map_sub]
  -- `⟪J y, u⟫ = -⟪J u, y⟫` and `y = x - P x ⊥ U`.
  have h := J.inner_map_map (J u) (x - U.starProjection x)
  rw [J.map_map, inner_neg_left] at h
  rw [← inner_conj_symm, ← neg_neg (⟪u, J _⟫_ℂ), h]
  rw [Submodule.inner_left_of_mem_orthogonal (hU u hu) (U.sub_starProjection_mem_orthogonal x)]
  simp

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}

/-- A symplectically irreducible group acts transitively on a system of imprimitivity of
quaternionic subspaces. -/
theorem exists_map_eq (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) : ∃ g ∈ G, W.map (linMap g) = W' := by
  by_contra! hne
  set O := {U | ∃ g ∈ G, W.map (linMap g) = U}
  have hO : O ⊆ 𝒲 \ {W'} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hW, hne g hg⟩
  have hWO : W ≤ sSup O := le_sSup ⟨1, G.one_mem, ComplexReflectionGroup.map_linMap_one W⟩
  have hinv : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), (sSup O).map f ≤ sSup O := by
    rintro _ ⟨h, hh, rfl⟩
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [← Submodule.map_le_iff_le_comap, ← map_linMap_mul]
    exact le_sSup ⟨h * g, G.mul_mem hh hg, rfl⟩
  have hOJ : J.IsStable (sSup O) := J.isStable_sSup fun U hU => h𝒲J U (hO hU).1
  rcases hirr (sSup O) hOJ hinv with h | h
  · exact h𝒲.bot_notMem (le_bot_iff.mp (h ▸ hWO) ▸ hW)
  · have hdis : Disjoint W' ⊤ := h ▸ (h𝒲.sSupIndep hW').mono_right (sSup_le_sSup hO)
    exact h𝒲.bot_notMem (disjoint_top.mp hdis ▸ hW')

/-- If every symplectic reflection of `G` maps `W` onto `W`, then so does every element of `G`. -/
theorem map_eq_of_forall_isSymplecticReflection (hG : IsSymplecticReflectionGroup J G)
    (W : Submodule ℂ V)
    (h : ∀ r ∈ G, IsSymplecticReflection (linMap r) → W.map (linMap r) = W) :
    ∀ g ∈ G, W.map (linMap g) = W := by
  let K : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {g | W.map (linMap g) = W}
      one_mem' := ComplexReflectionGroup.map_linMap_one W
      mul_mem' := by
        intro g h hg hh
        change W.map (linMap (g * h)) = W
        rw [map_linMap_mul, show W.map (linMap h) = W from hh, show W.map (linMap g) = W from hg]
      inv_mem' := by
        intro g hg
        change W.map (linMap g) = W at hg
        change W.map (linMap g⁻¹) = W
        conv_lhs => rw [← hg]
        rw [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one] }
  have hle : G ≤ K := by
    rw [← hG.2.2]
    exact (Subgroup.closure_le K).mpr fun r ⟨hrG, hr⟩ => h r hrG hr
  exact fun g hg => hle hg

variable [FiniteDimensional ℂ V]

/-- **The members of a system of imprimitivity are quaternionic lines** [Coh80, proof of
Theorem 2.9]. -/
theorem finrank_eq_two (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {W : Submodule ℂ V} (hW : W ∈ 𝒲) : finrank ℂ W = 2 := by
  obtain ⟨W', hW', hne⟩ := h𝒲.nontrivial.exists_ne W
  obtain ⟨g, hg, hgW⟩ := exists_map_eq hirr h𝒲 h𝒲J hW hW'
  obtain ⟨r, hrG, hr, hrW⟩ : ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧
      W.map (linMap r) ≠ W := by
    by_contra! hall
    exact hne (hgW ▸ map_eq_of_forall_isSymplecticReflection hG W hall g hg)
  have hdis : Disjoint W (W.map (linMap r)) :=
    h𝒲.sSupIndep.pairwiseDisjoint hW (ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW) hrW.symm
  set K := LinearMap.ker (1 - linMap r)
  have hK : finrank ℂ K + 2 = finrank ℂ V := by
    have := LinearMap.finrank_range_add_finrank_ker (1 - linMap r)
    have h1 : finrank ℂ (LinearMap.range (1 - linMap r)) = 2 := hr.2
    change finrank ℂ (LinearMap.ker (1 - linMap r)) + 2 = finrank ℂ V
    omega
  have hWK : W ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxW, hxK⟩
    have hrx : r x = x := by
      have := LinearMap.mem_ker.mp hxK
      rw [LinearMap.sub_apply, one_apply_eq_self, linMap_apply, sub_eq_zero] at this
      exact this.symm
    have : x ∈ W.map (linMap r) := ⟨x, hxW, by rw [linMap_apply, hrx]⟩
    exact (Submodule.disjoint_def.mp hdis) x hxW this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
  rw [hWK, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (W ⊔ K)
  have h3 := J.two_le_finrank (h𝒲J W hW) (fun h => h𝒲.bot_notMem (h ▸ hW))
  omega

/-- **The lines of a system of imprimitivity are pairwise orthogonal.** -/
theorem isOrtho_of_mem (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) (hne : W ≠ W') : W ⟂ W' := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  -- The sum `S` of the orthogonal projections onto the lines.
  let S : End ℂ V := ∑ U : 𝒲, ((U : Submodule ℂ V).starProjection : End ℂ V)
  have hS : ∀ x, S x = ∑ U : 𝒲, (U : Submodule ℂ V).starProjection x := fun x => by
    simp [S]
  have hSsymm : S.IsSymmetric := by
    intro x y
    simp only [hS, sum_inner, inner_sum, Submodule.inner_starProjection_left_eq_right]
  have hSJ : ∀ x, S (J x) = J (S x) := fun x => by
    rw [hS, hS, map_sum]
    exact Finset.sum_congr rfl fun U _ => starProjection_map_J (h𝒲J U U.2) x
  have hcomm : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute S f := by
    rintro _ ⟨g, hg, rfl⟩
    let σ : 𝒲 ≃ 𝒲 :=
      { toFun := fun U => ⟨(U : Submodule ℂ V).map (linMap g),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 hg U.2⟩
        invFun := fun U => ⟨(U : Submodule ℂ V).map (linMap g⁻¹),
          ComplexReflectionGroup.map_mem_of_mem h𝒲 (G.inv_mem hg) U.2⟩
        left_inv := fun U => Subtype.ext (by
          change (((U : Submodule ℂ V).map (linMap g)).map (linMap g⁻¹)) = U
          rw [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one])
        right_inv := fun U => Subtype.ext (by
          change (((U : Submodule ℂ V).map (linMap g⁻¹)).map (linMap g)) = U
          rw [← map_linMap_mul, mul_inv_cancel, ComplexReflectionGroup.map_linMap_one]) }
    ext x
    change S (g x) = g (S x)
    rw [hS, hS, map_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun U _ => ?_
    change ((U : Submodule ℂ V).map (linMap g)).starProjection (g x) = _
    rw [starProjection_map_linMap]
    simp [LinearIsometryEquiv.coe_inv]
  have : Nontrivial V := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    exact ⟨⟨y, 0, hy0⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isSymplecticallyIrreducible hirr hSsymm hSJ hcomm
  -- For `x ∈ U₀`, `(c - 1) x = ∑_{U ≠ U₀} P_U x`.
  have hsplit : ∀ U₀ : 𝒲, ∀ x ∈ (U₀ : Submodule ℂ V),
      ((c : ℂ) - 1) • x = ∑ U ∈ Finset.univ.erase U₀, (U : Submodule ℂ V).starProjection x := by
    intro U₀ x hx
    have := hc x
    rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ U₀),
      Submodule.starProjection_eq_self_iff.mpr hx] at this
    rw [sub_smul, one_smul, ← this]
    abel
  -- A vector of `U₀` in the sum of the other lines vanishes.
  have hdisj : ∀ U₀ : 𝒲, ∀ (s : Finset 𝒲), U₀ ∉ s → ∀ x ∈ (U₀ : Submodule ℂ V),
      ∀ y : 𝒲 → V, (∀ U : 𝒲, y U ∈ (U : Submodule ℂ V)) → x = ∑ U ∈ s, y U → x = 0 := by
    intro U₀ s hs x hx y hy hxy
    have hmem : x ∈ sSup (𝒲 \ {(U₀ : Submodule ℂ V)}) := by
      rw [hxy]
      refine Submodule.sum_mem _ fun (U : 𝒲) (hU : U ∈ s) => ?_
      have hne' : (U : Submodule ℂ V) ∉ ({(U₀ : Submodule ℂ V)} : Set (Submodule ℂ V)) := by
        intro h
        have : U = U₀ := Subtype.ext h
        exact hs (this ▸ hU)
      exact le_sSup (show (U : Submodule ℂ V) ∈ 𝒲 \ {(U₀ : Submodule ℂ V)} from ⟨U.2, hne'⟩)
        (hy U)
    exact (Submodule.disjoint_def.mp (h𝒲.sSupIndep U₀.2)) x hx hmem
  set U₀ : 𝒲 := ⟨W, hW⟩
  set U₁ : 𝒲 := ⟨W', hW'⟩
  have hU₀₁ : U₁ ≠ U₀ := fun h => hne (congrArg Subtype.val h).symm
  -- `c = 1`.
  have hc1 : (c : ℂ) - 1 = 0 := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    have := hdisj U₀ (Finset.univ.erase U₀) (Finset.notMem_erase _ _) (((c : ℂ) - 1) • y)
      (Submodule.smul_mem _ _ hy) (fun U => (U : Submodule ℂ V).starProjection y)
      (fun U => Submodule.starProjection_apply_mem _ y) (hsplit U₀ y hy)
    exact (smul_eq_zero.mp this).resolve_right hy0
  -- `P_{W'} x = 0` for `x ∈ W`.
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx x' hx'
  have hP : (W' : Submodule ℂ V).starProjection x = 0 := by
    have h0 := hsplit U₀ x hx
    rw [hc1, zero_smul] at h0
    have hU₁mem : U₁ ∈ Finset.univ.erase U₀ := Finset.mem_erase.mpr ⟨hU₀₁, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hU₁mem] at h0
    refine hdisj U₁ ((Finset.univ.erase U₀).erase U₁) (Finset.notMem_erase _ _) _
      (Submodule.starProjection_apply_mem _ x)
      (fun U => -(U : Submodule ℂ V).starProjection x)
      (fun U => Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ x)) ?_
    rw [Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0.symm
  have := Submodule.starProjection_inner_eq_zero (K := W') x x' hx'
  rw [hP, sub_zero] at this
  exact this


/-- A unit vector `e` of a quaternionic line `U` spans `U` together with `J e`. -/
theorem eq_span_of_finrank_eq_two {U : Submodule ℂ V} (hUJ : J.IsStable U)
    (hU : finrank ℂ U = 2) {e : V} (he : e ∈ U) (he1 : ‖e‖ = 1) :
    U = span ℂ {e, J e} := by
  have hind : LinearIndependent ℂ ![e, J e] := by
    have hon : Orthonormal ℂ ![e, J e] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [inner_self_eq_norm_sq_to_K, he1, J.norm_map, J.inner_self_map]
      rw [← inner_conj_symm, J.inner_self_map, map_zero]
    exact hon.linearIndependent
  have hle : span ℂ {e, J e} ≤ U := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact he
    · exact hUJ e he
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h2 : finrank ℂ (span ℂ (Set.range ![e, J e])) = 2 := finrank_span_eq_card hind
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2
  rw [hU, h2]

omit [FiniteDimensional ℂ V] in
/-- An element of `span ℂ {f, J f}` is a quaternionic multiple of `f`. -/
theorem exists_qsmul_of_mem_span {f v : V} (hv : v ∈ span ℂ {f, J f}) :
    ∃ q : ℍ, v = J.qsmul q f := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  refine ⟨⟨a.re, a.im, b.re, b.im⟩, ?_⟩
  rw [J.qsmul_def]
  congr 2

/-- **Quaternionic frames from a system of imprimitivity.** Unit vectors in the lines of a system
of imprimitivity of quaternionic subspaces form a quaternionic frame. -/
theorem isFrame_of_unit (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) (e : 𝒲 → V) (heU : ∀ U : 𝒲, e U ∈ (U : Submodule ℂ V))
    (he1 : ∀ U, ‖e U‖ = 1) :
    J.IsFrame e ∧ ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)} := by
  classical
  have hspan : ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)} := fun U =>
    eq_span_of_finrank_eq_two (h𝒲J U U.2) (finrank_eq_two hG hirr h𝒲 h𝒲J U.2) (heU U) (he1 U)
  have horth : ∀ U U' : 𝒲, U ≠ U' → ∀ x ∈ (U : Submodule ℂ V), ∀ y ∈ (U' : Submodule ℂ V),
      ⟪x, y⟫_ℂ = 0 := fun U U' h x hx y hy =>
    Submodule.isOrtho_iff_inner_eq.mp
      (isOrtho_of_mem hirr h𝒲 h𝒲J U.2 U'.2 (fun h' => h (Subtype.ext h'))) x hx y hy
  refine ⟨⟨?_, ?_⟩, hspan⟩
  · rw [orthonormal_iff_ite]
    rintro (U | U) (U' | U')
    · by_cases h : U = U'
      · subst h; simp [QuaternionicStructure.frameVec, inner_self_eq_norm_sq_to_K, he1]
      · simp [QuaternionicStructure.frameVec, h, horth U U' h _ (heU U) _ (heU U')]
    · by_cases h : U = U'
      · subst h; simp [QuaternionicStructure.frameVec, J.inner_self_map]
      · simp [QuaternionicStructure.frameVec,
          horth U U' h _ (heU U) _ (h𝒲J U' U'.2 _ (heU U'))]
    · by_cases h : U = U'
      · subst h
        simp only [QuaternionicStructure.frameVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq,
          ↓reduceIte]
        rw [← inner_conj_symm, J.inner_self_map, map_zero]
      · simp [QuaternionicStructure.frameVec,
          horth U U' h _ (h𝒲J U U.2 _ (heU U)) _ (heU U')]
    · by_cases h : U = U'
      · subst h; simp [QuaternionicStructure.frameVec, inner_self_eq_norm_sq_to_K, he1,
          J.norm_map]
      · simp [QuaternionicStructure.frameVec, h,
          horth U U' h _ (h𝒲J U U.2 _ (heU U)) _ (h𝒲J U' U'.2 _ (heU U'))]
  · rw [← h𝒲.sSup_eq_top]
    refine sSup_le fun U hU => ?_
    rw [show U = span ℂ {e ⟨U, hU⟩, J (e ⟨U, hU⟩)} from hspan ⟨U, hU⟩, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨Sum.inl ⟨U, hU⟩, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr ⟨U, hU⟩, rfl⟩


/-- A system of imprimitivity of quaternionic subspaces has a quaternionic frame of unit vectors
in its lines. -/
theorem exists_frame (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) :
    ∃ e : 𝒲 → V, J.IsFrame e ∧ ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)} := by
  have hunit : ∀ U : 𝒲, ∃ e : V, e ∈ (U : Submodule ℂ V) ∧ ‖e‖ = 1 := by
    intro U
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : (U : Submodule ℂ V) = ⊥ => h𝒲.bot_notMem (h ▸ U.2))
    exact ⟨(‖x‖⁻¹ : ℂ) • x, Submodule.smul_mem _ _ hx, norm_smul_inv_norm hx0⟩
  choose e heU he1 using hunit
  exact ⟨e, isFrame_of_unit hG hirr h𝒲 h𝒲J e heU he1⟩

section Shapes

variable {e : 𝒲 → V} (he : J.IsFrame e)
  (hspan : ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)})
include he hspan

omit [FiniteDimensional ℂ V] he in
/-- The vectors of the line `U` are the quaternionic multiples of `e U`. -/
theorem mem_line_iff (U : 𝒲) {x : V} :
    x ∈ (U : Submodule ℂ V) ↔ ∃ q : ℍ, x = J.qsmul q (e U) := by
  rw [hspan U]
  refine ⟨exists_qsmul_of_mem_span, ?_⟩
  rintro ⟨q, rfl⟩
  rw [J.qsmul_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

omit [FiniteDimensional ℂ V] he in
theorem mem_line (U : 𝒲) (q : ℍ) : J.qsmul q (e U) ∈ (U : Submodule ℂ V) :=
  (mem_line_iff hspan U).mpr ⟨q, rfl⟩

/-- **Symplectic reflections moving a line** [Coh80, proof of Theorem 2.9]. A symplectic
reflection `r ∈ G` with `r U = U' ≠ U` maps `e U ↦ x e U'` and `e U' ↦ x⁻¹ e U` and fixes the
vectors of all other lines. -/
theorem apply_frame_of_map_ne (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) {U U' : 𝒲}
    (hUU' : (U : Submodule ℂ V).map (linMap r) = U') (hne : U ≠ U') :
    ∃ x : ℍ, r (e U) = J.qsmul x (e U') ∧ r (e U') = J.qsmul x⁻¹ (e U) ∧
      ∀ U'' : 𝒲, U'' ≠ U → U'' ≠ U' → ∀ v ∈ (U'' : Submodule ℂ V), r v = v := by
  classical
  have horth : ∀ A B : 𝒲, A ≠ B → (A : Submodule ℂ V) ⟂ B := fun A B h =>
    isOrtho_of_mem hirr h𝒲 h𝒲J A.2 B.2 (fun h' => h (Subtype.ext h'))
  have heU : ∀ A : 𝒲, e A ∈ (A : Submodule ℂ V) := fun A => by
    simpa using mem_line hspan A 1
  set R := LinearMap.range (1 - linMap r)
  have hRJ : J.IsStable R := isStable_range (hG.2.1 r hrG)
  have hmapU : ∀ A : 𝒲, ∀ v ∈ (A : Submodule ℂ V),
      r v ∈ (A : Submodule ℂ V).map (linMap r) := fun A v hv => ⟨v, hv, rfl⟩
  obtain ⟨x, hx⟩ := (mem_line_iff hspan U').mp (hUU' ▸ hmapU U _ (heU U))
  set f := e U - r (e U)
  have hfR : f ∈ R := ⟨e U, by simp [f]⟩
  have hf0 : f ≠ 0 := by
    intro h
    have h' : e U = r (e U) := sub_eq_zero.mp h
    have hmem : e U ∈ (U' : Submodule ℂ V) := by
      rw [h', hx]; exact mem_line hspan U' x
    have := Submodule.isOrtho_iff_inner_eq.mp (horth U U' hne) _ (heU U) _ hmem
    rw [he.inner_self] at this
    exact one_ne_zero this
  -- `R` is the quaternionic line through `f`, which lies in `U ⊔ U'`.
  have hspanJ : J.IsStable (span ℂ {f, J f}) := by
    intro v hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [J.map_add, J.map_smul, J.map_smul, J.map_map, smul_neg]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hRf : span ℂ {f, J f} = R := by
    have hle : span ℂ {f, J f} ≤ R := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact hfR
      · exact hRJ f hfR
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h2 := J.two_le_finrank hspanJ (fun h => hf0 (by
      have : f ∈ span ℂ {f, J f} := Submodule.subset_span (by simp)
      rwa [h, Submodule.mem_bot] at this))
    rw [show finrank ℂ R = 2 from hr.2]
    exact h2
  have hRUU' : R ≤ (U : Submodule ℂ V) ⊔ U' := by
    rw [← hRf, Submodule.span_le]
    have hfmem : f ∈ (U : Submodule ℂ V) ⊔ U' :=
      Submodule.sub_mem _ (Submodule.mem_sup_left (heU U))
        (Submodule.mem_sup_right (by rw [hx]; exact mem_line hspan U' x))
    have hstab : J.IsStable ((U : Submodule ℂ V) ⊔ U') := by
      rw [J.isStable_iff, QuaternionicStructure.mapSubmodule_sup]
      exact sup_le_sup ((J.isStable_iff _).mp (h𝒲J U U.2)) ((J.isStable_iff _).mp (h𝒲J U' U'.2))
    rintro _ (rfl | rfl)
    · exact hfmem
    · exact hstab f hfmem
  -- `r` fixes the other lines pointwise.
  have hfix : ∀ U'' : 𝒲, U'' ≠ U → U'' ≠ U' → ∀ v ∈ (U'' : Submodule ℂ V), r v = v := by
    intro U'' h1 h2 v hv
    refine (ComplexReflectionGroup.fixed_iff_isOrtho r v).mpr fun w hw => ?_
    have ho : ((U : Submodule ℂ V) ⊔ U') ⟂ U'' :=
      Submodule.isOrtho_sup_left.mpr ⟨horth U U'' h1.symm, horth U' U'' h2.symm⟩
    exact Submodule.isOrtho_iff_inner_eq.mp ho w (hRUU' hw) v hv
  -- `r` maps `U'` back to `U`.
  have hinj : Function.Injective (Submodule.map (linMap r)) :=
    Submodule.map_injective_of_injective r.injective
  have hU'U : (U' : Submodule ℂ V).map (linMap r) = U := by
    set U2 : 𝒲 := ⟨(U' : Submodule ℂ V).map (linMap r),
      ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG U'.2⟩
    by_contra hU2
    have hU2U : U2 ≠ U := fun h => hU2 (congrArg Subtype.val h)
    by_cases hU2U' : U2 = U'
    · exact hne (Subtype.ext (hinj (hUU'.trans (congrArg Subtype.val hU2U').symm)))
    · have hfix2 : (U2 : Submodule ℂ V).map (linMap r) = U2 := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq r.toLinearEquiv _)
        rintro _ ⟨v, hv, rfl⟩
        rw [linMap_apply, hfix U2 hU2U hU2U' v hv]
        exact hv
      exact hU2U' (Subtype.ext (hinj hfix2))
  obtain ⟨y, hy⟩ := (mem_line_iff hspan U).mp (hU'U ▸ hmapU U' _ (heU U'))
  -- Compare coordinates in `(1 - r) (e U') = λ f`.
  have hmemR : e U' - r (e U') ∈ R := ⟨e U', by simp⟩
  rw [← hRf] at hmemR
  obtain ⟨l, hl⟩ := exists_qsmul_of_mem_span hmemR
  rw [hy, show f = e U - J.qsmul x (e U') by rw [← hx], J.qsmul_sub, ← J.mul_qsmul] at hl
  have hcU := congrArg (J.frameCoeff e U) hl
  have hcU' := congrArg (J.frameCoeff e U') hl
  have hne' : U' ≠ U := Ne.symm hne
  simp only [QuaternionicStructure.IsFrame.coeff_sub, he.coeff_qsmul, he.coeff_frame, hne, hne',
    ite_true, ite_false] at hcU hcU'
  -- `-y = l` and `1 = -(l x)`.
  have hyx : y * x = 1 := by
    rw [zero_sub, sub_zero] at hcU
    rw [sub_zero, zero_sub] at hcU'
    rw [hcU', ← hcU, neg_mul, neg_neg]
  refine ⟨x, hx, ?_, hfix⟩
  rw [hy, eq_inv_of_mul_eq_one_left hyx]

/-- **Symplectic reflections fixing every line** [Coh80, proof of Theorem 2.9]. A symplectic
reflection `r ∈ G` which maps every line onto itself acts as `diag(1, …, h, …, 1)`. -/
theorem apply_frame_of_forall_map_eq (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r))
    (hfixL : ∀ U : 𝒲, (U : Submodule ℂ V).map (linMap r) = U) :
    ∃ U₀ : 𝒲, ∃ h : ℍ, h ≠ 1 ∧ r (e U₀) = J.qsmul h (e U₀) ∧ ∀ U ≠ U₀, r (e U) = e U := by
  classical
  have : Fintype 𝒲 := (WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep).fintype
  have horth : ∀ A B : 𝒲, A ≠ B → (A : Submodule ℂ V) ⟂ B := fun A B h =>
    isOrtho_of_mem hirr h𝒲 h𝒲J A.2 B.2 (fun h' => h (Subtype.ext h'))
  have heU : ∀ A : 𝒲, e A ∈ (A : Submodule ℂ V) := fun A => by
    simpa using mem_line hspan A 1
  have hcoef : ∀ A : 𝒲, ∃ q : ℍ, r (e A) = J.qsmul q (e A) := fun A => by
    have h : r (e A) ∈ (A : Submodule ℂ V).map (linMap r) := ⟨e A, heU A, rfl⟩
    rw [hfixL A] at h
    exact (mem_line_iff hspan A).mp h
  choose q hq using hcoef
  set R := LinearMap.range (1 - linMap r)
  have hRJ : J.IsStable R := isStable_range (hG.2.1 r hrG)
  have hR2 : finrank ℂ R = 2 := hr.2
  -- A line moved pointwise by `r` contains `R`.
  have hRle : ∀ A : 𝒲, r (e A) ≠ e A → R ≤ (A : Submodule ℂ V) := by
    intro A hA
    have hmem : e A - r (e A) ∈ R ⊓ (A : Submodule ℂ V) :=
      ⟨⟨e A, by simp⟩, Submodule.sub_mem _ (heU A) (by rw [hq A]; exact mem_line hspan A _)⟩
    have hne : R ⊓ (A : Submodule ℂ V) ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hA hmem.symm
    have hst : J.IsStable (R ⊓ (A : Submodule ℂ V)) := fun x hx =>
      ⟨hRJ x hx.1, h𝒲J A A.2 x hx.2⟩
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left : R ⊓ (A : Submodule ℂ V) ≤ R)
      (hR2 ▸ J.two_le_finrank hst hne)
    rw [← this]
    exact inf_le_right
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : 𝒲, r (e U₀) ≠ e U₀ := by
    by_contra! hall
    have hr1 : ∀ v, r v = v := he.ext_of_comm (g := r) (h := LinearIsometryEquiv.refl ℂ V)
      (hG.2.1 r hrG) (fun _ => rfl) hall
    have : R = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨v, rfl⟩
      simp [hr1 v]
    rw [this, finrank_bot] at hR2
    exact absurd hR2 (by norm_num)
  refine ⟨U₀, q U₀, fun h => hU₀ (by rw [hq U₀, h, J.one_qsmul]), hq U₀, fun U hU => ?_⟩
  by_contra hne
  have h1 := hRle U hne
  have h2 := hRle U₀ hU₀
  have hbot : R = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have := Submodule.isOrtho_iff_inner_eq.mp (horth U U₀ hU) x (h1 hx) x (h2 hx)
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp this
  rw [hbot, finrank_bot] at hR2
  exact absurd hR2 (by norm_num)

end Shapes

omit [FiniteDimensional ℂ V] in
/-- The inverse of a symplectic reflection is a symplectic reflection. -/
theorem isSymplecticReflection_inv {r : V ≃ₗᵢ[ℂ] V} (hr : IsSymplecticReflection (linMap r)) :
    IsSymplecticReflection (linMap r⁻¹) := by
  refine ⟨(ComplexReflectionGroup.isOfFinOrder_linMap_iff _).mpr
    ((ComplexReflectionGroup.isOfFinOrder_linMap_iff r).mp hr.1).inv, ?_⟩
  have : LinearMap.range (1 - linMap r⁻¹) =
      (LinearMap.range (1 - linMap r)).map (linMap r⁻¹) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨-x - r (-x), ⟨-x, rfl⟩, ?_⟩
      simp [LinearIsometryEquiv.coe_inv]
      abel
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      refine ⟨-x, ?_⟩
      simp [LinearIsometryEquiv.coe_inv]
      abel
  rw [this, show linMap r⁻¹ = (r⁻¹.toLinearEquiv : V →ₗ[ℂ] V) from rfl,
    LinearEquiv.finrank_map_eq, hr.2]

section Permutations

variable (hG : IsSymplecticReflectionGroup J G)
  (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
  (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
  (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W)
include hG hirr h𝒲 h𝒲J

/-- Any two lines are interchanged by a symplectic reflection of `G`. -/
theorem exists_isSymplecticReflection_map_eq {e : 𝒲 → V} (he : J.IsFrame e)
    (hspan : ∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)}) {W₁ W : 𝒲} (hne : W₁ ≠ W) :
    ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = W := by
  classical
  have hfixmap : ∀ s ∈ G, IsSymplecticReflection (linMap s) → ∀ U U' : 𝒲,
      (U : Submodule ℂ V).map (linMap s) = U' → U ≠ U' → ∀ W' : 𝒲, W' ≠ U → W' ≠ U' →
      (W' : Submodule ℂ V).map (linMap s) = W' := by
    intro s hs hsr U U' hUU' hne' W' h1 h2
    obtain ⟨-, -, -, hfix⟩ := apply_frame_of_map_ne he hspan hG hirr h𝒲 h𝒲J hs hsr hUU' hne'
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq s.toLinearEquiv _)
    rintro _ ⟨v, hv, rfl⟩
    rw [linMap_apply, hfix W' h1 h2 v hv]
    exact hv
  let C : Set (Submodule ℂ V) := {U | U = W₁ ∨
    ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = U}
  have hrefl : ∀ s ∈ G, IsSymplecticReflection (linMap s) → ∀ U ∈ 𝒲, U ∈ C →
      U.map (linMap s) ∈ C := by
    intro s hs hsr U hU𝒲 hU
    by_cases hfix : U.map (linMap s) = U
    · rwa [hfix]
    by_cases hUW₁ : U = W₁
    · subst hUW₁; exact Or.inr ⟨s, hs, hsr, rfl⟩
    rcases hU with h | ⟨r, hrG, hr, hrU⟩
    · exact absurd h hUW₁
    by_cases hW₁ : U.map (linMap s) = W₁
    · exact Or.inl hW₁
    have hsW₁ : (W₁ : Submodule ℂ V).map (linMap s) = W₁ :=
      hfixmap s hs hsr ⟨U, hU𝒲⟩ ⟨U.map (linMap s), ComplexReflectionGroup.map_mem_of_mem h𝒲 hs hU𝒲⟩
        rfl (fun h => hfix (congrArg Subtype.val h).symm) W₁
        (fun h => hUW₁ (congrArg Subtype.val h).symm)
        (fun h => hW₁ (congrArg Subtype.val h).symm)
    refine Or.inr ⟨s * r * s⁻¹, G.mul_mem (G.mul_mem hs hrG) (G.inv_mem hs),
      isSymplecticReflection_conj s hr, ?_⟩
    have hsW₁' : (W₁ : Submodule ℂ V).map (linMap s⁻¹) = W₁ := by
      conv_lhs => rw [← hsW₁]
      rw [← map_linMap_mul, inv_mul_cancel, ComplexReflectionGroup.map_linMap_one]
    rw [map_linMap_mul, map_linMap_mul, hsW₁', hrU]
  have hall : ∀ g ∈ G, ∀ U ∈ 𝒲, U ∈ C → U.map (linMap g) ∈ C := by
    intro g hg
    rw [← hG.2.2] at hg
    induction hg using Subgroup.closure_induction'' with
    | mem s hs => exact hrefl s hs.1 hs.2
    | inv_mem s hs => exact hrefl s⁻¹ (G.inv_mem hs.1) (isSymplecticReflection_inv hs.2)
    | one => intro U _ hU; rwa [ComplexReflectionGroup.map_linMap_one]
    | mul g h hg hh ihg ihh =>
      intro U hU𝒲 hU
      rw [map_linMap_mul]
      have hhG : h ∈ G := hG.2.2 ▸ hh
      exact ihg _ (ComplexReflectionGroup.map_mem_of_mem h𝒲 hhG hU𝒲) (ihh U hU𝒲 hU)
  obtain ⟨g, hg, hgW⟩ := exists_map_eq hirr h𝒲 h𝒲J W₁.2 W.2
  have hWC := hall g hg W₁ W₁.2 (Or.inl rfl)
  rw [hgW] at hWC
  rcases hWC with h | h
  · exact absurd (Subtype.ext h).symm hne
  · exact h

/-- **Permutation matrices** [Coh80, proof of Theorem 2.9]. After rescaling, the frame can be
chosen such that every permutation of the lines is realized by an element of `G` permuting the
frame vectors. -/
theorem exists_frame_perm (W₁ : 𝒲) :
    ∃ e : 𝒲 → V, J.IsFrame e ∧ (∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)}) ∧
      ∀ σ : Equiv.Perm 𝒲, ∃ P ∈ G, ∀ U, P (e U) = e (σ U) := by
  classical
  obtain ⟨e₀, he₀, hspan₀⟩ := exists_frame hG hirr h𝒲 h𝒲J
  have hex : ∀ W : 𝒲, ∃ r ∈ G, W ≠ W₁ →
      IsSymplecticReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = W := by
    intro W
    by_cases hW : W = W₁
    · exact ⟨1, G.one_mem, fun h => absurd hW h⟩
    · obtain ⟨r, hrG, hr, hrW⟩ :=
        exists_isSymplecticReflection_map_eq hG hirr h𝒲 h𝒲J he₀ hspan₀ (Ne.symm hW)
      exact ⟨r, hrG, fun _ => ⟨hr, hrW⟩⟩
  choose r hrG hr using hex
  have he₀U : ∀ A : 𝒲, e₀ A ∈ (A : Submodule ℂ V) := fun A => by
    simpa using mem_line hspan₀ A 1
  let e : 𝒲 → V := fun W => if W = W₁ then e₀ W₁ else r W (e₀ W₁)
  have heU : ∀ W : 𝒲, e W ∈ (W : Submodule ℂ V) := fun W => by
    simp only [e]; split_ifs with h
    · subst h; exact he₀U W
    · rw [← (hr W h).2]; exact ⟨e₀ W₁, he₀U W₁, rfl⟩
  have he1 : ∀ W, ‖e W‖ = 1 := fun W => by
    simp only [e]; split_ifs
    · exact he₀.norm_eq W₁
    · rw [LinearIsometryEquiv.norm_map]; exact he₀.norm_eq W₁
  obtain ⟨he, hspan⟩ := isFrame_of_unit hG hirr h𝒲 h𝒲J e heU he1
  -- `r W` acts on `e` as the transposition of `W₁` and `W`.
  have hswap : ∀ W, W ≠ W₁ → ∀ U, r W (e U) = e (Equiv.swap W₁ W U) := by
    intro W hW
    obtain ⟨x, hx, hx', hfix⟩ :=
      apply_frame_of_map_ne he hspan hG hirr h𝒲 h𝒲J (hrG W) (hr W hW).1 (hr W hW).2 (Ne.symm hW)
    have hrb : r W (e W₁) = e W := by
      simp only [e, hW, ↓reduceIte]
    have hx1 : x = 1 := by
      have h : J.qsmul x (e W) = J.qsmul 1 (e W) := by rw [J.one_qsmul, ← hx, hrb]
      exact he.qsmul_left_injective W h
    intro U
    by_cases hU₁ : U = W₁
    · subst hU₁; rw [Equiv.swap_apply_left, hrb]
    by_cases hUW : U = W
    · subst hUW; rw [Equiv.swap_apply_right, hx', hx1, inv_one, J.one_qsmul]
    · rw [Equiv.swap_apply_of_ne_of_ne hU₁ hUW, hfix U hU₁ hUW (e U) (heU U)]
  -- The realized permutations form a subgroup containing all transpositions.
  let S : Subgroup (Equiv.Perm 𝒲) :=
    { carrier := {σ | ∃ P ∈ G, ∀ U, P (e U) = e (σ U)}
      one_mem' := ⟨1, G.one_mem, fun U => rfl⟩
      mul_mem' := by
        rintro σ τ ⟨P, hP, hPσ⟩ ⟨Q, hQ, hQτ⟩
        exact ⟨P * Q, G.mul_mem hP hQ, fun U => by
          change P (Q (e U)) = _; rw [hQτ, hPσ]; rfl⟩
      inv_mem' := by
        rintro σ ⟨P, hP, hPσ⟩
        refine ⟨P⁻¹, G.inv_mem hP, fun U => ?_⟩
        have := hPσ (σ⁻¹ U)
        rw [show σ (σ⁻¹ U) = U from σ.apply_symm_apply U] at this
        rw [← this, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply] }
  have hS₁ : ∀ W, Equiv.swap W₁ W ∈ S := by
    intro W
    by_cases hW : W = W₁
    · subst hW; rw [Equiv.swap_self]; exact S.one_mem
    · exact ⟨r W, hrG W, hswap W hW⟩
  have hS : ∀ σ : Equiv.Perm 𝒲, σ.IsSwap → σ ∈ S := by
    rintro σ ⟨U, U', hUU', rfl⟩
    by_cases hU : U = W₁
    · subst hU; exact hS₁ U'
    by_cases hU' : U' = W₁
    · subst hU'; rw [Equiv.swap_comm]; exact hS₁ U
    rw [← Equiv.swap_mul_swap_mul_swap (x := U') (y := W₁) (z := U) hU' (Ne.symm hUU'),
      Equiv.swap_comm U' W₁]
    exact S.mul_mem (S.mul_mem (hS₁ U) (hS₁ U')) (hS₁ U)
  have : Finite 𝒲 := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    exact fun σ hσ => hS σ hσ
  exact ⟨e, he, hspan, fun σ => (htop ▸ Subgroup.mem_top σ : σ ∈ S)⟩

end Permutations

section Structure

/-- **Imprimitive symplectic reflection groups of rank at least three** [Coh80, Theorem 2.9].
Let `G` be a symplectically irreducible symplectic reflection group with a system of imprimitivity
`𝒲` of at least three quaternionic subspaces. Then there are a quaternionic frame `e` of unit
vectors in the lines of `𝒲` and groups `H ≤ K` of unit quaternions with `[K, K] ≤ H` such that
`G = G(K, H)` with respect to `e`.

The proof follows [Coh80] in outline. `H` consists of the `h` with `diag(h, 1, …, 1) ∈ G`, and
`K` of the `x` with `diag(x, y, 1, …, 1) ∈ G` for some `y`. Since `G` contains all permutation
matrices and there are at least three lines, the commutator of `diag(a, a⁻¹, 1, …)` and
`diag(b, 1, b⁻¹, …)` is `diag([b⁻¹, a⁻¹], 1, …, 1)`, so `[K, K] ≤ H`. -/
theorem eq_monomialGroup [Fintype 𝒲] (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) (hn : 3 ≤ Fintype.card 𝒲) :
    ∃ (e : 𝒲 → V) (K H : Subgroup ℍˣ), J.IsFrame e ∧
      (∀ U : 𝒲, (U : Submodule ℂ V) = span ℂ {e U, J (e U)}) ∧
      Finite K ∧ H ≤ K ∧ ⁅K, K⁆ ≤ H ∧ G = monomialGroup J e K H := by
  classical
  have hJG := hG.2.1
  obtain ⟨W₁, W₂, W₃, h12, h13, h23⟩ : ∃ a b c : 𝒲, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    Fintype.two_lt_card_iff.mp (by omega)
  obtain ⟨e, he, hspan, hperm⟩ := exists_frame_perm hG hirr h𝒲 h𝒲J W₁
  have hconj : ∀ (σ : Equiv.Perm 𝒲) (g : V ≃ₗᵢ[ℂ] V) (d : 𝒲 → ℍ), g ∈ G → IsDiag J e g d →
      ∃ g' ∈ G, IsDiag J e g' (fun U => d (σ.symm U)) := fun σ g d hg hd => by
    obtain ⟨P, hP, hPe⟩ := hperm σ
    exact ⟨P * g * P⁻¹, G.mul_mem (G.mul_mem hP hg) (G.inv_mem hP), hd.conj (hJG P hP) hPe⟩
  -- `D a b c`: some element of `G` is `diag(a, b, c, 1, …, 1)`.
  let D : ℍ → ℍ → ℍ → Prop := fun a b c => ∃ g ∈ G, IsDiag J e g (tri W₁ W₂ W₃ a b c)
  have hDmul : ∀ {a b c a' b' c'}, D a b c → D a' b' c' → D (a' * a) (b' * b) (c' * c) := by
    rintro a b c a' b' c' ⟨g, hg, hgd⟩ ⟨g', hg', hgd'⟩
    exact ⟨g * g', G.mul_mem hg hg',
      tri_mul (W₁ := W₁) (W₂ := W₂) (W₃ := W₃) a b c a' b' c' ▸ hgd.mul (hJG g hg) hgd'⟩
  have hDne : ∀ {a b c}, D a b c → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
    rintro a b c ⟨g, -, hgd⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [tri] using hgd.ne_zero he W₁
    · simpa [tri, Ne.symm h12] using hgd.ne_zero he W₂
    · simpa [tri, Ne.symm h13, Ne.symm h23] using hgd.ne_zero he W₃
  have hDinv : ∀ {a b c}, D a b c → D a⁻¹ b⁻¹ c⁻¹ := by
    rintro a b c ⟨g, hg, hgd⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    have := hgd.inv (hJG g hg) (hgd.ne_zero he)
    convert this using 1
    funext U; simp only [tri]; split_ifs <;> simp
  have hD12 : ∀ {a b c}, D a b c → D b a c := by
    rintro a b c ⟨g, hg, hgd⟩
    obtain ⟨g', hg', hgd'⟩ := hconj (Equiv.swap W₁ W₂) g _ hg hgd
    exact ⟨g', hg', tri_swap12 h12 h13 h23 a b c ▸ hgd'⟩
  have hD23 : ∀ {a b c}, D a b c → D a c b := by
    rintro a b c ⟨g, hg, hgd⟩
    obtain ⟨g', hg', hgd'⟩ := hconj (Equiv.swap W₂ W₃) g _ hg hgd
    exact ⟨g', hg', tri_swap23 h12 h13 h23 a b c ▸ hgd'⟩
  have hD13 : ∀ {a b c}, D a b c → D c b a := by
    rintro a b c ⟨g, hg, hgd⟩
    obtain ⟨g', hg', hgd'⟩ := hconj (Equiv.swap W₁ W₃) g _ hg hgd
    exact ⟨g', hg', tri_swap13 h12 h13 h23 a b c ▸ hgd'⟩
  have hD1 : D 1 1 1 := ⟨1, G.one_mem, fun U => by simp [tri]⟩
  -- The groups `K` and `H`.
  let K : Subgroup ℍˣ :=
    { carrier := {x | ∃ y : ℍ, D x y 1}
      one_mem' := ⟨1, by simpa using hD1⟩
      mul_mem' := by
        rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y * y', by simpa using hDmul hy' hy⟩
      inv_mem' := by
        rintro x ⟨y, hy⟩
        exact ⟨y⁻¹, by simpa using hDinv hy⟩ }
  let H : Subgroup ℍˣ :=
    { carrier := {h | D h 1 1}
      one_mem' := by simpa using hD1
      mul_mem' := by
        rintro h h' hh hh'
        simpa using hDmul hh' hh
      inv_mem' := by
        rintro h hh
        simpa using hDinv hh }
  have hHK : H ≤ K := fun h hh => ⟨1, hh⟩
  -- `diag(x, x⁻¹, 1, …) ∈ G` for `x ∈ K`.
  have hKD : ∀ x : ℍˣ, x ∈ K → D x (x : ℍ)⁻¹ 1 := by
    rintro x ⟨y, hy⟩
    have h1 := hD13 (hDinv hy)
    have h2 := hDmul hy h1
    have hy0 := (hDne hy).2.1
    simp only [inv_one, one_mul, mul_one, inv_mul_cancel₀ hy0] at h2
    exact hD23 h2
  -- `[K, K] ≤ H`.
  have hcomm : ⁅K, K⁆ ≤ H := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have ha : D ((g₂⁻¹ : ℍˣ) : ℍ) ((g₂⁻¹ : ℍˣ) : ℍ)⁻¹ 1 := hKD _ (K.inv_mem hg₂)
    have hb : D ((g₁⁻¹ : ℍˣ) : ℍ) 1 ((g₁⁻¹ : ℍˣ) : ℍ)⁻¹ := hD23 (hKD _ (K.inv_mem hg₁))
    have h3 := hDmul (hDmul (hDmul ha hb) (hDinv ha)) (hDinv hb)
    have hc : D ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹ : ℍˣ) : ℍ) 1 1 := by
      convert h3 using 1 <;> simp [mul_assoc]
    rw [commutatorElement_def]
    exact hc
  have htri1 : ∀ a : ℍ, tri W₁ W₂ W₃ a 1 1 = fun X => if X = W₁ then a else 1 := fun a => by
    funext X; simp only [tri]; split_ifs <;> rfl
  have hmemU : ∀ X : 𝒲, e X ∈ (X : Submodule ℂ V) := fun X => by
    simpa using mem_line hspan X 1
  -- Diagonal elements of `G(K, H)` lie in `G`.
  have hE : ∀ (k : K) (U : 𝒲), U ≠ W₁ → ∃ g ∈ G, IsDiag J e g
      (fun X => if X = W₁ then (((k⁻¹ : K) : ℍˣ) : ℍ) else if X = U then ((k : ℍˣ) : ℍ)
        else 1) := by
    intro k U hU
    obtain ⟨g, hg, hgd⟩ := hKD ((k⁻¹ : K) : ℍˣ) (k⁻¹).2
    obtain ⟨g', hg', hgd'⟩ := hconj (Equiv.swap W₂ U) g _ hg hgd
    refine ⟨g', hg', ?_⟩
    have hk : (((k⁻¹ : K) : ℍˣ) : ℍ)⁻¹ = ((k : ℍˣ) : ℍ) := by simp
    rw [← hk, ← tri_swap_second (W₃ := W₃) h12 (Ne.symm hU)]
    exact hgd'
  have hKfin : Finite K := by
    have : Finite G := hG.1
    choose g hg hgd using fun x : K => hKD x.1 x.2
    refine Finite.of_injective (fun x : K => (⟨g x, hg x⟩ : G)) fun x y hxy => ?_
    have hxy' : g x = g y := congrArg Subtype.val hxy
    have h1 := hgd x W₁
    have h2 := hgd y W₁
    simp only [tri, ↓reduceIte] at h1 h2
    rw [hxy', h2] at h1
    exact Subtype.ext (Units.ext (he.qsmul_left_injective W₁ h1).symm)
  refine ⟨e, K, H, he, hspan, hKfin, hHK, hcomm, le_antisymm ?_ ?_⟩
  · -- Every symplectic reflection of `G` lies in `G(K, H)`.
    rw [← hG.2.2, Subgroup.closure_le]
    rintro r ⟨hrG, hr⟩
    have hrJ := hJG r hrG
    by_cases hall : ∀ U : 𝒲, (U : Submodule ℂ V).map (linMap r) = U
    · obtain ⟨U₀, h, -, hrU₀, hrest⟩ :=
        apply_frame_of_forall_map_eq he hspan hG hirr h𝒲 h𝒲J hrG hr hall
      have hdiag : IsDiag J e r (fun U => if U = U₀ then h else 1) := fun U => by
        by_cases hU : U = U₀
        · subst hU; simp [hrU₀]
        · simp [hU, hrest U hU]
      have h0 : h ≠ 0 := by simpa using hdiag.ne_zero he U₀
      obtain ⟨g', hg', hgd'⟩ := hconj (Equiv.swap U₀ W₁) r _ hrG hdiag
      have hD : D h 1 1 := ⟨g', hg', by rw [htri1, ← single_swap U₀ W₁ h]; exact hgd'⟩
      set hu : ℍˣ := Units.mk0 h h0
      have hhH : hu ∈ H := by
        show D ((hu : ℍˣ) : ℍ) 1 1
        rw [Units.val_mk0]
        exact hD
      refine (mem_monomialGroup J).mpr ⟨hrJ, 1,
        fun U => if U = U₀ then ⟨hu, hHK hhH⟩ else 1, ?_, fun U => ?_⟩
      · rw [Finset.prod_eq_single U₀ (fun U _ hU => by simp [hU]) (by simp)]
        simp only [↓reduceIte]
        exact ⟨⟨hu, hHK hhH⟩, hhH, rfl⟩
      · by_cases hU : U = U₀
        · subst hU; simp [hu, hrU₀]
        · simp [hU, hrest U hU]
    · push Not at hall
      obtain ⟨U, hU⟩ := hall
      set U' : 𝒲 := ⟨(U : Submodule ℂ V).map (linMap r),
        ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG U.2⟩
      have hne : U ≠ U' := fun h => hU (congrArg Subtype.val h).symm
      obtain ⟨x, hx, hx', hfix⟩ := apply_frame_of_map_ne he hspan hG hirr h𝒲 h𝒲J hrG hr rfl hne
      have hx0 : x ≠ 0 := by
        intro h0
        have := congrArg norm hx
        rw [LinearIsometryEquiv.norm_map, he.norm_eq, h0, J.norm_qsmul, norm_zero,
          zero_mul] at this
        exact one_ne_zero this
      obtain ⟨Psw, hPsw, hPswe⟩ := hperm (Equiv.swap U U')
      have hdiag : IsDiag J e (r * Psw)
          (fun X => if X = U then x⁻¹ else if X = U' then x else 1) := fun X => by
        change r (Psw (e X)) = _
        rw [hPswe]
        by_cases hXU : X = U
        · subst hXU; simp [hx']
        · by_cases hXU' : X = U'
          · subst hXU'; simp [hXU, hx]
          · rw [Equiv.swap_apply_of_ne_of_ne hXU hXU', hfix X hXU hXU' (e X) (hmemU X)]
            simp [hXU, hXU']
      obtain ⟨σ, hσ1, hσ2⟩ := ComplexReflectionGroup.exists_perm_apply_eq_apply_eq hne h12
      obtain ⟨g', hg', hgd'⟩ := hconj σ (r * Psw) _ (G.mul_mem hrG hPsw) hdiag
      have hD : D x⁻¹ x 1 := ⟨g', hg', by
        rw [← pair_perm σ hσ1 hσ2 W₃ x⁻¹ x h12]; exact hgd'⟩
      set xu : ℍˣ := Units.mk0 x hx0
      have hxK : xu ∈ K := by
        have : xu⁻¹ ∈ K := ⟨x, by simpa [xu] using hD⟩
        simpa using K.inv_mem this
      refine (mem_monomialGroup J).mpr ⟨hrJ, Equiv.swap U U', fun X => if X = U then ⟨xu, hxK⟩
        else if X = U' then ⟨xu⁻¹, K.inv_mem hxK⟩ else 1, ?_, fun X => ?_⟩
      · rw [Finset.prod_eq_mul U U' hne (fun X _ hX => by simp [hX.1, hX.2]) (by simp)
          (by simp)]
        simp only [↓reduceIte, (Ne.symm hne : U' ≠ U)]
        rw [← map_mul]
        have : (⟨xu, hxK⟩ : K) * ⟨xu⁻¹, K.inv_mem hxK⟩ = 1 := Subtype.ext (by simp)
        rw [this, map_one]
        exact (abelImage K H).one_mem
      · by_cases hXU : X = U
        · subst hXU; simp [xu, hx]
        · by_cases hXU' : X = U'
          · subst hXU'; simp [hXU, xu, hx']
          · rw [Equiv.swap_apply_of_ne_of_ne hXU hXU', hfix X hXU hXU' (e X) (hmemU X)]
            simp [hXU, hXU']
  · -- Every element of `G(K, H)` lies in `G`.
    exact monomialGroup_le he hcomm W₁ hJG hperm hE (fun h hh => by
      obtain ⟨g, hg, hgd⟩ := hh
      exact ⟨g, hg, htri1 _ ▸ hgd⟩)

end Structure

end SymplecticReflectionGroup
