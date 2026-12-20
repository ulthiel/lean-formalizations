/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.Classification.Basic
public import Ulthiel.ComplexReflectionGroup.Classification.Monomial
public import Ulthiel.LinearAlgebra.Irreducible
public import Ulthiel.LinearAlgebra.UnitaryGroup.Primitive
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Imprimitive unitary reflection groups

Every irreducible imprimitive unitary reflection group `G` is `G(m, p, n)` with respect to a
suitable orthonormal basis, for some `m > 1` and some divisor `p` of `m` [LT, Theorem 2.14]. This
is the imprimitive case of the classification of Shephard and Todd
(`ComplexReflectionGroup.shephardTodd`).

The proof follows [LT], who follow Cohen. Let `𝒲` be a system of imprimitivity for `G`.

1. `G` acts transitively on `𝒲`, and every `W ∈ 𝒲` is a line, since some reflection moves `W`
   and therefore `W` meets its fixed hyperplane trivially [LT, Lemma 2.12].
2. The lines are pairwise orthogonal. We apply Schur's lemma to the sum of the orthogonal
   projections onto the lines, which commutes with `G`.
3. A reflection either fixes every line and acts as `diag(1, …, ζ, …, 1)`, or it interchanges two
   lines `W`, `W'`, maps `b W ↦ θ b W'`, `b W' ↦ θ⁻¹ b W` and fixes the other basis vectors
   [LT, Lemma 2.7].
4. For a fixed line `W₁` and every other line `W` there is a reflection `r_W` with `r_W W₁ = W`.
   Rescaling the basis by `b W = r_W (b W₁)`, every permutation of the lines is realized by an
   element of `G` permuting the basis vectors.
5. The `x` with `diag(x⁻¹, x, 1, …, 1) ∈ G` form a finite subgroup of `ℂˣ`, hence the group
   `μ_m` of `m`-th roots of unity for some `m`. Likewise the `x` with `diag(x, 1, …, 1) ∈ G` form
   `μ_q`, and `q ∣ m`. Every reflection of `G` lies in `G(m, m/q, n)`, and every element of
   `G(m, m/q, n)` is a product of a permutation matrix and diagonal elements of `G` of these two
   types. Hence `G = G(m, m/q, n)`, and `m > 1` because `G(1, 1, n)` fixes `∑ b W`.

## Comparison with the literature

In step 4, [LT] choose reflections `r_i` interchanging `V₁` and `Vᵢ` after showing that `G`
induces the full symmetric group on `𝒲`. They do not say why the transposition of `V₁` and `Vᵢ`
is induced by a reflection and not only by some element of `G`. We show instead that the lines
reachable from `W₁` by a reflection form a `G`-invariant set. In step 2, [LT] apply Schur's lemma
to a `G`-invariant hermitian form for which the basis is orthonormal; we apply it to the sum of the
orthogonal projections onto the lines. In step 5, [LT] define `μ_m` through the reflections
interchanging two lines; the definition through diagonal elements is equivalent.

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}

omit [FiniteDimensional ℂ V] in
@[simp] theorem map_linMap_one (W : Submodule ℂ V) : W.map (linMap 1) = W := Submodule.map_id W

omit [FiniteDimensional ℂ V] in
theorem map_mem_of_mem (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) {W : Submodule ℂ V} (hW : W ∈ 𝒲) : W.map (linMap g) ∈ 𝒲 :=
  h𝒲.map_mem _ ⟨g, hg, rfl⟩ W hW

omit [FiniteDimensional ℂ V] in
/-- An irreducible group acts transitively on a system of imprimitivity. -/
theorem exists_map_eq (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) : ∃ g ∈ G, W.map (linMap g) = W' := by
  by_contra! hne
  set O := {U | ∃ g ∈ G, W.map (linMap g) = U}
  have hO : O ⊆ 𝒲 \ {W'} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨map_mem_of_mem h𝒲 hg hW, hne g hg⟩
  have hWO : W ≤ sSup O := le_sSup ⟨1, G.one_mem, map_linMap_one W⟩
  have hinv : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), (sSup O).map f ≤ sSup O := by
    rintro _ ⟨h, hh, rfl⟩
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [← Submodule.map_le_iff_le_comap, ← map_linMap_mul]
    exact le_sSup ⟨h * g, G.mul_mem hh hg, rfl⟩
  rcases hirr (sSup O) hinv with h | h
  · exact h𝒲.bot_notMem (le_bot_iff.mp (h ▸ hWO) ▸ hW)
  · have hdis : Disjoint W' ⊤ := h ▸ (h𝒲.sSupIndep hW').mono_right (sSup_le_sSup hO)
    exact h𝒲.bot_notMem (disjoint_top.mp hdis ▸ hW')

omit [FiniteDimensional ℂ V] in
/-- If every reflection of a unitary reflection group `G` maps `W` onto `W`, then so does every
element of `G`. -/
theorem map_eq_of_forall_isReflection (hG : IsUnitaryReflectionGroup G) (W : Submodule ℂ V)
    (h : ∀ r ∈ G, IsReflection (linMap r) → W.map (linMap r) = W) :
    ∀ g ∈ G, W.map (linMap g) = W := by
  let K : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {g | W.map (linMap g) = W}
      one_mem' := map_linMap_one W
      mul_mem' := by
        intro g h hg hh
        change W.map (linMap (g * h)) = W
        rw [map_linMap_mul, show W.map (linMap h) = W from hh, show W.map (linMap g) = W from hg]
      inv_mem' := by
        intro g hg
        change W.map (linMap g) = W at hg
        change W.map (linMap g⁻¹) = W
        conv_lhs => rw [← hg]
        rw [← map_linMap_mul, inv_mul_cancel, map_linMap_one] }
  have hle : G ≤ K := by
    rw [← hG.2]
    exact (Subgroup.closure_le K).mpr fun r ⟨hrG, hr⟩ => h r hrG hr
  exact fun g hg => hle hg

/-- The subspaces in a system of imprimitivity of an irreducible unitary reflection group are
lines [LT, Lemma 2.12]. -/
theorem finrank_eq_one (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W : Submodule ℂ V}
    (hW : W ∈ 𝒲) : finrank ℂ W = 1 := by
  obtain ⟨W', hW', hne⟩ := h𝒲.nontrivial.exists_ne W
  obtain ⟨g, hg, hgW⟩ := exists_map_eq hirr h𝒲 hW hW'
  -- Some reflection moves `W`.
  obtain ⟨r, hrG, hr, hrW⟩ : ∃ r ∈ G, IsReflection (linMap r) ∧ W.map (linMap r) ≠ W := by
    by_contra! hall
    exact hne (hgW ▸ map_eq_of_forall_isReflection hG W hall g hg)
  have hdis : Disjoint W (W.map (linMap r)) :=
    h𝒲.sSupIndep.pairwiseDisjoint hW (map_mem_of_mem h𝒲 hrG hW) hrW.symm
  set K := LinearMap.ker (1 - linMap r)
  have hK : finrank ℂ K + 1 = finrank ℂ V := by
    have := LinearMap.finrank_range_add_finrank_ker (1 - linMap r)
    have h1 : finrank ℂ (LinearMap.range (1 - linMap r)) = 1 := hr.2
    change finrank ℂ (LinearMap.ker (1 - linMap r)) + 1 = finrank ℂ V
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
  have h3 : 0 < finrank ℂ W := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    have hWbot : W ≠ ⊥ := fun h => h𝒲.bot_notMem (h ▸ hW)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    exact ⟨⟨x, hx⟩, by simpa using hx0⟩
  omega

omit [FiniteDimensional ℂ V] in
/-- A line is spanned by a unit vector. -/
theorem exists_norm_eq_one_eq_span {W : Submodule ℂ V} [FiniteDimensional ℂ W]
    (hW : finrank ℂ W = 1) : ∃ e : V, ‖e‖ = 1 ∧ W = ℂ ∙ e := by
  have hWbot : W ≠ ⊥ := by
    rintro rfl; rw [finrank_bot] at hW; exact zero_ne_one hW
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
  refine ⟨(‖x‖⁻¹ : ℂ) • x, norm_smul_inv_norm hx0, ?_⟩
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simpa using hx0))]
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact (Submodule.span_singleton_le_iff_mem x W).mpr hx
  · rw [finrank_span_singleton hx0, hW]

omit [FiniteDimensional ℂ V] in
theorem starProjection_eq_of_eq_span {U : Submodule ℂ V} [U.HasOrthogonalProjection] {e : V}
    (he : ‖e‖ = 1) (hU : U = ℂ ∙ e) (x : V) : U.starProjection x = inner ℂ e x • e := by
  subst hU
  rw [Submodule.starProjection_singleton, he]
  simp

/-- The lines of a system of imprimitivity of an irreducible unitary reflection group are pairwise
orthogonal. [LT, proof of Theorem 2.14] derive this from Schur's lemma; we apply Schur's lemma to
the sum of the orthogonal projections onto the lines. -/
theorem isOrtho_of_mem (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) {W W' : Submodule ℂ V}
    (hW : W ∈ 𝒲) (hW' : W' ∈ 𝒲) (hne : W ≠ W') : W ⟂ W' := by
  classical
  have hfin : 𝒲.Finite := WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep
  have : Fintype 𝒲 := hfin.fintype
  have hunit : ∀ U : 𝒲, ∃ e : V, ‖e‖ = 1 ∧ (U : Submodule ℂ V) = ℂ ∙ e := fun U =>
    exists_norm_eq_one_eq_span (finrank_eq_one hG hirr h𝒲 U.2)
  choose e he heU using hunit
  have hind : LinearIndependent ℂ e := by
    refine iSupIndep.linearIndependent (fun U : 𝒲 => (U : Submodule ℂ V))
      ((sSupIndep_iff 𝒲).mp h𝒲.sSupIndep) (fun U => ?_) (fun U h => ?_)
    · rw [heU U]; exact Submodule.mem_span_singleton_self _
    · have := he U; rw [h, norm_zero] at this; exact zero_ne_one this
  -- The sum `T` of the orthogonal projections onto the lines commutes with `G`.
  let T : End ℂ V := ∑ U : 𝒲, ((U : Submodule ℂ V).starProjection : End ℂ V)
  have hT : ∀ x, T x = ∑ U : 𝒲, inner ℂ (e U) x • e U := fun x => by
    simp only [T, LinearMap.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl fun U _ => starProjection_eq_of_eq_span (he U) (heU U) x
  have hcomm : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), Commute T f := by
    rintro _ ⟨g, hg, rfl⟩
    -- `g` permutes the lines.
    let σ : 𝒲 ≃ 𝒲 :=
      { toFun := fun U => ⟨(U : Submodule ℂ V).map (linMap g), map_mem_of_mem h𝒲 hg U.2⟩
        invFun := fun U => ⟨(U : Submodule ℂ V).map (linMap g⁻¹),
          map_mem_of_mem h𝒲 (G.inv_mem hg) U.2⟩
        left_inv := fun U => Subtype.ext (by
          change (((U : Submodule ℂ V).map (linMap g)).map (linMap g⁻¹)) = U
          rw [← map_linMap_mul, inv_mul_cancel, map_linMap_one])
        right_inv := fun U => Subtype.ext (by
          change (((U : Submodule ℂ V).map (linMap g⁻¹)).map (linMap g)) = U
          rw [← map_linMap_mul, mul_inv_cancel, map_linMap_one]) }
    ext x
    change T (g x) = g (T x)
    simp only [T, LinearMap.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_coe, map_sum]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun U _ => ?_
    change ((U : Submodule ℂ V).map (linMap g)).starProjection (g x) = _
    rw [starProjection_map_linMap]
    simp [LinearIsometryEquiv.coe_inv]
  have : Nontrivial V := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : W = ⊥ => h𝒲.bot_notMem (h ▸ hW))
    exact ⟨⟨y, 0, hy0⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isIrreducible hirr hcomm
  -- Compare the coefficients of `T (e W') = c • e W'` in the basis `e`.
  have key := hc (e ⟨W', hW'⟩)
  rw [hT] at key
  have hsum : ∑ U : 𝒲, (inner ℂ (e U) (e ⟨W', hW'⟩) -
      (if U = ⟨W', hW'⟩ then c else 0)) • e U = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, key, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self]
  have h0 := Fintype.linearIndependent_iff.mp hind _ hsum ⟨W, hW⟩
  have hne' : (⟨W, hW⟩ : 𝒲) ≠ ⟨W', hW'⟩ := fun h => hne (congrArg Subtype.val h)
  simp only [hne', ↓reduceIte, sub_zero] at h0
  have hWe := heU ⟨W, hW⟩
  have hW'e := heU ⟨W', hW'⟩
  simp only at hWe hW'e
  rw [hWe, hW'e, Submodule.isOrtho_span]
  rintro u rfl v rfl
  exact h0

/-- Unit vectors in the lines of a system of imprimitivity of an irreducible unitary reflection
group form an orthonormal basis. -/
theorem exists_orthonormalBasis (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) [Fintype 𝒲]
    (e : 𝒲 → V) (he : ∀ U, ‖e U‖ = 1) (heU : ∀ U : 𝒲, e U ∈ (U : Submodule ℂ V)) :
    ∃ b : OrthonormalBasis 𝒲 ℂ V, ⇑b = e ∧ ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U := by
  classical
  have hline : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ e U := fun U => by
    have he0 : e U ≠ 0 := fun h => by have := he U; rw [h, norm_zero] at this; exact zero_ne_one this
    refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr (heU U))
      ?_).symm
    rw [finrank_span_singleton he0, finrank_eq_one hG hirr h𝒲 U.2]
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro U U'
    split_ifs with h
    · subst h
      rw [inner_self_eq_norm_sq_to_K, he]; simp
    · exact (isOrtho_of_mem hG hirr h𝒲 U.2 U'.2 (fun h' => h (Subtype.ext h'))).inner_eq
        (heU U) (heU U')
  have hsp : ⊤ ≤ span ℂ (Set.range e) := by
    rw [← h𝒲.sSup_eq_top]
    refine sSup_le fun U hU => ?_
    rw [show U = ℂ ∙ e ⟨U, hU⟩ from hline ⟨U, hU⟩]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨U, hU⟩, rfl⟩)
  refine ⟨OrthonormalBasis.mk hon hsp, OrthonormalBasis.coe_mk hon hsp, fun U => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact hline U

section AdaptedBasis

variable [Fintype 𝒲] (b : OrthonormalBasis 𝒲 ℂ V)

omit [FiniteDimensional ℂ V] in
/-- An element of `G` maps the basis vector of a line to a multiple of the basis vector of the
image line. -/
theorem exists_apply_basis (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G) (U : 𝒲) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧
      g (b U) = θ • b ⟨(U : Submodule ℂ V).map (linMap g), map_mem_of_mem h𝒲 hg U.2⟩ := by
  have hmem : g (b U) ∈ (U : Submodule ℂ V).map (linMap g) :=
    ⟨b U, by rw [hb U]; exact Submodule.mem_span_singleton_self _, rfl⟩
  rw [show (U : Submodule ℂ V).map (linMap g) = ℂ ∙ b ⟨_, map_mem_of_mem h𝒲 hg U.2⟩ from
    hb ⟨_, map_mem_of_mem h𝒲 hg U.2⟩] at hmem
  obtain ⟨θ, hθ⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨θ, ?_, hθ.symm⟩
  have := congrArg norm hθ
  rwa [norm_smul, b.orthonormal.1, mul_one, LinearIsometryEquiv.norm_map, b.orthonormal.1] at this

omit [FiniteDimensional ℂ V] in
/-- A reflection fixing every line of an orthonormal basis acts as `diag(1, …, ζ, …, 1)`. -/
theorem exists_apply_basis_of_forall_map_eq (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U)
    {r : V ≃ₗᵢ[ℂ] V} (hr : IsReflection (linMap r))
    (hfix : ∀ U : 𝒲, (U : Submodule ℂ V).map (linMap r) = U) :
    ∃ U₀ : 𝒲, ∃ ζ : ℂ, ζ ≠ 1 ∧ r (b U₀) = ζ • b U₀ ∧ ∀ U ≠ U₀, r (b U) = b U := by
  classical
  obtain ⟨a, ha, ζ, hζ1, hra, hfa⟩ := exists_root r hr
  have hr1 : ∀ x, r x = x + ((ζ - 1) * inner ℂ a x) • a := fun x => by
    simpa using pow_apply_of_root r ha hra hfa 1 x
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, inner ℂ (b U₀) a ≠ 0 := by
    by_contra! h
    exact ha0 (by rw [← b.sum_repr' a]; simp [h])
  have hU₀' : inner ℂ a (b U₀) ≠ 0 := fun h => hU₀ (inner_eq_zero_symm.mp h)
  -- `r` fixes the line of `b U₀`, so `a` is orthogonal to all other basis vectors.
  obtain ⟨η, hη⟩ : ∃ η : ℂ, r (b U₀) = η • b U₀ := by
    have hmem : r (b U₀) ∈ (U₀ : Submodule ℂ V).map (linMap r) :=
      ⟨b U₀, by rw [hb U₀]; exact Submodule.mem_span_singleton_self _, rfl⟩
    rw [hfix U₀, hb U₀] at hmem
    obtain ⟨η, hη⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨η, hη.symm⟩
  have horth : ∀ U ≠ U₀, inner ℂ a (b U) = 0 := by
    intro U hU
    have h := congrArg (inner ℂ (b U)) ((hr1 (b U₀)).symm.trans hη)
    simp only [inner_add_right, inner_smul_right, hbb, hU, ↓reduceIte, mul_zero, zero_add] at h
    have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr hζ1) hU₀')
    exact inner_eq_zero_symm.mp this
  have hsum : inner ℂ a (b U₀) * inner ℂ (b U₀) a = 1 := by
    have := b.sum_inner_mul_inner a a
    rw [Fintype.sum_eq_single U₀ fun U hU => by rw [horth U hU, zero_mul],
      inner_self_eq_norm_sq_to_K, ha] at this
    simpa using this
  refine ⟨U₀, ζ, hζ1, ?_, fun U hU => by rw [hr1, horth U hU, mul_zero, zero_smul, add_zero]⟩
  have ha' : a = inner ℂ (b U₀) a • b U₀ := by
    conv_lhs => rw [← b.sum_repr' a]
    exact Fintype.sum_eq_single U₀ fun U hU => by
      rw [inner_eq_zero_symm.mp (horth U hU), zero_smul]
  rw [hr1]
  nth_rw 2 [ha']
  rw [smul_smul]
  nth_rw 1 [← one_smul ℂ (b U₀)]
  rw [← add_smul]
  congr 1
  linear_combination (ζ - 1) * hsum

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 2.7] A reflection in `G` which maps the line `W` to another line `W'` interchanges
`W` and `W'`, fixes the basis vectors of all other lines, and acts on `b W`, `b W'` by
`b W ↦ θ b W'`, `b W' ↦ θ⁻¹ b W`. -/
theorem apply_basis_of_map_ne (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsReflection (linMap r)) {W W' : 𝒲}
    (hWW' : (W : Submodule ℂ V).map (linMap r) = W') (hne : W ≠ W') :
    ∃ θ : ℂ, θ ≠ 0 ∧ r (b W) = θ • b W' ∧ r (b W') = θ⁻¹ • b W ∧
      ∀ U, U ≠ W → U ≠ W' → r (b U) = b U := by
  classical
  obtain ⟨a, ha, ζ, hζ1, hra, hfa⟩ := exists_root r hr
  have hr1 : ∀ x, r x = x + ((ζ - 1) * inner ℂ a x) • a := fun x => by
    simpa using pow_apply_of_root r ha hra hfa 1 x
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  -- The image of a basis vector lies on the image line.
  have himage : ∀ U U' : 𝒲, (U : Submodule ℂ V).map (linMap r) = U' →
      ∃ θ : ℂ, r (b U) = θ • b U' := by
    intro U U' h
    have hmem : r (b U) ∈ (U : Submodule ℂ V).map (linMap r) :=
      ⟨b U, by rw [hb U]; exact Submodule.mem_span_singleton_self _, rfl⟩
    rw [h, hb U'] at hmem
    obtain ⟨θ, hθ⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨θ, hθ.symm⟩
  obtain ⟨θ, hθ⟩ := himage W W' hWW'
  have hne' : W' ≠ W := hne.symm
  have e1 := (hr1 (b W)).symm.trans hθ
  have e1W := congrArg (inner ℂ (b W)) e1
  have e1W' := congrArg (inner ℂ (b W')) e1
  simp only [inner_add_right, inner_smul_right, hbb, hne, hne', ↓reduceIte, mul_one, mul_zero,
    zero_add] at e1W e1W'
  have hc : (ζ - 1) * inner ℂ a (b W) ≠ 0 := by
    intro h; rw [h, zero_mul, add_zero] at e1W; exact one_ne_zero e1W
  -- `a` is orthogonal to the basis vectors of all other lines, which `r` therefore fixes.
  have horth : ∀ U, U ≠ W → U ≠ W' → inner ℂ a (b U) = 0 := by
    intro U hUW hUW'
    have h := congrArg (inner ℂ (b U)) e1
    simp only [inner_add_right, inner_smul_right, hbb, hUW, hUW', ↓reduceIte, mul_zero,
      zero_add] at h
    exact inner_eq_zero_symm.mp ((mul_eq_zero.mp h).resolve_left hc)
  have hfixU : ∀ U, U ≠ W → U ≠ W' → r (b U) = b U := fun U h₁ h₂ => by
    rw [hr1, horth U h₁ h₂, mul_zero, zero_smul, add_zero]
  -- `r` maps `W'` back to `W`.
  have hW'W : (W' : Submodule ℂ V).map (linMap r) = W := by
    have hinj : Function.Injective (Submodule.map (linMap r)) :=
      Submodule.map_injective_of_injective r.injective
    set U'' : 𝒲 := ⟨(W' : Submodule ℂ V).map (linMap r), map_mem_of_mem h𝒲 hrG W'.2⟩
    by_contra hU''W
    have hU''W : U'' ≠ W := fun h => hU''W (congrArg Subtype.val h)
    by_cases hU''W' : U'' = W'
    · exact hne (Subtype.ext (hinj (hWW'.trans (congrArg Subtype.val hU''W').symm)))
    · have hfix : (U'' : Submodule ℂ V).map (linMap r) = U'' := by
        rw [hb U'', Submodule.map_span, Set.image_singleton, linMap_apply,
          hfixU U'' hU''W hU''W']
      exact hU''W' (Subtype.ext (hinj hfix))
  obtain ⟨θ', hθ'⟩ := himage W' W hW'W
  have e2 := (hr1 (b W')).symm.trans hθ'
  have e2W := congrArg (inner ℂ (b W)) e2
  have e2W' := congrArg (inner ℂ (b W')) e2
  simp only [inner_add_right, inner_smul_right, hbb, hne, hne', ↓reduceIte, mul_one, mul_zero,
    zero_add] at e2W e2W'
  have hθθ' : θ * θ' = 1 := by
    linear_combination -θ * e2W - (ζ - 1) * inner ℂ a (b W') * inner ℂ (b W) a * e1W' +
      (ζ - 1) * inner ℂ a (b W') * inner ℂ (b W') a * e1W - e2W'
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθθ'
  refine ⟨θ, hθ0, hθ, ?_, hfixU⟩
  rw [hθ', eq_inv_of_mul_eq_one_right hθθ']

omit [FiniteDimensional ℂ V] in
/-- A reflection in `G` which moves the line `U` to `U'` maps every other line onto itself. -/
theorem map_eq_of_map_ne (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsReflection (linMap r)) {U U' : 𝒲} (hUU' : (U : Submodule ℂ V).map (linMap r) = U')
    (hne : U ≠ U') {W : 𝒲} (hWU : W ≠ U) (hWU' : W ≠ U') :
    (W : Submodule ℂ V).map (linMap r) = W := by
  obtain ⟨θ, -, -, -, hfix⟩ := apply_basis_of_map_ne b h𝒲 hb hrG hr hUU' hne
  rw [hb W, Submodule.map_span, Set.image_singleton, linMap_apply, hfix W hWU hWU']

end AdaptedBasis

omit [FiniteDimensional ℂ V] in
/-- Any two lines of a system of imprimitivity of an irreducible unitary reflection group are
interchanged by a reflection of the group. -/
theorem exists_isReflection_map_eq (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) [Fintype 𝒲]
    (b : OrthonormalBasis 𝒲 ℂ V) (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U)
    {W₁ W : 𝒲} (hne : W₁ ≠ W) :
    ∃ r ∈ G, IsReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = W := by
  classical
  -- The lines reachable from `W₁` by a reflection.
  let C : Set (Submodule ℂ V) := {U | U = W₁ ∨
    ∃ r ∈ G, IsReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = U}
  -- Every reflection of `G` maps `C ∩ 𝒲` into `C`.
  have hrefl : ∀ s ∈ G, IsReflection (linMap s) → ∀ U ∈ 𝒲, U ∈ C → U.map (linMap s) ∈ C := by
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
      map_eq_of_map_ne b h𝒲 hb hs hsr (U := ⟨U, hU𝒲⟩)
        (U' := ⟨U.map (linMap s), map_mem_of_mem h𝒲 hs hU𝒲⟩) rfl
        (fun h => hfix (congrArg Subtype.val h).symm)
        (fun h => hUW₁ (congrArg Subtype.val h).symm)
        (fun h => hW₁ (congrArg Subtype.val h).symm)
    refine Or.inr ⟨s * r * s⁻¹, G.mul_mem (G.mul_mem hs hrG) (G.inv_mem hs),
      isReflection_conj s hr, ?_⟩
    have hsW₁' : (W₁ : Submodule ℂ V).map (linMap s⁻¹) = W₁ := by
      conv_lhs => rw [← hsW₁]
      rw [← map_linMap_mul, inv_mul_cancel, map_linMap_one]
    rw [map_linMap_mul, map_linMap_mul, hsW₁', hrU]
  -- Hence every element of `G` maps `C ∩ 𝒲` into `C`.
  have hall : ∀ g ∈ G, ∀ U ∈ 𝒲, U ∈ C → U.map (linMap g) ∈ C := by
    intro g hg
    rw [← hG.2] at hg
    induction hg using Subgroup.closure_induction'' with
    | mem s hs => exact hrefl s hs.1 hs.2
    | inv_mem s hs => exact hrefl s⁻¹ (G.inv_mem hs.1) (isReflection_inv hs.2)
    | one => intro U _ hU; rwa [map_linMap_one]
    | mul g h hg hh ihg ihh =>
      intro U hU𝒲 hU
      rw [map_linMap_mul]
      have hhG : h ∈ G := hG.2 ▸ hh
      exact ihg _ (map_mem_of_mem h𝒲 hhG hU𝒲) (ihh U hU𝒲 hU)
  obtain ⟨g, hg, hgW⟩ := exists_map_eq hirr h𝒲 W₁.2 W.2
  have hWC := hall g hg W₁ W₁.2 (Or.inl rfl)
  rw [hgW] at hWC
  rcases hWC with h | h
  · exact absurd (Subtype.ext h).symm hne
  · exact h

/-- After rescaling the basis vectors as in [LT, proof of Theorem 2.14] (`b W = r_W (b W₁)` for
reflections `r_W` interchanging `W₁` and `W`), every permutation of the lines is realized by an
element of `G` permuting the basis vectors. -/
theorem exists_basis_perm (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) [Fintype 𝒲]
    (b₀ : OrthonormalBasis 𝒲 ℂ V) (hb₀ : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b₀ U) (W₁ : 𝒲) :
    ∃ b : OrthonormalBasis 𝒲 ℂ V, (∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U) ∧
      ∀ σ : Equiv.Perm 𝒲, ∃ P ∈ G, ∀ U, P (b U) = b (σ U) := by
  classical
  have hex : ∀ W : 𝒲, ∃ r ∈ G, W ≠ W₁ →
      IsReflection (linMap r) ∧ (W₁ : Submodule ℂ V).map (linMap r) = W := by
    intro W
    by_cases hW : W = W₁
    · exact ⟨1, G.one_mem, fun h => absurd hW h⟩
    · obtain ⟨r, hrG, hr, hrW⟩ := exists_isReflection_map_eq hG hirr h𝒲 b₀ hb₀ (Ne.symm hW)
      exact ⟨r, hrG, fun _ => ⟨hr, hrW⟩⟩
  choose r hrG hr using hex
  let e : 𝒲 → V := fun W => if W = W₁ then b₀ W₁ else r W (b₀ W₁)
  have he : ∀ W, ‖e W‖ = 1 := fun W => by
    simp only [e]; split_ifs
    · exact b₀.orthonormal.1 W₁
    · rw [LinearIsometryEquiv.norm_map]; exact b₀.orthonormal.1 W₁
  have hb₀W₁ : b₀ W₁ ∈ (W₁ : Submodule ℂ V) := by
    rw [hb₀ W₁]; exact Submodule.mem_span_singleton_self _
  have heU : ∀ W : 𝒲, e W ∈ (W : Submodule ℂ V) := fun W => by
    simp only [e]; split_ifs with h
    · subst h; exact hb₀W₁
    · rw [← (hr W h).2]; exact ⟨b₀ W₁, hb₀W₁, rfl⟩
  obtain ⟨b, hbe, hb⟩ := exists_orthonormalBasis hG hirr h𝒲 e he heU
  -- `r W` acts on `b` as the transposition of `W₁` and `W`.
  have hswap : ∀ W, W ≠ W₁ → ∀ U, r W (b U) = b (Equiv.swap W₁ W U) := by
    intro W hW
    obtain ⟨θ, hθ0, hθ, hθ', hfix⟩ :=
      apply_basis_of_map_ne b h𝒲 hb (hrG W) (hr W hW).1 (hr W hW).2 (Ne.symm hW)
    have hrb : r W (b W₁) = b W := by
      rw [hbe]; simp only [e, hW, ↓reduceIte]
    have hθ1 : θ = 1 := by
      have h := hθ.symm.trans hrb
      exact smul_left_injective ℂ (b.orthonormal.ne_zero W) (by simpa using h)
    intro U
    by_cases hU₁ : U = W₁
    · subst hU₁; rw [Equiv.swap_apply_left, hrb]
    by_cases hUW : U = W
    · subst hUW; rw [Equiv.swap_apply_right, hθ', hθ1, inv_one, one_smul]
    · rw [Equiv.swap_apply_of_ne_of_ne hU₁ hUW, hfix U hU₁ hUW]
  -- The permutations realized by elements of `G` form a subgroup containing all transpositions.
  let S := permSubgroup b G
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
  have htop : S = ⊤ := permSubgroup_eq_top fun i j hij => hS _ ⟨i, j, hij, rfl⟩
  exact ⟨b, hb, fun σ => (htop ▸ Subgroup.mem_top σ : σ ∈ S)⟩

/-- A finite subgroup of `ℂˣ` of order `k` consists of the `k`-th roots of unity. -/
theorem mem_iff_pow_card_eq_one (H : Subgroup ℂˣ) [Finite H] (x : ℂˣ) :
    x ∈ H ↔ x ^ Nat.card H = 1 := by
  set k := Nat.card H
  have hle : H ≤ rootsOfUnity k ℂ := fun y hy => by
    rw [mem_rootsOfUnity]
    have := pow_card_eq_one' (G := H) (x := ⟨y, hy⟩)
    exact congrArg Subtype.val this
  have : NeZero k := ⟨Nat.card_pos.ne'⟩
  have heq : H = rootsOfUnity k ℂ := Subgroup.eq_of_le_of_card_ge hle (card_rootsOfUnity ℂ k)
  rw [heq, mem_rootsOfUnity]

/-- Two distinct points can be moved to two prescribed distinct points by a permutation. -/
theorem exists_perm_apply_eq_apply_eq {α : Type*} [DecidableEq α] {a a' c c' : α} (ha : a ≠ a')
    (hc : c ≠ c') : ∃ σ : Equiv.Perm α, σ a = c ∧ σ a' = c' := by
  set τ := Equiv.swap a c
  have hτ : τ a' ≠ c := fun h => ha (τ.injective ((Equiv.swap_apply_left a c).trans h.symm))
  refine ⟨Equiv.swap (τ a') c' * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ) hc]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

omit [FiniteDimensional ℂ V] in
theorem mulSingle_symm_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (W : ι) (y : ℂˣ)
    (U : ι) : (Pi.mulSingle W y : ι → ℂˣ) (σ.symm U) = (Pi.mulSingle (σ W) y : ι → ℂˣ) U := by
  by_cases h : U = σ W
  · subst h; simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne]
    exact fun h' => h (by rw [← h', Equiv.apply_symm_apply])

omit [FiniteDimensional ℂ V] in
/-- [LT, proof of Theorem 2.14] If every permutation of the lines is realized by an element of
`G` permuting the basis vectors `b`, then `G = G(m, p, n)` with respect to `b`. -/
theorem exists_eq_monomialGroup_of_basis (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲) [Fintype 𝒲]
    (b : OrthonormalBasis 𝒲 ℂ V) (hb : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b U)
    (hperm : ∀ σ : Equiv.Perm 𝒲, ∃ P ∈ G, ∀ U, P (b U) = b (σ U)) {W₁ W₂ : 𝒲}
    (h12 : W₁ ≠ W₂) : ∃ m p : ℕ, 1 < m ∧ p ∣ m ∧ G = monomialGroup b m p := by
  classical
  have : Finite G := hG.1
  -- The diagonal elements of `G`, as a subgroup of `𝒲 → ℂˣ`.
  let Dg := diagSubgroup b G
  have hDg : ∀ t, t ∈ Dg ↔ ∃ g ∈ G, ∀ U, g (b U) = (t U : ℂ) • b U := fun t => Iff.rfl
  -- Conjugating by permutations permutes the diagonal entries.
  have hconj : ∀ t ∈ Dg, ∀ σ : Equiv.Perm 𝒲, (fun U => t (σ.symm U)) ∈ Dg := by
    rintro t ⟨g, hg, hgt⟩ σ
    obtain ⟨P, hP, hPσ⟩ := hperm σ
    refine ⟨P * g * P⁻¹, G.mul_mem (G.mul_mem hP hg) (G.inv_mem hP), fun U => ?_⟩
    have hPinv : P⁻¹ (b U) = b (σ.symm U) := by
      have := hPσ (σ.symm U)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hPinv, hgt, map_smul, hPσ, Equiv.apply_symm_apply]
  -- Diagonal entries are roots of unity of order dividing `|G|`.
  set n := Nat.card G
  have hn : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hDgpow : ∀ t ∈ Dg, ∀ U, t U ^ n = 1 := by
    rintro t ⟨g, hg, hgt⟩ U
    have hgn : g ^ n = 1 := congrArg Subtype.val (pow_card_eq_one' (G := G) (x := ⟨g, hg⟩))
    have hpow : ∀ k : ℕ, (g ^ k) (b U) = ((t U : ℂ) ^ k) • b U := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, hgt, map_smul, ih,
          smul_smul, pow_succ, mul_comm]
    have h1 := hpow n
    rw [hgn, LinearIsometryEquiv.coe_one, id] at h1
    have h2 : (1 : ℂ) = (t U : ℂ) ^ n :=
      smul_left_injective ℂ (b.orthonormal.ne_zero U) (by simpa using h1)
    exact Units.ext (by simpa using h2.symm)
  let φ : ℂˣ →* (𝒲 → ℂˣ) := (MonoidHom.mulSingle (fun _ => ℂˣ) W₁).comp invMonoidHom *
    MonoidHom.mulSingle (fun _ => ℂˣ) W₂
  have hφ : ∀ x, φ x = Pi.mulSingle W₁ x⁻¹ * Pi.mulSingle W₂ x := fun x => rfl
  -- `D₂ = {x | diag(x⁻¹, x, 1, …, 1) ∈ G}` and `H₁ = {x | diag(x, 1, …, 1) ∈ G}`.
  let D₂ := Dg.comap φ
  let H₁ := Dg.comap (MonoidHom.mulSingle (fun _ => ℂˣ) W₁)
  have hD₂ : ∀ x, x ∈ D₂ ↔ Pi.mulSingle W₁ x⁻¹ * Pi.mulSingle W₂ x ∈ Dg := fun x => Iff.rfl
  have hH₁ : ∀ x, x ∈ H₁ ↔ Pi.mulSingle W₁ x ∈ Dg := fun x => Iff.rfl
  have hD₂le : D₂ ≤ rootsOfUnity n ℂ := fun x hx => by
    rw [mem_rootsOfUnity]
    have := hDgpow _ hx W₂
    rwa [hφ, Pi.mul_apply, Pi.mulSingle_eq_of_ne h12.symm, Pi.mulSingle_eq_same, one_mul] at this
  have hH₁le : H₁ ≤ rootsOfUnity n ℂ := fun x hx => by
    rw [mem_rootsOfUnity]
    have := hDgpow _ hx W₁
    rwa [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at this
  have : Finite D₂ := Finite.of_injective _ (Subgroup.inclusion_injective hD₂le)
  have : Finite H₁ := Finite.of_injective _ (Subgroup.inclusion_injective hH₁le)
  set m := Nat.card D₂
  set q := Nat.card H₁
  have hm : ∀ x, x ∈ D₂ ↔ x ^ m = 1 := mem_iff_pow_card_eq_one D₂
  have hq : ∀ x, x ∈ H₁ ↔ x ^ q = 1 := mem_iff_pow_card_eq_one H₁
  have hH₁D₂ : H₁ ≤ D₂ := by
    intro x hx
    rw [hH₁] at hx
    have h := hconj _ hx (Equiv.swap W₁ W₂)
    simp only [mulSingle_symm_apply, Equiv.swap_apply_left] at h
    rw [hD₂]
    exact Dg.mul_mem (by rw [Pi.mulSingle_inv]; exact Dg.inv_mem hx) h
  have hqm : q ∣ m := Subgroup.card_dvd_of_le hH₁D₂
  have hm0 : 0 < m := Nat.card_pos
  have hq0 : 0 < q := Nat.card_pos
  have hmq : m / (m / q) = q := Nat.div_div_self hqm hm0.ne'
  -- `diag(x⁻¹, …, x, …)`, with `x` at position `U`, lies in `G` for every `m`-th root of unity.
  have hK2 : ∀ x : ℂˣ, x ^ m = 1 → ∀ U,
      Pi.mulSingle W₁ x⁻¹ * Pi.mulSingle U x ∈ Dg := by
    intro x hx U
    by_cases hU : U = W₁
    · subst hU
      rw [← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one]
      exact Dg.one_mem
    have h := hconj _ ((hD₂ x).mp ((hm x).mpr hx)) (Equiv.swap W₂ U)
    convert h using 1
    funext V'
    simp only [Pi.mul_apply]
    rw [mulSingle_symm_apply, mulSingle_symm_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h12 (Ne.symm hU)]
  -- Every reflection of `G` lies in `G(m, p, n)`, `p = m / q`.
  have hle : G ≤ monomialGroup b m (m / q) := by
    conv_lhs => rw [← hG.2]
    refine (Subgroup.closure_le _).mpr ?_
    rintro r ⟨hrG, hr⟩
    rw [SetLike.mem_coe, mem_monomialGroup]
    by_cases hfix : ∀ U : 𝒲, (U : Submodule ℂ V).map (linMap r) = U
    · obtain ⟨U₀, ζ, -, hrU₀, hrU⟩ := exists_apply_basis_of_forall_map_eq b hb hr hfix
      have hζ0 : ζ ≠ 0 := ne_zero_of_apply_basis_eq b hrU₀
      set z := Units.mk0 ζ hζ0
      have ht : Pi.mulSingle U₀ z ∈ Dg := ⟨r, hrG, fun U => by
        by_cases hU : U = U₀
        · subst hU; rw [Pi.mulSingle_eq_same]; exact hrU₀
        · rw [Pi.mulSingle_eq_of_ne hU, Units.val_one, one_smul]; exact hrU U hU⟩
      have h := hconj _ ht (Equiv.swap U₀ W₁)
      simp only [mulSingle_symm_apply, Equiv.swap_apply_left] at h
      have hzq : z ^ q = 1 := (hq z).mp ((hH₁ z).mpr h)
      have hζq : ζ ^ q = 1 := by simpa [z] using congrArg Units.val hzq
      refine ⟨1, fun U => if U = U₀ then ζ else 1, fun U => ?_, ?_, fun U => ?_⟩
      · dsimp only
        split_ifs
        · obtain ⟨k, hk⟩ := hqm; rw [hk, pow_mul, hζq, one_pow]
        · exact one_pow m
      · rw [Finset.prod_ite_eq' Finset.univ U₀]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [hmq, hζq]
      · by_cases hU : U = U₀
        · subst hU; simp [hrU₀]
        · simp [hU, hrU U hU]
    · push Not at hfix
      obtain ⟨W, hW⟩ := hfix
      set W' : 𝒲 := ⟨_, map_mem_of_mem h𝒲 hrG W.2⟩
      have hWW' : W ≠ W' := fun h => hW (congrArg Subtype.val h).symm
      obtain ⟨θ, hθ0, hθ, hθ', hfixU⟩ :=
        apply_basis_of_map_ne b h𝒲 hb hrG hr (W' := W') rfl hWW'
      set z := Units.mk0 θ hθ0
      obtain ⟨Q, hQ, hQσ⟩ := hperm (Equiv.swap W W')
      have ht : Pi.mulSingle W z⁻¹ * Pi.mulSingle W' z ∈ Dg := ⟨r * Q, G.mul_mem hrG hQ, fun U => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hQσ, Pi.mul_apply]
        by_cases hU : U = W
        · rw [hU, Equiv.swap_apply_left, hθ', Pi.mulSingle_eq_same,
            Pi.mulSingle_eq_of_ne hWW', mul_one]
          simp [z]
        by_cases hU' : U = W'
        · rw [hU', Equiv.swap_apply_right, hθ, Pi.mulSingle_eq_of_ne hWW'.symm,
            Pi.mulSingle_eq_same, one_mul]
          simp [z]
        · rw [Equiv.swap_apply_of_ne_of_ne hU hU', hfixU U hU hU', Pi.mulSingle_eq_of_ne hU,
            Pi.mulSingle_eq_of_ne hU', mul_one, Units.val_one, one_smul]⟩
      obtain ⟨σ, hσW, hσW'⟩ := exists_perm_apply_eq_apply_eq hWW' h12
      have h := hconj _ ht σ
      have h' : Pi.mulSingle W₁ z⁻¹ * Pi.mulSingle W₂ z ∈ Dg := by
        convert h using 1
        funext V'
        simp only [Pi.mul_apply]
        rw [mulSingle_symm_apply, mulSingle_symm_apply, hσW, hσW']
      have hzm : z ^ m = 1 := (hm z).mp ((hD₂ z).mpr h')
      have hθm : θ ^ m = 1 := by simpa [z] using congrArg Units.val hzm
      have hθm' : θ⁻¹ ^ m = 1 := by rw [inv_pow, hθm, inv_one]
      refine ⟨Equiv.swap W W', fun U => if U = W then θ else if U = W' then θ⁻¹ else 1,
        fun U => ?_, ?_, fun U => ?_⟩
      · dsimp only
        split_ifs
        · exact hθm
        · exact hθm'
        · exact one_pow m
      · rw [Finset.prod_eq_mul W W' hWW' (fun c _ hc => by simp [hc.1, hc.2]) (by simp)
          (by simp)]
        simp [hWW'.symm, hθ0]
      · by_cases hU : U = W
        · rw [hU, Equiv.swap_apply_left, hθ]; simp
        by_cases hU' : U = W'
        · rw [hU', Equiv.swap_apply_right, hθ']; simp [hWW'.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hU hU', hfixU U hU hU']; simp [hU, hU']
  -- Conversely, `G(m, p, n) ≤ G`.
  have hge : monomialGroup b m (m / q) ≤ G := by
    rintro g ⟨σ, θ, hθ, hprod, hg⟩
    rw [hmq] at hprod
    have hθ0 : ∀ U, θ U ≠ 0 := fun U => ne_zero_of_apply_basis_eq b (hg U)
    let t : 𝒲 → ℂˣ := fun U => Units.mk0 (θ U) (hθ0 U)
    have htm : ∀ U, t U ^ m = 1 := fun U => Units.ext (by simp [t, hθ U])
    have hprodq : (∏ U, t U) ^ q = 1 := Units.ext (by simp [t, hprod])
    have ht : t ∈ Dg := by
      rw [← mulSingle_prod_mul_prod W₁ t]
      exact Dg.mul_mem ((hH₁ _).mp ((hq _).mpr hprodq))
        (Dg.prod_mem fun U _ => hK2 (t U) (htm U) U)
    obtain ⟨h, hhG, hht⟩ := ht
    obtain ⟨P, hP, hPσ⟩ := hperm σ
    have hgPh : g = P * h := by
      have hlin : (g.toLinearEquiv : V →ₗ[ℂ] V) = ((P * h).toLinearEquiv : V →ₗ[ℂ] V) :=
        b.toBasis.ext fun U => by
          simp only [OrthonormalBasis.coe_toBasis, LinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_mul,
            Function.comp_apply]
          rw [hg, hht, map_smul, hPσ]
          rfl
      exact LinearIsometryEquiv.ext fun v => LinearMap.congr_fun hlin v
    rw [hgPh]
    exact G.mul_mem hP hhG
  refine ⟨m, m / q, ?_, Nat.div_dvd_of_dvd hqm, le_antisymm hle hge⟩
  -- If `m = 1`, then `G` fixes the vector `∑ b U`, contradicting irreducibility.
  by_contra! hm1
  have hm1' : m = 1 := by omega
  set v₀ := ∑ U, b U
  have hfix : ∀ g ∈ G, g v₀ = v₀ := by
    intro g hg
    obtain ⟨σ, θ, hθ, -, hgθ⟩ := hle hg
    have hθ1 : ∀ U, θ U = 1 := fun U => by have := hθ U; rwa [hm1', pow_one] at this
    simp only [v₀, map_sum, hgθ, hθ1, one_smul]
    exact Equiv.sum_comp σ b
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have := congrArg (inner ℂ (b W₁)) h
    rw [inner_zero_right, inner_sum] at this
    simp [orthonormal_iff_ite.mp b.orthonormal] at this
  have hinv : ∀ f ∈ linMaps (G : Set (V ≃ₗᵢ[ℂ] V)), (ℂ ∙ v₀).map f ≤ ℂ ∙ v₀ := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Submodule.map_span, Set.image_singleton, linMap_apply, hfix g hg]
  rcases hirr (ℂ ∙ v₀) hinv with h | h
  · exact hv₀ (Submodule.span_singleton_eq_bot.mp h)
  · have h1 := finrank_span_singleton (K := ℂ) hv₀
    rw [h, finrank_top, finrank_eq_card_basis b.toBasis] at h1
    have : 1 < Fintype.card 𝒲 := Fintype.one_lt_card_iff_nontrivial.mpr ⟨W₁, W₂, h12⟩
    omega

/-- **Shephard–Todd** [LT, Theorem 2.14]. An irreducible imprimitive unitary reflection group in
a space of dimension `n` satisfies `n > 1` and is the group `G(m, p, n)` with respect to some
orthonormal basis, for some `m > 1` and some divisor `p` of `m`. -/
theorem exists_eq_monomialGroup (hG : IsUnitaryReflectionGroup G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (himp : IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    1 < finrank ℂ V ∧ ∃ (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) (m p : ℕ),
      1 < m ∧ p ∣ m ∧ G = monomialGroup b m p := by
  classical
  obtain ⟨𝒲, h𝒲⟩ := isImprimitive_iff.mp himp
  have : Fintype 𝒲 := (WellFoundedGT.finite_of_sSupIndep h𝒲.sSupIndep).fintype
  have hunit : ∀ U : 𝒲, ∃ e : V, ‖e‖ = 1 ∧ (U : Submodule ℂ V) = ℂ ∙ e := fun U =>
    exists_norm_eq_one_eq_span (finrank_eq_one hG hirr h𝒲 U.2)
  choose e he heU using hunit
  obtain ⟨b₀, -, hb₀⟩ := exists_orthonormalBasis hG hirr h𝒲 e he fun U => by
    rw [heU U]; exact Submodule.mem_span_singleton_self _
  obtain ⟨W₁, hW₁, W₂, hW₂, h12⟩ := h𝒲.nontrivial
  have h12' : (⟨W₁, hW₁⟩ : 𝒲) ≠ ⟨W₂, hW₂⟩ := fun h => h12 (congrArg Subtype.val h)
  obtain ⟨b, hb, hperm⟩ := exists_basis_perm hG hirr h𝒲 b₀ hb₀ ⟨W₁, hW₁⟩
  obtain ⟨m, p, hm, hpm, hGeq⟩ :=
    exists_eq_monomialGroup_of_basis hG hirr h𝒲 b hb hperm h12'
  have hcard : Fintype.card 𝒲 = finrank ℂ V := (finrank_eq_card_basis b.toBasis).symm
  have hn : 1 < finrank ℂ V := by
    rw [← hcard]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨_, _, h12'⟩
  refine ⟨hn, b.reindex (Fintype.equivFinOfCardEq hcard), m, p, hm, hpm, ?_⟩
  rw [monomialGroup_reindex, hGeq]

omit [FiniteDimensional ℂ V] in
/-- If `g (b k) = θ • b (σ k)` and `g (b k) = c • b l` with `θ ≠ 0`, then `σ k = l` and `θ = c`. -/
theorem eq_of_apply_basis_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V)
    {σ : Equiv.Perm ι} {k l : ι} {θ c : ℂ} (hθ : θ ≠ 0) (h : θ • b (σ k) = c • b l) :
    σ k = l ∧ θ = c := by
  classical
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hσ : σ k = l := by
    by_contra hne
    have := congrArg (inner ℂ (b (σ k))) h
    simp [inner_smul_right, hbb, hne] at this
    exact hθ this
  refine ⟨hσ, ?_⟩
  rw [hσ] at h
  exact smul_left_injective ℂ (b.orthonormal.ne_zero l) h

omit [FiniteDimensional ℂ V] in
/-- [LT, Lemma 2.8] The reflections of `G(m, p, n)` are the maps `diag(1, …, θ, …, 1)` with
`θ ≠ 1`, `θ ^ (m / p) = 1`, and the maps `b i ↦ θ b j`, `b j ↦ θ⁻¹ b i` (`i ≠ j`), fixing the
other basis vectors, with `θ ^ m = 1`. -/
theorem isReflection_iff_of_mem_monomialGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) {m p : ℕ} (hm : 0 < m) {r : V ≃ₗᵢ[ℂ] V}
    (hrM : r ∈ monomialGroup b m p) :
    IsReflection (linMap r) ↔
      (∃ i, ∃ θ : ℂ, θ ≠ 1 ∧ θ ^ (m / p) = 1 ∧ r (b i) = θ • b i ∧ ∀ k, k ≠ i → r (b k) = b k) ∨
      (∃ i j, ∃ θ : ℂ, i ≠ j ∧ θ ^ m = 1 ∧ r (b i) = θ • b j ∧ r (b j) = θ⁻¹ • b i ∧
        ∀ k, k ≠ i → k ≠ j → r (b k) = b k) := by
  have hfin : IsOfFinOrder r := (monomialGroup b m p).subtype.isOfFinOrder
    (@isOfFinOrder_of_finite _ _ (finite_monomialGroup b hm p) ⟨r, hrM⟩)
  obtain ⟨σ, θ, hθ, hprod, hrb⟩ := hrM
  have hθ0 : ∀ k, θ k ≠ 0 := fun k => ne_zero_of_apply_basis_eq b (hrb k)
  constructor
  · intro hr
    -- Index the coordinate lines by themselves and apply Lemma 2.7.
    let 𝒲 : Set (Submodule ℂ V) := Set.range fun i => ℂ ∙ b i
    have hinj : Function.Injective fun i => ℂ ∙ b i := by
      intro i j h
      by_contra hij
      have h' : ℂ ∙ b i = ℂ ∙ b j := h
      have : b i ∈ ℂ ∙ b j := by rw [← h']; exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
      have := eq_of_apply_basis_eq b (σ := 1) (k := i) (l := j) (θ := 1) (c := c) one_ne_zero
        (by simpa using hc.symm)
      exact hij this.1
    let e : ι ≃ 𝒲 := Equiv.ofInjective _ hinj
    have : Fintype 𝒲 := Fintype.ofEquiv ι e
    set b' := b.reindex e
    have hb'e : ∀ i, b' (e i) = b i := fun i => by
      simp [b', OrthonormalBasis.reindex_apply]
    have hb' : ∀ U : 𝒲, (U : Submodule ℂ V) = ℂ ∙ b' U := by
      intro U
      obtain ⟨i, rfl⟩ := e.surjective U
      rw [hb'e]; rfl
    by_cases hfix : ∀ U : 𝒲, (U : Submodule ℂ V).map (linMap r) = U
    · left
      obtain ⟨U₀, ζ, hζ1, hrU₀, hrU⟩ := exists_apply_basis_of_forall_map_eq b' hb' hr hfix
      obtain ⟨i, rfl⟩ := e.surjective U₀
      rw [hb'e] at hrU₀
      have hk : ∀ k, k ≠ i → r (b k) = b k := fun k hk => by
        have := hrU (e k) (fun h => hk (e.injective h))
        rwa [hb'e] at this
      -- The diagonal entries of `r` are `ζ` at `i` and `1` elsewhere.
      have hθk : ∀ k, θ k = if k = i then ζ else 1 := fun k => by
        split_ifs with h
        · subst h
          exact (eq_of_apply_basis_eq b (hθ0 k) ((hrb k).symm.trans hrU₀)).2
        · exact (eq_of_apply_basis_eq b (hθ0 k)
            ((hrb k).symm.trans ((hk k h).trans (one_smul ℂ _).symm))).2
      refine ⟨i, ζ, hζ1, ?_, hrU₀, hk⟩
      have : ∏ k, θ k = ζ := by
        rw [Finset.prod_congr rfl fun k _ => hθk k, Finset.prod_ite_eq']; simp
      rwa [this] at hprod
    · right
      push Not at hfix
      obtain ⟨W, hW⟩ := hfix
      have hn : 1 < Fintype.card ι := by
        rw [Fintype.card_congr e]
        exact Fintype.one_lt_card_iff_nontrivial.mpr
          ⟨W, ⟨_, map_mem_of_mem (isSystemOfImprimitivity_monomialGroup b m p (by
            by_contra! h1
            have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1
            apply hW
            obtain ⟨i, hi⟩ := W.2
            have hσi : σ i = i := Subsingleton.elim _ _
            rw [← hi, Submodule.map_span, Set.image_singleton, linMap_apply, hrb, hσi,
              Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hθ0 i))])) ⟨σ, θ, hθ, hprod, hrb⟩
              W.2⟩, fun h => hW (congrArg Subtype.val h).symm⟩
      have h𝒲 := isSystemOfImprimitivity_monomialGroup b m p hn
      set W' : 𝒲 := ⟨_, map_mem_of_mem h𝒲 ⟨σ, θ, hθ, hprod, hrb⟩ W.2⟩
      have hWW' : W ≠ W' := fun h => hW (congrArg Subtype.val h).symm
      obtain ⟨c, hc0, hcW, hcW', hcfix⟩ :=
        apply_basis_of_map_ne b' h𝒲 hb' ⟨σ, θ, hθ, hprod, hrb⟩ hr (W' := W') rfl hWW'
      obtain ⟨i, hi⟩ := e.surjective W
      obtain ⟨j, hj⟩ := e.surjective W'
      rw [← hi, ← hj, hb'e, hb'e] at hcW hcW'
      have hij : i ≠ j := fun h => hWW' (hi ▸ hj ▸ congrArg e h)
      refine ⟨i, j, c, hij, ?_, hcW, hcW', fun k hki hkj => ?_⟩
      · have := (eq_of_apply_basis_eq b (hθ0 i) ((hrb i).symm.trans hcW)).2
        rw [← this]; exact hθ i
      · have := hcfix (e k) (fun h => hki (e.injective (h.trans hi.symm)))
          (fun h => hkj (e.injective (h.trans hj.symm)))
        rwa [hb'e] at this
  · rintro (⟨i, η, hη1, -, hri, hrk⟩ | ⟨i, j, η, hij, -, hri, hrj, hrk⟩)
    · refine isReflection_of_sub_mem b hfin (v := b i) (fun k => ?_) ⟨i, ?_⟩
      · by_cases hk : k = i
        · subst hk; rw [hri]
          exact Submodule.mem_span_singleton.mpr ⟨1 - η, by rw [sub_smul, one_smul]⟩
        · rw [hrk k hk, sub_self]; exact Submodule.zero_mem _
      · rw [hri]; intro h
        exact hη1 (smul_left_injective ℂ (b.orthonormal.ne_zero i) (by simpa using h))
    · have hη0 : η ≠ 0 := ne_zero_of_apply_basis_eq b hri
      refine isReflection_of_sub_mem b hfin (v := b i - η • b j) (fun k => ?_) ⟨i, ?_⟩
      · by_cases hki : k = i
        · subst hki; rw [hri]; exact Submodule.mem_span_singleton_self _
        by_cases hkj : k = j
        · subst hkj; rw [hrj]
          exact Submodule.mem_span_singleton.mpr ⟨-η⁻¹, by
            rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hη0]; module⟩
        · rw [hrk k hki hkj, sub_self]; exact Submodule.zero_mem _
      · rw [hri]; intro h
        exact hij (eq_of_apply_basis_eq b (σ := 1) (k := j) (l := i) (c := 1) hη0
          (by simpa using h)).1.symm

end ComplexReflectionGroup
