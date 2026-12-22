/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.LineGroupOrder

/-!
# The orders of the primitive reflection groups

We compute the orders of the groups of the primitive types of the Shephard–Todd classification.

## The groups of type `A`

Let `b₀, …, bₙ` be a simplex. The group `W(A_n)` permutes the vectors `bᵢ`
(`ComplexReflectionGroup.exists_apply_eq_of_mem_aGroup`), and this gives an isomorphism of
`W(A_n)` with the symmetric group `S_{n+1}`: an element is determined by its action on the span of
the simplex and fixes its orthogonal complement, and the reflection in `b_i - b_j` acts as the
transposition of `i` and `j`. Hence `|W(A_n)| = (n + 1)!` (`ComplexReflectionGroup.card_aGroup`).

## The groups of type `H₃`

We use the order formula `|W(L)| = |W(L) v| · |W(L_v)|` of
`ComplexReflectionGroup.card_lineReflectionGroup`, with `L = H₃` and `v = σ₀ = e₀ - e₁`. The lines of
`H₃` are the lines of `σ_k = e₀ - ζ₅^k e₁`, `z_A(s)` and `z_B(s)` for `k, s < 5`; they are pairwise
distinct (`ComplexReflectionGroup.ncard_h3Lines`), and `W(H₃)` is transitive on them
(`ComplexReflectionGroup.orbit_h3Lines`). After rescaling, the vectors `σ_k`, `z_A(s)`, `z_B(s)` have
real inner products, so the only scalars `c` with `c σ₀` in the orbit of `σ₀` are `±1`. Hence the
orbit of `σ₀` has `30` elements. The lines orthogonal to `σ₀` are the lines of `z_A(0)` and
`z_B(0)`, which are orthogonal to each other, so the stabilizer of `σ₀` has order `4`. Hence
`|W(H₃)| = 120` (`ComplexReflectionGroup.card_of_isPrimGroup_h3`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Type `A` -/

section A

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → V}

omit [Fintype ι] [DecidableEq ι] in
/-- `W(A_n)` fixes the orthogonal complement of the span of the simplex. -/
theorem apply_eq_self_of_mem_aGroup {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ lineReflectionGroup (dLines b 1))
    {x : V} (hx : x ∈ (span ℂ (Set.range b))ᗮ) : g x = x := by
  have hgen : ∀ ℓ ∈ dLines b 1, lineReflection ℓ x = x := by
    rintro ℓ ⟨i, j, -, ζ, hζ, rfl⟩
    have hle : ℂ ∙ (b i - ζ • b j) ≤ span ℂ (Set.range b) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact sub_mem (subset_span ⟨i, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩))
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.orthogonal_le hle hx)
  induction hg using Subgroup.closure_induction'' with
  | mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; exact hgen ℓ hℓ
  | inv_mem g hg => obtain ⟨ℓ, hℓ, rfl⟩ := hg; rw [lineReflection_inv]; exact hgen ℓ hℓ
  | one => rfl
  | mul g h _ _ hg hh => rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hh, hg]

omit [FiniteDimensional ℂ V] in
theorem IsSimplex.injective [Nontrivial ι] (hb : IsSimplex b) : Function.Injective b := by
  intro i j h
  by_contra hij
  have := hb.inner_self_sub hij
  rw [h, sub_self, inner_zero_left] at this
  norm_num at this

/-- **The order of `W(A_n)`** is `(n + 1)!`. -/
theorem card_aGroup [Nontrivial ι] (hb : IsSimplex b) :
    Nat.card (lineReflectionGroup (dLines b 1)) = (Fintype.card ι).factorial := by
  set W := lineReflectionGroup (dLines b 1)
  have hinj := hb.injective
  -- Each element of `W` permutes the simplex.
  have hex := fun g : W => exists_apply_eq_of_mem_aGroup hb g.2
  choose f hf using hex
  have huniq : ∀ (g : W) (σ : Equiv.Perm ι), (∀ k, (g : V ≃ₗᵢ[ℂ] V) (b k) = b (σ k)) →
      ∀ k, f g k = σ k := fun g σ h k => hinj ((hf g k).symm.trans (h k))
  have hbij : ∀ g : W, Function.Bijective (f g) := fun g =>
    Finite.injective_iff_bijective.mp fun i j h =>
      hinj ((g : V ≃ₗᵢ[ℂ] V).injective (by rw [hf, hf, h]))
  let φ : W →* Equiv.Perm ι :=
    { toFun := fun g => Equiv.ofBijective (f g) (hbij g)
      map_one' := Equiv.ext fun k => huniq 1 1 (fun k => rfl) k
      map_mul' := fun g h => Equiv.ext fun k => huniq (g * h) (Equiv.ofBijective (f g) (hbij g) *
        Equiv.ofBijective (f h) (hbij h)) (fun k => by
          change (g : V ≃ₗᵢ[ℂ] V) ((h : V ≃ₗᵢ[ℂ] V) (b k)) = _
          rw [hf h k, hf g]; rfl) k }
  have hφ : ∀ (g : W) k, (g : V ≃ₗᵢ[ℂ] V) (b k) = b (φ g k) := fun g k => hf g k
  -- `φ` is injective.
  have hφinj : Function.Injective φ := by
    intro g h hgh
    apply Subtype.ext
    set K := span ℂ (Set.range b)
    have hK : ∀ x ∈ K, (g : V ≃ₗᵢ[ℂ] V) x = (h : V ≃ₗᵢ[ℂ] V) x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [hφ, hφ, hgh]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, map_smul, hx]
    ext x
    have hdec : x = K.starProjection x + (x - K.starProjection x) := by abel
    rw [hdec, map_add, map_add, hK _ (K.starProjection_apply_mem x),
      apply_eq_self_of_mem_aGroup g.2 (K.sub_starProjection_mem_orthogonal x),
      apply_eq_self_of_mem_aGroup h.2 (K.sub_starProjection_mem_orthogonal x)]
  -- `φ` is surjective: its image contains the transpositions.
  have hφsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨i, j, hij, rfl⟩
    have hmem : lineReflection (ℂ ∙ (b i - b j)) ∈ W :=
      Subgroup.subset_closure ⟨_, ⟨i, j, hij, 1, one_pow _, by rw [one_smul]⟩, rfl⟩
    refine ⟨⟨_, hmem⟩, Equiv.ext fun k => ?_⟩
    exact huniq ⟨_, hmem⟩ (Equiv.swap i j) (fun k => hb.lineReflection_apply hij k) k
  rw [Nat.card_congr (MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card]

end A

/-! ### Type `H₃` -/

section H3

variable {e0 e1 u : V}

theorem map_span_lineReflection {y : V} (hy : inner ℂ y y = (2 : ℂ)) (x : V) :
    (ℂ ∙ x).map (linMap (lineReflection (ℂ ∙ y))) = ℂ ∙ (x - inner ℂ y x • y) := by
  rw [Submodule.map_span, Set.image_singleton]
  exact congrArg (ℂ ∙ ·) (lineReflection_apply_of_inner_self_eq_two hy x)

omit [FiniteDimensional ℂ V] in
theorem span_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (x : V) : ℂ ∙ (c • x) = ℂ ∙ x :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) x

theorem rootA_pos : 0 < rootA := Real.sqrt_pos.mpr (by positivity)
theorem rootB_pos : 0 < rootB := Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_five])
theorem heightA_pos : 0 < heightA := Real.sqrt_pos.mpr (by linarith [sqrt_five_lt_five])
theorem heightB_pos : 0 < heightB := Real.sqrt_pos.mpr (by positivity)

theorem zeta5_pow_eq_conj {a b : ℕ} (h : (a + b) % 5 = 0) :
    zeta5 ^ b = starRingEnd ℂ (zeta5 ^ a) := by
  rw [conj_zeta5_pow]; exact zeta5_pow_eq_of_mod (by omega)

theorem im_zeta5_add {a b : ℕ} (h : (a + b) % 5 = 0) : (zeta5 ^ a + zeta5 ^ b).im = 0 := by
  rw [zeta5_pow_eq_conj h, Complex.add_conj]; simp

theorem im_I_mul_zeta5_sub {a b : ℕ} (h : (a + b) % 5 = 0) :
    (Complex.I * (zeta5 ^ a - zeta5 ^ b)).im = 0 := by
  rw [zeta5_pow_eq_conj h, Complex.sub_conj]; simp

theorem zeta5_pow_ne {s : ℕ} (hs : s < 5) (hs0 : s ≠ 0) : zeta5 ^ s ≠ zeta5 ^ (4 * s) := by
  intro h
  rw [zeta5_pow_mod (4 * s)] at h
  have := isPrimitiveRoot_zeta5.pow_inj hs (Nat.mod_lt _ (by norm_num)) h
  omega

theorem zeta5_ne_zero : zeta5 ≠ 0 := isPrimitiveRoot_zeta5.ne_zero (by norm_num)

variable (hst : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u)
include hst hu

omit [FiniteDimensional ℂ V] hst in
theorem inner_dir_zA (s : ℕ) : inner ℂ u (zA e0 e1 u s) = heightA := by
  rw [zA, inner_add_right, inner_smul_right, inner_smul_right, inner_dir_vS hu, hu.uu]; simp

omit [FiniteDimensional ℂ V] hst in
theorem inner_dir_zB (s : ℕ) : inner ℂ u (zB e0 e1 u s) = heightB := by
  rw [zB, inner_add_right, inner_smul_right, inner_smul_right, inner_dir_vS hu, hu.uu]; simp

omit [FiniteDimensional ℂ V] hst in
theorem inner_dir_starRoot (k : ℕ) : inner ℂ u (e0 - zeta5 ^ k • e1) = 0 := by
  simp [inner_sub_right, inner_smul_right, hu.ue0, hu.ue1]

omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_zA (k s : ℕ) :
    inner ℂ (e0 - zeta5 ^ k • e1) (zA e0 e1 u s) =
      rootA * (zeta5 ^ s - zeta5 ^ (4 * k) * zeta5 ^ (4 * s)) := by
  rw [zA, inner_add_right, inner_smul_right, inner_smul_right, inner_starRoot_vS hst,
    inner_starRoot_dir hu, mul_zero, add_zero]

omit [FiniteDimensional ℂ V] in
theorem inner_starRoot_zB (k s : ℕ) :
    inner ℂ (e0 - zeta5 ^ k • e1) (zB e0 e1 u s) =
      -rootB * (zeta5 ^ s - zeta5 ^ (4 * k) * zeta5 ^ (4 * s)) := by
  rw [zB, inner_add_right, inner_smul_right, inner_smul_right, inner_starRoot_vS hst,
    inner_starRoot_dir hu, mul_zero, add_zero]

omit [FiniteDimensional ℂ V] in
/-- The lines spanned by the vectors `z_A(s)`, `s < 5`, are pairwise distinct. -/
theorem eq_of_span_zA_eq {s t : ℕ} (hs : s < 5) (ht : t < 5)
    (h : ℂ ∙ zA e0 e1 u s = ℂ ∙ zA e0 e1 u t) : s = t := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self _)
  have h1 := congrArg (inner ℂ u) hc
  rw [inner_smul_right, inner_dir_zA hu, inner_dir_zA hu] at h1
  have hc1 : c = 1 := by
    have : (heightA : ℂ) ≠ 0 := by exact_mod_cast heightA_pos.ne'
    exact (mul_eq_right₀ this).mp h1
  rw [hc1, one_smul] at hc
  have h2 := congrArg (inner ℂ e0) hc
  rw [inner_e0_zA hst hu, inner_e0_zA hst hu] at h2
  have : (rootA : ℂ) ≠ 0 := by exact_mod_cast rootA_pos.ne'
  exact (isPrimitiveRoot_zeta5.pow_inj ht hs (mul_left_cancel₀ this h2)).symm

omit [FiniteDimensional ℂ V] in
theorem eq_of_span_zB_eq {s t : ℕ} (hs : s < 5) (ht : t < 5)
    (h : ℂ ∙ zB e0 e1 u s = ℂ ∙ zB e0 e1 u t) : s = t := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self _)
  have h1 := congrArg (inner ℂ u) hc
  rw [inner_smul_right, inner_dir_zB hu, inner_dir_zB hu] at h1
  have hc1 : c = 1 := by
    have : (heightB : ℂ) ≠ 0 := by exact_mod_cast heightB_pos.ne'
    exact (mul_eq_right₀ this).mp h1
  rw [hc1, one_smul] at hc
  have h2 := congrArg (inner ℂ e0) hc
  rw [inner_e0_zB hst hu, inner_e0_zB hst hu] at h2
  have : (-rootB : ℂ) ≠ 0 := by simpa using rootB_pos.ne'
  exact (isPrimitiveRoot_zeta5.pow_inj ht hs (mul_left_cancel₀ this h2)).symm

omit [FiniteDimensional ℂ V] in
theorem span_zA_ne_span_zB (s t : ℕ) : ℂ ∙ zA e0 e1 u s ≠ ℂ ∙ zB e0 e1 u t := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self _)
  have h1 := congrArg (fun x => ‖inner ℂ u x‖) hc
  have h2 := congrArg (fun x => ‖inner ℂ e0 x‖) hc
  simp only [inner_smul_right, inner_dir_zA hu, inner_dir_zB hu, inner_e0_zA hst hu,
    inner_e0_zB hst hu, norm_mul, norm_neg, norm_pow, isPrimitiveRoot_zeta5.norm'_eq_one
      (by norm_num), one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos rootA_pos, abs_of_pos rootB_pos, abs_of_pos heightA_pos,
    abs_of_pos heightB_pos] at h1 h2
  have key : rootA * heightB = heightA * rootB := by rw [← h1, ← h2]; ring
  have := congrArg (· ^ 2) key
  simp only [mul_pow, rootA_sq, rootB_sq, heightA_sq, heightB_sq] at this
  nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)]

omit [FiniteDimensional ℂ V] hst in
theorem span_starRoot_ne_span_zA (k s : ℕ) : ℂ ∙ (e0 - zeta5 ^ k • e1) ≠ ℂ ∙ zA e0 e1 u s := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (h.symm ▸ Submodule.mem_span_singleton_self (zA e0 e1 u s))
  have h1 := congrArg (inner ℂ u) hc
  rw [inner_smul_right, inner_dir_starRoot hu, mul_zero, inner_dir_zA hu] at h1
  exact heightA_pos.ne' (by exact_mod_cast h1.symm)

omit [FiniteDimensional ℂ V] hst in
theorem span_starRoot_ne_span_zB (k s : ℕ) : ℂ ∙ (e0 - zeta5 ^ k • e1) ≠ ℂ ∙ zB e0 e1 u s := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (h.symm ▸ Submodule.mem_span_singleton_self (zB e0 e1 u s))
  have h1 := congrArg (inner ℂ u) hc
  rw [inner_smul_right, inner_dir_starRoot hu, mul_zero, inner_dir_zB hu] at h1
  exact heightB_pos.ne' (by exact_mod_cast h1.symm)

omit [FiniteDimensional ℂ V] in
/-- **`H₃` has `15` lines.** -/
theorem ncard_h3Lines : (h3Lines e0 e1 u).ncard = 15 := by
  classical
  have hrA : Set.range (fun s => ℂ ∙ zA e0 e1 u s) =
      ((Finset.range 5).image fun s => ℂ ∙ zA e0 e1 u s : Finset _) := by
    ext ℓ
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s % 5, Nat.mod_lt _ (by norm_num), by rw [zA_congr (Nat.mod_mod s 5)]⟩
    · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
  have hrB : Set.range (fun s => ℂ ∙ zB e0 e1 u s) =
      ((Finset.range 5).image fun s => ℂ ∙ zB e0 e1 u s : Finset _) := by
    ext ℓ
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s % 5, Nat.mod_lt _ (by norm_num), by rw [zB_congr (Nat.mod_mod s 5)]⟩
    · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
  have hcA : (Set.range fun s => ℂ ∙ zA e0 e1 u s).ncard = 5 := by
    rw [hrA, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro s hs t ht hst'
    exact eq_of_span_zA_eq hst hu (by simpa using hs) (by simpa using ht) hst'
  have hcB : (Set.range fun s => ℂ ∙ zB e0 e1 u s).ncard = 5 := by
    rw [hrB, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro s hs t ht hst'
    exact eq_of_span_zB_eq hst hu (by simpa using hs) (by simpa using ht) hst'
  have hcD : (dLines ![e0, e1] 5).ncard = 5 := by
    rw [ncard_dLines hst.orthonormal (by norm_num)]; rfl
  have hfD : (dLines ![e0, e1] 5).Finite := Set.finite_of_ncard_ne_zero (by rw [hcD]; norm_num)
  have hfA : (Set.range fun s => ℂ ∙ zA e0 e1 u s).Finite := by rw [hrA]; exact Finset.finite_toSet _
  have hfB : (Set.range fun s => ℂ ∙ zB e0 e1 u s).Finite := by rw [hrB]; exact Finset.finite_toSet _
  have hDA : Disjoint (dLines ![e0, e1] 5) (Set.range fun s => ℂ ∙ zA e0 e1 u s) := by
    rw [Set.disjoint_left]
    rintro ℓ hℓ ⟨s, rfl⟩
    obtain ⟨k, hk⟩ := mem_dLines_star_iff.mp hℓ
    exact span_starRoot_ne_span_zA hu k s hk.symm
  have hDAB : Disjoint (dLines ![e0, e1] 5 ∪ Set.range fun s => ℂ ∙ zA e0 e1 u s)
      (Set.range fun s => ℂ ∙ zB e0 e1 u s) := by
    rw [Set.disjoint_left]
    rintro ℓ (hℓ | ⟨s, rfl⟩) ⟨t, ht⟩
    · obtain ⟨k, hk⟩ := mem_dLines_star_iff.mp hℓ
      exact span_starRoot_ne_span_zB hu k t (hk ▸ ht).symm
    · exact span_zA_ne_span_zB hst hu s t ht.symm
  rw [h3Lines, Set.ncard_union_eq hDAB (hfD.union hfA) hfB, Set.ncard_union_eq hDA hfD hfA,
    hcD, hcA, hcB]

/-- **`W(H₃)` is transitive on the lines of `H₃`.** -/
theorem orbit_h3Lines (h3 : finrank ℂ V = 3) :
    {m | ∃ g ∈ lineReflectionGroup (h3Lines e0 e1 u),
      (ℂ ∙ (e0 - zeta5 ^ 0 • e1)).map (linMap g) = m} = h3Lines e0 e1 u := by
  set L := h3Lines e0 e1 u
  set O := {m | ∃ g ∈ lineReflectionGroup L, (ℂ ∙ (e0 - zeta5 ^ 0 • e1)).map (linMap g) = m}
  have hOL : O ⊆ L := by
    rintro _ ⟨g, hg, rfl⟩
    exact map_mem_of_mem_lineReflectionGroup (finite_h3Lines hst hu)
      (isStarClosed_h3Lines hst hu h3) hg _ (sig_mem_h3 0)
  refine le_antisymm hOL ?_
  -- `O` is closed under the reflections in the lines of `L`.
  have hstep : ∀ {x y : V}, inner ℂ y y = (2 : ℂ) → ℂ ∙ y ∈ L → ℂ ∙ x ∈ O →
      ℂ ∙ (x - inner ℂ y x • y) ∈ O := by
    rintro x y hy hyL ⟨g, hg, hgx⟩
    refine ⟨lineReflection (ℂ ∙ y) * g, mul_mem (Subgroup.subset_closure ⟨_, hyL, rfl⟩) hg, ?_⟩
    rw [show linMap (lineReflection (ℂ ∙ y) * g) =
      (linMap (lineReflection (ℂ ∙ y))).comp (linMap g) from rfl, Submodule.map_comp, hgx,
      map_span_lineReflection hy]
  have hO0 : ℂ ∙ (e0 - zeta5 ^ 0 • e1) ∈ O :=
    ⟨1, one_mem _, by rw [show linMap (1 : V ≃ₗᵢ[ℂ] V) = LinearMap.id from rfl, Submodule.map_id]⟩
  have hsmul : ∀ {c : ℂ} {x : V}, c ≠ 0 → ℂ ∙ (c • x) ∈ O → ℂ ∙ x ∈ O := fun hc h => by
    rwa [span_smul_of_ne_zero hc] at h
  -- The lines `σ_k`.
  have hS : ∀ k, ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ O := by
    intro k
    have h1 := hstep (inner_starRoot_self hst (3 * k)) (sig_mem_h3 _) hO0
    rw [starRoot_reflect hst] at h1
    have h2 := hsmul (neg_ne_zero.mpr (pow_ne_zero _ zeta5_ne_zero)) h1
    rwa [zeta5_pow_eq_of_mod (show (2 * (3 * k) + 4 * 0) % 5 = k % 5 by omega)] at h2
  -- The lines `z_A(s)` and `z_B(s)`.
  have hA : ∀ s, ℂ ∙ zA e0 e1 u s ∈ O → ∀ t, ℂ ∙ zA e0 e1 u t ∈ O := by
    intro s hs t
    have := hstep (inner_starRoot_self hst (4 * t + 4 * s)) (sig_mem_h3 _) hs
    rw [zA_reflect hst hu] at this
    rwa [zA_congr (show (4 * (4 * t + 4 * s) + 4 * s) % 5 = t % 5 by omega)] at this
  have hB : ∀ s, ℂ ∙ zB e0 e1 u s ∈ O → ∀ t, ℂ ∙ zB e0 e1 u t ∈ O := by
    intro s hs t
    have := hstep (inner_starRoot_self hst (4 * t + 4 * s)) (sig_mem_h3 _) hs
    rw [zB_reflect hst hu] at this
    rwa [zB_congr (show (4 * (4 * t + 4 * s) + 4 * s) % 5 = t % 5 by omega)] at this
  have hAB : ∀ s, ℂ ∙ zA e0 e1 u s ∈ O → ∀ t, ℂ ∙ zB e0 e1 u t ∈ O := by
    intro s hs
    have := hstep (inner_zA_self hst hu 2) (zA_mem_h3 2) (hA s hs 0)
    rw [zB_three_eq hst hu] at this
    exact hB 3 this
  have hBA : ∀ s, ℂ ∙ zB e0 e1 u s ∈ O → ∀ t, ℂ ∙ zA e0 e1 u t ∈ O := by
    intro s hs
    have := hstep (inner_zB_self hst hu 1) (zB_mem_h3 1) (hB s hs 0)
    rw [zA_four_eq hst hu, ← neg_one_smul ℂ (zA e0 e1 u 4),
      span_smul_of_ne_zero (by norm_num)] at this
    exact hA 4 this
  -- Reflecting `σ₀` in `z_A(2)` gives a line `z_A(s)` or `z_B(s)`.
  have hone : (∃ s, ℂ ∙ zA e0 e1 u s ∈ O) ∨ ∃ s, ℂ ∙ zB e0 e1 u s ∈ O := by
    set c := inner ℂ (zA e0 e1 u 2) (e0 - zeta5 ^ 0 • e1)
    set w := (e0 - zeta5 ^ 0 • e1) - c • zA e0 e1 u 2
    have hwO : ℂ ∙ w ∈ O := hstep (inner_zA_self hst hu 2) (zA_mem_h3 2) hO0
    have hc : c ≠ 0 := by
      rw [show c = starRingEnd ℂ (inner ℂ (e0 - zeta5 ^ 0 • e1) (zA e0 e1 u 2)) from
        (inner_conj_symm _ _).symm, inner_starRoot_zA hst hu, map_ne_zero]
      refine mul_ne_zero (by exact_mod_cast rootA_pos.ne') (sub_ne_zero.mpr ?_)
      simpa using zeta5_pow_ne (s := 2) (by norm_num) (by norm_num)
    have hwu : inner ℂ u w ≠ 0 := by
      rw [inner_sub_right, inner_smul_right, inner_dir_starRoot hu, inner_dir_zA hu, zero_sub,
        neg_ne_zero]
      exact mul_ne_zero hc (by exact_mod_cast heightA_pos.ne')
    rcases h3_cases (hOL hwO) with ⟨k, -, hk⟩ | ⟨s, -, hs⟩ | ⟨s, -, hs⟩
    · exfalso
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hk ▸ Submodule.mem_span_singleton_self w)
      apply hwu
      rw [← hd, inner_smul_right, inner_dir_starRoot hu, mul_zero]
    · exact Or.inl ⟨s, hs ▸ hwO⟩
    · exact Or.inr ⟨s, hs ▸ hwO⟩
  have hallA : ∀ t, ℂ ∙ zA e0 e1 u t ∈ O := by
    rcases hone with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hA s hs
    · exact hBA s hs
  have hallB : ∀ t, ℂ ∙ zB e0 e1 u t ∈ O := hAB 0 (hallA 0)
  intro ℓ hℓ
  rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · exact hS k
  · exact hallA s
  · exact hallB s

omit [FiniteDimensional ℂ V] hst hu in
theorem inner_I_smul_I_smul (x y : V) :
    inner ℂ (Complex.I • x) (Complex.I • y) = inner ℂ x y := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul]

omit [FiniteDimensional ℂ V] hu in
theorem im_inner_SS (k m : ℕ) :
    (inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1))
      (zeta5 ^ (2 * m) • (e0 - zeta5 ^ m • e1))).im = 0 := by
  have : inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) (zeta5 ^ (2 * m) • (e0 - zeta5 ^ m • e1))
      = zeta5 ^ (8 * k + 2 * m) + zeta5 ^ (12 * k + 3 * m) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hst.e00,
      hst.e11, hst.e01, hst.e10, conj_zeta5_pow]
    ring
  rw [this]; exact im_zeta5_add (by omega)

omit [FiniteDimensional ℂ V] in
theorem im_inner_SA (k s : ℕ) :
    (inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) (Complex.I • zA e0 e1 u s)).im = 0 := by
  have : inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) (Complex.I • zA e0 e1 u s) =
      rootA * (Complex.I * (zeta5 ^ (8 * k + s) - zeta5 ^ (12 * k + 4 * s))) := by
    rw [inner_smul_left, inner_smul_right, inner_starRoot_zA hst hu, conj_zeta5_pow]
    ring
  rw [this, Complex.im_ofReal_mul, im_I_mul_zeta5_sub (by omega), mul_zero]

omit [FiniteDimensional ℂ V] in
theorem im_inner_SB (k s : ℕ) :
    (inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) (Complex.I • zB e0 e1 u s)).im = 0 := by
  have : inner ℂ (zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) (Complex.I • zB e0 e1 u s) =
      ((-rootB : ℝ) : ℂ) * (Complex.I * (zeta5 ^ (8 * k + s) - zeta5 ^ (12 * k + 4 * s))) := by
    rw [inner_smul_left, inner_smul_right, inner_starRoot_zB hst hu, conj_zeta5_pow]
    push_cast; ring
  rw [this, Complex.im_ofReal_mul, im_I_mul_zeta5_sub (by omega), mul_zero]

omit [FiniteDimensional ℂ V] in
theorem im_inner_AA (s t : ℕ) :
    (inner ℂ (Complex.I • zA e0 e1 u s) (Complex.I • zA e0 e1 u t)).im = 0 := by
  rw [inner_I_smul_I_smul, inner_zA_zA hst hu hu, inner_vS_vS hst, hu.uu, ← pow_add, ← pow_add,
    Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, im_zeta5_add (by omega)]
  simp

omit [FiniteDimensional ℂ V] in
theorem im_inner_AB (s t : ℕ) :
    (inner ℂ (Complex.I • zA e0 e1 u s) (Complex.I • zB e0 e1 u t)).im = 0 := by
  rw [inner_I_smul_I_smul, inner_zA_zB hst hu hu, inner_vS_vS hst, hu.uu, ← pow_add, ← pow_add,
    Complex.add_im, ← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    im_zeta5_add (by omega)]
  simp

omit [FiniteDimensional ℂ V] in
theorem im_inner_BB (s t : ℕ) :
    (inner ℂ (Complex.I • zB e0 e1 u s) (Complex.I • zB e0 e1 u t)).im = 0 := by
  rw [inner_I_smul_I_smul, inner_zB_zB hst hu hu, inner_vS_vS hst, hu.uu, ← pow_add, ← pow_add,
    Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, im_zeta5_add (by omega)]
  simp

omit [FiniteDimensional ℂ V] hst hu in
theorem im_inner_swap {x y : V} (h : (inner ℂ y x).im = 0) : (inner ℂ x y).im = 0 := by
  rw [← inner_conj_symm, Complex.conj_im, h, neg_zero]

/-- The scalars `c` with `c σ₀` in the orbit of `σ₀ = e₀ - e₁` are `±1`. -/
theorem ncard_scalars_h3 :
    {c : ℂ | ∃ g ∈ lineReflectionGroup (h3Lines e0 e1 u),
      g (e0 - zeta5 ^ 0 • e1) = c • (e0 - zeta5 ^ 0 • e1)}.ncard = 2 := by
  set S : Set V := (Set.range fun k : ℕ => zeta5 ^ (2 * k) • (e0 - zeta5 ^ k • e1)) ∪
    (Set.range fun s => Complex.I • zA e0 e1 u s) ∪ (Set.range fun s => Complex.I • zB e0 e1 u s)
  refine ncard_scalars_orbit_real (S := S) ?_ ?_ ?_ (sig_ne_zero hst 0) (sig_mem_h3 0)
  · rintro x ((⟨k, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) y ((⟨m, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact im_inner_SS hst k m
    · exact im_inner_SA hst hu k t
    · exact im_inner_SB hst hu k t
    · exact im_inner_swap (im_inner_SA hst hu m s)
    · exact im_inner_AA hst hu s t
    · exact im_inner_AB hst hu s t
    · exact im_inner_swap (im_inner_SB hst hu m s)
    · exact im_inner_swap (im_inner_AB hst hu t s)
    · exact im_inner_BB hst hu s t
  · intro ℓ hℓ
    rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
    · exact ⟨_, Or.inl (Or.inl ⟨k, rfl⟩),
        (span_smul_of_ne_zero (pow_ne_zero _ zeta5_ne_zero) _).symm⟩
    · exact ⟨_, Or.inl (Or.inr ⟨s, rfl⟩), (span_smul_of_ne_zero Complex.I_ne_zero _).symm⟩
    · exact ⟨_, Or.inr ⟨s, rfl⟩, (span_smul_of_ne_zero Complex.I_ne_zero _).symm⟩
  · exact Or.inl (Or.inl ⟨0, by simp⟩)

/-- The lines of `H₃` orthogonal to `σ₀ = e₀ - e₁` are the lines of `z_A(0)` and `z_B(0)`. -/
theorem orthLines_h3Lines :
    orthLines (h3Lines e0 e1 u) (e0 - zeta5 ^ 0 • e1) =
      {ℂ ∙ zA e0 e1 u 0, ℂ ∙ zB e0 e1 u 0} := by
  have hA : ∀ s, inner ℂ (zA e0 e1 u s) (e0 - zeta5 ^ 0 • e1) =
      starRingEnd ℂ (rootA * (zeta5 ^ s - zeta5 ^ (4 * 0) * zeta5 ^ (4 * s))) := fun s => by
    rw [← inner_starRoot_zA hst hu, inner_conj_symm]
  have hB : ∀ s, inner ℂ (zB e0 e1 u s) (e0 - zeta5 ^ 0 • e1) =
      starRingEnd ℂ (-rootB * (zeta5 ^ s - zeta5 ^ (4 * 0) * zeta5 ^ (4 * s))) := fun s => by
    rw [← inner_starRoot_zB hst hu, inner_conj_symm]
  ext ℓ
  simp only [orthLines, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hℓ, hv⟩
    rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
      exact absurd hv (inner_starRoot_ne_zero hst k 0)
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hA, map_eq_zero] at hv
      by_contra hs0
      have hs0 : s ≠ 0 := fun h => hs0 (Or.inl (by rw [h]))
      refine (mul_ne_zero (by exact_mod_cast rootA_pos.ne') (sub_ne_zero.mpr ?_)) hv
      simpa using zeta5_pow_ne hs hs0
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hB, map_eq_zero] at hv
      by_contra hs0
      have hs0 : s ≠ 0 := fun h => hs0 (Or.inr (by rw [h]))
      refine (mul_ne_zero (by simpa using rootB_pos.ne') (sub_ne_zero.mpr ?_)) hv
      simpa using zeta5_pow_ne hs hs0
  · rintro (rfl | rfl)
    · exact ⟨zA_mem_h3 0, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hA]; simp⟩
    · exact ⟨zB_mem_h3 0, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hB]; simp⟩

omit [FiniteDimensional ℂ V] in
theorem inner_zA_zB_zero : inner ℂ (zA e0 e1 u 0) (zB e0 e1 u 0) = 0 := by
  have key : heightA * heightB = 2 * (rootA * rootB) := by
    refine eq_of_sq_eq_sq (by positivity [heightA_pos, heightB_pos])
      (by positivity [rootA_pos, rootB_pos]) ?_
    rw [mul_pow, mul_pow, mul_pow, heightA_sq, heightB_sq, rootA_sq, rootB_sq]
    ring
  rw [inner_zA_zB hst hu hu, inner_vS_self hst, hu.uu]
  push_cast
  rw [show (heightA : ℂ) * heightB = 2 * (rootA * rootB) by exact_mod_cast key]
  ring

/-- **The order of `W(H₃)`** is `120`. -/
theorem card_h3 (h3 : finrank ℂ V = 3) (hspan : Submodule.span ℂ (Set.range ![e0, e1, u]) = ⊤) :
    Nat.card (lineReflectionGroup (h3Lines e0 e1 u)) = 120 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have := finite_lineReflectionGroup (finite_h3Lines hst hu) (isLineSystem_h3Lines hst hu)
    (isStarClosed_h3Lines hst hu h3) (not_isDecomposable_h3Lines hst hu) (sSup_h3Lines hst hu hspan)
  have horth : ℂ ∙ zB e0 e1 u 0 ≤ (ℂ ∙ zA e0 e1 u 0)ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_zA_zB_zero hst hu
  rw [card_lineReflectionGroup (isLineSystem_h3Lines hst hu) (rootLines_h3Lines hst hu h3 hspan)
    (e0 - zeta5 ^ 0 • e1), ncard_orbit_eq_mul (sig_ne_zero hst 0), orbit_h3Lines hst hu h3,
    ncard_h3Lines hst hu, ncard_scalars_h3 hst hu, orthLines_h3Lines hst hu,
    card_lineReflectionGroup_pair (finrank_span_singleton (zA_ne_zero hst hu 0))
      (finrank_span_singleton (zB_ne_zero hst hu 0)) horth]

omit hst hu in
/-- **The groups of type `H₃`** have order `120`. -/
theorem card_of_isPrimGroup_h3 {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : IsPrimGroup G .H3) :
    Nat.card G = 120 := by
  obtain ⟨h3, e0, e1, u, hst, hu, rfl⟩ := hG
  have ho := h3_basis_orthonormal hst hu
  exact card_h3 hst hu h3
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [h3]))

end H3

end ComplexReflectionGroup
