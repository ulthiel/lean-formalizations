module

public import Ulthiel.ComplexReflectionGroup.HigherRank

/-!
# The groups `W(H₃)`, `W(H₄)` and `W(J₃^{(5)})`

Tools for the existence of the groups `W(H₃)`, `W(H₄)` and `W(J₃^{(5)})`: reflections conjugated by
isometries, indecomposability through a core, the angles of `B_N^{(2)}`, and the elementary
properties of the model `H₃` through a `5`-star.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Real

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Tools

theorem span_map_eq (g : V ≃ₗᵢ[ℂ] V) (x : V) : (ℂ ∙ x).map (linMap g) = ℂ ∙ g x := by
  rw [Submodule.map_span, Set.image_singleton, linMap_apply]

theorem lineReflection_lineReflection (ℓ : Submodule ℂ V) (v : V) :
    lineReflection ℓ (lineReflection ℓ v) = v := by
  have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g v) (lineReflection_mul_self ℓ)
  simpa using this

/-- Conjugating the reflection in `⟨w⟩` by an involutive isometry `g`. -/
theorem lineReflection_conj {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ v, g (g v) = v) (w x : V) :
    lineReflection (ℂ ∙ g w) x = g (lineReflection (ℂ ∙ w) (g x)) := by
  rw [lineReflection_apply, lineReflection_apply, Submodule.starProjection_singleton,
    Submodule.starProjection_singleton, map_sub, map_smul, map_smul, hg, LinearIsometryEquiv.norm_map]
  congr 3
  rw [← g.inner_map_map w (g x), hg]

/-- If the reflection in `⟨w⟩` sends `x` to `c y`, it sends the lines `⟨x⟩` and `⟨y⟩` to each
other. -/
theorem reflect_pair {w x y : V} {c : ℂ} (hw : inner ℂ w w = (2 : ℂ)) (hx : x ≠ 0)
    (heq : x - inner ℂ w x • w = c • y) :
    ℂ ∙ lineReflection (ℂ ∙ w) x = ℂ ∙ y ∧ ℂ ∙ lineReflection (ℂ ∙ w) y = ℂ ∙ x := by
  have hr := lineReflection_apply_of_inner_self_eq_two hw
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← hr] at heq
    exact hx ((LinearIsometryEquiv.map_eq_zero_iff _).mp heq)
  rw [← hr] at heq
  refine ⟨by rw [heq]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc) _, ?_⟩
  have hy : y = c⁻¹ • lineReflection (ℂ ∙ w) x := by rw [heq, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hy, map_smul, lineReflection_lineReflection]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hc)) _

theorem reflect_orth {w x : V} (hw : inner ℂ w w = (2 : ℂ)) (h0 : inner ℂ w x = 0) :
    lineReflection (ℂ ∙ w) x = x := by
  rw [lineReflection_apply_of_inner_self_eq_two hw, h0, zero_smul, sub_zero]

theorem reflect_self {w : V} : ℂ ∙ lineReflection (ℂ ∙ w) w = ℂ ∙ w := by
  rw [lineReflection_apply_of_mem (mem_span_singleton_self w), ← neg_one_smul ℂ w]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 : ℂ) (by norm_num)) w


/-- A line system containing an indecomposable subsystem `C` that meets every line
non-orthogonally is indecomposable. -/
theorem not_isDecomposable_of_core {C L : Set (Submodule ℂ V)} (hCL : C ⊆ L)
    (hC : ¬ IsDecomposable C) (hconn : ∀ ℓ ∈ L, ∃ c ∈ C, ¬ ℓ ⟂ c) : ¬ IsDecomposable L := by
  rintro ⟨A, B, hAB, hdisj, ⟨a, ha⟩, ⟨b, hb⟩, horth⟩
  have hmem : ∀ ℓ, ℓ ∈ L ↔ ℓ ∈ A ∨ ℓ ∈ B := fun ℓ => by rw [← hAB]; rfl
  by_cases hCA : C ⊆ A
  · obtain ⟨c, hc, hbc⟩ := hconn b ((hmem b).mpr (Or.inr hb))
    exact hbc (horth c (hCA hc) b hb).symm
  by_cases hCB : C ⊆ B
  · obtain ⟨c, hc, hac⟩ := hconn a ((hmem a).mpr (Or.inl ha))
    exact hac (horth a ha c (hCB hc))
  apply hC
  obtain ⟨c, hc, hcA⟩ := Set.not_subset.mp hCA
  obtain ⟨d, hd, hdB⟩ := Set.not_subset.mp hCB
  refine ⟨C ∩ A, C ∩ B, ?_, ?_, ?_, ?_, fun x hx y hy => horth x hx.2 y hy.2⟩
  · ext x; constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; rcases (hmem x).mp (hCL hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · exact Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp hdisj hx.2 hx'.2
  · refine ⟨d, hd, ?_⟩
    rcases (hmem d).mp (hCL hd) with h | h
    · exact h
    · exact absurd h hdB
  · refine ⟨c, hc, ?_⟩
    rcases (hmem c).mp (hCL hc) with h | h
    · exact absurd h hcA
    · exact h


/-- The generators `b p ± b q` and `b p` of the lines of `B_N^{(2)}`. -/
def IsBGen {ι : Type*} (b : ι → V) (x : V) : Prop :=
  (∃ p q : ι, p ≠ q ∧ ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ x = b p - (r : ℂ) • b q) ∨ ∃ p : ι, x = b p

/-- The angle condition `cos² ∈ {0, 1/4, 1/2, 1}`. -/
def BAngle (x y : V) : Prop :=
  ‖inner ℂ x y‖ ^ 2 = 0 ∨ 4 * ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ∨
    2 * ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ∨ ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2

omit [FiniteDimensional ℂ V] in
theorem BAngle.smul {x y : V} (h : BAngle x y) (c d : ℂ) : BAngle (c • x) (d • y) := by
  unfold BAngle at h ⊢
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, norm_smul,
    norm_smul]
  rcases h with h | h | h | h
  · left; rw [mul_pow, mul_pow, h]; ring
  · right; left; linear_combination (‖c‖ ^ 2 * ‖d‖ ^ 2) * h
  · right; right; left; linear_combination (‖c‖ ^ 2 * ‖d‖ ^ 2) * h
  · right; right; right; linear_combination (‖c‖ ^ 2 * ‖d‖ ^ 2) * h

omit [FiniteDimensional ℂ V] in
theorem bAngle_gen {ι : Type*} [DecidableEq ι] {b : ι → V} (hb : Orthonormal ℂ b) {x y : V}
    (hx : IsBGen b x) (hy : IsBGen b y) : BAngle x y := by
  have hbb : ∀ i j, inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 := fun i j =>
    orthonormal_iff_ite.mp hb i j
  have hnD : ∀ {p q' : ι}, p ≠ q' → ∀ {r : ℝ}, (r = 1 ∨ r = -1) →
      ‖b p - (r : ℂ) • b q'‖ ^ 2 = 2 := fun {p q'} hpq {r} hr => by
    have hrn : ‖(r : ℂ)‖ = 1 := by rcases hr with rfl | rfl <;> norm_num
    have h1 := inner_self_sub_smul_eq_two hb hpq hrn
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (b p - (r : ℂ) • b q')
    rw [h1] at h2
    have h3 : RCLike.re (2 : ℂ) = (2 : ℝ) := by simp
    linarith
  have hint : inner ℂ x y ∈ ({0, 1, -1, 2, -2} : Set ℂ) := by
    rcases hx with ⟨p, p', hpp, r, hr, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases hy with ⟨s, s', hss, t, ht, rfl⟩ | ⟨s, rfl⟩ <;>
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hbb,
        Complex.conj_ofReal]
    · rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> split_ifs <;>
        first | (norm_num; done) | (exfalso; simp_all)
    · rcases hr with rfl | rfl <;> split_ifs <;> first | (norm_num; done) | (exfalso; simp_all)
    · rcases ht with rfl | rfl <;> split_ifs <;> first | (norm_num; done) | (exfalso; simp_all)
    · split_ifs <;> norm_num
  have hq : ‖inner ℂ x y‖ ^ 2 = 0 ∨ ‖inner ℂ x y‖ ^ 2 = 1 ∨ ‖inner ℂ x y‖ ^ 2 = 4 := by
    rcases hint with h | h | h | h | h <;> rw [h] <;> norm_num
  unfold BAngle
  rcases hx with ⟨p, p', hpp, r, hr, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases hy with ⟨s, s', hss, t, ht, rfl⟩ | ⟨s, rfl⟩
  · rw [hnD hpp hr, hnD hss ht]
    rcases hq with h | h | h <;> rw [h] <;> norm_num
  · rw [hnD hpp hr, hb.1]
    rcases hq with h | h | h <;> rw [h] <;> norm_num
    -- `|(b p - r b p', b s)| ≤ 1`
    exfalso
    simp only [inner_sub_left, inner_smul_left, hbb, Complex.conj_ofReal] at h
    rcases hr with rfl | rfl <;> split_ifs at h <;> norm_num at h <;> simp_all
  · rw [hnD hss ht, hb.1]
    rcases hq with h | h | h <;> rw [h] <;> norm_num
    exfalso
    simp only [inner_sub_right, inner_smul_right, hbb] at h
    rcases ht with rfl | rfl <;> split_ifs at h <;> norm_num at h <;> simp_all
  · rw [hb.1, hb.1]
    rcases hq with h | h | h <;> rw [h] <;> norm_num
    exfalso
    rw [hbb] at h; split_ifs at h <;> norm_num at h

omit [FiniteDimensional ℂ V] in
theorem exists_bGen {ι : Type*} [DecidableEq ι] {b : ι → V} {ℓ : Submodule ℂ V}
    (hℓ : ℓ ∈ bLines b 2) : ∃ x₀, ℓ = ℂ ∙ x₀ ∧ IsBGen b x₀ := by
  rcases hℓ with ⟨p, q, hpq, ζ, hζ, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨r, rfl⟩ := sq_eq_one_real hζ
    have hr : r = 1 ∨ r = -1 := by
      have : ((r : ℂ) - 1) * ((r : ℂ) + 1) = 0 := by linear_combination hζ
      rcases mul_eq_zero.mp this with h | h
      · left; exact_mod_cast (by linear_combination h : (r : ℂ) = 1)
      · right; exact_mod_cast (by linear_combination h : (r : ℂ) = -1)
    exact ⟨_, rfl, Or.inl ⟨p, q, hpq, r, hr, rfl⟩⟩
  · exact ⟨_, rfl, Or.inr ⟨p, rfl⟩⟩

omit [FiniteDimensional ℂ V] in
/-- Two lines of `B_N^{(2)}` meet at angle with `cos² ∈ {0, 1/4, 1/2, 1}`. -/
theorem angle_bLines_two {ι : Type*} [DecidableEq ι] {b : ι → V} (hb : Orthonormal ℂ b)
    {ℓ ℓ' : Submodule ℂ V} (hℓ : ℓ ∈ bLines b 2) (hℓ' : ℓ' ∈ bLines b 2) {x y : V}
    (hℓx : ℓ = ℂ ∙ x) (hℓy : ℓ' = ℂ ∙ y) : BAngle x y := by
  obtain ⟨x₀, hx₀, gx⟩ := exists_bGen hℓ
  obtain ⟨y₀, hy₀, gy⟩ := exists_bGen hℓ'
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp (hx₀ ▸ hℓx ▸ mem_span_singleton_self x : x ∈ ℂ ∙ x₀)
  obtain ⟨d, rfl⟩ := mem_span_singleton.mp (hy₀ ▸ hℓy ▸ mem_span_singleton_self y : y ∈ ℂ ∙ y₀)
  exact (bAngle_gen hb gx gy).smul c d


end Tools

section H3

variable {e0 e1 u : V}

omit [FiniteDimensional ℂ V] in
theorem sig_mem_h3 (k : ℕ) : ℂ ∙ (e0 - zeta5 ^ k • e1) ∈ h3Lines e0 e1 u :=
  Or.inl (Or.inl (mem_dLines_star_iff.mpr ⟨k, rfl⟩))

omit [FiniteDimensional ℂ V] in
theorem zA_mem_h3 (s : ℕ) : ℂ ∙ zA e0 e1 u s ∈ h3Lines e0 e1 u := Or.inl (Or.inr ⟨s, rfl⟩)

omit [FiniteDimensional ℂ V] in
theorem zB_mem_h3 (s : ℕ) : ℂ ∙ zB e0 e1 u s ∈ h3Lines e0 e1 u := Or.inr ⟨s, rfl⟩

/-- The lines of `H₃` as spans of explicit vectors. -/
theorem h3_cases {ℓ : Submodule ℂ V} (hℓ : ℓ ∈ h3Lines e0 e1 u) :
    (∃ k < 5, ℓ = ℂ ∙ (e0 - zeta5 ^ k • e1)) ∨ (∃ s < 5, ℓ = ℂ ∙ zA e0 e1 u s) ∨
      ∃ s < 5, ℓ = ℂ ∙ zB e0 e1 u s := by
  rcases hℓ with (hσ | ⟨s, rfl⟩) | ⟨s, rfl⟩
  · obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hσ
    exact Or.inl ⟨k % 5, Nat.mod_lt _ (by norm_num), by rw [zeta5_pow_mod]⟩
  · exact Or.inr (Or.inl ⟨s % 5, Nat.mod_lt _ (by norm_num), by
    show ℂ ∙ zA e0 e1 u s = _; rw [zA_congr (Nat.mod_mod s 5).symm]⟩)
  · exact Or.inr (Or.inr ⟨s % 5, Nat.mod_lt _ (by norm_num), by
    show ℂ ∙ zB e0 e1 u s = _; rw [zB_congr (Nat.mod_mod s 5).symm]⟩)

variable (h : IsStarFrame e0 e1) (hu : IsStarDir e0 e1 u)
include h hu

omit hu in
theorem sig_ne_zero (k : ℕ) : e0 - zeta5 ^ k • e1 ≠ 0 := by
  intro h0; have := inner_starRoot_self h k; rw [h0, inner_zero_left] at this; norm_num at this

theorem zA_ne_zero (s : ℕ) : zA e0 e1 u s ≠ 0 := by
  intro h0; have := inner_zA_self h hu s; rw [h0, inner_zero_left] at this; norm_num at this

theorem zB_ne_zero (s : ℕ) : zB e0 e1 u s ≠ 0 := by
  intro h0; have := inner_zB_self h hu s; rw [h0, inner_zero_left] at this; norm_num at this

theorem finite_h3Lines : (h3Lines e0 e1 u).Finite := by
  have hD : (dLines ![e0, e1] 5).Finite := Set.finite_of_ncard_ne_zero (by
    rw [ncard_dLines h.orthonormal (by norm_num)]; norm_num)
  have hA : (Set.range fun s => ℂ ∙ zA e0 e1 u s) ⊆ (fun s => ℂ ∙ zA e0 e1 u s) '' Set.Iio 5 := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s % 5, Nat.mod_lt _ (by norm_num), by
      show ℂ ∙ zA e0 e1 u (s % 5) = _; rw [zA_congr (Nat.mod_mod s 5)]⟩
  have hB : (Set.range fun s => ℂ ∙ zB e0 e1 u s) ⊆ (fun s => ℂ ∙ zB e0 e1 u s) '' Set.Iio 5 := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s % 5, Nat.mod_lt _ (by norm_num), by
      show ℂ ∙ zB e0 e1 u (s % 5) = _; rw [zB_congr (Nat.mod_mod s 5)]⟩
  exact (hD.union (((Set.finite_Iio 5).image _).subset hA)).union
    (((Set.finite_Iio 5).image _).subset hB)

theorem isLineSystem_h3Lines : IsLineSystem (h3Lines e0 e1 u) := by
  intro ℓ hℓ
  rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · exact finrank_span_singleton (sig_ne_zero h k)
  · exact finrank_span_singleton (zA_ne_zero h hu s)
  · exact finrank_span_singleton (zB_ne_zero h hu s)

theorem not_isDecomposable_h3Lines : ¬ IsDecomposable (h3Lines e0 e1 u) := by
  refine not_isDecomposable_of_core (fun ℓ hℓ => Or.inl (Or.inl hℓ))
    (not_isDecomposable_dLines_star h) fun ℓ hℓ => ?_
  have hz4 : zeta5 ^ 4 ≠ 1 := by
    intro h4
    have := isPrimitiveRoot_zeta5.pow_eq_one_iff_dvd 4 |>.mp h4
    norm_num at this
  have hzne : ∀ k, zeta5 ^ k ≠ 0 := fun k => pow_ne_zero _ (by
    intro h0; have := zeta5_pow_five; rw [h0] at this; norm_num at this)
  -- `x` with `(σ₀, x) = (σ₁, x) = 0` has `(e₀, x) = (e₁, x) = 0`.
  have key : ∀ x : V, inner ℂ e1 x ≠ 0 →
      ∃ c ∈ dLines ![e0, e1] 5, ¬ (ℂ ∙ x) ⟂ c := by
    intro x hx
    by_contra! hall
    have h0 := (Submodule.isOrtho_span.mp (hall _ (mem_dLines_star_iff.mpr ⟨0, rfl⟩))) rfl rfl
    have h1 := (Submodule.isOrtho_span.mp (hall _ (mem_dLines_star_iff.mpr ⟨1, rfl⟩))) rfl rfl
    rw [← inner_conj_symm, inner_sub_left, inner_smul_left, map_eq_zero] at h0 h1
    apply hx
    have : (starRingEnd ℂ (zeta5 ^ 1) - starRingEnd ℂ (zeta5 ^ 0)) * inner ℂ e1 x = 0 := by
      linear_combination h0 - h1
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso; rw [conj_zeta5_pow, conj_zeta5_pow, sub_eq_zero] at h'
      simp at h'; exact hz4 h'
    · exact h'
  rcases h3_cases hℓ with ⟨k, -, rfl⟩ | ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
  · refine key _ ?_
    have he1 : e1 ≠ 0 := by intro h0; have := h.e11; rw [h0, inner_zero_left] at this; norm_num at this
    simp [inner_sub_right, inner_smul_right, h.e10, h.e11, hzne, he1]
  · refine key _ ?_
    simp only [zA, vS, inner_add_right, inner_smul_right, h.e10, h.e11, hu.e1u]
    simp [hzne, rootA, Real.sqrt_eq_zero', (by positivity : (0:ℝ) < (5 + √5) / 10).not_ge]
    positivity
  · refine key _ ?_
    simp only [zB, vS, inner_add_right, inner_smul_right, h.e10, h.e11, hu.e1u]
    have : rootB ≠ 0 := by
      unfold rootB; rw [Real.sqrt_ne_zero']; linarith [sqrt_five_lt_five]
    simp [hzne, this]

theorem h3_basis_orthonormal : Orthonormal ℂ ![e0, e1, u] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h.e00, h.e01,
      h.e10, h.e11, hu.uu, hu.e0u, hu.e1u, hu.ue0, hu.ue1] <;> simp

variable (hspan : Submodule.span ℂ (Set.range ![e0, e1, u]) = ⊤)
include hspan

theorem finrank_h3 : finrank ℂ V = 3 := by
  rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card (h3_basis_orthonormal h hu).linearIndependent,
    Fintype.card_fin]

theorem sSup_h3Lines : sSup (h3Lines e0 e1 u) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  have m0 : e0 - zeta5 ^ 0 • e1 ∈ sSup (h3Lines e0 e1 u) :=
    Submodule.mem_sSup_of_mem (sig_mem_h3 0) (mem_span_singleton_self _)
  have m1 : e0 - zeta5 ^ 1 • e1 ∈ sSup (h3Lines e0 e1 u) :=
    Submodule.mem_sSup_of_mem (sig_mem_h3 1) (mem_span_singleton_self _)
  have mA : zA e0 e1 u 0 ∈ sSup (h3Lines e0 e1 u) :=
    Submodule.mem_sSup_of_mem (zA_mem_h3 0) (mem_span_singleton_self _)
  have hz : zeta5 - 1 ≠ 0 := by
    rw [sub_ne_zero]; intro h1
    have := isPrimitiveRoot_zeta5.pow_eq_one_iff_dvd 1 |>.mp (by rw [pow_one, h1])
    norm_num at this
  have he1 : e1 ∈ sSup (h3Lines e0 e1 u) := by
    have := Submodule.smul_mem _ (zeta5 - 1)⁻¹ (Submodule.sub_mem _ m0 m1)
    convert this using 1
    rw [pow_zero, pow_one, one_smul, sub_sub_sub_cancel_left,
      show zeta5 • e1 - e1 = (zeta5 - 1) • e1 by rw [sub_smul, one_smul], smul_smul,
      inv_mul_cancel₀ hz, one_smul]
  have he0 : e0 ∈ sSup (h3Lines e0 e1 u) := by
    have := Submodule.add_mem _ m0 he1
    rwa [pow_zero, one_smul, sub_add_cancel] at this
  have hH : (heightA : ℂ) ≠ 0 := by
    have : heightA ≠ 0 := by
      unfold heightA; rw [Real.sqrt_ne_zero']; linarith [sqrt_five_lt_five]
    exact_mod_cast this
  have hu' : u ∈ sSup (h3Lines e0 e1 u) := by
    have := Submodule.smul_mem _ (heightA : ℂ)⁻¹ (Submodule.sub_mem _ mA
      (Submodule.smul_mem _ (rootA : ℂ) (Submodule.add_mem _ he0 he1)))
    convert this using 1
    simp only [zA, vS, pow_zero, mul_zero, one_smul, smul_add, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hH, one_smul]
  intro x hx
  obtain ⟨i, rfl⟩ := hx
  fin_cases i
  · exact he0
  · exact he1
  · exact hu'

end H3

section H4Lattice

/-! ### The roots of the lattice `H₄`

A root of `H₄` has coordinates `(a_i + b_i τ)/2` with integers `a_i, b_i`. The Galois conjugate
`τ ↦ τ' = 1 - τ` of a root again has norm `2`, so both an inner product `P + Q τ` of two roots
and its conjugate `P + Q τ'` lie in `[-2, 2]`. This leaves `|(r, s)|² ∈ {0, 1, 4, τ², τ⁻²}`. -/

variable {f : Fin 4 → V}

omit [FiniteDimensional ℂ V] in
theorem h4_root_coords (hf : Orthonormal ℂ f) {r : V} (hr : r ∈ latticeRoots (h4Lattice f)) :
    ∃ a b : Fin 4 → ℤ, r = ∑ i, (((a i : ℂ) + b i * tau) / 2) • f i ∧
      ∑ i, (a i ^ 2 + b i ^ 2) = 8 ∧ ∑ i, (2 * a i * b i + b i ^ 2) = 0 := by
  obtain ⟨⟨_, ⟨x, hx, -, rfl⟩, c, hc, rfl⟩, hvv⟩ := hr
  set c' : Fin 4 → ℂ := fun i => x i + c * ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i
  have h2 : ∀ i, 2 * c' i ∈ tauRing := fun i => by
    simp only [c']
    rw [mul_add, ← mul_assoc, mul_comm 2 c, mul_assoc]
    refine tauRing.add_mem (tauRing.mul_mem (int_mem_tauRing 2) (hx i)) (tauRing.mul_mem hc ?_)
    fin_cases i
    · convert tauRing.neg_mem tauRing.one_mem using 1; norm_num
    · convert tauRing.one_mem using 1; norm_num
    · convert tauRing.sub_mem (tauRing.mul_mem (int_mem_tauRing 2) tau_mem_tauRing)
        tauRing.one_mem using 1
      simp; ring
    · convert tauRing.neg_mem tauRing.one_mem using 1; norm_num
  have hv : ∑ i, x i • f i + c • ∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i • f i =
      ∑ i, c' i • f i := by
    simp only [c', add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  choose a b hab using h2
  have hci : ∀ i, c' i = ((a i : ℂ) + b i * tau) / 2 := fun i => by linear_combination (hab i) / 2
  refine ⟨a, b, by rw [hv]; simp only [hci], ?_⟩
  rw [hv, hf.inner_sum] at hvv
  have key : ∀ i, starRingEnd ℂ (c' i) * c' i =
      (((a i : ℂ) ^ 2 + (b i : ℂ) ^ 2) + (2 * a i * b i + (b i : ℂ) ^ 2) * tau) / 4 := fun i => by
    rw [hci]
    simp only [map_div₀, map_add, map_mul, map_intCast, conj_tau, map_ofNat]
    linear_combination ((b i : ℂ) ^ 2 / 4) * tau_sq
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hvv
  have hexp : (((∑ i, (a i ^ 2 + b i ^ 2) : ℤ) : ℂ) + ((∑ i, (2 * a i * b i + b i ^ 2) : ℤ) : ℂ) *
      tau) = ((8 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * tau := by
    push_cast
    linear_combination 4 * hvv
  exact eq_of_add_mul_tau hexp

/-- The Galois conjugate `τ' = (1 - √5)/2`. -/
noncomputable def tauC' : ℝ := (1 - √5) / 2

theorem tauC'_sq : tauC' ^ 2 = tauC' + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold tauC'; linear_combination h5 / 4

theorem tau_eq_real : tau = (((1 + √5) / 2 : ℝ) : ℂ) := rfl

omit [FiniteDimensional ℂ V] in
/-- **Inner products of roots of `H₄`.** -/
theorem h4_inner_values (hf : Orthonormal ℂ f) {r s : V} (hr : r ∈ latticeRoots (h4Lattice f))
    (hs : s ∈ latticeRoots (h4Lattice f)) :
    ‖inner ℂ r s‖ ^ 2 = 0 ∨ ‖inner ℂ r s‖ ^ 2 = 1 ∨ ‖inner ℂ r s‖ ^ 2 = 4 ∨
      ‖inner ℂ r s‖ ^ 2 = (3 + √5) / 2 ∨ ‖inner ℂ r s‖ ^ 2 = (3 - √5) / 2 := by
  have hΛ := isIntegralLattice_h4Lattice hf
  obtain ⟨P, Q, hPQ⟩ := hΛ.inner_mem _ hr.1 _ hs.1
  have hle := (norm_inner_sq_le_four hr.2 hs.2).1
  obtain ⟨a, b, rfl, ha8, ha0⟩ := h4_root_coords hf hr
  obtain ⟨a', b', rfl, hb8, hb0⟩ := h4_root_coords hf hs
  -- the inner product in coordinates
  have hin : inner ℂ (∑ i, (((a i : ℂ) + b i * tau) / 2) • f i)
      (∑ i, (((a' i : ℂ) + b' i * tau) / 2) • f i) =
      (((∑ i, (a i * a' i + b i * b' i) : ℤ) : ℂ) +
        ((∑ i, (a i * b' i + a' i * b i + b i * b' i) : ℤ) : ℂ) * tau) / 4 := by
    rw [hf.inner_sum]
    have key : ∀ i, starRingEnd ℂ (((a i : ℂ) + b i * tau) / 2) * (((a' i : ℂ) + b' i * tau) / 2) =
        (((a i * a' i + b i * b' i : ℤ) : ℂ) + ((a i * b' i + a' i * b i + b i * b' i : ℤ) : ℂ) * tau)
          / 4 := fun i => by
      simp only [map_div₀, map_add, map_mul, map_intCast, conj_tau, map_ofNat]
      push_cast
      linear_combination ((b i : ℂ) * b' i / 4) * tau_sq
    rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    push_cast; ring
  set X := ∑ i, (a i * a' i + b i * b' i)
  set Y := ∑ i, (a i * b' i + a' i * b i + b i * b' i)
  have hXY : X = 4 * P ∧ Y = 4 * Q := by
    have := hin.symm.trans hPQ
    have e : ((X : ℤ) : ℂ) + (Y : ℂ) * tau = ((4 * P : ℤ) : ℂ) + ((4 * Q : ℤ) : ℂ) * tau := by
      push_cast; linear_combination 4 * this
    exact eq_of_add_mul_tau e
  -- the conjugate vectors
  set u : Fin 4 → ℝ := fun i => (a i + b i * tauC') / 2
  set v : Fin 4 → ℝ := fun i => (a' i + b' i * tauC') / 2
  have hτ := tauC'_sq
  have huu : ∑ i, u i ^ 2 = 2 := by
    have : ∀ i, u i ^ 2 = ((a i ^ 2 + b i ^ 2 : ℤ) + (2 * a i * b i + b i ^ 2 : ℤ) * tauC') / 4 :=
      fun i => by simp only [u]; push_cast; linear_combination ((b i : ℝ) ^ 2 / 4) * hτ
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have e8 : ((∑ i, (a i ^ 2 + b i ^ 2 : ℤ) : ℤ) : ℝ) = 8 := by exact_mod_cast ha8
    have e0 : ((∑ i, (2 * a i * b i + b i ^ 2 : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast ha0
    push_cast at e8 e0 ⊢; rw [e8, e0]; norm_num
  have hvv : ∑ i, v i ^ 2 = 2 := by
    have : ∀ i, v i ^ 2 = ((a' i ^ 2 + b' i ^ 2 : ℤ) + (2 * a' i * b' i + b' i ^ 2 : ℤ) * tauC') / 4 :=
      fun i => by simp only [v]; push_cast; linear_combination ((b' i : ℝ) ^ 2 / 4) * hτ
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have e8 : ((∑ i, (a' i ^ 2 + b' i ^ 2 : ℤ) : ℤ) : ℝ) = 8 := by exact_mod_cast hb8
    have e0 : ((∑ i, (2 * a' i * b' i + b' i ^ 2 : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hb0
    push_cast at e8 e0 ⊢; rw [e8, e0]; norm_num
  have huv : ∑ i, u i * v i = P + Q * tauC' := by
    have : ∀ i, u i * v i = ((a i * a' i + b i * b' i : ℤ) +
        (a i * b' i + a' i * b i + b i * b' i : ℤ) * tauC') / 4 := fun i => by
      simp only [u, v]; push_cast; linear_combination ((b i : ℝ) * b' i / 4) * hτ
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have eX : ((X : ℤ) : ℝ) = 4 * P := by exact_mod_cast hXY.1
    have eY : ((Y : ℤ) : ℝ) = 4 * Q := by exact_mod_cast hXY.2
    simp only [X, Y] at eX eY
    push_cast at eX eY ⊢; rw [eX, eY]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [huu, hvv, huv] at hcs
  -- the real value
  have hval : ‖inner ℂ (∑ i, (((a i : ℂ) + b i * tau) / 2) • f i)
      (∑ i, (((a' i : ℂ) + b' i * tau) / 2) • f i)‖ ^ 2 = (P + Q * ((1 + √5) / 2)) ^ 2 := by
    rw [hPQ, tau_eq_real, show (P : ℂ) + (Q : ℂ) * (((1 + √5) / 2 : ℝ) : ℂ) =
      ((P + Q * ((1 + √5) / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [hval] at hle ⊢
  -- `A² = X + Y τ` and its conjugate `B² = X + Y τ'` lie in `[0, 4]`.
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set X := P ^ 2 + Q ^ 2
  set Y := 2 * P * Q + Q ^ 2
  have hA : ((P : ℝ) + Q * ((1 + √5) / 2)) ^ 2 = X + Y * ((1 + √5) / 2) := by
    simp only [X, Y]; push_cast; linear_combination (Q : ℝ) ^ 2 / 4 * h5
  have hB : ((P : ℝ) + Q * tauC') ^ 2 = X + Y * tauC' := by
    simp only [X, Y, tauC']; push_cast; linear_combination (Q : ℝ) ^ 2 / 4 * h5
  rw [hA] at hle ⊢
  rw [hB] at hcs
  have hA0 : 0 ≤ (X : ℝ) + Y * ((1 + √5) / 2) := hA ▸ sq_nonneg _
  have hB0 : 0 ≤ (X : ℝ) + Y * tauC' := hB ▸ sq_nonneg _
  unfold tauC' at hcs hB0
  have hY : 5 * Y ^ 2 ≤ 16 := by
    have : ((5 * Y ^ 2 : ℤ) : ℝ) ≤ 16 := by push_cast; nlinarith
    exact_mod_cast this
  have hXY : 2 * X + Y ≤ 8 := by
    have : ((2 * X + Y : ℤ) : ℝ) ≤ 8 := by push_cast; linarith
    exact_mod_cast this
  -- An integer problem.
  have key : (X = 0 ∧ Y = 0) ∨ (X = 1 ∧ Y = 0) ∨ (X = 4 ∧ Y = 0) ∨ (X = 1 ∧ Y = 1) ∨
      (X = 2 ∧ Y = -1) := by
    have hPQ : 2 * P ^ 2 + 2 * P * Q + 3 * Q ^ 2 ≤ 8 := by simp only [X, Y] at hXY; linarith
    have hQ : -2 ≤ Q ∧ Q ≤ 2 := ⟨by nlinarith [sq_nonneg (2 * P + Q)],
      by nlinarith [sq_nonneg (2 * P + Q)]⟩
    have hP : -2 ≤ P ∧ P ≤ 2 := ⟨by nlinarith [sq_nonneg (P + 2 * Q)],
      by nlinarith [sq_nonneg (P + 2 * Q)]⟩
    obtain ⟨hQ1, hQ2⟩ := hQ
    obtain ⟨hP1, hP2⟩ := hP
    simp only [X, Y] at hY ⊢
    interval_cases P <;> interval_cases Q <;> omega
  rcases key with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;>
    push_cast
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; left; ring
  · right; right; right; right; ring

omit [FiniteDimensional ℂ V] in
/-- Lattices over a real ring have real line systems. -/
theorem isRealSet_latticeLines_of_real {O : Subring ℂ} (hO : ∀ z ∈ O, z.im = 0) {Λ : Set V}
    (hΛ : IsIntegralLattice O Λ) : IsRealSet (latticeLines Λ) := by
  intro ℓ₁ h₁ ℓ₂ h₂ ℓ₃ h₃ x₁ hx₁ x₂ hx₂ x₃ hx₃
  obtain ⟨r₁, hr₁, -, c₁, rfl⟩ := exists_smul_root h₁ hx₁
  obtain ⟨r₂, hr₂, -, c₂, rfl⟩ := exists_smul_root h₂ hx₂
  obtain ⟨r₃, hr₃, -, c₃, rfl⟩ := exists_smul_root h₃ hx₃
  have h12 := hO _ (hΛ.inner_mem _ hr₁ _ hr₂)
  have h23 := hO _ (hΛ.inner_mem _ hr₂ _ hr₃)
  have h31 := hO _ (hΛ.inner_mem _ hr₃ _ hr₁)
  have re : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => by
    conv_lhs => rw [← Complex.re_add_im z, hz]
    simp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, inner ℂ r₁ r₂ = x := ⟨_, re _ h12⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, inner ℂ r₂ r₃ = y := ⟨_, re _ h23⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, inner ℂ r₃ r₁ = z := ⟨_, re _ h31⟩
  have e : inner ℂ (c₁ • r₁) (c₂ • r₂) * inner ℂ (c₂ • r₂) (c₃ • r₃) *
      inner ℂ (c₃ • r₃) (c₁ • r₁) = ((‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ‖c₃‖ ^ 2 : ℝ) : ℂ) *
        ((x * y * z : ℝ) : ℂ) := by
    simp only [inner_smul_left, inner_smul_right, hx, hy, hz]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem tauRing_im : ∀ z ∈ tauRing, z.im = 0 := by
  rintro _ ⟨a, b, rfl⟩
  simp [tau]

variable (hf : Orthonormal ℂ f)
include hf

/-- The glue root `½ (-1, 1, √5, -1)` of `H₄`. -/
noncomputable def h4Glue (f : Fin 4 → V) : V := ∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i • f i

omit [FiniteDimensional ℂ V] hf in
theorem h4Glue_mem : h4Glue f ∈ h4Lattice f :=
  ⟨0, ⟨0, fun _ => tauRing.zero_mem, ⟨0, tauRing.zero_mem, by simp⟩, by simp⟩, 1,
    tauRing.one_mem, by simp [h4Glue]⟩

omit [FiniteDimensional ℂ V] in
theorem inner_h4Glue_self : inner ℂ (h4Glue f) (h4Glue f) = (2 : ℂ) := by
  rw [h4Glue, hf.inner_sum, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one,
    map_ofNat, map_sub, conj_tau]
  linear_combination tau_sq

omit [FiniteDimensional ℂ V] in
theorem inner_h4Glue_coord (i : Fin 4) :
    inner ℂ (h4Glue f) (f i) = ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i := by
  rw [h4Glue, hf.inner_left_fintype]
  fin_cases i <;> simp [conj_tau, map_ofNat]

theorem h4Glue_line_mem : ℂ ∙ h4Glue f ∈ latticeLines (h4Lattice f) :=
  ⟨_, ⟨h4Glue_mem, inner_h4Glue_self hf⟩, rfl⟩

theorem isKSystem_h4Lattice : IsKSystem 5 (latticeLines (h4Lattice f)) := by
  have hΛ := isIntegralLattice_h4Lattice hf
  refine isKSystem_latticeLines hΛ 5 (fun a ha b hb => ?_) ?_
  · have key := lineReflection_mul_pow_of_inner_self_eq_two ha.2 hb.2
    rcases h4_inner_values hf ha hb with h | h | h | h | h
    · exact ⟨2, by norm_num, by norm_num, key.1 h⟩
    · exact ⟨3, by norm_num, by norm_num, key.2.1 h⟩
    · refine ⟨1, by norm_num, by norm_num, ?_⟩
      rw [(norm_inner_sq_le_four ha.2 hb.2).2 h, pow_one]
      exact mul_eq_one_iff_eq_inv.mpr (lineReflection_inv _).symm
    · exact ⟨5, by norm_num, le_rfl, key.2.2.2 (Or.inl h)⟩
    · exact ⟨5, by norm_num, le_rfl, key.2.2.2 (Or.inr h)⟩
  · -- The glue root `h` and `e₂ - e₃` have `(h, e₂ - e₃) = τ`.
    have hee : ∀ i j, inner ℂ (f i) (f j) = if i = j then (1 : ℂ) else 0 := fun i j =>
      orthonormal_iff_ite.mp hf i j
    set g : V := ∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i • f i
    have hgΛ : g ∈ h4Lattice f :=
      ⟨0, ⟨0, fun _ => tauRing.zero_mem, ⟨0, tauRing.zero_mem, by simp⟩, by simp⟩, 1,
        tauRing.one_mem, by simp [g]⟩
    have hdΛ : f 2 - f 3 ∈ h4Lattice f :=
      ⟨_, sub_mem_dLattice 2 f 2 3, 0, tauRing.zero_mem, by simp⟩
    have hτ := tau_sq
    have hgg : inner ℂ g g = (2 : ℂ) := by
      rw [hf.inner_sum, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one,
        map_ofNat, map_sub, conj_tau]
      linear_combination hτ
    have hdd : inner ℂ (f 2 - f 3) (f 2 - f 3) = (2 : ℂ) := by
      have := inner_self_sub_smul_eq_two hf (show (2 : Fin 4) ≠ 3 by decide)
        (show ‖(1 : ℂ)‖ = 1 by simp)
      simpa using this
    have hgd : inner ℂ g (f 2 - f 3) = tau := by
      rw [inner_sub_right, hf.inner_left_fintype, hf.inner_left_fintype]
      simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        map_div₀, map_neg, map_one, map_ofNat, map_sub, conj_tau]
      ring
    refine ⟨g, ⟨hgΛ, hgg⟩, _, ⟨hdΛ, hdd⟩, ?_⟩
    refine (orderOf_lineReflection_mul_of_inner_self_eq_two hgg hdd).2.2 (Or.inl ?_)
    rw [hgd, tau_eq_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination h5 / 4

theorem dLines_two_subset_h4 : dLines f 2 ⊆ latticeLines (h4Lattice f) := by
  rintro _ ⟨i, j, hij, ζ, hζ, rfl⟩
  obtain ⟨r, rfl⟩ := sq_eq_one_real hζ
  have hr : (r : ℂ) = 1 ∨ (r : ℂ) = -1 := by
    have : ((r : ℂ) - 1) * ((r : ℂ) + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  refine ⟨f i - (r : ℂ) • f j, ⟨?_, inner_self_sub_smul_eq_two hf hij (by
    rcases hr with h | h <;> rw [h] <;> simp)⟩, rfl⟩
  rcases hr with h | h
  · rw [h, one_smul]; exact ⟨_, sub_mem_dLattice 2 f i j, 0, tauRing.zero_mem, by simp⟩
  · rw [h, neg_one_smul, sub_neg_eq_add]
    refine ⟨f i + f j, ⟨Pi.single i 1 + Pi.single j 1, fun k => ?_, ⟨1, tauRing.one_mem, ?_⟩,
      ?_⟩, 0, tauRing.zero_mem, by simp⟩
    · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp [tauRing.one_mem,
        tauRing.zero_mem, tauRing.add_mem tauRing.one_mem tauRing.one_mem]
    · simp [Finset.sum_add_distrib, Finset.sum_pi_single']; norm_num
    · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

theorem not_isDecomposable_h4Lattice : ¬ IsDecomposable (latticeLines (h4Lattice f)) := by
  refine not_isDecomposable_of_frame hf two_pos (by simp) (dLines_two_subset_h4 hf)
    fun ℓ hℓ => Or.inl ?_
  obtain ⟨r, ⟨hr, hrr⟩, rfl⟩ := hℓ
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrr
  have hrs : r ∈ Submodule.span ℂ (Set.range f) := by
    obtain ⟨_, ⟨x, -, -, rfl⟩, c, -, rfl⟩ := hr
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hf hrs hr0
  exact exists_not_isOrtho_dLines hf (by simp) (one_pow 2) (by norm_num : (-1 : ℂ) ^ 2 = 1)
    (by norm_num) hi

theorem isRealSet_h4Lattice : IsRealSet (latticeLines (h4Lattice f)) :=
  isRealSet_latticeLines_of_real tauRing_im (isIntegralLattice_h4Lattice hf)

theorem finite_h4Lattice : (latticeLines (h4Lattice f)).Finite :=
  (finite_latticeRoots_h4Lattice hf).image _

theorem sSup_h4Lattice (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    sSup (latticeLines (h4Lattice f)) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (sSup_le_sSup (dLines_two_subset_h4 hf))
    (mem_sSup_dLines hf (by norm_num : 2 ≤ 2) (by simp) i)

omit hf in
/-- A line system spanning `V` cannot lie in the span of fewer than `finrank V` vectors. -/
theorem finrank_le_of_lines_le {L : Set (Submodule ℂ V)} (hL : sSup L = ⊤) {ι : Type*}
    [Fintype ι] {g : ι → V} (hle : ∀ ℓ ∈ L, ℓ ≤ Submodule.span ℂ (Set.range g)) :
    finrank ℂ V ≤ Fintype.card ι := by
  have : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range g) := hL ▸ sSup_le hle
  rw [← finrank_top ℂ V]
  exact (Submodule.finrank_mono this).trans (finrank_range_le_card g)

/-- **`H₄` as a lattice system.** In dimension `4`, the root lines of the lattice `H₄` form the
model `h4Lines e₀ e₁ p₀ p₂` for a `5`-star frame `e₀, e₁` and directions `p₀, p₂` at `144°`. -/
theorem h4Lattice_eq_h4Lines (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    ∃ e0 e1 p0 p2 : V, IsStarFrame e0 e1 ∧ IsStarDir e0 e1 p0 ∧ IsStarDir e0 e1 p2 ∧
      inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ) ∧
      latticeLines (h4Lattice f) = h4Lines e0 e1 p0 p2 := by
  have h4 : finrank ℂ V = 4 := by
    rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  have hS := sSup_h4Lattice hf hspan
  rcases fiveSystem_classification (isKSystem_h4Lattice hf) (not_isDecomposable_h4Lattice hf) with
    ⟨m, hm, g, hg, hL⟩ | ⟨e0, e1, hst, hL | ⟨u, -, hL⟩ | ⟨u, -, hL⟩ | ⟨p0, p2, h0, h2, hκ, hL⟩⟩
  · exfalso
    exact not_dLines_subset_of_isRealSet (isRealSet_h4Lattice hf) hg (i₀ := ⟨0, by omega⟩)
      (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by norm_num : 3 ≤ 5) hL.symm.subset
  · exfalso
    have := finrank_le_of_lines_le hS (g := ![e0, e1]) fun ℓ hℓ =>
      bLines_le_span (dLines_subset_bLines _ _ (hL ▸ hℓ))
    simp at this; omega
  · exfalso
    have := finrank_le_of_lines_le hS (g := ![e0, e1, u]) fun ℓ hℓ =>
      h3Lines_le_span (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
        (Submodule.subset_span ⟨2, rfl⟩) ℓ (hL ▸ hℓ)
    simp at this; omega
  · exfalso
    have hu : kappa0 • u ∈ Submodule.span ℂ (Set.range ![e0, e1, u]) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    have := finrank_le_of_lines_le hS (g := ![e0, e1, u]) fun ℓ hℓ =>
      starClosure_le_span (fun ℓ' hℓ' => by
        rcases hℓ' with h' | h'
        · exact h3Lines_le_span (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
            (Submodule.subset_span ⟨2, rfl⟩) ℓ' h'
        · exact h3Lines_le_span (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
            hu ℓ' h') ℓ (hL ▸ hℓ)
    simp at this; omega
  · exact ⟨e0, e1, p0, p2, hst, h0, h2, hκ, hL⟩

theorem isPrimitive_h4Lattice (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    IsPrimitive (linMaps (lineReflectionGroup (latticeLines (h4Lattice f)) :
      Set (V ≃ₗᵢ[ℂ] V))) := fun himp => by
  have h4 : finrank ℂ V = 4 := by
    rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  obtain ⟨b, -, hL⟩ := bLines_of_imprimitive_of_isRealSet (finite_h4Lattice hf)
    isLineSystem_latticeLines (isStarClosed_latticeLines (isIntegralLattice_h4Lattice hf))
    (not_isDecomposable_h4Lattice hf) (sSup_h4Lattice hf hspan) (by omega)
    (isRealSet_h4Lattice hf) himp
  have hd : ℂ ∙ (f 2 - (1 : ℂ) • f 3) ∈ latticeLines (h4Lattice f) :=
    dLines_two_subset_h4 hf ⟨2, 3, by decide, 1, one_pow 2, rfl⟩
  have hb := angle_bLines_two b.orthonormal (hL (h4Glue_line_mem hf)) (hL hd) rfl rfl
  have hgd : inner ℂ (h4Glue f) (f 2 - (1 : ℂ) • f 3) = tau := by
    rw [one_smul, inner_sub_right, inner_h4Glue_coord hf, inner_h4Glue_coord hf]
    simp; ring
  have hn1 : ‖h4Glue f‖ ^ 2 = 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (h4Glue f)
    rw [inner_h4Glue_self hf] at this
    have h2 : RCLike.re (2 : ℂ) = (2 : ℝ) := by simp
    linarith
  have hn2 : ‖f 2 - (1 : ℂ) • f 3‖ ^ 2 = 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (f 2 - (1 : ℂ) • f 3)
    rw [inner_self_sub_smul_eq_two hf (show (2 : Fin 4) ≠ 3 by decide) (by simp)] at this
    have h2 : RCLike.re (2 : ℂ) = (2 : ℝ) := by simp
    linarith
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hτ : ‖tau‖ ^ 2 = (3 + √5) / 2 := by
    rw [tau_eq_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]; linear_combination h5 / 4
  unfold BAngle at hb
  rw [hgd, hτ, hn1, hn2] at hb
  have := sqrt_five_bounds
  rcases hb with hb | hb | hb | hb <;> nlinarith

/-- No unit vector is orthogonal or at `45°` to every line of `H₄`. -/
theorem no_bad_h4Lattice (hspan : Submodule.span ℂ (Set.range f) = ⊤) (a : V) (ha : ‖a‖ = 1) :
    ¬ ∀ ℓ ∈ latticeLines (h4Lattice f), ∀ x : V, ‖x‖ = 1 → ℓ = ℂ ∙ x →
      inner ℂ a x = 0 ∨ ‖inner ℂ a x‖ ^ 2 = 1 / 2 := by
  intro hbad
  set β : Fin 4 → ℂ := fun i => inner ℂ a (f i)
  have hsum : ∑ i, ‖β i‖ ^ 2 = 1 := by rw [sum_normSq_inner_eq hf hspan a, ha, one_pow]
  have hpair : ∀ i j, i ≠ j → (‖β i - β j‖ ^ 2 = 0 ∨ ‖β i - β j‖ ^ 2 = 1) ∧
      (‖β i + β j‖ ^ 2 = 0 ∨ ‖β i + β j‖ ^ 2 = 1) := fun i j hij => by
    have hr : ∀ ζ : ℂ, ζ ^ 2 = 1 → ‖β i - ζ * β j‖ ^ 2 = 0 ∨ ‖β i - ζ * β j‖ ^ 2 = 1 := by
      intro ζ hζ
      have := bad_root hbad (inner_self_sub_smul_eq_two hf hij (norm_eq_one_of_pow two_pos hζ))
        (dLines_two_subset_h4 hf ⟨i, j, hij, ζ, hζ, rfl⟩)
      rw [inner_sub_right, inner_smul_right] at this
      rcases this with h | h
      · left; simp [β, h]
      · exact Or.inr h
    exact ⟨by simpa using hr 1 (one_pow 2), by simpa using hr (-1) (by norm_num)⟩
  -- the glue root
  have hag : inner ℂ a (h4Glue f) = ∑ i, ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2] i * β i := by
    simp only [h4Glue, inner_sum, inner_smul_right, β]
  have hg := bad_root hbad (inner_h4Glue_self hf) (h4Glue_line_mem hf)
  rw [hag, Fin.sum_univ_four] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
  rw [Fin.sum_univ_four] at hsum
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5b := sqrt_five_bounds
  have hτ : tau - 1 / 2 = ((√5 / 2 : ℝ) : ℂ) := by rw [tau_eq_real]; push_cast; ring
  have hz : ∀ i, ‖β i‖ ^ 2 = 0 → β i = 0 := fun i h => by simpa using h
  have hP := fun i j (hij : i ≠ j) => pair_two (hpair i j hij).1 (hpair i j hij).2
  have hnn : ∀ i, 0 ≤ ‖β i‖ ^ 2 := fun i => sq_nonneg _
  -- the glue coefficients have `|c i|² ∈ {1/4, 5/4}`
  set c : Fin 4 → ℂ := ![-1 / 2, 1 / 2, tau - 1 / 2, -1 / 2]
  have hc : ∀ i, ‖c i‖ ^ 2 = 1 / 4 ∨ ‖c i‖ ^ 2 = 5 / 4 := by
    intro i; fin_cases i
    · left; simp [c]; norm_num
    · left; simp [c]; norm_num
    · right; show ‖tau - 1 / 2‖ ^ 2 = 5 / 4
      rw [hτ, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith
    · left; simp [c]; norm_num
  have hagc : inner ℂ a (h4Glue f) = ∑ i, c i * β i := hag
  have hg' := bad_root hbad (inner_h4Glue_self hf) (h4Glue_line_mem hf)
  rw [hagc] at hg'
  -- Case 1: one coordinate has `|β i|² = 1`; then `(a, g) = c i β i`.
  by_cases h1 : ∃ i, ‖β i‖ ^ 2 = 1
  · obtain ⟨i, hi⟩ := h1
    have hsum' : ∑ j, ‖β j‖ ^ 2 = 1 := by rw [Fin.sum_univ_four]; exact hsum
    have hoth : ∀ j, j ≠ i → β j = 0 := fun j hj => hz j (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at hsum'
      have h' : ∑ l ∈ Finset.univ.erase i, ‖β l‖ ^ 2 = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn l).mp h' j (by simp [hj]))
    have hs : ∑ j, c j * β j = c i * β i :=
      Finset.sum_eq_single i (fun j _ hj => by rw [hoth j hj, mul_zero]) (by simp)
    rw [hs] at hg'
    rcases hg' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases hc i with h' | h' <;> rw [h, norm_zero] at h' <;> norm_num at h'
      · rw [h, norm_zero] at hi; norm_num at hi
    · rw [norm_mul, mul_pow, hi, mul_one] at h
      rcases hc i with h' | h' <;> linarith
  push Not at h1
  -- Case 2: a vanishing coordinate forces all coordinates to vanish.
  by_cases h0 : ∃ j, β j = 0
  · obtain ⟨j, hj⟩ := h0
    have hall : ∀ i, β i = 0 := fun i => by
      by_cases hij : i = j
      · rw [hij]; exact hj
      · rcases (hP i j hij).1 hj with h | h
        · exact hz i h
        · exact absurd h (h1 i)
    simp [hall] at hsum
  push Not at h0
  -- Case 3: all `|β i|² = 1/4` and `β i = ± β 0`.
  have hpos : ∀ i, 0 < ‖β i‖ ^ 2 := fun i => by have := h0 i; positivity
  have hq : ∀ i, ‖β i‖ ^ 2 = 1 / 4 := by
    have hno : ∀ i j, i ≠ j → ‖β i‖ ^ 2 + ‖β j‖ ^ 2 ≠ 1 := fun i j hij h => by
      fin_cases i <;> fin_cases j <;> simp at hij h ⊢ <;>
        linarith [hpos 0, hpos 1, hpos 2, hpos 3]
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := ⟨i + 1, by simp⟩
    rcases (hP i j (Ne.symm hj)).2 (h0 i) (h0 j) with h | h
    · exact h.1
    · exact absurd h (hno i j (Ne.symm hj))
  have hsgn : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ β i = (ε : ℂ) * β 0 := fun i => by
    by_cases hi : i = 0
    · exact ⟨1, Or.inl rfl, by rw [hi]; simp⟩
    · have hp := parallelogram_law_with_norm ℂ (β 0) (β i)
      rcases (hpair 0 i (Ne.symm hi)).1 with h | h <;>
        rcases (hpair 0 i (Ne.symm hi)).2 with h' | h'
      · nlinarith [hq 0, hq i]
      · refine ⟨1, Or.inl rfl, ?_⟩
        have := sq_eq_zero_iff.mp h; rw [norm_eq_zero, sub_eq_zero] at this
        rw [← this]; simp
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have := sq_eq_zero_iff.mp h'; rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at this
        rw [this]; simp
      · nlinarith [hq 0, hq i]
  choose ε hε hβ using hsgn
  have hS : ∑ i, c i * β i = β 0 *
      ((-1 / 2 + ε 1 / 2 + ε 2 * (√5 / 2) - ε 3 / 2 : ℝ) : ℂ) := by
    rw [Fin.sum_univ_four, hβ 1, hβ 2, hβ 3]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hτ]
    push_cast; ring
  rw [hS] at hg'
  have hb0 : β 0 ≠ 0 := h0 0
  rcases hg' with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hb0 h
    · have h' := Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)
      rcases hε 1 with e1 | e1 <;> rcases hε 2 with e2 | e2 <;> rcases hε 3 with e3 | e3 <;>
        rw [e1, e2, e3] at h' <;> nlinarith
  · rw [norm_mul, mul_pow, hq 0, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    rcases hε 1 with e1 | e1 <;> rcases hε 2 with e2 | e2 <;> rcases hε 3 with e3 | e3 <;>
      rw [e1, e2, e3] at h <;> nlinarith

/-- **The root lines of `W(H₄)`.** -/
theorem rootLines_h4Lattice (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    rootLines (lineReflectionGroup (latticeLines (h4Lattice f))) =
      latticeLines (h4Lattice f) := by
  have h4 : finrank ℂ V = 4 := by
    rw [← finrank_top ℂ V, ← hspan, finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  exact rootLines_eq_of_no_bad (finite_h4Lattice hf) isLineSystem_latticeLines
    (isStarClosed_latticeLines (isIntegralLattice_h4Lattice hf)) (not_isDecomposable_h4Lattice hf)
    (sSup_h4Lattice hf hspan) (by omega) (isPrimitive_h4Lattice hf hspan)
    (no_bad_h4Lattice hf hspan)

end H4Lattice

section Transport

/-! ### Transport by unitary maps -/

/-- Two linearly independent families of `finrank V` vectors with the same Gram matrix differ by a
unitary map. -/
theorem exists_unitary_of_gram {n : ℕ} {x y : Fin n → V} (hx : LinearIndependent ℂ x)
    (hn : n = finrank ℂ V) (hg : ∀ i j, inner ℂ (y i) (y j) = inner ℂ (x i) (x j)) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (x i) = y i := by
  let b := basisOfLinearIndependentOfCardEqFinrank' x hx (by rw [Fintype.card_fin, hn])
  have hb : ∀ i, b i = x i := fun i => by simp [b]
  let T := b.constr ℂ y
  have hT : ∀ i, T (x i) = y i := fun i => by rw [← hb, Basis.constr_basis]
  have hinner : ∀ v w, inner ℂ (T v) (T w) = inner ℂ v w := by
    intro v w
    rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, hb, hT, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, hg]
  let L := T.isometryOfInner hinner
  refine ⟨L.toLinearIsometryEquiv rfl, fun i => ?_⟩
  simp [L, hT]

variable (U : V ≃ₗᵢ[ℂ] V)

theorem lineReflection_map_apply (ℓ : Submodule ℂ V) (x : V) :
    lineReflection (ℓ.map (linMap U)) x = U (lineReflection ℓ (U.symm x)) := by
  rw [lineReflection_apply, lineReflection_apply, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  congr 2
  exact Submodule.starProjection_map_apply U ℓ x

/-- The images of a set of lines under a unitary map. -/
def mapLines (L : Set (Submodule ℂ V)) : Set (Submodule ℂ V) := (fun ℓ => ℓ.map (linMap U)) '' L

theorem map_map_symm (ℓ : Submodule ℂ V) : (ℓ.map (linMap U)).map (linMap U.symm) = ℓ := by
  rw [← Submodule.map_comp]
  convert Submodule.map_id ℓ
  ext x; simp

theorem mapLines_symm (L : Set (Submodule ℂ V)) : mapLines U.symm (mapLines U L) = L := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; dsimp only; rwa [map_map_symm]
  · intro hℓ; exact ⟨ℓ.map (linMap U), ⟨ℓ, hℓ, rfl⟩, map_map_symm U ℓ⟩

theorem isStarClosed_mapLines {L : Set (Submodule ℂ V)} (hL : IsStarClosed L) :
    IsStarClosed (mapLines U L) := by
  rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨m, hm, rfl⟩
  refine ⟨m.map (linMap (lineReflection ℓ)), hL ℓ hℓ m hm, ?_⟩
  dsimp only
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext x; simp [lineReflection_map_apply]

theorem mapLines_starClosure (X : Set (Submodule ℂ V)) :
    mapLines U (starClosure Set.univ X) = starClosure Set.univ (mapLines U X) := by
  apply le_antisymm
  · have h1 : starClosure Set.univ X ⊆ mapLines U.symm (starClosure Set.univ (mapLines U X)) :=
      starClosure_subset_of (Set.subset_univ _) (isStarClosed_mapLines U.symm
        isStarClosed_starClosure) (fun ℓ hℓ => by
          rw [← mapLines_symm U X] at hℓ
          obtain ⟨m, hm, rfl⟩ := hℓ
          exact ⟨m, subset_starClosure hm, rfl⟩)
    intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := hℓ
    obtain ⟨k, hk, rfl⟩ := h1 hm
    have := map_map_symm U.symm k
    simp only [LinearIsometryEquiv.symm_symm] at this
    dsimp only; rwa [this]
  · exact starClosure_subset_of (Set.subset_univ _) (isStarClosed_mapLines U
      isStarClosed_starClosure) (Set.image_mono subset_starClosure)

theorem mapLines_union (X Y : Set (Submodule ℂ V)) :
    mapLines U (X ∪ Y) = mapLines U X ∪ mapLines U Y := Set.image_union _ _ _

theorem map_span_singleton (x : V) : (ℂ ∙ x).map (linMap U) = ℂ ∙ U x := span_map_eq U x

theorem mapLines_h3Lines (e0 e1 u : V) :
    mapLines U (h3Lines e0 e1 u) = h3Lines (U e0) (U e1) (U u) := by
  have hz : ∀ s, U (zA e0 e1 u s) = zA (U e0) (U e1) (U u) s := fun s => by
    simp only [zA, vS, map_add, map_smul]
  have hz' : ∀ s, U (zB e0 e1 u s) = zB (U e0) (U e1) (U u) s := fun s => by
    simp only [zB, vS, map_add, map_smul]
  have hσ : ∀ k, U (e0 - zeta5 ^ k • e1) = U e0 - zeta5 ^ k • U e1 := fun k => by
    simp [map_sub, map_smul]
  ext ℓ; constructor
  · rintro ⟨m, (hm | ⟨s, rfl⟩) | ⟨s, rfl⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hm
      dsimp only; rw [map_span_singleton, hσ]; exact sig_mem_h3 k
    · dsimp only; rw [map_span_singleton, hz]; exact zA_mem_h3 s
    · dsimp only; rw [map_span_singleton, hz']; exact zB_mem_h3 s
  · rintro ((hm | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · obtain ⟨k, rfl⟩ := mem_dLines_star_iff.mp hm
      exact ⟨_, sig_mem_h3 k, by dsimp only; rw [map_span_singleton, hσ]⟩
    · exact ⟨_, zA_mem_h3 s, by dsimp only; rw [map_span_singleton, hz]⟩
    · exact ⟨_, zB_mem_h3 s, by dsimp only; rw [map_span_singleton, hz']⟩

theorem mapLines_h4Lines (e0 e1 u u' : V) :
    mapLines U (h4Lines e0 e1 u u') = h4Lines (U e0) (U e1) (U u) (U u') := by
  rw [h4Lines, mapLines_starClosure, mapLines_union, mapLines_h3Lines, mapLines_h3Lines]; rfl

omit [FiniteDimensional ℂ V] in
theorem image_h4Lattice (f : Fin 4 → V) : U '' h4Lattice f = h4Lattice (fun i => U (f i)) := by
  ext v; constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, hs, rfl⟩, c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, hs, rfl⟩, c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨_, ⟨x, hx, hs, rfl⟩, c, hc, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, hs, rfl⟩, c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

theorem mapLines_latticeLines (Λ : Set V) :
    mapLines U (latticeLines Λ) = latticeLines (U '' Λ) := by
  ext ℓ; constructor
  · rintro ⟨_, ⟨r, ⟨hr, hrr⟩, rfl⟩, rfl⟩
    exact ⟨U r, ⟨⟨r, hr, rfl⟩, by rw [LinearIsometryEquiv.inner_map_map, hrr]⟩,
      (map_span_singleton U r).symm⟩
  · rintro ⟨_, ⟨⟨r, hr, rfl⟩, hrr⟩, rfl⟩
    refine ⟨_, ⟨r, ⟨hr, by rwa [LinearIsometryEquiv.inner_map_map] at hrr⟩, rfl⟩,
      map_span_singleton U r⟩

end Transport

section H4Model

/-- The Gram matrix of the `H₄` parameters `e₀, e₁, p₀, p₂`. -/
noncomputable def h4Gram : Fin 4 → Fin 4 → ℂ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, ((-(1 + √5) / 4 : ℝ) : ℂ)],
    ![0, 0, ((-(1 + √5) / 4 : ℝ) : ℂ), 1]]

variable {e0 e1 p0 p2 : V}

omit [FiniteDimensional ℂ V] in
theorem h4_gram (hst : IsStarFrame e0 e1) (h0 : IsStarDir e0 e1 p0) (h2 : IsStarDir e0 e1 p2)
    (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) (i j : Fin 4) :
    inner ℂ (![e0, e1, p0, p2] i) (![e0, e1, p0, p2] j) = h4Gram i j := by
  have hκ' : inner ℂ p2 p0 = ((-(1 + √5) / 4 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hκ, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j <;>
    simp only [h4Gram, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, hst.e00, hst.e11, hst.e01, hst.e10, h0.uu, h0.e0u, h0.e1u, h0.ue0,
      h0.ue1, h2.uu, h2.e0u, h2.e1u, h2.ue0, h2.ue1, hκ, hκ'] <;> simp

omit [FiniteDimensional ℂ V] in
theorem h4_params_linearIndependent (hst : IsStarFrame e0 e1) (h0 : IsStarDir e0 e1 p0)
    (h2 : IsStarDir e0 e1 p2) (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    LinearIndependent ℂ ![e0, e1, p0, p2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hG := h4_gram hst h0 h2 hκ
  have eq : ∀ j, ∑ i, c i * h4Gram j i = 0 := fun j => by
    have := congrArg (inner ℂ (![e0, e1, p0, p2] j)) hc
    rw [inner_sum, inner_zero_right] at this
    simp only [inner_smul_right, hG] at this
    exact this
  have e0' := eq 0; have e1' := eq 1; have e2' := eq 2; have e3' := eq 3
  simp only [Fin.sum_univ_four, h4Gram] at e0' e1' e2' e3'
  simp at e0' e1' e2' e3'
  set κ : ℂ := (-(√5 : ℂ) + -1) / 4 with hκdef
  have hκ2 : κ ^ 2 ≠ 1 := by
    intro h
    have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have : ((√5 : ℝ) : ℂ) = 5 := by
      simp only [κ] at h; linear_combination 8 * h - (1 / 2) * h5
    have h' := congrArg Complex.re this
    simp at h'
    linarith [sqrt_five_bounds.2]
  have hc2 : c 2 = 0 := by
    have : c 2 * (1 - κ ^ 2) = 0 := by linear_combination e2' - κ * e3'
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linear_combination -h) hκ2
  have hc3 : c 3 = 0 := by linear_combination e3' - κ * hc2
  intro i; fin_cases i
  · exact e0'
  · exact e1'
  · exact hc2
  · exact hc3

/-- **`H₄` is a lattice system.** In dimension `4`, every model `h4Lines e₀ e₁ p₀ p₂` is the line
system of the lattice `H₄` with respect to some orthonormal basis. -/
theorem exists_h4Lattice_eq (h4 : finrank ℂ V = 4) (hst : IsStarFrame e0 e1)
    (h0 : IsStarDir e0 e1 p0) (h2 : IsStarDir e0 e1 p2)
    (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    ∃ f : Fin 4 → V, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      h4Lines e0 e1 p0 p2 = latticeLines (h4Lattice f) := by
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr h4)
  have hb := b.orthonormal
  have hbs : Submodule.span ℂ (Set.range b) = ⊤ := b.toBasis.span_eq
  obtain ⟨e0', e1', p0', p2', hst', h0', h2', hκ', hL⟩ := h4Lattice_eq_h4Lines hb hbs
  obtain ⟨U, hU⟩ := exists_unitary_of_gram (x := ![e0', e1', p0', p2']) (y := ![e0, e1, p0, p2])
    (h4_params_linearIndependent hst' h0' h2' hκ') h4.symm (fun i j => by
      rw [h4_gram hst h0 h2 hκ, h4_gram hst' h0' h2' hκ'])
  refine ⟨fun i => U (b i), hb.comp_linearIsometryEquiv U, ?_, ?_⟩
  · exact (hb.comp_linearIsometryEquiv U).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, h4])
  · have := mapLines_h4Lines U e0' e1' p0' p2'
    rw [← hL, mapLines_latticeLines, image_h4Lattice] at this
    rw [show U e0' = e0 from hU 0, show U e1' = e1 from hU 1, show U p0' = p0 from hU 2,
      show U p2' = p2 from hU 3] at this
    exact this.symm

/-- **`W(H₄)`.** In dimension `4`, the model `h4Lines e₀ e₁ p₀ p₂` is a finite star-closed
indecomposable line system spanning `V`, `W(H₄)` is primitive, and its root lines are the lines of
`H₄`. -/
theorem spec_h4Lines (h4 : finrank ℂ V = 4) (hst : IsStarFrame e0 e1) (h0 : IsStarDir e0 e1 p0)
    (h2 : IsStarDir e0 e1 p2) (hκ : inner ℂ p0 p2 = ((-(1 + √5) / 4 : ℝ) : ℂ)) :
    (h4Lines e0 e1 p0 p2).Finite ∧ IsLineSystem (h4Lines e0 e1 p0 p2) ∧
      IsStarClosed (h4Lines e0 e1 p0 p2) ∧ ¬ IsDecomposable (h4Lines e0 e1 p0 p2) ∧
      sSup (h4Lines e0 e1 p0 p2) = ⊤ ∧
      IsPrimitive (linMaps (lineReflectionGroup (h4Lines e0 e1 p0 p2) : Set (V ≃ₗᵢ[ℂ] V))) ∧
      rootLines (lineReflectionGroup (h4Lines e0 e1 p0 p2)) = h4Lines e0 e1 p0 p2 := by
  obtain ⟨f, hf, hspan, hL⟩ := exists_h4Lattice_eq h4 hst h0 h2 hκ
  rw [hL]
  exact ⟨finite_h4Lattice hf, isLineSystem_latticeLines,
    isStarClosed_latticeLines (isIntegralLattice_h4Lattice hf), not_isDecomposable_h4Lattice hf,
    sSup_h4Lattice hf hspan, isPrimitive_h4Lattice hf hspan, rootLines_h4Lattice hf hspan⟩

end H4Model

end ComplexReflectionGroup
