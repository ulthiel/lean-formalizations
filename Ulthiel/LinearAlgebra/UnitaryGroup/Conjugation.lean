/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.LinearAlgebra.UnitaryGroup.Density

/-!
# Special unitary groups from conjugation

Let `G` be a closed group of families of unitary matrices and let `S` be an index for which the image of `G`
modulo scalars is infinite. If the space of matrices of trace zero for `S` is irreducible under conjugation
and does not occur in the spaces of matrices for the other indices, then the Lie algebra of `G` contains all
matrices of trace zero for `S`, extended by zero (`single_mem_of_irreducible`).

This is the first claim of [Thi26, Lemma 2.5], `𝔰𝔩(V(S, 3)) ⊆ 𝔩_3`. [Thi26] proves it with the decomposition of
`A_3` into irreducible representations of the braid group; here it is proved with matrix units.

## Reference

* [Thi26] U. Thiel, *Braiding universality in the Haagerup center*, preprint, 2026.
-/

@[expose] public noncomputable section

open NormedSpace Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace UnitaryGroup

set_option linter.unusedSectionVars false

/-! ### Closed subgroups with the same Lie algebra -/

section Closed

variable {𝔸 : Type*} [CStarAlgebra 𝔸] [FiniteDimensional ℝ 𝔸]

theorem ClosedUnitaryGroup.isCompact (G : ClosedUnitaryGroup 𝔸) : IsCompact G.carrier := by
  have : ProperSpace 𝔸 := FiniteDimensional.proper_real 𝔸
  refine (isCompact_closedBall (0 : 𝔸) 1).of_isClosed_subset G.isClosed fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact ClosedUnitaryGroup.norm_le_one_of_unitary (G.mem_unitary hx)

/-- A limit of directions of elements which tend to the identity is in the Lie algebra. -/
theorem mem_lieAlgebra_of_tendsto (G : ClosedUnitaryGroup 𝔸) (g : ℕ → 𝔸) (hg : ∀ j, g j ∈ G.carrier)
    (hne : ∀ j, g j ≠ 1) (h1 : Tendsto g atTop (𝓝 1)) {Z : 𝔸}
    (hZ : Tendsto (fun j => ‖g j - 1‖⁻¹ • (g j - 1)) atTop (𝓝 Z)) :
    Z ∈ G.lieAlgebra ∧
      Tendsto (fun j => ‖g j - 1‖⁻¹ * ‖g j - exp (‖g j - 1‖ • Z)‖) atTop (𝓝 0) := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hr : ∀ j, 0 < ‖g j - 1‖ := fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
  have hr0 : Tendsto (fun j => ‖g j - 1‖) atTop (𝓝 0) := by
    have := (h1.sub_const 1).norm
    simpa using this
  -- the limit is skew-adjoint
  have hskew : star Z = -Z := by
    have h2 : Tendsto (fun j => star (‖g j - 1‖⁻¹ • (g j - 1))) atTop (𝓝 (star Z)) :=
      (continuous_star.tendsto Z).comp hZ
    have h3 : Tendsto (fun j => -(star (g j) * (‖g j - 1‖⁻¹ • (g j - 1)))) atTop (𝓝 (-Z)) := by
      have := (((continuous_star.tendsto (1 : 𝔸)).comp h1).mul hZ).neg
      simpa using this
    refine tendsto_nhds_unique h2 (h3.congr fun j => ?_)
    have hu : star (g j) * g j = 1 := Unitary.star_mul_self_of_mem (G.mem_unitary (hg j))
    have hs : star (‖g j - 1‖⁻¹) = ‖g j - 1‖⁻¹ := star_trivial _
    rw [star_smul, hs, mul_smul_comm, ← smul_neg, mul_sub, hu, mul_one, star_sub, star_one,
      neg_sub]
  -- comparison with the exponential
  have hdelta : Tendsto (fun j => ‖g j - 1‖⁻¹ * ‖g j - exp (‖g j - 1‖ • Z)‖) atTop (𝓝 0) := by
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hseq : Tendsto (fun j => ‖g j - 1‖) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hr0, Eventually.of_forall fun j => (hr j).ne'⟩
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).comp hseq
    have h4 := (hZ.sub hs).norm
    rw [sub_self, norm_zero] at h4
    refine h4.congr fun j => ?_
    have : ‖g j - 1‖⁻¹ * ‖g j - exp (‖g j - 1‖ • Z)‖ =
        ‖‖g j - 1‖⁻¹ • (g j - exp (‖g j - 1‖ • Z))‖ := by
      rw [norm_smul, norm_inv, norm_norm]
    rw [this]
    congr 1
    simp only [Function.comp, slope, sub_zero, vsub_eq_sub, zero_smul, NormedSpace.exp_zero]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  refine ⟨⟨hskew, ?_⟩, hdelta⟩
  have hpos : ∀ t : ℝ, 0 ≤ t → exp (t • Z) ∈ G.carrier := by
    intro t ht
    let n : ℕ → ℕ := fun j => ⌊t / ‖g j - 1‖⌋₊
    have hn : ∀ j, (n j : ℝ) * ‖g j - 1‖ ≤ t := fun j =>
      (le_div_iff₀ (hr j)).mp (Nat.floor_le (div_nonneg ht (hr j).le))
    have hnlim : Tendsto (fun j => (n j : ℝ) * ‖g j - 1‖) atTop (𝓝 t) := by
      have h2 : Tendsto (fun j => t - ‖g j - 1‖) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hr0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds ?_ hn
      intro j
      have h := Nat.lt_floor_add_one (t / ‖g j - 1‖)
      have h3 := (div_lt_iff₀ (hr j)).mp h
      change t - ‖g j - 1‖ ≤ (n j : ℝ) * ‖g j - 1‖
      simp only [n]
      linarith
    have hexp : Tendsto (fun j => exp (((n j : ℝ) * ‖g j - 1‖) • Z)) atTop (𝓝 (exp (t • Z))) :=
      (NormedSpace.exp_continuous.tendsto _).comp (hnlim.smul_const Z)
    have hdiff : Tendsto (fun j => g j ^ n j - exp (((n j : ℝ) * ‖g j - 1‖) • Z)) atTop (𝓝 0) := by
      have hb : Tendsto (fun j => t * (‖g j - 1‖⁻¹ * ‖g j - exp (‖g j - 1‖ • Z)‖)) atTop (𝓝 0) := by
        simpa using hdelta.const_mul t
      refine squeeze_zero_norm (fun j => ?_) hb
      have e : exp (((n j : ℝ) * ‖g j - 1‖) • Z) = exp (‖g j - 1‖ • Z) ^ n j := by
        rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [e]
      refine (ClosedUnitaryGroup.norm_pow_sub_pow_le
        (ClosedUnitaryGroup.norm_le_one_of_unitary (G.mem_unitary (hg j)))
        (ClosedUnitaryGroup.norm_le_one_of_unitary (ClosedUnitaryGroup.exp_unitary hskew _)) _).trans ?_
      calc (n j : ℝ) * ‖g j - exp (‖g j - 1‖ • Z)‖ =
            ((n j : ℝ) * ‖g j - 1‖) * (‖g j - 1‖⁻¹ * ‖g j - exp (‖g j - 1‖ • Z)‖) := by
            field_simp [(hr j).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (hn j) (by positivity)
    have hlim : Tendsto (fun j => g j ^ n j) atTop (𝓝 (exp (t • Z))) := by
      have := hdiff.add hexp
      simpa using this
    exact G.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun j => G.pow_mem (hg j) _)
  intro t
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := G.star_mem (hpos (-t) (by linarith))
    rwa [star_exp, star_smul, hskew, star_trivial, smul_neg, neg_smul, neg_neg] at h

/-- A closed subgroup with the same Lie algebra is of finite index. -/
theorem exists_mem_of_lieAlgebra_le (G K : ClosedUnitaryGroup 𝔸) (hKG : K.carrier ⊆ G.carrier)
    (hL : ∀ Z ∈ G.lieAlgebra, Z ∈ K.lieAlgebra) (g : ℕ → 𝔸) (hg : ∀ j, g j ∈ G.carrier) :
    ∃ i j, i < j ∧ star (g i) * g j ∈ K.carrier := by
  by_contra! hcon
  have hprop : ProperSpace 𝔸 := FiniteDimensional.proper_real 𝔸
  obtain ⟨l, hl, φ, hφ, hlim⟩ := G.isCompact.tendsto_subseq hg
  let h : ℕ → 𝔸 := fun j => star (g (φ j)) * g (φ (j + 1))
  have hhG : ∀ j, h j ∈ G.carrier := fun j => G.mul_mem (G.star_mem (hg _)) (hg _)
  have hhK : ∀ j, h j ∉ K.carrier := fun j => hcon _ _ (hφ (Nat.lt_succ_self j))
  have hh1 : Tendsto h atTop (𝓝 1) := by
    have h2 := ((continuous_star.tendsto l).comp hlim).mul (hlim.comp (tendsto_add_atTop_nat 1))
    rw [Unitary.star_mul_self_of_mem (G.mem_unitary hl)] at h2
    exact h2
  -- the nearest point of `K`
  have hnear : ∀ j, ∃ k ∈ K.carrier, ∀ k' ∈ K.carrier, ‖h j - k‖ ≤ ‖h j - k'‖ := by
    intro j
    obtain ⟨k, hk, hmin⟩ := K.isCompact.exists_isMinOn ⟨1, K.one_mem⟩
      (f := fun k => ‖h j - k‖) (by fun_prop)
    exact ⟨k, hk, fun k' hk' => hmin hk'⟩
  choose k hkK hkmin using hnear
  let y : ℕ → 𝔸 := fun j => star (k j) * h j
  have hyG : ∀ j, y j ∈ G.carrier := fun j => G.mul_mem (G.star_mem (hKG (hkK j))) (hhG j)
  have hkk : ∀ j, k j * star (k j) = 1 := fun j =>
    Unitary.mul_star_self_of_mem (K.mem_unitary (hkK j))
  have hkk' : ∀ j, star (k j) * k j = 1 := fun j =>
    Unitary.star_mul_self_of_mem (K.mem_unitary (hkK j))
  have hyK : ∀ j, y j ∉ K.carrier := by
    intro j hj
    apply hhK j
    have : h j = k j * y j := by simp only [y]; rw [← mul_assoc, hkk, one_mul]
    rw [this]
    exact K.mul_mem (hkK j) hj
  have hdist : ∀ j, ∀ x, ‖y j - x‖ = ‖h j - k j * x‖ := by
    intro j x
    have : y j - x = star (k j) * (h j - k j * x) := by
      simp only [y]; rw [mul_sub, ← mul_assoc (star (k j)) (k j), hkk', one_mul]
    rw [this, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (K.mem_unitary (hkK j)))]
  have hymin : ∀ j, ∀ x ∈ K.carrier, ‖y j - 1‖ ≤ ‖y j - x‖ := by
    intro j x hx
    rw [hdist, hdist, mul_one]
    exact hkmin j _ (K.mul_mem (hkK j) hx)
  have hy1 : Tendsto y atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hh1
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h2
    rw [hdist, mul_one]
    exact hkmin j 1 K.one_mem
  have hyne : ∀ j, y j ≠ 1 := fun j h0 => hyK j (by rw [h0]; exact K.one_mem)
  have hr : ∀ j, 0 < ‖y j - 1‖ := fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hyne j))
  -- a limit direction
  have hmem : ∀ j, ‖y j - 1‖⁻¹ • (y j - 1) ∈ Metric.sphere (0 : 𝔸) 1 := by
    intro j
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hr j).ne']
  obtain ⟨Z, -, ψ, hψ, hZ⟩ := (isCompact_sphere (0 : 𝔸) 1).tendsto_subseq hmem
  obtain ⟨hZG, hdelta⟩ := mem_lieAlgebra_of_tendsto G (y ∘ ψ) (fun j => hyG _) (fun j => hyne _)
    (hy1.comp hψ.tendsto_atTop) hZ
  have hZK := hL Z hZG
  have hone : ∀ j, 1 ≤ ‖(y ∘ ψ) j - 1‖⁻¹ * ‖(y ∘ ψ) j - exp (‖(y ∘ ψ) j - 1‖ • Z)‖ := by
    intro j
    have h2 := hymin (ψ j) _ (hZK.2 ‖(y ∘ ψ) j - 1‖)
    have h3 := hr (ψ j)
    rw [← inv_mul_cancel₀ h3.ne']
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h3.le)
  have := ge_of_tendsto hdelta (Eventually.of_forall hone)
  linarith

end Closed

/-! ### The criterion -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ T, Fintype (m T)]
  [∀ T, DecidableEq (m T)]

/-- The subgroup acting by scalars on one component. -/
def scalarSubgroup (G : ClosedUnitaryGroup (Fam m)) (S : ι) : ClosedUnitaryGroup (Fam m) where
  carrier := {g | g ∈ G.carrier ∧ g S ∈ Submodule.span ℂ {(1 : Matrix (m S) (m S) ℂ)}}
  isClosed := by
    have h : IsClosed (Submodule.span ℂ {(1 : Matrix (m S) (m S) ℂ)} : Set (Matrix (m S) (m S) ℂ)) :=
      Submodule.isClosed_of_finiteDimensional _
    exact G.isClosed.inter (h.preimage (continuous_apply S))
  one_mem := ⟨G.one_mem, Submodule.subset_span rfl⟩
  mul_mem := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy'
    refine ⟨G.mul_mem hx hy, Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩⟩
    rw [Pi.mul_apply, ← ha, ← hb, smul_mul_smul_comm, one_mul]
  star_mem := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx'
    refine ⟨G.star_mem hx, Submodule.mem_span_singleton.mpr ⟨star a, ?_⟩⟩
    rw [Pi.star_apply, ← ha, star_smul, star_one]
  mem_unitary hx := G.mem_unitary hx.1

/-- If the image of the group modulo scalars is infinite, its Lie algebra does not act by scalars. -/
theorem exists_not_scalar (G : ClosedUnitaryGroup (Fam m)) (S : ι) {D : Set (Fam m)}
    (hD : D ⊆ G.carrier)
    (hinf : ((fun g : Fam m => Submodule.span ℂ {g S}) '' D).Infinite) :
    ∃ Z ∈ G.lieAlgebra, Z S ∉ Submodule.span ℂ {(1 : Matrix (m S) (m S) ℂ)} := by
  by_contra! hcon
  let e := hinf.natEmbedding
  choose g hgD hge using fun j => (e j).2
  have hL : ∀ Z ∈ G.lieAlgebra, Z ∈ (scalarSubgroup G S).lieAlgebra := by
    intro Z hZ
    refine ⟨hZ.1, fun t => ⟨hZ.2 t, ?_⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcon Z hZ)
    let _ : ∀ T, NormedAlgebra ℚ (Matrix (m T) (m T) ℂ) := fun T => .restrictScalars ℚ ℝ _
    rw [Pi.coe_exp, Pi.smul_apply, ← hc]
    have : t • c • (1 : Matrix (m S) (m S) ℂ) = diagonal fun _ => (t * c : ℂ) := by
      rw [← Complex.coe_smul, smul_smul, smul_one_eq_diagonal]
    rw [this, Matrix.exp_diagonal]
    refine Submodule.mem_span_singleton.mpr ⟨exp (t * c : ℂ), ?_⟩
    rw [smul_one_eq_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp]
  obtain ⟨i, j, hij, hK⟩ := exists_mem_of_lieAlgebra_le G (scalarSubgroup G S) (fun x hx => hx.1) hL g
    fun j => hD (hgD j)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hK.2
  have hu : g i S * star (g i S) = 1 :=
    congrFun (Unitary.mul_star_self_of_mem (G.mem_unitary (hD (hgD i)))) S
  have hu2 : star (g j S) * g j S = 1 :=
    congrFun (Unitary.star_mul_self_of_mem (G.mem_unitary (hD (hgD j)))) S
  have h1 : g j S = c • g i S := by
    calc g j S = (g i S * star (g i S)) * g j S := by rw [hu, one_mul]
      _ = g i S * (star (g i S) * g j S) := by rw [mul_assoc]
      _ = g i S * (c • 1) := by rw [hc]; rfl
      _ = _ := by rw [mul_smul_comm, mul_one]
  have hspan : Submodule.span ℂ {g i S} = Submodule.span ℂ {g j S} := by
    by_cases hc0 : c = 0
    · -- then the matrices are empty
      rw [hc0, zero_smul] at h1
      rw [h1, mul_zero] at hu2
      have hgi : g i S = 0 := by rw [← mul_one (g i S), ← hu2, mul_zero]
      rw [h1, hgi]
    · rw [h1]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) _).symm
  have : e i = e j := by
    apply Subtype.ext
    rw [← hge i, ← hge j]
    exact hspan
  exact hij.ne (e.injective this)

/-- The part of trace zero. -/
def traceless (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Z := Z - ((Fintype.card n : ℂ)⁻¹ * Z.trace) • 1
  map_add' Y Z := by rw [trace_add, mul_add, add_smul]; abel
  map_smul' c Z := by
    rw [trace_smul, RingHom.id_apply, smul_sub, smul_smul, smul_eq_mul]
    congr 2
    ring

theorem trace_traceless {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (Z : Matrix n n ℂ) :
    (traceless n Z).trace = 0 := by
  have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [traceless, LinearMap.coe_mk, AddHom.coe_mk, trace_sub, trace_smul, trace_one, smul_eq_mul]
  field_simp
  ring

theorem traceless_of_trace {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : Z.trace = 0) : traceless n Z = Z := by
  simp [traceless, hZ]

theorem traceless_conj {n : Type*} [Fintype n] [DecidableEq n] {g : Matrix n n ℂ}
    (hg : star g * g = 1) (hg' : g * star g = 1) (Z : Matrix n n ℂ) :
    traceless n (g * Z * star g) = g * traceless n Z * star g := by
  have ht : (g * Z * star g).trace = Z.trace := by
    rw [trace_mul_comm, ← mul_assoc, hg, one_mul]
  simp only [traceless, LinearMap.coe_mk, AddHom.coe_mk, ht]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hg']

/-- **The criterion.** -/
theorem single_mem_of_irreducible (G : ClosedUnitaryGroup (Fam m)) (S : ι)
    (hcard : 2 ≤ Fintype.card (m S)) {D : Set (Fam m)} (hD : D ⊆ G.carrier)
    (hinf : ∃ Z ∈ G.lieAlgebra, Z S ∉ Submodule.span ℂ {(1 : Matrix (m S) (m S) ℂ)})
    (hirr : ∀ U : Submodule ℂ (Matrix (m S) (m S) ℂ), (∀ Z ∈ U, Z.trace = 0) →
      (∀ g ∈ D, ∀ Z ∈ U, g S * Z * star (g S) ∈ U) → U = ⊥ ∨ ∀ Z, Z.trace = 0 → Z ∈ U)
    (hmult : ∀ T, T ≠ S → ∀ φ : Matrix (m S) (m S) ℂ →ₗ[ℂ] Matrix (m T) (m T) ℂ,
      (∀ g ∈ D, ∀ Z, Z.trace = 0 → φ (g S * Z * star (g S)) = g T * φ Z * star (g T)) →
      ∀ Z, Z.trace = 0 → φ Z = 0)
    (Z : Matrix (m S) (m S) ℂ) (hZ : Z.trace = 0) : (Pi.single S Z : Fam m) ∈ G.lieAlgebraC := by
  have hne : Nonempty (m S) := Fintype.card_pos_iff.mp (by omega)
  have hgg : ∀ g ∈ G.carrier, star g * g = 1 := fun g hg =>
    Unitary.star_mul_self_of_mem (G.mem_unitary hg)
  have hgg' : ∀ g ∈ G.carrier, g * star g = 1 := fun g hg =>
    Unitary.mul_star_self_of_mem (G.mem_unitary hg)
  set L := G.lieAlgebraC with hL
  let τ : Fam m →ₗ[ℂ] Matrix (m S) (m S) ℂ := traceless (m S) ∘ₗ LinearMap.proj S
  have hτconj : ∀ g ∈ G.carrier, ∀ Y, τ (g * Y * star g) = g S * τ Y * star (g S) := fun g hg Y =>
    traceless_conj (congrFun (hgg g hg) S) (congrFun (hgg' g hg) S) (Y S)
  have hτstar : ∀ Y, τ (star Y) = star (τ Y) := by
    intro Y
    simp [τ, traceless, star_eq_conjTranspose, trace_conjTranspose]
  -- the elements acting by scalars, and the orthogonal complement
  let K : Submodule ℂ (Fam m) := L ⊓ LinearMap.ker τ
  have hKstar : ∀ Y ∈ K, star Y ∈ K := by
    rintro Y ⟨h1, h2⟩
    refine ⟨star_mem_lieAlgebraC G h1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at h2 ⊢
    rw [hτstar, h2, star_zero]
  have hKconj : ∀ g ∈ G.carrier, ∀ Y ∈ K, g * Y * star g ∈ K := by
    rintro g hg Y ⟨h1, h2⟩
    refine ⟨G.conj_mem_lieAlgebraC hg h1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at h2 ⊢
    rw [hτconj g hg, h2, mul_zero, zero_mul]
  have hc := isCompl_orthogonal K hKstar
  let J : Submodule ℂ (Fam m) := L ⊓ trForm.orthogonal K
  have hJconj : ∀ g ∈ G.carrier, ∀ Y ∈ J, g * Y * star g ∈ J := by
    rintro g hg Y ⟨h1, h2⟩
    refine ⟨G.conj_mem_lieAlgebraC hg h1, fun n hn => ?_⟩
    have hn' := hKconj _ (G.star_mem hg) n hn
    rw [star_star] at hn'
    have h3 := trForm_conj (hgg g hg) (star g * n * g) Y
    have h4 : g * (star g * n * g) * star g = n := by
      calc _ = (g * star g) * n * (g * star g) := by noncomm_ring
        _ = n := by rw [hgg' g hg]; simp
    rw [h4] at h3
    change trForm n _ = 0
    rw [h3]
    exact h2 _ hn'
  have hsplit : ∀ Y ∈ L, ∃ j ∈ J, τ j = τ Y := by
    intro Y hY
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (show Y ∈ K ⊔ trForm.orthogonal K by rw [hc.sup_eq_top]; trivial)
    have hbL : b ∈ L := by
      have : b = Y - a := by rw [← hab]; abel
      rw [this]; exact L.sub_mem hY ha.1
    refine ⟨b, ⟨hbL, hb⟩, ?_⟩
    rw [← hab, map_add, LinearMap.mem_ker.mp ha.2, zero_add]
  -- the projection of the complement is injective
  let ψ : J →ₗ[ℂ] Matrix (m S) (m S) ℂ := τ ∘ₗ J.subtype
  have hψ : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨j, hj⟩ h0
    have hjK : j ∈ K := ⟨hj.1, h0⟩
    have : j ∈ K ⊓ trForm.orthogonal K := ⟨hjK, hj.2⟩
    rw [hc.inf_eq_bot] at this
    exact Subtype.ext this
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective ψ hψ
  have hρ' : ∀ j : J, ρ (τ j) = j := fun j => congrFun (congrArg DFunLike.coe hρ) j
  -- and its image consists of all matrices of trace zero
  have hrange : ∀ Z : Matrix (m S) (m S) ℂ, Z.trace = 0 → ∃ j ∈ J, τ j = Z := by
    have h := hirr (J.map τ) (by rintro _ ⟨j, -, rfl⟩; exact trace_traceless _) (by
      rintro g hg _ ⟨j, hj, rfl⟩
      exact ⟨_, hJconj g (hD hg) j hj, hτconj g (hD hg) j⟩)
    rcases h with h | h
    · exfalso
      obtain ⟨Y, hY, hYS⟩ := hinf
      obtain ⟨j, hj, hjY⟩ := hsplit Y (G.subset_lieAlgebraC hY)
      have h0 : τ j ∈ J.map τ := ⟨j, hj, rfl⟩
      rw [h, Submodule.mem_bot, hjY] at h0
      exact hYS (Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h0).symm⟩)
    · intro Z hZ
      obtain ⟨j, hj, h'⟩ := h Z hZ
      exact ⟨j, hj, h'⟩
  have hρconj : ∀ g ∈ D, ∀ Z : Matrix (m S) (m S) ℂ, Z.trace = 0 →
      (ρ (g S * Z * star (g S)) : Fam m) = g * ρ Z * star g := by
    intro g hg Z hZ
    obtain ⟨j, hj, rfl⟩ := hrange Z hZ
    have h1 := hρ' ⟨j, hj⟩
    have h2 := hρ' ⟨_, hJconj g (hD hg) j hj⟩
    rw [← hτconj g (hD hg)]
    simp only at h1 h2
    rw [h1, h2]
  obtain ⟨j, hj, hjZ⟩ := hrange Z hZ
  have hjρ : ∀ Z, Z.trace = 0 → τ (ρ Z) = Z := by
    intro Z hZ
    obtain ⟨j, hj, rfl⟩ := hrange Z hZ
    have h1 := hρ' ⟨j, hj⟩
    simp only at h1
    rw [h1]
  -- the other components vanish
  have hother : ∀ T, T ≠ S → ∀ Z, Z.trace = 0 → (ρ Z : Fam m) T = 0 := by
    intro T hT
    refine hmult T hT (LinearMap.proj T ∘ₗ J.subtype ∘ₗ ρ) fun g hg Z hZ => ?_
    exact congrFun (hρconj g hg Z hZ) T
  -- the trace vanishes
  let N : Submodule ℂ (Matrix (m S) (m S) ℂ) :=
    LinearMap.ker (traceLinearMap (m S) ℂ ℂ) ⊓
      LinearMap.ker (traceLinearMap (m S) ℂ ℂ ∘ₗ LinearMap.proj S ∘ₗ J.subtype ∘ₗ ρ)
  have hNmem : ∀ Z, Z ∈ N ↔ Z.trace = 0 ∧ ((ρ Z : Fam m) S).trace = 0 := fun Z => Iff.rfl
  have htr : ∀ Z, Z.trace = 0 → ((ρ Z : Fam m) S).trace = 0 := by
    have h := hirr N (fun Z hZ => ((hNmem Z).mp hZ).1) (by
      intro g hg Z hZ
      obtain ⟨h1, h2⟩ := (hNmem Z).mp hZ
      have hgS : star (g S) * g S = 1 := congrFun (hgg g (hD hg)) S
      refine (hNmem _).mpr ⟨?_, ?_⟩
      · rw [trace_mul_comm, ← mul_assoc, hgS, one_mul, h1]
      · rw [hρconj g hg Z h1]
        change (g S * (ρ Z : Fam m) S * star (g S)).trace = 0
        rw [trace_mul_comm, ← mul_assoc, hgS, one_mul, h2])
    rcases h with h | h
    · exfalso
      obtain ⟨a⟩ := hne
      obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (m S)) a
      have hab : (Matrix.single a b (1 : ℂ)).trace = 0 := Matrix.trace_single_eq_of_ne _ _ _ hb.symm
      have hba : (Matrix.single b a (1 : ℂ)).trace = 0 := Matrix.trace_single_eq_of_ne _ _ _ hb
      set x := ((ρ (Matrix.single a b 1) : Fam m) S).trace with hx
      set y := ((ρ (Matrix.single b a 1) : Fam m) S).trace with hy
      by_cases hx0 : x = 0
      · have h1 : Matrix.single a b (1 : ℂ) ∈ N := (hNmem _).mpr ⟨hab, hx0⟩
        rw [h, Submodule.mem_bot] at h1
        have := congrFun (congrFun h1 a) b
        simp at this
      · have h1 : y • Matrix.single a b (1 : ℂ) - x • Matrix.single b a (1 : ℂ) ∈ N := by
          refine (hNmem _).mpr ⟨?_, ?_⟩
          · rw [trace_sub, trace_smul, trace_smul, hab, hba]; simp
          · rw [map_sub, map_smul, map_smul]
            change (y • (ρ (Matrix.single a b 1) : Fam m) S - x • (ρ (Matrix.single b a 1) : Fam m) S).trace = 0
            rw [trace_sub, trace_smul, trace_smul, ← hx, ← hy, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
        rw [h, Submodule.mem_bot] at h1
        have := congrFun (congrFun h1 b) a
        simp [hb, hb.symm, hx0] at this
    · intro Z hZ
      exact ((hNmem Z).mp (h Z hZ)).2
  have hfinal : (ρ Z : Fam m) = Pi.single S Z := by
    funext T
    by_cases hT : T = S
    · subst hT
      rw [Pi.single_eq_same]
      have h1 := hjρ Z hZ
      have h2 : traceless (m T) ((ρ Z : Fam m) T) = Z := h1
      rwa [traceless_of_trace (htr Z hZ)] at h2
    · rw [Pi.single_eq_of_ne hT]
      exact hother T hT Z hZ
  rw [← hfinal]
  exact (ρ Z).2.1

end UnitaryGroup
