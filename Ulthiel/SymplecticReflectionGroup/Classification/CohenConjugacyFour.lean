/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenConjugacy

/-!
# Non-conjugacy of Cohen's primitive groups in dimension four

`O₁` preserves the quartic form `wQ` in the coordinates of its frame, while the reflection in
the root `f` of `O₂` does not. Since `O₁ ≤ O₂` in the same frame, a conjugation between them
would force `O₁ = O₂`. The other groups are separated by reflections of order three, by
generation by elements of order three, and by their orders (`IsQFrame.cohenFour_not_conj`).

This serves the non-conjugacy of the groups primitive over `ℂ` in the classification up to
conjugacy (`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End ComplexConjugate ComplexReflectionGroup UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace Witting

/-- The quartic invariant of `O₁` in the coordinates of its frame. -/
noncomputable def wQ (z : Fin 4 → ℂ) : ℂ :=
  z 0 ^ 3 * (z 2 + z 3) + z 1 ^ 3 * (z 3 - z 2) + z 2 ^ 3 * z 3 - z 2 * z 3 ^ 3 +
    3 * z 0 * z 1 * z 2 * z 3

/-- The reflection with eigenvalue `ζ` in the root `t/√3`, for `‖t‖² = 3`. -/
noncomputable def crefl3 (ζ : ℂ) (t z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  z + ((ζ - 1) / 3 * cinner t z) • t + ((conj ζ - 1) / 3 * cinner (cJ t) z) • cJ t

theorem crefl_eq_crefl3 {c : ℂ} (hc : c * conj c = 1 / 3) (ζ : ℂ) (t z : Fin 4 → ℂ) :
    crefl ζ (c • t) z = crefl3 ζ t z := by
  have e1 : (ζ - 1) * (conj c * cinner t z) * c = (ζ - 1) / 3 * cinner t z := by
    linear_combination (ζ - 1) * cinner t z * hc
  have e2 : (conj ζ - 1) * (conj (conj c) * cinner (cJ t) z) * conj c =
      (conj ζ - 1) / 3 * cinner (cJ t) z := by
    rw [Complex.conj_conj]; linear_combination (conj ζ - 1) * cinner (cJ t) z * hc
  rw [crefl, crefl3, cJ_smul, cinner_smul_left, cinner_smul_left, smul_smul, smul_smul, e1, e2]

theorem wQ_ra (z : Fin 4 → ℂ) : wQ (ra z) = wQ z := by
  rw [ra_apply]
  simp only [wQ, Matrix.cons_val]
  ω_reduce

theorem wQ_rb (z : Fin 4 → ℂ) : wQ (rb z) = wQ z := by
  rw [rb_apply]
  simp only [wQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  ω_reduce

theorem wQ_rbi (z : Fin 4 → ℂ) : wQ (rbi z) = wQ z := by
  rw [rbi_apply]
  simp only [wQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  ω_reduce

theorem ra_ra_ra (z : Fin 4 → ℂ) : ra (ra (ra z)) = z := by
  simp only [ra_apply, Matrix.cons_val]
  funext i; fin_cases i <;> simp <;> ω_reduce

theorem rb_rbi (z : Fin 4 → ℂ) : rb (rbi z) = z := by
  rw [rb_apply, rbi_apply]
  funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ω_reduce

theorem rbi_rb (z : Fin 4 → ℂ) : rbi (rb z) = z := by
  rw [rb_apply, rbi_apply]
  funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ω_reduce

theorem wQ_word (T : Fin 10) (z : Fin 4 → ℂ) : wQ (word T z) = wQ z := by
  fin_cases T <;> simp [word, wQ_ra, wQ_rb, wQ_rbi]

/-- Inverses of the words `word T`. -/
noncomputable def winv : Fin 10 → (Fin 4 → ℂ) → Fin 4 → ℂ :=
  ![id, rbi, rb, rbi ∘ ra ∘ ra, rbi ∘ ra, rb ∘ ra ∘ ra, rb ∘ ra, rbi ∘ ra ∘ ra ∘ rbi,
    rbi ∘ ra ∘ ra ∘ rbi ∘ ra, rbi ∘ ra ∘ ra ∘ rbi ∘ ra ∘ ra]

theorem word_winv (T : Fin 10) (z : Fin 4 → ℂ) : word T (winv T z) = z := by
  fin_cases T <;> simp [word, winv, rb_rbi, rbi_rb, ra_ra_ra]

set_option maxHeartbeats 4000000 in
/-- The reflection in the line `T` is the conjugate of `r_a` by `word T`. -/
theorem crefl3_word (T : Fin 10) (y : Fin 4 → ℂ) :
    crefl3 ω (line T) (word T y) = word T (ra y) := by
  fin_cases T <;> funext i <;> fin_cases i <;>
    simp [crefl3, word, line, cinner, cJ, Fin.sum_univ_four, ra_apply, rb_apply, rbi_apply,
      conj_ω, Matrix.vecHead, Matrix.vecTail] <;> ω_reduce

/-- **The reflections of `O₁` preserve `wQ`.** -/
theorem wQ_crefl3 (T : Fin 10) (z : Fin 4 → ℂ) : wQ (crefl3 ω (line T) z) = wQ z := by
  rw [← word_winv T z, crefl3_word, wQ_word, wQ_word, wQ_ra]

theorem cJ_cJ' (z : Fin 4 → ℂ) : cJ (cJ z) = -z := by
  funext i; fin_cases i <;> simp [cJ]

theorem norm_θ3_mul {u : ℂ} (hu : ‖u‖ = 1) : (u * (θ / 3)) * conj (u * (θ / 3)) = 1 / 3 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hu, one_mul, sq_norm_θ3]
  norm_num

end Witting

namespace OrderThree

open Witting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- **Change of frame.** For two quaternionic frames there is a unitary map commuting with `J`
which carries the coordinates in the first frame to those in the second. -/
theorem IsQFrame.exists_crd_iso {a f a' f' : V} (h : IsQFrame J a f) (h' : IsQFrame J a' f')
    (hV : finrank ℂ V = 4) :
    ∃ u : V ≃ₗᵢ[ℂ] V, (∀ x, J (u x) = u (J x)) ∧ (∀ v, crd J a' f' (u v) = crd J a f v) ∧
      u a = a' ∧ u f = f' := by
  set u := (h.basis hV).equiv (h'.basis hV) (Equiv.refl _)
  have hb : ∀ i, u (qframe J a f i) = qframe J a' f' i := fun i => by
    rw [← h.basis_apply hV, OrthonormalBasis.equiv_apply_basis, h'.basis_apply hV]; rfl
  have hJ : ∀ x, J (u x) = u (J x) := by
    let A : V →ₗ⋆[ℂ] V := J.toLinearMap.comp u.toLinearEquiv.toLinearMap
    let B : V →ₗ⋆[ℂ] V := u.toLinearEquiv.toLinearMap.comp J.toLinearMap
    have : A = B := by
      refine (h.basis hV).toBasis.ext fun i => ?_
      simp only [A, B, OrthonormalBasis.coe_toBasis, h.basis_apply hV, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      fin_cases i
      · have e0 := hb 0; have e1 := hb 1
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]
      · have e0 := hb 0; have e1 := hb 1
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]; exact J.map_map' _
      · have e0 := hb 2; have e1 := hb 3
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]
      · have e0 := hb 2; have e1 := hb 3
        simp [qframe] at e0 e1 ⊢; rw [e0, e1]; exact J.map_map' _
    exact fun x => LinearMap.congr_fun this x
  refine ⟨u, hJ, fun v => ?_, by simpa [qframe] using hb 0, by simpa [qframe] using hb 2⟩
  funext i
  simp only [crd]
  rw [← hb, LinearIsometryEquiv.inner_map_map]

/-- Conjugation by a change of frame carries `wGroup` to `wGroup`. -/
theorem wGroup_map_conj {u : V ≃ₗᵢ[ℂ] V} (huJ : ∀ x, J (u x) = u (J x)) {a f a' f' : V}
    (hu : ∀ v, crd J a' f' (u v) = crd J a f v) (S : Set (Fin 4 → ℂ)) :
    (wGroup J a f S).map (MulAut.conj u).toMonoidHom = wGroup J a' f' S := by
  have hu1 : ∀ v, u (u.symm v) = v := u.apply_symm_apply
  have key : ∀ {b : V} (hb : ‖b‖ = 1) (hb' : ‖u b‖ = 1),
      (MulAut.conj u).toMonoidHom (zreflIso J hb norm_ω) = zreflIso J hb' norm_ω := by
    intro b hb hb'
    exact IsQRoot.eq_of_isQRoot ((isQRoot_zreflIso (J := J) hb norm_ω).conj huJ)
      (isQRoot_zreflIso hb' norm_ω)
  rw [wGroup, MonoidHom.map_closure, wGroup]
  congr 1
  ext g
  constructor
  · rintro ⟨r, ⟨b, hb, hbS, rfl⟩, rfl⟩
    have hb' : ‖u b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hb]
    exact ⟨u b, hb', by rw [hu]; exact hbS, key hb hb'⟩
  · rintro ⟨b, hb, hbS, rfl⟩
    have hb' : ‖u.symm b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hb]
    refine ⟨zreflIso J hb' norm_ω, ⟨u.symm b, hb', by rw [← hu, hu1]; exact hbS, rfl⟩, ?_⟩
    have hb'' : ‖u (u.symm b)‖ = 1 := by rw [hu1, hb]
    rw [key hb' hb'']
    congr 1
    rw [hu1]

variable {a f : V}

/-- **`O₁` preserves the quartic form `wQ`** in the coordinates of its frame. -/
theorem IsQFrame.wQ_crd_of_mem (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ wGroup J a f o1Set) (v : V) : wQ (crd J a f (g v)) = wQ (crd J a f v) := by
  induction hg using Subgroup.closure_induction generalizing v with
  | mem r hr =>
    obtain ⟨b, hb, hbS, rfl⟩ := hr
    have hq := isQRoot_zreflIso (J := J) hb norm_ω
    obtain ⟨T, u, hu, e | e⟩ := hbS
    · rw [h.crd_refl hV hq, e, crefl_eq_crefl3 (norm_θ3_mul hu), wQ_crefl3]
    · -- the inverse is the reflection with eigenvalue `ω` in `J b`
      have hq' : IsQRoot J (zreflIso J hb norm_ω).symm (J b) ω := by
        have := hq.map_root.symm; rwa [Complex.conj_conj] at this
      have hc : crd J a f (J b) = (conj u * (θ / 3)) • line T := by
        rw [crd_J, e, cJ_smul, cJ_cJ', smul_neg, ← neg_smul]
        congr 1
        simp only [_root_.map_mul, map_div₀, conj_θ, map_ofNat]; ring
      have hcu : ‖conj u‖ = 1 := by rw [Complex.norm_conj, hu]
      have := h.crd_refl hV hq' (zreflIso J hb norm_ω v)
      rw [LinearIsometryEquiv.symm_apply_apply, hc, crefl_eq_crefl3 (norm_θ3_mul hcu)] at this
      rw [this, wQ_crefl3]
  | one => rfl
  | mul g g' _ _ hg hg' => rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hg, hg']
  | inv g _ hg =>
    have := hg (g⁻¹ v)
    rw [show g (g⁻¹ v) = v from congrArg (fun k : V ≃ₗᵢ[ℂ] V => k v) (mul_inv_cancel g)] at this
    exact this.symm

/-- The reflection in the root `f` of `O₂` does not preserve `wQ`. -/
theorem IsQFrame.not_wQ_zreflIso_f (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    wQ (crd J a f (zreflIso J h.norm_f norm_ω (a + f))) ≠ wQ (crd J a f (a + f)) := by
  rw [h.crd_refl hV (isQRoot_zreflIso h.norm_f norm_ω), crd_add, h.crd_a, h.crd_f]
  have hω := ω_ne_one
  simp only [wQ, Witting.crefl, Witting.cinner, Witting.cJ, Fin.sum_univ_four, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val, map_neg, map_one, map_zero]
  ring_nf
  exact hω

/-- **`O₁` and `O₂` are not conjugate.** Conjugation by any unitary map carries neither of the
groups `O₁`, `O₂` in one quaternionic frame onto the other in a second frame. -/
theorem IsQFrame.wGroup_not_conj {a' f' : V} (h : IsQFrame J a f) (h' : IsQFrame J a' f')
    (hV : finrank ℂ V = 4) {w : V ≃ₗᵢ[ℂ] V} :
    (wGroup J a f o1Set).map (MulAut.conj w).toMonoidHom ≠ wGroup J a' f' o2Set ∧
    (wGroup J a f o2Set).map (MulAut.conj w).toMonoidHom ≠ wGroup J a' f' o1Set := by
  -- equal orders in one frame force `O₁ = O₂`, which `wQ` excludes
  have key : Nat.card (wGroup J a' f' o1Set) = Nat.card (wGroup J a' f' o2Set) → False := by
    intro hc
    have := (h'.wGroup_spec hV (Or.inr rfl)).1.1
    have hle : wGroup J a' f' o1Set ≤ wGroup J a' f' o2Set :=
      Subgroup.closure_mono fun r ⟨b, hb, hbS, e⟩ => ⟨b, hb, Set.subset_union_left hbS, e⟩
    have heq := Subgroup.eq_of_le_of_card_ge hle hc.ge
    have hf : zreflIso J h'.norm_f norm_ω ∈ wGroup J a' f' o1Set := by
      rw [heq]
      refine Subgroup.subset_closure ⟨f', h'.norm_f, ?_, rfl⟩
      have e : crd J a' f' f' = (1 * (θ / 3)) • eline 0 := by
        rw [h'.crd_f, one_mul]
        have hθ := θ_sq
        funext i; fin_cases i <;> simp [eline]; linear_combination (1 / 3 : ℂ) * hθ
      rw [e, one_mul]; exact θ3_eline_mem 0
    exact h'.not_wQ_zreflIso_f hV (h'.wQ_crd_of_mem hV hf (a' + f'))
  obtain ⟨u, huJ, hu, -, -⟩ := h.exists_crd_iso h' hV
  have hu1 : Nat.card (wGroup J a f o1Set) = Nat.card (wGroup J a' f' o1Set) :=
    card_eq_of_map_conj (wGroup_map_conj huJ hu o1Set)
  have hu2 : Nat.card (wGroup J a f o2Set) = Nat.card (wGroup J a' f' o2Set) :=
    card_eq_of_map_conj (wGroup_map_conj huJ hu o2Set)
  refine ⟨fun e => key ?_, fun e => key ?_⟩
  · rw [← hu1, card_eq_of_map_conj e]
  · rw [← card_eq_of_map_conj e, hu2]

/-! ### Reflections of order three -/

omit [FiniteDimensional ℂ V] in
/-- `G` contains a symplectic reflection of order three. -/
def HasRefl3 (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ r ∈ G, IsSymplecticReflection (linMap r) ∧ r ^ 3 = 1

omit [FiniteDimensional ℂ V] in
theorem HasRefl3.map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : HasRefl3 G) (w : V ≃ₗᵢ[ℂ] V) :
    HasRefl3 (G.map (MulAut.conj w).toMonoidHom) := by
  obtain ⟨r, hrG, hr, hr3⟩ := hG
  refine ⟨w * r * w⁻¹, ⟨r, hrG, rfl⟩, isSymplecticReflection_conj w hr, ?_⟩
  rw [conj_pow, hr3, mul_one, mul_inv_cancel]

theorem zreflIso_ω_pow_three {b : V} (hb : ‖b‖ = 1) : zreflIso J hb norm_ω ^ 3 = 1 := by
  have := (isQRoot_zreflIso (J := J) hb norm_ω).pow 3
  rw [ω_cube] at this
  exact this.eq_one

theorem IsQFrame.hasRefl3_wGroup (h : IsQFrame J a f) {S : Set (Fin 4 → ℂ)} (hS : o1Set ⊆ S) :
    HasRefl3 (wGroup J a f S) :=
  ⟨zreflIso J h.norm_a norm_ω,
    Subgroup.subset_closure ⟨a, h.norm_a, hS (by rw [h.crd_a]; exact e0_mem_o1Set), rfl⟩,
    isSymplecticReflection_zreflIso h.norm_a norm_ω ω_ne_one (by norm_num : 0 < 3) ω_cube,
    zreflIso_ω_pow_three h.norm_a⟩

/-- **The groups `P` have no reflections of order three**: the trace of `ρ` of such a
reflection would be `-1`, but a signed permutation of order three has trace at least `0`. -/
theorem IsQFrame.not_hasRefl3_pModel (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    (T : Subgroup (Equiv.Perm (Fin 5))) : ¬ HasRefl3 (pModel h hV T) := by
  rintro ⟨r, ⟨hr, σ, -, ε, hε, -, he⟩, hrs, hr3⟩
  obtain ⟨b, hb, ζ, hζ1, hζn, hrb, hrJb, hfix⟩ := exists_root_of_isSymplecticReflection hr hrs
  have hq : IsQRoot J r b ζ := isQRoot_of_root hb hζn hrb hrJb hfix
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, norm_zero] at hb; exact zero_ne_one hb
  have hζ3 : ζ ^ 3 = 1 := by
    have e := (hq.pow 3).apply_root
    rw [hr3] at e
    have : (ζ ^ 3 - 1) • b = 0 := by rw [sub_smul, ← e, one_smul]; simp
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hb0)
  have hn : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζn, Complex.normSq_apply] at this; nlinarith
  have hζre : ζ.re = -1 / 2 := by
    have hP : ζ ^ 2 + ζ + 1 = 0 := by
      have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)
    have h1 := congrArg Complex.re hP
    have h2 := congrArg Complex.im hP
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.add_im,
      Complex.mul_im, Complex.one_im, Complex.zero_re, Complex.zero_im] at h1 h2
    by_contra hne
    have hx : 2 * ζ.re + 1 ≠ 0 := fun h => hne (by linarith)
    have hy : ζ.im = 0 := by
      have : ζ.im * (2 * ζ.re + 1) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_right hx
    have hx0 : ζ.re = 0 := by
      have : ζ.re * (2 * ζ.re + 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_right hx
    rw [hx0, hy] at hn; norm_num at hn
  have hsum := h.sum_dot_rho hV hr hq
  rw [hζre, he] at hsum
  -- `ρ(r)³ = 1`
  have hρ3 : ∀ y, spm σ ε (spm σ ε (spm σ ε y)) = y := by
    intro y
    have hrr : ∀ x, J ((r * r) x) = (r * r) (J x) := commJ_mul hr hr
    have c1 : (⇑(r * r) : V → V) = ⇑r ∘ ⇑r := rfl
    have c2 : (⇑r ∘ ⇑(r * r) : V → V) = ⇑(LinearIsometryEquiv.refl ℂ V) := by
      funext x
      have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g x) hr3
      simpa [pow_succ] using this
    have e1 := h.rho_comp hV hr hrr y
    have e2 := h.rho_comp hV hr hr y
    rw [c2, h.rho_refl hV, c1, e2, he] at e1
    exact e1.symm
  have hnn : ∀ k, 0 ≤ dot (spm σ ε (e5 k)) (e5 k) := by
    intro k
    rw [spm_e5, dot_smul_left, dot_e5]
    split_ifs with hk
    · rcases hε k with h1 | h1
      · rw [h1]; norm_num
      · exfalso
        have hs : spm σ ε (e5 k) = -e5 k := by rw [spm_e5, hk, h1, neg_one_smul]
        have e3 := hρ3 (e5 k)
        simp only [hs, map_neg, neg_neg] at e3
        have := congrArg (fun y => y k) e3
        simp [e5] at this
        norm_num at this
    · norm_num
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hnn k
  linarith

/-! ### The sign character of `O₃` -/

section Sign

variable {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
include hv

omit hv in
theorem units_neg_one_smul (A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) :
    (((-1 : ℤˣ) : ℤ) : ℝ) • A = -A :=
  LinearMap.ext fun y => by simp

/-- No permutation of the simplex acts as `-1`. -/
theorem pmat_ne_neg_id (τ : Equiv.Perm (Fin 6)) : pmat hv τ ≠ -LinearMap.id := by
  intro e
  have key : ∀ j : Fin 6, j ≠ 0 → τ 0 = j := fun j hj => by
    have := pmat_sub hv τ 0 j
    rw [e, LinearMap.neg_apply, LinearMap.id_apply, neg_sub] at this
    exact (eq_of_uvec_sub_eq hv (τ.injective.ne hj.symm) hj this.symm).1
  have h1 := key 1 (by simp)
  have h2 := key 2 (by simp)
  exact absurd (h1.symm.trans h2) (by simp)

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

/-- The elements of `O₃` with `ρ(g) = P_π` for an even permutation `π`. -/
noncomputable def o3Even : Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := {g | (∀ x, J (g x) = g (J x)) ∧
    ∃ π : Equiv.Perm (Fin 6), Equiv.Perm.sign π = 1 ∧ rho (qmat J a f g) = pmat hv π}
  one_mem' := ⟨fun _ => rfl, 1, by simp, by rw [h.rho_one hV, pmat_one]⟩
  mul_mem' := by
    rintro g k ⟨hg, π, hπ, eg⟩ ⟨hk, τ, hτ, ek⟩
    exact ⟨commJ_mul hg hk, π * τ, by rw [map_mul, hπ, hτ, one_mul],
      by rw [h.rho_mul hV hg hk, eg, ek, pmat_mul]⟩
  inv_mem' := by
    rintro g ⟨hg, π, hπ, eg⟩
    refine ⟨commJ_inv hg, π⁻¹, by rw [map_inv, hπ, inv_one], ?_⟩
    have e1 := h.rho_inv_mul hV hg
    rw [eg] at e1
    calc rho (qmat J a f ⇑g⁻¹) = rho (qmat J a f ⇑g⁻¹) ∘ₗ (pmat hv π ∘ₗ pmat hv π⁻¹) := by
          rw [← pmat_mul, mul_inv_cancel, pmat_one, LinearMap.comp_id]
      _ = pmat hv π⁻¹ := by rw [← LinearMap.comp_assoc, e1, LinearMap.id_comp]

omit [FiniteDimensional ℂ V] in
/-- Elements of order three of `O₃` lie in `o3Even`. -/
theorem mem_o3Even_of_pow_three {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ o3Model h hV hv) (h3 : g ^ 3 = 1) :
    g ∈ o3Even hv h hV := by
  obtain ⟨hgJ, π, eπ⟩ := hg
  have e3 : rho (qmat J a f ⇑(g ^ 3)) =
      ((Equiv.Perm.sign (π * (π * π)) : ℤ) : ℝ) • pmat hv (π * (π * π)) := by
    rw [show g ^ 3 = g * (g * g) by rw [pow_succ', sq], h.rho_mul hV hgJ (commJ_mul hgJ hgJ),
      h.rho_mul hV hgJ hgJ, eπ, sign_smul_pmat_mul, sign_smul_pmat_mul]
  rw [h3, h.rho_one hV] at e3
  refine ⟨hgJ, π, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · exact hs
    · exfalso
      have hs3 : Equiv.Perm.sign (π * (π * π)) = -1 := by simp [map_mul, hs]
      rw [hs3, units_neg_one_smul] at e3
      exact pmat_ne_neg_id hv _ (by rw [e3, neg_neg])
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [eπ, hs]; simp
    · exfalso
      have hs3 : Equiv.Perm.sign (π * (π * π)) = -1 := by simp [map_mul, hs]
      rw [hs3, units_neg_one_smul] at e3
      exact pmat_ne_neg_id hv _ (by rw [e3, neg_neg])

/-- A transposition gives an element of `O₃` outside `o3Even`. -/
theorem exists_mem_o3Model_not_mem_o3Even :
    ∃ g ∈ o3Model h hV hv, g ∉ o3Even hv h hV := by
  obtain ⟨g, hg, eg⟩ := h.exists_mem_o3Model hV hv (Equiv.swap 0 1)
  refine ⟨g, hg, ?_⟩
  rintro ⟨-, π, -, eπ⟩
  rw [eπ, Equiv.Perm.sign_swap (by simp), units_neg_one_smul] at eg
  apply pmat_ne_neg_id hv (Equiv.swap 0 1 * π)
  rw [pmat_mul, eg, LinearMap.comp_neg, ← pmat_mul, Equiv.swap_mul_self, pmat_one]

end Sign

/-! ### Generation by elements of order three -/

omit [FiniteDimensional ℂ V] in
/-- `G` is generated by its elements of order dividing three. -/
def GenBy3 (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Prop :=
  Subgroup.closure {g | g ∈ G ∧ g ^ 3 = 1} = G

omit [FiniteDimensional ℂ V] in
theorem GenBy3.map_conj {G : Subgroup (V ≃ₗᵢ[ℂ] V)} (hG : GenBy3 G) (w : V ≃ₗᵢ[ℂ] V) :
    GenBy3 (G.map (MulAut.conj w).toMonoidHom) := by
  unfold GenBy3 at hG ⊢
  conv_rhs => rw [← hG]
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hk3⟩
    refine ⟨k, ⟨hk, (MulAut.conj w).injective ?_⟩, rfl⟩
    rw [map_pow, map_one]; exact hk3
  · rintro ⟨k, ⟨hk, hk3⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, by rw [← map_pow, hk3, map_one]⟩

theorem genBy3_wGroup (S : Set (Fin 4 → ℂ)) : GenBy3 (wGroup J a f S) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
  refine (Subgroup.closure_le _).mpr fun r hr => Subgroup.subset_closure ⟨Subgroup.subset_closure hr, ?_⟩
  obtain ⟨b, hb, -, rfl⟩ := hr
  exact zreflIso_ω_pow_three hb

theorem IsQFrame.not_genBy3_o3Model (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2) :
    ¬ GenBy3 (o3Model h hV hv) := by
  intro hG
  obtain ⟨g, hg, hgE⟩ := exists_mem_o3Model_not_mem_o3Even hv h hV
  have hle : o3Model h hV hv ≤ o3Even hv h hV := by
    rw [← hG]
    exact (Subgroup.closure_le _).mpr fun k hk => mem_o3Even_of_pow_three hv h hV hk.1 hk.2
  exact hgE (hle hg)

/-! ### The orders of `O₃` and of the groups `P` -/

section Orders

open Equiv QuaternionicStructure

omit [FiniteDimensional ℂ V] in
theorem rho_qmat_neg {a f : V} :
    rho (qmat J a f (LinearIsometryEquiv.neg ℂ)) =
      rho (qmat J a f (LinearIsometryEquiv.refl ℂ V)) := by
  have e : qmat J a f (LinearIsometryEquiv.neg ℂ) =
      -qmat J a f (LinearIsometryEquiv.refl ℂ V) :=
    Matrix.ext fun i j => by simp [qmat, qinner_neg_right]
  rw [e]
  refine LinearMap.ext fun y => ?_
  rw [rho_apply, rho_apply]
  simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- A signed permutation determines its permutation. -/
theorem spm_perm_eq {σ σ' : Perm (Fin 5)} {ε ε' : Fin 5 → ℝ} (hε : IsSigns ε)
    (e : spm σ ε = spm σ' ε') : σ = σ' := by
  ext k
  by_contra hne
  have := congrArg (fun A => A (e5 k) (σ k)) e
  simp only [spm_e5] at this
  have hne' : σ k ≠ σ' k := fun e => hne (congrArg _ e)
  simp [e5, hne'] at this
  exact hε.ne_zero k this

section Simplex

variable {v : Fin 5 → Fin 5 → ℝ} (hv : ∀ k l, dot (v k) (v l) = if k = l then 1 else 1 / 2)
include hv

theorem pmat_eq_id {τ : Perm (Fin 6)} (e : pmat hv τ = LinearMap.id) : τ = 1 := by
  have key : ∀ j : Fin 6, j ≠ 0 → τ 0 = 0 ∧ τ j = j := fun j hj => by
    have := pmat_sub hv τ 0 j
    rw [e, LinearMap.id_apply] at this
    exact eq_of_uvec_sub_eq hv (τ.injective.ne hj.symm) hj.symm this.symm
  refine Equiv.ext fun k => ?_
  rw [Perm.one_apply]
  by_cases hk : k = 0
  · subst hk; exact (key 1 (by simp)).1
  · exact (key k hk).2

/-- `π ↦ sign(π) P_π` is injective. -/
theorem sign_smul_pmat_injective {π τ : Perm (Fin 6)}
    (e : ((Perm.sign π : ℤ) : ℝ) • pmat hv π = ((Perm.sign τ : ℤ) : ℝ) • pmat hv τ) : π = τ := by
  have e2 := congrArg (fun A => (((Perm.sign τ⁻¹ : ℤ) : ℝ) • pmat hv τ⁻¹) ∘ₗ A) e
  simp only [sign_smul_pmat_mul, inv_mul_cancel, pmat_one, map_one, Units.val_one,
    Int.cast_one, one_smul] at e2
  rcases Int.units_eq_one_or (Perm.sign (τ⁻¹ * π)) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_smul] at e2
    exact (inv_mul_eq_one.mp (pmat_eq_id hv e2)).symm
  · rw [hs, units_neg_one_smul] at e2
    exact absurd (by rw [← e2, neg_neg]) (pmat_ne_neg_id hv (τ⁻¹ * π))

variable (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
theorem exists_sign_smul_pmat (g : o3Model h hV hv) :
    ∃ π : Perm (Fin 6), rho (qmat J a f g) = ((Perm.sign π : ℤ) : ℝ) • pmat hv π :=
  g.2.2

/-- The permutation `π` with `ρ(g) = sign(π) P_π`. -/
noncomputable def piHom : o3Model h hV hv →* Perm (Fin 6) :=
  MonoidHom.mk' (fun g => Classical.choose (exists_sign_smul_pmat hv h hV g)) fun g k => by
    apply sign_smul_pmat_injective hv
    rw [← sign_smul_pmat_mul, ← Classical.choose_spec (exists_sign_smul_pmat hv h hV g),
      ← Classical.choose_spec (exists_sign_smul_pmat hv h hV k),
      ← Classical.choose_spec (exists_sign_smul_pmat hv h hV (g * k))]
    exact h.rho_mul hV g.2.1 k.2.1

omit [FiniteDimensional ℂ V] in
theorem piHom_spec (g : o3Model h hV hv) :
    rho (qmat J a f g) = ((Perm.sign (piHom hv h hV g) : ℤ) : ℝ) • pmat hv (piHom hv h hV g) :=
  Classical.choose_spec (exists_sign_smul_pmat hv h hV g)

omit [FiniteDimensional ℂ V] in
theorem piHom_eq {g : o3Model h hV hv} {π : Perm (Fin 6)}
    (e : rho (qmat J a f g) = ((Perm.sign π : ℤ) : ℝ) • pmat hv π) : piHom hv h hV g = π :=
  sign_smul_pmat_injective hv (by rw [← piHom_spec, e])

omit [FiniteDimensional ℂ V] in
theorem neg_mem_o3Model : LinearIsometryEquiv.neg ℂ ∈ o3Model h hV hv :=
  ⟨fun x => by simp, by rw [rho_qmat_neg, h.rho_refl hV]; exact id_mem_a5Group hv⟩

/-- **The order of `O₃` is `1440`** ([Coh80, Table III]). -/
theorem card_o3Model : Nat.card (o3Model h hV hv) = 1440 := by
  have hrange : (piHom hv h hV).range = ⊤ := by
    refine eq_top_iff.mpr fun π _ => ?_
    obtain ⟨g, hg, eg⟩ := h.exists_mem_o3Model hV hv π
    exact ⟨⟨g, hg⟩, piHom_eq hv h hV eg⟩
  have hid : ∀ g : o3Model h hV hv, g ∈ (piHom hv h hV).ker ↔
      rho (qmat J a f g) = LinearMap.id := fun g => by
    rw [MonoidHom.mem_ker]
    constructor
    · intro e; rw [piHom_spec, e, pmat_one]; simp
    · intro e; exact piHom_eq hv h hV (by rw [e, pmat_one]; simp)
  have hn : (⟨_, neg_mem_o3Model hv h hV⟩ : o3Model h hV hv) ∈ (piHom hv h hV).ker :=
    (hid _).mpr ((rho_qmat_neg).trans (h.rho_refl hV))
  have ha : a ≠ 0 := fun h0 => by have := h.norm_a; rw [h0, norm_zero] at this; simp at this
  have hker : Nat.card (piHom hv h hV).ker = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨1, ⟨_, hn⟩, fun e => ?_, ?_⟩
    · have e1 : a = -a := congrArg
        (fun k : (piHom hv h hV).ker => ((k : o3Model h hV hv) : V ≃ₗᵢ[ℂ] V) a) e
      have e2 : (2 : ℂ) • a = 0 := by
        rw [two_smul]; nth_rewrite 2 [e1]; exact add_neg_cancel a
      exact ha ((smul_eq_zero.mp e2).resolve_left two_ne_zero)
    · refine Set.eq_univ_of_forall fun k => ?_
      have hk := (hid k).mp k.2
      rcases h.eq_or_eq_neg_of_rho hV (k : o3Model h hV hv).2.1
        (fun y => LinearMap.congr_fun hk y) with e | e
      · left; ext v; simpa using e v
      · right; ext v; simpa using e v
  rw [← Subgroup.card_ker_mul_card_range (piHom hv h hV), hker, hrange, Subgroup.card_top,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

end Simplex

variable (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h hV

omit [FiniteDimensional ℂ V] in
theorem exists_spm (T : Subgroup (Perm (Fin 5))) (g : pModel h hV T) :
    ∃ σ ∈ T, ∃ ε, IsSigns ε ∧ (∏ k, ε k) * Perm.sign σ = 1 ∧ rho (qmat J a f g) = spm σ ε :=
  g.2.2

/-- The permutation `σ` with `ρ(g) = spm σ ε`. -/
noncomputable def sigHom (T : Subgroup (Perm (Fin 5))) : pModel h hV T →* Perm (Fin 5) :=
  MonoidHom.mk' (fun g => Classical.choose (exists_spm h hV T g)) fun g k => by
    obtain ⟨-, ε, hε, -, eg⟩ := Classical.choose_spec (exists_spm h hV T g)
    obtain ⟨-, δ, hδ, -, ek⟩ := Classical.choose_spec (exists_spm h hV T k)
    obtain ⟨-, η, hη, -, egk⟩ := Classical.choose_spec (exists_spm h hV T (g * k))
    have e : rho (qmat J a f ((g * k : pModel h hV T) : V ≃ₗᵢ[ℂ] V)) =
        spm (Classical.choose (exists_spm h hV T g) * Classical.choose (exists_spm h hV T k))
          (fun l => ε (Classical.choose (exists_spm h hV T k) l) * δ l) := by
      rw [show ((g * k : pModel h hV T) : V ≃ₗᵢ[ℂ] V) = g * k from rfl,
        h.rho_mul hV g.2.1 k.2.1, ← spm_comp, ← eg, ← ek]
      rfl
    exact spm_perm_eq hη (egk.symm.trans e)

omit [FiniteDimensional ℂ V] in
theorem sigHom_eq (T : Subgroup (Perm (Fin 5))) {g : pModel h hV T} {σ : Perm (Fin 5)}
    {ε : Fin 5 → ℝ} (e : rho (qmat J a f g) = spm σ ε) : sigHom h hV T g = σ := by
  obtain ⟨-, η, hη, -, eg⟩ := Classical.choose_spec (exists_spm h hV T g)
  exact spm_perm_eq hη (eg.symm.trans e)

omit h hV in
/-- The elements with `ρ(g)` a diagonal sign matrix of determinant `1`. -/
def signSet (J : QuaternionicStructure V) (a f : V) : Set (V ≃ₗᵢ[ℂ] V) :=
  {g | (∀ x, J (g x) = g (J x)) ∧ ∃ ε, IsSigns ε ∧ ∏ k, ε k = 1 ∧ rho (qmat J a f g) = spm 1 ε}

/-- The kernel of `sigHom` is `signSet`. -/
noncomputable def kerSigEquiv (T : Subgroup (Perm (Fin 5))) :
    (sigHom h hV T).ker ≃ signSet J a f where
  toFun k := ⟨k, k.1.2.1, by
    obtain ⟨-, ε, hε, hp, e⟩ := Classical.choose_spec (exists_spm h hV T k)
    have h1 : sigHom h hV T k = 1 := k.2
    change Classical.choose (exists_spm h hV T k) = 1 at h1
    rw [h1] at hp e
    exact ⟨ε, hε, by simpa using hp, e⟩⟩
  invFun g := ⟨⟨g, g.2.1, by
    obtain ⟨ε, hε, hp, e⟩ := g.2.2
    exact ⟨1, T.one_mem, ε, hε, by simp [hp], e⟩⟩, by
    obtain ⟨ε, hε, hp, e⟩ := g.2.2
    exact sigHom_eq h hV T e⟩
  left_inv k := rfl
  right_inv g := rfl

omit [FiniteDimensional ℂ V] in
theorem isPGroup_ker_sigHom : IsPGroup 2 (sigHom h hV ⊤).ker := by
  intro k
  refine ⟨2, ?_⟩
  obtain ⟨-, ε, hε, -, e⟩ := Classical.choose_spec (exists_spm h hV ⊤ k)
  have h1 : sigHom h hV ⊤ k = 1 := k.2
  change Classical.choose (exists_spm h hV ⊤ k) = 1 at h1
  rw [h1] at e
  have key : ∀ g : V ≃ₗᵢ[ℂ] V, (∀ x, J (g x) = g (J x)) → rho (qmat J a f g) = spm 1 ε →
      g ^ 4 = 1 := by
    intro g hg e
    have hid : spm (1 * 1) (fun l => ε ((1 : Perm (Fin 5)) l) * ε l) = LinearMap.id := by
      rw [mul_one, ← spm_one_one]
      congr 1; funext l; exact hε.mul_self l
    have hsq : ∀ y, rho (qmat J a f ⇑(g * g)) y = y := fun y => by
      rw [h.rho_mul hV hg hg, e, spm_comp, hid]; rfl
    have h4 : g ^ 4 = (g * g) * (g * g) := by
      rw [show 4 = 2 + 2 from rfl, pow_add, sq]
    rcases h.eq_or_eq_neg_of_rho hV (commJ_mul hg hg) hsq with e2 | e2
    · have : g * g = 1 := LinearIsometryEquiv.ext e2
      rw [h4, this, one_mul]
    · refine LinearIsometryEquiv.ext fun v => ?_
      rw [h4, LinearIsometryEquiv.coe_mul, Function.comp_apply, e2, e2, neg_neg]
      rfl
  have := key _ (k : pModel h hV ⊤).2.1 e
  apply Subtype.ext; apply Subtype.ext
  simpa using this

/-- **The orders of the groups `P`**: `|P_T| = 2ⁿ |T|` for an `n` independent of `T`. -/
theorem exists_card_pModel :
    ∃ n : ℕ, ∀ T : Subgroup (Perm (Fin 5)), Nat.card (pModel h hV T) = 2 ^ n * Nat.card T := by
  have hfin : ∀ T, Finite (pModel h hV T) := fun T => finite_rhoPre h hV (finite_spmSet T)
  have hrange : ∀ T, (sigHom h hV T).range = T := fun T => by
    refine le_antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨g, rfl⟩
      exact (Classical.choose_spec (exists_spm h hV T g)).1
    set ε : Fin 5 → ℝ := fun k => if k = 0 then ((Perm.sign σ : ℤ) : ℝ) else 1 with hεdef
    have hs1 : ((Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Perm.sign σ : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> rw [e] <;> norm_num
    have hε : IsSigns ε := fun k => by
      by_cases hk : k = 0
      · simpa [hεdef, hk] using hs1
      · simp [hεdef, hk]
    have hp : (∏ k, ε k) * Perm.sign σ = 1 := by
      simp only [Fin.prod_univ_five, hεdef]
      rcases hs1 with e | e <;> simp [e]
    obtain ⟨g, hg, hdet, c, hc, e⟩ := h.exists_rho_eq hV (spm σ ε) (dot_spm hε)
    have hc1 : c = 1 := by
      have := congrArg LinearMap.det (LinearMap.ext e : spm σ ε = c • rho (qmat J a f g))
      rw [det_spm, hp, LinearMap.det_smul, hdet, Module.finrank_fin_fun] at this
      have h5 : c ^ 5 = c := by rw [show c ^ 5 = c * (c ^ 2) ^ 2 by ring, hc]; ring
      linarith
    have he' : spm σ ε = rho (qmat J a f g) := LinearMap.ext fun y => by rw [e y, hc1, one_smul]
    have hgT : g ∈ pModel h hV T := ⟨hg, σ, hσ, ε, hε, hp, he'.symm⟩
    exact ⟨⟨g, hgT⟩, sigHom_eq h hV T (g := ⟨g, hgT⟩) he'.symm⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp (isPGroup_ker_sigHom h hV)
  refine ⟨n, fun T => ?_⟩
  rw [← Subgroup.card_ker_mul_card_range (sigHom h hV T), hrange,
    Nat.card_congr (kerSigEquiv h hV T), ← Nat.card_congr (kerSigEquiv h hV ⊤), hn]

end Orders

open Equiv Fin.NatCast Fin.CommRing

/-! ### The dihedral group of order `10` is a proper subgroup of `A₅` -/

/-- The permutations of `ℤ/5` that preserve differences up to sign. -/
def diffSubgroup : Subgroup (Perm (Fin 5)) where
  carrier := {σ | ∀ x y : Fin 5, σ x - σ y = x - y ∨ σ x - σ y = y - x}
  one_mem' x y := Or.inl rfl
  mul_mem' {σ τ} hσ hτ x y := by
    simp only [Set.mem_ofPred_eq, Perm.mul_apply] at hσ hτ ⊢
    rcases hτ x y with e | e <;> rcases hσ (τ x) (τ y) with e' | e'
    · left; rw [e', e]
    · right; rw [e']; linear_combination -e
    · right; rw [e', e]
    · left; rw [e']; linear_combination -e
  inv_mem' {σ} hσ x y := by
    have := hσ (σ⁻¹ x) (σ⁻¹ y)
    have hx : σ (σ⁻¹ x) = x := by simp
    have hy : σ (σ⁻¹ y) = y := by simp
    rw [hx, hy] at this
    rcases this with e | e
    · left; exact e.symm
    · right; linear_combination e

theorem dihedral5_le_diffSubgroup : dihedral5 ≤ diffSubgroup := by
  rw [dihedral5, Subgroup.closure_le]
  refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
  · intro x y; left; simp [finRotate_apply]
  · intro x y; right; show -x - -y = y - x; ring

theorem neg_eq_swap_mul_swap : Equiv.neg (Fin 5) = swap 1 4 * swap 2 3 := by
  ext x; fin_cases x <;> rfl

theorem dihedral5_le_alternatingGroup : dihedral5 ≤ alternatingGroup (Fin 5) := by
  rw [dihedral5, Subgroup.closure_le]
  refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
  · rw [SetLike.mem_coe, Perm.mem_alternatingGroup, sign_finRotate]; rfl
  · rw [SetLike.mem_coe, Perm.mem_alternatingGroup, neg_eq_swap_mul_swap, map_mul,
      Perm.sign_swap (by simp), Perm.sign_swap (by simp)]; rfl

theorem card_dihedral5_dvd : Nat.card dihedral5 ∣ 60 := by
  have := Subgroup.card_dvd_of_le dihedral5_le_alternatingGroup
  rwa [nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin]
    at this

theorem card_dihedral5_ne_sixty : Nat.card dihedral5 ≠ 60 := by
  intro e
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin]; rfl
  have hEq := Subgroup.eq_of_le_of_card_ge dihedral5_le_alternatingGroup (by rw [hA, e])
  have hc : swap (0 : Fin 5) 1 * swap 1 2 ∈ alternatingGroup (Fin 5) := by
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by simp), Perm.sign_swap (by simp)]; rfl
  rw [← hEq] at hc
  have := dihedral5_le_diffSubgroup hc 0 2
  simp only [Perm.mul_apply] at this
  rw [show swap (1 : Fin 5) 2 0 = 0 from rfl, show swap (0 : Fin 5) 1 0 = 1 from rfl,
    show swap (1 : Fin 5) 2 2 = 1 from rfl, show swap (0 : Fin 5) 1 1 = 0 from rfl] at this
  rw [show (1 : Fin 5) - 0 = 1 from rfl, show (0 : Fin 5) - 2 = 3 from rfl,
    show (2 : Fin 5) - 0 = 2 from rfl] at this
  rcases this with e | e <;> exact absurd e (by simp)

omit [FiniteDimensional ℂ V] in
theorem qmat_conj {a' f' : V} {u : V ≃ₗᵢ[ℂ] V} (huJ : ∀ x, J (u x) = u (J x)) (hua : u a = a')
    (huf : u f = f') (g : V → V) : qmat J a f (u.symm ∘ g ∘ u) = qmat J a' f' g := by
  ext1 i j
  simp only [qmat, Matrix.of_apply, Function.comp_apply]
  rw [← J.qinner_map huJ, LinearIsometryEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [hua, huf]

omit [FiniteDimensional ℂ V] in
/-- **Change of frame for the groups `P`.** -/
theorem pModel_map_conj {a' f' : V} (h : IsQFrame J a f) (h' : IsQFrame J a' f')
    (hV : finrank ℂ V = 4) {u : V ≃ₗᵢ[ℂ] V} (huJ : ∀ x, J (u x) = u (J x)) (hua : u a = a')
    (huf : u f = f') (T : Subgroup (Perm (Fin 5))) :
    (pModel h hV T).map (MulAut.conj u).toMonoidHom = pModel h' hV T := by
  have key : ∀ k : V ≃ₗᵢ[ℂ] V, qmat J a' f' ⇑(u * k * u⁻¹) = qmat J a f k := fun k => by
    rw [← qmat_conj huJ hua huf]
    congr 1; funext x; simp
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, ⟨hk, hkT⟩, rfl⟩
    exact ⟨commJ_mul (commJ_mul huJ hk) (commJ_inv huJ), by rw [key]; exact hkT⟩
  · rintro ⟨hg, hgT⟩
    refine ⟨u⁻¹ * g * u, ⟨commJ_mul (commJ_mul (commJ_inv huJ) hg) huJ, ?_⟩, by group⟩
    rw [← key]; convert hgT using 3; group

/-! ### The six groups of type `4` are pairwise non-conjugate -/

/-- The six groups of [Coh80, Table II] with `K` of type `4`, in the order `O₁, O₂, O₃, P₁,
P₂, P₃`. -/
noncomputable def cohenFour (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    Fin 6 → Subgroup (V ≃ₗᵢ[ℂ] V) :=
  ![wGroup J a f o1Set, wGroup J a f o2Set, o3Model h hV dot_a5Vec, pModel h hV ⊤,
    pModel h hV (alternatingGroup (Fin 5)), pModel h hV dihedral5]

theorem nine_not_dvd {n m : ℕ} (hm : m ∣ 120) : ¬ 9 ∣ 2 ^ n * m := fun h9 => by
  have : 9 ∣ m := (Nat.Coprime.pow_right n (by norm_num : Nat.Coprime 9 2)).dvd_of_dvd_mul_left h9
  have := this.trans hm
  norm_num at this

variable {a f : V}

/-- The invariants that separate the six groups of type `4`. -/
theorem IsQFrame.cohenFour_invariants (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (i : Fin 6) :
    (i.val ≤ 1 → HasRefl3 (cohenFour h hV i) ∧ GenBy3 (cohenFour h hV i)) ∧
    (i.val = 2 → ¬ GenBy3 (cohenFour h hV i) ∧ Nat.card (cohenFour h hV i) = 1440) ∧
    (3 ≤ i.val → ¬ HasRefl3 (cohenFour h hV i)) := by
  fin_cases i
  · exact ⟨fun _ => ⟨h.hasRefl3_wGroup subset_rfl, genBy3_wGroup _⟩, by simp, by simp⟩
  · exact ⟨fun _ => ⟨h.hasRefl3_wGroup Set.subset_union_left, genBy3_wGroup _⟩, by simp,
      by simp⟩
  · exact ⟨by simp, fun _ => ⟨h.not_genBy3_o3Model hV dot_a5Vec, card_o3Model dot_a5Vec h hV⟩,
      by simp⟩
  · exact ⟨by simp, by simp, fun _ => h.not_hasRefl3_pModel hV _⟩
  · exact ⟨by simp, by simp, fun _ => h.not_hasRefl3_pModel hV _⟩
  · exact ⟨by simp, by simp, fun _ => h.not_hasRefl3_pModel hV _⟩

/-- The orders of the groups `P` relative to `2ⁿ`. -/
noncomputable def pIndex : Fin 6 → ℕ := ![0, 0, 0, 120, 60, Nat.card dihedral5]

theorem IsQFrame.card_cohenFour_p (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {n : ℕ}
    (hn : ∀ T, Nat.card (pModel h hV T) = 2 ^ n * Nat.card T) (i : Fin 6) (hi : 3 ≤ i.val) :
    Nat.card (cohenFour h hV i) = 2 ^ n * pIndex i := by
  have hS : Nat.card (⊤ : Subgroup (Perm (Fin 5))) = 120 := by
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin]
    rfl
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin]; rfl
  fin_cases i
  · simp at hi
  · simp at hi
  · simp at hi
  · exact (hn _).trans (by rw [hS]; rfl)
  · exact (hn _).trans (by rw [hA]; rfl)
  · exact hn _

theorem pIndex_dvd (i : Fin 6) (hi : 3 ≤ i.val) : pIndex i ∣ 120 := by
  fin_cases i
  · simp at hi
  · simp at hi
  · simp at hi
  · exact dvd_rfl
  · exact ⟨2, rfl⟩
  · exact card_dihedral5_dvd.trans ⟨2, rfl⟩

theorem pIndex_inj {i j : Fin 6} (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) (e : pIndex i = pIndex j) :
    i = j := by
  have hD60 := card_dihedral5_ne_sixty
  have hD120 : Nat.card dihedral5 ≠ 120 := fun e => by
    have := Nat.le_of_dvd (by norm_num) card_dihedral5_dvd; omega
  fin_cases i <;> fin_cases j <;> simp [pIndex] at hi hj e ⊢ <;> omega

/-- **The six groups of type `4` are pairwise non-conjugate** ([Coh80, Table II]). -/
theorem IsQFrame.cohenFour_not_conj {a' f' : V} (h : IsQFrame J a f) (h' : IsQFrame J a' f')
    (hV : finrank ℂ V = 4) {i j : Fin 6} {w : V ≃ₗᵢ[ℂ] V}
    (e : (cohenFour h hV i).map (MulAut.conj w).toMonoidHom = cohenFour h' hV j) : i = j := by
  have hcard := card_eq_of_map_conj e
  have e' : (cohenFour h' hV j).map (MulAut.conj w⁻¹).toMonoidHom = cohenFour h hV i := by
    rw [← e, map_conj_inv_map_conj]
  have h3 : HasRefl3 (cohenFour h hV i) ↔ HasRefl3 (cohenFour h' hV j) :=
    ⟨fun hr => e ▸ hr.map_conj w, fun hr => e' ▸ hr.map_conj w⁻¹⟩
  have g3 : GenBy3 (cohenFour h hV i) ↔ GenBy3 (cohenFour h' hV j) :=
    ⟨fun hr => e ▸ hr.map_conj w, fun hr => e' ▸ hr.map_conj w⁻¹⟩
  obtain ⟨u, huJ, -, hua, huf⟩ := h.exists_crd_iso h' hV
  obtain ⟨n, hn⟩ := exists_card_pModel h hV
  have hn' : ∀ T, Nat.card (pModel h' hV T) = 2 ^ n * Nat.card T := fun T =>
    (card_eq_of_map_conj (pModel_map_conj h h' hV huJ hua huf T)).symm.trans (hn T)
  obtain ⟨Ri, Oi, Pi⟩ := h.cohenFour_invariants hV i
  obtain ⟨Rj, Oj, Pj⟩ := h'.cohenFour_invariants hV j
  have h2 : 0 < 2 ^ n := by positivity
  have nine : ∀ k : Fin 6, 3 ≤ k.val → ¬ 9 ∣ 2 ^ n * pIndex k := fun k hk =>
    nine_not_dvd (pIndex_dvd k hk)
  rcases (by omega : i.val ≤ 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi <;>
  rcases (by omega : j.val ≤ 1 ∨ j.val = 2 ∨ 3 ≤ j.val) with hj | hj | hj
  · have hw := h.wGroup_not_conj h' hV (w := w)
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    · exact hw.1 e
    · exact hw.2 e
  · exact absurd (g3.mp (Ri hi).2) (Oj hj).1
  · exact absurd (h3.mp (Ri hi).1) (Pj hj)
  · exact absurd (g3.mpr (Rj hj).2) (Oi hi).1
  · exact Fin.ext (hi.trans hj.symm)
  · have := (Oi hi).2.symm.trans (hcard.trans (h'.card_cohenFour_p hV hn' j hj))
    exact absurd (this ▸ (by norm_num : 9 ∣ 1440)) (nine j hj)
  · exact absurd (h3.mpr (Rj hj).1) (Pi hi)
  · have := (Oj hj).2.symm.trans (hcard.symm.trans (h.card_cohenFour_p hV hn i hi))
    exact absurd (this ▸ (by norm_num : 9 ∣ 1440)) (nine i hi)
  · have := (h.card_cohenFour_p hV hn i hi).symm.trans
      (hcard.trans (h'.card_cohenFour_p hV hn' j hj))
    exact pIndex_inj hi hj (Nat.eq_of_mul_eq_mul_left h2 this)

end OrderThree

end SymplecticReflectionGroup
