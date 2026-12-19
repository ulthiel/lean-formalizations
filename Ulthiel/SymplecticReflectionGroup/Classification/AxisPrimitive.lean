/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.AxisGroup
public import Ulthiel.LinearAlgebra.UnitaryGroup.RankTwo
public import Ulthiel.SymplecticReflectionGroup.Classification.RankOne

/-!
# Invariant subspaces of the axis space

Let `G` act primitively on `V`, `dim_ℂ V = 4`, with a quaternionic frame `a, f`. We show that a
line or a plane of `ℝ⁵` that is invariant under all `ρ(M_g)` leads to a system of imprimitivity.

The tool is a splitting of `V`. Let `K` be a `2 × 2` matrix over `ℍ` with `K Kᴴ = 1` and
`K² = μ²` for a complex unit `μ`. The vectors whose coordinates `c` satisfy `c K = μ c`, resp.
`c K = -μ c`, form complex subspaces `E₊`, `E₋` with `V = E₊ ⊕ E₋` orthogonally. If every
`M_g` commutes or anticommutes with `K`, then `G` permutes `{E₊, E₋}`.

For an invariant line `ℝ y` we take `K = ŷ` and `μ = 1`; then `E₊` and `E₋` are the
quaternionic lines with axes `y` and `-y`. For an invariant plane with orthonormal basis
`y₁, y₂` we take `K = ŷ₁ ŷ₂` and `μ = i`; here `J` exchanges `E₊` and `E₋`.

It follows that `ρ(G)` leaves no subspace of `ℝ⁵` invariant except `0` and `ℝ⁵`
(`IsQFrame.eq_bot_or_eq_top`), which the classification of the primitive groups of rank two
(`SymplecticReflectionGroup.OrderThree.classification_four`) uses throughout. The arguments are our
own.
-/

@[expose] public section

open Module Matrix Quaternion UnitaryGroup
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Coordinates -/

theorem fst_neg (q : ℍ) : QuaternionicStructure.fst (-q) = -QuaternionicStructure.fst q := by
  apply Complex.ext <;> simp [QuaternionicStructure.fst]

theorem vecMul_lmul (μ : ℍ) (c : Fin 2 → ℍ) (K : Matrix (Fin 2) (Fin 2) ℍ) :
    (fun k => μ * c k) ᵥ* K = fun k => μ * (c ᵥ* K) k := by
  funext j
  simp [vecMul, dotProduct, Fin.sum_univ_two, mul_assoc, mul_add]

theorem fst_mul_mul_star (μ : ℂ) (s : ℍ) :
    QuaternionicStructure.fst ((μ : ℍ) * s * star (μ : ℍ)) =
      Complex.normSq μ * QuaternionicStructure.fst s := by
  have h : star (μ : ℍ) = ((conj μ : ℂ) : ℍ) := by ext <;> simp
  rw [h, QuaternionicStructure.fst_mul, QuaternionicStructure.fst_mul]
  simp only [QuaternionicStructure.fst_coe, QuaternionicStructure.snd_coe, map_zero, mul_zero,
    sub_zero, zero_mul]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Coordinate vectors in the two eigenspaces are orthogonal over `ℂ`. -/
theorem fst_cinner_eq_zero {K : Matrix (Fin 2) (Fin 2) ℍ} (hK : K * Kᴴ = 1) {μ : ℂ}
    (hμ : ‖μ‖ = 1) {c c' : Fin 2 → ℍ} (hc : c ᵥ* K = fun k => (μ : ℍ) * c k)
    (hc' : c' ᵥ* K = fun k => -(μ : ℍ) * c' k) :
    QuaternionicStructure.fst (cinner c c') = 0 := by
  have h := cinner_vecMul c c' hK
  rw [hc, hc'] at h
  have e : cinner (fun k => (μ : ℍ) * c k) (fun k => -(μ : ℍ) * c' k) =
      -((μ : ℍ) * cinner c c' * star (μ : ℍ)) := by
    simp only [cinner, Fin.sum_univ_two, star_mul]
    noncomm_ring
  rw [e] at h
  have := congrArg QuaternionicStructure.fst h
  rw [fst_neg, fst_mul_mul_star, Complex.normSq_eq_norm_sq, hμ] at this
  simp at this
  linear_combination -this / 2

theorem lin_vecMul (p q : ℍ) (u w : Fin 2 → ℍ) (K : Matrix (Fin 2) (Fin 2) ℍ) :
    (fun k => p * u k + q * w k) ᵥ* K = fun k => p * (u ᵥ* K) k + q * (w ᵥ* K) k := by
  funext j
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  noncomm_ring

theorem coeComplex_comm (z w : ℂ) : (z : ℍ) * (w : ℍ) = (w : ℍ) * (z : ℍ) := by
  rw [← coeComplex_mul, ← coeComplex_mul, mul_comm]

theorem hatL_sq (y : Fin 5 → ℝ) : hatL y * hatL y = dot y y • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
  have h := hatL_mul_add y y
  rw [← two_mul, mul_smul] at h
  have h2 : (2 : ℝ) • (hatL y * hatL y) = (2 : ℝ) • (dot y y • (1 : Matrix (Fin 2) (Fin 2) ℍ)) := by
    rw [← h, two_smul, two_mul]
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2

theorem hatL_anticomm {y y' : Fin 5 → ℝ} (h : dot y y' = 0) :
    hatL y' * hatL y = -(hatL y * hatL y') := by
  have e := hatL_mul_add y y'
  rw [h, mul_zero, zero_smul] at e
  exact eq_neg_of_add_eq_zero_right e

theorem dot_comb (α β γ δ : ℝ) (y y' : Fin 5 → ℝ) :
    dot (α • y + β • y') (γ • y + δ • y') =
      α * γ * dot y y + (α * δ + β * γ) * dot y y' + β * δ * dot y' y' := by
  simp only [dot, Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ℝ⁵` as a Euclidean space. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- The identification of `E5` with `Fin 5 → ℝ`. -/
noncomputable abbrev toR5 : E5 ≃ₗ[ℝ] (Fin 5 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)

theorem inner_eq_dot (x y : E5) : ⟪x, y⟫_ℝ = dot (toR5 x) (toR5 y) := by
  simp [dot, PiLp.inner_apply, mul_comm]

theorem eq_sum_of_mem {W : Submodule ℝ E5} {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) {x : E5}
    (hx : x ∈ W) : x = ∑ i, ⟪(b i : E5), x⟫_ℝ • (b i : E5) := by
  have e := congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)
  simpa [Submodule.coe_inner] using e.symm

namespace OrderThree

open QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

theorem qcrd_add (a f x y : V) :
    qcrd J a f (x + y) = fun k => qcrd J a f x k + qcrd J a f y k := by
  funext k; fin_cases k <;> simp [qcrd, qinner_add_right]

theorem qcrd_zero (a f : V) : qcrd J a f 0 = 0 := by
  funext k; fin_cases k <;> simp [qcrd]

theorem qcrd_smul (a f : V) (z : ℂ) (x : V) :
    qcrd J a f (z • x) = fun k => (z : ℍ) * qcrd J a f x k := by
  rw [← J.coe_qsmul]; funext k; fin_cases k <;> simp [qcrd, qinner_qsmul_right]

theorem qcrd_J (a f x : V) : qcrd J a f (J x) = fun k => qj * qcrd J a f x k := by
  have hJ : J x = J.qsmul qj x := by
    have h1 : fst qj = 0 := by apply Complex.ext <;> simp [fst, qj]
    have h2 : snd qj = 1 := by apply Complex.ext <;> simp [snd, qj]
    simp [qsmul_def, h1, h2]
  rw [hJ]; funext k; fin_cases k <;> simp [qcrd, qinner_qsmul_right]

variable (J) in
/-- The vectors whose coordinates `c` satisfy `c K = μ c`. -/
noncomputable def esp (a f : V) (K : Matrix (Fin 2) (Fin 2) ℍ) (μ : ℂ) : Submodule ℂ V where
  carrier := {x | qcrd J a f x ᵥ* K = fun k => (μ : ℍ) * qcrd J a f x k}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have := lin_vecMul 1 1 (qcrd J a f x) (qcrd J a f y) K
    simp only [one_mul] at this
    rw [qcrd_add, this, hx, hy]
    funext k; simp [mul_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, qcrd_zero]
    funext k; simp [vecMul, dotProduct]
  smul_mem' z x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [qcrd_smul, vecMul_lmul, hx]
    funext k; rw [← mul_assoc, ← mul_assoc, coeComplex_comm]

theorem mem_esp {a f : V} {K : Matrix (Fin 2) (Fin 2) ℍ} {μ : ℂ} {x : V} :
    x ∈ esp J a f K μ ↔ qcrd J a f x ᵥ* K = fun k => (μ : ℍ) * qcrd J a f x k := Iff.rfl

variable {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
include h

theorem IsQFrame.qcrd_fcomb (w : Fin 2 → ℍ) : qcrd J a f (fcomb J ![a, f] w) = w := by
  funext k; rw [qcrd_apply, qinner_fcomb h.qinner_frame]

include hV

theorem IsQFrame.esp_isOrtho {K : Matrix (Fin 2) (Fin 2) ℍ} (hK : K * Kᴴ = 1) {μ : ℂ}
    (hμ : ‖μ‖ = 1) : esp J a f K μ ⟂ esp J a f K (-μ) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rw [← fst_qinner, h.qinner_eq_cinner hV]
  refine fst_cinner_eq_zero hK hμ hx ?_
  rw [mem_esp.mp hy]; funext k; rw [show ((-μ : ℂ) : ℍ) = -(μ : ℍ) by ext <;> simp]

theorem IsQFrame.esp_sup {K : Matrix (Fin 2) (Fin 2) ℍ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hKK : ∀ c : Fin 2 → ℍ, c ᵥ* K ᵥ* K = fun k => (μ : ℍ) * ((μ : ℍ) * c k)) :
    esp J a f K μ ⊔ esp J a f K (-μ) = ⊤ := by
  have hνμ : ((conj μ : ℂ) : ℍ) * (μ : ℍ) = 1 := by
    rw [← coeComplex_mul, Complex.conj_mul', hμ]; simp
  have hμν : (μ : ℍ) * ((conj μ : ℂ) : ℍ) = 1 := by rw [coeComplex_comm, hνμ]
  rw [eq_top_iff]
  intro x _
  set c := qcrd J a f x
  set d := c ᵥ* K
  set ν : ℍ := ((conj μ : ℂ) : ℍ)
  set hh : ℍ := (((1 / 2 : ℝ) : ℂ) : ℍ)
  set cp : Fin 2 → ℍ := fun k => hh * c k + hh * (ν * d k)
  set cm : Fin 2 → ℍ := fun k => hh * c k + (-hh) * (ν * d k)
  have hdK : d ᵥ* K = fun k => (μ : ℍ) * ((μ : ℍ) * c k) := hKK c
  have hνd : (fun k => ν * d k) ᵥ* K = fun k => (μ : ℍ) * c k := by
    rw [vecMul_lmul, hdK]; funext k; rw [← mul_assoc, hνμ, one_mul]
  have e1 : ∀ q : ℍ, (μ : ℍ) * (hh * q) = hh * ((μ : ℍ) * q) := fun q => by
    rw [← mul_assoc, coeComplex_comm, mul_assoc]
  have e3 : ∀ q : ℍ, (μ : ℍ) * (ν * q) = q := fun q => by rw [← mul_assoc, hμν, one_mul]
  have hp : fcomb J ![a, f] cp ∈ esp J a f K μ := by
    rw [mem_esp, h.qcrd_fcomb, lin_vecMul, hνd]
    funext k
    simp only [cp, mul_add, e1, e3]
    abel
  have hm : fcomb J ![a, f] cm ∈ esp J a f K (-μ) := by
    rw [mem_esp, h.qcrd_fcomb, lin_vecMul, hνd]
    funext k
    rw [show ((-μ : ℂ) : ℍ) = -(μ : ℍ) by ext <;> simp]
    simp only [cm, mul_add, neg_mul, mul_neg, e1, e3]
    abel
  have hx : x = fcomb J ![a, f] cp + fcomb J ![a, f] cm := by
    rw [← fcomb_add]
    conv_lhs => rw [← h.fcomb_qcrd hV x]
    congr 1; funext k; simp only [cp, cm]
    have h2 : hh * c k + hh * c k = c k := by
      rw [← add_mul, ← coeComplex_add]; norm_num
    rw [neg_mul]
    calc c k = hh * c k + hh * c k := h2.symm
      _ = _ := by abel
  rw [hx]
  exact Submodule.add_mem_sup hp hm

theorem IsQFrame.esp_neg_eq {K : Matrix (Fin 2) (Fin 2) ℍ} (hK : K * Kᴴ = 1) {μ : ℂ}
    (hμ : ‖μ‖ = 1)
    (hKK : ∀ c : Fin 2 → ℍ, c ᵥ* K ᵥ* K = fun k => (μ : ℍ) * ((μ : ℍ) * c k)) :
    esp J a f K (-μ) = (esp J a f K μ)ᗮ := by
  have ho := h.esp_isOrtho hV hK hμ
  refine le_antisymm (Submodule.isOrtho_iff_le.mp ho.symm) ?_
  intro x hx
  have hxt : x ∈ esp J a f K μ ⊔ esp J a f K (-μ) := by rw [h.esp_sup hV hμ hKK]; trivial
  obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.mp hxt
  have hm' : m ∈ (esp J a f K μ)ᗮ := Submodule.isOrtho_iff_le.mp ho.symm hm
  have hp' : p ∈ (esp J a f K μ)ᗮ := by
    have := Submodule.sub_mem _ hx hm'
    simpa using this
  have hp0 : p = 0 := by
    have := Submodule.mem_orthogonal' _ _ |>.mp hp' p hp
    exact inner_self_eq_zero.mp this
  rw [hp0, zero_add]; exact hm

/-- **Splitting gives imprimitivity.** If every `M_g` commutes or anticommutes with `K` and both
eigenspaces are nonzero, then `G` acts imprimitively. -/
theorem IsQFrame.isImprimitive_of_esp {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {K : Matrix (Fin 2) (Fin 2) ℍ} (hK : K * Kᴴ = 1)
    {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hKK : ∀ c : Fin 2 → ℍ, c ᵥ* K ᵥ* K = fun k => (μ : ℍ) * ((μ : ℍ) * c k))
    (hplus : esp J a f K μ ≠ ⊥) (hminus : esp J a f K (-μ) ≠ ⊥)
    (hcomm : ∀ g ∈ G, K * qmat J a f g = qmat J a f g * K ∨
      K * qmat J a f g = -(qmat J a f g * K)) :
    Module.End.IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hneg := h.esp_neg_eq hV hK hμ hKK
  -- `g` maps `esp ν` into `esp ν` or `esp (-ν)`
  have hmaps : ∀ g ∈ G, ∀ ν : ℂ, ∀ x ∈ esp J a f K ν,
      (K * qmat J a f g = qmat J a f g * K → g x ∈ esp J a f K ν) ∧
      (K * qmat J a f g = -(qmat J a f g * K) → g x ∈ esp J a f K (-ν)) := by
    intro g hg ν x hx
    have hc := h.qcrd_map hV (hGJ g hg) x
    refine ⟨fun hKM => ?_, fun hKM => ?_⟩
    · rw [mem_esp, hc, vecMul_vecMul, ← hKM, ← vecMul_vecMul, mem_esp.mp hx, vecMul_lmul]
    · rw [mem_esp, hc, vecMul_vecMul, show qmat J a f g * K = -(K * qmat J a f g) by
        rw [hKM, neg_neg], vecMul_neg, ← vecMul_vecMul, mem_esp.mp hx, vecMul_lmul,
        show ((-ν : ℂ) : ℍ) = -(ν : ℍ) by ext <;> simp]
      funext k; simp
  refine isImprimitive_of_pair (esp J a f K μ) hplus (fun ht => hminus ?_) fun g hg => ?_
  · rw [hneg, ht, Submodule.top_orthogonal_eq_bot]
  rcases hcomm g hg with hKM | hKM
  · left
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.toLinearEquiv _)
    rintro _ ⟨v, hv, rfl⟩
    exact (hmaps g hg μ v hv).1 hKM
  · right
    rw [← hneg]
    have h1 : (esp J a f K μ).map (linMap g) ≤ esp J a f K (-μ) := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hmaps g hg μ v hv).2 hKM
    have h2 : (esp J a f K (-μ)).map (linMap g) ≤ esp J a f K μ := by
      rintro _ ⟨v, hv, rfl⟩
      simpa using (hmaps g hg (-μ) v hv).2 hKM
    have f1 := Submodule.finrank_mono h1
    have f2 := Submodule.finrank_mono h2
    rw [LinearEquiv.finrank_map_eq g.toLinearEquiv] at f1 f2
    exact Submodule.eq_of_le_of_finrank_eq h1
      (by rw [LinearEquiv.finrank_map_eq g.toLinearEquiv]; omega)

theorem IsQFrame.esp_eq_top {K : Matrix (Fin 2) (Fin 2) ℍ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hKK : ∀ c : Fin 2 → ℍ, c ᵥ* K ᵥ* K = fun k => (μ : ℍ) * ((μ : ℍ) * c k))
    (h0 : esp J a f K μ = ⊥) : esp J a f K (-μ) = ⊤ := by
  have := h.esp_sup hV hμ hKK
  rwa [h0, bot_sup_eq] at this

/-- **An invariant axis line gives imprimitivity.** -/
theorem IsQFrame.isImprimitive_of_line {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {y : Fin 5 → ℝ} (hy : dot y y = 1)
    (hinv : ∀ g ∈ G, rho (qmat J a f g) y = y ∨ rho (qmat J a f g) y = -y) :
    Module.End.IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  set X := hatL y
  have hXX : X * X = 1 := by rw [hatL_sq, hy, one_smul]
  have hK : X * Xᴴ = 1 := by rw [hatL_conjTranspose, hXX]
  have hμ : ‖(1 : ℂ)‖ = 1 := by simp
  have hKK : ∀ c : Fin 2 → ℍ, c ᵥ* X ᵥ* X = fun k => ((1 : ℂ) : ℍ) * (((1 : ℂ) : ℍ) * c k) := by
    intro c; rw [vecMul_vecMul, hXX, vecMul_one]; funext k; simp
  -- the two eigenspaces are nonzero
  have hdiag : ∀ s : ℂ, esp J a f X s = ⊤ → (y 0 : ℍ) = s ∧ ((-y 0 : ℝ) : ℍ) = s := by
    intro s hs
    have ha : a ∈ esp J a f X s := hs ▸ Submodule.mem_top
    have hf : f ∈ esp J a f X s := hs ▸ Submodule.mem_top
    rw [mem_esp, h.qcrd_a] at ha
    rw [mem_esp, h.qcrd_f] at hf
    have e1 := congrFun ha 0
    have e2 := congrFun hf 1
    simp [vecMul, dotProduct, Fin.sum_univ_two, X, hatL_apply] at e1 e2
    exact ⟨e1, by simpa using e2⟩
  have hre : ∀ s : ℝ, s ≠ 0 → esp J a f X (s : ℂ) = ⊤ → False := by
    intro s hs ht
    obtain ⟨e1, e2⟩ := hdiag s ht
    have r1 := congrArg (fun q : ℍ => q.re) e1
    have r2 := congrArg (fun q : ℍ => q.re) e2
    simp at r1 r2
    exact hs (by linarith)
  have hμ' : ‖(-1 : ℂ)‖ = 1 := by simp
  have hKK' : ∀ c : Fin 2 → ℍ,
      c ᵥ* X ᵥ* X = fun k => ((-1 : ℂ) : ℍ) * (((-1 : ℂ) : ℍ) * c k) := by
    intro c; rw [hKK]; funext k
    rw [show ((-1 : ℂ) : ℍ) = -1 by ext <;> simp]; simp
  refine h.isImprimitive_of_esp hV hGJ hK hμ hKK (fun h0 => ?_) (fun h0 => ?_) (fun g hg => ?_)
  · exact hre (-1) (by norm_num) (by simpa using h.esp_eq_top hV hμ hKK h0)
  · exact hre 1 (by norm_num) (by simpa using h.esp_eq_top hV hμ' hKK' h0)
  · have hu := h.qmat_mul_conjTranspose hV (hGJ g hg)
    have hr := hatL_rho y hu
    set M := qmat J a f g
    have key : X * M = M * (Mᴴ * X * M) := by
      rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    rcases hinv g hg with e | e
    · left; rw [key, ← hr, e]
    · right; rw [key, ← hr, e, _root_.map_neg, mul_neg]

/-- **An invariant axis plane gives imprimitivity.** -/
theorem IsQFrame.isImprimitive_of_plane {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {y₁ y₂ : Fin 5 → ℝ} (h11 : dot y₁ y₁ = 1)
    (h22 : dot y₂ y₂ = 1) (h12 : dot y₁ y₂ = 0)
    (hinv : ∀ g ∈ G, ∃ α β γ δ : ℝ, rho (qmat J a f g) y₁ = α • y₁ + β • y₂ ∧
      rho (qmat J a f g) y₂ = γ • y₁ + δ • y₂) :
    Module.End.IsImprimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  set P := hatL y₁
  set Q := hatL y₂
  set K := P * Q
  have hPP : P * P = 1 := by rw [hatL_sq, h11, one_smul]
  have hQQ : Q * Q = 1 := by rw [hatL_sq, h22, one_smul]
  have hQP : Q * P = -(P * Q) := hatL_anticomm h12
  have hK : K * Kᴴ = 1 := by
    rw [conjTranspose_mul, hatL_conjTranspose, hatL_conjTranspose]
    calc P * Q * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
      _ = 1 := by rw [hQQ, mul_one, hPP]
  have hKK1 : K * K = -1 := by
    calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = -1 := by rw [hQP, mul_neg, neg_mul, ← mul_assoc, hPP, one_mul, hQQ]
  have hI : ((Complex.I : ℂ) : ℍ) * ((Complex.I : ℂ) : ℍ) = -1 := by
    rw [← coeComplex_mul, Complex.I_mul_I]; ext <;> simp
  have hμ : ‖Complex.I‖ = 1 := by simp
  have hKK : ∀ c : Fin 2 → ℍ,
      c ᵥ* K ᵥ* K = fun k => ((Complex.I : ℂ) : ℍ) * (((Complex.I : ℂ) : ℍ) * c k) := by
    intro c; rw [vecMul_vecMul, hKK1]; funext k
    rw [← mul_assoc, hI]; simp [vecMul_neg]
  -- `J` exchanges the two eigenspaces
  have hswap : ∀ ν : ℂ, ∀ x ∈ esp J a f K ν, J x ∈ esp J a f K (conj ν) := by
    intro ν x hx
    rw [mem_esp, qcrd_J, vecMul_lmul, mem_esp.mp hx]
    funext k; rw [← mul_assoc, ← mul_assoc, qj_mul_coe]
  have ha0 : a ≠ 0 := fun h0 => by simpa [h0] using h.norm_a
  have hbot : ∀ ν : ℂ, esp J a f K ν = ⊤ → esp J a f K (conj ν) ≠ ⊥ := by
    intro ν ht h0
    have := hswap ν a (ht ▸ Submodule.mem_top)
    rw [h0, Submodule.mem_bot] at this
    exact ha0 (by simpa using congrArg J this)
  have hμ' : ‖-Complex.I‖ = 1 := by simp
  have hKK' : ∀ c : Fin 2 → ℍ,
      c ᵥ* K ᵥ* K = fun k => ((-Complex.I : ℂ) : ℍ) * (((-Complex.I : ℂ) : ℍ) * c k) := by
    intro c; rw [hKK]; funext k
    rw [show ((-Complex.I : ℂ) : ℍ) = -((Complex.I : ℂ) : ℍ) by ext <;> simp]; simp
  refine h.isImprimitive_of_esp hV hGJ hK hμ hKK (fun h0 => ?_) (fun h0 => ?_) (fun g hg => ?_)
  · exact hbot (-Complex.I) (h.esp_eq_top hV hμ hKK h0) (by simpa using h0)
  · exact hbot Complex.I (by simpa using h.esp_eq_top hV hμ' hKK' h0) (by simpa using h0)
  · have hu := h.qmat_mul_conjTranspose hV (hGJ g hg)
    set M := qmat J a f g
    obtain ⟨α, β, γ, δ, e1, e2⟩ := hinv g hg
    -- orthogonality of `ρ(M)`
    have d11 := h.dot_rho hV (hGJ g hg) y₁ y₁
    have d22 := h.dot_rho hV (hGJ g hg) y₂ y₂
    have d12 := h.dot_rho hV (hGJ g hg) y₁ y₂
    rw [e1, dot_comb] at d11
    rw [e2, dot_comb] at d22
    rw [e1, e2, dot_comb] at d12
    rw [h11, h22, h12] at d11 d22 d12
    have hc : α * γ + β * δ = 0 := by linarith
    have hd : (α * δ - β * γ) ^ 2 = 1 := by nlinarith
    have hconj : Mᴴ * K * M = (α * δ - β * γ) • K := by
      have : Mᴴ * K * M = (Mᴴ * P * M) * (Mᴴ * Q * M) := by
        simp only [K, mul_assoc]; rw [← mul_assoc M Mᴴ, hu, one_mul]
      rw [this, ← hatL_rho y₁ hu, ← hatL_rho y₂ hu, e1, e2, _root_.map_add, _root_.map_add,
        _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm]
      change (α * γ) • (P * P) + (α * δ) • (P * Q) + ((β * γ) • (Q * P) + (β * δ) • (Q * Q)) = _
      rw [hPP, hQQ, hQP, smul_neg]
      have : (α * γ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) + (β * δ) • 1 = 0 := by
        rw [← add_smul, hc, zero_smul]
      calc (α * γ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) + (α * δ) • (P * Q) +
            (-((β * γ) • (P * Q)) + (β * δ) • 1)
          = ((α * γ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) + (β * δ) • 1) +
            ((α * δ) • (P * Q) - (β * γ) • (P * Q)) := by abel
        _ = _ := by rw [this, zero_add, ← sub_smul]
    have key : K * M = M * (Mᴴ * K * M) := by
      rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    have hf : (α * δ - β * γ - 1) * (α * δ - β * γ + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hf with e | e
    · left; rw [key, hconj, show α * δ - β * γ = 1 by linarith, one_smul]
    · right; rw [key, hconj, show α * δ - β * γ = -1 by linarith, neg_one_smul, mul_neg]

/-! ### Invariant subspaces of `ℝ⁵` -/

/-- **The action of `G` on `ℝ⁵` is irreducible.** A subspace of `ℝ⁵` invariant under all
`ρ(M_g)` is `0` or `ℝ⁵`. -/
theorem IsQFrame.eq_bot_or_eq_top {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
    (hprim : Module.End.IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (U : Submodule ℝ (Fin 5 → ℝ))
    (hU : ∀ g ∈ G, ∀ y ∈ U, rho (qmat J a f g) y ∈ U) : U = ⊥ ∨ U = ⊤ := by
  -- the action on `E5`
  set R : (V ≃ₗᵢ[ℂ] V) → (E5 →ₗ[ℝ] E5) := fun g =>
    toR5.symm.toLinearMap ∘ₗ rho (qmat J a f g) ∘ₗ toR5.toLinearMap with hR
  have hRapp : ∀ g x, toR5 (R g x) = rho (qmat J a f g) (toR5 x) := fun g x => by simp [hR]
  have hRinner : ∀ g ∈ G, ∀ x y, ⟪R g x, R g y⟫_ℝ = ⟪x, y⟫_ℝ := fun g hg x y => by
    rw [inner_eq_dot, inner_eq_dot, hRapp, hRapp, h.dot_rho hV (hGJ g hg)]
  have hRinj : ∀ g ∈ G, Function.Injective (R g) := fun g hg => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hRinner g hg x x
    rw [hx, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  -- small invariant subspaces are impossible
  have hsmall : ∀ W : Submodule ℝ E5, (∀ g ∈ G, ∀ x ∈ W, R g x ∈ W) →
      finrank ℝ W = 1 ∨ finrank ℝ W = 2 → False := by
    intro W hW hd
    rcases hd with hd | hd
    · set b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
      have hb : ⟪(b 0 : E5), (b 0 : E5)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, b.orthonormal.1 0]; norm_num
      set y := toR5 (b 0 : E5)
      have hy : dot y y = 1 := by rw [← inner_eq_dot, hb]
      refine hprim (h.isImprimitive_of_line hV hGJ hy fun g hg => ?_)
      have e := eq_sum_of_mem b (hW g hg _ (b 0).2)
      rw [Fin.sum_univ_one] at e
      set t := ⟪(b 0 : E5), R g (b 0 : E5)⟫_ℝ
      have ht : t ^ 2 = 1 := by
        have := hRinner g hg (b 0 : E5) (b 0 : E5)
        rw [e, inner_smul_left, inner_smul_right, hb] at this
        simpa [sq] using this
      have hy' : rho (qmat J a f g) y = t • y := by
        rw [← hRapp, e, _root_.map_smul]
      have hf : (t - 1) * (t + 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp hf with e1 | e1
      · left; rw [hy', show t = 1 by linarith, one_smul]
      · right; rw [hy', show t = -1 by linarith, neg_one_smul]
    · set b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
      have hb : ∀ i, ⟪(b i : E5), (b i : E5)⟫_ℝ = 1 := fun i => by
        rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, b.orthonormal.1 i]; norm_num
      have hb01 : ⟪(b 0 : E5), (b 1 : E5)⟫_ℝ = 0 := by
        rw [← Submodule.coe_inner]; exact b.orthonormal.2 (by decide)
      refine hprim (h.isImprimitive_of_plane hV hGJ (y₁ := toR5 (b 0 : E5))
        (y₂ := toR5 (b 1 : E5)) (by rw [← inner_eq_dot, hb]) (by rw [← inner_eq_dot, hb])
        (by rw [← inner_eq_dot, hb01]) fun g hg => ?_)
      have e0 := eq_sum_of_mem b (hW g hg _ (b 0).2)
      have e1 := eq_sum_of_mem b (hW g hg _ (b 1).2)
      rw [Fin.sum_univ_two] at e0 e1
      refine ⟨⟪(b 0 : E5), R g (b 0 : E5)⟫_ℝ, ⟪(b 1 : E5), R g (b 0 : E5)⟫_ℝ,
        ⟪(b 0 : E5), R g (b 1 : E5)⟫_ℝ, ⟪(b 1 : E5), R g (b 1 : E5)⟫_ℝ, ?_, ?_⟩
      · rw [← hRapp]; conv_lhs => rw [e0]
        rw [_root_.map_add, _root_.map_smul, _root_.map_smul]
      · rw [← hRapp]; conv_lhs => rw [e1]
        rw [_root_.map_add, _root_.map_smul, _root_.map_smul]
  -- the subspace of `E5`
  set W : Submodule ℝ E5 := U.map toR5.symm.toLinearMap
  have hmemW : ∀ x, x ∈ W ↔ toR5 x ∈ U := fun x => by
    simp [W]
  have hWinv : ∀ g ∈ G, ∀ x ∈ W, R g x ∈ W := fun g hg x hx => by
    rw [hmemW, hRapp]; exact hU g hg _ ((hmemW x).mp hx)
  have hWU : finrank ℝ W = finrank ℝ U := LinearEquiv.finrank_map_eq toR5.symm U
  have h5 : finrank ℝ E5 = 5 := finrank_euclideanSpace_fin
  by_contra hne
  push Not at hne
  have hpos : 0 < finrank ℝ U := Nat.pos_of_ne_zero fun h0 => hne.1 (Submodule.finrank_eq_zero.mp h0)
  have hlt : finrank ℝ U < 5 := by
    have := Submodule.finrank_lt hne.2
    simpa using this
  by_cases hsm : finrank ℝ W ≤ 2
  · exact hsmall W hWinv (by omega)
  · -- the orthogonal complement
    have hperp : finrank ℝ W + finrank ℝ Wᗮ = 5 := by
      rw [Submodule.finrank_add_finrank_orthogonal, h5]
    refine hsmall Wᗮ (fun g hg x hx => ?_) (by omega)
    have hmap : W.map (R g) = W := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩; exact hWinv g hg w hw
      · exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (hRinj g hg) W).symm
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hmap] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    rw [hRinner g hg]
    exact Submodule.inner_right_of_mem_orthogonal hw' hx

end OrderThree

end SymplecticReflectionGroup
