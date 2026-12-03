module

public import Common.TensorCategory.FusionRing
public import Common.LinearAlgebra.Perron
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Frobenius–Perron dimensions of fusion rings

Let `A` be a fusion ring with basis `b i`, `i ∈ I`, unit `b e` and structure constants `N i j l`.
Following [EGNO, Section 3.3], the Frobenius–Perron dimension `FPdim(b i)` is the largest
nonnegative eigenvalue of the matrix `N_i = (N i j l)_{l,j}` of left multiplication by `b i`.

We first construct `FPdim` as a character, as in the proof of [EGNO, Proposition 3.3.6]. The
matrix of right multiplication by `∑ i, b i` has strictly positive entries and, for a fusion ring,
is symmetric. Its Perron vector `v` is unique up to scaling and commutes with left multiplications,
so `N_i v = FPdim(b i) v`. We then show that `FPdim(b i)` is the largest eigenvalue of `N_i`:
it is an eigenvalue, and every complex eigenvalue has absolute value at most `FPdim(b i)`.

## Main results

* `MultifusionRing.fpdim`: the Frobenius–Perron dimensions of the basis elements.
* `MultifusionRing.fpdimHom`: `FPdim` is a ring homomorphism `A → ℝ` [EGNO, Proposition 3.3.6(1)].
* `MultifusionRing.eq_fpdimHom`: it is the unique ring homomorphism which is nonnegative on the
  basis [EGNO, Proposition 3.3.6(3)].
* `MultifusionRing.fpdim_dual`: `FPdim(b i*) = FPdim(b i)` [EGNO, Proposition 3.3.9].
* `MultifusionRing.one_le_fpdim`: `FPdim(b i) ≥ 1` [EGNO, Proposition 3.3.4(2)].
* `MultifusionRing.isIntegral_fpdim`: `FPdim(b i)` is an algebraic integer
  [EGNO, Proposition 3.3.4(1)].
* `MultifusionRing.exists_pos_eigenvector_leftMat`, `MultifusionRing.norm_le_fpdim`:
  `FPdim(b i)` is an eigenvalue of `N_i` with a positive eigenvector, and it bounds the absolute
  values of all eigenvalues of `N_i`. So it is the number of [EGNO, Definition 3.3.3].
* `MultifusionRing.sum_N_fpdim`: the element `∑ j, FPdim(b j) b j` is a regular element
  [EGNO, Proposition 3.3.11].
* `MultifusionRing.N_self_dual_of_fpdim_eq_one`: if `FPdim(b i) = 1`, then `b i b i* = 1`
  [EGNO, Corollary 3.3.10].

## Comparison with the literature

* EGNO define `FPdim` for transitive unital `ℤ₊`-rings. We only treat fusion rings.
* EGNO prove `FPdim(b i) ≥ 1` with the norm of the algebraic integer `FPdim(b i)`. We use
  `FPdim(b i)² = FPdim(b i b i*) ≥ FPdim(1) = 1` instead.
* EGNO deduce the existence of the Perron vector from the Brouwer fixed point theorem. We use that
  the relevant matrix is symmetric, see `Common.LinearAlgebra.Perron`.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open Finset Matrix

namespace TensorCategory

namespace MultifusionRing

variable {I : Type*} [Fintype I] [DecidableEq I] (R : MultifusionRing I)

/-! ### Fusion rings -/

section Unital

variable {R} {e : I} (he : ∀ i, R.unit i = if i = e then 1 else 0)
include he

theorem N_one_left (j l : I) : R.N e j l = if j = l then 1 else 0 := by
  rw [← R.unit_mul j l]
  simp [he]

theorem N_one_right (j l : I) : R.N j e l = if j = l then 1 else 0 := by
  rw [← R.mul_unit j l]
  simp [he]

theorem N_eq_one (i j : I) : R.N i j e = if i = R.dual j then 1 else 0 := by
  rw [← R.tau i j]
  have : ({l | R.unit l ≠ 0} : Finset I) = {e} := by
    ext l
    simp [he]
  rw [this, sum_singleton]

theorem dual_one : R.dual e = e := by
  have h := R.unit_dual e
  rw [he, he] at h
  simpa using h

theorem N_dual_self (i : I) : R.N (R.dual i) i e = 1 := by
  rw [N_eq_one he]
  simp

theorem N_self_dual (i : I) : R.N i (R.dual i) e = 1 := by
  rw [N_eq_one he, R.dual_dual]
  simp

/-- The product of two basis elements of a fusion ring is nonzero. -/
theorem exists_N_pos (i j : I) : ∃ m, 0 < R.N i j m := by
  by_contra h
  push Not at h
  have h1 := R.assoc (R.dual i) i j j
  have h2 : ∑ m, R.N i j m * R.N (R.dual i) m j = 0 := by simp [Nat.le_zero.mp (h _)]
  rw [h2] at h1
  have h3 : R.N (R.dual i) i e * R.N e j j ≤ ∑ m, R.N (R.dual i) i m * R.N m j j :=
    single_le_sum (f := fun m => R.N (R.dual i) i m * R.N m j j) (fun _ _ => Nat.zero_le _)
      (mem_univ e)
  rw [N_dual_self he, N_one_left he, h1] at h3
  simp at h3

end Unital

/-- Frobenius reciprocity for the structure constants: `N i j l = N i* l j`. -/
theorem N_frob (i j l : I) : R.N i j l = R.N (R.dual i) l j := by
  rw [← R.N_dual i j l, R.N_cyclic, R.dual_dual]

/-! ### The matrices of multiplication -/

/-- The matrix of left multiplication by `b x`. -/
def leftMat (x : I) : Matrix I I ℝ := Matrix.of fun l j => (R.N x j l : ℝ)

@[simp]
theorem leftMat_apply (x l j : I) : R.leftMat x l j = R.N x j l := rfl

/-- The matrix of right multiplication by `∑ x, b x`. -/
def rightMat : Matrix I I ℝ := Matrix.of fun l j => ∑ x, (R.N j x l : ℝ)

@[simp]
theorem rightMat_apply (l j : I) : R.rightMat l j = ∑ x, (R.N j x l : ℝ) := rfl

theorem rightMat_isSymm : R.rightMat.IsSymm := by
  ext l j
  simp only [transpose_apply, rightMat_apply]
  have h : ∑ x, R.N l x j = ∑ x, R.N j x l := by
    calc ∑ x, R.N l x j = ∑ x, R.N (R.dual l) j x := by simp_rw [R.N_frob l _ j]
      _ = ∑ x, R.N (R.dual j) l (R.dual x) := by
          simp_rw [← R.N_dual (R.dual j) l, R.dual_dual]
      _ = ∑ x, R.N (R.dual j) l x := Fintype.sum_equiv R.dualEquiv _ _ fun _ => rfl
      _ = ∑ x, R.N j x l := by simp_rw [R.N_frob j _ l]
  exact_mod_cast h

theorem leftMat_mul_rightMat (x : I) : R.leftMat x * R.rightMat = R.rightMat * R.leftMat x := by
  refine Matrix.ext fun l j => ?_
  simp only [Matrix.mul_apply, leftMat_apply, rightMat_apply]
  have h (w : I) : ∑ m, (R.N x m l : ℝ) * R.N j w m = ∑ m, (R.N x j m : ℝ) * R.N m w l := by
    have := R.assoc x j w l
    simp_rw [mul_comm (R.N j w _)] at this
    exact_mod_cast this.symm
  calc ∑ m, (R.N x m l : ℝ) * ∑ w, (R.N j w m : ℝ)
      = ∑ w, ∑ m, (R.N x m l : ℝ) * R.N j w m := by simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ w, ∑ m, (R.N x j m : ℝ) * R.N m w l := sum_congr rfl fun w _ => h w
    _ = ∑ m, (∑ w, (R.N m w l : ℝ)) * R.N x j m := by
        simp_rw [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem leftMat_mul (x y : I) :
    R.leftMat x * R.leftMat y = ∑ m, (R.N x y m : ℝ) • R.leftMat m := by
  refine Matrix.ext fun l j => ?_
  simp only [Matrix.mul_apply, leftMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have := R.assoc x y j l
  simp_rw [mul_comm (R.N y j _)] at this
  exact_mod_cast this.symm

theorem leftMat_one {e : I} (he : ∀ i, R.unit i = if i = e then 1 else 0) : R.leftMat e = 1 := by
  refine Matrix.ext fun l j => ?_
  rw [Matrix.one_apply, leftMat_apply, N_one_left he]
  simp [eq_comm]

/-! ### Characters -/

/-- A function on the basis which extends to a ring homomorphism `A → ℝ`. -/
def IsCharacter (d : I → ℝ) : Prop :=
  ∑ i, (R.unit i : ℝ) * d i = 1 ∧ ∀ i j, ∑ m, (R.N i j m : ℝ) * d m = d i * d j

variable {R}

/-- A character which is nonnegative on the basis is an eigenvector of `rightMat`. -/
theorem rightMat_mulVec {d : I → ℝ} (hd : R.IsCharacter d) :
    R.rightMat *ᵥ d = (∑ x, d x) • d := by
  ext l
  rw [← R.rightMat_isSymm.eq]
  simp only [mulVec, dotProduct, transpose_apply, rightMat_apply, sum_mul, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_comm]
  simp_rw [hd.2]
  exact sum_congr rfl fun _ _ => by ring

section Fusion

variable (hU : R.IsUnital)
include hU

theorem exists_character : ∃ d : I → ℝ, R.IsCharacter d ∧ ∀ i, 0 ≤ d i := by
  obtain ⟨e, he⟩ := hU
  have : Nonempty I := ⟨e⟩
  have hpos (l j : I) : 0 < R.rightMat l j := by
    obtain ⟨x, hx⟩ := exists_N_pos he (R.dual j) l
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => (R.N j x l : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ x))
    rw [R.N_frob]
    exact_mod_cast hx
  obtain ⟨r, v, -, hv, hMv⟩ := exists_pos_eigenvector_of_isSymm _ R.rightMat_isSymm hpos
  -- Left multiplication preserves the Perron eigenspace.
  have hL (x : I) : ∃ c : ℝ, R.leftMat x *ᵥ v = c • v := by
    refine eq_smul_of_mulVec_eq _ hpos hv hMv ?_
    rw [mulVec_mulVec, ← R.leftMat_mul_rightMat, ← mulVec_mulVec, hMv, mulVec_smul]
  choose c hc using hL
  have hv0 : v e ≠ 0 := (hv e).ne'
  refine ⟨c, ⟨?_, fun x y => ?_⟩, fun x => ?_⟩
  · have h := hc e
    rw [R.leftMat_one he, one_mulVec] at h
    have h1 : c e = 1 := by
      have := congrFun h e
      simp only [Pi.smul_apply, smul_eq_mul] at this
      field_simp at this
      linarith
    simp [he, h1]
  · have h : (R.leftMat x * R.leftMat y) *ᵥ v = (c x * c y) • v := by
      rw [← mulVec_mulVec, hc, mulVec_smul, hc, smul_smul, mul_comm]
    rw [R.leftMat_mul, sum_mulVec] at h
    simp_rw [smul_mulVec, hc, smul_smul, ← sum_smul] at h
    have := congrFun h e
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hv0 this
  · have h := congrFun (hc x) e
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, leftMat_apply] at h
    have hs : 0 ≤ ∑ j, (R.N x j e : ℝ) * v j :=
      sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le
    rw [h] at hs
    exact nonneg_of_mul_nonneg_left hs (hv e)

/-- A character which is nonnegative on the basis is unique. -/
theorem character_unique {d d' : I → ℝ} (hd : R.IsCharacter d) (hd0 : ∀ i, 0 ≤ d i)
    (hd' : R.IsCharacter d') (hd0' : ∀ i, 0 ≤ d' i) : d = d' := by
  obtain ⟨e, he⟩ := hU
  have : Nonempty I := ⟨e⟩
  have hpos (l j : I) : 0 < R.rightMat l j := by
    obtain ⟨x, hx⟩ := exists_N_pos he (R.dual j) l
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => (R.N j x l : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ x))
    rw [R.N_frob]
    exact_mod_cast hx
  obtain ⟨r, v, -, hv, hMv⟩ := exists_pos_eigenvector_of_isSymm _ R.rightMat_isSymm hpos
  have hunit (f : I → ℝ) (hf : R.IsCharacter f) : f e = 1 := by
    have := hf.1
    simpa [he] using this
  have hprop (f : I → ℝ) (hf : R.IsCharacter f) (hf0 : ∀ i, 0 ≤ f i) : ∃ t : ℝ, f = t • v := by
    have hf1 : f ≠ 0 := fun h => by simpa [h] using hunit f hf
    have hs := eigenvalue_eq_of_nonneg _ R.rightMat_isSymm hv hMv hf0 hf1 (rightMat_mulVec hf)
    refine eq_smul_of_mulVec_eq _ hpos hv hMv ?_
    rw [rightMat_mulVec hf, hs]
  obtain ⟨t, rfl⟩ := hprop d hd hd0
  obtain ⟨t', rfl⟩ := hprop d' hd' hd0'
  have h1 := hunit _ hd
  have h2 := hunit _ hd'
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  have : t = t' := mul_right_cancel₀ (hv e).ne' (h1.trans h2.symm)
  rw [this]

/-- The Frobenius–Perron dimensions of the basis elements of a fusion ring. -/
def fpdim : I → ℝ := (exists_character hU).choose

theorem isCharacter_fpdim : R.IsCharacter (fpdim hU) := (exists_character hU).choose_spec.1

theorem fpdim_nonneg (i : I) : 0 ≤ fpdim hU i := (exists_character hU).choose_spec.2 i

theorem fpdim_mul (i j : I) : ∑ m, (R.N i j m : ℝ) * fpdim hU m = fpdim hU i * fpdim hU j :=
  (isCharacter_fpdim hU).2 i j

/-- `FPdim` is the unique character which is nonnegative on the basis. -/
theorem eq_fpdim {d : I → ℝ} (hd : R.IsCharacter d) (hd0 : ∀ i, 0 ≤ d i) : d = fpdim hU :=
  character_unique hU hd hd0 (isCharacter_fpdim hU) (fpdim_nonneg hU)

theorem fpdim_one {e : I} (he : ∀ i, R.unit i = if i = e then 1 else 0) : fpdim hU e = 1 := by
  have := (isCharacter_fpdim hU).1
  simpa [he] using this

/-- `FPdim(b i*) = FPdim(b i)` [EGNO, Proposition 3.3.9]. -/
theorem fpdim_dual (i : I) : fpdim hU (R.dual i) = fpdim hU i := by
  have hd : R.IsCharacter (fun i => fpdim hU (R.dual i)) := by
    refine ⟨?_, fun i j => ?_⟩
    · rw [← (isCharacter_fpdim hU).1]
      calc ∑ i, (R.unit i : ℝ) * fpdim hU (R.dual i)
          = ∑ i, (R.unit (R.dual i) : ℝ) * fpdim hU (R.dual i) := by simp_rw [R.unit_dual]
        _ = ∑ i, (R.unit i : ℝ) * fpdim hU i :=
            Fintype.sum_equiv R.dualEquiv _ (fun i => (R.unit i : ℝ) * fpdim hU i) fun _ => rfl
    · calc ∑ m, (R.N i j m : ℝ) * fpdim hU (R.dual m)
          = ∑ m, (R.N (R.dual j) (R.dual i) (R.dual m) : ℝ) * fpdim hU (R.dual m) := by
            simp_rw [R.N_dual]
        _ = ∑ m, (R.N (R.dual j) (R.dual i) m : ℝ) * fpdim hU m :=
            Fintype.sum_equiv R.dualEquiv _ (fun m => (R.N (R.dual j) (R.dual i) m : ℝ) *
              fpdim hU m) fun _ => rfl
        _ = fpdim hU (R.dual i) * fpdim hU (R.dual j) := by rw [fpdim_mul, mul_comm]
  exact congrFun (eq_fpdim hU hd fun i => fpdim_nonneg hU _) i

/-- `FPdim(b i) ≥ 1` [EGNO, Proposition 3.3.4(2)]. -/
theorem one_le_fpdim (i : I) : 1 ≤ fpdim hU i := by
  obtain ⟨e, he⟩ := id hU
  have h : 1 ≤ fpdim hU i * fpdim hU (R.dual i) := by
    rw [← fpdim_mul]
    calc (1 : ℝ) = (R.N i (R.dual i) e : ℝ) * fpdim hU e := by
          rw [N_self_dual he, fpdim_one hU he]; simp
      _ ≤ _ := single_le_sum (f := fun m => (R.N i (R.dual i) m : ℝ) * fpdim hU m)
          (fun m _ => mul_nonneg (Nat.cast_nonneg _) (fpdim_nonneg hU m)) (mem_univ e)
  rw [fpdim_dual] at h
  nlinarith [fpdim_nonneg hU i]

theorem fpdim_pos (i : I) : 0 < fpdim hU i := lt_of_lt_of_le one_pos (one_le_fpdim hU i)

/-- The element `∑ j, FPdim(b j) b j` is a regular element: `b i` acts on it by `FPdim(b i)`
[EGNO, Proposition 3.3.11]. -/
theorem sum_N_fpdim (i l : I) :
    ∑ j, (R.N i j l : ℝ) * fpdim hU j = fpdim hU i * fpdim hU l := by
  simp_rw [R.N_frob i _ l]
  rw [fpdim_mul, fpdim_dual]

/-- If `FPdim(b i) = 1`, then `b i b i* = 1` [EGNO, Corollary 3.3.10]. -/
theorem N_self_dual_of_fpdim_eq_one {e : I} (he : ∀ i, R.unit i = if i = e then 1 else 0)
    {i : I} (hi : fpdim hU i = 1) (m : I) : R.N i (R.dual i) m = if m = e then 1 else 0 := by
  have h := fpdim_mul hU i (R.dual i)
  rw [fpdim_dual, hi, one_mul] at h
  rw [← Finset.add_sum_erase _ _ (mem_univ e), N_self_dual he, fpdim_one hU he] at h
  have h0 : ∑ x ∈ univ.erase e, (R.N i (R.dual i) x : ℝ) * fpdim hU x = 0 := by
    push_cast at h
    linarith
  rw [sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (fpdim_nonneg hU x)]
    at h0
  split_ifs with hm
  · rw [hm, N_self_dual he]
  · have := h0 m (mem_erase.mpr ⟨hm, mem_univ m⟩)
    rcases mul_eq_zero.mp this with h | h
    · exact_mod_cast h
    · exact absurd h (fpdim_pos hU m).ne'

/-! ### `FPdim` as a ring homomorphism -/

/-- `FPdim` as a ring homomorphism `A → ℝ` [EGNO, Proposition 3.3.6(1)]. -/
def fpdimHom : R.Elem →+* ℝ where
  toFun a := ∑ i, (R.coeff a i : ℝ) * fpdim hU i
  map_one' := by
    simp only [coeff_one, Int.cast_natCast]
    exact (isCharacter_fpdim hU).1
  map_mul' a b := by
    simp only [coeff_mul]
    push_cast
    calc ∑ l, (∑ i, ∑ j, (R.coeff a i : ℝ) * R.coeff b j * R.N i j l) * fpdim hU l
        = ∑ i, ∑ j, (R.coeff a i : ℝ) * R.coeff b j * ∑ l, (R.N i j l : ℝ) * fpdim hU l := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp_rw [fpdim_mul, sum_mul, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  map_zero' := by simp
  map_add' a b := by simp [add_mul, sum_add_distrib]

theorem fpdimHom_apply (a : R.Elem) : fpdimHom hU a = ∑ i, (R.coeff a i : ℝ) * fpdim hU i := rfl

theorem fpdimHom_basis (i : I) : fpdimHom hU (R.basis i) = fpdim hU i := by
  simp [fpdimHom_apply, coeff_basis]

/-- `FPdim` is the unique ring homomorphism `A → ℝ` which is nonnegative on the basis
[EGNO, Proposition 3.3.6(3)]. -/
theorem eq_fpdimHom (φ : R.Elem →+* ℝ) (hφ : ∀ i, 0 ≤ φ (R.basis i)) : φ = fpdimHom hU := by
  have hd : R.IsCharacter fun i => φ (R.basis i) := by
    refine ⟨?_, fun i j => ?_⟩
    · have h := congrArg φ R.one_eq_sum_basis
      rw [map_one, map_sum] at h
      simpa using h.symm
    · rw [← map_mul, R.basis_mul_basis, map_sum]
      simp
  have h := eq_fpdim hU hd hφ
  refine RingHom.ext fun a => ?_
  conv_lhs => rw [R.eq_sum_basis a]
  rw [map_sum, fpdimHom_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ← congrFun h i]

/-! ### `FPdim` as the largest eigenvalue -/

/-- `FPdim(b x)` is an eigenvalue of the matrix of left multiplication by `b x`, with an
eigenvector with strictly positive entries. -/
theorem exists_pos_eigenvector_leftMat (x : I) :
    ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ R.leftMat x *ᵥ v = fpdim hU x • v := by
  refine ⟨fpdim hU, fpdim_pos hU, ?_⟩
  ext l
  simp only [mulVec, dotProduct, leftMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_N_fpdim]

/-- Every complex eigenvalue of the matrix of left multiplication by `b x` has absolute value at
most `FPdim(b x)`. -/
theorem norm_le_fpdim (x : I) {μ : ℂ} {w : I → ℂ} (hw : w ≠ 0)
    (h : (R.leftMat x).map (fun a : ℝ => (a : ℂ)) *ᵥ w = μ • w) : ‖μ‖ ≤ fpdim hU x := by
  set d := fpdim hU
  -- The entrywise estimate `|μ| |w| ≤ N_x |w|`.
  have hrow (l : I) : ‖μ‖ * ‖w l‖ ≤ ∑ j, (R.N x j l : ℝ) * ‖w j‖ := by
    have hl := congrFun h l
    simp only [mulVec, dotProduct, map_apply, leftMat_apply, Pi.smul_apply, smul_eq_mul] at hl
    rw [← norm_mul, ← hl]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_natCast]
  -- Pair with the positive left eigenvector `d`.
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw (funext hc)
  set S := ∑ j, d j * ‖w j‖
  have hS : 0 < S := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => d j * ‖w j‖)
      (fun j _ => mul_nonneg (fpdim_nonneg hU j) (norm_nonneg _)) (mem_univ k))
    exact mul_pos (fpdim_pos hU k) (norm_pos_iff.mpr hk)
  have key : ‖μ‖ * S ≤ d x * S := by
    calc ‖μ‖ * S = ∑ l, d l * (‖μ‖ * ‖w l‖) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ l, d l * ∑ j, (R.N x j l : ℝ) * ‖w j‖ :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow l) (fpdim_nonneg hU l)
      _ = ∑ j, ‖w j‖ * ∑ l, (R.N x j l : ℝ) * d l := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = d x * S := by
          have hd (j : I) : ∑ l, (R.N x j l : ℝ) * d l = d x * d j := fpdim_mul hU x j
          simp_rw [hd, S, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
  exact le_of_mul_le_mul_right key hS

/-- `FPdim(b x)` is an algebraic integer [EGNO, Proposition 3.3.4(1)]. -/
theorem isIntegral_fpdim (x : I) : IsIntegral ℤ (fpdim hU x) := by
  set d := fpdim hU x
  let A : Matrix I I ℤ := Matrix.of fun l j => (R.N x j l : ℤ)
  have hB : A.map (Int.castRingHom ℝ) = R.leftMat x := by
    refine Matrix.ext fun l j => ?_
    simp [A]
  obtain ⟨v, hv, hBv⟩ := exists_pos_eigenvector_leftMat hU x
  have hv0 : v ≠ 0 := fun h => by simpa [h] using hv x
  -- Evaluating a polynomial in the matrix on the eigenvector `v`.
  have hev : Module.End.HasEigenvector (Matrix.toLin' (R.leftMat x)) d v :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply, hBv]), hv0⟩
  have heval (q : Polynomial ℝ) : (Polynomial.aeval (R.leftMat x) q) *ᵥ v = q.eval d • v := by
    have key : Polynomial.aeval (Matrix.toLin' (R.leftMat x)) q =
        Matrix.toLin' (Polynomial.aeval (R.leftMat x) q) :=
      Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := I)).toAlgHom _ q
    calc Polynomial.aeval (R.leftMat x) q *ᵥ v
        = Matrix.toLin' (Polynomial.aeval (R.leftMat x) q) v := (Matrix.toLin'_apply _ _).symm
      _ = Polynomial.aeval (Matrix.toLin' (R.leftMat x)) q v := by rw [key]
      _ = q.eval d • v := Module.End.aeval_apply_of_hasEigenvector hev
  have h0 := heval (R.leftMat x).charpoly
  rw [Matrix.aeval_self_charpoly, zero_mulVec] at h0
  have hroot : (R.leftMat x).charpoly.eval d = 0 := by
    by_contra hne
    exact hv0 (by simpa [hne] using h0.symm)
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  have h : (A.charpoly.map (Int.castRingHom ℝ)).eval d = 0 := by
    rw [← Matrix.charpoly_map, hB]
    exact hroot
  rw [Polynomial.eval_map] at h
  simpa [algebraMap_int_eq] using h

end Fusion

end MultifusionRing

end TensorCategory
