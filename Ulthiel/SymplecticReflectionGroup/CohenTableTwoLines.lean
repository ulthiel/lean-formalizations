module

public import Ulthiel.SymplecticReflectionGroup.CohenTableTwoO3

/-!
# The number of root lines in Cohen's Table II

The column "lines" of [Coh80, Table II] counts the lines `xℍ` spanned by the listed vectors `x`.
A line `xℍ` is determined by the matrix `(xᵢ x̄ⱼ)/|x|²` of the orthogonal projection onto it, and
in rank two by the normalized axis of `x̄`; so the number of lines is the number of axes.
-/
@[expose] public section

open Module Equiv Quaternion Matrix

namespace SymplecticReflectionGroup

variable {n : ℕ}

/-- The quaternionic line `xℍ`. -/
def qline (x : Fin n → ℍ) : Set (Fin n → ℍ) := Set.range fun t : ℍ => fun i => x i * t

/-- The squared norm `∑ |xᵢ|²`. -/
noncomputable def nsqn (x : Fin n → ℍ) : ℝ := ∑ i, normSq (x i)

/-- The matrix `(xᵢ x̄ⱼ)/|x|²` of the orthogonal projection onto `xℍ`. -/
noncomputable def lproj (x : Fin n → ℍ) : Matrix (Fin n) (Fin n) ℍ :=
  of fun i j => (nsqn x)⁻¹ • (x i * star (x j))

theorem nsqn_ne_zero {x : Fin n → ℍ} (hx : x ≠ 0) : nsqn x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg)).mp h0 i
    (Finset.mem_univ i)
  simpa using h

theorem nsqn_rmul (x : Fin n → ℍ) (t : ℍ) : nsqn (fun i => x i * t) = nsqn x * normSq t := by
  simp [nsqn, Finset.sum_mul]

theorem lproj_rmul (x : Fin n → ℍ) {t : ℍ} (ht : t ≠ 0) :
    lproj (fun i => x i * t) = lproj x := by
  have hn : normSq t ≠ 0 := normSq_ne_zero.mpr ht
  refine Matrix.ext fun i j => ?_
  simp only [lproj, of_apply, nsqn_rmul, star_mul]
  rw [mul_assoc, ← mul_assoc t, Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul,
    mul_smul_comm, smul_smul]
  congr 1
  field_simp

/-- If two vectors have the same projection, the second is a right multiple of the first. -/
theorem eq_rmul_of_lproj_eq {x y : Fin n → ℍ} (hy : y ≠ 0)
    (h : lproj x = lproj y) : y = fun i => x i * ((nsqn x)⁻¹ • ∑ j, star (x j) * y j) := by
  funext k
  have hk : ∀ j, lproj x k j * y j = lproj y k j * y j := fun j => by rw [h]
  have e1 : ∑ j, lproj x k j * y j = x k * ((nsqn x)⁻¹ • ∑ j, star (x j) * y j) := by
    simp only [lproj, of_apply, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      mul_assoc]
  have e2 : ∑ j, lproj y k j * y j = y k := by
    have e3 : ∑ j, lproj y k j * y j = (nsqn y)⁻¹ • (y k * ∑ j, star (y j) * y j) := by
      simp only [lproj, of_apply, smul_mul_assoc, mul_assoc, ← Finset.mul_sum, ← Finset.smul_sum]
    have hs : ∑ j, star (y j) * y j = ((nsqn y : ℝ) : ℍ) := by
      simp only [nsqn, Quaternion.star_mul_self]
      exact (map_sum (algebraMap ℝ ℍ) _ _).symm
    rw [e3, hs, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, smul_smul,
      inv_mul_cancel₀ (nsqn_ne_zero hy), one_smul]
  rw [← e2, ← Finset.sum_congr rfl fun j _ => hk j, e1]

/-- **A line is determined by its projection.** -/
theorem qline_eq_iff {x y : Fin n → ℍ} (hy : y ≠ 0) :
    qline x = qline y ↔ lproj x = lproj y := by
  constructor
  · intro h
    have : y ∈ qline x := h ▸ ⟨1, by simp⟩
    obtain ⟨t, rfl⟩ := this
    have ht : t ≠ 0 := by rintro rfl; exact hy (by funext i; simp)
    exact (lproj_rmul x ht).symm
  · intro h
    set c := (nsqn x)⁻¹ • ∑ j, star (x j) * y j
    have e : y = fun i => x i * c := eq_rmul_of_lproj_eq hy h
    have hc : c ≠ 0 := by rintro hc; exact hy (by rw [e, hc]; funext i; simp)
    rw [e]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨c⁻¹ * t, by funext i; simp [mul_assoc, mul_inv_cancel_left₀ hc]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨c * t, by funext i; simp [mul_assoc]⟩

/-- Two maps that identify the same points of `P` have images of the same size. -/
theorem ncard_image_eq_of_iff {α β γ : Type*} {f : α → β} {g : α → γ} {P : Set α}
    (h : ∀ x ∈ P, ∀ y ∈ P, f x = f y ↔ g x = g y) : (f '' P).ncard = (g '' P).ncard := by
  set F : α → β × γ := fun x => (f x, g x)
  have h1 : (Prod.fst '' (F '' P)).ncard = (F '' P).ncard := by
    refine Set.InjOn.ncard_image ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact Prod.ext e ((h x hx y hy).mp e)
  have h2 : (Prod.snd '' (F '' P)).ncard = (F '' P).ncard := by
    refine Set.InjOn.ncard_image ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact Prod.ext ((h x hx y hy).mpr e) e
  rw [Set.image_image] at h1 h2
  change (f '' P).ncard = _ at h1
  change (g '' P).ncard = _ at h2
  exact h1.trans h2.symm

/-- The number of lines spanned by the nonzero vectors of `P` is the number of projections. -/
theorem ncard_qline_image {P : Set (Fin n → ℍ)} (hP : ∀ x ∈ P, x ≠ 0) :
    (qline '' P).ncard = (lproj '' P).ncard :=
  ncard_image_eq_of_iff fun _ _ y hy => qline_eq_iff (hP y hy)

/-- The projection matrix with normalized axis `z`. -/
noncomputable def ofZ (z : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℍ :=
  !![⟨(1 + z 0) / 2, 0, 0, 0⟩, ⟨z 1 / 2, z 2 / 2, z 3 / 2, z 4 / 2⟩;
    ⟨z 1 / 2, -z 2 / 2, -z 3 / 2, -z 4 / 2⟩, ⟨(1 - z 0) / 2, 0, 0, 0⟩]

theorem lproj_eq_ofZ {x : Fin 2 → ℍ} (hx : x ≠ 0) : lproj x = ofZ (zax (cconj x)) := by
  have hN := nsqn_ne_zero hx
  simp only [nsqn, Fin.sum_univ_two] at hN
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [lproj, ofZ, nsqn, zax, axis, cconj, nsq, Fin.sum_univ_two] <;>
    ext <;> simp [normSq_def'] at hN ⊢ <;> field_simp <;> (first | ring1 | (right; ring1))

theorem ofZ_injective : Function.Injective ofZ := by
  intro z z' h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ => (M 0 0).re) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ => M 0 1) h
  simp [ofZ] at h00 h01
  funext l
  fin_cases l
  · simpa using h00
  · exact h01.1
  · exact h01.2.1
  · exact h01.2.2.1
  · exact h01.2.2.2

/-- **In rank two the number of lines is the number of normalized axes.** -/
theorem ncard_qline_rank2 {P : Set (Fin 2 → ℍ)} (hP : ∀ x ∈ P, x ≠ 0) :
    (qline '' P).ncard = ((fun x => zax (cconj x)) '' P).ncard := by
  refine ncard_image_eq_of_iff fun x hx y hy => ?_
  rw [qline_eq_iff (hP y hy), lproj_eq_ofZ (hP x hx), lproj_eq_ofZ (hP y hy)]
  exact ofZ_injective.eq_iff

/-! ### `O₃` -/

/-- Every edge of the simplex is the axis of a vector of `O₃`. -/
theorem o3_pairs : ∀ i j : Fin 6, i ≠ j → ∃ F : Fin 6, ∃ l m : Fin 3,
    (πδ ^ (l : ℕ)) ((πγ ^ (m : ℕ)) (o3i F)) = i ∧ (πδ ^ (l : ℕ)) ((πγ ^ (m : ℕ)) (o3j F)) = j := by
  decide

theorem ne_zero_of_nsq_ne_zero {x : Fin 2 → ℍ} (h : nsq (cconj x) ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (by simp [nsq, cconj])

/-- **The root system `O₃` has `30` lines** [Coh80, Table II], with `γᵐ` in the second family. -/
theorem ncard_qline_cohenO3 : (qline '' cohenO3).ncard = 30 := by
  rw [ncard_qline_rank2 fun x hx => ne_zero_of_nsq_ne_zero (nsq_ne_zero_of_o3 hx)]
  have e : ((fun x => zax (cconj x)) '' cohenO3) =
      (fun p : Fin 6 × Fin 6 => uvec o3v p.1 - uvec o3v p.2) '' {p | p.1 ≠ p.2} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, j, hij, e⟩ := exists_zax_o3 hx
      exact ⟨(i, j), hij, e.symm⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      obtain ⟨F, l, m, hi, hj⟩ := o3_pairs i j hij
      exact ⟨_, ⟨F, l, m, rfl⟩, by simp only; rw [zax_o3, hi, hj]⟩
  rw [e, Set.InjOn.ncard_image]
  · rw [show {p : Fin 6 × Fin 6 | p.1 ≠ p.2} = ↑(Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)
      by ext; simp, Set.ncard_coe_finset]
    rfl
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl e
    obtain ⟨h1, h2⟩ := eq_of_uvec_sub_eq o3v_gram hij hkl e
    exact Prod.ext h1 h2

/-! ### `P₃` -/

theorem smul_mem_phQ8 {x : ℍ} (hx : x ∈ phQ8) {c : ℝ} (hc : c = 1 ∨ c = -1) : c • x ∈ phQ8 := by
  rcases hc with rfl | rfl
  · simpa using hx
  · simpa using neg_mem_phQ8 hx

/-- The units `1, i, j, k` in the coordinates `1, …, 4` of `ℝ⁵`. -/
def unitQ : Fin 5 → ℍ := ![1, 1, qI, qJ, qK]

theorem unitQ_mem (m : Fin 5) : unitQ m ∈ phQ8 := by
  fin_cases m <;> simp [unitQ, phQ8]

theorem qv_unitQ {m : Fin 5} (hm : m ≠ 0) : qv (unitQ m) = e5 m := by
  fin_cases m
  · exact absurd rfl hm
  all_goals funext l; fin_cases l <;> simp [unitQ, qv, e5, qI, qJ, qK]

/-- Products of distinct units among `i, j, k` and `1`. -/
theorem exists_mul_unitQ {a b : Fin 5} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ p ∈ ({qI, qJ, qK} : Set ℍ), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ p * unitQ a = s • unitQ b := by
  fin_cases a <;> fin_cases b <;> simp at ha hb hab
  · exact ⟨qI, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qJ, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qK, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qI, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qK, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qJ, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qJ, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qK, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qI, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qK, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qJ, by simp, 1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩
  · exact ⟨qI, by simp, -1, by norm_num, by ext <;> simp [unitQ, qI, qJ, qK]⟩

theorem qv_smul' (c : ℝ) (x : ℍ) : qv (c • x) = c • qv x := qv_smul c x

theorem zax_P3A {p : ℍ} (hp : p ∈ ({qI, qJ, qK} : Set ℍ)) {σ : ℝ} (hσ : σ ∈ ({1, -1} : Set ℝ))
    {q : ℍ} (hq : q ∈ phQ8) :
    zax (cconj fun i => ![(Real.sqrt 2)⁻¹ • (1 + σ • p), q] i * (1 + (Real.sqrt 2)⁻¹ • (1 + p))) =
      (Real.sqrt 2)⁻¹ • (qv (star q) + σ • qv (p * star q)) := by
  have hp' : p ∈ phQ8 := by
    rcases hp with rfl | rfl | rfl <;> simp [phQ8]
  have hp0 : p.re = 0 := by
    rcases hp with rfl | rfl | rfl <;> simp [qI, qJ, qK]
  have hσ2 : σ ^ 2 = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hc : (1 + (Real.sqrt 2)⁻¹ • (1 + p) : ℍ) ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℍ => z.re) h0
    simp [hp0] at this
    nlinarith [sqrt2_inv_pos]
  rw [zax_rmul _ hc, zax_famA sqrt2_inv_sq hp0 (normSq_of_mem_phQ8 hp') (normSq_of_mem_phQ8 hq) hσ2]

/-- Every long root is the axis of a vector of `P₃`, first with `a = 0`. -/
theorem exists_P3_zero {b : Fin 5} (hb : b ≠ 0) {c₁ c₂ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1)
    (h2 : c₂ = 1 ∨ c₂ = -1) : ∃ x ∈ cohenP3,
      zax (cconj x) = (Real.sqrt 2)⁻¹ • (c₁ • e5 0 + c₂ • e5 b) := by
  rcases h1 with rfl | rfl
  · refine ⟨![((1 + Real.sqrt 2 : ℝ) : ℍ), c₂ • star (unitQ b)],
      ⟨_, smul_mem_phQ8 (isPhaseGroup_phQ8.star_mem _ (unitQ_mem b)) h2, Or.inl rfl⟩, ?_⟩
    rw [one_add_sqrt2, zax_famB sqrt2_inv_sq sqrt2_inv_pos
      (normSq_of_mem_phQ8 (smul_mem_phQ8 (isPhaseGroup_phQ8.star_mem _ (unitQ_mem b)) h2)),
      Quaternion.star_smul, star_star, qv_smul', qv_unitQ hb, one_smul]
  · refine ⟨![c₂ • unitQ b, ((1 + Real.sqrt 2 : ℝ) : ℍ)],
      ⟨_, smul_mem_phQ8 (unitQ_mem b) h2, Or.inr (Or.inl rfl)⟩, ?_⟩
    rw [one_add_sqrt2, zax_famC sqrt2_inv_sq sqrt2_inv_pos
      (normSq_of_mem_phQ8 (smul_mem_phQ8 (unitQ_mem b) h2)), qv_smul', qv_unitQ hb, neg_one_smul]

theorem exists_P3_long {a b : Fin 5} (hab : a ≠ b) {c₁ c₂ : ℝ} (h1 : c₁ = 1 ∨ c₁ = -1)
    (h2 : c₂ = 1 ∨ c₂ = -1) : ∃ x ∈ cohenP3,
      zax (cconj x) = (Real.sqrt 2)⁻¹ • (c₁ • e5 a + c₂ • e5 b) := by
  by_cases ha : a = 0
  · subst ha; exact exists_P3_zero (Ne.symm hab) h1 h2
  by_cases hb : b = 0
  · subst hb; rw [add_comm]; exact exists_P3_zero ha h2 h1
  obtain ⟨p, hp, s, hs, e⟩ := exists_mul_unitQ ha hb hab
  have hσ : c₁ * s * c₂ ∈ ({1, -1} : Set ℝ) := by
    rcases h1 with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num
  have hq := smul_mem_phQ8 (isPhaseGroup_phQ8.star_mem _ (unitQ_mem a)) h1
  refine ⟨_, ⟨_, hq, Or.inr (Or.inr ⟨p, hp, _, hσ, rfl⟩)⟩, ?_⟩
  rw [zax_P3A hp hσ hq, Quaternion.star_smul, star_star, mul_smul_comm, e, smul_smul, qv_smul',
    qv_smul', qv_unitQ ha, qv_unitQ hb, smul_smul]
  have e1 : c₁ ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
  have es : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [show c₁ * s * c₂ * (c₁ * s) = c₂ by linear_combination c₂ * s ^ 2 * e1 + c₂ * es]

/-- The sign `±1` of a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cases {c : ℝ} (h : c ^ 2 = 1) : ∃ b, c = sgn b := by
  have : (c - 1) * (c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨true, by simp [sgn]; linarith⟩
  · exact ⟨false, by simp [sgn]; linarith⟩

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]

/-- The long root `(±eₐ ± e_b)/√2`. -/
noncomputable def longVec (p : (Fin 5 × Fin 5) × (Bool × Bool)) : Fin 5 → ℝ :=
  (Real.sqrt 2)⁻¹ • (sgn p.2.1 • e5 p.1.1 + sgn p.2.2 • e5 p.1.2)

theorem longVec_apply (p : (Fin 5 × Fin 5) × (Bool × Bool)) (l : Fin 5) :
    longVec p l = (Real.sqrt 2)⁻¹ *
      ((if l = p.1.1 then sgn p.2.1 else 0) + (if l = p.1.2 then sgn p.2.2 else 0)) := by
  simp [longVec, e5, Pi.single_apply]

/-- The index set of the long roots: `a < b` and two signs. -/
def longIdx : Finset ((Fin 5 × Fin 5) × (Bool × Bool)) :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2) ×ˢ Finset.univ

theorem longVec_injOn : Set.InjOn longVec longIdx := by
  rintro ⟨⟨a, b⟩, s, t⟩ hp ⟨⟨a', b'⟩, s', t'⟩ hp' e
  simp only [longIdx, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ,
    true_and, Finset.coe_univ, Set.mem_univ, and_true] at hp hp'
  replace hp : a < b := hp
  replace hp' : a' < b' := hp'
  have hr : (Real.sqrt 2)⁻¹ ≠ 0 := sqrt2_inv_pos.ne'
  have ev := fun l => congrFun e l
  simp only [longVec_apply] at ev
  have hab : a ≠ b := hp.ne
  have hab' : a' ≠ b' := hp'.ne
  have ha : a = a' ∨ a = b' := by
    by_contra hne
    rw [not_or] at hne
    have := ev a
    simp [hab, hne.1, hne.2, hr, sgn_ne_zero] at this
  have hb : b = a' ∨ b = b' := by
    by_contra hne
    rw [not_or] at hne
    have := ev b
    simp [hab.symm, hne.1, hne.2, hr, sgn_ne_zero] at this
  have ha' : a' = a ∨ a' = b := by
    by_contra hne
    rw [not_or] at hne
    have := ev a'
    simp [hab', hne.1, hne.2, hr, sgn_ne_zero] at this
  have h1 : a = a' := by
    rcases ha with h | h
    · exact h
    · rcases ha' with h' | h'
      · exact h'.symm
      · exfalso; rw [Fin.lt_def] at hp hp'; rw [Fin.ext_iff] at h h'; omega
  have h2 : b = b' := by
    rcases hb with h | h
    · exfalso; exact hab (h1.trans h.symm)
    · exact h
  subst h1 h2
  have es := ev a
  have et := ev b
  simp [hab.symm, hab, hr] at es et
  have hs : s = s' := by cases s <;> cases s' <;> first | rfl | norm_num [sgn] at es
  have ht : t = t' := by cases t <;> cases t' <;> first | rfl | norm_num [sgn] at et
  rw [hs, ht]

theorem ncard_long : {z : Fin 5 → ℝ | IsLong z}.ncard = 40 := by
  have e : {z : Fin 5 → ℝ | IsLong z} = longVec '' longIdx := by
    ext z
    constructor
    · rintro ⟨a, b, hab, c₁, c₂, h1, h2, rfl⟩
      obtain ⟨s, rfl⟩ := sgn_cases h1
      obtain ⟨t, rfl⟩ := sgn_cases h2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨((a, b), (s, t)), by simp [longIdx, h], rfl⟩
      · exact ⟨((b, a), (t, s)), by simp [longIdx, h], by simp only [longVec]; rw [add_comm]⟩
    · rintro ⟨⟨⟨a, b⟩, s, t⟩, hp, rfl⟩
      simp only [longIdx, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ,
        true_and] at hp
      exact ⟨a, b, hp.1.ne, sgn s, sgn t, by cases s <;> norm_num [sgn],
        by cases t <;> norm_num [sgn], rfl⟩
  rw [e, longVec_injOn.ncard_image, Set.ncard_coe_finset]
  rfl

/-- **The root system `P₃` has `40` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenP3 : (qline '' cohenP3).ncard = 40 := by
  rw [ncard_qline_rank2 fun x hx => ne_zero_of_nsq_ne_zero (nsq_ne_zero_of_isLong
    (isLong_of_mem hx)), ← ncard_long]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact isLong_of_mem hx
  · rintro ⟨a, b, hab, c₁, c₂, h1, h2, rfl⟩
    have h1' : c₁ = 1 ∨ c₁ = -1 := by obtain ⟨s, rfl⟩ := sgn_cases h1; cases s <;> simp [sgn]
    have h2' : c₂ = 1 ∨ c₂ = -1 := by obtain ⟨s, rfl⟩ := sgn_cases h2; cases s <;> simp [sgn]
    obtain ⟨x, hx, e⟩ := exists_P3_long hab h1' h2'
    exact ⟨x, hx, e⟩

/-! ### `P₁` and `P₂` -/

theorem zax_e0 : zax (cconj ![(1 : ℍ), 0]) = e5 0 := by
  funext l; fin_cases l <;> simp [zax, axis, cconj, nsq, e5]

theorem zax_e0' : zax (cconj ![(0 : ℍ), 1]) = -e5 0 := by
  funext l; fin_cases l <;> simp [zax, axis, cconj, nsq, e5]

theorem zax_cvec {s c : ℍ} (hs : s ∈ phQ8) (hc : c ≠ 0) : zax (cconj (cvec s c)) = qv (star s) := by
  have hn := normSq_of_mem_phQ8 hs
  rw [normSq_def'] at hn
  show zax (cconj fun i => ![1, s] i * c) = _
  rw [zax_rmul _ hc]
  refine zax_eq (N := 2) ?_ two_ne_zero ?_
  · simp [nsq, cconj, normSq_def']; linarith
  · funext l; fin_cases l <;> simp [axis, cconj, qv, normSq_def']; linarith

theorem cvec_ne_zero (s : ℍ) {c : ℍ} (hc : c ≠ 0) : cvec s c ≠ 0 := by
  intro h0
  have := congrFun h0 0
  simp [cvec] at this
  exact hc this

/-- The ten vectors `±eₖ`. -/
noncomputable def signedE (p : Fin 5 × Bool) : Fin 5 → ℝ := sgn p.2 • e5 p.1

theorem signedE_injective : Function.Injective signedE := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ e
  have ev := congrFun e k
  by_cases hk : k = k'
  · subst hk
    simp [signedE, e5] at ev
    have : b = b' := by cases b <;> cases b' <;> first | rfl | norm_num [sgn] at ev
    rw [this]
  · simp [signedE, e5, Ne.symm hk, sgn_ne_zero] at ev

/-- A system of vectors `(1, 0)`, `(0, 1)` and `(1, s)c` for all `s ∈ D₂` has `10` lines. -/
theorem ncard_qline_A1 {P : Set (Fin 2 → ℍ)}
    (hP : ∀ x ∈ P, x = ![1, 0] ∨ x = ![0, 1] ∨ ∃ s ∈ phQ8, ∃ c : ℍ, c ≠ 0 ∧ x = cvec s c)
    (h10 : ![1, 0] ∈ P) (h01 : ![0, 1] ∈ P) (hs : ∀ s ∈ phQ8, ∃ c : ℍ, c ≠ 0 ∧ cvec s c ∈ P) :
    (qline '' P).ncard = 10 := by
  have hne : ∀ x ∈ P, x ≠ 0 := by
    intro x hx
    rcases hP x hx with rfl | rfl | ⟨s, -, c, hc, rfl⟩
    · intro h0; simpa using congrFun h0 0
    · intro h0; simpa using congrFun h0 1
    · exact cvec_ne_zero s hc
  rw [ncard_qline_rank2 hne]
  have e : ((fun x => zax (cconj x)) '' P) = signedE '' Set.univ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hP x hx with rfl | rfl | ⟨s, hs', c, hc, rfl⟩
      · exact ⟨(0, true), trivial, by simp [signedE, sgn, zax_e0]⟩
      · exact ⟨(0, false), trivial, by simp [signedE, sgn, zax_e0']⟩
      · obtain ⟨m, -, c', hc', e⟩ := qv_phQ8 (isPhaseGroup_phQ8.star_mem s hs')
        obtain ⟨b, rfl⟩ := sgn_cases hc'
        exact ⟨(m, b), trivial, by simp only [signedE]; rw [zax_cvec hs' hc, e]⟩
    · rintro ⟨⟨k, b⟩, -, rfl⟩
      by_cases hk : k = 0
      · subst hk
        cases b
        · exact ⟨_, h01, by simp [signedE, sgn, zax_e0']⟩
        · exact ⟨_, h10, by simp [signedE, sgn, zax_e0]⟩
      · have hb : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
        have hm := isPhaseGroup_phQ8.star_mem _ (smul_mem_phQ8 (unitQ_mem k) hb)
        obtain ⟨c, hc, hx⟩ := hs _ hm
        exact ⟨_, hx, by dsimp only; rw [zax_cvec hm hc, star_star, qv_smul', qv_unitQ hk]; rfl⟩
  rw [e, Set.InjOn.ncard_image signedE_injective.injOn, Set.ncard_univ, Nat.card_eq_fintype_card]
  rfl

theorem cIm_ne_zero : cIm ≠ 0 := fun h0 => by simpa [cIm] using congrArg (fun z : ℍ => z.re) h0
theorem cKm_ne_zero : cKm ≠ 0 := fun h0 => by simpa [cKm] using congrArg (fun z : ℍ => z.re) h0

/-- **The root system `P₁` has `10` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenP1 : (qline '' cohenP1).ncard = 10 := by
  refine ncard_qline_A1 ?_ (by simp [cohenP1]) (by simp [cohenP1]) ?_
  · intro x hx
    simp only [cohenP1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    all_goals exact Or.inr (Or.inr ⟨_, by simp [phQ8], _, by first | exact cIm_ne_zero | exact cKm_ne_zero, rfl⟩)
  · intro s hs
    simp only [phQ8, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨cIm, cIm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cIm, cIm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cKm, cKm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cKm, cKm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cIm, cIm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cIm, cIm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cKm, cKm_ne_zero, by simp [cohenP1]⟩
    · exact ⟨cKm, cKm_ne_zero, by simp [cohenP1]⟩

/-- **The root system `P₂` has `10` lines** [Coh80, Table II]. -/
theorem ncard_qline_cohenP2 : (qline '' cohenP2).ncard = 10 := by
  refine ncard_qline_A1 ?_ (by simp [cohenP2]) (by simp [cohenP2]) ?_
  · intro x hx
    simp only [cohenP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    all_goals exact Or.inr (Or.inr ⟨_, by simp [phQ8], _, cIm_ne_zero, rfl⟩)
  · intro s hs
    refine ⟨cIm, cIm_ne_zero, ?_⟩
    simp only [phQ8, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cohenP2]

end SymplecticReflectionGroup
