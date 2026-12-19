/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoTheorem

/-!
# Conjugacy invariants of the groups `G(A)`

Two groups `G(A)` and `G(A')` of rank two can be conjugate by a transformation which does not
preserve the system of imprimitivity `{ℍ e₁, ℍ e₂}` ([Yam18, pp. 628, 631]; [Wal25, Example 4.4]).
To separate such groups we use invariants of the group itself: its order, the orders of products of
two of its reflections, the existence of an element of order `15`, and the existence of an element
`g` with `g + g⁻¹` a given scalar.

For `G(A)` with `H = {h : (h, 1) ∈ A} ⊆ {±1}`, the reflections are `diag(±1, ±1)` and the
antidiagonal maps `e₁ ↦ x⁻¹ e₂, e₂ ↦ x e₁` with `(x, x⁻¹) ∈ A`. The product of two antidiagonal
reflections is `diag(x₂⁻¹ x₁, x₂ x₁⁻¹)`, and every other product of two reflections has fourth
power `1`.

These invariants serve the non-conjugacy of the groups of rank two
(`SymplecticReflectionGroup.isCohenPM_eq_of_conj`) in the classification up to conjugacy
(`SymplecticReflectionGroup.cohen_classification`). The arguments are our own.

## References

* [Yam18] R. Yamagishi, *On smoothness of minimal models of quotient singularities by finite
  subgroups of SL_n(C)*, Glasgow Math. J. 60 (2018), 603–634.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Invariants of a group of unitary transformations -/

section Invariants

/-- `G` contains two symplectic reflections whose product has order divisible by `k`. -/
def HasReflProdDvd (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (k : ℕ) : Prop :=
  ∃ s ∈ G, ∃ t ∈ G, IsSymplecticReflection (linMap s) ∧ IsSymplecticReflection (linMap t) ∧
    ∀ e : ℕ, (s * t) ^ e = 1 → k ∣ e

/-- For any two symplectic reflections `s, t ∈ G`, `(s t)^e = 1` for some `e ∈ E`. -/
def ReflProdBound (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (E : Set ℕ) : Prop :=
  ∀ s ∈ G, ∀ t ∈ G, IsSymplecticReflection (linMap s) → IsSymplecticReflection (linMap t) →
    ∃ e ∈ E, (s * t) ^ e = 1

/-- `G` contains an element of order `15`. -/
def HasOrderFifteen (G : Subgroup (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ g ∈ G, g ^ 15 = 1 ∧ g ^ 5 ≠ 1 ∧ g ^ 3 ≠ 1

/-- `G` contains an element `g` with `g + g⁻¹ = c`. -/
def HasScalarSum (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (c : ℂ) : Prop :=
  ∃ g ∈ G, ∀ v, g v + g⁻¹ v = c • v

variable {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}

theorem HasReflProdDvd.exists_dvd {k : ℕ} {E : Set ℕ} (h : HasReflProdDvd G k)
    (hb : ReflProdBound G E) : ∃ e ∈ E, k ∣ e := by
  obtain ⟨s, hs, t, ht, rs, rt, hk⟩ := h
  obtain ⟨e, he, hst⟩ := hb s hs t ht rs rt
  exact ⟨e, he, hk e hst⟩

theorem conj_pow_eq_one_iff (s : V ≃ₗᵢ[ℂ] V) (e : ℕ) :
    (w * s * w⁻¹) ^ e = 1 ↔ s ^ e = 1 := by
  rw [conj_pow]
  constructor
  · intro h
    have := congrArg (fun x => w⁻¹ * x * w) h
    simpa [mul_assoc] using this
  · intro h; rw [h]; group

theorem wconj_mul_wconj (s t : V ≃ₗᵢ[ℂ] V) : w * s * w⁻¹ * (w * t * w⁻¹) = w * (s * t) * w⁻¹ := by
  group

theorem HasReflProdDvd.conj (hconj : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) {k : ℕ}
    (h : HasReflProdDvd G k) : HasReflProdDvd G' k := by
  obtain ⟨s, hs, t, ht, rs, rt, hk⟩ := h
  refine ⟨w * s * w⁻¹, (hconj s).2 hs, w * t * w⁻¹, (hconj t).2 ht,
    isSymplecticReflection_conj w rs, isSymplecticReflection_conj w rt, fun e he => hk e ?_⟩
  rwa [wconj_mul_wconj, conj_pow_eq_one_iff] at he

theorem ReflProdBound.of_conj (hconj : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) {E : Set ℕ}
    (h : ReflProdBound G' E) : ReflProdBound G E := by
  intro s hs t ht rs rt
  obtain ⟨e, he, hst⟩ := h _ ((hconj s).2 hs) _ ((hconj t).2 ht)
    (isSymplecticReflection_conj w rs) (isSymplecticReflection_conj w rt)
  rw [wconj_mul_wconj, conj_pow_eq_one_iff] at hst
  exact ⟨e, he, hst⟩

theorem HasOrderFifteen.conj (hconj : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) (h : HasOrderFifteen G) :
    HasOrderFifteen G' := by
  obtain ⟨g, hg, h15, h5, h3⟩ := h
  exact ⟨w * g * w⁻¹, (hconj g).2 hg, (conj_pow_eq_one_iff g 15).2 h15,
    fun h => h5 ((conj_pow_eq_one_iff g 5).1 h), fun h => h3 ((conj_pow_eq_one_iff g 3).1 h)⟩

theorem HasScalarSum.conj (hconj : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) {c : ℂ}
    (h : HasScalarSum G c) : HasScalarSum G' c := by
  obtain ⟨g, hg, hc⟩ := h
  refine ⟨w * g * w⁻¹, (hconj g).2 hg, fun v => ?_⟩
  have hinv : (w * g * w⁻¹)⁻¹ = w * g⁻¹ * w⁻¹ := by group
  rw [hinv]
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [← map_add, hc, map_smul]
  congr 1
  exact w.apply_symm_apply v

theorem natCard_eq_of_conj (hconj : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G) :
    Nat.card G' = Nat.card G := by
  have h : G.map (MulAut.conj w).toMonoidHom = G' := by
    ext g'
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (hconj g).2 hg
    · intro hg'
      refine ⟨w⁻¹ * g' * w, (hconj _).1 ?_, ?_⟩
      · rwa [show w * (w⁻¹ * g' * w) * w⁻¹ = g' by group]
      · simp [MulAut.conj_apply, mul_assoc]
  rw [← h, Subgroup.card_map_of_injective (MulAut.conj w).injective]

end Invariants

/-! ### Reflections of `G(A)` -/

section Pairs

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])

theorem comm_pow {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (n : ℕ) :
    ∀ x, J ((g ^ n) x) = (g ^ n) (J x) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, Function.comp_apply, hgJ,
      ih]

theorem pow_apply_of_apply {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {v : V} {q : ℍ}
    (h : g v = J.qsmul q v) (n : ℕ) : (g ^ n) v = J.qsmul (q ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, J.map_qsmul g hgJ, h,
      ← J.mul_qsmul, ← pow_succ]

theorem comm_mul {s t : V ≃ₗᵢ[ℂ] V} (hsJ : ∀ x, J (s x) = s (J x))
    (htJ : ∀ x, J (t x) = t (J x)) : ∀ x, J ((s * t) x) = (s * t) (J x) := fun x => by
  change J (s (t x)) = s (t (J x)); rw [hsJ, htJ]

theorem val_pow_eq_one {u : ℍˣ} {e : ℕ} (h : u ^ e = 1) : (u : ℍ) ^ e = 1 := by
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

include hfr

theorem eq_one_of_apply {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (h1 : g e₁ = e₁)
    (h2 : g e₂ = e₂) : g = 1 :=
  LinearIsometryEquiv.ext (hfr.ext_of_comm (g := g) (h := LinearIsometryEquiv.refl ℂ V) hgJ
    (fun _ => rfl) (fun i => by fin_cases i <;> simp [h1, h2]))

theorem pow_eq_one_of_diag {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {q₁ q₂ : ℍ}
    (h1 : g e₁ = J.qsmul q₁ e₁) (h2 : g e₂ = J.qsmul q₂ e₂) {n : ℕ} (hq₁ : q₁ ^ n = 1)
    (hq₂ : q₂ ^ n = 1) : g ^ n = 1 :=
  eq_one_of_apply hfr (comm_pow hgJ n) (by rw [pow_apply_of_apply hgJ h1, hq₁, J.one_qsmul])
    (by rw [pow_apply_of_apply hgJ h2, hq₂, J.one_qsmul])

/-- The antidiagonal element `e₁ ↦ y e₂, e₂ ↦ x e₁` of `G(A)` for `(x, y) ∈ A`. -/
theorem exists_antidiag_mem {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) {p : ℍˣ × ℍˣ} (hp : p ∈ A) :
    ∃ g ∈ pairGroup J e₁ e₂ A hA, g e₁ = J.qsmul (p.2 : ℍ) e₂ ∧ g e₂ = J.qsmul (p.1 : ℍ) e₁ := by
  obtain ⟨d, hd, hd1, hd2⟩ := exists_diag_mem hfr hA hfin (hA p hp)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_swap_mem hfr hA
  refine ⟨t * d, (pairGroup J e₁ e₂ A hA).mul_mem ht hd, ?_, ?_⟩
  · change t (d e₁) = _
    rw [hd1, J.map_qsmul t ht.1, ht1]; rfl
  · change t (d e₂) = _
    rw [hd2, J.map_qsmul t ht.1, ht2]; rfl

variable [FiniteDimensional ℂ V]

/-- **Reflections of `G(A)` for `H ⊆ {±1}`.** They are `diag(ε₁, ε₂)` with `ε₁, ε₂ = ±1`, or
antidiagonal `e₁ ↦ x⁻¹ e₂, e₂ ↦ x e₁` with `(x, x⁻¹) ∈ A`. -/
theorem refl_cases {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1) {s : V ≃ₗᵢ[ℂ] V}
    (hs : s ∈ pairGroup J e₁ e₂ A hA) (rs : IsSymplecticReflection (linMap s)) :
    (∃ ε₁ ε₂ : ℍ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ s e₁ = J.qsmul ε₁ e₁ ∧
      s e₂ = J.qsmul ε₂ e₂) ∨
    ∃ x : ℍˣ, (x, x⁻¹) ∈ A ∧ s e₁ = J.qsmul ((x⁻¹ : ℍˣ) : ℍ) e₂ ∧ s e₂ = J.qsmul (x : ℍ) e₁ := by
  have hfin : IsOfFinOrder s := (ComplexReflectionGroup.isOfFinOrder_linMap_iff s).mp rs.1
  obtain ⟨hsJ, p, hp, h | h⟩ := hs
  · left
    have hpm : ∀ q : ℍˣ, (q : ℍ) = 1 → q = 1 := fun q hq => Units.ext hq
    have hval : ∀ q : ℍˣ, q = 1 ∨ q = -1 → (q : ℍ) = 1 ∨ (q : ℍ) = -1 := by
      rintro q (rfl | rfl) <;> simp
    rcases (isSymplecticReflection_iff_of_diag hfr hsJ hfin h.1 h.2).mp rs with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · have hp1 := hpm _ h1
      have : (p.2, (1 : ℍˣ)) ∈ A := by
        have := hA p hp; rwa [show p.swap = (p.2, 1) by rw [Prod.swap, hp1]] at this
      exact ⟨_, _, Or.inl h1, hval _ (hH _ this), h.1, h.2⟩
    · have hp2 := hpm _ h2
      have : (p.1, (1 : ℍˣ)) ∈ A := by
        rwa [show p = (p.1, 1) by rw [← hp2]] at hp
      exact ⟨_, _, hval _ (hH _ this), Or.inl h2, h.1, h.2⟩
  · right
    have hxy := (isSymplecticReflection_iff_of_antidiag hfr hsJ hfin h.1 h.2).mp rs
    have hp2 : p.2 = p.1⁻¹ := eq_inv_of_mul_eq_one_right (Units.ext (by simpa using hxy))
    refine ⟨p.1, ?_, by rw [h.1, hp2], h.2⟩
    rwa [show (p.1, p.1⁻¹) = p by rw [← hp2]]


omit [FiniteDimensional ℂ V] in
theorem pow_four_eq_one_of_antidiag {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) {q₁ q₂ : ℍ}
    (h1 : g e₁ = J.qsmul q₁ e₂) (h2 : g e₂ = J.qsmul q₂ e₁) (hq₁ : (q₁ * q₂) ^ 2 = 1)
    (hq₂ : (q₂ * q₁) ^ 2 = 1) : g ^ 4 = 1 := by
  have k1 : (g ^ 2) e₁ = J.qsmul (q₁ * q₂) e₁ := by
    rw [pow_two]; change g (g e₁) = _; rw [h1, J.map_qsmul g hgJ, h2, ← J.mul_qsmul]
  have k2 : (g ^ 2) e₂ = J.qsmul (q₂ * q₁) e₂ := by
    rw [pow_two]; change g (g e₂) = _; rw [h2, J.map_qsmul g hgJ, h1, ← J.mul_qsmul]
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  exact pow_eq_one_of_diag hfr (comm_pow hgJ 2) k1 k2 hq₁ hq₂


/-- **Products of two reflections of `G(A)` for `H ⊆ {±1}`.** If `4 ∈ E` and
`(x₂⁻¹ x₁)^e = 1` for some `e ∈ E` whenever `(x₁, x₁⁻¹), (x₂, x₂⁻¹) ∈ A`, then the product of two
reflections of `G(A)` has `e`-th power `1` for some `e ∈ E`. -/
theorem reflProdBound_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {E : Set ℕ}
    (h4 : 4 ∈ E) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1 ∨ h = -1)
    (hL : ∀ x₁ x₂ : ℍˣ, (x₁, x₁⁻¹) ∈ A → (x₂, x₂⁻¹) ∈ A → ∃ e ∈ E, (x₂⁻¹ * x₁) ^ e = 1) :
    ReflProdBound (pairGroup J e₁ e₂ A hA) E := by
  intro s hs t ht rs rt
  have hsJ := hs.1
  have hstJ := comm_mul hs.1 ht.1
  have hsq : ∀ a : ℍ, (a = 1 ∨ a = -1) → a * a = 1 := by rintro a (rfl | rfl) <;> simp
  rcases refl_cases hfr hH hs rs with ⟨a₁, a₂, ha₁, ha₂, hs1, hs2⟩ | ⟨x, hx, hs1, hs2⟩ <;>
    rcases refl_cases hfr hH ht rt with ⟨b₁, b₂, hb₁, hb₂, ht1, ht2⟩ | ⟨y, hy, ht1, ht2⟩
  · refine ⟨4, h4, ?_⟩
    have k1 : (s * t) e₁ = J.qsmul (b₁ * a₁) e₁ := by
      change s (t e₁) = _; rw [ht1, J.map_qsmul s hsJ, hs1, ← J.mul_qsmul]
    have k2 : (s * t) e₂ = J.qsmul (b₂ * a₂) e₂ := by
      change s (t e₂) = _; rw [ht2, J.map_qsmul s hsJ, hs2, ← J.mul_qsmul]
    refine pow_eq_one_of_diag hfr hstJ k1 k2 ?_ ?_ <;>
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
      rcases hb₂ with rfl | rfl <;> norm_num
  · refine ⟨4, h4, pow_four_eq_one_of_antidiag hfr hstJ (q₁ := (y⁻¹ : ℍˣ) * a₂)
      (q₂ := (y : ℍ) * a₁) ?_ ?_ ?_ ?_⟩
    · change s (t e₁) = _; rw [ht1, J.map_qsmul s hsJ, hs2, ← J.mul_qsmul]
    · change s (t e₂) = _; rw [ht2, J.map_qsmul s hsJ, hs1, ← J.mul_qsmul]
    all_goals rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> simp
  · refine ⟨4, h4, pow_four_eq_one_of_antidiag hfr hstJ (q₁ := b₁ * (x⁻¹ : ℍˣ))
      (q₂ := b₂ * (x : ℍ)) ?_ ?_ ?_ ?_⟩
    · change s (t e₁) = _; rw [ht1, J.map_qsmul s hsJ, hs1, ← J.mul_qsmul]
    · change s (t e₂) = _; rw [ht2, J.map_qsmul s hsJ, hs2, ← J.mul_qsmul]
    all_goals rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> simp
  · obtain ⟨e, he, hxy⟩ := hL x y hx hy
    refine ⟨e, he, pow_eq_one_of_diag hfr hstJ (q₁ := ((y⁻¹ * x : ℍˣ) : ℍ))
      (q₂ := ((y * x⁻¹ : ℍˣ) : ℍ)) ?_ ?_ (val_pow_eq_one hxy) (val_pow_eq_one ?_)⟩
    · change s (t e₁) = _; rw [ht1, J.map_qsmul s hsJ, hs2, ← J.mul_qsmul, Units.val_mul]
    · change s (t e₂) = _; rw [ht2, J.map_qsmul s hsJ, hs1, ← J.mul_qsmul, Units.val_mul]
    · rw [show y * x⁻¹ = y * (y⁻¹ * x)⁻¹ * y⁻¹ by group, conj_pow, inv_pow, hxy]; group

/-- **Two reflections of `G(A)` with a product of large order.** If `(x₁, x₁⁻¹)` and
`(x₂, x₂⁻¹)` lie in `A`, then the corresponding antidiagonal reflections have product
`diag(x₂⁻¹ x₁, x₂ x₁⁻¹)`. -/
theorem hasReflProdDvd_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) (hG : Finite (pairGroup J e₁ e₂ A hA)) {x₁ x₂ : ℍˣ}
    (h₁ : (x₁, x₁⁻¹) ∈ A) (h₂ : (x₂, x₂⁻¹) ∈ A) {k : ℕ}
    (hk : ∀ e : ℕ, (x₂⁻¹ * x₁) ^ e = 1 → k ∣ e) :
    HasReflProdDvd (pairGroup J e₁ e₂ A hA) k := by
  have hfo : ∀ g ∈ pairGroup J e₁ e₂ A hA, IsOfFinOrder g := fun g hg =>
    MonoidHom.isOfFinOrder (pairGroup J e₁ e₂ A hA).subtype
      (isOfFinOrder_of_finite (⟨g, hg⟩ : pairGroup J e₁ e₂ A hA))
  obtain ⟨s, hs, hs1, hs2⟩ := exists_antidiag_mem hfr hA hfin h₁
  obtain ⟨t, ht, ht1, ht2⟩ := exists_antidiag_mem hfr hA hfin h₂
  have rs := (isSymplecticReflection_iff_of_antidiag hfr hs.1 (hfo s hs) hs1 hs2).mpr (by simp)
  have rt := (isSymplecticReflection_iff_of_antidiag hfr ht.1 (hfo t ht) ht1 ht2).mpr (by simp)
  refine ⟨s, hs, t, ht, rs, rt, fun e he => hk e ?_⟩
  have h1 : (s * t) e₁ = J.qsmul ((x₂⁻¹ * x₁ : ℍˣ) : ℍ) e₁ := by
    change s (t e₁) = _
    rw [ht1, J.map_qsmul s hs.1, hs2, ← J.mul_qsmul, Units.val_mul]
  have h2 := pow_apply_of_apply (comm_mul hs.1 ht.1) h1 e
  rw [he] at h2
  have h3 : ((x₂⁻¹ * x₁ : ℍˣ) : ℍ) ^ e = 1 :=
    hfr.qsmul_left_injective (i := 0) (by simpa [J.one_qsmul] using h2.symm)
  exact Units.ext (by simpa using h3)

theorem finite_pairGroup_of_fst {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) :
    Finite (pairGroup J e₁ e₂ A hA) :=
  (card_pairGroup hfr hA hfst (H := A.comap (MonoidHom.inl ℍˣ ℍˣ)) (fun _ => Iff.rfl)).1

theorem hasReflProdDvd_of_fst {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) {x₁ x₂ : ℍˣ}
    (h₁ : (x₁, x₁⁻¹) ∈ A) (h₂ : (x₂, x₂⁻¹) ∈ A) {k : ℕ}
    (hk : ∀ e : ℕ, (x₂⁻¹ * x₁) ^ e = 1 → k ∣ e) :
    HasReflProdDvd (pairGroup J e₁ e₂ A hA) k :=
  hasReflProdDvd_pairGroup hfr hA (isOfFinOrder_of_fst hA hfst)
    (finite_pairGroup_of_fst hfr hA hfst) h₁ h₂ hk

end Pairs

end SymplecticReflectionGroup
