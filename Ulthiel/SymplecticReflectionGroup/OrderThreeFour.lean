module

public import Ulthiel.SymplecticReflectionGroup.OrderThreeComplex
public import Ulthiel.SymplecticReflectionGroup.WittingModel

/-!
# Reflections of order three in dimension four

Let `G` be a finite group of unitary maps commuting with `J`, acting primitively on `V` as a
complex space, with `dim_ℂ V = 4`, and containing a reflection with eigenvalue `ζ`,
`Re ζ = -1/2`. We show that in a suitable quaternionic frame `a, f` the roots of the reflections
with eigenvalue `ζ` are the twenty roots of `O₁` or the forty roots of `O₂`
(`SymplecticReflectionGroup.OrderThree.roots_eq_o1_or_o2`).
-/

@[expose] public section

open Module End Submodule UnitaryGroup ComplexConjugate
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

namespace OrderThree

open Witting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-! ### Coordinates in a quaternionic frame -/

/-- The orthonormal basis `a, J a, f, J f` of a quaternionic frame `a, f`. -/
def qframe (J : QuaternionicStructure V) (a f : V) : Fin 4 → V := ![a, J a, f, J f]

/-- The coordinates `⟪eᵢ, v⟫` in the basis `qframe J a f`. -/
def crd (J : QuaternionicStructure V) (a f v : V) : Fin 4 → ℂ := fun i => ⟪qframe J a f i, v⟫_ℂ

/-- `a, f` is a quaternionic frame. -/
structure IsQFrame (J : QuaternionicStructure V) (a f : V) : Prop where
  norm_a : ‖a‖ = 1
  norm_f : ‖f‖ = 1
  inner_af : ⟪a, f⟫_ℂ = 0
  inner_Jaf : ⟪J a, f⟫_ℂ = 0

theorem IsQFrame.orthonormal {a f : V} (h : IsQFrame J a f) : Orthonormal ℂ (qframe J a f) := by
  rw [orthonormal_iff_ite]
  have h1 : ⟪a, J a⟫_ℂ = 0 := inner_self_map_eq_zero a
  have h2 : ⟪f, J f⟫_ℂ = 0 := inner_self_map_eq_zero f
  have h3 : ⟪J f, a⟫_ℂ = 0 := by rw [inner_map_swap, h.inner_Jaf, neg_zero]
  have h4 : ⟪J a, J f⟫_ℂ = 0 := by rw [J.inner_map_map, ← inner_conj_symm, h.inner_af, map_zero]
  have hs : ∀ x y : V, ⟪x, y⟫_ℂ = 0 → ⟪y, x⟫_ℂ = 0 := fun x y h => by
    rw [← inner_conj_symm, h, map_zero]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [qframe, h1, h2, h3, h4, hs _ _ h1, hs _ _ h2, hs _ _ h3, hs _ _ h4,
      h.inner_af, h.inner_Jaf, hs _ _ h.inner_af, hs _ _ h.inner_Jaf,
      h.norm_a, h.norm_f, norm_map_of_norm h.norm_a, norm_map_of_norm h.norm_f]

/-- The orthonormal basis of a quaternionic frame when `dim_ℂ V = 4`. -/
noncomputable def IsQFrame.basis {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) :
    OrthonormalBasis (Fin 4) ℂ V :=
  OrthonormalBasis.mk h.orthonormal (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank h.orthonormal (by simp [hV])]
    exact (basisOfOrthonormalOfCardEqFinrank h.orthonormal (by simp [hV])).span_eq.ge)

theorem IsQFrame.basis_apply {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (i : Fin 4) :
    h.basis hV i = qframe J a f i := by
  simp [IsQFrame.basis]

theorem IsQFrame.inner_eq {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (v w : V) :
    ⟪v, w⟫_ℂ = cinner (crd J a f v) (crd J a f w) := by
  rw [← (h.basis hV).sum_inner_mul_inner v w, cinner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.basis_apply, crd, crd, inner_conj_symm]

theorem IsQFrame.crd_injective {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) {v w : V}
    (hvw : crd J a f v = crd J a f w) : v = w := by
  rw [← (h.basis hV).sum_repr' v, ← (h.basis hV).sum_repr' w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.basis_apply]
  exact congrArg (· • qframe J a f i) (congrFun hvw i)

theorem crd_add (a f v w : V) : crd J a f (v + w) = crd J a f v + crd J a f w := by
  funext i; simp [crd, inner_add_right]

theorem crd_smul (a f : V) (c : ℂ) (v : V) : crd J a f (c • v) = c • crd J a f v := by
  funext i; simp [crd, inner_smul_right]

theorem crd_J (a f v : V) : crd J a f (J v) = cJ (crd J a f v) := by
  have h1 : ∀ x : V, ⟪x, J v⟫_ℂ = -conj ⟪J x, v⟫_ℂ := fun x => by
    rw [← inner_conj_symm, inner_map_swap, map_neg]
  funext i
  fin_cases i <;> simp [crd, qframe, cJ, h1]


theorem IsQFrame.crd_refl {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4)
    {p : V → V} {x : V} {ζ : ℂ} (hp : IsQRoot J p x ζ) (v : V) :
    crd J a f (p v) = crefl ζ (crd J a f x) (crd J a f v) := by
  rw [hp.2.2, crd_add, crd_add, crd_smul, crd_smul, crd_J, crefl, h.inner_eq hV x v,
    h.inner_eq hV (J x) v, crd_J]

theorem IsQFrame.qangle_eq {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (x d : V) :
    qangle J x d = cang (crd J a f x) (crd J a f d) := by
  rw [qangle, cang, h.inner_eq hV, h.inner_eq hV, crd_J]

theorem IsQFrame.nsq_crd {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (v : V) :
    nsq (crd J a f v) = ‖v‖ ^ 2 := by
  have e := h.inner_eq hV v v
  rw [inner_self_eq_norm_sq_to_K, cinner] at e
  apply Complex.ofReal_injective
  rw [nsq]; push_cast
  calc ∑ i, (‖crd J a f v i‖ : ℂ) ^ 2 = ∑ i, conj (crd J a f v i) * crd J a f v i :=
        Finset.sum_congr rfl fun i _ => by rw [sq_norm_eq, mul_comm]
    _ = _ := e.symm

theorem cJ_smul (c : ℂ) (z : Fin 4 → ℂ) : cJ (c • z) = conj c • cJ z := by
  funext i; fin_cases i <;> simp [cJ]

theorem cinner_smul_left (c : ℂ) (x z : Fin 4 → ℂ) : cinner (c • x) z = conj c * cinner x z := by
  simp [cinner, Finset.mul_sum, mul_assoc]

theorem cang_smul (c : ℂ) (w z : Fin 4 → ℂ) : cang (c • w) z = ‖c‖ ^ 2 * cang w z := by
  simp only [cang, cJ_smul, cinner_smul_left, norm_mul, Complex.norm_conj]; ring

/-- A unit multiple of a root is a root of the same reflection. -/
theorem _root_.SymplecticReflectionGroup.IsQRoot.smul {r : V → V} {x : V} {ζ : ℂ} (h : IsQRoot J r x ζ) {u : ℂ} (hu : ‖u‖ = 1) :
    IsQRoot J r (u • x) ζ := by
  have huu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  refine ⟨by rw [norm_smul, hu, h.1, one_mul], h.2.1, fun v => ?_⟩
  have e1 : (ζ - 1) * (conj u * ⟪x, v⟫_ℂ) * u = (ζ - 1) * ⟪x, v⟫_ℂ := by
    linear_combination (ζ - 1) * ⟪x, v⟫_ℂ * huu
  have e2 : (conj ζ - 1) * (u * ⟪J x, v⟫_ℂ) * conj u = (conj ζ - 1) * ⟪J x, v⟫_ℂ := by
    linear_combination (conj ζ - 1) * ⟪J x, v⟫_ℂ * huu
  rw [h.2.2 v, show J (u • x) = conj u • J x from J.toLinearMap.map_smulₛₗ u x, inner_smul_left,
    inner_smul_left, Complex.conj_conj, smul_smul, smul_smul, e1, e2]

theorem smul_mem_roots {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ζ : ℂ} {x : V} (hx : x ∈ roots J G ζ) {u : ℂ}
    (hu : ‖u‖ = 1) : u • x ∈ roots J G ζ := by
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨q, hq, hqx.smul hu⟩


theorem IsQFrame.crd_qframe {a f : V} (h : IsQFrame J a f) (j : Fin 4) :
    crd J a f (qframe J a f j) = fun i => if i = j then 1 else 0 :=
  funext fun i => orthonormal_iff_ite.mp h.orthonormal i j

theorem IsQFrame.crd_a {a f : V} (h : IsQFrame J a f) : crd J a f a = ![1, 0, 0, 0] := by
  have := h.crd_qframe 0
  simp only [qframe, Matrix.cons_val_zero] at this
  rw [this]; funext i; fin_cases i <;> rfl

theorem IsQFrame.crd_f {a f : V} (h : IsQFrame J a f) : crd J a f f = ![0, 0, 1, 0] := by
  have : crd J a f f = fun i => if i = 2 then 1 else 0 := h.crd_qframe 2
  rw [this]; funext i; fin_cases i <;> rfl

theorem IsQFrame.eq_sum {a f : V} (h : IsQFrame J a f) (hV : finrank ℂ V = 4) (v : V) :
    v = crd J a f v 0 • a + crd J a f v 1 • J a + crd J a f v 2 • f + crd J a f v 3 • J f := by
  conv_lhs => rw [← (h.basis hV).sum_repr' v]
  simp only [Fin.sum_univ_four, h.basis_apply, crd]
  rfl

variable {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {ζ : ℂ}

theorem mem_roots_conj {x : V} (hx : x ∈ roots J G ζ) : x ∈ roots J G (conj ζ) := by
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨q.symm, G.inv_mem hq, hqx.symm⟩

theorem roots_conj : roots J G (conj ζ) = roots J G ζ :=
  Set.Subset.antisymm (fun _ hx => by simpa using mem_roots_conj hx) fun _ hx => mem_roots_conj hx

/-- The quaternionic angle between two roots of order three takes one of six values. -/
theorem qangle_mem [FiniteDimensional ℂ V] [Finite G] (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hV : 2 < finrank ℂ V) (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {x d : V}
    (hx : x ∈ roots J G ζ) (hd : d ∈ roots J G ζ) (hζ : ζ.re = -1 / 2) :
    qangle J x d = 0 ∨ qangle J x d = 1 / 3 ∨ qangle J x d = 2 / 3 ∨ qangle J x d = 1 ∨
      qangle J x d = (3 + OrderFive.s) / 6 ∨ qangle J x d = (3 - OrderFive.s) / 6 := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqd⟩ := hd
  rcases pair_mem_weak hG hV hGJ hp hq hpx hqd hζ with h | h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [qangle, h1, h2] <;> norm_num
  · rw [mul_eq_zero, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero,
      norm_eq_zero] at h
    rcases h with h | h
    · obtain ⟨q', hq', hq'd⟩ := J_mem_roots (G := G) ⟨q, hq, hqd⟩
      have hJ : ⟪J x, J d⟫_ℂ = 0 := by rw [J.inner_map_map, ← inner_conj_symm, h, map_zero]
      have e : ‖⟪x, J d⟫_ℂ‖ = ‖⟪J x, d⟫_ℂ‖ := by
        rw [← inner_conj_symm, Complex.norm_conj, inner_map_swap, norm_neg]
      have := complexPair_mem hGJ hp hq' hpx hq'd hζ hJ
      rw [e] at this
      rw [qangle, h, norm_zero, zero_pow two_ne_zero, zero_add]
      exact this
    · have := complexPair_mem hGJ hp hq hpx hqd hζ h
      rw [qangle, h, norm_zero, zero_pow two_ne_zero, add_zero]
      exact this

/-- A root at angle `0` or `1` to `a` is a unit multiple of `a`, `J a`, `f` or `J f`, when the
coordinates of a root `b` are `(θ/3)(1, 1, 1, 0)`. -/
theorem IsQFrame.eq_of_qangle [FiniteDimensional ℂ V] [Finite G] {a f b v : V} (h : IsQFrame J a f)
    (hV : finrank ℂ V = 4) (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (hζ : ζ.re = -1 / 2) (ha : a ∈ roots J G ζ)
    (hb : b ∈ roots J G ζ) (hcb : crd J a f b = bvec) (hv : v ∈ roots J G ζ)
    (hav : qangle J a v = 0 ∨ qangle J a v = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (v = u • a ∨ v = u • J a ∨ v = u • f ∨ v = u • J f) := by
  have hV2 : 2 < finrank ℂ V := by omega
  set w := crd J a f v with hw
  have hn : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 = 1 := by
    obtain ⟨q, -, hqv⟩ := hv
    have := h.nsq_crd hV v
    rw [hqv.1, nsq, Fin.sum_univ_four] at this
    rw [this]; norm_num
  have hq : qangle J a v = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := rfl
  have hsum := h.eq_sum hV v
  rw [← hw] at hsum
  have h0 : ∀ i, ‖w i‖ ^ 2 = 0 → w i = 0 := fun i hi => by
    rwa [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hi
  have p0 := sq_nonneg ‖w 0‖
  have p1 := sq_nonneg ‖w 1‖
  have p2 := sq_nonneg ‖w 2‖
  have p3 := sq_nonneg ‖w 3‖
  have hunit : ∀ i, ‖w i‖ ^ 2 = 1 → ‖w i‖ = 1 := fun i hi => by
    have := norm_nonneg (w i); nlinarith
  rcases hav with hav | hav
  · rw [hq] at hav
    have e0 : w 0 = 0 := h0 0 (by linarith)
    have e1 : w 1 = 0 := h0 1 (by linarith)
    obtain ⟨p, hp, hpb⟩ := hb
    obtain ⟨q, hq', hqv⟩ := hv
    have hb1 : ‖⟪b, v⟫_ℂ‖ ^ 2 = ‖w 2‖ ^ 2 / 3 := by
      rw [h.inner_eq hV, hcb, ← hw]
      have : cinner bvec w = conj (θ / 3) * (w 0 + w 1 + w 2) := by
        simp [cinner, bvec, Fin.sum_univ_four]; ring
      rw [this, e0, e1, zero_add, zero_add, norm_mul, mul_pow, Complex.norm_conj, sq_norm_θ3]
      ring
    have hb2 : ‖⟪J b, v⟫_ℂ‖ ^ 2 = ‖w 3‖ ^ 2 / 3 := by
      rw [h.inner_eq hV, crd_J, hcb, ← hw]
      have : cinner (cJ bvec) w = (θ / 3) * (-w 0 + w 1 + w 3) := by
        simp [cinner, cJ, bvec, Fin.sum_univ_four]; ring
      rw [this, e0, e1, neg_zero, zero_add, zero_add, norm_mul, mul_pow, sq_norm_θ3]
      ring
    rcases pair_mem_weak hG hV2 hGJ hp hq' hpb hqv hζ with hk | hk
    · rw [hb1, hb2] at hk
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exfalso; linarith
      · refine ⟨w 2, hunit 2 (by linarith), Or.inr (Or.inr (Or.inl ?_))⟩
        rw [hsum, e0, e1, h0 3 (by linarith)]; simp
      · refine ⟨w 3, hunit 3 (by linarith), Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hsum, e0, e1, h0 2 (by linarith)]; simp
      all_goals exfalso; linarith
    · rw [hb1, hb2, mul_eq_zero] at hk
      rcases hk with hk | hk
      · refine ⟨w 3, hunit 3 (by linarith), Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hsum, e0, e1, h0 2 (by linarith)]; simp
      · refine ⟨w 2, hunit 2 (by linarith), Or.inr (Or.inr (Or.inl ?_))⟩
        rw [hsum, e0, e1, h0 3 (by linarith)]; simp
  · rw [hq] at hav
    have e2 : w 2 = 0 := h0 2 (by linarith)
    have e3 : w 3 = 0 := h0 3 (by linarith)
    obtain ⟨p, hp, hpa⟩ := ha
    obtain ⟨q, hq', hqv⟩ := hv
    rcases line_mem hG hV2 hGJ hp hq' hpa hqv hζ (by rw [hq]; exact hav) with hl | hl
    · change ‖w 1‖ ^ 2 = 0 at hl
      refine ⟨w 0, hunit 0 (by linarith), Or.inl ?_⟩
      rw [hsum, h0 1 hl, e2, e3]; simp
    · change ‖w 1‖ ^ 2 = 1 at hl
      refine ⟨w 1, hunit 1 hl, Or.inr (Or.inl ?_)⟩
      rw [hsum, h0 0 (by linarith), e2, e3]; simp


/-! ### The ten words -/

/-- The group elements realizing `Witting.word`. -/
def gword (p q : V ≃ₗᵢ[ℂ] V) : Fin 10 → V ≃ₗᵢ[ℂ] V :=
  ![1, q, q.symm, p * q, p * p * q, p * q.symm, p * p * q.symm, q * p * q, p * p * q * p * q,
    p * q * p * q]

theorem gword_mem {p q : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) (hq : q ∈ G) (T : Fin 10) : gword p q T ∈ G := by
  have hq' : q.symm ∈ G := G.inv_mem hq
  fin_cases T <;> simp only [gword] <;> simp <;> apply_rules [G.mul_mem, G.one_mem]

theorem crd_gword {a f : V} {p q : V ≃ₗᵢ[ℂ] V} (hp : ∀ v, crd J a f (p v) = ra (crd J a f v))
    (hq : ∀ v, crd J a f (q v) = rb (crd J a f v))
    (hq' : ∀ v, crd J a f (q.symm v) = rbi (crd J a f v)) (T : Fin 10) (v : V) :
    crd J a f (gword p q T v) = word T (crd J a f v) := by
  fin_cases T <;> simp [gword, word, hp, hq, hq']

theorem qangle_map {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (x y : V) :
    qangle J (g x) (g y) = qangle J x y := by
  rw [qangle, qangle, hg, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

/-- Every root of order three is a root of `O₂`, and it is a root of `O₁` unless `f` is a root. -/
theorem IsQFrame.crd_mem [FiniteDimensional ℂ V] [Finite G] {a f b d : V} (h : IsQFrame J a f)
    (hV : finrank ℂ V = 4) (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (ha : a ∈ roots J G ω)
    (hb : b ∈ roots J G ω) (hcb : crd J a f b = bvec) (hd : d ∈ roots J G ω) :
    crd J a f d ∈ o1Set ∨ (f ∈ roots J G ω ∧ crd J a f d ∈ o2Set) := by
  have hV2 : 2 < finrank ℂ V := by omega
  have hζ : ω.re = -1 / 2 := ω_re
  obtain ⟨p, hp, hpa⟩ := id ha
  obtain ⟨q, hq, hqb⟩ := id hb
  have cp : ∀ v, crd J a f (p v) = ra (crd J a f v) := fun v => by
    rw [h.crd_refl hV hpa, h.crd_a]; rfl
  have cq : ∀ v, crd J a f (q v) = rb (crd J a f v) := fun v => by
    rw [h.crd_refl hV hqb, hcb]; rfl
  have cq' : ∀ v, crd J a f (q.symm v) = rbi (crd J a f v) := fun v => by
    rw [h.crd_refl hV hqb.symm, hcb]; rfl
  set g := gword p q with hg
  have hgG := gword_mem hp hq
  have cg := crd_gword cp cq cq'
  have hgJ : ∀ T x, J (g T x) = g T (J x) := fun T => hGJ _ (hgG T)
  have hxa : ∀ T, crd J a f (g T a) = (uline T * (θ / 3)) • line T := fun T => by
    rw [cg, h.crd_a, word_a]
  -- the angles `c_T` and the values `t_T = 2 c_T - 1`
  have hnd : nsq (crd J a f d) = 1 := by
    obtain ⟨r, -, hrd⟩ := hd
    rw [h.nsq_crd hV, hrd.1, one_pow]
  have hc : ∀ T, qangle J (g T a) d = cang (line T) (crd J a f d) / 3 := fun T => by
    rw [h.qangle_eq hV, hxa, cang_smul, sq_norm_uθ]; ring
  have ht : ∀ T, tval (crd J a f d) T = 2 * qangle J (g T a) d - 1 := fun T => by
    rw [tval, hc, hnd]; ring
  have hval : ∀ T, tval (crd J a f d) T = -1 ∨ tval (crd J a f d) T = -1 / 3 ∨
      tval (crd J a f d) T = 1 / 3 ∨ tval (crd J a f d) T = 1 ∨
      tval (crd J a f d) T = Real.sqrt 5 / 3 ∨ tval (crd J a f d) T = -(Real.sqrt 5 / 3) := by
    intro T
    rw [ht]
    rcases qangle_mem hG hV2 hGJ (map_mem_roots hGJ (hgG T) ha) hd hζ with
      e | e | e | e | e | e <;> rw [e] <;> (try simp only [OrderFive.s]) <;> norm_num <;>
      first | (right; right; right; right; left; ring1) | (right; right; right; right; right; ring1)
  obtain ⟨T, hT⟩ := exists_t_eq_one _ hval (by rw [sum_sq_t, hnd]; norm_num) (frame_t _)
  have hcT : qangle J a ((g T).symm d) = 0 ∨ qangle J a ((g T).symm d) = 1 := by
    rw [← qangle_map (hgJ T), LinearIsometryEquiv.apply_symm_apply]
    rw [ht] at hT
    rcases hT with hT | hT
    · left; linarith
    · right; linarith
  have hv : (g T).symm d ∈ roots J G ω := map_mem_roots hGJ (G.inv_mem (hgG T)) hd
  have hdv : d = g T ((g T).symm d) := (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have huu : ∀ u : ℂ, ‖u‖ = 1 → conj u * u = 1 := fun u hu => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  obtain ⟨u, hu, e | e | e | e⟩ :=
    h.eq_of_qangle hV hG hGJ hζ ha hb hcb hv hcT
  · left
    refine ⟨T, u * uline T, by rw [norm_mul, hu, norm_uline, one_mul], Or.inl ?_⟩
    rw [hdv, e, LinearIsometryEquiv.map_smul, crd_smul, hxa, smul_smul, mul_assoc]
  · left
    refine ⟨T, -(u * conj (uline T)), by rw [norm_neg, norm_mul, hu, Complex.norm_conj,
      norm_uline, one_mul], Or.inr ?_⟩
    rw [hdv, e, LinearIsometryEquiv.map_smul, ← hgJ, crd_smul, crd_J, hxa, cJ_smul, smul_smul,
      map_mul, conj_θ3]
    congr 1; ring
  · have hf : f ∈ roots J G ω := by
      have := smul_mem_roots hv (u := conj u) (by rw [Complex.norm_conj, hu])
      rwa [e, smul_smul, huu u hu, one_smul] at this
    refine Or.inr ⟨hf, Or.inr ⟨T, u, hu, Or.inl ?_⟩⟩
    rw [hdv, e, LinearIsometryEquiv.map_smul, crd_smul, cg, h.crd_f, word_f, smul_smul]
  · have hf : f ∈ roots J G ω := by
      have := J_mem_roots (smul_mem_roots hv (u := -conj u) (by rw [norm_neg, Complex.norm_conj, hu]))
      rw [e, smul_smul, neg_mul, huu u hu, neg_smul, one_smul, map_neg, J.map_map, neg_neg]
        at this
      exact this
    refine Or.inr ⟨hf, Or.inr ⟨T, -u, by rw [norm_neg, hu], Or.inr ?_⟩⟩
    rw [hdv, e, LinearIsometryEquiv.map_smul, ← hgJ, crd_smul, crd_J, cg, h.crd_f, word_f,
      cJ_smul, smul_smul, conj_θ3]
    congr 1; ring


/-- In a normalized frame the coordinates of the roots of order three are the roots of `O₁` or
of `O₂`. -/
theorem IsQFrame.crd_roots [FiniteDimensional ℂ V] [Finite G] {a f b : V} (h : IsQFrame J a f)
    (hV : finrank ℂ V = 4) (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (ha : a ∈ roots J G ω)
    (hb : b ∈ roots J G ω) (hcb : crd J a f b = bvec) :
    crd J a f '' roots J G ω = o1Set ∨ crd J a f '' roots J G ω = o2Set := by
  obtain ⟨p, hp, hpa⟩ := id ha
  obtain ⟨q, hq, hqb⟩ := id hb
  have cp : ∀ v, crd J a f (p v) = ra (crd J a f v) := fun v => by
    rw [h.crd_refl hV hpa, h.crd_a]; rfl
  have cq : ∀ v, crd J a f (q v) = rb (crd J a f v) := fun v => by
    rw [h.crd_refl hV hqb, hcb]; rfl
  have cq' : ∀ v, crd J a f (q.symm v) = rbi (crd J a f v) := fun v => by
    rw [h.crd_refl hV hqb.symm, hcb]; rfl
  set g := gword p q with hg
  have hgG := gword_mem hp hq
  have cg := crd_gword cp cq cq'
  have hgJ : ∀ T x, J (g T x) = g T (J x) := fun T => hGJ _ (hgG T)
  have huu : ∀ u : ℂ, ‖u‖ = 1 → conj u * u = 1 := fun u hu => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hu0 : ∀ T, uline T ≠ 0 := fun T h0 => by simpa [h0] using norm_uline T
  have h1 : o1Set ⊆ crd J a f '' roots J G ω := by
    rintro z ⟨T, u, hu, e | e⟩
    · refine ⟨(u * (uline T)⁻¹) • g T a, smul_mem_roots (map_mem_roots hGJ (hgG T) ha)
        (by rw [norm_mul, norm_inv, hu, norm_uline]; norm_num), ?_⟩
      rw [e, crd_smul, cg, h.crd_a, word_a, smul_smul]
      congr 1; field_simp [hu0 T]
    · refine ⟨(-(u * uline T)) • J (g T a), smul_mem_roots
        (J_mem_roots (map_mem_roots hGJ (hgG T) ha)) (by rw [norm_neg, norm_mul, hu, norm_uline,
          one_mul]), ?_⟩
      rw [e, crd_smul, crd_J, cg, h.crd_a, word_a, cJ_smul, smul_smul, map_mul, conj_θ3]
      congr 1
      linear_combination (u * (θ / 3)) * huu (uline T) (norm_uline T)
  have h2 : f ∈ roots J G ω → o2Set ⊆ crd J a f '' roots J G ω := by
    rintro hf z (hz | ⟨T, u, hu, e | e⟩)
    · exact h1 hz
    · refine ⟨u • g T f, smul_mem_roots (map_mem_roots hGJ (hgG T) hf) hu, ?_⟩
      rw [e, crd_smul, cg, h.crd_f, word_f, smul_smul]
    · refine ⟨(-u) • J (g T f), smul_mem_roots (J_mem_roots (map_mem_roots hGJ (hgG T) hf))
        (by rw [norm_neg, hu]), ?_⟩
      rw [e, crd_smul, crd_J, cg, h.crd_f, word_f, cJ_smul, smul_smul, conj_θ3]
      congr 1; ring
  by_cases hf : f ∈ roots J G ω
  · refine Or.inr (Set.Subset.antisymm ?_ (h2 hf))
    rintro _ ⟨d, hd, rfl⟩
    rcases h.crd_mem hV hG hGJ ha hb hcb hd with e | e
    · exact Or.inl e
    · exact e.2
  · refine Or.inl (Set.Subset.antisymm ?_ h1)
    rintro _ ⟨d, hd, rfl⟩
    rcases h.crd_mem hV hG hGJ ha hb hcb hd with e | e
    · exact e
    · exact absurd e.1 hf


/-! ### Normalization -/

/-- Two unit vectors with `⟪a, b⟫ = ⟪J a, b⟫ = θ/3` determine a frame `a, f` in which `b` has
coordinates `(θ/3)(1, 1, 1, 0)`. -/
theorem exists_frame_of_inner {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = θ / 3)
    (hJab : ⟪J a, b⟫_ℂ = θ / 3) : ∃ f, IsQFrame J a f ∧ crd J a f b = bvec := by
  set c : ℂ := θ / 3 with hcdef
  have hc : c * conj c = 1 / 3 := by
    rw [← sq_norm_eq, ← Complex.ofReal_pow, sq_norm_θ3]; push_cast; ring
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have haa := inner_self_of_norm ha
  have hbb := inner_self_of_norm hb
  have hJaJa := inner_map_self_map (J := J) ha
  have haJa : ⟪a, J a⟫_ℂ = 0 := inner_self_map_eq_zero a
  have hJaa : ⟪J a, a⟫_ℂ = 0 := inner_map_self a
  have hba : ⟪b, a⟫_ℂ = conj c := by rw [← inner_conj_symm, hab]
  have hbJa : ⟪b, J a⟫_ℂ = conj c := by rw [← inner_conj_symm, hJab]
  set r := b - c • a - c • J a with hr
  have har : ⟪a, r⟫_ℂ = 0 := by
    simp only [hr, inner_sub_right, inner_smul_right, haa, haJa, hab]; ring
  have hJar : ⟪J a, r⟫_ℂ = 0 := by
    simp only [hr, inner_sub_right, inner_smul_right, hJaa, hJaJa, hJab]; ring
  have hbr : ⟪b, r⟫_ℂ = 1 / 3 := by
    simp only [hr, inner_sub_right, inner_smul_right, hbb, hba, hbJa]
    linear_combination (-2 : ℂ) * hc
  have hrr : ⟪r, r⟫_ℂ = 1 / 3 := by
    nth_rewrite 1 [hr]
    simp only [inner_sub_left, inner_smul_left, har, hJar, hbr]; ring
  have hrb : ⟪r, b⟫_ℂ = 1 / 3 := by
    rw [← inner_conj_symm, hbr, map_div₀, map_one, map_ofNat]
  have hcc : conj c ≠ 0 := by rwa [map_ne_zero]
  set f := c⁻¹ • r with hf
  have hff : ⟪f, f⟫_ℂ = 1 := by
    rw [hf, inner_smul_left, inner_smul_right, hrr, map_inv₀,
      show (conj c)⁻¹ * (c⁻¹ * (1 / 3)) = (c * conj c)⁻¹ * (1 / 3) by rw [mul_inv]; ring, hc]
    norm_num
  have hfn : ‖f‖ = 1 := by
    have e : ((‖f‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← hff]; exact (inner_self_eq_norm_sq_to_K f).symm
    have e' : ‖f‖ ^ 2 = 1 := by exact_mod_cast e
    nlinarith [norm_nonneg f]
  have haf : ⟪a, f⟫_ℂ = 0 := by rw [hf, inner_smul_right, har, mul_zero]
  have hJaf : ⟪J a, f⟫_ℂ = 0 := by rw [hf, inner_smul_right, hJar, mul_zero]
  refine ⟨f, ⟨ha, hfn, haf, hJaf⟩, ?_⟩
  have hfb : ⟪f, b⟫_ℂ = c := by
    rw [hf, inner_smul_left, hrb, map_inv₀, inv_mul_eq_iff_eq_mul₀ hcc]
    linear_combination (-1 : ℂ) * hc
  have hJfb : ⟪J f, b⟫_ℂ = 0 := by
    have hb' : b = r + c • a + c • J a := by rw [hr]; abel
    have e1 : ⟪J f, r⟫_ℂ = 0 := by
      rw [hf, show J (c⁻¹ • r) = conj c⁻¹ • J r from J.toLinearMap.map_smulₛₗ _ _,
        inner_smul_left, inner_map_self, mul_zero]
    have e2 : ⟪J f, a⟫_ℂ = 0 := by rw [inner_map_swap, hJaf, neg_zero]
    have e3 : ⟪J f, J a⟫_ℂ = 0 := by rw [J.inner_map_map, haf]
    rw [hb', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, e1, e2, e3]
    ring
  funext i
  fin_cases i <;> simp [crd, qframe, bvec, hab, hJab, hfb, hJfb, hcdef]

/-- A pair of roots at angles `(1/3, 1/3)` can be normalized to `a` and `b` with coordinates
`(θ/3)(1, 1, 1, 0)` in a frame `a, f`. -/
theorem exists_normal_frame {x y : V} (hx : x ∈ roots J G ζ) (hy : y ∈ roots J G ζ)
    (h1 : ‖⟪x, y⟫_ℂ‖ ^ 2 = 1 / 3) (h2 : ‖⟪J x, y⟫_ℂ‖ ^ 2 = 1 / 3) :
    ∃ a f b, IsQFrame J a f ∧ a ∈ roots J G ζ ∧ b ∈ roots J G ζ ∧ crd J a f b = bvec := by
  set α := ⟪x, y⟫_ℂ
  set β := ⟪J x, y⟫_ℂ
  have hβ : β ≠ 0 := fun h0 => by simp [h0] at h2
  have hnαβ : ‖α‖ = ‖β‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]
  obtain ⟨u, hu2⟩ := IsAlgClosed.exists_pow_nat_eq (α / β) two_pos
  have hu : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by
      rw [← norm_pow, hu2, norm_div, hnαβ, div_self (norm_ne_zero_iff.mpr hβ)]
    nlinarith [norm_nonneg u]
  have huu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  set γ := conj u * α with hγ
  have hγβ : u * β = γ := by
    have : α = u ^ 2 * β := by rw [hu2]; field_simp
    rw [hγ, this]; linear_combination (-(u * β)) * huu
  have hnγ : ‖γ‖ ^ 2 = 1 / 3 := by rw [hγ, norm_mul, Complex.norm_conj, hu, one_mul, h1]
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hnγ
  set v := (θ / 3) / γ
  have hv : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [norm_div, div_pow, sq_norm_θ3, hnγ]; norm_num
    nlinarith [norm_nonneg v]
  obtain ⟨f, hf, hcb⟩ := exists_frame_of_inner (J := J) (a := u • x) (b := v • y)
    (by rw [norm_smul, hu, norm_of_mem_roots hx, one_mul])
    (by rw [norm_smul, hv, norm_of_mem_roots hy, one_mul])
    (by
      rw [inner_smul_left, inner_smul_right]
      change conj u * (v * α) = _
      rw [show conj u * (v * α) = v * γ by rw [hγ]; ring]
      exact div_mul_cancel₀ _ hγ0)
    (by
      rw [show J (u • x) = conj u • J x from J.toLinearMap.map_smulₛₗ _ _, inner_smul_left,
        inner_smul_right, Complex.conj_conj]
      change u * (v * β) = _
      rw [show u * (v * β) = v * (u * β) by ring, hγβ]
      exact div_mul_cancel₀ _ hγ0)
  exact ⟨u • x, f, v • y, hf, smul_mem_roots hx hu, smul_mem_roots hy hv, hcb⟩


theorem eq_ω_or_conj {p : V → V} {a : V} (hpa : IsQRoot J p a ζ) (hζ : ζ.re = -1 / 2) :
    ζ = ω ∨ ζ = conj ω := by
  have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hpa.2.1, Complex.normSq_apply] at this; nlinarith
  rw [hζ] at h1
  have h3 := sqrt3_sq
  have : (ζ.im - Real.sqrt 3 / 2) * (ζ.im + Real.sqrt 3 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; exact Complex.ext (by rw [hζ, ω_re]) (by rw [ω_im]; linarith)
  · right; exact Complex.ext (by rw [hζ, Complex.conj_re, ω_re])
      (by rw [Complex.conj_im, ω_im]; linarith)

/-- **Roots of order three in dimension four.** Let `G` be a finite group of unitary maps
commuting with `J`, primitive on `V` as a complex space, `dim_ℂ V = 4`, containing a reflection
with eigenvalue `ζ`, `Re ζ = -1/2`. Then in a suitable quaternionic frame `a, f` the coordinates
of the roots with eigenvalue `ζ` are the unit multiples of the roots of `O₁` or of `O₂`. -/
theorem roots_eq_o1_or_o2 [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗᵢ[ℂ] V)} [Finite G]
    (hG : IsPrimitive (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) (hV : finrank ℂ V = 4)
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) {p : V ≃ₗᵢ[ℂ] V} (hp : p ∈ G) {a₀ : V}
    (hpa : IsQRoot J p a₀ ζ) (hζ : ζ.re = -1 / 2) :
    ∃ a f : V, IsQFrame J a f ∧
      (crd J a f '' roots J G ζ = o1Set ∨ crd J a f '' roots J G ζ = o2Set) := by
  have hR : roots J G ζ = roots J G ω := by
    rcases eq_ω_or_conj hpa hζ with e | e
    · rw [e]
    · rw [e, roots_conj]
  obtain ⟨x, hx, y, hy, h1, h2⟩ := exists_pair_third_third hG (by omega) hGJ hp hpa hζ
  rw [hR] at hx hy ⊢
  obtain ⟨a, f, b, hf, ha, hb, hcb⟩ := exists_normal_frame hx hy h1 h2
  exact ⟨a, f, hf, hf.crd_roots hV hG hGJ ha hb hcb⟩

end OrderThree

end SymplecticReflectionGroup
