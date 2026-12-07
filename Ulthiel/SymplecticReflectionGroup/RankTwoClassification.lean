module

public import Ulthiel.SymplecticReflectionGroup.RankTwo
public import Ulthiel.SymplecticReflectionGroup.QuaternionAut

/-!
# Towards the classification of the imprimitive groups of rank two

Cohen's Theorem 2.6 lists the proper groups `G(K, H, α)` up to conjugacy [Coh80, Theorem 2.6].
By `SymplecticReflectionGroup.cohen_finite_subgroup` and
`SymplecticReflectionGroup.exists_conj_cohenGroup`, `K` may be taken from Cohen's list
`C_m, D_m, T, O, I`.

This file treats the cyclic case: for `K = C_m` the group `G(K, H, α)` is complex
(`SymplecticReflectionGroup.isComplex_cohenGroup_cyclicQ`), so it is not one of the proper groups
of Theorem 2.6. Moreover, `α` is the inversion if `L_α` generates `K`
(`SymplecticReflectionGroup.eq_inv_of_comm`, [Coh80, Remark 2.5]).

For `K = T` and `H = 1`, every such group with `L_α` generating `T` is conjugate to
`G(T, 1, c_{o₀})`, `o₀ = (i + j)/√2` (`SymplecticReflectionGroup.conj_graphPairs_of_cohenT`), and it
is complex (`SymplecticReflectionGroup.isComplex_of_cohenT_one`): the complex subspace
`{a e₁ + (i a o₀⁻¹) e₂ : a ∈ ℍ}` is invariant. Cohen lists this group among the proper groups.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal25] S. Waldron, *An elementary classification of the quaternionic reflection groups of rank
  two*, arXiv:2509.01849, 2025.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}

/-- Being complex is invariant under conjugation by a transformation commuting with `J`. -/
theorem isComplex_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) (hG : ∀ k, g * k * g⁻¹ ∈ G' ↔ k ∈ G)
    (hc : IsComplex J (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨W', hinv, hinf, hsup⟩ := hc
  set e : V ≃ₗ[ℂ] V := g.toLinearEquiv
  have hcomap : ∀ U : Submodule ℂ V, U.comap e.toLinearMap = U.map e.symm.toLinearMap :=
    fun U => (Submodule.map_equiv_eq_comap_symm e.symm U).symm
  have hJ : J.mapSubmodule (W'.comap e.toLinearMap) = (J.mapSubmodule W').comap e.toLinearMap := by
    ext x
    simp only [QuaternionicStructure.mem_mapSubmodule, Submodule.mem_comap]
    change g (J x) ∈ W' ↔ J (g x) ∈ W'
    rw [hgJ]
  refine ⟨W'.comap e.toLinearMap, ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    change g (k v) ∈ W'
    have hm := hinv _ ⟨g * k * g⁻¹, (hG k).mpr hk, rfl⟩
    have : (g * k * g⁻¹) (g v) = g (k v) := by
      simp [LinearIsometryEquiv.coe_mul]
    rw [← this]
    exact hm ⟨g v, hv, rfl⟩
  · rw [hJ, ← Submodule.comap_inf, hinf]
    exact (Submodule.comap_bot _).trans (LinearMap.ker_eq_bot.mpr e.injective)
  · rw [hJ, hcomap, hcomap, ← Submodule.map_sup, hsup, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.symm.surjective

/-- Conjugation by a unit quaternion is conjugation by a quaternion of norm `1`. -/
theorem exists_norm_one_conj (r : ℍˣ) :
    ∃ r' : ℍˣ, ‖(r' : ℍ)‖ = 1 ∧ ∀ K : Subgroup ℍˣ,
      K.map (MulAut.conj r').toMonoidHom = K.map (MulAut.conj r).toMonoidHom := by
  have hr : 0 < ‖(r : ℍ)‖ := norm_pos_iff.mpr r.ne_zero
  have hc : ((‖(r : ℍ)‖⁻¹ : ℝ) : ℍ) ≠ 0 := by
    intro h
    have := congrArg (fun q : ℍ => q.re) h
    simp only [Quaternion.re_coe, Quaternion.re_zero] at this
    exact inv_ne_zero hr.ne' this
  set u : ℍˣ := Units.mk0 _ hc
  have hu : ∀ x : ℍˣ, u * x = x * u := fun x => Units.ext (Quaternion.coe_commutes _ _)
  refine ⟨u * r, ?_, fun K => ?_⟩
  · rw [Units.val_mul, norm_mul]
    simp only [u, Units.val_mk0, Quaternion.norm_coe, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hr.ne'
  · have h : ∀ x : ℍˣ, (u * r) * x * (u * r)⁻¹ = r * x * r⁻¹ := fun x => by
      calc (u * r) * x * (u * r)⁻¹ = u * (r * x * r⁻¹) * u⁻¹ := by group
        _ = (r * x * r⁻¹) * u * u⁻¹ := by rw [hu]
        _ = r * x * r⁻¹ := by group
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h]

/-- The pairs `(x, o x o⁻¹)`, `x ∈ T`: Cohen's `(T, 1, c_o)`. -/
noncomputable def graphPairs (o : ℍˣ) : Subgroup (ℍˣ × ℍˣ) :=
  cohenT.map ((MonoidHom.id ℍˣ).prod (MulAut.conj o).toMonoidHom)

theorem mem_graphPairs {o : ℍˣ} {p : ℍˣ × ℍˣ} :
    p ∈ graphPairs o ↔ p.1 ∈ cohenT ∧ p.2 = o * p.1 * o⁻¹ := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩

theorem swap_mem_graphPairs {o : ℍˣ} (ho : o ∈ cohenO) (ho2 : o ^ 2 = -1) :
    ∀ p ∈ graphPairs o, p.swap ∈ graphPairs o := by
  intro p hp
  rw [mem_graphPairs] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by rw [Prod.fst_swap, h2]; exact (cohenO_normalizes_cohenT ho h1).1, ?_⟩
  rw [Prod.snd_swap, Prod.fst_swap, h2]
  have hc : o * o = -1 := by rw [← pow_two, ho2]
  have hci : o⁻¹ * o⁻¹ = -1 := by rw [← mul_inv_rev, hc]; simp
  calc p.1 = (o * o) * p.1 * (o⁻¹ * o⁻¹) := by rw [hc, hci]; simp
    _ = o * (o * p.1 * o⁻¹) * o⁻¹ := by group

variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])
include hfr

/-- **Cyclic `K`.** For `K = C_m`, the group `G(K, H, α)` is complex. -/
theorem isComplex_cohenGroup_cyclicQ {m : ℕ} {H : Subgroup ℍˣ}
    [(H.subgroupOf (cyclicQ m)).Normal]
    {α : cyclicQ m ⧸ H.subgroupOf (cyclicQ m) →* cyclicQ m ⧸ H.subgroupOf (cyclicQ m)}
    (hα : ∀ q, α (α q) = q) :
    IsComplex J (linMaps (cohenGroup J (cyclicQ m) H e₁ e₂ α hα : Set (V ≃ₗᵢ[ℂ] V))) := by
  refine isComplex_pairGroup hfr _ fun p hp => ?_
  obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩, -⟩ := hp
  exact ⟨a, b, ha, hb⟩

/-- **Groups `G(K, H, α)` with `K` conjugate to `C_m` are complex.** -/
theorem isComplex_cohenGroup_of_conj_cyclicQ {K H : Subgroup ℍˣ} [Finite K]
    [(H.subgroupOf K).Normal] {α : K ⧸ H.subgroupOf K →* K ⧸ H.subgroupOf K}
    (hα : ∀ q, α (α q) = q) {r : ℍˣ} {m : ℕ} (hK : K.map (MulAut.conj r).toMonoidHom = cyclicQ m) :
    IsComplex J (linMaps (cohenGroup J K H e₁ e₂ α hα : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨r', hr', hrr⟩ := exists_norm_one_conj r
  rw [← hrr] at hK
  obtain ⟨H', hN, α', hα', hpairs, w, hw, hwg⟩ := exists_conj_cohenGroup hfr hα hr'
  refine isComplex_of_conj hw hwg (isComplex_pairGroup hfr _ fun p hp => ?_)
  obtain ⟨hx, hy, -⟩ := hp
  rw [hK] at hx hy
  obtain ⟨a, -, ha⟩ := hx
  obtain ⟨b, -, hb⟩ := hy
  exact ⟨a, b, ha, hb⟩

/-! ### `K = T`, `H = 1` -/

section TOne

/-- **Cohen's groups with `K = T`, `H = 1`** [Coh80, Theorem 2.6, Table I]. If a group of
pairs `A` has first projection `T`, contains no `(h, 1)` with `h ≠ 1`, and `L_α` generates `T`,
then `G(A)` is conjugate to `G(T, 1, c_{o₀})`, `o₀ = (i + j)/√2`. -/
theorem conj_graphPairs_of_cohenT {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1)
    (hgen : cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (graphPairs o₀u)
        (swap_mem_graphPairs o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  classical
  -- `A` is the graph of an automorphism `φ` of `T`.
  have hmemT : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenT := fun h => hfst ▸ ⟨_, h, rfl⟩
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y = y' := by
    intro x y y' h h'
    have := A.mul_mem (A.inv_mem h) h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using this
    have := hH _ (hA _ h1)
    exact (inv_mul_eq_one.mp this)
  have hex : ∀ x : cohenT, ∃ y : cohenT, ((x : ℍˣ), (y : ℍˣ)) ∈ A := by
    intro x
    have hx : (x : ℍˣ) ∈ A.map (MonoidHom.fst ℍˣ ℍˣ) := by rw [hfst]; exact x.2
    obtain ⟨q, hq, hqx⟩ := hx
    have : q = ((x : ℍˣ), q.2) := Prod.ext hqx rfl
    rw [this] at hq
    exact ⟨⟨q.2, hmemT (hA ((x : ℍˣ), q.2) hq)⟩, hq⟩
  choose φ hφ using hex
  have hφmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => Subtype.ext
    (huniq (hφ (x * y)) (by simpa using A.mul_mem (hφ x) (hφ y)))
  have hφφ : ∀ x, φ (φ x) = x := fun x => Subtype.ext (huniq (hφ (φ x)) (hA _ (hφ x)))
  let Φ : cohenT ≃* cohenT :=
    { toFun := φ, invFun := φ, left_inv := hφφ, right_inv := hφφ, map_mul' := hφmul }
  obtain ⟨o, hoO, ho⟩ := exists_conj_of_mulEquiv_cohenT Φ
  have hφo : ∀ x : cohenT, ((φ x : cohenT) : ℍˣ) = o * x * o⁻¹ := ho
  have ho1 : ‖(o : ℍ)‖ = 1 := norm_eq_one_of_finite hoO
  -- `o² = ±1`.
  have ho2 := sq_eq_of_conj_involutive ho1 fun x hx => by
    have h1 := hφo ⟨x, hx⟩
    have h2 := hφo (φ ⟨x, hx⟩)
    rw [hφφ, h1] at h2
    exact h2.symm
  -- The elements of `L` satisfy `o x o⁻¹ = x⁻¹`.
  have hL : ∀ x, (x, x⁻¹) ∈ A → x ∈ cohenT ∧ o * x * o⁻¹ = x⁻¹ := fun x hx => by
    have hxT := hmemT hx
    refine ⟨hxT, ?_⟩
    rw [← hφo ⟨x, hxT⟩]
    exact (huniq (hφ ⟨x, hxT⟩) hx)
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := by
    have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
    rw [this]; exact cohenT.mul_mem iu_mem_cohenT iu_mem_cohenT
  -- `o ∉ T`.
  have hoT : o ∉ cohenT := by
    intro hoT
    have hle : Subgroup.closure {x | (x, x⁻¹) ∈ A} ≤ dicyclicQ 2 := by
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨hxT, hxo⟩ := hL x hx
      exact mem_dicyclicQ_two_of_conj_inv hoT ho2 hxT hxo
    have : Finite (dicyclicQ 2) := Nat.finite_of_card_ne_zero (by rw [card_dicyclicQ_two]; omega)
    have := Subgroup.card_le_of_le (hgen.trans hle)
    rw [card_cohenT, card_dicyclicQ_two] at this
    omega
  have ho2' : o ^ 2 = -1 := by
    rcases ho2 with h | h
    · rcases eq_one_or_neg_one_of_sq h with rfl | rfl
      · exact absurd cohenT.one_mem hoT
      · exact absurd hneg1T hoT
    · exact h
  obtain ⟨p, hpO, hop⟩ := exists_conj_o₀ hoO hoT ho2'
  have hp1 : ‖(p : ℍ)‖ = 1 := norm_eq_one_of_finite hpO
  -- `A` is the conjugate of the graph of `c_{o₀}`.
  have hAeq : A = (graphPairs o₀u).map (conjPair p p) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hxT := hmemT hxy
      have hy : y = o * x * o⁻¹ := by rw [← hφo ⟨x, hxT⟩]; exact huniq hxy (hφ ⟨x, hxT⟩)
      refine ⟨(p⁻¹ * x * p, o₀u * (p⁻¹ * x * p) * o₀u⁻¹),
        mem_graphPairs.mpr ⟨(cohenO_normalizes_cohenT hpO hxT).2, rfl⟩, ?_⟩
      rw [conjPair_apply, hy, hop]
      ext <;> simp only <;> group
    · rintro ⟨q, hq, hqxy⟩
      obtain ⟨hq1, hq2⟩ := mem_graphPairs.mp hq
      rw [conjPair_apply, Prod.mk.injEq] at hqxy
      obtain ⟨hx, hy⟩ := hqxy
      have hxT : x ∈ cohenT := by rw [← hx]; exact (cohenO_normalizes_cohenT hpO hq1).1
      have : y = o * x * o⁻¹ := by rw [← hy, ← hx, hq2, hop]; group
      rw [this, ← hφo ⟨x, hxT⟩]
      exact hφ ⟨x, hxT⟩
  have hG' := swap_mem_graphPairs o₀u_mem_cohenO o₀u_sq
  have hu : ((p⁻¹ * p, p⁻¹ * p) : ℍˣ × ℍˣ) ∈ graphPairs o₀u := by
    rw [inv_mul_cancel]; exact (graphPairs o₀u).one_mem
  have hA' : ∀ q ∈ (graphPairs o₀u).map (conjPair p p),
      q.swap ∈ (graphPairs o₀u).map (conjPair p p) := hAeq ▸ hA
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hG' hp1 hp1 hu hA'
  have hwinv : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  refine ⟨w⁻¹, hwinv, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA) hAeq.symm]
  group

/-- **The groups `G(T, 1, c_o)` are complex.** If every pair of `A` has the form `(x, o x o⁻¹)`
for a fixed `o` with `o² = -1`, then `G(A)` leaves the complex subspace
`W = {a e₁ + (i a o⁻¹) e₂ : a ∈ ℍ}` invariant, and `V = W ⊕ J W`. -/
theorem isComplex_pairGroup_of_conj {o : ℍˣ} (ho2 : o ^ 2 = -1) {A : Subgroup (ℍˣ × ℍˣ)}
    (hA : ∀ p ∈ A, p.swap ∈ A) (hAo : ∀ p ∈ A, p.2 = o * p.1 * o⁻¹) :
    IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  set I' : ℍ := ((Complex.I : ℂ) : ℍ)
  set oi : ℍ := ((o⁻¹ : ℍˣ) : ℍ)
  have hoo : (o : ℍ) * o = -1 := by have := congrArg Units.val ho2; simpa [pow_two] using this
  have hoi : oi = -(o : ℍ) := by
    simp only [oi, Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, hoo, neg_neg])
  have hII : I' * I' = -1 := by ext <;> simp [I']
  have hjI : qj * I' = -(I' * qj) := by ext <;> simp [I', qj]
  have hIj0 : I' * qj ≠ 0 := by
    intro h; have := congrArg (fun q : ℍ => q.imK) h; simp [I', qj] at this
  have hoi0 : oi ≠ 0 := Units.ne_zero _
  have hcomm : ∀ z : ℂ, (z : ℍ) * I' = I' * z := fun z => coe_mul_comm z Complex.I
  let W : Submodule ℂ V :=
    { carrier := {v | ∃ a : ℍ, v = J.qsmul a e₁ + J.qsmul (I' * a * oi) e₂}
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
        refine ⟨a + a', ?_⟩
        rw [J.add_qsmul, show I' * (a + a') * oi = I' * a * oi + I' * a' * oi by noncomm_ring,
          J.add_qsmul]
        abel
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        refine ⟨(c : ℍ) * a, ?_⟩
        rw [smul_add, ← J.coe_qsmul, ← J.coe_qsmul, ← J.mul_qsmul, ← J.mul_qsmul,
          show (c : ℍ) * (I' * a * oi) = I' * ((c : ℍ) * a) * oi by
            rw [← mul_assoc, ← mul_assoc, hcomm]; noncomm_ring] }
  refine ⟨W, ?_, ?_, ?_⟩
  · -- Invariance.
    rintro _ ⟨g, ⟨hgJ, p, hp, h⟩, rfl⟩
    rintro _ ⟨v, ⟨a, rfl⟩, rfl⟩
    have hp2 : (p.2 : ℍ) = o * p.1 * oi := by rw [hAo p hp]; simp [oi]
    change g (J.qsmul a e₁ + J.qsmul (I' * a * oi) e₂) ∈ W
    rw [map_add, J.map_qsmul g hgJ, J.map_qsmul g hgJ]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ← J.mul_qsmul, ← J.mul_qsmul]
      refine ⟨a * p.1, ?_⟩
      congr 2
      rw [hp2]
      calc I' * a * oi * (o * p.1 * oi) = I' * a * (oi * o) * p.1 * oi := by noncomm_ring
        _ = I' * (a * p.1) * oi := by rw [hoi, neg_mul, hoo, neg_neg]; noncomm_ring
    · rw [h1, h2, ← J.mul_qsmul, ← J.mul_qsmul, add_comm]
      refine ⟨I' * a * oi * p.1, ?_⟩
      congr 2
      rw [hp2]
      calc a * (o * p.1 * oi) = -(a * oi * p.1 * oi) := by rw [hoi]; noncomm_ring
        _ = (I' * I') * a * oi * p.1 * oi := by rw [hII]; noncomm_ring
        _ = I' * (I' * a * oi * p.1) * oi := by noncomm_ring
  · -- `W ∩ J W = 0`.
    refine eq_bot_iff.mpr fun v ⟨hv, hJv⟩ => ?_
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨a', ha'⟩ := (J.mem_mapSubmodule).mp hJv
    rw [map_add, J_eq_qsmul, J_eq_qsmul (J.qsmul (I' * a * oi) e₂), ← J.mul_qsmul,
      ← J.mul_qsmul] at ha'
    obtain ⟨e1, e2⟩ := coeffs_eq hfr ha'
    rw [← e1] at e2
    -- `j i a o⁻¹ = i j a o⁻¹`, so `a = 0`.
    have h1 : qj * (I' * a * oi) = -((I' * qj) * (a * oi)) := by
      calc qj * (I' * a * oi) = (qj * I') * (a * oi) := by noncomm_ring
        _ = _ := by rw [hjI]; noncomm_ring
    have h2 : (I' * qj) * (a * oi) = -((I' * qj) * (a * oi)) := by
      rw [← h1, e2]; noncomm_ring
    have h0 : (I' * qj) * (a * oi) = 0 := by
      have : (2 : ℍ) * ((I' * qj) * (a * oi)) = 0 := by
        rw [two_mul]; nth_rewrite 2 [h2]; simp
      have h20 : (2 : ℍ) ≠ 0 := fun h => by
        have := congrArg (fun q : ℍ => q.re) h
        simp only [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.re_zero] at this
        norm_num at this
      exact (mul_eq_zero.mp this).resolve_left h20
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hIj0
      · exact (mul_eq_zero.mp h).resolve_right hoi0
    simp [ha]
  · -- `W + J W = V`: `2 w = v₁ + J v₂` with `v₁, v₂ ∈ W`.
    refine eq_top_iff.mpr fun w _ => ?_
    set p := J.frameCoeff ![e₁, e₂] 0 w
    set q := J.frameCoeff ![e₁, e₂] 1 w
    have hw : w = J.qsmul p e₁ + J.qsmul q e₂ := eq_qsmul_add_qsmul hfr w
    have hjj : qj * qj = -1 := by ext <;> simp [qj]
    have hjIj : qj * I' * qj = I' := by rw [hjI, neg_mul, mul_assoc, hjj]; noncomm_ring
    have hooi : (o : ℍ) * oi = 1 := by rw [hoi, mul_neg, hoo, neg_neg]
    set a : ℍ := p - I' * q * o
    set a' : ℍ := -(qj * (p + I' * q * o))
    have hv₁ : J.qsmul a e₁ + J.qsmul (I' * a * oi) e₂ ∈ W := ⟨a, rfl⟩
    have hv₂ : J (J.qsmul a' e₁ + J.qsmul (I' * a' * oi) e₂) ∈ J.mapSubmodule W :=
      J.map_mem_mapSubmodule ⟨a', rfl⟩
    have hc1 : a + qj * a' = 2 * p := by
      simp only [a, a']
      rw [mul_neg, ← mul_assoc, hjj]; noncomm_ring
    have hc2 : I' * a * oi + qj * (I' * a' * oi) = 2 * q := by
      simp only [a, a']
      calc I' * (p - I' * q * o) * oi + qj * (I' * -(qj * (p + I' * q * o)) * oi)
          = I' * (p - I' * q * o) * oi - (qj * I' * qj) * (p + I' * q * o) * oi := by
            noncomm_ring
        _ = I' * (p - I' * q * o) * oi - I' * (p + I' * q * o) * oi := by rw [hjIj]
        _ = -(2 : ℍ) * (I' * I') * q * (o * oi) := by noncomm_ring
        _ = 2 * q := by rw [hII, hooi]; noncomm_ring
    have hsum : (J.qsmul a e₁ + J.qsmul (I' * a * oi) e₂) +
        J (J.qsmul a' e₁ + J.qsmul (I' * a' * oi) e₂) = (2 : ℂ) • w := by
      rw [J_eq_qsmul, J.qsmul_add, ← J.mul_qsmul, ← J.mul_qsmul,
        show J.qsmul a e₁ + J.qsmul (I' * a * oi) e₂ +
          (J.qsmul (qj * a') e₁ + J.qsmul (qj * (I' * a' * oi)) e₂) =
          J.qsmul (a + qj * a') e₁ + J.qsmul (I' * a * oi + qj * (I' * a' * oi)) e₂ by
          rw [J.add_qsmul, J.add_qsmul]; abel, hc1, hc2, hw, smul_add, ← J.coe_qsmul,
        ← J.coe_qsmul, ← J.mul_qsmul, ← J.mul_qsmul]
      rfl
    have hmem := Submodule.add_mem_sup hv₁ hv₂
    rw [hsum] at hmem
    have := (W ⊔ J.mapSubmodule W).smul_mem (2⁻¹ : ℂ) hmem
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

/-- **No proper groups with `K = T`, `H = 1`.** Every group `G(T, 1, α)` with `L_α` generating `T`
is complex. Cohen's Table I lists such a group, of order `48`, among the proper groups
[Coh80, Table I]; Waldron shows that it is isomorphic to the complex group `G₁₂`
[Wal25, (4.19)]. -/
theorem isComplex_of_cohenT_one {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1)
    (hgen : cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  obtain ⟨w, hw, hwg⟩ := conj_graphPairs_of_cohenT hfr hA hfst hH hgen
  exact isComplex_of_conj hw hwg (isComplex_pairGroup_of_conj hfr o₀u_sq _
    fun p hp => (mem_graphPairs.mp hp).2)

end TOne

end SymplecticReflectionGroup
