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

/-- The pairs `(x, ±o x o⁻¹)`, `x ∈ T`: Cohen's `(T, C₂, c_o)`. -/
noncomputable def signedGraph (o : ℍˣ) : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ cohenT ∧ (p.2 = o * p.1 * o⁻¹ ∨ p.2 = -(o * p.1 * o⁻¹))}
  one_mem' := ⟨cohenT.one_mem, Or.inl (by simp)⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩ ⟨hx', hy'⟩
    refine ⟨cohenT.mul_mem hx hx', ?_⟩
    simp only [Prod.mk_mul_mk] at hy hy' ⊢
    have e : o * x * o⁻¹ * (o * x' * o⁻¹) = o * (x * x') * o⁻¹ := by group
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · left; exact e
    · right; rw [mul_neg, e]
    · right; rw [neg_mul, e]
    · left; rw [neg_mul_neg, e]
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨cohenT.inv_mem hx, ?_⟩
    simp only [Prod.inv_mk] at hy ⊢
    rcases hy with rfl | rfl
    · left; group
    · right; rw [inv_neg]; congr 1; group

theorem swap_mem_signedGraph {o : ℍˣ} (ho : o ∈ cohenO) (ho2 : o ^ 2 = -1) :
    ∀ p ∈ signedGraph o, p.swap ∈ signedGraph o := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := by
    have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
    rw [this]; exact cohenT.mul_mem iu_mem_cohenT iu_mem_cohenT
  have hc : o * o = -1 := by rw [← pow_two, ho2]
  have hci : o⁻¹ * o⁻¹ = -1 := by rw [← mul_inv_rev, hc]; simp
  have hoo : o * (o * x * o⁻¹) * o⁻¹ = x := by
    calc o * (o * x * o⁻¹) * o⁻¹ = (o * o) * x * (o⁻¹ * o⁻¹) := by group
      _ = x := by rw [hc, hci]; simp
  have hxT := (cohenO_normalizes_cohenT ho hx).1
  have hxT' : -(o * x * o⁻¹) ∈ cohenT := by
    rw [show -(o * x * o⁻¹) = -1 * (o * x * o⁻¹) by simp]
    exact cohenT.mul_mem hneg1T hxT
  simp only at hy
  simp only [Prod.swap_prod_mk]
  rcases hy with rfl | rfl
  · exact ⟨hxT, Or.inl hoo.symm⟩
  · refine ⟨hxT', Or.inr ?_⟩
    rw [show o * -(o * x * o⁻¹) * o⁻¹ = -(o * (o * x * o⁻¹) * o⁻¹) by simp, hoo, neg_neg]

/-- The pairs of `T × T`: Cohen's `(T, T, 1)`. -/
noncomputable def tTPairs : Subgroup (ℍˣ × ℍˣ) := cohenT.prod cohenT

theorem swap_mem_tTPairs : ∀ p ∈ tTPairs, p.swap ∈ tTPairs := fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- The pairs `(x, y) ∈ T × T` with `x y ∈ D₂`: Cohen's `(T, D₂, inversion)`. -/
noncomputable def tD2Pairs : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ cohenT ∧ p.2 ∈ cohenT ∧ p.1 * p.2 ∈ dicyclicQ 2}
  one_mem' := ⟨cohenT.one_mem, cohenT.one_mem, by simp⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy, hxy⟩ ⟨hx', hy', hxy'⟩
    refine ⟨cohenT.mul_mem hx hx', cohenT.mul_mem hy hy', ?_⟩
    have hc := commutator_mem_dicyclicQ_two (cohenT.inv_mem hy) hx'
    have := (dicyclicQ 2).mul_mem ((dicyclicQ 2).mul_mem hxy hc) hxy'
    simp only [Prod.mk_mul_mk]
    convert this using 1; group
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    refine ⟨cohenT.inv_mem hx, cohenT.inv_mem hy, ?_⟩
    have := (dicyclicQ 2).inv_mem (cohenO_normalizes_dicyclicTwo (cohenT_le_cohenO hy) hxy)
    simp only [Prod.inv_mk]
    convert this using 1; group

theorem swap_mem_tD2Pairs : ∀ p ∈ tD2Pairs, p.swap ∈ tD2Pairs := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  have := cohenO_normalizes_dicyclicTwo (cohenT_le_cohenO hy) hxy
  simp only [Prod.swap_prod_mk]
  convert this using 1; group

theorem mem_cyclicQ_two_iff {h : ℍˣ} : h ∈ cyclicQ 2 ↔ h = 1 ∨ h = -1 := by
  constructor
  · rintro ⟨c, hc, hz⟩
    refine eq_one_or_neg_one_of_sq (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, hz, pow_two, ← coeComplex_mul, ← pow_two, hc]; rfl
  · rintro (rfl | rfl)
    · exact (cyclicQ 2).one_mem
    · exact ⟨-1, by norm_num, by ext <;> simp⟩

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

/-! ### `K = T`, `H = C₂` -/

section TC2

/-- **Cohen's groups with `K = T`, `H = C₂`** [Coh80, Theorem 2.6, Table I]. If a group of
pairs `A` has first projection `T`, its `H = {h : (h, 1) ∈ A}` is `{±1}`, and `L_α` generates `T`,
then `G(A)` is conjugate to `G(T, C₂, c_{o₀})`, `o₀ = (i + j)/√2`. -/
theorem conj_signedGraph_of_cohenT {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h = 1 ∨ h = -1)
    (hgen : cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraph o₀u)
        (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  classical
  have hmemT : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenT := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hmemT2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ cohenT := fun h => hmemT (hA _ h)
  have hm1 : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A := (hH _).mpr (Or.inr rfl)
  have h1m : ((1 : ℍˣ), (-1 : ℍˣ)) ∈ A := hA _ hm1
  have hsign : ∀ {x y : ℍˣ}, (x, y) ∈ A → (x, -y) ∈ A := fun h => by
    have := A.mul_mem h h1m; simpa using this
  have hY : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y' = y ∨ y' = -y := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    have h1' : (y⁻¹ * y', (1 : ℍˣ)) ∈ A := hA _ h1
    rcases (hH _).mp h1' with h2 | h2
    · left; exact (inv_mul_eq_one.mp h2).symm
    · right
      have : y' = y * (y⁻¹ * y') := by group
      rw [this, h2]; simp
  have hex : ∀ x ∈ cohenT, ∃ y, (x, y) ∈ A := by
    intro x hx
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := hmemT hm1
  have hiu2 : iu * iu = -1 := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
  have hju2 : ju * ju = -1 := Units.ext (by rw [Units.val_mul, val_ju]; ext <;> simp)
  -- The images of `i` and `j`.
  have himg : ∀ {x y : ℍˣ}, (x, y) ∈ A → x * x = -1 → x ≠ 1 → x ≠ -1 →
      y ∈ dicyclicQ 2 ∧ y ^ 2 = -1 := by
    intro x y h hx2 hx1 hxm
    have hsq : (-1, y * y) ∈ A := by simpa [hx2] using A.mul_mem h h
    have hy2 : y * y = -1 := by
      rcases hY hm1 hsq with h' | h'
      · exfalso
        rcases eq_one_or_neg_one_of_sq (x := y) (by rw [pow_two, h']) with rfl | rfl
        · exact (hH x).mp h |>.elim hx1 hxm
        · exact (hH x).mp (by simpa using hsign h) |>.elim hx1 hxm
      · exact h'
    refine ⟨mem_dicyclicQ_two_of_re (hmemT2 h) (Or.inl (re_eq_zero_of_mul_self ?_)), by
      rw [pow_two, hy2]⟩
    have := congrArg Units.val hy2; simpa using this
  have hiu1 : iu ≠ 1 := fun h => by
    have := congrArg (fun z : ℍˣ => (z : ℍ).imI) h; simp [val_iu] at this
  have hiu1' : iu ≠ -1 := fun h => by
    have := congrArg (fun z : ℍˣ => (z : ℍ).imI) h; simp [val_iu] at this
  have hju1 : ju ≠ 1 := fun h => by
    have := congrArg (fun z : ℍˣ => (z : ℍ).imJ) h; simp [val_ju] at this
  have hju1' : ju ≠ -1 := fun h => by
    have := congrArg (fun z : ℍˣ => (z : ℍ).imJ) h; simp [val_ju] at this
  obtain ⟨yi, hyi⟩ := hex _ iu_mem_cohenT
  obtain ⟨yj, hyj⟩ := hex _ ju_mem_cohenT
  obtain ⟨hyiD, hyi2⟩ := himg hyi hiu2 hiu1 hiu1'
  obtain ⟨hyjD, hyj2⟩ := himg hyj hju2 hju1 hju1'
  -- `yi` and `yj` anticommute.
  have hanti : yi * yj = -(yj * yi) := by
    have h1 : (iu * ju, yi * yj) ∈ A := by simpa using A.mul_mem hyi hyj
    have h2 : (iu * ju, -(yj * yi)) ∈ A := by
      have h2' : (-1 * (ju * iu), 1 * (yj * yi)) ∈ A := A.mul_mem hm1 (A.mul_mem hyj hyi)
      have e : -1 * (ju * iu) = iu * ju := by rw [iu_mul_ju]; simp
      rw [e, one_mul] at h2'
      exact hsign h2' |> fun h => by simpa using h
    rcases hY h1 h2 with h | h
    · exact h.symm
    · exfalso
      have hc : yi * yj = yj * yi := by rw [neg_inj] at h; exact h.symm
      have hc' : (yi : ℍ) * yj = yj * yi := by have := congrArg Units.val hc; simpa using this
      rcases eq_or_eq_neg_of_comm_six (mem_sixList_of_sq hyiD hyi2)
          (mem_sixList_of_sq hyjD hyj2) hc' with h' | h'
      · have hj : yj = yi := Units.ext h'
        have := A.mul_mem (A.inv_mem hyi) hyj
        rw [hj] at this
        have h3 : (iu⁻¹ * ju, (1 : ℍˣ)) ∈ A := by simpa using this
        rcases (hH _).mp h3 with h4 | h4
        · have hiu : iu = ju := inv_mul_eq_one.mp h4
          have := congrArg (fun z : ℍˣ => (z : ℍ).imI) hiu; simp [val_iu, val_ju] at this
        · have hiu : ju = -iu := by
            have : ju = iu * (iu⁻¹ * ju) := by group
            rw [this, h4]; simp
          have := congrArg (fun z : ℍˣ => (z : ℍ).imI) hiu; simp [val_iu, val_ju] at this
      · have hj : yj = -yi := Units.ext (by rw [h']; simp)
        have := A.mul_mem (A.inv_mem hyi) (hsign hyj)
        rw [hj, neg_neg] at this
        have h3 : (iu⁻¹ * ju, (1 : ℍˣ)) ∈ A := by simpa using this
        rcases (hH _).mp h3 with h4 | h4
        · have hiu : iu = ju := inv_mul_eq_one.mp h4
          have := congrArg (fun z : ℍˣ => (z : ℍ).imI) hiu; simp [val_iu, val_ju] at this
        · have hiu : ju = -iu := by
            have : ju = iu * (iu⁻¹ * ju) := by group
            rw [this, h4]; simp
          have := congrArg (fun z : ℍˣ => (z : ℍ).imI) hiu; simp [val_iu, val_ju] at this
  obtain ⟨o, ho⟩ := exists_pairMap_eq (mem_pairList (mem_sixList_of_sq hyiD hyi2)
    (mem_sixList_of_sq hyjD hyj2) (by have := congrArg Units.val hanti; simpa using this))
  have hoi : (o : ℍˣ) * iu * (o : ℍˣ)⁻¹ = yi := Units.ext (congrArg Prod.fst ho)
  have hoj : (o : ℍˣ) * ju * (o : ℍˣ)⁻¹ = yj := Units.ext (congrArg Prod.snd ho)
  have hoO := o.2
  -- The image of `ω`.
  obtain ⟨yω, hyω⟩ := hex _ ωu_mem_cohenT
  have hyωi : yω * yi * yω⁻¹ = yi * yj ∨ yω * yi * yω⁻¹ = -(yi * yj) := by
    have h1 : (ωu * iu * ωu⁻¹, yω * yi * yω⁻¹) ∈ A := by
      simpa using A.mul_mem (A.mul_mem hyω hyi) (A.inv_mem hyω)
    rw [ωu_conj_iu] at h1
    exact hY (by simpa using A.mul_mem hyi hyj) h1
  set u := ωu⁻¹ * ((o : ℍˣ)⁻¹ * yω * o)
  have huT : u ∈ cohenT := cohenT.mul_mem (cohenT.inv_mem ωu_mem_cohenT)
    (cohenO_normalizes_cohenT hoO (hmemT2 hyω)).2
  have hui : u * iu * u⁻¹ = iu ∨ u * iu * u⁻¹ = -iu := by
    have e1 : u * iu * u⁻¹ = ωu⁻¹ * ((o : ℍˣ)⁻¹ * (yω * ((o : ℍˣ) * iu * (o : ℍˣ)⁻¹) * yω⁻¹) * o)
        * ωu := by simp only [u]; group
    have e2 : ωu⁻¹ * ((o : ℍˣ)⁻¹ * (yi * yj) * o) * ωu = iu := by
      rw [← hoi, ← hoj, show (o : ℍˣ)⁻¹ * ((o : ℍˣ) * iu * (o : ℍˣ)⁻¹ * ((o : ℍˣ) * ju *
        (o : ℍˣ)⁻¹)) * o = iu * ju by group, ← ωu_conj_iu]
      group
    rw [e1, hoi]
    rcases hyωi with h | h
    · left; rw [h, e2]
    · right; rw [h, show (o : ℍˣ)⁻¹ * -(yi * yj) * o = -((o : ℍˣ)⁻¹ * (yi * yj) * o) by simp,
        show ωu⁻¹ * -((o : ℍˣ)⁻¹ * (yi * yj) * o) * ωu =
          -(ωu⁻¹ * ((o : ℍˣ)⁻¹ * (yi * yj) * o) * ωu) by simp, e2]
  have huD := mem_dicyclicQ_two_of_conj_iu huT hui
  obtain ⟨d₁, hd₁D, hd₁⟩ := exists_twist_ωu huD
  set p : ℍˣ := (o : ℍˣ) * d₁
  have hpO : p ∈ cohenO := cohenO.mul_mem hoO (cohenT_le_cohenO (dicyclicQ_two_le_cohenT hd₁D))
  -- `(x, p x p⁻¹) ∈ A` on the generators.
  have hgi : (iu, p * iu * p⁻¹) ∈ A := by
    rcases (conj_iu_of_mem_dicyclicQ_two hd₁D).1 with h | h
    · have : p * iu * p⁻¹ = yi := by
        calc p * iu * p⁻¹ = (o : ℍˣ) * (d₁ * iu * d₁⁻¹) * (o : ℍˣ)⁻¹ := by simp only [p]; group
          _ = yi := by rw [h, hoi]
      rw [this]; exact hyi
    · have : p * iu * p⁻¹ = -yi := by
        calc p * iu * p⁻¹ = (o : ℍˣ) * (d₁ * iu * d₁⁻¹) * (o : ℍˣ)⁻¹ := by simp only [p]; group
          _ = -yi := by rw [h, ← hoi]; simp
      rw [this]; exact hsign hyi
  have hgj : (ju, p * ju * p⁻¹) ∈ A := by
    rcases (conj_iu_of_mem_dicyclicQ_two hd₁D).2 with h | h
    · have : p * ju * p⁻¹ = yj := by
        calc p * ju * p⁻¹ = (o : ℍˣ) * (d₁ * ju * d₁⁻¹) * (o : ℍˣ)⁻¹ := by simp only [p]; group
          _ = yj := by rw [h, hoj]
      rw [this]; exact hyj
    · have : p * ju * p⁻¹ = -yj := by
        calc p * ju * p⁻¹ = (o : ℍˣ) * (d₁ * ju * d₁⁻¹) * (o : ℍˣ)⁻¹ := by simp only [p]; group
          _ = -yj := by rw [h, ← hoj]; simp
      rw [this]; exact hsign hyj
  have hgω : (ωu, p * ωu * p⁻¹) ∈ A := by
    have e : p * ωu * p⁻¹ = (o : ℍˣ) * ωu * (ωu⁻¹ * d₁ * ωu * d₁⁻¹) * (o : ℍˣ)⁻¹ := by
      simp only [p]; group
    have hyω' : yω = (o : ℍˣ) * ωu * u * (o : ℍˣ)⁻¹ := by simp only [u]; group
    rcases hd₁ with h | h
    · rw [e, h, ← hyω']; exact hyω
    · rw [e, h, show (o : ℍˣ) * ωu * -u * (o : ℍˣ)⁻¹ = -((o : ℍˣ) * ωu * u * (o : ℍˣ)⁻¹) by simp,
        ← hyω']
      exact hsign hyω
  -- Hence on all of `T`.
  have hgraph : ∀ x ∈ cohenT, (x, p * x * p⁻¹) ∈ A := by
    intro x hx
    rw [cohenT_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact hgi
      · exact hgj
      · exact hgω
    | one => rw [show p * 1 * p⁻¹ = 1 by group]; exact A.one_mem
    | mul y z _ _ hy hz =>
      have := A.mul_mem hy hz
      rw [show p * (y * z) * p⁻¹ = p * y * p⁻¹ * (p * z * p⁻¹) by group]
      exact this
    | inv y _ hy =>
      have := A.inv_mem hy
      rw [show p * y⁻¹ * p⁻¹ = (p * y * p⁻¹)⁻¹ by group]
      exact this
  have hAeq : A = signedGraph p := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have hxT := hmemT h
      exact ⟨hxT, hY (hgraph x hxT) h⟩
    · rintro ⟨hxT, hy | hy⟩
      · simp only at hy; rw [hy]; exact hgraph x hxT
      · simp only at hy; rw [hy]; exact hsign (hgraph x hxT)
  -- `p² = ±1`.
  have hp2 : p ^ 2 = 1 ∨ p ^ 2 = -1 := by
    refine sq_eq_of_conj_sign hpO fun x hx => ?_
    have hxT' := (cohenO_normalizes_cohenT hpO hx).1
    have h1 : (p * x * p⁻¹, x) ∈ A := hA _ (hgraph x hx)
    have h2 := hgraph _ hxT'
    rcases hY h2 h1 with h | h
    · left
      calc p ^ 2 * x * (p ^ 2)⁻¹ = p * (p * x * p⁻¹) * p⁻¹ := by rw [pow_two]; group
        _ = x := h.symm
    · right
      calc p ^ 2 * x * (p ^ 2)⁻¹ = p * (p * x * p⁻¹) * p⁻¹ := by rw [pow_two]; group
        _ = -x := (neg_eq_iff_eq_neg.mpr h).symm
  -- `p ∉ T`.
  have hpT : p ∉ cohenT := by
    intro hpT
    have hle : Subgroup.closure {x | (x, x⁻¹) ∈ A} ≤ dicyclicQ 2 := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [hAeq] at hx
      obtain ⟨hxT, hx'⟩ := hx
      exact mem_dicyclicQ_two_of_conj_inv_sign hpT hp2 hxT hx'
    have : Finite (dicyclicQ 2) := Nat.finite_of_card_ne_zero (by rw [card_dicyclicQ_two]; omega)
    have := Subgroup.card_le_of_le (hgen.trans hle)
    rw [card_cohenT, card_dicyclicQ_two] at this
    omega
  have hp2' : p ^ 2 = -1 := by
    rcases hp2 with h | h
    · rcases eq_one_or_neg_one_of_sq h with h' | h'
      · exact absurd (h' ▸ cohenT.one_mem) hpT
      · exact absurd (h' ▸ hneg1T) hpT
    · exact h
  obtain ⟨q, hqO, hpq⟩ := exists_conj_o₀ hpO hpT hp2'
  have hq1 : ‖(q : ℍ)‖ = 1 := norm_eq_one_of_finite hqO
  have hAeq' : A = (signedGraph o₀u).map (conjPair q q) := by
    rw [hAeq]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hxT, hy⟩
      refine ⟨(q⁻¹ * x * q, q⁻¹ * y * q), ⟨(cohenO_normalizes_cohenT hqO hxT).2, ?_⟩, ?_⟩
      · simp only at hy ⊢
        rcases hy with rfl | rfl
        · left; rw [hpq]; group
        · right; rw [hpq]; simp only [mul_neg, neg_mul]; congr 1; group
      · rw [conjPair_apply]; ext <;> simp only <;> group
    · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy⟩
      rw [conjPair_apply, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨(cohenO_normalizes_cohenT hqO hx').1, ?_⟩
      simp only at hy' ⊢
      rcases hy' with rfl | rfl
      · left; rw [hpq]; group
      · right; rw [hpq]; simp only [mul_neg, neg_mul]; congr 1; group
  have hG' := swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq
  have hu : ((q⁻¹ * q, q⁻¹ * q) : ℍˣ × ℍˣ) ∈ signedGraph o₀u := by
    rw [inv_mul_cancel]; exact (signedGraph o₀u).one_mem
  have hA' : ∀ r ∈ (signedGraph o₀u).map (conjPair q q),
      r.swap ∈ (signedGraph o₀u).map (conjPair q q) := hAeq' ▸ hA
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hG' hq1 hq1 hu hA'
  have hwinv : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  refine ⟨w⁻¹, hwinv, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA) hAeq'.symm]
  group

end TC2

/-! ### Proper groups -/

section Proper

/-- **Groups with `-1 ∈ H` are proper.** If `(-1, 1) ∈ A` and `i, j` lie in the first projection
of `A`, then `G(A)` is not complex. -/
theorem not_isComplex_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) (hm : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A)
    (hi : ∃ y, (iu, y) ∈ A) (hj : ∃ y, (ju, y) ∈ A) :
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  rintro ⟨W, hinv, hinf, hsup⟩
  set G := pairGroup J e₁ e₂ A hA
  have hW : ∀ g ∈ G, ∀ v ∈ W, g v ∈ W := fun g hg v hv =>
    hinv _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  obtain ⟨s, hs, hs1, hs2⟩ := exists_diag_mem hfr hA hfin hm
  obtain ⟨yi, hyi⟩ := hi
  obtain ⟨yj, hyj⟩ := hj
  obtain ⟨di, hdi, hdi1, -⟩ := exists_diag_mem hfr hA hfin hyi
  obtain ⟨dj, hdj, hdj1, -⟩ := exists_diag_mem hfr hA hfin hyj
  obtain ⟨t, ht, ht1, ht2⟩ := exists_swap_mem hfr hA
  simp only [Units.val_one, J.one_qsmul, Units.val_neg] at hs1 hs2
  -- `U = {q : q e₁ ∈ W}` is a right ideal.
  set U : Set ℍ := {q | J.qsmul q e₁ ∈ W}
  have hUadd : ∀ q q', q ∈ U → q' ∈ U → q + q' ∈ U := fun q q' hq hq' => by
    simp only [U, Set.mem_ofPred_eq, J.add_qsmul] at hq hq' ⊢; exact W.add_mem hq hq'
  have hUsmul : ∀ (c : ℂ) q, q ∈ U → (c : ℍ) * q ∈ U := fun c q hq => by
    simp only [U, Set.mem_ofPred_eq, J.mul_qsmul, J.coe_qsmul] at hq ⊢; exact W.smul_mem c hq
  have hUright : ∀ (d : V ≃ₗᵢ[ℂ] V), d ∈ G → ∀ x : ℍ, d e₁ = J.qsmul x e₁ →
      ∀ q, q ∈ U → q * x ∈ U := fun d hd x hdx q hq => by
    have := hW d hd _ hq
    rwa [J.map_qsmul d hd.1, hdx, ← J.mul_qsmul] at this
  have hUi : ∀ q, q ∈ U → q * (iu : ℍ) ∈ U := hUright di hdi _ hdi1
  have hUj : ∀ q, q ∈ U → q * (ju : ℍ) ∈ U := hUright dj hdj _ hdj1
  have hUmul : ∀ q h, q ∈ U → q * h ∈ U := by
    intro q h hq
    have e : q * h = ((h.re : ℂ) : ℍ) * q + ((h.imI : ℂ) : ℍ) * (q * iu) +
        ((h.imJ : ℂ) : ℍ) * (q * ju) + ((h.imK : ℂ) : ℍ) * (q * iu * ju) := by
      rw [val_iu, val_ju]; ext <;> simp <;> ring
    rw [e]
    exact hUadd _ _ (hUadd _ _ (hUadd _ _ (hUsmul _ _ hq) (hUsmul _ _ (hUi _ hq)))
      (hUsmul _ _ (hUj _ hq))) (hUsmul _ _ (hUj _ (hUi _ hq)))
  have hUall : ∀ a, a ∈ U → a ≠ 0 → ∀ q, q ∈ U := fun a ha ha0 q => by
    have := hUmul a (a⁻¹ * q) ha
    rwa [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
  -- The two components of a vector of `W`.
  have h2 : ∀ q : ℍ, J.qsmul ((2 : ℂ) : ℍ) (J.qsmul q e₁) ∈ W → q ∈ U := fun q h => by
    have := W.smul_mem (2⁻¹ : ℂ) (by rwa [J.coe_qsmul] at h)
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  have hcomp : ∀ v ∈ W, J.frameCoeff ![e₁, e₂] 0 v ∈ U ∧ J.frameCoeff ![e₁, e₂] 1 v ∈ U := by
    intro v hv
    set a := J.frameCoeff ![e₁, e₂] 0 v
    set b := J.frameCoeff ![e₁, e₂] 1 v
    have hv' : v = J.qsmul a e₁ + J.qsmul b e₂ := eq_qsmul_add_qsmul hfr v
    have hsv : s v = J.qsmul (-a) e₁ + J.qsmul b e₂ := by
      rw [hv', map_add, J.map_qsmul s hs.1, J.map_qsmul s hs.1, hs1, hs2, ← J.mul_qsmul]
      simp
    have hsW := hW s hs v hv
    have h22 : ∀ q : ℍ, ((2 : ℂ) : ℍ) * q = q + q := fun q => by
      rw [show ((2 : ℂ) : ℍ) = 2 by
        ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
          QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat], two_mul]
    constructor
    · apply h2
      have h3 := W.sub_mem hv hsW
      rw [hsv, hv', show J.qsmul a e₁ + J.qsmul b e₂ - (J.qsmul (-a) e₁ + J.qsmul b e₂) =
        J.qsmul (a + a) e₁ by rw [J.add_qsmul, J.neg_qsmul]; abel] at h3
      rwa [← J.mul_qsmul, h22]
    · apply h2
      have h3 := W.add_mem hv hsW
      rw [hsv, hv', show J.qsmul a e₁ + J.qsmul b e₂ + (J.qsmul (-a) e₁ + J.qsmul b e₂) =
        J.qsmul (b + b) e₂ by rw [J.add_qsmul, J.neg_qsmul]; abel] at h3
      have h4 := hW t ht _ h3
      rw [J.map_qsmul t ht.1, ht2] at h4
      rwa [← J.mul_qsmul, h22]
  -- `W ≠ 0`, hence `U = ℍ`, hence `W = V`.
  have he₁ : e₁ ≠ 0 := fun h => by
    have := hfr.norm_eq 0; simp [h] at this
  have hWne : W ≠ ⊥ := fun h => by
    rw [h, QuaternionicStructure.mapSubmodule_bot, bot_sup_eq] at hsup
    apply he₁; rw [← Submodule.mem_bot ℂ, hsup]; trivial
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  obtain ⟨ha, hb⟩ := hcomp v hv
  have hU : ∀ q, q ∈ U := by
    by_cases ha0 : J.frameCoeff ![e₁, e₂] 0 v = 0
    · refine hUall _ hb fun hb0 => hv0 ?_
      rw [eq_qsmul_add_qsmul hfr v, ha0, hb0]; simp
    · exact hUall _ ha ha0
  have hWtop : W = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    rw [eq_qsmul_add_qsmul hfr w]
    refine W.add_mem (hU _) ?_
    have := hW t ht _ (hU (J.frameCoeff ![e₁, e₂] 1 w))
    rwa [J.map_qsmul t ht.1, ht1] at this
  rw [hWtop, QuaternionicStructure.mapSubmodule_top, inf_top_eq] at hinf
  exact he₁ (by rw [← Submodule.mem_bot ℂ, ← hinf]; trivial)

/-- **Proper groups for `K ⊇ D₂` and `-1 ∈ H`.** If the first projection `K` of `A` is finite and
contains `i` and `j`, and `(-1, 1) ∈ A`, then `G(A)` is proper. This applies to `K = T, O, I`
with `H = C₂, D₂, T, O, I`. -/
theorem not_isComplex_of_neg_one_mem {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hiK : iu ∈ K)
    (hjK : ju ∈ K) (hm : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A) :
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  have hmemK : ∀ {p : ℍˣ × ℍˣ}, p ∈ A → p.1 ∈ K ∧ p.2 ∈ K := fun {p} h =>
    ⟨hfst ▸ ⟨p, h, rfl⟩, hfst ▸ ⟨p.swap, hA p h, rfl⟩⟩
  have hfin : ∀ p ∈ A, IsOfFinOrder p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmemK hp
    have o1 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.1, h1⟩ : K))
    have o2 := K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨p.2, h2⟩ : K))
    obtain ⟨m, hm, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp o1
    obtain ⟨n, hn, hpn⟩ := isOfFinOrder_iff_pow_eq_one.mp o2
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm hn, Prod.ext ?_ ?_⟩
    · change p.1 ^ (m * n) = 1; rw [pow_mul, show p.1 ^ m = 1 from hpm, one_pow]
    · change p.2 ^ (m * n) = 1; rw [mul_comm, pow_mul, show p.2 ^ n = 1 from hpn, one_pow]
  have hex : ∀ x ∈ K, ∃ y, (x, y) ∈ A := fun x hx => by
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  exact not_isComplex_pairGroup hfr hA hfin hm (hex _ hiK) (hex _ hjK)

end Proper

/-! ### `K = T`, `H = T` and `H = D₂` -/

section TTD2

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **`K = T`, `H = T`.** Then `A = T × T`. -/
theorem mem_iff_of_cohenT_cohenT {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT) (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ cohenT)
    (p : ℍˣ × ℍˣ) : p ∈ A ↔ p.1 ∈ cohenT ∧ p.2 ∈ cohenT := by
  have hmemT : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ cohenT := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  constructor
  · intro h; exact ⟨hmemT h, hmemT (hA p h)⟩
  · rintro ⟨h1, h2⟩
    rw [← hfst] at h1
    obtain ⟨q, hq, hq1⟩ := h1
    have hq2 := hmemT (hA q hq)
    have h3 : ((1 : ℍˣ), q.2⁻¹ * p.2) ∈ A := hA _ ((hH _).mpr (cohenT.mul_mem (cohenT.inv_mem hq2) h2))
    have := A.mul_mem hq h3
    convert this using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, mul_one]; exact hq1.symm
    · simp

/-- **`K = T`, `H = D₂`** [Coh80, Remark 2.5]. Then `α` is the inversion of `T / D₂`, that is,
`A = {(x, y) ∈ T × T : x y ∈ D₂}`. -/
theorem mem_iff_of_cohenT_dicyclicQ_two {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ dicyclicQ 2)
    (hgen : cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) (p : ℍˣ × ℍˣ) :
    p ∈ A ↔ p.1 ∈ cohenT ∧ p.2 ∈ cohenT ∧ p.1 * p.2 ∈ dicyclicQ 2 := by
  have hmemT : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ cohenT := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  have hD : ∀ {d}, d ∈ dicyclicQ 2 → d ∈ cohenT := fun h => dicyclicQ_two_le_cohenT h
  have hnorm : ∀ {t d}, t ∈ cohenT → d ∈ dicyclicQ 2 → t * d * t⁻¹ ∈ dicyclicQ 2 :=
    fun ht hd => cohenO_normalizes_dicyclicTwo (cohenT_le_cohenO ht) hd
  have hY : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ dicyclicQ 2 := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact (hH _).mp (hA _ h1)
  -- The `x ∈ T` with some `(x, y) ∈ A`, `x y ∈ D₂`, form a subgroup.
  let S : Subgroup ℍˣ :=
    { carrier := {x | x ∈ cohenT ∧ ∃ y, (x, y) ∈ A ∧ x * y ∈ dicyclicQ 2}
      one_mem' := ⟨cohenT.one_mem, 1, A.one_mem, by simp⟩
      mul_mem' := by
        rintro x x' ⟨hx, y, hy, hxy⟩ ⟨hx', y', hy', hxy'⟩
        refine ⟨cohenT.mul_mem hx hx', y * y', by simpa using A.mul_mem hy hy', ?_⟩
        have hyT : y ∈ cohenT := hmemT (hA _ hy)
        have hc := commutator_mem_dicyclicQ_two (cohenT.inv_mem hyT) hx'
        have := (dicyclicQ 2).mul_mem ((dicyclicQ 2).mul_mem hxy hc) hxy'
        convert this using 1; group
      inv_mem' := by
        rintro x ⟨hx, y, hy, hxy⟩
        refine ⟨cohenT.inv_mem hx, y⁻¹, by simpa using A.inv_mem hy, ?_⟩
        have hyT : y ∈ cohenT := hmemT (hA _ hy)
        have := (dicyclicQ 2).inv_mem (hnorm hyT hxy)
        convert this using 1; group }
  have hTS : cohenT ≤ S := hgen.trans ((Subgroup.closure_le _).mpr fun x hx =>
    ⟨hmemT hx, x⁻¹, hx, by simp⟩)
  constructor
  · intro h
    have h1 := hmemT h
    obtain ⟨-, y, hy, hxy⟩ := hTS h1
    refine ⟨h1, hmemT (hA p h), ?_⟩
    have := (dicyclicQ 2).mul_mem hxy (hY hy (show (p.1, p.2) ∈ A from h))
    convert this using 1; group
  · rintro ⟨h1, h2, h12⟩
    obtain ⟨-, y, hy, hxy⟩ := hTS h1
    have h3 : y⁻¹ * p.2 ∈ dicyclicQ 2 := by
      have := (dicyclicQ 2).mul_mem ((dicyclicQ 2).inv_mem hxy) h12
      convert this using 1; group
    have h4 : ((1 : ℍˣ), y⁻¹ * p.2) ∈ A := hA _ ((hH _).mpr h3)
    have := A.mul_mem hy h4
    convert this using 1
    ext <;> simp

end TTD2

/-! ### Existence -/

section Existence

/-- **Converse of Theorem 2.2 for groups of pairs.** If the first projection `K` of `A` is finite
and generated by the `x` with `(x, x⁻¹) ∈ A`, then `G(A)` is a symplectic reflection group. -/
theorem isSymplecticReflectionGroup_pairGroup [FiniteDimensional ℂ V] {A : Subgroup (ℍˣ × ℍˣ)}
    (hA : ∀ p ∈ A, p.swap ∈ A) {K : Subgroup ℍˣ} [Finite K]
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ A hA) := by
  obtain ⟨H, hN, α, hα, hHK, -, hAeq⟩ := exists_cohenPairs_eq_of A hA K hfst
  have hcl : Subgroup.closure (reflSystem K H α) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨k, hk⟩ -
    have hk' := hgen hk
    have hL : {x | (x, x⁻¹) ∈ A} = K.subtype '' reflSystem K H α := by
      ext x
      constructor
      · intro hx
        have hxK : x ∈ K := hfst ▸ ⟨_, hx, rfl⟩
        refine ⟨⟨x, hxK⟩, ?_, rfl⟩
        rw [← hAeq] at hx
        obtain ⟨_, _, h⟩ := hx
        exact h.symm
      · rintro ⟨y, hy, rfl⟩
        rw [← hAeq]
        exact ⟨y.2, (y⁻¹).2, hy.symm⟩
    rw [hL, ← MonoidHom.map_closure] at hk'
    obtain ⟨y, hy, hyk⟩ := hk'
    have : y = ⟨k, hk⟩ := Subtype.ext hyk
    rwa [← this]
  have := isSymplecticReflectionGroup_cohenGroup hfr hHK hα hcl
  rwa [cohenGroup, pairGroup_congr (hA' := hA) hAeq] at this

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- `L` generates `T` for `c_{o₀}`: it contains `k`, `(1 + i - j + k)/2` and `(1 - i + j + k)/2`. -/
theorem cohenT_le_closure_graphPairs :
    cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ graphPairs o₀u} := by
  set C := Subgroup.closure {x | (x, x⁻¹) ∈ graphPairs o₀u}
  have hs := s2_sq
  have ho₀inv : ((o₀u⁻¹ : ℍˣ) : ℍ) = ⟨0, -s2, -s2, 0⟩ := by
    rw [Units.val_inv_eq_inv_val, show (o₀u : ℍ) = qo₀ from rfl, inv_eq_star_of_normSq normSq_qo₀]
    ext <;> simp [qo₀]
  have hmem : ∀ x : ℍˣ, x ∈ cohenT → ((x⁻¹ : ℍˣ) : ℍ) = qo₀ * x * ⟨0, -s2, -s2, 0⟩ → x ∈ C :=
    fun x hx h => Subgroup.subset_closure (mem_graphPairs.mpr ⟨hx, Units.ext (by
      simp only [Units.val_mul, o₀u, Units.val_mk0] at h ⊢; rw [h, ← ho₀inv]; rfl)⟩)
  have hHur : ∀ q : ℍ, IsHurwitz q → ‖q‖ = 1 → ∀ (h : q ≠ 0), Units.mk0 q h ∈ cohenT :=
    fun q hq hn h => by rw [cohenT_eq_hurwitzUnits]; exact ⟨hq, hn⟩
  set t₁ : ℍ := ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩
  set t₂ : ℍ := ⟨1 / 2, -1 / 2, 1 / 2, 1 / 2⟩
  have hn₁ : Quaternion.normSq t₁ = 1 := by rw [Quaternion.normSq_def']; norm_num [t₁]
  have hn₂ : Quaternion.normSq t₂ = 1 := by rw [Quaternion.normSq_def']; norm_num [t₂]
  set τ₁ : ℍˣ := Units.mk0 t₁ (ne_zero_of_norm (norm_eq_one_of_normSq hn₁))
  set τ₂ : ℍˣ := Units.mk0 t₂ (ne_zero_of_norm (norm_eq_one_of_normSq hn₂))
  have hτ₁T : τ₁ ∈ cohenT := hHur _ ⟨1, 0, 0, -1, 0, by ext <;> simp [t₁]⟩
    (norm_eq_one_of_normSq hn₁) _
  have hτ₂T : τ₂ ∈ cohenT := hHur _ ⟨1, 0, -1, 0, 0, by ext <;> simp [t₂]⟩
    (norm_eq_one_of_normSq hn₂) _
  set ku := iu * ju
  have hkval : (ku : ℍ) = ⟨0, 0, 0, 1⟩ := by
    simp only [ku, Units.val_mul, val_iu, val_ju]; ext <;> simp
  have hkT : ku ∈ cohenT := cohenT.mul_mem iu_mem_cohenT ju_mem_cohenT
  have hkC : ku ∈ C := hmem ku hkT (by
    rw [Units.val_inv_eq_inv_val, hkval, inv_eq_star_of_normSq (by
      rw [Quaternion.normSq_def']; norm_num)]
    ext <;> simp [qo₀]; nlinarith)
  have hτ₁C : τ₁ ∈ C := hmem τ₁ hτ₁T (by
    rw [Units.val_inv_eq_inv_val, show ((τ₁ : ℍˣ) : ℍ) = t₁ from rfl, inv_eq_star_of_normSq hn₁]
    ext <;> simp [qo₀, t₁] <;> nlinarith)
  have hτ₂C : τ₂ ∈ C := hmem τ₂ hτ₂T (by
    rw [Units.val_inv_eq_inv_val, show ((τ₂ : ℍˣ) : ℍ) = t₂ from rfl, inv_eq_star_of_normSq hn₂]
    ext <;> simp [qo₀, t₂] <;> nlinarith)
  -- `ω = τ₂ k`, `τ₁ k τ₁⁻¹ = -j`, `i = j k`.
  have hω : ωu = τ₂ * ku := Units.ext (by
    rw [Units.val_mul, hkval, val_ωu]; simp only [τ₂, Units.val_mk0, t₂]; ext <;> simp <;> norm_num)
  have hj : ju = (τ₁ * ku * τ₁⁻¹)⁻¹ := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mul, hkval, Units.val_inv_eq_inv_val,
      show ((τ₁ : ℍˣ) : ℍ) = t₁ from rfl, inv_eq_star_of_normSq hn₁]
    rw [show t₁ * ⟨0, 0, 0, 1⟩ * star t₁ = ⟨0, 0, -1, 0⟩ by ext <;> simp [t₁] <;> norm_num,
      inv_eq_star_of_normSq (by rw [Quaternion.normSq_def']; norm_num), val_ju]
    ext <;> simp
  have hi : iu = ju * ku := Units.ext (by
    rw [Units.val_mul, hkval, val_iu, val_ju]; ext <;> simp)
  have hjC : ju ∈ C := by rw [hj]; exact C.inv_mem (C.mul_mem (C.mul_mem hτ₁C hkC) (C.inv_mem hτ₁C))
  have hiC : iu ∈ C := by rw [hi]; exact C.mul_mem hjC hkC
  have hωC : ωu ∈ C := by rw [hω]; exact C.mul_mem hτ₂C hkC
  rw [cohenT_eq_closure, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl)
  · exact hiC
  · exact hjC
  · exact hωC

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_graphPairs (o : ℍˣ) : (graphPairs o).map (MonoidHom.fst ℍˣ ℍˣ) = cohenT := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact (mem_graphPairs.mp hp).1
  · intro hx; exact ⟨(x, o * x * o⁻¹), mem_graphPairs.mpr ⟨hx, rfl⟩, rfl⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_signedGraph (o : ℍˣ) : (signedGraph o).map (MonoidHom.fst ℍˣ ℍˣ) = cohenT := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, o * x * o⁻¹), ⟨hx, Or.inl rfl⟩, rfl⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_tTPairs : tTPairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, 1), ⟨hx, cohenT.one_mem⟩, rfl⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_tD2Pairs : tD2Pairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, x⁻¹), ⟨hx, cohenT.inv_mem hx, by simp⟩, rfl⟩

/-- **The four groups with `K = T`** [Coh80, Table I]: `G(T, 1, c_{o₀})`, `G(T, C₂, c_{o₀})`,
`G(T, D₂, inversion)` and `G(T, T, 1)` are symplectic reflection groups. -/
theorem isSymplecticReflectionGroup_cohenT_list [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (graphPairs o₀u)
      (swap_mem_graphPairs o₀u_mem_cohenO o₀u_sq)) ∧
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (signedGraph o₀u)
      (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq)) ∧
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ tD2Pairs swap_mem_tD2Pairs) ∧
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ tTPairs swap_mem_tTPairs) := by
  have hLT : ∀ {A : Subgroup (ℍˣ × ℍˣ)}, (∀ x ∈ cohenT, (x, x⁻¹) ∈ A) →
      cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A} := fun h x hx => Subgroup.subset_closure (h x hx)
  refine ⟨isSymplecticReflectionGroup_pairGroup hfr _ (map_fst_graphPairs _)
    cohenT_le_closure_graphPairs, isSymplecticReflectionGroup_pairGroup hfr _
    (map_fst_signedGraph _) (cohenT_le_closure_graphPairs.trans (Subgroup.closure_mono ?_)),
    isSymplecticReflectionGroup_pairGroup hfr _ map_fst_tD2Pairs (hLT fun x hx =>
      ⟨hx, cohenT.inv_mem hx, by simp⟩),
    isSymplecticReflectionGroup_pairGroup hfr _ map_fst_tTPairs (hLT fun x hx =>
      ⟨hx, cohenT.inv_mem hx⟩)⟩
  intro x hx
  obtain ⟨h1, h2⟩ := mem_graphPairs.mp hx
  exact ⟨h1, Or.inl h2⟩

/-- **Classification for `K = T`** [Coh80, Theorem 2.6, Table I]. Let `A` be a group of pairs
with first projection `T` such that `L` generates `T`. Then `G(A)` is conjugate to
`G(T, 1, c_{o₀})` (complex) or to `G(T, C₂, c_{o₀})`, or `A` is `(T, D₂, inversion)` or
`(T, T, 1)`. -/
theorem classification_cohenT {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenT)
    (hgen : cohenT ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (graphPairs o₀u)
        (swap_mem_graphPairs o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraph o₀u)
        (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    A = tD2Pairs ∨ A = tTPairs := by
  have hmemT : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ cohenT := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  let Hs : Subgroup ℍˣ :=
    { carrier := {h | (h, 1) ∈ A}
      one_mem' := A.one_mem
      mul_mem' := fun ha hb => by simpa using A.mul_mem ha hb
      inv_mem' := fun ha => by simpa using A.inv_mem ha }
  have hHT : Hs ≤ cohenT := fun h hh => hmemT hh
  have hHn : ∀ k ∈ cohenT, ∀ h ∈ Hs, k * h * k⁻¹ ∈ Hs := by
    intro k hk h hh
    rw [← hfst] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    have := A.mul_mem (A.mul_mem hq hh) (A.inv_mem hq)
    change (q.1 * h * q.1⁻¹, 1) ∈ A
    convert this using 1
    refine Prod.ext rfl ?_
    simp
  rcases normal_cohenT hHT hHn with h | h | h | h
  · left
    exact conj_graphPairs_of_cohenT hfr hA hfst (fun x hx => by
      have : x ∈ Hs := hx
      rw [h] at this; exact this) hgen
  · right; left
    exact conj_signedGraph_of_cohenT hfr hA hfst (fun x => by
      change x ∈ Hs ↔ _
      rw [h, mem_cyclicQ_two_iff]) hgen
  · right; right; left
    ext p
    rw [mem_iff_of_cohenT_dicyclicQ_two hA hfst (fun x => by change x ∈ Hs ↔ _; rw [h]) hgen]
    rfl
  · right; right; right
    ext p
    rw [mem_iff_of_cohenT_cohenT hA hfst (fun x => by change x ∈ Hs ↔ _; rw [h])]
    rfl

end Existence

end SymplecticReflectionGroup
