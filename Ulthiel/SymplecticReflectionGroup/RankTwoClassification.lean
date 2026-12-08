module

public import Ulthiel.SymplecticReflectionGroup.RankTwo
public import Ulthiel.SymplecticReflectionGroup.QuaternionIcosahedral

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

/-- The pairs `(x, y) ∈ K × K` with `x y ∈ H`: Cohen's `(K, H, inversion)` for abelian `K / H`. -/
def khPairs (K H : Subgroup ℍˣ) (hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H)
    (hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H) : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 * p.2 ∈ H}
  one_mem' := ⟨K.one_mem, K.one_mem, by simp⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy, hxy⟩ ⟨hx', hy', hxy'⟩
    refine ⟨K.mul_mem hx hx', K.mul_mem hy hy', ?_⟩
    have := H.mul_mem (H.mul_mem hxy (hc _ (K.inv_mem hy) _ hx')) hxy'
    simp only [Prod.mk_mul_mk]
    convert this using 1; group
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    refine ⟨K.inv_mem hx, K.inv_mem hy, ?_⟩
    have := H.inv_mem (hn y hy _ hxy)
    simp only [Prod.inv_mk]
    convert this using 1; group

theorem swap_mem_khPairs {K H : Subgroup ℍˣ}
    {hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H} {hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H} :
    ∀ p ∈ khPairs K H hn hc, p.swap ∈ khPairs K H hn hc := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  have := hn y hy _ hxy
  simp only [Prod.swap_prod_mk]
  convert this using 1; group

theorem map_fst_khPairs {K H : Subgroup ℍˣ}
    {hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H} {hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H} :
    (khPairs K H hn hc).map (MonoidHom.fst ℍˣ ℍˣ) = K := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, x⁻¹), ⟨hx, K.inv_mem hx, by simp⟩, rfl⟩

/-- **Abelian quotients** [Coh80, Remark 2.5]. If `K / H` is abelian and `L` generates `K`, then
`A = {(x, y) ∈ K × K : x y ∈ H}`. -/
theorem eq_khPairs {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {K H : Subgroup ℍˣ}
    (hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H)
    (hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ H)
    (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) : A = khPairs K H hn hc := by
  have hmemK : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ K := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  have hY : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ H := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact (hH _).mp (hA _ h1)
  let S : Subgroup ℍˣ :=
    { carrier := {x | x ∈ K ∧ ∃ y, (x, y) ∈ A ∧ x * y ∈ H}
      one_mem' := ⟨K.one_mem, 1, A.one_mem, by simp⟩
      mul_mem' := by
        rintro x x' ⟨hx, y, hy, hxy⟩ ⟨hx', y', hy', hxy'⟩
        refine ⟨K.mul_mem hx hx', y * y', by simpa using A.mul_mem hy hy', ?_⟩
        have hyK : y ∈ K := hmemK (hA _ hy)
        have := H.mul_mem (H.mul_mem hxy (hc _ (K.inv_mem hyK) _ hx')) hxy'
        convert this using 1; group
      inv_mem' := by
        rintro x ⟨hx, y, hy, hxy⟩
        refine ⟨K.inv_mem hx, y⁻¹, by simpa using A.inv_mem hy, ?_⟩
        have hyK : y ∈ K := hmemK (hA _ hy)
        have := H.inv_mem (hn y hyK _ hxy)
        convert this using 1; group }
  have hKS : K ≤ S := hgen.trans ((Subgroup.closure_le _).mpr fun x hx =>
    ⟨hmemK hx, x⁻¹, hx, by simp⟩)
  ext p
  constructor
  · intro h
    have h1 := hmemK h
    obtain ⟨-, y, hy, hxy⟩ := hKS h1
    refine ⟨h1, hmemK (hA p h), ?_⟩
    have := H.mul_mem hxy (hY hy (show (p.1, p.2) ∈ A from h))
    convert this using 1; group
  · rintro ⟨h1, h2, h12⟩
    obtain ⟨-, y, hy, hxy⟩ := hKS h1
    have h3 : y⁻¹ * p.2 ∈ H := by
      have := H.mul_mem (H.inv_mem hxy) h12
      convert this using 1; group
    have h4 : ((1 : ℍˣ), y⁻¹ * p.2) ∈ A := hA _ ((hH _).mpr h3)
    have := A.mul_mem hy h4
    convert this using 1
    refine Prod.ext ?_ ?_ <;> simp

/-- The pairs `(x, ±o x o⁻¹)`, `x ∈ K`: Cohen's `(K, C₂, c_o)`. -/
def signedGraphK (K : Subgroup ℍˣ) (o : ℍˣ) : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ K ∧ (p.2 = o * p.1 * o⁻¹ ∨ p.2 = -(o * p.1 * o⁻¹))}
  one_mem' := ⟨K.one_mem, Or.inl (by simp)⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩ ⟨hx', hy'⟩
    refine ⟨K.mul_mem hx hx', ?_⟩
    simp only [Prod.mk_mul_mk] at hy hy' ⊢
    have e : o * x * o⁻¹ * (o * x' * o⁻¹) = o * (x * x') * o⁻¹ := by group
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · left; exact e
    · right; rw [mul_neg, e]
    · right; rw [neg_mul, e]
    · left; rw [neg_mul_neg, e]
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨K.inv_mem hx, ?_⟩
    simp only [Prod.inv_mk] at hy ⊢
    rcases hy with rfl | rfl
    · left; group
    · right; rw [inv_neg]; congr 1; group

theorem swap_mem_signedGraphK_one {K : Subgroup ℍˣ} (hm : (-1 : ℍˣ) ∈ K) :
    ∀ p ∈ signedGraphK K 1, p.swap ∈ signedGraphK K 1 := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [one_mul, inv_one, mul_one] at hy
  simp only [Prod.swap_prod_mk]
  rcases hy with rfl | rfl
  · exact ⟨hx, Or.inl (by simp)⟩
  · refine ⟨by rw [show -x = -1 * x by simp]; exact K.mul_mem hm hx, Or.inr (by simp)⟩

/-- `η⁻² = i`. -/
theorem ηu_inv_sq : (ηu⁻¹) ^ 2 = iu := by
  rw [inv_pow]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, pow_two]
  simp only [ηu, Units.val_mk0]
  rw [← coeComplex_mul, ηc_sq, val_iu]
  rw [show ((-Complex.I : ℂ) : ℍ) = -((Complex.I : ℂ) : ℍ) by ext <;> simp, inv_neg]
  rw [show ((Complex.I : ℂ) : ℍ)⁻¹ = ((Complex.I⁻¹ : ℂ) : ℍ) from (coe_inv _).symm,
    Complex.inv_I]
  ext <;> simp

/-- **Squares generate `T`.** If a group of pairs `A` has first projection `O` and `H ≤ T`, then
`(x, y) ∈ A` and `x ∈ T` imply `y ∈ T`. -/
theorem mem_cohenT_of_mem_pairs {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h ∈ cohenT)
    {x y : ℍˣ} (hx : x ∈ cohenT) (h : (x, y) ∈ A) : y ∈ cohenT := by
  have hmemO2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ cohenO := fun h => hfst ▸ ⟨_, hA _ h, rfl⟩
  have hex : ∀ x ∈ cohenO, ∃ y, (x, y) ∈ A := by
    intro x hx
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hωO : ωu ∈ cohenO := cohenT_le_cohenO ωu_mem_cohenT
  let S : Subgroup ℍˣ :=
    { carrier := {x | ∃ y ∈ cohenT, (x, y) ∈ A}
      one_mem' := ⟨1, cohenT.one_mem, A.one_mem⟩
      mul_mem' := fun ⟨y, hy, h⟩ ⟨y', hy', h'⟩ =>
        ⟨y * y', cohenT.mul_mem hy hy', by simpa using A.mul_mem h h'⟩
      inv_mem' := fun ⟨y, hy, h⟩ => ⟨y⁻¹, cohenT.inv_mem hy, by simpa using A.inv_mem h⟩ }
  have hsq : ∀ z ∈ cohenO, z ^ 2 ∈ S := by
    intro z hz
    obtain ⟨w, hw⟩ := hex z hz
    exact ⟨w ^ 2, sq_mem_cohenT (hmemO2 hw), by simpa [pow_two] using A.mul_mem hw hw⟩
  have hTS : cohenT ≤ S := by
    rw [cohenT_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · rw [← ηu_inv_sq]; exact hsq _ (cohenO.inv_mem hηO)
    · have : ju = (ωu⁻¹ * ηu⁻¹ * ωu) ^ 2 := by
        have e1 : (ωu⁻¹ * ηu⁻¹ * ωu) ^ 2 = ωu⁻¹ * (ηu⁻¹) ^ 2 * ωu := by
          simp [pow_two, mul_assoc]
        rw [e1, ηu_inv_sq, ← ωu_conj_ju]; group
      rw [this]; exact hsq _ (cohenO.mul_mem (cohenO.mul_mem (cohenO.inv_mem hωO)
        (cohenO.inv_mem hηO)) hωO)
    · have : ωu = (ωu ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, ωu_pow_three, one_mul]
      rw [this]; exact hsq _ (cohenO.pow_mem hωO 2)
  obtain ⟨y₀, hy₀, h₀⟩ := hTS hx
  have h1 : ((1 : ℍˣ), y₀⁻¹ * y) ∈ A := by simpa using A.mul_mem (A.inv_mem h₀) h
  have h2 := hH _ (hA _ h1)
  have : y = y₀ * (y₀⁻¹ * y) := by group
  rw [this]; exact cohenT.mul_mem hy₀ h2

/-- **Generators of `O`.** A subgroup containing every `x ∈ O \ T` with `x² = -1` contains `O`:
it contains `(j + k)/√2`, `(k - j)/√2`, `(i - j)/√2` and `(i - k)/√2`, hence
`i = (j + k)/√2 · (k - j)/√2`, `ω = (i - j)/√2 · (i - k)/√2`, `j = ω⁻¹ i ω` and
`η = j (j + k)/√2`. -/
theorem cohenO_le_of_sq {C : Subgroup ℍˣ}
    (hmem : ∀ x ∈ cohenO, x ∉ cohenT → (x : ℍ) * x = -1 → x ∈ C) : cohenO ≤ C := by
  have hs := s2_sq
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hHur : ∀ q : ℍ, IsHurwitz q → ‖q‖ = 1 → ∀ (h : q ≠ 0), Units.mk0 q h ∈ cohenT :=
    fun q hq hn h => by rw [cohenT_eq_hurwitzUnits]; exact ⟨hq, hn⟩
  set ta : ℍ := ⟨1 / 2, -1 / 2, 1 / 2, -1 / 2⟩
  set tb : ℍ := ⟨1 / 2, -1 / 2, 1 / 2, 1 / 2⟩
  have hna : ‖ta‖ = 1 := norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num [ta])
  have hnb : ‖tb‖ = 1 := norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num [tb])
  set τa : ℍˣ := Units.mk0 ta (ne_zero_of_norm hna)
  set τb : ℍˣ := Units.mk0 tb (ne_zero_of_norm hnb)
  have hτa : τa ∈ cohenT := hHur _ ⟨1, 0, -1, 0, -1, by ext <;> simp [ta]⟩ hna _
  have hτb : τb ∈ cohenT := hHur _ ⟨1, 0, -1, 0, 0, by ext <;> simp [tb]⟩ hnb _
  set au := τa * ηu
  set bu := τb * ηu
  set xu := ju⁻¹ * ηu
  have hauO : au ∈ cohenO := cohenO.mul_mem (cohenT_le_cohenO hτa) hηO
  have hbuO : bu ∈ cohenO := cohenO.mul_mem (cohenT_le_cohenO hτb) hηO
  have hxuO : xu ∈ cohenO := cohenO.mul_mem (cohenO.inv_mem (cohenT_le_cohenO ju_mem_cohenT)) hηO
  have hjinv : ((ju⁻¹ : ℍˣ) : ℍ) = ⟨0, 0, -1, 0⟩ := by
    rw [val_inv_of_mem_dicyclicQ_two ju_mem_dicyclicQ, val_ju]; ext <;> simp
  have hav : (au : ℍ) = ⟨0, s2, -s2, 0⟩ := by
    simp only [au, Units.val_mul, τa, Units.val_mk0, val_ηu, ta]; ext <;> simp <;> ring
  have hbv : (bu : ℍ) = ⟨0, s2, 0, -s2⟩ := by
    simp only [bu, Units.val_mul, τb, Units.val_mk0, val_ηu, tb]; ext <;> simp <;> ring
  have hxv : (xu : ℍ) = ⟨0, 0, s2, s2⟩ := by
    simp only [xu, Units.val_mul, hjinv, val_ηu]; ext <;> simp
  have hnotT : ∀ t ∈ cohenT, t * ηu ∉ cohenT := fun t ht h =>
    ηu_not_mem_cohenT (by simpa using cohenT.mul_mem (cohenT.inv_mem ht) h)
  set yu := iu * xu
  have hyuO : yu ∈ cohenO := cohenO.mul_mem (cohenT_le_cohenO iu_mem_cohenT) hxuO
  have hyv : (yu : ℍ) = ⟨0, 0, -s2, s2⟩ := by
    simp only [yu, Units.val_mul, hxv, val_iu]; ext <;> simp
  have hyuT : yu ∉ cohenT := by
    have : yu = (iu * ju⁻¹) * ηu := by simp only [yu, xu, mul_assoc]
    rw [this]; exact hnotT _ (cohenT.mul_mem iu_mem_cohenT (cohenT.inv_mem ju_mem_cohenT))
  have haC : au ∈ C := hmem _ hauO (hnotT _ hτa) (by rw [hav]; ext <;> simp; nlinarith)
  have hbC : bu ∈ C := hmem _ hbuO (hnotT _ hτb) (by rw [hbv]; ext <;> simp; nlinarith)
  have hxC : xu ∈ C := hmem _ hxuO (hnotT _ (cohenT.inv_mem ju_mem_cohenT))
    (by rw [hxv]; ext <;> simp; nlinarith)
  have hyC : yu ∈ C := hmem _ hyuO hyuT (by rw [hyv]; ext <;> simp; nlinarith)
  have hiC : iu ∈ C := by
    have : iu = xu * yu := Units.ext (by
      rw [Units.val_mul, hxv, hyv, val_iu]; ext <;> simp; nlinarith)
    rw [this]; exact C.mul_mem hxC hyC
  have hωC : ωu ∈ C := by
    have : ωu = au * bu := Units.ext (by
      rw [Units.val_mul, hav, hbv, val_ωu]; ext <;> simp <;> nlinarith)
    rw [this]; exact C.mul_mem haC hbC
  have hjC : ju ∈ C := by
    have : ju = ωu⁻¹ * iu * ωu := by rw [← ωu_conj_ju]; group
    rw [this]; exact C.mul_mem (C.mul_mem (C.inv_mem hωC) hiC) hωC
  have hηC : ηu ∈ C := by
    have : ηu = ju * xu := by simp [xu]
    rw [this]; exact C.mul_mem hjC hxC
  have hTC : cohenT ≤ C := by
    rw [cohenT_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact hiC
    · exact hjC
    · exact hωC
  rw [cohenO, Subgroup.closure_le]
  rintro x (hx | hx)
  · exact hTC hx
  · rw [Set.mem_singleton_iff.mp hx]; exact hηC


set_option linter.unusedSimpArgs false in
/-- **Automorphisms of `S₃` are inner.** In a group, let `a³ = 1`, `b² = 1` and `b a b⁻¹ = a⁻¹`.
If `α ∈ {a, a⁻¹}` and `β ∈ {b, a b, a⁻¹ b}`, then `α = c a c⁻¹` and `β = c b c⁻¹` for some
`c = bⁿ aᵐ`. -/
theorem s3_conj {G : Type*} [Group G] {a b α β : G} (ha : a ^ 3 = 1) (hb : b ^ 2 = 1)
    (hab : b * a * b⁻¹ = a⁻¹) (hα : α = a ∨ α = a⁻¹) (hβ : β = b ∨ β = a * b ∨ β = a⁻¹ * b) :
    ∃ m < 3, ∃ n < 2, (b ^ n * a ^ m) * a * (b ^ n * a ^ m)⁻¹ = α ∧
      (b ^ n * a ^ m) * b * (b ^ n * a ^ m)⁻¹ = β := by
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hb])
  have haa : a * a = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ, ha])
  have hba : b * a = a⁻¹ * b := by
    calc b * a = b * a * b⁻¹ * b := by group
      _ = _ := by rw [hab]
  have hba' : b * a⁻¹ = a * b := by
    have : b * a⁻¹ * b⁻¹ = a := by
      calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
        _ = a := by rw [hab, inv_inv]
    calc b * a⁻¹ = b * a⁻¹ * b⁻¹ * b := by group
      _ = _ := by rw [this]
  have hbb : b * b = 1 := by rw [← pow_two, hb]
  have haa' : a⁻¹ * a⁻¹ = a := by
    rw [← haa]
    calc (a * a) * (a * a) = a ^ 3 * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a := by rw [ha, one_mul]
  have r1 : ∀ x, b * (a * x) = a⁻¹ * (b * x) := fun x => by rw [← mul_assoc, hba, mul_assoc]
  have r2 : ∀ x, b * (a⁻¹ * x) = a * (b * x) := fun x => by rw [← mul_assoc, hba', mul_assoc]
  have r3 : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hbb, one_mul]
  have r4 : ∀ x, a * (a * x) = a⁻¹ * x := fun x => by rw [← mul_assoc, haa]
  have r5 : ∀ x, a⁻¹ * (a⁻¹ * x) = a * x := fun x => by rw [← mul_assoc, haa']
  rcases hα with h1 | h1 <;> rcases hβ with h2 | h2 | h2 <;> rw [h1, h2]
  · exact ⟨0, by norm_num, 0, by norm_num, by group, by group⟩
  · exact ⟨2, by norm_num, 0, by norm_num, by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel], by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel]⟩
  · exact ⟨1, by norm_num, 0, by norm_num, by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel], by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel]⟩
  · exact ⟨0, by norm_num, 1, by norm_num, by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel], by simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel]⟩
  · refine ⟨1, by norm_num, 1, by norm_num, ?_, ?_⟩ <;> simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel]
  · refine ⟨2, by norm_num, 1, by norm_num, ?_, ?_⟩ <;> simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc,
        r1, r2, r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_inv, mul_inv_cancel, inv_mul_cancel]

set_option linter.unusedSimpArgs false in
/-- In the situation of `s3_conj` with `a ≠ 1`, if `c = bⁿ aᵐ` and `c²` commutes with `b`, then
`c² = 1`. -/
theorem s3_sq {G : Type*} [Group G] {a b : G} (ha : a ^ 3 = 1) (hb : b ^ 2 = 1)
    (hab : b * a * b⁻¹ = a⁻¹) (ha1 : a ≠ 1) {m n : ℕ} (hm : m < 3) (hn : n < 2)
    (h : (b ^ n * a ^ m) ^ 2 * b * ((b ^ n * a ^ m) ^ 2)⁻¹ = b) : (b ^ n * a ^ m) ^ 2 = 1 := by
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hb])
  have haa : a * a = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ, ha])
  have hba : b * a = a⁻¹ * b := by
    calc b * a = b * a * b⁻¹ * b := by group
      _ = _ := by rw [hab]
  have hba' : b * a⁻¹ = a * b := by
    have : b * a⁻¹ * b⁻¹ = a := by
      calc b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
        _ = a := by rw [hab, inv_inv]
    calc b * a⁻¹ = b * a⁻¹ * b⁻¹ * b := by group
      _ = _ := by rw [this]
  have hbb : b * b = 1 := by rw [← pow_two, hb]
  have haa' : a⁻¹ * a⁻¹ = a := by
    rw [← haa]
    calc (a * a) * (a * a) = a ^ 3 * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a := by rw [ha, one_mul]
  have r1 : ∀ x, b * (a * x) = a⁻¹ * (b * x) := fun x => by rw [← mul_assoc, hba, mul_assoc]
  have r2 : ∀ x, b * (a⁻¹ * x) = a * (b * x) := fun x => by rw [← mul_assoc, hba', mul_assoc]
  have r3 : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hbb, one_mul]
  have r4 : ∀ x, a * (a * x) = a⁻¹ * x := fun x => by rw [← mul_assoc, haa]
  have r5 : ∀ x, a⁻¹ * (a⁻¹ * x) = a * x := fun x => by rw [← mul_assoc, haa']
  interval_cases m <;> interval_cases n <;>
    simp only [pow_zero, mul_one, one_mul, pow_one, pow_two, mul_inv_rev, hb', mul_assoc, r1, r2,
      r3, r4, r5, hba, hba', haa, haa', hbb, inv_mul_cancel_left, mul_inv_cancel_left,
      inv_inv, inv_one, mul_inv_cancel, inv_mul_cancel] at h ⊢
  all_goals first
    | exact absurd (mul_right_cancel (h.trans (one_mul b).symm)) ha1
    | exact absurd (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul b).symm))) ha1

/-- The pairs `(x, y) ∈ O × O` with `x⁻¹ y ∈ D₂`: Cohen's `(O, D₂, 1)`. -/
def dPairs : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ cohenO ∧ p.2 ∈ cohenO ∧ p.1⁻¹ * p.2 ∈ dicyclicQ 2}
  one_mem' := ⟨cohenO.one_mem, cohenO.one_mem, by simp⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy, hxy⟩ ⟨hx', hy', hxy'⟩
    refine ⟨cohenO.mul_mem hx hx', cohenO.mul_mem hy hy', ?_⟩
    have := (dicyclicQ 2).mul_mem (cohenO_normalizes_dicyclicTwo (cohenO.inv_mem hx') hxy) hxy'
    simp only [Prod.mk_mul_mk]
    convert this using 1; group
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    refine ⟨cohenO.inv_mem hx, cohenO.inv_mem hy, ?_⟩
    have := cohenO_normalizes_dicyclicTwo hx ((dicyclicQ 2).inv_mem hxy)
    simp only [Prod.inv_mk]
    convert this using 1; group

theorem swap_mem_dPairs : ∀ p ∈ dPairs, p.swap ∈ dPairs := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  change y⁻¹ * x ∈ dicyclicQ 2
  rw [show y⁻¹ * x = (x⁻¹ * y)⁻¹ by group]
  exact (dicyclicQ 2).inv_mem hxy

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

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `H = {±1}` and the pairs with first entry in `T` have second entry in `T`, then there is
`p ∈ O` with `(x, p x p⁻¹) ∈ A` for all `x ∈ T`. -/
theorem exists_conj_mem_of_C2 {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h = 1 ∨ h = -1) (hex : ∀ x ∈ cohenT, ∃ y, (x, y) ∈ A)
    (hT2 : ∀ x y, x ∈ cohenT → (x, y) ∈ A → y ∈ cohenT) :
    ∃ p ∈ cohenO, ∀ x ∈ cohenT, (x, p * x * p⁻¹) ∈ A := by
  classical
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
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := by
    have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
    rw [this]; exact cohenT.mul_mem iu_mem_cohenT iu_mem_cohenT
  have hiu2 : iu * iu = -1 := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
  have hju2 : ju * ju = -1 := Units.ext (by rw [Units.val_mul, val_ju]; ext <;> simp)
  -- The images of `i` and `j`.
  have himg : ∀ {x y : ℍˣ}, x ∈ cohenT → (x, y) ∈ A → x * x = -1 → x ≠ 1 → x ≠ -1 →
      y ∈ dicyclicQ 2 ∧ y ^ 2 = -1 := by
    intro x y hxT h hx2 hx1 hxm
    have hsq : (-1, y * y) ∈ A := by simpa [hx2] using A.mul_mem h h
    have hy2 : y * y = -1 := by
      rcases hY hm1 hsq with h' | h'
      · exfalso
        rcases eq_one_or_neg_one_of_sq (x := y) (by rw [pow_two, h']) with rfl | rfl
        · exact (hH x).mp h |>.elim hx1 hxm
        · exact (hH x).mp (by simpa using hsign h) |>.elim hx1 hxm
      · exact h'
    refine ⟨mem_dicyclicQ_two_of_re (hT2 x y hxT h) (Or.inl (re_eq_zero_of_mul_self ?_)), by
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
  obtain ⟨hyiD, hyi2⟩ := himg iu_mem_cohenT hyi hiu2 hiu1 hiu1'
  obtain ⟨hyjD, hyj2⟩ := himg ju_mem_cohenT hyj hju2 hju1 hju1'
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
    (cohenO_normalizes_cohenT hoO (hT2 _ _ ωu_mem_cohenT hyω)).2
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
  exact ⟨p, hpO, hgraph⟩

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
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := hmemT hm1
  obtain ⟨p, hpO, hgraph⟩ := exists_conj_mem_of_C2 hA hH (fun x hx => by
      rw [← hfst] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q.2, by simpa using hq⟩) (fun x y _ h => hmemT (hA _ h))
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

/-- **A criterion for proper groups.** If `A` contains a pair `(x, y)` with `Re x ≠ Re y`, and the
first projection of `A` contains two elements `a`, `b` which generate `ℍ` as an `ℝ`-algebra, then
`G(A)` is not complex. The element `diag(x, y) + diag(x, y)⁻¹ - 2 Re y` maps `a e₁ + b e₂` to
`2 (Re x - Re y) a e₁`, so every invariant complex subspace is the sum of its intersections with
`ℍ e₁` and `ℍ e₂`. -/
theorem not_isComplex_pairGroup_of_re_ne {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) {x y : ℍˣ} (hxy : (x, y) ∈ A)
    (hre : (x : ℍ).re ≠ (y : ℍ).re) {a b : ℍˣ} (hi : ∃ y, (a, y) ∈ A) (hj : ∃ y, (b, y) ∈ A)
    (hab : ∀ h : ℍ, h ∈ Algebra.adjoin ℝ ({(a : ℍ), (b : ℍ)} : Set ℍ)) :
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) := by
  rintro ⟨W, hinv, hinf, hsup⟩
  set G := pairGroup J e₁ e₂ A hA
  have hW : ∀ g ∈ G, ∀ v ∈ W, g v ∈ W := fun g hg v hv =>
    hinv _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  obtain ⟨s, hs, hs1, hs2⟩ := exists_diag_mem hfr hA hfin hxy
  obtain ⟨s', hs', hs1', hs2'⟩ := exists_diag_mem hfr hA hfin (A.inv_mem hxy)
  obtain ⟨nx, ny⟩ := norm_eq_one_of_mem_pairs hfin hxy
  obtain ⟨yi, hyi⟩ := hi
  obtain ⟨yj, hyj⟩ := hj
  obtain ⟨di, hdi, hdi1, -⟩ := exists_diag_mem hfr hA hfin hyi
  obtain ⟨dj, hdj, hdj1, -⟩ := exists_diag_mem hfr hA hfin hyj
  obtain ⟨t, ht, ht1, ht2⟩ := exists_swap_mem hfr hA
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
  have hUi : ∀ q, q ∈ U → q * (a : ℍ) ∈ U := hUright di hdi _ hdi1
  have hUj : ∀ q, q ∈ U → q * (b : ℍ) ∈ U := hUright dj hdj _ hdj1
  have hUmul' : ∀ h, ∀ q, q ∈ U → q * h ∈ U := by
    intro h
    refine Algebra.adjoin_induction (p := fun h _ => ∀ q, q ∈ U → q * h ∈ U) ?_ ?_ ?_ ?_ (hab h)
    · intro z hz
      rcases hz with rfl | rfl
      · exact hUi
      · exact hUj
    · intro r q hq
      rw [Quaternion.algebraMap_def, ← Quaternion.coe_commutes,
        show ((r : ℝ) : ℍ) = ((r : ℂ) : ℍ) by ext <;> simp]
      exact hUsmul _ _ hq
    · intro z w _ _ hz hw q hq
      rw [mul_add]; exact hUadd _ _ (hz q hq) (hw q hq)
    · intro z w _ _ hz hw q hq
      rw [← mul_assoc]; exact hw _ (hz q hq)
  have hUmul : ∀ q h, q ∈ U → q * h ∈ U := fun q h hq => hUmul' h q hq
  have hUall : ∀ a, a ∈ U → a ≠ 0 → ∀ q, q ∈ U := fun a ha ha0 q => by
    have := hUmul a (a⁻¹ * q) ha
    rwa [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
  -- The two components of a vector of `W`.
  have hreal : ∀ (q : ℍ) (c : ℝ) (w : V), J.qsmul (q * (c : ℍ)) w = (c : ℂ) • J.qsmul q w :=
    fun q c w => by
      rw [← Quaternion.coe_commutes, show ((c : ℝ) : ℍ) = ((c : ℂ) : ℍ) by ext <;> simp,
        J.mul_qsmul, J.coe_qsmul]
  have hinv : ∀ z : ℍˣ, ‖(z : ℍ)‖ = 1 → (z : ℍ) + ((z⁻¹ : ℍˣ) : ℍ) = ((2 * (z : ℍ).re : ℝ) : ℍ) :=
    fun z hz => by
      have hN : Quaternion.normSq (z : ℍ) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hz, one_mul]
      have : ((z⁻¹ : ℍˣ) : ℍ) = star (z : ℍ) := by
        rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq hN]
      rw [this]; ext <;> simp; ring
  set c : ℝ := 2 * (x : ℍ).re - 2 * (y : ℍ).re
  have hc : (c : ℂ) ≠ 0 := by
    have : c ≠ 0 := fun h => hre (by simp only [c] at h; linarith)
    exact_mod_cast this
  have hcomp : ∀ v ∈ W, J.frameCoeff ![e₁, e₂] 0 v ∈ U ∧ J.frameCoeff ![e₁, e₂] 1 v ∈ U := by
    intro v hv
    set a := J.frameCoeff ![e₁, e₂] 0 v
    set b := J.frameCoeff ![e₁, e₂] 1 v
    have hv' : v = J.qsmul a e₁ + J.qsmul b e₂ := eq_qsmul_add_qsmul hfr v
    have hsv : s v + s' v = J.qsmul (a * ((2 * (x : ℍ).re : ℝ) : ℍ)) e₁ +
        J.qsmul (b * ((2 * (y : ℍ).re : ℝ) : ℍ)) e₂ := by
      rw [← hinv x nx, ← hinv y ny, hv']
      simp only [map_add, J.map_qsmul s hs.1, J.map_qsmul s' hs'.1, hs1, hs2, hs1', hs2',
        ← J.mul_qsmul, mul_add, J.add_qsmul]
      simp only [Prod.fst_inv, Prod.snd_inv]
      abel
    have hsum := W.add_mem (hW s hs v hv) (hW s' hs' v hv)
    constructor
    · have h3 := W.sub_mem hsum (W.smul_mem ((2 * (y : ℍ).re : ℝ) : ℂ) hv)
      rw [hsv, hv', smul_add, ← hreal, ← hreal] at h3
      have h4 : J.qsmul (a * ((2 * (x : ℍ).re : ℝ) : ℍ)) e₁ +
          J.qsmul (b * ((2 * (y : ℍ).re : ℝ) : ℍ)) e₂ -
          (J.qsmul (a * ((2 * (y : ℍ).re : ℝ) : ℍ)) e₁ +
          J.qsmul (b * ((2 * (y : ℍ).re : ℝ) : ℍ)) e₂) = (c : ℂ) • J.qsmul a e₁ := by
        rw [← hreal, ← sub_add_sub_comm, sub_self, add_zero, ← J.sub_qsmul, ← mul_sub,
          ← Quaternion.coe_sub]
      rw [h4] at h3
      have := W.smul_mem (c : ℂ)⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · have h3 := W.sub_mem hsum (W.smul_mem ((2 * (x : ℍ).re : ℝ) : ℂ) hv)
      rw [hsv, hv', smul_add, ← hreal, ← hreal] at h3
      have h4 : J.qsmul (a * ((2 * (x : ℍ).re : ℝ) : ℍ)) e₁ +
          J.qsmul (b * ((2 * (y : ℍ).re : ℝ) : ℍ)) e₂ -
          (J.qsmul (a * ((2 * (x : ℍ).re : ℝ) : ℍ)) e₁ +
          J.qsmul (b * ((2 * (x : ℍ).re : ℝ) : ℍ)) e₂) = (-c : ℂ) • J.qsmul b e₂ := by
        rw [← Complex.ofReal_neg, ← hreal, ← sub_add_sub_comm, sub_self, zero_add,
          ← J.sub_qsmul, ← mul_sub, ← Quaternion.coe_sub]
        congr 3; simp only [c]; ring
      rw [h4] at h3
      have h5 := W.smul_mem (-c : ℂ)⁻¹ h3
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc), one_smul] at h5
      have h6 := hW t ht _ h5
      rwa [J.map_qsmul t ht.1, ht2] at h6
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

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] hfr in
/-- `i` and `j` generate `ℍ` as an `ℝ`-algebra. -/
theorem adjoin_iu_ju (h : ℍ) : h ∈ Algebra.adjoin ℝ ({(iu : ℍ), (ju : ℍ)} : Set ℍ) := by
  set S := Algebra.adjoin ℝ ({(iu : ℍ), (ju : ℍ)} : Set ℍ)
  have hi : (iu : ℍ) ∈ S := Algebra.subset_adjoin (by simp)
  have hj : (ju : ℍ) ∈ S := Algebra.subset_adjoin (by simp)
  have hr : ∀ r : ℝ, ((r : ℝ) : ℍ) ∈ S := fun r => by
    rw [← Quaternion.algebraMap_def]; exact S.algebraMap_mem r
  have e : h = (h.re : ℍ) + (h.imI : ℍ) * iu + (h.imJ : ℍ) * ju + (h.imK : ℍ) * (iu * ju) := by
    rw [val_iu, val_ju]; ext <;> simp
  rw [e]
  exact S.add_mem (S.add_mem (S.add_mem (hr _) (S.mul_mem (hr _) hi)) (S.mul_mem (hr _) hj))
    (S.mul_mem (hr _) (S.mul_mem hi hj))

/-- **Groups with `-1 ∈ H` are proper.** If `(-1, 1) ∈ A` and `i, j` lie in the first projection
of `A`, then `G(A)` is not complex. -/
theorem not_isComplex_pairGroup {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfin : ∀ p ∈ A, IsOfFinOrder p) (hm : ((-1 : ℍˣ), (1 : ℍˣ)) ∈ A)
    (hi : ∃ y, (iu, y) ∈ A) (hj : ∃ y, (ju, y) ∈ A) :
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ A hA : Set (V ≃ₗᵢ[ℂ] V))) :=
  not_isComplex_pairGroup_of_re_ne hfr hA hfin hm (by simp; norm_num) hi hj adjoin_iu_ju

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

/-- **Groups `(K, H, inversion)` with `-1 ∈ H`.** If `K` is finite, contains `i, j`, `K / H` is
abelian and `-1 ∈ H`, then `G(K, H, inversion)` is a proper symplectic reflection group. -/
theorem khPairs_proper [FiniteDimensional ℂ V] {K H : Subgroup ℍˣ} [Finite K]
    {hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H} {hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H}
    (hiK : iu ∈ K) (hjK : ju ∈ K) (hm : (-1 : ℍˣ) ∈ H) :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (khPairs K H hn hc) swap_mem_khPairs) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ (khPairs K H hn hc) swap_mem_khPairs :
      Set (V ≃ₗᵢ[ℂ] V))) := by
  have hmK : (-1 : ℍˣ) ∈ K := by
    have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
    rw [this]; exact K.mul_mem hiK hiK
  refine ⟨isSymplecticReflectionGroup_pairGroup hfr _ map_fst_khPairs fun x hx =>
    Subgroup.subset_closure ⟨hx, K.inv_mem hx, by simp⟩,
    not_isComplex_of_neg_one_mem hfr _ map_fst_khPairs hiK hjK ⟨hmK, K.one_mem, by simpa using hm⟩⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- **`K = O`, `H = O` and `H = T`; `K = I`, `H = I`** [Coh80, Table I]. In these cases `K / H` is
abelian, so `A = {(x, y) ∈ K × K : x y ∈ H}`, and the group is a proper symplectic reflection
group. -/
theorem classification_abelian_OI {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K H : Subgroup ℍˣ}
    (hKH : (K = cohenO ∧ H = cohenO) ∨ (K = cohenO ∧ H = cohenT) ∨ (K = cohenI ∧ H = cohenI))
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K) (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ H)
    (hgen : K ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    ∃ (hn : ∀ t ∈ K, ∀ h ∈ H, t * h * t⁻¹ ∈ H) (hc : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ H),
      A = khPairs K H hn hc := by
  have hself : ∀ L : Subgroup ℍˣ, (∀ t ∈ L, ∀ h ∈ L, t * h * t⁻¹ ∈ L) ∧
      (∀ x ∈ L, ∀ y ∈ L, x * y * x⁻¹ * y⁻¹ ∈ L) := fun L =>
    ⟨fun t ht h hh => L.mul_mem (L.mul_mem ht hh) (L.inv_mem ht),
      fun x hx y hy => L.mul_mem (L.mul_mem (L.mul_mem hx hy) (L.inv_mem hx)) (L.inv_mem hy)⟩
  rcases hKH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(hself _).1, (hself _).2, eq_khPairs hA _ _ hfst hH hgen⟩
  · have hn : ∀ t ∈ cohenO, ∀ h ∈ cohenT, t * h * t⁻¹ ∈ cohenT :=
      fun t ht h hh => (cohenO_normalizes_cohenT ht hh).1
    exact ⟨hn, fun x hx y hy => commutator_mem_cohenT hx hy, eq_khPairs hA _ _ hfst hH hgen⟩
  · exact ⟨(hself _).1, (hself _).2, eq_khPairs hA _ _ hfst hH hgen⟩

end Existence

/-! ### `K = O`, `H = C₂` -/

section OC2

/-- **Cohen's groups with `K = O`, `H = C₂`** [Coh80, Theorem 2.6, Table I]. If a group of pairs
`A` has first projection `O` and `H = {±1}`, then `G(A)` is conjugate to `G(O, C₂, 1)`, the group
of the pairs `(x, ±x)`, `x ∈ O`. -/
theorem conj_signedGraphK_of_cohenO {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h = 1 ∨ h = -1) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraphK cohenO 1)
        (swap_mem_signedGraphK_one neg_one_mem_cohenO) ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  classical
  have hmemO : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenO := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hmemO2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ cohenO := fun h => hmemO (hA _ h)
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
  have hex : ∀ x ∈ cohenO, ∃ y, (x, y) ∈ A := by
    intro x hx
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  have hneg1T : (-1 : ℍˣ) ∈ cohenT := by
    have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
    rw [this]; exact cohenT.mul_mem iu_mem_cohenT iu_mem_cohenT
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hωO : ωu ∈ cohenO := cohenT_le_cohenO ωu_mem_cohenT
  have hT2 : ∀ x y, x ∈ cohenT → (x, y) ∈ A → y ∈ cohenT := fun x y hx h =>
    mem_cohenT_of_mem_pairs hA hfst (fun h hh => by
      rcases (hH h).mp hh with rfl | rfl
      · exact cohenT.one_mem
      · exact hneg1T) hx h
  obtain ⟨p, hpO, hgraphT⟩ := exists_conj_mem_of_C2 hA hH
    (fun x hx => hex x (cohenT_le_cohenO hx)) hT2
  -- The image of `η`.
  obtain ⟨yη, hyη⟩ := hex _ hηO
  set z := p⁻¹ * yη * p
  set u := ηu⁻¹ * z
  have huO : u ∈ cohenO := cohenO.mul_mem (cohenO.inv_mem hηO)
    (cohenO.mul_mem (cohenO.mul_mem (cohenO.inv_mem hpO) (hmemO2 hyη)) hpO)
  have hu : ∀ x ∈ cohenT, u * x * u⁻¹ = x ∨ u * x * u⁻¹ = -x := by
    intro x hx
    have hηx : ηu * x * ηu⁻¹ ∈ cohenT := conj_ηu_mem_cohenT hx
    have h1 : (ηu * x * ηu⁻¹, yη * (p * x * p⁻¹) * yη⁻¹) ∈ A := by
      simpa using A.mul_mem (A.mul_mem hyη (hgraphT x hx)) (A.inv_mem hyη)
    have h2 := hgraphT _ hηx
    have e : u * x * u⁻¹ = ηu⁻¹ * (p⁻¹ * (yη * (p * x * p⁻¹) * yη⁻¹) * p) * ηu := by
      simp only [u, z]; group
    rcases hY h2 h1 with h3 | h3 <;> rw [e, h3]
    · left; group
    · right; simp only [mul_neg, neg_mul]; congr 1; group
  have hyηp : (ηu, p * ηu * p⁻¹) ∈ A := by
    rcases eq_one_or_neg_of_conj_sign_cohenT huO hu with h | h
    · have : yη = p * ηu * p⁻¹ := by
        have : z = ηu := by
          calc z = ηu * u := by simp [u]
            _ = ηu := by rw [h, mul_one]
        calc yη = p * z * p⁻¹ := by simp only [z]; group
          _ = _ := by rw [this]
      rw [← this]; exact hyη
    · have : yη = -(p * ηu * p⁻¹) := by
        have : z = -ηu := by
          calc z = ηu * u := by simp [u]
            _ = -ηu := by rw [h]; simp
        calc yη = p * z * p⁻¹ := by simp only [z]; group
          _ = _ := by rw [this]; simp
      have := hsign hyη
      rwa [‹yη = _›, neg_neg] at this
  -- Hence `(x, p x p⁻¹) ∈ A` for all `x ∈ O`.
  have hgraph : ∀ x ∈ cohenO, (x, p * x * p⁻¹) ∈ A := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hgraphT y hy
      · rw [Set.mem_singleton_iff.mp hy]; exact hyηp
    | one => rw [show p * 1 * p⁻¹ = 1 by group]; exact A.one_mem
    | mul y z _ _ hy hz =>
      have := A.mul_mem hy hz
      rw [show p * (y * z) * p⁻¹ = p * y * p⁻¹ * (p * z * p⁻¹) by group]
      exact this
    | inv y _ hy =>
      have := A.inv_mem hy
      rw [show p * y⁻¹ * p⁻¹ = (p * y * p⁻¹)⁻¹ by group]
      exact this
  have hAeq : A = signedGraphK cohenO p := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have hxO := hmemO h
      exact ⟨hxO, hY (hgraph x hxO) h⟩
    · rintro ⟨hxO, hy | hy⟩
      · simp only at hy; rw [hy]; exact hgraph x hxO
      · simp only at hy; rw [hy]; exact hsign (hgraph x hxO)
  -- `p² = ±1`.
  have hp2 : p ^ 2 = 1 ∨ p ^ 2 = -1 := by
    refine sq_eq_of_conj_sign hpO fun x hx => ?_
    have hxO := cohenT_le_cohenO hx
    have hxO' : p * x * p⁻¹ ∈ cohenO := cohenO.mul_mem (cohenO.mul_mem hpO hxO) (cohenO.inv_mem hpO)
    have h1 : (p * x * p⁻¹, x) ∈ A := hA _ (hgraph x hxO)
    have h2 := hgraph _ hxO'
    rcases hY h2 h1 with h | h
    · left
      calc p ^ 2 * x * (p ^ 2)⁻¹ = p * (p * x * p⁻¹) * p⁻¹ := by rw [pow_two]; group
        _ = x := h.symm
    · right
      calc p ^ 2 * x * (p ^ 2)⁻¹ = p * (p * x * p⁻¹) * p⁻¹ := by rw [pow_two]; group
        _ = -x := (neg_eq_iff_eq_neg.mpr h).symm
  -- The move `(x, y) ↦ (x, p y p⁻¹)` from `(O, C₂, 1)`.
  have hpinv : p⁻¹ = p ∨ p⁻¹ = -p := by
    rcases hp2 with h | h
    · left; exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, h])
    · right; exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, h]; simp)
  have hG1 := swap_mem_signedGraphK_one neg_one_mem_cohenO
  have hu' : ((1⁻¹ * p, p⁻¹ * 1) : ℍˣ × ℍˣ) ∈ signedGraphK cohenO 1 := by
    refine ⟨by simpa using hpO, ?_⟩
    simp only [inv_one, one_mul, mul_one]
    rcases hpinv with h | h
    · left; exact h
    · right; exact h
  have hmap : (signedGraphK cohenO 1).map (conjPair 1 p) = A := by
    rw [hAeq]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy⟩
      rw [conjPair_apply, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      simp only [one_mul, inv_one, mul_one] at hy' h1
      subst h1
      refine ⟨hx', ?_⟩
      simp only at hy' ⊢
      rcases hy' with rfl | rfl
      · left; exact h2.symm
      · right; rw [← h2]; simp
    · rintro ⟨hx, hy⟩
      refine ⟨(x, p⁻¹ * y * p), ⟨hx, ?_⟩, ?_⟩
      · simp only at hy ⊢
        rcases hy with rfl | rfl
        · left; group
        · right; simp only [mul_neg, neg_mul]; congr 1; group
      · rw [conjPair_apply]; ext <;> simp only <;> group
  have hp1 : ‖(p : ℍ)‖ = 1 := norm_eq_one_of_finite hpO
  have hA' : ∀ q ∈ (signedGraphK cohenO 1).map (conjPair 1 p),
      q.swap ∈ (signedGraphK cohenO 1).map (conjPair 1 p) := hmap ▸ hA
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hG1 (by simp) hp1 hu' hA'
  have hwinv : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  refine ⟨w⁻¹, hwinv, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA) hmap]
  group

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- For `(O, C₂, 1)`, `L` generates `O`. -/
theorem cohenO_le_closure_signedGraphK :
    cohenO ≤ Subgroup.closure {x | (x, x⁻¹) ∈ signedGraphK cohenO 1} :=
  cohenO_le_of_sq fun x hx _ h =>
    Subgroup.subset_closure ⟨hx, Or.inr (by
      simp only [one_mul, inv_one, mul_one]
      exact Units.ext (by
        rw [Units.val_inv_eq_inv_val, Units.val_neg]
        exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, h, neg_neg])))⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_signedGraphK (K : Subgroup ℍˣ) (o : ℍˣ) :
    (signedGraphK K o).map (MonoidHom.fst ℍˣ ℍˣ) = K := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, o * x * o⁻¹), ⟨hx, Or.inl rfl⟩, rfl⟩

/-- **`G(O, C₂, 1)` is a proper symplectic reflection group.** -/
theorem signedGraphK_cohenO_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (signedGraphK cohenO 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenO)) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ (signedGraphK cohenO 1)
      (swap_mem_signedGraphK_one neg_one_mem_cohenO) : Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨isSymplecticReflectionGroup_pairGroup hfr _ (map_fst_signedGraphK _ _)
      cohenO_le_closure_signedGraphK,
    not_isComplex_of_neg_one_mem hfr _ (map_fst_signedGraphK _ _)
      (cohenT_le_cohenO iu_mem_cohenT) (cohenT_le_cohenO ju_mem_cohenT)
      ⟨neg_one_mem_cohenO, Or.inr (by simp)⟩⟩

end OC2

/-! ### `K = O`, `H = D₂` -/

section OD2

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
instance normal_dicyclicTwo_cohenO : ((dicyclicQ 2).subgroupOf cohenO).Normal :=
  ⟨fun d hd o => by
    rw [Subgroup.mem_subgroupOf] at hd ⊢
    exact cohenO_normalizes_dicyclicTwo o.2 hd⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem neg_one_mem_dicyclicQ_two : (-1 : ℍˣ) ∈ dicyclicQ 2 := by
  have : (-1 : ℍˣ) = iu * iu := Units.ext (by rw [Units.val_mul, val_iu]; ext <;> simp)
  rw [this]; exact (dicyclicQ 2).mul_mem iu_mem_dicyclicQ iu_mem_dicyclicQ

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `A` has first projection `O`, `H = D₂`, and `y ≡ q x q⁻¹ (mod D₂)` holds for some
`(x, y) ∈ A` with `x = ω` and with `x = η`, then `A = {(x, y) : x ∈ O, y ≡ q x q⁻¹ (mod D₂)}`. -/
theorem mem_iff_of_cohenO_dicyclicQ_two {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ dicyclicQ 2) {q : ℍˣ} (hqO : q ∈ cohenO)
    (hω : ∃ y, (ωu, y) ∈ A ∧ (q * ωu * q⁻¹)⁻¹ * y ∈ dicyclicQ 2)
    (hη : ∃ y, (ηu, y) ∈ A ∧ (q * ηu * q⁻¹)⁻¹ * y ∈ dicyclicQ 2) (x y : ℍˣ) :
    (x, y) ∈ A ↔ x ∈ cohenO ∧ (q * x * q⁻¹)⁻¹ * y ∈ dicyclicQ 2 := by
  set D := dicyclicQ 2
  have hmemO : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenO := fun h => hfst ▸ ⟨_, h, rfl⟩
  have h1D : ∀ {d : ℍˣ}, d ∈ D → ((1 : ℍˣ), d) ∈ A := fun hd => hA _ ((hH _).mpr hd)
  have hY : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ D := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact (hH _).mp (hA _ h1)
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hωO : ωu ∈ cohenO := cohenT_le_cohenO ωu_mem_cohenT
  let B : Subgroup ℍˣ :=
    { carrier := {x | x ∈ cohenO ∧ ∃ y, (x, y) ∈ A ∧ (q * x * q⁻¹)⁻¹ * y ∈ D}
      one_mem' := ⟨cohenO.one_mem, 1, A.one_mem, by simp [D.one_mem]⟩
      mul_mem' := by
        rintro x x' ⟨hx, y, hy, hxy⟩ ⟨hx', y', hy', hxy'⟩
        refine ⟨cohenO.mul_mem hx hx', y * y', by simpa using A.mul_mem hy hy', ?_⟩
        have hz : (q * x' * q⁻¹)⁻¹ ∈ cohenO := cohenO.inv_mem (cohenO.mul_mem
          (cohenO.mul_mem hqO hx') (cohenO.inv_mem hqO))
        have := D.mul_mem (cohenO_normalizes_dicyclicTwo hz hxy) hxy'
        convert this using 1; group
      inv_mem' := by
        rintro x ⟨hx, y, hy, hxy⟩
        refine ⟨cohenO.inv_mem hx, y⁻¹, by simpa using A.inv_mem hy, ?_⟩
        have hz : q * x * q⁻¹ ∈ cohenO := cohenO.mul_mem (cohenO.mul_mem hqO hx)
          (cohenO.inv_mem hqO)
        have := cohenO_normalizes_dicyclicTwo hz (D.inv_mem hxy)
        convert this using 1; group }
  have hDB : ∀ d ∈ D, d ∈ B := by
    intro d hd
    have hdO := cohenT_le_cohenO (dicyclicQ_two_le_cohenT hd)
    refine ⟨hdO, 1, hA _ (h1D hd), ?_⟩
    simpa using D.inv_mem (cohenO_normalizes_dicyclicTwo hqO hd)
  have hOB : cohenO ≤ B := by
    have hTB : cohenT ≤ B := by
      rw [cohenT_eq_closure, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact hDB _ iu_mem_dicyclicQ
      · exact hDB _ ju_mem_dicyclicQ
      · exact ⟨hωO, hω⟩
    rw [cohenO, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hTB hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨hηO, hη⟩
  constructor
  · intro h
    obtain ⟨hx, y₀, hy₀, hxy₀⟩ := hOB (hmemO h)
    refine ⟨hx, ?_⟩
    have := D.mul_mem hxy₀ (hY hy₀ h)
    convert this using 1; group
  · rintro ⟨hx, hxy⟩
    obtain ⟨-, y₀, hy₀, hxy₀⟩ := hOB hx
    have h1 : y₀⁻¹ * y ∈ D := by
      have := D.mul_mem (D.inv_mem hxy₀) hxy
      convert this using 1; group
    have := A.mul_mem hy₀ (h1D h1)
    simpa using this

/-- **The move to `(O, D₂, 1)`.** If `q ∈ O`, `q² ∈ D₂` and
`A = {(x, y) : x ∈ O, y ≡ q x q⁻¹ (mod D₂)}`, then `G(A)` is conjugate to `G(O, D₂, 1)`. -/
theorem conj_dPairs_of_mem_iff {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {q : ℍˣ}
    (hqO : q ∈ cohenO) (hq2 : q ^ 2 ∈ dicyclicQ 2)
    (hAiff : ∀ x y : ℍˣ, (x, y) ∈ A ↔ x ∈ cohenO ∧ (q * x * q⁻¹)⁻¹ * y ∈ dicyclicQ 2) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ dPairs swap_mem_dPairs ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  set D := dicyclicQ 2
  -- The move `(x, y) ↦ (x, q y q⁻¹)` from `(O, D₂, 1)`.
  have hmap : dPairs.map (conjPair 1 q) = A := by
    ext ⟨x, y⟩
    rw [hAiff]
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨hx', hy', hxy'⟩, hxy⟩
      rw [conjPair_apply, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      simp only [one_mul, inv_one, mul_one] at h1 h2 hxy' hx' hy'
      subst h1 h2
      refine ⟨hx', ?_⟩
      have := cohenO_normalizes_dicyclicTwo hqO hxy'
      convert this using 1; group
    · rintro ⟨hx, hxy⟩
      have hyO : y ∈ cohenO := by
        have hz : q * x * q⁻¹ ∈ cohenO := cohenO.mul_mem (cohenO.mul_mem hqO hx)
          (cohenO.inv_mem hqO)
        have : y = (q * x * q⁻¹) * ((q * x * q⁻¹)⁻¹ * y) := by group
        rw [this]; exact cohenO.mul_mem hz (cohenT_le_cohenO (dicyclicQ_two_le_cohenT hxy))
      refine ⟨(x, q⁻¹ * y * q), ⟨hx, cohenO.mul_mem (cohenO.mul_mem (cohenO.inv_mem hqO) hyO)
        hqO, ?_⟩, ?_⟩
      · have := cohenO_normalizes_dicyclicTwo (cohenO.inv_mem hqO) hxy
        simp only
        convert this using 1; group
      · rw [conjPair_apply]; ext <;> simp only <;> group
  have hq1 : ‖(q : ℍ)‖ = 1 := norm_eq_one_of_finite hqO
  have hu' : ((1⁻¹ * q, q⁻¹ * 1) : ℍˣ × ℍˣ) ∈ dPairs := by
    refine ⟨by simpa using hqO, by simpa using cohenO.inv_mem hqO, ?_⟩
    have := D.inv_mem hq2
    simp only [inv_one, one_mul, mul_one]
    convert this using 1; group
  have hA' : ∀ p ∈ dPairs.map (conjPair 1 q), p.swap ∈ dPairs.map (conjPair 1 q) := hmap ▸ hA
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr swap_mem_dPairs (by simp) hq1 hu' hA'
  have hwinv : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    change J (w.symm x) = w.symm (J x)
    apply w.injective
    rw [← hw, w.apply_symm_apply, w.apply_symm_apply]
  refine ⟨w⁻¹, hwinv, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA) hmap]
  group


/-- **Cohen's groups with `K = O`, `H = D₂`** [Coh80, Theorem 2.6, Table I]. If a group of pairs
`A` has first projection `O` and `H = D₂`, then `G(A)` is conjugate to `G(O, D₂, 1)`, the group of
the pairs `(x, y) ∈ O × O` with `x⁻¹ y ∈ D₂`. The induced automorphism of `O / D₂ ≅ S₃` is inner,
and swap invariance forces it to be induced by an element whose square lies in `D₂`. -/
theorem conj_dPairs_of_cohenO {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A ↔ h ∈ dicyclicQ 2) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ dPairs swap_mem_dPairs ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  classical
  set D := dicyclicQ 2 with hD
  have hmemO : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenO := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hmemO2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ cohenO := fun h => hmemO (hA _ h)
  have hex : ∀ x ∈ cohenO, ∃ y, (x, y) ∈ A := by
    intro x hx
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  have h1D : ∀ {d : ℍˣ}, d ∈ D → ((1 : ℍˣ), d) ∈ A := fun hd => hA _ ((hH _).mpr hd)
  have hY : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y⁻¹ * y' ∈ D := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact (hH _).mp (hA _ h1)
  have hT2 : ∀ {x y : ℍˣ}, x ∈ cohenT → (x, y) ∈ A → y ∈ cohenT := fun hx h =>
    mem_cohenT_of_mem_pairs hA hfst (fun h hh => dicyclicQ_two_le_cohenT ((hH h).mp hh)) hx h
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hωO : ωu ∈ cohenO := cohenT_le_cohenO ωu_mem_cohenT
  have hiO : iu⁻¹ ∈ cohenO := cohenO.inv_mem (cohenT_le_cohenO iu_mem_cohenT)
  -- The quotient `O / D₂`.
  let π : cohenO →* cohenO ⧸ D.subgroupOf cohenO := QuotientGroup.mk' _
  have hπ : ∀ {x y : ℍˣ} (hx : x ∈ cohenO) (hy : y ∈ cohenO),
      π ⟨x, hx⟩ = π ⟨y, hy⟩ ↔ x⁻¹ * y ∈ D := by
    intro x y hx hy
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    rfl
  have hπ1 : ∀ {x : ℍˣ} (hx : x ∈ cohenO), π ⟨x, hx⟩ = 1 ↔ x ∈ D := by
    intro x hx
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hπmul : ∀ {x y : ℍˣ} (hx : x ∈ cohenO) (hy : y ∈ cohenO),
      π ⟨x * y, cohenO.mul_mem hx hy⟩ = π ⟨x, hx⟩ * π ⟨y, hy⟩ := fun hx hy =>
    map_mul π ⟨_, hx⟩ ⟨_, hy⟩
  have hπinv : ∀ {x : ℍˣ} (hx : x ∈ cohenO), π ⟨x⁻¹, cohenO.inv_mem hx⟩ = (π ⟨x, hx⟩)⁻¹ :=
    fun hx => map_inv π ⟨_, hx⟩
  have hπpow : ∀ {x : ℍˣ} (hx : x ∈ cohenO) (n : ℕ),
      π ⟨x ^ n, cohenO.pow_mem hx n⟩ = (π ⟨x, hx⟩) ^ n := fun hx n => map_pow π ⟨_, hx⟩ n
  set a := π ⟨ωu, hωO⟩ with ha
  set b := π ⟨ηu, hηO⟩ with hb
  have ha3 : a ^ 3 = 1 := by
    rw [ha, ← hπpow, hπ1]; simp only [ωu_pow_three]; exact D.one_mem
  have hb2 : b ^ 2 = 1 := by
    rw [hb, ← hπpow, hπ1]
    have : ηu ^ 2 = iu⁻¹ := by rw [← ηu_inv_sq, inv_pow, inv_inv]
    rw [this]; exact D.inv_mem iu_mem_dicyclicQ
  have hab : b * a * b⁻¹ = a⁻¹ := by
    have e1 : b * a * b⁻¹ = π ⟨ηu * ωu * ηu⁻¹, cohenO.mul_mem (cohenO.mul_mem hηO hωO)
        (cohenO.inv_mem hηO)⟩ := by
      rw [hπmul (cohenO.mul_mem hηO hωO) (cohenO.inv_mem hηO), hπmul hηO hωO, hπinv hηO]
    have e2 : π ⟨ωu ^ 2 * iu⁻¹, cohenO.mul_mem (cohenO.pow_mem hωO 2) hiO⟩ = a ^ 2 := by
      rw [hπmul (cohenO.pow_mem hωO 2) hiO, hπpow hωO, (hπ1 hiO).mpr (D.inv_mem iu_mem_dicyclicQ), mul_one]
    have e3 : a ^ 2 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha3])
    rw [e1]; simp only [ηu_conj_ωu]; rw [e2, e3]
  have ha1 : a ≠ 1 := fun h => ωu_not_mem_dicyclicQ_two ((hπ1 hωO).mp h)
  -- The images of `ω` and `η`.
  obtain ⟨yω, hyω⟩ := hex _ hωO
  have hyωO := hmemO2 hyω
  have hα : π ⟨yω, hyωO⟩ = a ∨ π ⟨yω, hyωO⟩ = a⁻¹ := by
    rcases mem_cosets_dicyclicQ_two (hT2 ωu_mem_cohenT hyω) with h | h | h
    · exfalso
      have := A.mul_mem hyω (A.inv_mem (h1D h))
      simp only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, mul_one, mul_inv_cancel] at this
      exact ωu_not_mem_dicyclicQ_two ((hH _).mp this)
    · left; exact ((hπ hωO hyωO).mpr h).symm
    · right
      rw [← (hπ (cohenO.pow_mem hωO 2) hyωO).mpr h, hπpow hωO]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha3])
  obtain ⟨yη, hyη⟩ := hex _ hηO
  have hyηO := hmemO2 hyη
  have hyηT : yη ∉ cohenT := fun h => ηu_not_mem_cohenT (hT2 h (hA _ hyη))
  have htT : yη * ηu⁻¹ ∈ cohenT := (cohenO_le hyηO).resolve_left hyηT
  have htO := cohenT_le_cohenO htT
  have hβ : π ⟨yη, hyηO⟩ = b ∨ π ⟨yη, hyηO⟩ = a * b ∨ π ⟨yη, hyηO⟩ = a⁻¹ * b := by
    have e : π ⟨yη, hyηO⟩ = π ⟨yη * ηu⁻¹, htO⟩ * b := by
      rw [hb, ← hπmul htO hηO]; congr 2; group
    rw [e]
    rcases mem_cosets_dicyclicQ_two htT with h | h | h
    · left; rw [(hπ1 htO).mpr h, one_mul]
    · right; left; rw [← (hπ hωO htO).mpr h]
    · right; right
      rw [← (hπ (cohenO.pow_mem hωO 2) htO).mpr h, hπpow hωO,
        eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha3] : a ^ 2 * a = 1)]
  obtain ⟨m, hm, n, hn, hca, hcb⟩ := s3_conj ha3 hb2 hab hα hβ
  -- The element `q = ηⁿ ωᵐ` inducing the automorphism.
  set q := ηu ^ n * ωu ^ m with hq
  have hqO : q ∈ cohenO := cohenO.mul_mem (cohenO.pow_mem hηO n) (cohenO.pow_mem hωO m)
  have hc : π ⟨q, hqO⟩ = b ^ n * a ^ m := by
    rw [hπmul (cohenO.pow_mem hηO n) (cohenO.pow_mem hωO m), hπpow hηO, hπpow hωO]
  have hconj : ∀ {x : ℍˣ} (hx : x ∈ cohenO), π ⟨q * x * q⁻¹, cohenO.mul_mem (cohenO.mul_mem hqO hx)
      (cohenO.inv_mem hqO)⟩ = (b ^ n * a ^ m) * π ⟨x, hx⟩ * (b ^ n * a ^ m)⁻¹ := by
    intro x hx
    rw [hπmul (cohenO.mul_mem hqO hx) (cohenO.inv_mem hqO), hπmul hqO hx, hπinv hqO, hc]
  have hAiff := mem_iff_of_cohenO_dicyclicQ_two hA hfst hH hqO
    ⟨yω, hyω, (hπ _ hyωO).mp (by rw [hconj hωO, ← ha, hca])⟩
    ⟨yη, hyη, (hπ _ hyηO).mp (by rw [hconj hηO, ← hb, hcb])⟩
  -- Swap invariance: `q² ∈ D₂`.
  have hq2 : q ^ 2 ∈ D := by
    have h1 := ((hAiff _ _).mp hyη).2
    have h2 := ((hAiff _ _).mp (hA _ hyη)).2
    have hqx : ∀ {x : ℍˣ}, x ∈ cohenO → q * x * q⁻¹ ∈ cohenO := fun hx =>
      cohenO.mul_mem (cohenO.mul_mem hqO hx) (cohenO.inv_mem hqO)
    have e1 := (hπ (hqx hηO) hyηO).mpr h1
    have e2 := (hπ (hqx hyηO) hηO).mpr h2
    rw [hconj hηO] at e1
    rw [hconj hyηO] at e2
    rw [← e1] at e2
    have e3 : (b ^ n * a ^ m) ^ 2 * b * ((b ^ n * a ^ m) ^ 2)⁻¹ = b := by
      rw [← hb] at e2
      calc _ = b ^ n * a ^ m * (b ^ n * a ^ m * b * (b ^ n * a ^ m)⁻¹) * (b ^ n * a ^ m)⁻¹ := by
            rw [pow_two, mul_inv_rev]; group
        _ = b := e2
    have := s3_sq ha3 hb2 hab ha1 hm hn e3
    rw [← hc, ← hπpow hqO, hπ1] at this
    exact this
  exact conj_dPairs_of_mem_iff hfr hA hqO hq2 hAiff

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_dPairs : dPairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx; exact ⟨(x, x), ⟨hx, hx, by simp⟩, rfl⟩

/-- **`G(O, D₂, 1)` is a proper symplectic reflection group.** -/
theorem dPairs_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ dPairs swap_mem_dPairs) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ dPairs swap_mem_dPairs :
      Set (V ≃ₗᵢ[ℂ] V))) := by
  refine ⟨isSymplecticReflectionGroup_pairGroup hfr _ map_fst_dPairs (cohenO_le_of_sq
    fun x hx _ h => Subgroup.subset_closure ⟨hx, cohenO.inv_mem hx, ?_⟩),
    not_isComplex_of_neg_one_mem hfr _ map_fst_dPairs
      (cohenT_le_cohenO iu_mem_cohenT) (cohenT_le_cohenO ju_mem_cohenT)
      ⟨neg_one_mem_cohenO, cohenO.one_mem, by simpa using neg_one_mem_dicyclicQ_two⟩⟩
  have : x⁻¹ * x⁻¹ = -1 := by
    rw [← mul_inv_rev]
    exact inv_eq_of_mul_eq_one_right (Units.ext (by
      rw [Units.val_mul, Units.val_mul, h, Units.val_neg, Units.val_one]; simp))
  simp only
  rw [this]; exact neg_one_mem_dicyclicQ_two

end OD2

/-! ### `K = O`, `H = 1` -/

section OOne

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- `T` has index `2` in `O`. -/
theorem mul_mem_cohenT_iff {x y : ℍˣ} (hx : x ∈ cohenO) (hy : y ∈ cohenO) :
    x * y ∈ cohenT ↔ (x ∈ cohenT ↔ y ∈ cohenT) := by
  constructor
  · intro h
    constructor
    · intro hxT
      have : y = x⁻¹ * (x * y) := by group
      rw [this]; exact cohenT.mul_mem (cohenT.inv_mem hxT) h
    · intro hyT
      have : x = x * y * y⁻¹ := by group
      rw [this]; exact cohenT.mul_mem h (cohenT.inv_mem hyT)
  · intro h
    by_cases hxT : x ∈ cohenT
    · exact cohenT.mul_mem hxT (h.mp hxT)
    · have hyT : y ∉ cohenT := fun hyT => hxT (h.mpr hyT)
      have ht := (cohenO_le hx).resolve_left hxT
      have ht' := (cohenO_le hy).resolve_left hyT
      have : x * y = x * ηu⁻¹ * (ηu * (y * ηu⁻¹) * ηu⁻¹) * ηu ^ 2 := by
        rw [pow_two]; group
      rw [this]
      exact cohenT.mul_mem (cohenT.mul_mem ht (conj_ηu_mem_cohenT ht')) ηu_sq_mem_cohenT

/-- The pairs `(x, o x o⁻¹)`, `x ∈ O`: Cohen's `(O, 1, c_o)`. -/
noncomputable def graphPairsO (o : ℍˣ) : Subgroup (ℍˣ × ℍˣ) :=
  cohenO.map ((MonoidHom.id ℍˣ).prod (MulAut.conj o).toMonoidHom)

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem mem_graphPairsO {o : ℍˣ} {p : ℍˣ × ℍˣ} :
    p ∈ graphPairsO o ↔ p.1 ∈ cohenO ∧ p.2 = o * p.1 * o⁻¹ := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem swap_mem_graphPairsO {o : ℍˣ} (ho : o ∈ cohenO) (ho2 : o ^ 2 = -1) :
    ∀ p ∈ graphPairsO o, p.swap ∈ graphPairsO o := by
  intro p hp
  rw [mem_graphPairsO] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  have h3 : o * p.1 * o⁻¹ ∈ cohenO := cohenO.mul_mem (cohenO.mul_mem ho h1) (cohenO.inv_mem ho)
  refine ⟨by rw [Prod.fst_swap, h2]; exact h3, ?_⟩
  rw [Prod.snd_swap, Prod.fst_swap, h2]
  have hc : o * o = -1 := by rw [← pow_two, ho2]
  have hci : o⁻¹ * o⁻¹ = -1 := by rw [← mul_inv_rev, hc]; simp
  calc p.1 = (o * o) * p.1 * (o⁻¹ * o⁻¹) := by rw [hc, hci]; simp
    _ = o * (o * p.1 * o⁻¹) * o⁻¹ := by group

/-- The pairs `(x, x)`, `x ∈ T`, and `(x, -x)`, `x ∈ O \ T`: Cohen's `(O, 1, σ)` for the
automorphism `σ` of `O` that is the identity on `T` and `-1` on `O \ T`. -/
def sgnPairs : Subgroup (ℍˣ × ℍˣ) where
  carrier := {p | p.1 ∈ cohenO ∧ (p.1 ∈ cohenT → p.2 = p.1) ∧ (p.1 ∉ cohenT → p.2 = -p.1)}
  one_mem' := ⟨cohenO.one_mem, fun _ => rfl, fun h => absurd cohenT.one_mem h⟩
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, h1, h2⟩ ⟨hx', h1', h2'⟩
    simp only at hx h1 h2 hx' h1' h2'
    have hiff := mul_mem_cohenT_iff hx hx'
    refine ⟨cohenO.mul_mem hx hx', ?_, ?_⟩ <;> simp only [Prod.mk_mul_mk] <;>
      by_cases hxT : x ∈ cohenT <;> by_cases hx'T : x' ∈ cohenT
    all_goals first
      | (intro h; rw [h1 hxT, h1' hx'T]; done)
      | (intro h; rw [h1 hxT, h2' hx'T, mul_neg]; done)
      | (intro h; rw [h2 hxT, h1' hx'T, neg_mul]; done)
      | (intro h; rw [h2 hxT, h2' hx'T, neg_mul_neg]; done)
      | (intro h; exfalso; exact h (hiff.mpr (by tauto)))
      | (intro h; exfalso; have := hiff.mp h; tauto)
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, h1, h2⟩
    simp only at hx h1 h2
    refine ⟨cohenO.inv_mem hx, fun h => ?_, fun h => ?_⟩ <;> simp only [Prod.inv_mk] at h ⊢
    · rw [h1 (by simpa using h)]
    · rw [h2 (by simpa using h), inv_neg]

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem swap_mem_sgnPairs : ∀ p ∈ sgnPairs, p.swap ∈ sgnPairs := by
  rintro ⟨x, y⟩ ⟨hx, h1, h2⟩
  simp only at hx h1 h2
  have hm : (-1 : ℍˣ) ∈ cohenT := neg_one_mem_of iu_mem_cohenT
  by_cases hxT : x ∈ cohenT
  · rw [h1 hxT]; exact ⟨hx, fun _ => rfl, fun h => absurd hxT h⟩
  · rw [h2 hxT]
    have hnT : -x ∉ cohenT := fun h => hxT (by simpa using cohenT.mul_mem hm h)
    refine ⟨by simpa using cohenO.mul_mem neg_one_mem_cohenO hx, fun h => absurd h hnT,
      fun _ => by simp⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `A` has `H = 1` and restricts to a group of pairs on `T`, then it contains the pairs
`(x, o x o⁻¹)`, `x ∈ T`, for some `o ∈ O`: every automorphism of `T` is a conjugation by `O`. -/
theorem exists_conj_mem_of_one {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1) (hex : ∀ x ∈ cohenT, ∃ y, (x, y) ∈ A)
    (hT2 : ∀ x y, x ∈ cohenT → (x, y) ∈ A → y ∈ cohenT) :
    ∃ o ∈ cohenO, ∀ x ∈ cohenT, (x, o * x * o⁻¹) ∈ A := by
  classical
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y = y' := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact inv_mul_eq_one.mp (hH _ (hA _ h1))
  have hex' : ∀ x : cohenT, ∃ y : cohenT, ((x : ℍˣ), (y : ℍˣ)) ∈ A := fun x => by
    obtain ⟨y, hy⟩ := hex x x.2
    exact ⟨⟨y, hT2 _ _ x.2 hy⟩, hy⟩
  choose φ hφ using hex'
  have hφmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => Subtype.ext
    (huniq (hφ (x * y)) (by simpa using A.mul_mem (hφ x) (hφ y)))
  have hφφ : ∀ x, φ (φ x) = x := fun x => Subtype.ext (huniq (hφ (φ x)) (hA _ (hφ x)))
  let Φ : cohenT ≃* cohenT :=
    { toFun := φ, invFun := φ, left_inv := hφφ, right_inv := hφφ, map_mul' := hφmul }
  obtain ⟨o, hoO, ho⟩ := exists_conj_of_mulEquiv_cohenT Φ
  refine ⟨o, hoO, fun x hx => ?_⟩
  have := hφ ⟨x, hx⟩
  rwa [show ((φ ⟨x, hx⟩ : cohenT) : ℍˣ) = o * x * o⁻¹ from ho ⟨x, hx⟩] at this

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- A group of pairs `A ⊆ O × O` with unique second coordinates is the image of a group of pairs
`B` with the same property under `(x, y) ↦ (x, o y o⁻¹)` as soon as this holds on the generators
`T ∪ {η}` of `O`. -/
theorem eq_map_conjPair_of_gen {A B : Subgroup (ℍˣ × ℍˣ)} {o : ℍˣ}
    (hAO : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenO)
    (hAu : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y = y')
    (hBO : ∀ {x y : ℍˣ}, (x, y) ∈ B → x ∈ cohenO)
    (hBu : ∀ {x y y' : ℍˣ}, (x, y) ∈ B → (x, y') ∈ B → y = y')
    (hT : ∀ x ∈ cohenT, ∃ y, (x, y) ∈ B ∧ (x, o * y * o⁻¹) ∈ A)
    (hη : ∃ y, (ηu, y) ∈ B ∧ (ηu, o * y * o⁻¹) ∈ A) : A = B.map (conjPair 1 o) := by
  let S : Subgroup ℍˣ :=
    { carrier := {x | ∃ y, (x, y) ∈ B ∧ (x, o * y * o⁻¹) ∈ A}
      one_mem' := ⟨1, B.one_mem, by simp only [mul_one, mul_inv_cancel]; exact A.one_mem⟩
      mul_mem' := by
        rintro x x' ⟨y, hy, hxy⟩ ⟨y', hy', hxy'⟩
        refine ⟨y * y', by simpa using B.mul_mem hy hy', ?_⟩
        have := A.mul_mem hxy hxy'
        simp only [Prod.mk_mul_mk] at this
        convert this using 2; group
      inv_mem' := by
        rintro x ⟨y, hy, hxy⟩
        refine ⟨y⁻¹, by simpa using B.inv_mem hy, ?_⟩
        have := A.inv_mem hxy
        simp only [Prod.inv_mk] at this
        convert this using 2; group }
  have hOS : cohenO ≤ S := by
    rw [cohenO, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hT x hx
    · rw [Set.mem_singleton_iff.mp hx]; exact hη
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨y₀, hy₀, hxy₀⟩ := hOS (hAO h)
    refine ⟨(x, y₀), hy₀, ?_⟩
    rw [conjPair_apply, hAu h hxy₀]; simp
  · rintro ⟨⟨x', y'⟩, h, hxy⟩
    rw [conjPair_apply, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    simp only [one_mul, inv_one, mul_one] at h1 h2
    subst h1 h2
    obtain ⟨y₀, hy₀, hxy₀⟩ := hOS (hBO h)
    rw [hBu h hy₀]; exact hxy₀

/-- **The twist to `(O, 1, c_{o₀})`.** If `A = {(x, o x o⁻¹) : x ∈ O}` with `o ∈ O`, `o² = -1`,
then `G(A)` is conjugate to `G(O, 1, c_{o₀})`; the move is `(x, y) ↦ (x, s y s⁻¹)` with
`s = o₀ o⁻¹`. -/
theorem conj_graphPairsO_of {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {o : ℍˣ}
    (hoO : o ∈ cohenO) (ho2 : o ^ 2 = -1)
    (hAiff : ∀ x y : ℍˣ, (x, y) ∈ A ↔ x ∈ cohenO ∧ y = o * x * o⁻¹) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (graphPairsO o₀u)
        (swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA := by
  set s := o₀u * o⁻¹
  have hsO : s ∈ cohenO := cohenO.mul_mem o₀u_mem_cohenO (cohenO.inv_mem hoO)
  have hoi : o⁻¹ * o⁻¹ = -1 := by
    rw [← mul_inv_rev, ← pow_two, ho2]; simp
  have ho₀i : o₀u⁻¹ = -o₀u := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, o₀u_sq]; simp)
  have hu : ((1⁻¹ * s, s⁻¹ * 1) : ℍˣ × ℍˣ) ∈ A := by
    rw [hAiff]
    refine ⟨by simpa using hsO, ?_⟩
    simp only [inv_one, one_mul, mul_one, s, mul_inv_rev, inv_inv, ho₀i]
    calc o * -o₀u = -1 * (o * o₀u) := by simp
      _ = o * o₀u * (o⁻¹ * o⁻¹) := by rw [hoi]; simp
      _ = o * (o₀u * o⁻¹) * o⁻¹ := by group
  have hmap : A.map (conjPair 1 s) = graphPairsO o₀u := by
    ext ⟨x, y⟩
    rw [mem_graphPairsO]
    constructor
    · rintro ⟨⟨x', y'⟩, h, hxy⟩
      have h := (hAiff _ _).mp h
      rw [conjPair_apply, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      simp only [one_mul, inv_one, mul_one] at h1 h2
      subst h1 h2
      refine ⟨h.1, ?_⟩
      simp only [h.2, s]; group
    · rintro ⟨hx, hy⟩
      refine ⟨(x, o * x * o⁻¹), (hAiff _ _).mpr ⟨hx, rfl⟩, Prod.ext (by simp [conjPair_apply]) ?_⟩
      simp only at hy; subst hy; simp only [conjPair_apply, s]; group
  have hs1 : ‖(s : ℍ)‖ = 1 := norm_eq_one_of_finite hsO
  have hA' : ∀ q ∈ A.map (conjPair 1 s), q.swap ∈ A.map (conjPair 1 s) := by
    rw [hmap]; exact swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hA (by simp) hs1 hu hA'
  refine ⟨w, hw, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA') hmap.symm]

/-- **The twist to `(O, 1, σ)`.** If `A = {(x, o y o⁻¹) : (x, y) ∈ (O, 1, σ)}` and
`(o⁻¹, o) ∈ (O, 1, σ)`, then `G(A)` is conjugate to `G(O, 1, σ)`; the move is
`(x, y) ↦ (x, o⁻¹ y o)`. -/
theorem conj_sgnPairs_of {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A) {o : ℍˣ}
    (hoO : o ∈ cohenO) (hAeq : A = sgnPairs.map (conjPair 1 o)) (ho : (o⁻¹, o) ∈ sgnPairs) :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs ↔
        g ∈ pairGroup J e₁ e₂ A hA := by
  have hu : ((1⁻¹ * o⁻¹, o⁻¹⁻¹ * 1) : ℍˣ × ℍˣ) ∈ A := by
    rw [hAeq]
    refine ⟨(o⁻¹, o), ho, ?_⟩
    rw [conjPair_apply]; ext <;> simp
  have hmap : A.map (conjPair 1 o⁻¹) = sgnPairs := by
    rw [hAeq, Subgroup.map_map]
    have : (conjPair 1 o⁻¹).comp (conjPair 1 o) = MonoidHom.id _ := by
      refine MonoidHom.ext fun p => Prod.ext ?_ ?_ <;>
        simp only [MonoidHom.comp_apply, conjPair_apply, MonoidHom.id_apply] <;> group
    rw [this, Subgroup.map_id]
  have hs1 : ‖((o⁻¹ : ℍˣ) : ℍ)‖ = 1 := norm_eq_one_of_finite (cohenO.inv_mem hoO)
  have hA' : ∀ q ∈ A.map (conjPair 1 o⁻¹), q.swap ∈ A.map (conjPair 1 o⁻¹) := by
    rw [hmap]; exact swap_mem_sgnPairs
  obtain ⟨w, hw, hwg⟩ := exists_conj_pairGroup hfr hA (by simp) hs1 hu hA'
  refine ⟨w, hw, fun g => ?_⟩
  rw [← hwg, pairGroup_congr (hA' := hA') hmap.symm]


/-- **Cohen's groups with `K = O`, `H = 1`** [Coh80, Theorem 2.6, Table I]. If a group of pairs
`A` has first projection `O`, `H = 1`, and `L` generates `O`, then `G(A)` is conjugate to
`G(O, 1, c_{o₀})` or to `G(O, 1, σ)`. The automorphism of `O` defined by `A` is `c_o` or `σ c_o`
for some `o ∈ O` with `o² = ±1`; the cases `o = ±1` in the first and `o ∈ T`, `o² = -1` in the
second form do not give reflection groups. -/
theorem conj_of_cohenO_one {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO) (hH : ∀ h : ℍˣ, (h, 1) ∈ A → h = 1)
    (hgen : cohenO ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (graphPairsO o₀u)
        (swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs ↔
        g ∈ pairGroup J e₁ e₂ A hA) := by
  classical
  have hmemO : ∀ {x y : ℍˣ}, (x, y) ∈ A → x ∈ cohenO := fun h => hfst ▸ ⟨_, h, rfl⟩
  have hmemO2 : ∀ {x y : ℍˣ}, (x, y) ∈ A → y ∈ cohenO := fun h => hmemO (hA _ h)
  have hex : ∀ x ∈ cohenO, ∃ y, (x, y) ∈ A := by
    intro x hx
    rw [← hfst] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.2, by simpa using hq⟩
  have huniq : ∀ {x y y' : ℍˣ}, (x, y) ∈ A → (x, y') ∈ A → y = y' := by
    intro x y y' h h'
    have h1 : ((1 : ℍˣ), y⁻¹ * y') ∈ A := by simpa using A.mul_mem (A.inv_mem h) h'
    exact inv_mul_eq_one.mp (hH _ (hA _ h1))
  have hT2 : ∀ x y, x ∈ cohenT → (x, y) ∈ A → y ∈ cohenT := fun x y hx h =>
    mem_cohenT_of_mem_pairs hA hfst (fun h hh => by rw [hH h hh]; exact cohenT.one_mem) hx h
  obtain ⟨o, hoO, hgraphT⟩ :=
    exists_conj_mem_of_one hA hH (fun x hx => hex x (cohenT_le_cohenO hx)) hT2
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hηT : ηu ∉ cohenT := ηu_not_mem_cohenT
  have ho1 : ‖(o : ℍ)‖ = 1 := norm_eq_one_of_finite hoO
  -- `o² = ±1`.
  have ho2 : o ^ 2 = 1 ∨ o ^ 2 = -1 := sq_eq_of_conj_involutive ho1 fun x hx =>
    (huniq (hA _ (hgraphT x hx)) (hgraphT _ (cohenO_normalizes_cohenT hoO hx).1)).symm
  -- The image of `η` is `± o η o⁻¹`.
  obtain ⟨yη, hyη⟩ := hex _ hηO
  set u := ηu⁻¹ * (o⁻¹ * yη * o) with hu_def
  have huO : u ∈ cohenO := cohenO.mul_mem (cohenO.inv_mem hηO)
    (cohenO.mul_mem (cohenO.mul_mem (cohenO.inv_mem hoO) (hmemO2 hyη)) hoO)
  have hu : ∀ x ∈ cohenT, u * x * u⁻¹ = x ∨ u * x * u⁻¹ = -x := by
    intro x hx
    left
    have h1 : (ηu * x * ηu⁻¹, yη * (o * x * o⁻¹) * yη⁻¹) ∈ A := by
      simpa using A.mul_mem (A.mul_mem hyη (hgraphT x hx)) (A.inv_mem hyη)
    have h3 := huniq h1 (hgraphT _ (conj_ηu_mem_cohenT hx))
    calc u * x * u⁻¹ = ηu⁻¹ * (o⁻¹ * (yη * (o * x * o⁻¹) * yη⁻¹) * o) * ηu := by
          simp only [u]; group
      _ = x := by rw [h3]; group
  have hyηu : yη = o * (ηu * u) * o⁻¹ := by simp only [u]; group
  have hB1O : ∀ {x y : ℍˣ}, (x, y) ∈ graphPairsO 1 → x ∈ cohenO := fun h =>
    (mem_graphPairsO.mp h).1
  have hB1u : ∀ {x y y' : ℍˣ}, (x, y) ∈ graphPairsO 1 → (x, y') ∈ graphPairsO 1 → y = y' :=
    fun h h' => (mem_graphPairsO.mp h).2.trans (mem_graphPairsO.mp h').2.symm
  have hsO : ∀ {x y : ℍˣ}, (x, y) ∈ sgnPairs → x ∈ cohenO := fun h => h.1
  have hsu : ∀ {x y y' : ℍˣ}, (x, y) ∈ sgnPairs → (x, y') ∈ sgnPairs → y = y' := by
    rintro x y y' ⟨-, h1, h2⟩ ⟨-, h1', h2'⟩
    by_cases hxT : x ∈ cohenT
    · exact (h1 hxT).trans (h1' hxT).symm
    · exact (h2 hxT).trans (h2' hxT).symm
  rcases eq_one_or_neg_of_conj_sign_cohenT huO hu with hu1 | hu1
  · -- `A` is the graph of `c_o`.
    have hAeq : A = (graphPairsO 1).map (conjPair 1 o) :=
      eq_map_conjPair_of_gen hmemO huniq hB1O hB1u
        (fun x hx => ⟨x, mem_graphPairsO.mpr ⟨cohenT_le_cohenO hx, by simp⟩, hgraphT x hx⟩)
        ⟨ηu, mem_graphPairsO.mpr ⟨hηO, by simp⟩, by rw [hyηu, hu1, mul_one] at hyη; exact hyη⟩
    have hAiff : ∀ x y : ℍˣ, (x, y) ∈ A ↔ x ∈ cohenO ∧ y = o * x * o⁻¹ := by
      intro x y
      rw [hAeq]
      constructor
      · rintro ⟨⟨x', y'⟩, h, hxy⟩
        obtain ⟨h1, h2⟩ := mem_graphPairsO.mp h
        rw [conjPair_apply, Prod.mk.injEq] at hxy
        simp only [one_mul, inv_one, mul_one] at h1 h2 hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨h1, by rw [h2]⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨(x, x), mem_graphPairsO.mpr ⟨hx, by simp⟩, by rw [conjPair_apply]; simp⟩
    rcases ho2 with ho2 | ho2
    · -- `o = ±1`: `L ⊆ {±1}`.
      exfalso
      have hc : ∀ x, o * x * o⁻¹ = x := fun x => by
        rcases eq_one_or_neg_one_of_sq ho2 with rfl | rfl <;> simp
      have hle : Subgroup.closure {x | (x, x⁻¹) ∈ A} ≤ cyclicQ 2 := by
        rw [Subgroup.closure_le]
        intro x hx
        have h := ((hAiff _ _).mp hx).2
        rw [hc] at h
        change x ∈ cyclicQ 2
        rw [mem_cyclicQ_two_iff]
        exact eq_one_or_neg_one_of_sq (by rw [pow_two]; nth_rewrite 2 [← h]; simp)
      have h0 : (ηu : ℍ).imI = s2 := by rw [val_ηu]
      rcases (mem_cyclicQ_two_iff).mp (hle (hgen hηO)) with h | h <;> rw [h] at h0 <;>
        simp at h0 <;> linarith [s2_pos]
    · left; exact conj_graphPairsO_of hfr hA hoO ho2 hAiff
  · -- `A` is the graph of `σ c_o`.
    have hAeq : A = sgnPairs.map (conjPair 1 o) :=
      eq_map_conjPair_of_gen hmemO huniq hsO hsu
        (fun x hx => ⟨x, ⟨cohenT_le_cohenO hx, fun _ => rfl, fun h => absurd hx h⟩,
          hgraphT x hx⟩)
        ⟨-ηu, ⟨hηO, fun h => absurd h hηT, fun _ => rfl⟩, by
          rw [hyηu, hu1] at hyη; simpa using hyη⟩
    have hneg1T : (-1 : ℍˣ) ∈ cohenT := neg_one_mem_of iu_mem_cohenT
    by_cases hbad : o ∈ cohenT ∧ o ^ 2 = -1
    · -- `L ⊆ D₂`.
      exfalso
      obtain ⟨hoT, ho2⟩ := hbad
      have hoi : o⁻¹ = -o := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, ho2]; simp)
      have hle : Subgroup.closure {x | (x, x⁻¹) ∈ A} ≤ dicyclicQ 2 := by
        rw [Subgroup.closure_le]
        intro x hx
        change (x, x⁻¹) ∈ A at hx
        rw [hAeq] at hx
        obtain ⟨⟨x', y'⟩, ⟨hx'O, h1, h2⟩, hxy⟩ := hx
        rw [conjPair_apply, Prod.mk.injEq] at hxy
        simp only [one_mul, inv_one, mul_one] at hxy h1 h2 hx'O
        obtain ⟨rfl, hy⟩ := hxy
        by_cases hxT : x' ∈ cohenT
        · rw [h1 hxT] at hy
          exact mem_dicyclicQ_two_of_conj_inv hoT (Or.inr ho2) hxT hy
        · exfalso
          rw [h2 hxT] at hy
          -- `(x o)² = 1`, so `x = ±o⁻¹ ∈ T`.
          have hy' : o * x' * o⁻¹ = -x'⁻¹ := by rw [← hy]; simp
          have hsq : (x' * o) ^ 2 = 1 := by
            calc (x' * o) ^ 2 = x' * (o * x' * o⁻¹) * (o * o) := by rw [pow_two]; group
              _ = 1 := by rw [hy', ← pow_two o, ho2]; simp
          rcases eq_one_or_neg_one_of_sq hsq with h | h
          · exact hxT (by
              have : x' = o⁻¹ := by
                calc x' = x' * o * o⁻¹ := by group
                  _ = o⁻¹ := by rw [h, one_mul]
              rw [this]; exact cohenT.inv_mem hoT)
          · exact hxT (by
              have : x' = -o⁻¹ := by
                calc x' = x' * o * o⁻¹ := by group
                  _ = -o⁻¹ := by rw [h]; simp
              rw [this]; simpa using cohenT.mul_mem hneg1T (cohenT.inv_mem hoT))
      exact hηT (dicyclicQ_two_le_cohenT (hle (hgen hηO)))
    · right
      refine conj_sgnPairs_of hfr hA hoO hAeq ⟨cohenO.inv_mem hoO, fun h => ?_, fun h => ?_⟩
      · have hoT : o ∈ cohenT := by simpa using cohenT.inv_mem h
        have ho2' : o ^ 2 = 1 := ho2.resolve_right fun h' => hbad ⟨hoT, h'⟩
        simp only
        exact (inv_eq_of_mul_eq_one_right (by rw [← pow_two, ho2'])).symm
      · have hoT : o ∉ cohenT := fun h' => h (cohenT.inv_mem h')
        have ho2' : o ^ 2 = -1 := ho2.resolve_left fun h' => hoT (by
          rcases eq_one_or_neg_one_of_sq h' with rfl | rfl
          · exact cohenT.one_mem
          · exact hneg1T)
        simp only
        rw [inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← pow_two, ho2']; simp : o * -o = 1)]
        simp

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- For `(O, 1, c_{o₀})`, `L` generates `O`: it contains `k`, `a = (i - j)/√2`, `p = (1 + k)/√2`
and `q = (1 + i - j + k)/2`, and `i = a p⁻¹`, `j = a⁻¹ p`, `ω = k q`, `η = q a`. -/
theorem cohenO_le_closure_graphPairsO :
    cohenO ≤ Subgroup.closure {x | (x, x⁻¹) ∈ graphPairsO o₀u} := by
  set C := Subgroup.closure {x | (x, x⁻¹) ∈ graphPairsO o₀u}
  have hs := s2_sq
  have hηO : ηu ∈ cohenO := Subgroup.subset_closure (Or.inr rfl)
  have hHur : ∀ q : ℍ, IsHurwitz q → ‖q‖ = 1 → ∀ (h : q ≠ 0), Units.mk0 q h ∈ cohenT :=
    fun q hq hn h => by rw [cohenT_eq_hurwitzUnits]; exact ⟨hq, hn⟩
  have hinv : ∀ x : ℍˣ, Quaternion.normSq (x : ℍ) = 1 → ((x⁻¹ : ℍˣ) : ℍ) = star (x : ℍ) :=
    fun x h => by rw [Units.val_inv_eq_inv_val, inv_eq_star_of_normSq h]
  have hL : ∀ x ∈ cohenO, Quaternion.normSq (x : ℍ) = 1 →
      star (x : ℍ) = qo₀ * x * star qo₀ → x ∈ C := fun x hx hn h =>
    Subgroup.subset_closure (mem_graphPairsO.mpr ⟨hx, Units.ext (by
      rw [hinv x hn, Units.val_mul, Units.val_mul, hinv _ normSq_qo₀]
      exact h)⟩)
  -- The four elements.
  set ta : ℍ := ⟨1 / 2, -1 / 2, 1 / 2, -1 / 2⟩
  set tp : ℍ := ⟨-1 / 2, -1 / 2, -1 / 2, -1 / 2⟩
  set tq : ℍ := ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩
  have hna : ‖ta‖ = 1 := norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num [ta])
  have hnp : ‖tp‖ = 1 := norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num [tp])
  have hnq : ‖tq‖ = 1 := norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num [tq])
  set τa : ℍˣ := Units.mk0 ta (ne_zero_of_norm hna)
  set τp : ℍˣ := Units.mk0 tp (ne_zero_of_norm hnp)
  set qu : ℍˣ := Units.mk0 tq (ne_zero_of_norm hnq)
  have hτa : τa ∈ cohenT := hHur _ ⟨1, 0, -1, 0, -1, by ext <;> simp [ta]⟩ hna _
  have hτp : τp ∈ cohenT := hHur _ ⟨1, -1, -1, -1, -1, by ext <;> simp [tp]⟩ hnp _
  have hqT : qu ∈ cohenT := hHur _ ⟨1, 0, 0, -1, 0, by ext <;> simp [tq]⟩ hnq _
  set au := τa * ηu
  set pu := τp * ηu
  set ku := iu * ju
  have hauO : au ∈ cohenO := cohenO.mul_mem (cohenT_le_cohenO hτa) hηO
  have hpuO : pu ∈ cohenO := cohenO.mul_mem (cohenT_le_cohenO hτp) hηO
  have hkuO : ku ∈ cohenO := cohenT_le_cohenO (cohenT.mul_mem iu_mem_cohenT ju_mem_cohenT)
  have hav : (au : ℍ) = ⟨0, s2, -s2, 0⟩ := by
    simp only [au, Units.val_mul, τa, Units.val_mk0, val_ηu, ta]; ext <;> simp <;> ring
  have hpv : (pu : ℍ) = ⟨s2, 0, 0, s2⟩ := by
    simp only [pu, Units.val_mul, τp, Units.val_mk0, val_ηu, tp]; ext <;> simp <;> ring
  have hqv : (qu : ℍ) = tq := rfl
  have hkv : (ku : ℍ) = ⟨0, 0, 0, 1⟩ := by
    simp only [ku, Units.val_mul, val_iu, val_ju]; ext <;> simp
  have hna' : Quaternion.normSq (au : ℍ) = 1 := by
    rw [hav, Quaternion.normSq_def']; simp; nlinarith
  have hnp' : Quaternion.normSq (pu : ℍ) = 1 := by
    rw [hpv, Quaternion.normSq_def']; simp; nlinarith
  have hnq' : Quaternion.normSq (qu : ℍ) = 1 := by
    rw [hqv, Quaternion.normSq_def']; norm_num [tq]
  have hnk' : Quaternion.normSq (ku : ℍ) = 1 := by
    rw [hkv, Quaternion.normSq_def']; norm_num
  have haC : au ∈ C := hL _ hauO hna' (by
    rw [hav]; simp only [qo₀]; ext <;> simp <;> linear_combination (-2 * s2) * hs)
  have hpC : pu ∈ C := hL _ hpuO hnp' (by
    rw [hpv]; simp only [qo₀]; ext <;> simp <;> linear_combination (-2 * s2) * hs)
  have hqC : qu ∈ C := hL _ (cohenT_le_cohenO hqT) hnq'
    (by rw [hqv]; simp only [qo₀, tq]; ext <;> simp <;> nlinarith)
  have hkC : ku ∈ C := hL _ hkuO hnk' (by rw [hkv]; simp only [qo₀]; ext <;> simp; nlinarith)
  -- The generators of `O`.
  have hiC : iu ∈ C := by
    have : iu = au * pu⁻¹ := Units.ext (by
      rw [Units.val_mul, hinv _ hnp', hav, hpv, val_iu]; ext <;> simp; nlinarith)
    rw [this]; exact C.mul_mem haC (C.inv_mem hpC)
  have hjC : ju ∈ C := by
    have : ju = au⁻¹ * pu := Units.ext (by
      rw [Units.val_mul, hinv _ hna', hav, hpv, val_ju]; ext <;> simp; nlinarith)
    rw [this]; exact C.mul_mem (C.inv_mem haC) hpC
  have hωC : ωu ∈ C := by
    have : ωu = ku * qu := Units.ext (by
      rw [Units.val_mul, hkv, hqv, val_ωu]; simp only [tq]; ext <;> simp <;> norm_num)
    rw [this]; exact C.mul_mem hkC hqC
  have hηC : ηu ∈ C := by
    have : ηu = qu * au := Units.ext (by
      rw [Units.val_mul, hqv, hav, val_ηu]; simp only [tq]; ext <;> simp <;> ring)
    rw [this]; exact C.mul_mem hqC haC
  have hTC : cohenT ≤ C := by
    rw [cohenT_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact hiC
    · exact hjC
    · exact hωC
  rw [cohenO, Subgroup.closure_le]
  rintro x (hx | hx)
  · exact hTC hx
  · rw [Set.mem_singleton_iff.mp hx]; exact hηC

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_graphPairsO (o : ℍˣ) : (graphPairsO o).map (MonoidHom.fst ℍˣ ℍˣ) = cohenO := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact (mem_graphPairsO.mp hp).1
  · intro hx; exact ⟨(x, o * x * o⁻¹), mem_graphPairsO.mpr ⟨hx, rfl⟩, rfl⟩

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_fst_sgnPairs : sgnPairs.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hx
    by_cases hxT : x ∈ cohenT
    · exact ⟨(x, x), ⟨hx, fun _ => rfl, fun h => absurd hxT h⟩, rfl⟩
    · exact ⟨(x, -x), ⟨hx, fun h => absurd h hxT, fun _ => rfl⟩, rfl⟩

/-- **`G(O, 1, c_{o₀})` is a complex symplectic reflection group.** -/
theorem graphPairsO_complex [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ (graphPairsO o₀u)
      (swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq)) ∧
    IsComplex J (linMaps (pairGroup J e₁ e₂ (graphPairsO o₀u)
      (swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq) : Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨isSymplecticReflectionGroup_pairGroup hfr _ (map_fst_graphPairsO _)
      cohenO_le_closure_graphPairsO,
    isComplex_pairGroup_of_conj hfr o₀u_sq _ fun _ hp => (mem_graphPairsO.mp hp).2⟩

/-- **`G(O, 1, σ)` is a symplectic reflection group**: `L` contains the elements of order `4`
in `O \ T`. -/
theorem isSymplecticReflectionGroup_sgnPairs [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs) :=
  isSymplecticReflectionGroup_pairGroup hfr _ map_fst_sgnPairs (cohenO_le_of_sq
    fun x hx hxT h => Subgroup.subset_closure ⟨hx, fun h' => absurd h' hxT, fun _ => by
      simp only
      exact Units.ext (by
        rw [Units.val_inv_eq_inv_val, Units.val_neg]
        exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, h, neg_neg]))⟩)

end OOne

/-! ### `G(O, 1, σ)` is `G(T, C₂, c_{o₀})` -/

section SgnT

omit hfr in
/-- The inner products `⟪p v, q v⟫` and `⟪J (p v), q v⟫` depend only on `‖v‖`. -/
theorem inner_qsmul_qsmul_eq (p q : ℍ) {v w : V} (h : ‖v‖ = ‖w‖) :
    ⟪J.qsmul p v, J.qsmul q v⟫_ℂ = ⟪J.qsmul p w, J.qsmul q w⟫_ℂ ∧
    ⟪J (J.qsmul p v), J.qsmul q v⟫_ℂ = ⟪J (J.qsmul p w), J.qsmul q w⟫_ℂ := by
  have key : ∀ u : V,
      ⟪J.qsmul p u, J.qsmul q u⟫_ℂ = (starRingEnd ℂ (QuaternionicStructure.fst p) *
        QuaternionicStructure.fst q + starRingEnd ℂ (QuaternionicStructure.snd p) *
        QuaternionicStructure.snd q) * ((‖u‖ : ℂ) ^ 2) ∧
      ⟪J (J.qsmul p u), J.qsmul q u⟫_ℂ = (QuaternionicStructure.fst p *
        QuaternionicStructure.snd q - QuaternionicStructure.snd p *
        QuaternionicStructure.fst q) * ((‖u‖ : ℂ) ^ 2) := by
    intro u
    have h1 : ⟪u, J u⟫_ℂ = 0 := J.inner_self_map u
    have h2 : ⟪J u, u⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, _root_.map_zero]
    have h4 : ⟪u, u⟫_ℂ = ((‖u‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K u
    simp only [J.qsmul_def, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      J.map_add, J.map_smul, J.map_map, inner_neg_left, J.inner_map_map, h1, h2,
      h4, Complex.conj_conj]
    constructor <;> ring
  rw [(key v).1, (key w).1, (key v).2, (key w).2, h]
  exact ⟨rfl, rfl⟩

/-- **A rotated frame.** If `‖a‖ = ‖c‖ = 1/√2`, then `a e₁ + a e₂`, `c e₁ - c e₂` is a frame. -/
theorem isFrame_rotate [FiniteDimensional ℂ V] {a c : ℍ} (ha : ‖a‖ = s2) (hc : ‖c‖ = s2) :
    J.IsFrame ![J.qsmul a e₁ + J.qsmul a e₂, J.qsmul c e₁ - J.qsmul c e₂] := by
  classical
  set f₁ := J.qsmul a e₁ + J.qsmul a e₂
  set f₂ := J.qsmul c e₁ - J.qsmul c e₂
  have hn1 : ‖e₁‖ = 1 := hfr.norm_eq 0
  have hn2 : ‖e₂‖ = 1 := hfr.norm_eq 1
  have hn : ‖e₁‖ = ‖e₂‖ := hn1.trans hn2.symm
  -- Vectors in the two lines are orthogonal.
  have horth : ∀ u ∈ span ℂ {e₁, J e₁}, ∀ v ∈ span ℂ {e₂, J e₂}, ⟪u, v⟫_ℂ = 0 ∧ ⟪v, u⟫_ℂ = 0 := by
    intro u hu v hv
    have h := Submodule.isOrtho_iff_inner_eq.mp
      (hfr.isOrtho_line (show (0 : Fin 2) ≠ 1 by decide)) u hu v hv
    exact ⟨h, by rw [← inner_conj_symm, h, _root_.map_zero]⟩
  have hl1 : ∀ p : ℍ, J.qsmul p e₁ ∈ span ℂ {e₁, J e₁} := fun p =>
    QuaternionicStructure.IsFrame.qsmul_mem_line (J := J) (e := ![e₁, e₂]) p 0
  have hl2 : ∀ p : ℍ, J.qsmul p e₂ ∈ span ℂ {e₂, J e₂} := fun p =>
    QuaternionicStructure.IsFrame.qsmul_mem_line (J := J) (e := ![e₁, e₂]) p 1
  have hJl1 : ∀ p : ℍ, J (J.qsmul p e₁) ∈ span ℂ {e₁, J e₁} := fun p =>
    QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := ![e₁, e₂]) (a := 0) (hl1 p)
  have hJl2 : ∀ p : ℍ, J (J.qsmul p e₂) ∈ span ℂ {e₂, J e₂} := fun p =>
    QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := ![e₁, e₂]) (a := 1) (hl2 p)
  have hns : ∀ (p : ℍ) (v : V), ‖v‖ = 1 → ‖p‖ = s2 → ⟪J.qsmul p v, J.qsmul p v⟫_ℂ = 1 / 2 :=
    fun p v hv hp => by
      rw [inner_self_eq_norm_sq_to_K, J.norm_qsmul, hv, hp, mul_one]
      have := s2_sq
      norm_cast; rw [pow_two, this]; norm_num
  have e11 : ⟪f₁, f₁⟫_ℂ = 1 := by
    simp only [f₁, inner_add_left, inner_add_right, (horth _ (hl1 a) _ (hl2 a)).1,
      (horth _ (hl1 a) _ (hl2 a)).2, hns a e₁ hn1 ha, hns a e₂ hn2 ha]; norm_num
  have e22 : ⟪f₂, f₂⟫_ℂ = 1 := by
    simp only [f₂, inner_sub_left, inner_sub_right, (horth _ (hl1 c) _ (hl2 c)).1,
      (horth _ (hl1 c) _ (hl2 c)).2, hns c e₁ hn1 hc, hns c e₂ hn2 hc]; norm_num
  have e12 : ⟪f₁, f₂⟫_ℂ = 0 := by
    simp only [f₁, f₂, inner_add_left, inner_sub_right, (horth _ (hl1 a) _ (hl2 c)).1,
      (horth _ (hl1 c) _ (hl2 a)).2, (inner_qsmul_qsmul_eq a c hn).1]; ring
  have e21 : ⟪f₂, f₁⟫_ℂ = 0 := by rw [← inner_conj_symm, e12, _root_.map_zero]
  have eJ12 : ⟪J f₁, f₂⟫_ℂ = 0 := by
    simp only [f₁, f₂, J.map_add, inner_add_left, inner_sub_right,
      (horth _ (hJl1 a) _ (hl2 c)).1, (horth _ (hl1 c) _ (hJl2 a)).2,
      (inner_qsmul_qsmul_eq a c hn).2]; ring
  have eJ21 : ⟪J f₂, f₁⟫_ℂ = 0 := by
    simp only [f₁, f₂, map_sub, inner_sub_left, inner_add_right,
      (horth _ (hJl1 c) _ (hl2 a)).1, (horth _ (hl1 a) _ (hJl2 c)).2,
      (inner_qsmul_qsmul_eq c a hn).2]; ring
  have eJ : ∀ x : V, ⟪J x, x⟫_ℂ = 0 := fun x => by
    rw [← inner_conj_symm, J.inner_self_map, _root_.map_zero]
  have eJ' : ∀ x y : V, ⟪J x, y⟫_ℂ = 0 → ⟪y, J x⟫_ℂ = 0 := fun x y h => by
    rw [← inner_conj_symm, h, _root_.map_zero]
  have hf1n : ‖f₁‖ = 1 := by
    have h2 : ‖f₁‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e11]; simp
    nlinarith [norm_nonneg f₁]
  have hf2n : ‖f₂‖ = 1 := by
    have h2 : ‖f₂‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e22]; simp
    nlinarith [norm_nonneg f₂]
  have horthn : Orthonormal ℂ (J.frameVec ![f₁, f₂]) := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [QuaternionicStructure.frameVec, e12, e21, eJ12, eJ21, eJ, eJ' _ _ eJ12,
        eJ' _ _ eJ21, J.inner_self_map, hf1n, hf2n, J.norm_map]
  refine ⟨horthn, ?_⟩
  rw [horthn.linearIndependent.span_eq_top_of_card_eq_finrank' ?_]
  rw [finrank_eq_card_basis hfr.basis.toBasis]

/-- `|G(A)| = 2 |K| |H|`. -/
theorem card_pairGroup [FiniteDimensional ℂ V] {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    {K H : Subgroup ℍˣ} [Finite K] (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = K)
    (hH : ∀ h, h ∈ H ↔ (h, 1) ∈ A) :
    Finite (pairGroup J e₁ e₂ A hA) ∧
      Nat.card (pairGroup J e₁ e₂ A hA) = 2 * (Nat.card K * Nat.card H) := by
  obtain ⟨H', hN, α, hα, hHK, hH', hAeq⟩ := exists_cohenPairs_eq_of A hA K hfst
  have : H' = H := by ext h; rw [hH', hH]
  subst this
  rw [pairGroup_congr (hA' := swap_mem_cohenPairs hα) hAeq.symm]
  exact card_cohenGroup hfr hHK hα

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem o₀u_not_mem_cohenT : o₀u ∉ cohenT := by
  intro h
  have hre : (o₀u : ℍ).re = 0 := by simp [o₀u, qo₀]
  have hD := mem_dicyclicQ_two_of_re h (Or.inl hre)
  have hl := mem_sixList_of_sq hD o₀u_sq
  have hs := s2_pos
  simp only [sixList, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h <;>
    have h1 := congrArg (fun q : ℍ => q.imI) h <;> have h2 := congrArg (fun q : ℍ => q.imJ) h <;>
    simp [o₀u, qo₀] at h1 h2 <;> linarith

omit hfr in
/-- The inclusion behind `conj_sgnPairs_signedGraph`. -/
theorem sgnPairs_le_signedGraph :
    pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs ≤
      pairGroup J (J.qsmul ((s2 : ℝ) : ℍ) e₁ + J.qsmul ((s2 : ℝ) : ℍ) e₂)
        (J.qsmul (((s2 : ℝ) : ℍ) * o₀u) e₁ - J.qsmul (((s2 : ℝ) : ℍ) * o₀u) e₂)
        (signedGraph o₀u) (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq) := by
  classical
  set c : ℍ := ((s2 : ℝ) : ℍ)
  set E : ℍ → ℍ → V := fun α β => J.qsmul α e₁ + J.qsmul β e₂
  have hqE : ∀ q α β, J.qsmul q (E α β) = E (q * α) (q * β) := fun q α β => by
    simp [E, J.mul_qsmul]
  have hf1 : J.qsmul c e₁ + J.qsmul c e₂ = J.qsmul c (E 1 1) := by rw [hqE]; simp [E]
  have hf2 : J.qsmul (c * o₀u) e₁ - J.qsmul (c * o₀u) e₂ = J.qsmul c (E o₀u (-o₀u)) := by
    rw [hqE]; simp [E, sub_eq_add_neg]
  have hcx : ∀ (q : ℍ) v, J.qsmul q (J.qsmul c v) = J.qsmul c (J.qsmul q v) := fun q v => by
    rw [← J.mul_qsmul, ← J.mul_qsmul, Quaternion.coe_commutes]
  have hoT : o₀u ∉ cohenT := o₀u_not_mem_cohenT
  have hoO : o₀u ∈ cohenO := o₀u_mem_cohenO
  have hval : ∀ u v : ℍˣ, u = v → (u : ℍ) = v := fun u v h => by rw [h]
  rintro g ⟨hgJ, ⟨x, y⟩, ⟨hx, h1, h2⟩, h⟩
  simp only at hx h1 h2 h
  have hq : ∀ (q : ℍ) v, g (J.qsmul q v) = J.qsmul q (g v) := J.map_qsmul g hgJ
  have hgd : ∀ {a b : ℍ}, g e₁ = J.qsmul a e₁ → g e₂ = J.qsmul b e₂ →
      ∀ α β, g (E α β) = E (α * a) (β * b) := fun he1 he2 α β => by
    simp only [E, map_add, hq, he1, he2, ← J.mul_qsmul]
  have hga : ∀ {a b : ℍ}, g e₁ = J.qsmul b e₂ → g e₂ = J.qsmul a e₁ →
      ∀ α β, g (E α β) = E (β * a) (α * b) := fun he1 he2 α β => by
    simp only [E, map_add, hq, he1, he2, ← J.mul_qsmul, add_comm]
  have hfin : ∀ α β α' β' : ℍ, α = α' → β = β' →
      J.qsmul c (E α β) = J.qsmul c (E α' β') := by
    rintro _ _ _ _ rfl rfl; rfl
  have hR : ∀ X a b : ℍ, J.qsmul X (J.qsmul c (E a b)) = J.qsmul c (E (X * a) (X * b)) :=
    fun X a b => by rw [hcx, hqE]
  have hLd : ∀ {A B : ℍ}, g e₁ = J.qsmul A e₁ → g e₂ = J.qsmul B e₂ →
      ∀ a b, g (J.qsmul c (E a b)) = J.qsmul c (E (a * A) (b * B)) :=
    fun he1 he2 a b => by rw [hq, hgd he1 he2]
  have hLa : ∀ {A B : ℍ}, g e₁ = J.qsmul B e₂ → g e₂ = J.qsmul A e₁ →
      ∀ a b, g (J.qsmul c (E a b)) = J.qsmul c (E (b * A) (a * B)) :=
    fun he1 he2 a b => by rw [hq, hga he1 he2]
  refine ⟨hgJ, ?_⟩
  rw [hf1, hf2]
  by_cases hxT : x ∈ cohenT
  · rw [h1 hxT] at h
    rcases h with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · refine ⟨(x, o₀u * x * o₀u⁻¹), ⟨hxT, Or.inl rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · rw [hLd he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp
      · rw [hLd he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp [mul_assoc]
    · refine ⟨(x, -(o₀u * x * o₀u⁻¹)), ⟨hxT, Or.inr rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · rw [hLa he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp
      · rw [hLa he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp [mul_assoc]
  · rw [h2 hxT] at h
    have hoxT : o₀u * x ∈ cohenT := (mul_mem_cohenT_iff hoO hx).mpr (iff_of_false hoT hxT)
    have hY : x * o₀u⁻¹ = -(o₀u * (o₀u * x) * o₀u⁻¹) := by
      rw [← mul_assoc, ← pow_two, o₀u_sq]; simp
    rcases h with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · refine ⟨(o₀u * x, x * o₀u⁻¹), ⟨hoxT, Or.inr hY⟩, Or.inr ⟨?_, ?_⟩⟩
      · rw [hLd he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp
      · rw [hLd he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp
    · have hnT : -(o₀u * x) ∈ cohenT := by
        simpa using cohenT.mul_mem (neg_one_mem_of iu_mem_cohenT) hoxT
      refine ⟨(-(o₀u * x), x * o₀u⁻¹), ⟨hnT, Or.inl (by rw [hY]; simp)⟩, Or.inr ⟨?_, ?_⟩⟩
      · rw [hLa he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp
      · rw [hLa he1 he2, hR]; refine hfin _ _ _ _ ?_ ?_ <;> simp

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem mem_cyclicQ_two_iff_signedGraph (h : ℍˣ) :
    h ∈ cyclicQ 2 ↔ (h, 1) ∈ signedGraph o₀u := by
  rw [mem_cyclicQ_two_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨cohenT.one_mem, Or.inl (by simp)⟩
    · exact ⟨neg_one_mem_of iu_mem_cohenT, Or.inr (by simp)⟩
  · rintro ⟨-, hh | hh⟩
    · left
      have : o₀u * h * o₀u⁻¹ = 1 := hh.symm
      calc h = o₀u⁻¹ * (o₀u * h * o₀u⁻¹) * o₀u := by group
        _ = 1 := by rw [this]; group
    · right
      have : o₀u * h * o₀u⁻¹ = -1 := neg_eq_iff_eq_neg.mp (show (1 : ℍˣ) = _ from hh).symm
      calc h = o₀u⁻¹ * (o₀u * h * o₀u⁻¹) * o₀u := by group
        _ = -1 := by rw [this]; simp

omit hfr [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem mem_bot_iff_sgnPairs (h : ℍˣ) : h ∈ (⊥ : Subgroup ℍˣ) ↔ (h, 1) ∈ sgnPairs := by
  rw [Subgroup.mem_bot]
  constructor
  · rintro rfl; exact sgnPairs.one_mem
  · rintro ⟨-, h1, h2⟩
    by_cases hT : h ∈ cohenT
    · exact (h1 hT).symm
    · exfalso
      have : h = -1 := neg_eq_iff_eq_neg.mp (show (1 : ℍˣ) = -h from h2 hT).symm
      exact hT (this ▸ neg_one_mem_of iu_mem_cohenT)

/-- **`G(O, 1, σ)` is conjugate to `G(T, C₂, c_{o₀})`.** In the frame `f₁ = (e₁ + e₂)/√2`,
`f₂ = o₀ (e₁ - e₂)/√2`, the group `G(O, 1, σ)` is the group `G(T, C₂, c_{o₀})`. -/
theorem conj_sgnPairs_signedGraph [FiniteDimensional ℂ V] :
    ∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs ↔
        g ∈ pairGroup J e₁ e₂ (signedGraph o₀u) (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq) := by
  classical
  have hc : ‖((s2 : ℝ) : ℍ)‖ = s2 := by simp [abs_of_pos s2_pos]
  have hco : ‖((s2 : ℝ) : ℍ) * (o₀u : ℍ)‖ = s2 := by
    rw [norm_mul, hc, norm_eq_one_of_finite o₀u_mem_cohenO, mul_one]
  have hf := isFrame_rotate hfr hc hco
  obtain ⟨hfin, hcard⟩ := card_pairGroup hf (swap_mem_signedGraph o₀u_mem_cohenO o₀u_sq)
    (K := cohenT) (H := cyclicQ 2) (map_fst_signedGraph _) mem_cyclicQ_two_iff_signedGraph
  obtain ⟨-, hcard'⟩ := card_pairGroup hfr swap_mem_sgnPairs (K := cohenO) (H := ⊥)
    map_fst_sgnPairs mem_bot_iff_sgnPairs
  have heq := Subgroup.eq_of_le_of_card_ge sgnPairs_le_signedGraph (by
    rw [hcard, hcard', card_cohenT, card_cohenO, Subgroup.card_bot]
    have := card_cyclicQ_two_le
    omega)
  refine ⟨hfr.map hf, hfr.map_comm hf, fun g => ?_⟩
  rw [heq]
  exact mem_pairGroup_conj_iff _ (hfr.map_comm hf) (hfr.map_apply hf 0) (hfr.map_apply hf 1) g

/-- **`G(O, 1, σ)` is not complex**, since it is conjugate to `G(T, C₂, c_{o₀})`. -/
theorem sgnPairs_proper [FiniteDimensional ℂ V] :
    IsSymplecticReflectionGroup J (pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs :
      Set (V ≃ₗᵢ[ℂ] V))) := by
  refine ⟨isSymplecticReflectionGroup_sgnPairs hfr, fun hc => ?_⟩
  obtain ⟨w, hwJ, hw⟩ := conj_sgnPairs_signedGraph hfr
  exact not_isComplex_of_neg_one_mem hfr _ (map_fst_signedGraph _) iu_mem_cohenT ju_mem_cohenT
    ⟨neg_one_mem_of iu_mem_cohenT, Or.inr (by simp)⟩ (isComplex_of_conj hwJ hw hc)

end SgnT

/-! ### Classification for `K = O` -/

/-- **Classification for `K = O`** [Coh80, Theorem 2.6, Table I]. Let `A` be a group of pairs
with first projection `O` such that `L` generates `O`. Then `G(A)` is conjugate to
`G(O, 1, c_{o₀})` (complex), to `G(O, 1, σ)`, to `G(O, C₂, 1)` or to `G(O, D₂, 1)`, or `A` is
`(O, T, 1)` or `(O, O, 1)`. -/
theorem classification_cohenO {A : Subgroup (ℍˣ × ℍˣ)} (hA : ∀ p ∈ A, p.swap ∈ A)
    (hfst : A.map (MonoidHom.fst ℍˣ ℍˣ) = cohenO)
    (hgen : cohenO ≤ Subgroup.closure {x | (x, x⁻¹) ∈ A}) :
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (graphPairsO o₀u)
        (swap_mem_graphPairsO o₀u_mem_cohenO o₀u_sq) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ sgnPairs swap_mem_sgnPairs ↔
        g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ (signedGraphK cohenO 1)
        (swap_mem_signedGraphK_one neg_one_mem_cohenO) ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ ∀ g,
      w * g * w⁻¹ ∈ pairGroup J e₁ e₂ dPairs swap_mem_dPairs ↔ g ∈ pairGroup J e₁ e₂ A hA) ∨
    (∃ hn hc, A = khPairs cohenO cohenT hn hc) ∨ (∃ hn hc, A = khPairs cohenO cohenO hn hc) := by
  have hmemO : ∀ {q : ℍˣ × ℍˣ}, q ∈ A → q.1 ∈ cohenO := fun {q} h => hfst ▸ ⟨q, h, rfl⟩
  let Hs : Subgroup ℍˣ :=
    { carrier := {h | (h, 1) ∈ A}
      one_mem' := A.one_mem
      mul_mem' := fun ha hb => by simpa using A.mul_mem ha hb
      inv_mem' := fun ha => by simpa using A.inv_mem ha }
  have hHO : Hs ≤ cohenO := fun h hh => hmemO hh
  have hHn : ∀ k ∈ cohenO, ∀ h ∈ Hs, k * h * k⁻¹ ∈ Hs := by
    intro k hk h hh
    rw [← hfst] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    have := A.mul_mem (A.mul_mem hq hh) (A.inv_mem hq)
    change (q.1 * h * q.1⁻¹, 1) ∈ A
    convert this using 1
    refine Prod.ext rfl ?_
    simp
  have hHs : ∀ h, (h, 1) ∈ A ↔ h ∈ Hs := fun h => Iff.rfl
  rcases normal_cohenO hHO hHn with h | h | h | h | h
  · rcases conj_of_cohenO_one hfr hA hfst (fun x hx => by
      have : x ∈ Hs := hx
      rwa [h, Subgroup.mem_bot] at this) hgen with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (conj_signedGraphK_of_cohenO hfr hA hfst (fun x => by
      rw [hHs, h, mem_cyclicQ_two_iff]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (conj_dPairs_of_cohenO hfr hA hfst (fun x => by
      rw [hHs, h])))))
  · obtain ⟨hn, hc, he⟩ := classification_abelian_OI hA (Or.inr (Or.inl ⟨rfl, rfl⟩)) hfst
      (fun x => by rw [hHs, h]) hgen
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hc, he⟩))))
  · obtain ⟨hn, hc, he⟩ := classification_abelian_OI hA (Or.inl ⟨rfl, rfl⟩) hfst
      (fun x => by rw [hHs, h]) hgen
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn, hc, he⟩))))

end SymplecticReflectionGroup
