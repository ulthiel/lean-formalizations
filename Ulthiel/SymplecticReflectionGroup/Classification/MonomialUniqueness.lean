/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.Imprimitive
public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoDicyclic

/-!
# Uniqueness of `K` for the groups `G_n(K, H)`

Let `n ≥ 3`. Cohen states that an imprimitive symplectically irreducible symplectic reflection
group of rank `n` is conjugate to `G_n(K, H)` for uniquely determined `K` (up to conjugacy) and
`H` [Coh80, Theorem 2.9]. This file proves the uniqueness: if `G_n(K, H)` and `G_n(K', H')` are
conjugate by a unitary transformation commuting with `J`, then `K' = r K r⁻¹` and `H' = r H r⁻¹`
for some `r ∈ ℍˣ` (`SymplecticReflectionGroup.conj_of_monomialGroup_conj`).

If `H` contains an element `h` with `h² ≠ 1`, the system of imprimitivity is unique: the square
of the symplectic reflection `diag(h, 1, …, 1)` maps every member of a system of imprimitivity onto
itself, which forces each member to be a line of the frame. A conjugating transformation then maps
frame vectors to quaternionic multiples of frame vectors, and conjugation by such a multiple maps
`K` onto `K'`. If `H ⊆ {±1}`, the system of imprimitivity need not be unique (for example for
`G(2, 2, 4)`). Then `[K, K] ⊆ {±1}`, so `K` is cyclic or the quaternion group of order `8`. The
two cases are told apart by being complex or not, and cyclic groups by the order
`|G_n(K, H)| = |H| |K|^(n-1) n!`.

Used for the non-conjugacy of the groups in the list of all groups
(`SymplecticReflectionGroup.cohen_classification`). Cohen's argument for the uniqueness uses
`-1 ∈ H`, which fails when `|H|` is odd; the proof here is our own.

## Reference

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Frames -/

section Frame

variable {e : ι → V} (he : J.IsFrame e)
include he

omit [Fintype ι] in
/-- Equal quaternionic multiples of frame vectors, with a nonzero coefficient, have equal
indices and equal coefficients. -/
theorem eq_of_qsmul_eq {a b : ι} {p q : ℍ} (hp : p ≠ 0)
    (h : J.qsmul p (e a) = J.qsmul q (e b)) : a = b ∧ p = q := by
  have := congrArg (J.frameCoeff e a) h
  rw [he.coeff_qsmul, he.coeff_qsmul] at this
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte] at this; exact ⟨rfl, this⟩
  · simp only [↓reduceIte, hab] at this; exact absurd this hp

omit [Fintype ι] [DecidableEq ι] in
/-- The lines of a frame are distinct. -/
theorem line_injective : Function.Injective fun i => span ℂ {e i, J (e i)} := by
  intro i j h
  by_contra hij
  have hmem : e i ∈ span ℂ {e j, J (e j)} := by
    have : e i ∈ span ℂ {e i, J (e i)} := Submodule.subset_span (by simp)
    simp only at h; rwa [h] at this
  have := Submodule.isOrtho_iff_inner_eq.mp (he.isOrtho_line hij) (e i)
    (Submodule.subset_span (by simp)) _ hmem
  rw [inner_self_eq_zero] at this
  have h1 := he.norm_eq i
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

end Frame

/-! ### The order of `G_n(K, H)` -/

section Order

variable {K H : Subgroup ℍˣ}

/-- The product of the images in the abelianization of `K`. -/
def abelProd (K : Subgroup ℍˣ) : (ι → K) →* Group.Abelianization K where
  toFun d := ∏ i, Group.Abelianization.of (d i)
  map_one' := by simp
  map_mul' d d' := by simp [Finset.prod_mul_distrib]

/-- The families `d` in `K` whose product lies in `H`. -/
def admissible (K H : Subgroup ℍˣ) : Subgroup (ι → K) := (abelImage K H).comap (abelProd K)

omit [DecidableEq ι] in
theorem mem_admissible {d : ι → K} :
    d ∈ admissible K H ↔ (∏ i, Group.Abelianization.of (d i)) ∈ abelImage K H :=
  Iff.rfl

omit [DecidableEq ι] in
/-- There are `|H| |K|^(n-1)` families in `K` with product in `H`. -/
theorem card_admissible [Finite K] [Nonempty ι] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) :
    Nat.card (admissible (ι := ι) K H) = Nat.card H * Nat.card K ^ (Fintype.card ι - 1) := by
  classical
  have hsurj : Function.Surjective (abelProd (ι := ι) K) := by
    intro a
    obtain ⟨k, rfl⟩ := Group.Abelianization.surjective_of (G := K) a
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Pi.mulSingle i₀ k, ?_⟩
    change ∏ i, Group.Abelianization.of (Pi.mulSingle i₀ k i) = _
    rw [Finset.prod_eq_single i₀ (fun i _ hi => by simp [Pi.mulSingle_eq_of_ne hi]) (by simp)]
    simp
  have hker : (Group.Abelianization.of (G := K)).ker ≤ H.subgroupOf K := by
    rw [Group.Abelianization.ker_of]
    intro x hx
    have := Subgroup.mem_map_of_mem K.subtype hx
    rw [commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at this
    exact hKH this
  have hidx : (admissible (ι := ι) K H).index = (H.subgroupOf K).index := by
    rw [admissible, Subgroup.index_comap_of_surjective _ hsurj, abelImage,
      Subgroup.index_map_eq _ (Group.Abelianization.surjective_of K) hker]
  have h1 := Subgroup.card_mul_index (admissible (ι := ι) K H)
  have h2 := Subgroup.card_mul_index (H.subgroupOf K)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv] at h2
  rw [hidx, Nat.card_pi, Finset.prod_const, Finset.card_univ] at h1
  have hpos : 0 < (H.subgroupOf K).index := Subgroup.index_pos
  have hn : Fintype.card ι = (Fintype.card ι - 1) + 1 := by
    have := Fintype.card_pos (α := ι); omega
  rw [hn, pow_succ] at h1
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h1, ← h2]; ring

variable {e : ι → V} (he : J.IsFrame e)
include he

/-- **The order of `G_n(K, H)`** [Coh80, Notation 2.8]: `|G_n(K, H)| = n! |H| |K|^(n-1)`. -/
theorem card_monomialGroup [Finite K] [Nonempty ι] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H) :
    Nat.card (monomialGroup J e K H) =
      (Fintype.card ι).factorial * (Nat.card H * Nat.card K ^ (Fintype.card ι - 1)) := by
  classical
  let F : Equiv.Perm ι × admissible (ι := ι) K H → monomialGroup J e K H := fun p =>
    ⟨he.map (he.qsmul_perm p.1 (d := fun i => ((p.2.1 i : ℍˣ) : ℍ))
      (fun i => norm_eq_one_of_mem _)),
      he.map_comm _, p.1, p.2.1, p.2.2, he.map_apply _⟩
  have hF : ∀ p i, (F p : V ≃ₗᵢ[ℂ] V) (e i) = J.qsmul ((p.2.1 i : ℍˣ) : ℍ) (e (p.1 i)) :=
    fun p i => he.map_apply _ i
  have hinj : Function.Injective F := by
    rintro ⟨π, d⟩ ⟨π', d'⟩ h
    have hi : ∀ i, π i = π' i ∧ ((d.1 i : ℍˣ) : ℍ) = ((d'.1 i : ℍˣ) : ℍ) := fun i => by
      have := hF (π, d) i
      rw [h, hF] at this
      exact eq_of_qsmul_eq he (Units.ne_zero _) this.symm
    refine Prod.ext (Equiv.ext fun i => (hi i).1) (Subtype.ext (funext fun i =>
      Subtype.ext (Units.ext (hi i).2)))
  have hsurj : Function.Surjective F := by
    rintro ⟨g, hgJ, π, d, hd, hg⟩
    refine ⟨(π, ⟨d, hd⟩), Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)⟩
    exact he.ext_of_comm (he.map_comm _) hgJ (fun i => by rw [he.map_apply, hg]) v
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_perm,
    Nat.card_eq_fintype_card, card_admissible hHK hKH]

end Order

/-! ### Conjugation -/

section Conj

/-- Symplectic irreducibility is invariant under conjugation by a transformation commuting
with `J`. -/
theorem isSymplecticallyIrreducible_of_conj {G G' : Subgroup (V ≃ₗᵢ[ℂ] V)} {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x)) (hw : ∀ g, w * g * w⁻¹ ∈ G' ↔ g ∈ G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G' : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) := by
  intro E hEJ hE
  have hinj : Function.Injective (Submodule.map (linMap w)) :=
    Submodule.map_injective_of_injective w.injective
  have hE'J : J.IsStable (E.map (linMap w)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨J x, hEJ x hx, (hwJ x).symm⟩
  have hE' : ∀ f ∈ linMaps (G' : Set (V ≃ₗᵢ[ℂ] V)),
      (E.map (linMap w)).map f ≤ E.map (linMap w) := by
    rintro _ ⟨g', hg', rfl⟩ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hg : w⁻¹ * g' * w ∈ G :=
      (hw _).mp (by rw [show w * (w⁻¹ * g' * w) * w⁻¹ = g' by group]; exact hg')
    refine ⟨(w⁻¹ * g' * w) x, hE _ ⟨_, hg, rfl⟩ ⟨x, hx, rfl⟩, ?_⟩
    change w (w⁻¹ (g' (w x))) = g' (w x)
    exact w.apply_symm_apply _
  rcases hirr _ hE'J hE' with h | h
  · exact Or.inl (hinj (h.trans (Submodule.map_bot _).symm))
  · refine Or.inr (hinj (h.trans ?_))
    rw [Submodule.map_top, show linMap w = (w.toLinearEquiv : V →ₗ[ℂ] V) from rfl,
      LinearEquiv.range]

omit [Fintype ι] [DecidableEq ι] in
/-- Conjugation of a monomial element by a transformation mapping frame vectors to multiples of
frame vectors. -/
theorem conj_apply_of_eq {e e' : ι → V} {w g : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x))
    (hgJ : ∀ x, J (g x) = g (J x)) {τ σ : Equiv.Perm ι} {q d : ι → ℍ} (hq : ∀ i, q i ≠ 0)
    (hw : ∀ i, w (e i) = J.qsmul (q i) (e' (τ i)))
    (hg : ∀ i, g (e i) = J.qsmul (d i) (e (σ i))) (i : ι) :
    (w * g * w⁻¹) (e' (τ i)) = J.qsmul ((q i)⁻¹ * d i * q (σ i)) (e' (τ (σ i))) := by
  have hinv : w⁻¹ (e' (τ i)) = J.qsmul (q i)⁻¹ (e i) := by
    apply w.injective
    rw [J.map_qsmul w hwJ, hw, ← J.mul_qsmul, inv_mul_cancel₀ (hq i), J.one_qsmul]
    exact w.apply_symm_apply _
  change w (g (w⁻¹ (e' (τ i)))) = _
  rw [hinv, J.map_qsmul g hgJ, hg, J.map_qsmul w hwJ, J.map_qsmul w hwJ, hw, ← J.mul_qsmul,
    ← J.mul_qsmul]

/-- A coefficient of an element of `G_n(K, H)` lies in `K`. -/
theorem exists_mem_of_apply_eq {K H : Subgroup ℍˣ} {e : ι → V} (he : J.IsFrame e)
    {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ monomialGroup J e K H) {a b : ι} {p : ℍ}
    (hgab : g (e a) = J.qsmul p (e b)) : ∃ k : K, ((k : ℍˣ) : ℍ) = p := by
  obtain ⟨-, π, d, -, hd⟩ := hg
  rw [hd] at hgab
  exact ⟨d a, (eq_of_qsmul_eq he (Units.ne_zero _) hgab).2⟩

end Conj

/-! ### The system of imprimitivity -/

section System

variable [FiniteDimensional ℂ V]

/-- **The square of a symplectic reflection fixes every line** of a system of imprimitivity:
a symplectic reflection maps every line onto itself, or it interchanges two lines and fixes the
others [Coh80, proof of Theorem 2.9]. -/
theorem sq_mem_of_mem_system {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {𝒲 : Set (Submodule ℂ V)}
    (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲)
    (h𝒲J : ∀ W ∈ 𝒲, J.IsStable W) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) {W : Submodule ℂ V} (hW : W ∈ 𝒲) {v : V}
    (hv : v ∈ W) : r (r v) ∈ W := by
  obtain ⟨e, he, hspan⟩ := exists_frame hG hirr h𝒲 h𝒲J
  by_cases hU : W.map (linMap r) = W
  · have h1 : ∀ x ∈ W, r x ∈ W := fun x hx => hU ▸ ⟨x, hx, rfl⟩
    exact h1 _ (h1 _ hv)
  · set U : 𝒲 := ⟨W, hW⟩
    set U' : 𝒲 := ⟨W.map (linMap r), ComplexReflectionGroup.map_mem_of_mem h𝒲 hrG hW⟩
    have hne : U ≠ U' := fun h => hU (congrArg Subtype.val h).symm
    obtain ⟨x, hx, hx', -⟩ := apply_frame_of_map_ne he hspan hG hirr h𝒲 h𝒲J hrG hr rfl hne
    have hrJ := hG.2.1 r hrG
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, J.zero_qsmul] at hx
      have := he.norm_eq U
      rw [← LinearIsometryEquiv.norm_map r, hx, norm_zero] at this
      exact zero_ne_one this
    have hfix : r (r (e U)) = e U := by
      rw [hx, J.map_qsmul r hrJ, hx', ← J.mul_qsmul, mul_inv_cancel₀ hx0, J.one_qsmul]
    have hfixJ : r (r (J (e U))) = J (e U) := by rw [← hrJ, ← hrJ, hfix]
    have hvU : v ∈ span ℂ {e U, J (e U)} := hspan U ▸ hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hvU
    simpa only [map_add, map_smul, hfix, hfixJ] using hv

omit [DecidableEq ι] in
/-- Let `u` commute with `J`, multiply `e i₀` by `c ≠ 1` and fix the other frame vectors. A
quaternionic line which `u` maps into itself is the line of `e i₀` or orthogonal to it. -/
theorem eq_line_or_coeff_eq_zero {e : ι → V} (he : J.IsFrame e) {u : V ≃ₗᵢ[ℂ] V}
    (huJ : ∀ x, J (u x) = u (J x)) {i₀ : ι} {c : ℍ} (hc : c ≠ 1)
    (hu₀ : u (e i₀) = J.qsmul c (e i₀)) (hu : ∀ k, k ≠ i₀ → u (e k) = e k)
    {W : Submodule ℂ V} (hWJ : J.IsStable W) (hW : finrank ℂ W = 2)
    (huW : ∀ v ∈ W, u v ∈ W) :
    W = span ℂ {e i₀, J (e i₀)} ∨ ∀ v ∈ W, J.frameCoeff e i₀ v = 0 := by
  by_cases h : ∀ v ∈ W, J.frameCoeff e i₀ v = 0
  · exact Or.inr h
  left
  push Not at h
  obtain ⟨v, hv, hq⟩ := h
  set q := J.frameCoeff e i₀ v
  have hdiff : u v - v = J.qsmul (q * (c - 1)) (e i₀) := by
    conv_lhs => rw [← he.sum_coeff_qsmul v]
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · rw [J.map_qsmul u huJ, hu₀, ← J.mul_qsmul, ← J.sub_qsmul, mul_sub, mul_one]
    · intro k _ hk
      rw [J.map_qsmul u huJ, hu k hk, sub_self]
    · simp
  set p := q * (c - 1)
  have hp : p ≠ 0 := mul_ne_zero hq (sub_ne_zero.mpr hc)
  set f := ((‖p‖⁻¹ : ℝ) : ℂ) • J.qsmul p (e i₀)
  have hf1 : ‖f‖ = 1 := by
    rw [norm_smul, J.norm_qsmul, he.norm_eq, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hfW : f ∈ W := W.smul_mem _ (hdiff ▸ W.sub_mem (huW v hv) hv)
  have hfL : f ∈ span ℂ {e i₀, J (e i₀)} :=
    Submodule.smul_mem _ _ (QuaternionicStructure.IsFrame.qsmul_mem_line (J := J) (e := e) p i₀)
  have hLJ : J.IsStable (span ℂ {e i₀, J (e i₀)}) := fun x hx =>
    QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := e) hx
  rw [eq_span_of_finrank_eq_two hWJ hW hfW hf1,
    eq_span_of_finrank_eq_two hLJ (he.finrank_line i₀) hfL hf1]

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- A nonzero subspace which, for every `i`, is the line of `e i` or orthogonal to it, is one of
the lines. -/
theorem exists_eq_line {e : ι → V} (he : J.IsFrame e) {W : Submodule ℂ V} (hW : W ≠ ⊥)
    (h : ∀ i, W = span ℂ {e i, J (e i)} ∨ ∀ v ∈ W, J.frameCoeff e i v = 0) :
    ∃ i, W = span ℂ {e i, J (e i)} := by
  by_contra hne
  push Not at hne
  apply hW
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot, ← he.sum_coeff_qsmul v]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [((h i).resolve_left (hne i)) v hv, J.zero_qsmul]

variable {K H K' H' : Subgroup ℍˣ} {e e' : ι → V} (he : J.IsFrame e) (he' : J.IsFrame e')
include he he'

/-- **Conjugating transformations are monomial if `H'` has an element of order `> 2`.** Let
`n ≥ 3`, and let `w` commute with `J` and conjugate `G_n(K, H)` to `G_n(K', H')`. If some
`h ∈ H'` has `h² ≠ 1`, then `w` maps every frame vector `e i` to a quaternionic multiple of a frame
vector `e' (τ i)`. -/
theorem exists_perm_of_conj [Finite K] [Finite K'] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H)
    (hHK' : H' ≤ K') (hn : 3 ≤ Fintype.card ι) {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x))
    (hw : ∀ g, w * g * w⁻¹ ∈ monomialGroup J e' K' H' ↔ g ∈ monomialGroup J e K H)
    {h : ℍˣ} (hh : h ∈ H') (hh2 : h ^ 2 ≠ 1) :
    ∃ (τ : Equiv.Perm ι) (q : ι → ℍ), (∀ i, q i ≠ 0) ∧
      ∀ i, w (e i) = J.qsmul (q i) (e' (τ i)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set G := monomialGroup J e K H
  have hG : IsSymplecticReflectionGroup J G := isSymplecticReflectionGroup_monomialGroup he hHK hKH
  have hh1 : h ≠ 1 := fun h1 => hh2 (by rw [h1, one_pow])
  have hirr' := isSymplecticallyIrreducible_monomialGroup (H := H') he' hn
    (x := ⟨h, hHK' hh⟩) (fun h1 => hh1 (congrArg Subtype.val h1))
  have hirr := isSymplecticallyIrreducible_of_conj hwJ hw hirr'
  have h𝒲 := isSystemOfImprimitivity_monomialGroup (K := K) (H := H) he (by omega)
  have h𝒲J : ∀ W ∈ Set.range (fun i => span ℂ {e i, J (e i)}), J.IsStable W := by
    rintro _ ⟨i, rfl⟩ x hx
    exact QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := e) hx
  have hc : (h : ℍ) * h ≠ 1 := fun h1 => hh2 (Units.ext (by rw [Units.val_pow_eq_pow_val, sq, h1]; rfl))
  -- The image `W i` of the `i`-th line is a line of `e'`.
  have hline : ∀ i, ∃ j, (span ℂ {e i, J (e i)}).map (linMap w) = span ℂ {e' j, J (e' j)} := by
    intro i
    set W := (span ℂ {e i, J (e i)}).map (linMap w)
    have hWJ : J.IsStable W := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨J x, QuaternionicStructure.IsFrame.map_mem_line (J := J) (e := e) hx, (hwJ x).symm⟩
    have hW2 : finrank ℂ W = 2 := by
      change finrank ℂ ((span ℂ {e i, J (e i)}).map (linMap w)) = 2
      rw [show linMap w = (w.toLinearEquiv : V →ₗ[ℂ] V) from rfl, LinearEquiv.finrank_map_eq,
        he.finrank_line]
    have hW0 : W ≠ ⊥ := by
      intro h0
      have : w (e i) ∈ W := ⟨e i, Submodule.subset_span (by simp), rfl⟩
      rw [h0, Submodule.mem_bot, LinearIsometryEquiv.map_eq_zero_iff] at this
      have h1 := he.norm_eq i
      rw [this, norm_zero] at h1
      exact zero_ne_one h1
    refine exists_eq_line he' hW0 fun j => ?_
    obtain ⟨t, htG, ht₀, htk, htr⟩ := exists_diag he' hHK' j hh
    have htJ := htG.1
    have hrG : w⁻¹ * t * w ∈ G :=
      (hw _).mp (by rw [show w * (w⁻¹ * t * w) * w⁻¹ = t by group]; exact htG)
    have hr : IsSymplecticReflection (linMap (w⁻¹ * t * w)) := by
      simpa only [inv_inv] using isSymplecticReflection_conj w⁻¹ (htr hh1)
    refine eq_line_or_coeff_eq_zero he' (u := t * t) (fun x => ?_) hc ?_ ?_ hWJ hW2 ?_
    · change J (t (t x)) = t (t (J x)); rw [htJ, htJ]
    · change t (t (e' j)) = _
      rw [ht₀, J.map_qsmul t htJ, ht₀, ← J.mul_qsmul]
    · intro k hk; change t (t (e' k)) = _; rw [htk k hk, htk k hk]
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨(w⁻¹ * t * w) ((w⁻¹ * t * w) v),
        sq_mem_of_mem_system hG hirr h𝒲 h𝒲J hrG hr ⟨i, rfl⟩ hv, ?_⟩
      have hww : ∀ y, w (w⁻¹ y) = y := fun y => w.apply_symm_apply y
      change w (w⁻¹ (t (w (w⁻¹ (t (w v)))))) = t (t (w v))
      rw [hww, hww]
  choose τ' hτ' using hline
  have hτinj : Function.Injective τ' := by
    intro i i' hii'
    have := (hτ' i).trans ((congrArg (fun j => span ℂ {e' j, J (e' j)}) hii').trans (hτ' i').symm)
    exact line_injective he (Submodule.map_injective_of_injective w.injective this)
  set τ := Equiv.ofBijective τ' (Finite.injective_iff_bijective.mp hτinj)
  have hq : ∀ i, ∃ q : ℍ, w (e i) = J.qsmul q (e' (τ i)) := fun i =>
    exists_qsmul_of_mem_span ((hτ' i) ▸ ⟨e i, Submodule.subset_span (by simp), rfl⟩)
  choose q hq using hq
  refine ⟨τ, q, fun i h0 => ?_, hq⟩
  have h1 := congrArg norm (hq i)
  rw [LinearIsometryEquiv.norm_map, he.norm_eq, h0, J.zero_qsmul, norm_zero] at h1
  exact one_ne_zero h1

/-- **Conjugation of `K` and `H`.** If `w` conjugates `G_n(K, H)` to `G_n(K', H')` and maps `e i`
to `q i • e' (τ i)`, then conjugation by `(q i₀)⁻¹` maps `K` into `K'` and `H` into `H'`. -/
theorem map_conj_le_of_eq [Finite K] (hHK : H ≤ K) (hKH' : ⁅K', K'⁆ ≤ H')
    (hn : 2 ≤ Fintype.card ι) {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x))
    (hw : ∀ g, w * g * w⁻¹ ∈ monomialGroup J e' K' H' ↔ g ∈ monomialGroup J e K H)
    {τ : Equiv.Perm ι} {q : ι → ℍ} (hq : ∀ i, q i ≠ 0)
    (hwe : ∀ i, w (e i) = J.qsmul (q i) (e' (τ i))) (i₀ : ι) :
    K.map (MulAut.conj (Units.mk0 (q i₀) (hq i₀))⁻¹).toMonoidHom ≤ K' ∧
      H.map (MulAut.conj (Units.mk0 (q i₀) (hq i₀))⁻¹).toMonoidHom ≤ H' := by
  have hval : ∀ x : ℍˣ, (((MulAut.conj (Units.mk0 (q i₀) (hq i₀))⁻¹).toMonoidHom x : ℍˣ) : ℍ) =
      (q i₀)⁻¹ * x * q i₀ := fun x => by
    simp [Units.val_inv_eq_inv_val]
  obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    let d : ι → K := fun k => if k = i₀ then ⟨x, hx⟩ else if k = i₁ then ⟨x, hx⟩⁻¹ else 1
    have hd : (∏ k, Group.Abelianization.of (d k)) ∈ abelImage K H := by
      rw [Finset.prod_eq_mul i₀ i₁ hi₁.symm (fun k _ hk => by simp [d, hk.1, hk.2])
        (by simp) (by simp)]
      simp only [d, ↓reduceIte, hi₁, map_inv, mul_inv_cancel]
      exact (abelImage K H).one_mem
    obtain ⟨g, hgG, hg⟩ := exists_mem_monomialGroup he (1 : Equiv.Perm ι) d hd
    have hg' := (hw g).mpr hgG
    have hc := conj_apply_of_eq hwJ hgG.1 hq hwe hg i₀
    simp only [Equiv.Perm.one_apply, d, ↓reduceIte] at hc
    obtain ⟨k, hk⟩ := exists_mem_of_apply_eq he' hg' hc
    convert k.2
    exact Units.ext (by rw [hval, hk])
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, htG, ht₀, htk, -⟩ := exists_diag he hHK i₀ hx
    let d : ι → ℍ := fun k => if k = i₀ then (x : ℍ) else 1
    have ht : ∀ k, t (e k) = J.qsmul (d k) (e ((1 : Equiv.Perm ι) k)) := fun k => by
      by_cases hk : k = i₀
      · subst hk; simp [d, ht₀]
      · simp [d, hk, htk k hk]
    have hg' := (hw t).mpr htG
    obtain ⟨-, π', d', hd', hg'e⟩ := hg'
    have hc := conj_apply_of_eq hwJ htG.1 hq hwe ht
    have hd'k : ∀ k, ((d' (τ k) : ℍˣ) : ℍ) = (q k)⁻¹ * d k * q k := fun k => by
      have h1 := hc k
      rw [hg'e] at h1
      simp only [Equiv.Perm.one_apply] at h1
      have h0 : (q k)⁻¹ * d k * q k ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (inv_ne_zero (hq k)) ?_) (hq k)
        by_cases hk : k = i₀ <;> simp [d, hk]
      exact (eq_of_qsmul_eq he' (Units.ne_zero _) (h1.trans rfl)).2
    have hprod : (∏ l, Group.Abelianization.of (d' l)) = Group.Abelianization.of (d' (τ i₀)) := by
      refine Finset.prod_eq_single (τ i₀) (fun l _ hl => ?_) (by simp)
      obtain ⟨k, rfl⟩ := τ.surjective l
      have hk : k ≠ i₀ := fun h => hl (by rw [h])
      have : d' (τ k) = 1 := Subtype.ext (Units.ext (by
        rw [hd'k]; simp [d, hk, inv_mul_cancel₀ (hq k)]))
      rw [this, map_one]
    rw [hprod, of_mem_abelImage_iff hKH'] at hd'
    convert hd'
    exact Units.ext (by rw [hval, hd'k]; simp [d])

end System

/-! ### Finite groups of quaternions with `[K, K] ⊆ {±1}` -/

section SmallCommutator

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem coeComplex_inj {c d : ℂ} (h : (c : ℍ) = d) : c = d :=
  Complex.ext (by simpa using congrArg (fun q : ℍ => q.re) h)
    (by simpa using congrArg (fun q : ℍ => q.imI) h)

/-- **`|C_m| = m`.** -/
theorem card_cyclicQ (m : ℕ) [NeZero m] : Nat.card (cyclicQ m) = m := by
  have hmem : ∀ u : rootsOfUnity m ℂ, ((u : ℂˣ) : ℂ) ^ m = 1 := fun u => by
    have := (mem_rootsOfUnity m (u : ℂˣ)).mp u.2
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have hne : ∀ u : rootsOfUnity m ℂ, (((u : ℂˣ) : ℂ) : ℍ) ≠ 0 := fun u h =>
    (u : ℂˣ).ne_zero (coeComplex_inj (h.trans coeComplex_zero.symm))
  let F : rootsOfUnity m ℂ → cyclicQ m := fun u =>
    ⟨Units.mk0 _ (hne u), (u : ℂˣ), hmem u, rfl⟩
  have hF : Function.Bijective F := by
    refine ⟨fun u v h => ?_, ?_⟩
    · have := congrArg (fun z : cyclicQ m => ((z : ℍˣ) : ℍ)) h
      simp only [F, Units.val_mk0] at this
      exact Subtype.ext (Units.ext (coeComplex_inj this))
    · rintro ⟨z, c, hc, hz⟩
      have hc0 : c ≠ 0 := fun h => by
        rw [h, zero_pow (NeZero.ne m)] at hc; exact zero_ne_one hc
      refine ⟨⟨Units.mk0 c hc0, (mem_rootsOfUnity m _).mpr (Units.ext (by simp [hc]))⟩, ?_⟩
      exact Subtype.ext (Units.ext (by simp [F, hz]))
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Complex.card_rootsOfUnity]

/-- The elements of `C₂` are `±1`. -/
theorem eq_one_or_neg_one_of_mem_cyclicQ_two {z : ℍˣ} (hz : z ∈ cyclicQ 2) : z = 1 ∨ z = -1 := by
  obtain ⟨c, hc, hz⟩ := hz
  refine eq_one_or_neg_one_of_sq (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, hz, pow_two, ← coeComplex_mul, ← pow_two, hc]; rfl

theorem mem_cyclicQ_two_iff_sq {z : ℍˣ} : z ∈ cyclicQ 2 ↔ z ^ 2 = 1 := by
  constructor
  · intro hz
    rcases eq_one_or_neg_one_of_mem_cyclicQ_two hz with rfl | rfl <;> simp
  · intro hz
    rcases eq_one_or_neg_one_of_sq hz with rfl | rfl
    · exact (cyclicQ 2).one_mem
    · exact ⟨-1, by norm_num, by ext <;> simp⟩

/-- `C₂ = {±1}` is central. -/
theorem conj_eq_of_mem_cyclicQ_two {z : ℍˣ} (hz : z ∈ cyclicQ 2) (r : ℍˣ) : r * z * r⁻¹ = z := by
  rcases eq_one_or_neg_one_of_mem_cyclicQ_two hz with rfl | rfl <;> simp

theorem map_conj_eq_of_le_cyclicQ_two {H : Subgroup ℍˣ} (hH : H ≤ cyclicQ 2) (r : ℍˣ) :
    H.map (MulAut.conj r).toMonoidHom = H := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [conj_eq_of_mem_cyclicQ_two (hH hy)]
  · intro hx; exact ⟨x, hx, conj_eq_of_mem_cyclicQ_two (hH hx) r⟩

theorem commutator_map_le {K : Subgroup ℍˣ} (hK : ⁅K, K⁆ ≤ cyclicQ 2) (r : ℍˣ) :
    ⁅K.map (MulAut.conj r).toMonoidHom, K.map (MulAut.conj r).toMonoidHom⁆ ≤ cyclicQ 2 := by
  rw [← Subgroup.map_commutator, ← map_conj_eq_of_le_cyclicQ_two le_rfl r]
  exact Subgroup.map_mono hK

/-- If `[K, K] ⊆ {±1}`, the squares of elements of `K` commute. -/
theorem sq_comm_of_commutator_le {K : Subgroup ℍˣ} (hK : ⁅K, K⁆ ≤ cyclicQ 2) {x y : ℍˣ}
    (hx : x ∈ K) (hy : y ∈ K) : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by
  have hc := hK (Subgroup.commutator_mem_commutator hx hy)
  rw [commutatorElement_def] at hc
  rcases eq_one_or_neg_one_of_mem_cyclicQ_two hc with h | h
  · have hxy : Commute x y := by
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [h, one_mul]
    exact (hxy.pow_pow 2 2).eq
  · have hxy : x * y = -(y * x) := by
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = -(y * x) := by rw [h, neg_one_mul]
    have h2 : Commute (x ^ 2) y := by
      change x ^ 2 * y = y * x ^ 2
      rw [pow_two, mul_assoc, hxy, mul_neg, ← mul_assoc, hxy, neg_mul, neg_neg, mul_assoc]
    exact (h2.pow_right 2).eq

/-- **Finite groups of quaternions with `[K, K] ⊆ {±1}`.** Such a group is conjugate to the cyclic
group `C_m` with `m = |K|` or to the quaternion group `D₂` of order `8`. -/
theorem conj_of_commutator_le (K : Subgroup ℍˣ) [Finite K] (hK : ⁅K, K⁆ ≤ cyclicQ 2) :
    (∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = cyclicQ (Nat.card K)) ∨
      ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = dicyclicQ 2 := by
  have hcard : ∀ r : ℍˣ, Nat.card (K.map (MulAut.conj r).toMonoidHom) = Nat.card K := fun r =>
    Subgroup.card_map_of_injective (MulAut.conj r).injective
  -- A conjugate of `K` inside some `C_m` is `C_{|K|}`.
  have hcyc : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≤ cyclicQ m →
      K.map (MulAut.conj r).toMonoidHom = cyclicQ (Nat.card K) := by
    intro r m hle
    set L := K.map (MulAut.conj r).toMonoidHom
    have : Finite L := Finite.of_injective _ (Subgroup.equivMapOfInjective K _
      (MulAut.conj r).injective).symm.injective
    have hN : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
    have : Finite (cyclicQ (Nat.card K)) := Nat.finite_of_card_ne_zero (by
      rw [card_cyclicQ]; exact NeZero.ne _)
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) (by rw [card_cyclicQ, hcard])
    obtain ⟨c, -, hxc⟩ := hle hx
    refine ⟨c, ?_, hxc⟩
    have hpow : x ^ Nat.card K = 1 := by
      have : (⟨x, hx⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
      rw [hcard] at this
      exact congrArg Subtype.val this
    have := congrArg Units.val hpow
    rw [Units.val_pow_eq_pow_val, hxc, Units.val_one, ← coe_complex_pow,
      ← coeComplex_one] at this
    exact coeComplex_inj this
  -- A conjugate of `K` is not `D_m` with `m ≥ 3`.
  have hdic : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom = dicyclicQ m → 0 < m →
      m ≤ 2 := by
    intro r m h hm
    have hL := commutator_map_le hK r
    rw [h] at hL
    have hc := hL (Subgroup.commutator_mem_commutator (ωD_mem hm) (kD_mem m))
    rw [commutatorElement_def] at hc
    have hk : kD * (ωD m)⁻¹ * kD⁻¹ = ωD m := by
      rw [kD_conj (n := 2 * m) (by omega) ((cyclicQ (2 * m)).inv_mem (ωD_mem_cyclicQ hm)),
        inv_inv]
    have hω : ωD m * kD * (ωD m)⁻¹ * kD⁻¹ = ωD m ^ 2 := by
      rw [pow_two]
      calc ωD m * kD * (ωD m)⁻¹ * kD⁻¹ = ωD m * (kD * (ωD m)⁻¹ * kD⁻¹) := by group
        _ = ωD m * ωD m := by rw [hk]
    rw [hω, mem_cyclicQ_two_iff_sq, ← pow_mul, ωD_pow_eq_one_iff hm] at hc
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_dvd (by norm_num) hc) (by norm_num)
  -- `T`, `O`, `I` have two elements whose squares do not commute.
  have hsq : ∀ (r : ℍˣ) (L : Subgroup ℍˣ), K.map (MulAut.conj r).toMonoidHom = L →
      ∀ x y, x ∈ L → y ∈ L → x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by
    intro r L h x y hx hy
    have hL := commutator_map_le hK r
    rw [h] at hL
    exact sq_comm_of_commutator_le hL hx hy
  rcases finite_subgroup_quaternion K with ⟨r, h⟩ | ⟨r, m, hm, h⟩ | h24
  · exact Or.inl ⟨r, h⟩
  · have := hdic r m h (by omega)
    obtain rfl : m = 2 := by omega
    exact Or.inr ⟨r, h⟩
  · by_cases hc : ∃ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom = cyclicQ m ∨
        K.map (MulAut.conj r).toMonoidHom = dicyclicQ m
    · obtain ⟨r, m, h | h⟩ := hc
      · exact Or.inl ⟨r, hcyc r m h.le⟩
      · exfalso
        have h24' : 24 ≤ Nat.card (dicyclicQ m) := by rw [← h, hcard]; omega
        by_cases hm : m ≤ 2
        · exact card_dicyclicQ_ne_of_le hm h24'
        · have := hdic r m h (by omega); omega
    · push Not at hc
      have hK' : ∀ (r : ℍˣ) (m : ℕ), K.map (MulAut.conj r).toMonoidHom ≠ cyclicQ m ∧
          K.map (MulAut.conj r).toMonoidHom ≠ dicyclicQ m := hc
      exfalso
      rcases card_of_not_conj hK' with h | h | h
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenT hK' cohenT_not_conj (by rw [h, card_cohenT])
        exact cohenT_sq_ne (hsq r _ hr _ _ ωu_mem_cohenT (cohenT.mul_mem (cohenT.mul_mem
          iu_mem_cohenT ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT)))
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenO hK' cohenO_not_conj (by rw [h, card_cohenO])
        have hle := cohenT_lt_cohenO.le
        exact cohenT_sq_ne (hsq r _ hr _ _ (hle ωu_mem_cohenT) (hle (cohenT.mul_mem
          (cohenT.mul_mem iu_mem_cohenT ωu_mem_cohenT) (cohenT.inv_mem iu_mem_cohenT))))
      · obtain ⟨r, hr⟩ := conj_of_card_eq K cohenI hK' cohenI_not_conj (by rw [h, card_cohenI])
        exact cohenI_sq_ne (hsq r _ hr _ _ σu_mem_cohenI (cohenI.mul_mem (cohenI.mul_mem
          iu_mem_cohenI σu_mem_cohenI) (cohenI.inv_mem iu_mem_cohenI)))

/-- Conjugates of generators of `ℍ` generate `ℍ`. -/
theorem mem_adjoin_conj {a b : ℍˣ} (hab : ∀ h : ℍ, h ∈ Algebra.adjoin ℝ ({(a : ℍ), (b : ℍ)} : Set ℍ))
    (r : ℍˣ) (h : ℍ) :
    h ∈ Algebra.adjoin ℝ ({((r * a * r⁻¹ : ℍˣ) : ℍ), ((r * b * r⁻¹ : ℍˣ) : ℍ)} : Set ℍ) := by
  set S := Algebra.adjoin ℝ ({((r * a * r⁻¹ : ℍˣ) : ℍ), ((r * b * r⁻¹ : ℍˣ) : ℍ)} : Set ℍ)
  have hrr : (r : ℍ) * ((r⁻¹ : ℍˣ) : ℍ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hrr' : ((r⁻¹ : ℍˣ) : ℍ) * (r : ℍ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have key : ∀ y, y ∈ Algebra.adjoin ℝ ({(a : ℍ), (b : ℍ)} : Set ℍ) →
      (r : ℍ) * y * ((r⁻¹ : ℍˣ) : ℍ) ∈ S := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inl (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
    | algebraMap c =>
      rw [← Algebra.commutes, mul_assoc, hrr, mul_one]; exact S.algebraMap_mem c
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact S.add_mem hx hy
    | mul x y _ _ hx hy =>
      have e : (r : ℍ) * x * ((r⁻¹ : ℍˣ) : ℍ) * ((r : ℍ) * y * ((r⁻¹ : ℍˣ) : ℍ)) =
          (r : ℍ) * (x * y) * ((r⁻¹ : ℍˣ) : ℍ) := by
        rw [show (r : ℍ) * x * ((r⁻¹ : ℍˣ) : ℍ) * ((r : ℍ) * y * ((r⁻¹ : ℍˣ) : ℍ)) =
          (r : ℍ) * x * (((r⁻¹ : ℍˣ) : ℍ) * r) * y * ((r⁻¹ : ℍˣ) : ℍ) by noncomm_ring, hrr',
          mul_one]
        noncomm_ring
      rw [← e]
      exact S.mul_mem hx hy
  have := key _ (hab (((r⁻¹ : ℍˣ) : ℍ) * h * r))
  rwa [show (r : ℍ) * (((r⁻¹ : ℍˣ) : ℍ) * h * r) * ((r⁻¹ : ℍˣ) : ℍ) =
    ((r : ℍ) * ((r⁻¹ : ℍˣ) : ℍ)) * h * ((r : ℍ) * ((r⁻¹ : ℍˣ) : ℍ)) by noncomm_ring, hrr,
    one_mul, mul_one] at this

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `h a^k = h' b^k` with `k ≥ 2`, `a, b > 0` and `h, h' ∈ {1, 2}`, then `a = b` and `h = h'`. -/
theorem eq_of_mul_pow_eq {k a b h h' : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hh : h = 1 ∨ h = 2) (hh' : h' = 1 ∨ h' = 2) (heq : h * a ^ k = h' * b ^ k) :
    a = b ∧ h = h' := by
  have key : ∀ {a b : ℕ}, 0 < a → 0 < b → a ^ k ≠ 2 * b ^ k := by
    intro a b ha hb hab
    have h1 := congrArg (fun n => n.factorization 2) hab
    simp only [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero _ hb.ne'),
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self] at h1
    have h2 : b.factorization 2 + 1 ≤ a.factorization 2 := by
      by_contra h3
      have : k * a.factorization 2 ≤ k * b.factorization 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    have : k * (b.factorization 2 + 1) ≤ k * a.factorization 2 := Nat.mul_le_mul_left _ h2
    nlinarith
  have hk0 : k ≠ 0 := by omega
  rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl
  · exact ⟨Nat.pow_left_injective hk0 (by simpa using heq), rfl⟩
  · exact absurd (by simpa using heq) (key ha hb)
  · exact absurd (by simpa using heq.symm) (key hb ha)
  · exact ⟨Nat.pow_left_injective hk0 (by simpa using heq), rfl⟩

end SmallCommutator

/-! ### Complex and proper groups `G_n(K, H)` -/

section Complex

variable {K H : Subgroup ℍˣ} {e : ι → V} (he : J.IsFrame e)
include he

omit [DecidableEq ι] in
/-- **`G_n(K, H)` is complex for cyclic `K`.** If a conjugate `r K r⁻¹` consists of complex
numbers, the span of the vectors `r • e i` is invariant. -/
theorem isComplex_monomialGroup [FiniteDimensional ℂ V] {r : ℍˣ} {m : ℕ}
    (hK : K.map (MulAut.conj r).toMonoidHom ≤ cyclicQ m) :
    IsComplex J (linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) := by
  set f : ι → V := fun i => J.qsmul (r : ℍ) (e i)
  set W := span ℂ (Set.range f)
  have hrr : ((r⁻¹ : ℍˣ) : ℍ) * (r : ℍ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨g, ⟨hgJ, π, d, -, hg⟩, rfl⟩
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := hK ⟨(d i : ℍˣ), (d i).2, rfl⟩
    have hc' : (r : ℍ) * ((d i : ℍˣ) : ℍ) = (c : ℍ) * r := by
      rw [← hc]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, mul_assoc, hrr,
        mul_one]
    change g (J.qsmul (r : ℍ) (e i)) ∈ W
    rw [J.map_qsmul g hgJ, hg, ← J.mul_qsmul, hc', J.mul_qsmul, J.coe_qsmul]
    exact W.smul_mem c (Submodule.subset_span ⟨π i, rfl⟩)
  · have hsup : W ⊔ J.mapSubmodule W = ⊤ := by
      rw [eq_top_iff]
      refine le_trans he.span_eq (Submodule.span_le.mpr ?_)
      have hmem : ∀ i, e i ∈ W ⊔ J.mapSubmodule W := by
        intro i
        have : e i = J.qsmul ((r⁻¹ : ℍˣ) : ℍ) (f i) := by
          simp only [f, ← J.mul_qsmul, hrr, J.one_qsmul]
        rw [this, J.qsmul_def]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (QuaternionicStructure.map_mem_mapSubmodule _ (Submodule.subset_span ⟨i, rfl⟩))))
      rintro _ ⟨i | i, rfl⟩
      · exact hmem i
      · exact J.isStable_sup W _ (hmem i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (J.mapSubmodule W)
    rw [hsup, finrank_top, J.finrank_mapSubmodule] at h1
    have h2 : finrank ℂ W ≤ Fintype.card ι := finrank_range_le_card f
    have h3 : finrank ℂ V = 2 * Fintype.card ι := by
      rw [finrank_eq_card_basis he.basis.toBasis, Fintype.card_sum]; ring
    have h4 : finrank ℂ ↥(W ⊓ J.mapSubmodule W) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h4
  · rw [eq_top_iff]
    refine le_trans he.span_eq (Submodule.span_le.mpr ?_)
    have hmem : ∀ i, e i ∈ W ⊔ J.mapSubmodule W := by
      intro i
      have : e i = J.qsmul ((r⁻¹ : ℍˣ) : ℍ) (f i) := by
        simp only [f, ← J.mul_qsmul, hrr, J.one_qsmul]
      rw [this, J.qsmul_def]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _
          (QuaternionicStructure.map_mem_mapSubmodule _ (Submodule.subset_span ⟨i, rfl⟩))))
    rintro _ ⟨i | i, rfl⟩
    · exact hmem i
    · exact J.isStable_sup W _ (hmem i)

/-- **`G_n(K, H)` is proper if `H ≠ 1` and `K` generates `ℍ`.** For an invariant subspace `W`
with `V = W ⊕ J W`, the element `diag(h₀, 1, …, 1)`, `h₀ ∈ H`, `h₀ ≠ 1`, shows that `W` contains
the vectors `q (1 - h₀) e₁` for the components `q e₁` of its vectors, and the elements
`diag(x, x⁻¹, 1, …)` with `x ∈ K` show that the `q` with `q e₁ ∈ W` form a right ideal of `ℍ`. -/
theorem not_isComplex_monomialGroup_of_mem [Finite K] [FiniteDimensional ℂ V]
    (hn : 2 ≤ Fintype.card ι) (hHK : H ≤ K) {h₀ : ℍˣ} (hh₀ : h₀ ∈ H) (hh₁ : h₀ ≠ 1) {a b : ℍˣ}
    (ha : a ∈ K) (hb : b ∈ K)
    (hab : ∀ h : ℍ, h ∈ Algebra.adjoin ℝ ({(a : ℍ), (b : ℍ)} : Set ℍ)) :
    ¬ IsComplex J (linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) := by
  rintro ⟨W, hinv, hinf, hsup⟩
  set G := monomialGroup J e K H
  have hW : ∀ g ∈ G, ∀ v ∈ W, g v ∈ W := fun g hg v hv => hinv _ ⟨g, hg, rfl⟩ ⟨v, hv, rfl⟩
  have hne : ∀ i, e i ≠ 0 := fun i h0 => by
    have := he.norm_eq i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hu : (1 : ℍ) - h₀ ≠ 0 := fun e =>
    hh₁ (Units.ext (by rw [Units.val_one]; exact (sub_eq_zero.mp e).symm))
  -- The components of vectors of `W`, multiplied by `1 - h₀`, lie in `W`.
  have hproj : ∀ i, ∀ v ∈ W, J.qsmul (J.frameCoeff e i v * (1 - h₀)) (e i) ∈ W := by
    intro i v hv
    obtain ⟨s, hsG, hs₀, hsk, -⟩ := exists_diag he hHK i hh₀
    have hdiff : v - s v = J.qsmul (J.frameCoeff e i v * (1 - h₀)) (e i) := by
      conv_lhs => rw [← he.sum_coeff_qsmul v]
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [J.map_qsmul s hsG.1, hs₀, ← J.mul_qsmul, mul_sub, mul_one, J.sub_qsmul]
      · intro k _ hk; rw [J.map_qsmul s hsG.1, hsk k hk, sub_self]
      · simp
    exact hdiff ▸ W.sub_mem hv (hW s hsG v hv)
  -- Right multiplication by elements of `K`.
  have hright : ∀ i (p : ℍ), J.qsmul p (e i) ∈ W → ∀ x ∈ K, J.qsmul (p * x) (e i) ∈ W := by
    intro i p hp x hx
    obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    let d : ι → K := fun k => if k = i then ⟨x, hx⟩ else if k = i₁ then ⟨x, hx⟩⁻¹ else 1
    have hd : (∏ k, Group.Abelianization.of (d k)) ∈ abelImage K H := by
      rw [Finset.prod_eq_mul i i₁ hi₁.symm (fun k _ hk => by simp [d, hk.1, hk.2])
        (by simp) (by simp)]
      simp only [d, ↓reduceIte, hi₁, map_inv, mul_inv_cancel]
      exact (abelImage K H).one_mem
    obtain ⟨g, hgG, hg⟩ := exists_mem_monomialGroup he (1 : Equiv.Perm ι) d hd
    have := hW g hgG _ hp
    rw [J.map_qsmul g hgG.1, hg, Equiv.Perm.one_apply, ← J.mul_qsmul] at this
    simpa only [d, ↓reduceIte] using this
  have hall : ∀ i (h : ℍ) (p : ℍ), J.qsmul p (e i) ∈ W → J.qsmul (p * h) (e i) ∈ W := by
    intro i h
    induction hab h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact fun p hp => hright i p hp a ha
      · exact fun p hp => hright i p hp b hb
    | algebraMap c =>
      intro p hp
      rw [Quaternion.algebraMap_def, ← Quaternion.coe_commutes,
        show ((c : ℝ) : ℍ) = ((c : ℂ) : ℍ) by ext <;> simp, J.mul_qsmul, J.coe_qsmul]
      exact W.smul_mem _ hp
    | add x y _ _ hx hy =>
      intro p hp; rw [mul_add, J.add_qsmul]; exact W.add_mem (hx p hp) (hy p hp)
    | mul x y _ _ hx hy =>
      intro p hp; rw [← mul_assoc]; exact hy _ (hx p hp)
  -- Every coordinate of every vector of `W` vanishes.
  have hzero : ∀ i, ∀ v ∈ W, J.frameCoeff e i v = 0 := by
    intro i v hv
    by_contra hq
    set p := J.frameCoeff e i v * (1 - h₀)
    have hp : p ≠ 0 := mul_ne_zero hq hu
    have h1 : e i ∈ W := by
      have := hall i p⁻¹ p (hproj i v hv)
      rwa [mul_inv_cancel₀ hp, J.one_qsmul] at this
    have h2 : J (e i) ∈ W := by
      have := hall i (p⁻¹ * qj) p (hproj i v hv)
      rwa [← mul_assoc, mul_inv_cancel₀ hp, one_mul,
        show J.qsmul qj (e i) = J (e i) by
          simp only [QuaternionicStructure.qsmul_def, qj, QuaternionicStructure.fst,
            QuaternionicStructure.snd]
          rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, show (⟨1, 0⟩ : ℂ) = 1 from rfl, zero_smul,
            one_smul, zero_add]]
        at this
    have h3 : J (e i) ∈ W ⊓ J.mapSubmodule W :=
      ⟨h2, QuaternionicStructure.map_mem_mapSubmodule _ h1⟩
    rw [hinf, Submodule.mem_bot] at h3
    have := J.norm_map (e i)
    rw [h3, norm_zero, he.norm_eq] at this
    exact zero_ne_one this
  have hWbot : W = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot, ← he.sum_coeff_qsmul v]
    exact Finset.sum_eq_zero fun i _ => by rw [hzero i v hv, J.zero_qsmul]
  rw [hWbot, QuaternionicStructure.mapSubmodule_bot, bot_sup_eq] at hsup
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact hne i₀ (by rw [← Submodule.mem_bot ℂ, hsup]; trivial)

/-- **`G_n(K, H)` is proper if `-1 ∈ H` and `K` generates `ℍ`.** -/
theorem not_isComplex_monomialGroup [Finite K] [FiniteDimensional ℂ V]
    (hn : 2 ≤ Fintype.card ι) (hHK : H ≤ K) (hm : -1 ∈ H) {a b : ℍˣ} (ha : a ∈ K) (hb : b ∈ K)
    (hab : ∀ h : ℍ, h ∈ Algebra.adjoin ℝ ({(a : ℍ), (b : ℍ)} : Set ℍ)) :
    ¬ IsComplex J (linMaps (monomialGroup J e K H : Set (V ≃ₗᵢ[ℂ] V))) :=
  not_isComplex_monomialGroup_of_mem he hn hHK hm neg_one_ne_one_units ha hb hab

end Complex

/-! ### Uniqueness of `K` and `H` -/

section Uniqueness

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_conj_one (K : Subgroup ℍˣ) : K.map (MulAut.conj (1 : ℍˣ)).toMonoidHom = K := by
  ext x; simp

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem map_conj_trans {K L M : Subgroup ℍˣ} {r s : ℍˣ}
    (h1 : K.map (MulAut.conj r).toMonoidHom = M) (h2 : L.map (MulAut.conj s).toMonoidHom = M) :
    K.map (MulAut.conj (s⁻¹ * r)).toMonoidHom = L := by
  have hc : ∀ a b : ℍˣ, (MulAut.conj (a * b)).toMonoidHom =
      (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom := fun a b =>
    MonoidHom.ext fun x => by simp [mul_assoc]
  rw [hc, ← Subgroup.map_map, h1, ← h2, Subgroup.map_map, ← hc, inv_mul_cancel, map_conj_one]

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
theorem mem_of_map_conj {K L : Subgroup ℍˣ} {r : ℍˣ} (h : K.map (MulAut.conj r).toMonoidHom = L)
    {x : ℍˣ} (hx : x ∈ L) : r⁻¹ * x * r⁻¹⁻¹ ∈ K := by
  rw [← h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [mul_assoc] using hy

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- If `K` is conjugate to `D₂` and `[K, K] ≤ H`, then `-1 ∈ H`. -/
theorem neg_one_mem_of_map_conj {K H : Subgroup ℍˣ} {r : ℍˣ}
    (h : K.map (MulAut.conj r).toMonoidHom = dicyclicQ 2) (hKH : ⁅K, K⁆ ≤ H) : -1 ∈ H := by
  have ha := mem_of_map_conj h iu_mem_dicyclicQ
  have hb := mem_of_map_conj h ju_mem_dicyclicQ
  have hc := hKH (Subgroup.commutator_mem_commutator ha hb)
  have hij : iu * ju = -(ju * iu) := Units.ext (by
    simp only [Units.val_mul, Units.val_neg, val_iu, val_ju]; ext <;> simp)
  have hij' : iu * ju * iu⁻¹ * ju⁻¹ = -1 := by
    rw [hij]; simp [mul_assoc]
  rw [commutatorElement_def,
    show r⁻¹ * iu * r⁻¹⁻¹ * (r⁻¹ * ju * r⁻¹⁻¹) * (r⁻¹ * iu * r⁻¹⁻¹)⁻¹ * (r⁻¹ * ju * r⁻¹⁻¹)⁻¹ =
      r⁻¹ * (iu * ju * iu⁻¹ * ju⁻¹) * r⁻¹⁻¹ by group, hij',
    conj_eq_of_mem_cyclicQ_two (mem_cyclicQ_two_iff_sq.mpr (by simp))] at hc
  exact hc

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] in
/-- Subgroups of `C₂` of the same order are equal. -/
theorem eq_of_le_cyclicQ_two {H H' : Subgroup ℍˣ} (hH : H ≤ cyclicQ 2) (hH' : H' ≤ cyclicQ 2)
    (h : Nat.card H = Nat.card H') : H = H' := by
  have : Finite (cyclicQ 2) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; norm_num)
  have hle : ∀ L : Subgroup ℍˣ, L ≤ cyclicQ 2 → Nat.card L = 1 ∨ L = cyclicQ 2 := by
    intro L hL
    have : Finite L := Finite.of_injective _ (Subgroup.inclusion_injective hL)
    have h1 : Nat.card L ≤ 2 := (Subgroup.card_le_of_le hL).trans (card_cyclicQ 2).le
    have h2 : 0 < Nat.card L := Nat.card_pos
    rcases (by omega : Nat.card L = 1 ∨ Nat.card L = 2) with h | h
    · exact Or.inl h
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hL (by rw [card_cyclicQ, h]))
  rcases hle H hH with h1 | h1 <;> rcases hle H' hH' with h2 | h2
  · rw [Subgroup.eq_bot_of_card_eq H h1, Subgroup.eq_bot_of_card_eq H' h2]
  · rw [h1, h2, card_cyclicQ] at h; omega
  · rw [h1, h2, card_cyclicQ] at h; omega
  · rw [h1, h2]

variable [FiniteDimensional ℂ V] {K H K' H' : Subgroup ℍˣ} {e e' : ι → V}
  (he : J.IsFrame e) (he' : J.IsFrame e')
include he he'

/-- The case of `conj_of_monomialGroup_conj` where `H'` has an element of order `> 2`. -/
theorem conj_of_monomialGroup_conj_of_mem [Finite K] [Finite K'] (hHK : H ≤ K)
    (hKH : ⁅K, K⁆ ≤ H) (hHK' : H' ≤ K') (hKH' : ⁅K', K'⁆ ≤ H') (hn : 3 ≤ Fintype.card ι)
    {w : V ≃ₗᵢ[ℂ] V} (hwJ : ∀ x, J (w x) = w (J x))
    (hw : ∀ g, w * g * w⁻¹ ∈ monomialGroup J e' K' H' ↔ g ∈ monomialGroup J e K H)
    {h : ℍˣ} (hh : h ∈ H') (hh2 : h ^ 2 ≠ 1) :
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = K' ∧
      H.map (MulAut.conj r).toMonoidHom = H' := by
  obtain ⟨τ, q, hq, hwe⟩ := exists_perm_of_conj he he' hHK hKH hHK' hn hwJ hw hh hh2
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set r := (Units.mk0 (q i₀) (hq i₀))⁻¹
  obtain ⟨hK1, hH1⟩ := map_conj_le_of_eq he he' hHK hKH' (by omega) hwJ hw hq hwe i₀
  have hwJ' : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    apply w.injective
    rw [← hwJ]
    change J (w (w.symm x)) = w (w.symm (J x))
    rw [w.apply_symm_apply, w.apply_symm_apply]
  have hw' : ∀ g, w⁻¹ * g * w⁻¹⁻¹ ∈ monomialGroup J e K H ↔ g ∈ monomialGroup J e' K' H' :=
    fun g => by rw [← hw, inv_inv, show w * (w⁻¹ * g * w) * w⁻¹ = g by group]
  have hq' : ∀ j, (q (τ.symm j))⁻¹ ≠ 0 := fun j => inv_ne_zero (hq _)
  have hwe' : ∀ j, w⁻¹ (e' j) = J.qsmul (q (τ.symm j))⁻¹ (e (τ.symm j)) := fun j => by
    apply w.injective
    rw [J.map_qsmul w hwJ, hwe, ← J.mul_qsmul, inv_mul_cancel₀ (hq _), J.one_qsmul,
      τ.apply_symm_apply]
    exact w.apply_symm_apply _
  obtain ⟨hK2, hH2⟩ := map_conj_le_of_eq he' he hHK' hKH (by omega) hwJ' hw' hq' hwe' (τ i₀)
  have hr : (Units.mk0 ((q (τ.symm (τ i₀)))⁻¹) (hq' (τ i₀)))⁻¹ = r⁻¹ := by
    apply Units.ext; simp [r, τ.symm_apply_apply]
  rw [hr] at hK2 hH2
  have rev : ∀ {A B : Subgroup ℍˣ}, A.map (MulAut.conj r).toMonoidHom ≤ B →
      B.map (MulAut.conj r⁻¹).toMonoidHom ≤ A → A.map (MulAut.conj r).toMonoidHom = B :=
    fun h1 h2 => le_antisymm h1 fun x hx =>
      ⟨_, h2 ⟨x, hx, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
  exact ⟨r, rev hK1 hK2, rev hH1 hH2⟩

/-- **Uniqueness of `K` and `H`** [Coh80, Theorem 2.9]. Let `n ≥ 3`, let `H ≤ K` and `H' ≤ K'` be
finite groups of unit quaternions with `[K, K] ≤ H` and `[K', K'] ≤ H'`, and let `w` be a unitary
transformation commuting with `J` which conjugates `G_n(K, H)` (with respect to the frame `e`) to
`G_n(K', H')` (with respect to the frame `e'`). Then `K' = r K r⁻¹` and `H' = r H r⁻¹` for some
`r ∈ ℍˣ`.

If `H` or `H'` contains an element `h` with `h² ≠ 1`, then `w` maps the lines of `e` to the lines
of `e'`. Otherwise `[K, K] ⊆ {±1}`, so `K` is conjugate to a cyclic group or to `D₂`
(`conj_of_commutator_le`), and likewise `K'`. Groups with cyclic `K` are complex, groups with
`K ≅ D₂` are proper, and for cyclic `K` and `K'` the orders `|H| |K|^(n-1) n!` and
`|H'| |K'|^(n-1) n!` force `|K| = |K'|` and `|H| = |H'|`. -/
theorem conj_of_monomialGroup_conj [Finite K] [Finite K'] (hHK : H ≤ K) (hKH : ⁅K, K⁆ ≤ H)
    (hHK' : H' ≤ K') (hKH' : ⁅K', K'⁆ ≤ H') (hn : 3 ≤ Fintype.card ι) {w : V ≃ₗᵢ[ℂ] V}
    (hwJ : ∀ x, J (w x) = w (J x))
    (hw : ∀ g, w * g * w⁻¹ ∈ monomialGroup J e' K' H' ↔ g ∈ monomialGroup J e K H) :
    ∃ r : ℍˣ, K.map (MulAut.conj r).toMonoidHom = K' ∧
      H.map (MulAut.conj r).toMonoidHom = H' := by
  have hwJ' : ∀ x, J (w⁻¹ x) = w⁻¹ (J x) := fun x => by
    apply w.injective
    rw [← hwJ]
    change J (w (w.symm x)) = w (w.symm (J x))
    rw [w.apply_symm_apply, w.apply_symm_apply]
  have hw' : ∀ g, w⁻¹ * g * w⁻¹⁻¹ ∈ monomialGroup J e K H ↔ g ∈ monomialGroup J e' K' H' :=
    fun g => by rw [← hw, inv_inv, show w * (w⁻¹ * g * w) * w⁻¹ = g by group]
  by_cases h1 : ∃ h ∈ H', h ^ 2 ≠ 1
  · obtain ⟨h, hh, hh2⟩ := h1
    exact conj_of_monomialGroup_conj_of_mem he he' hHK hKH hHK' hKH' hn hwJ hw hh hh2
  by_cases h2 : ∃ h ∈ H, h ^ 2 ≠ 1
  · obtain ⟨h, hh, hh2⟩ := h2
    obtain ⟨r, hrK, hrH⟩ :=
      conj_of_monomialGroup_conj_of_mem he' he hHK' hKH' hHK hKH hn hwJ' hw' hh hh2
    exact ⟨r⁻¹ * 1, map_conj_trans (map_conj_one K) hrK, map_conj_trans (map_conj_one H) hrH⟩
  push Not at h1 h2
  have hHc : H ≤ cyclicQ 2 := fun h hh => mem_cyclicQ_two_iff_sq.mpr (h2 h hh)
  have hHc' : H' ≤ cyclicQ 2 := fun h hh => mem_cyclicQ_two_iff_sq.mpr (h1 h hh)
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHK)
  have : Finite H' := Finite.of_injective _ (Subgroup.inclusion_injective hHK')
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hcardH : ∀ L : Subgroup ℍˣ, L ≤ cyclicQ 2 → Finite L → Nat.card L = 1 ∨ Nat.card L = 2 := by
    intro L hL _
    have : Finite (cyclicQ 2) := Nat.finite_of_card_ne_zero (by rw [card_cyclicQ]; norm_num)
    have h1 : Nat.card L ≤ 2 := (Subgroup.card_le_of_le hL).trans (card_cyclicQ 2).le
    have h2 : 0 < Nat.card L := Nat.card_pos
    omega
  -- The orders agree.
  have hcard : Nat.card H * Nat.card K ^ (Fintype.card ι - 1) =
      Nat.card H' * Nat.card K' ^ (Fintype.card ι - 1) := by
    have hmap : (monomialGroup J e K H).map (MulAut.conj w).toMonoidHom =
        monomialGroup J e' K' H' := by
      ext g'
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact (hw g).mpr hg
      · intro hg'
        exact ⟨w⁻¹ * g' * w,
          (hw _).mp (by rwa [show w * (w⁻¹ * g' * w) * w⁻¹ = g' by group]), by group⟩
    have := Subgroup.card_map_of_injective (K := monomialGroup J e K H)
      (f := (MulAut.conj w).toMonoidHom) (MulAut.conj w).injective
    rw [hmap, card_monomialGroup he hHK hKH, card_monomialGroup he' hHK' hKH'] at this
    exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) this).symm
  -- Proper groups.
  have hprop : ∀ {K₀ H₀ : Subgroup ℍˣ} [Finite K₀] {e₀ : ι → V} (_ : J.IsFrame e₀) {r : ℍˣ},
      H₀ ≤ K₀ → ⁅K₀, K₀⁆ ≤ H₀ → K₀.map (MulAut.conj r).toMonoidHom = dicyclicQ 2 →
      ¬ IsComplex J (linMaps (monomialGroup J e₀ K₀ H₀ : Set (V ≃ₗᵢ[ℂ] V))) := by
    intro K₀ H₀ _ e₀ he₀ r hHK₀ hKH₀ hr
    exact not_isComplex_monomialGroup he₀ (by omega) hHK₀ (neg_one_mem_of_map_conj hr hKH₀)
      (mem_of_map_conj hr iu_mem_dicyclicQ) (mem_of_map_conj hr ju_mem_dicyclicQ)
      (mem_adjoin_conj adjoin_iu_ju r⁻¹)
  have hHD : ∀ {K₀ H₀ : Subgroup ℍˣ} {r : ℍˣ}, ⁅K₀, K₀⁆ ≤ H₀ → H₀ ≤ cyclicQ 2 →
      K₀.map (MulAut.conj r).toMonoidHom = dicyclicQ 2 → H₀ = cyclicQ 2 := by
    intro K₀ H₀ r hKH₀ hH₀ hr
    refine le_antisymm hH₀ fun z hz => ?_
    rcases eq_one_or_neg_one_of_mem_cyclicQ_two hz with rfl | rfl
    · exact H₀.one_mem
    · exact neg_one_mem_of_map_conj hr hKH₀
  rcases conj_of_commutator_le K (hKH.trans hHc) with ⟨r₁, hr₁⟩ | ⟨r₁, hr₁⟩ <;>
    rcases conj_of_commutator_le K' (hKH'.trans hHc') with ⟨r₂, hr₂⟩ | ⟨r₂, hr₂⟩
  · obtain ⟨hKK, hHH⟩ := eq_of_mul_pow_eq (k := Fintype.card ι - 1) (by omega) Nat.card_pos
      Nat.card_pos (hcardH H hHc ‹_›) (hcardH H' hHc' ‹_›) hcard
    refine ⟨r₂⁻¹ * r₁, map_conj_trans hr₁ (hKK ▸ hr₂), ?_⟩
    rw [map_conj_eq_of_le_cyclicQ_two hHc]
    exact eq_of_le_cyclicQ_two hHc hHc' hHH
  · exact absurd (isComplex_of_conj hwJ' hw' (isComplex_monomialGroup he hr₁.le))
      (hprop he' hHK' hKH' hr₂)
  · exact absurd (isComplex_of_conj hwJ hw (isComplex_monomialGroup he' hr₂.le))
      (hprop he hHK hKH hr₁)
  · refine ⟨r₂⁻¹ * r₁, map_conj_trans hr₁ hr₂, ?_⟩
    rw [map_conj_eq_of_le_cyclicQ_two hHc, hHD hKH hHc hr₁, hHD hKH' hHc' hr₂]

end Uniqueness

end SymplecticReflectionGroup
