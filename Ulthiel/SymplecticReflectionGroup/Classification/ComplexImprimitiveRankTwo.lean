/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.ComplexImprimitive

/-!
# The groups `E(H)`

Let `G` be a symplectic reflection group for `J` acting irreducibly on `V` as a complex space,
with a system of imprimitivity `{W, J W}` over `ℂ` consisting of two planes. By
[Coh80, Theorem 3.6] (`SymplecticReflectionGroup.exists_eq_pair`) this is the situation of a
primitive proper group whose complexification is imprimitive. This file proves the structural
part of [Coh80, Lemma 3.3]:

* every symplectic reflection of `G` interchanging `W` and `J W` has order `2`;
* if `g ∈ G` maps `W` onto itself, then `G` contains an element which maps `W` onto itself and
  acts on `W` as the scalar `det (g|_W)`.

In Cohen's notation, where `G` is the complexification `E(H)` and `H` is the group of
restrictions to `W` of the elements of `G` stabilizing `W`, the second statement is the condition
`det(h) 1 ∈ H` for `h ∈ H`. In Waldron's notation it is the identity `g^s = det(g)⁻¹ g`
[Wal26b, Equation (2.9)].

Both statements serve the description of the groups `E(H)` in `ComplexImprimitiveGroups`.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-- An alternating bilinear form on a space with a basis `b` indexed by `Fin 2` is determined by
its value on `b`: `B x y = B b₀ b₁ · det_b (x, y)`. -/
theorem bilin_eq_mul_det {W : Type*} [AddCommGroup W] [Module ℂ W] (b : Basis (Fin 2) ℂ W)
    (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (x y : W) :
    B x y = B (b 0) (b 1) * b.det ![x, y] := by
  classical
  let M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => W) ℂ :=
    { toFun := fun v => B (v 0) (v 1)
      map_update_add' := by
        intro _ v i a b
        fin_cases i <;> simp
      map_update_smul' := by
        intro _ v i c a
        fin_cases i <;> simp }
  let A : W [⋀^Fin 2]→ₗ[ℂ] ℂ :=
    { M with
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · change B (v 0) (v 1) = 0
          rw [show v 1 = v 0 from hij.symm, hB]
        · change B (v 0) (v 1) = 0
          rw [show v 1 = v 0 from hij, hB]
        · exact absurd rfl hne }
  have key := congrArg (fun F : W [⋀^Fin 2]→ₗ[ℂ] ℂ => F ![x, y]) (A.eq_smul_basis_det b)
  exact key

/-- An alternating bilinear form on a space of dimension `2` is multiplied by the determinant
under a linear map. -/
theorem bilin_map_map_of_finrank_eq_two {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hW : finrank ℂ W = 2) (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (f : W →ₗ[ℂ] W)
    (x y : W) : B (f x) (f y) = LinearMap.det f * B x y := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_eq_succ hW
  let b := Module.finBasisOfFinrankEq ℂ W hW
  rw [bilin_eq_mul_det b B hB, bilin_eq_mul_det b B hB x y,
    show ![f x, f y] = f ∘ ![x, y] by ext i; fin_cases i <;> rfl, Basis.det_comp]
  ring

/-- Two alternating bilinear forms on a space of dimension `2` are proportional. -/
theorem bilin_eq_mul_of_finrank_eq_two {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hW : finrank ℂ W = 2) (B B' : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0)
    (hB' : ∀ x, B' x x = 0) {u v : W} (huv : B u v ≠ 0) (x y : W) :
    B' x y = B' u v / B u v * B x y := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_eq_succ hW
  let b := Module.finBasisOfFinrankEq ℂ W hW
  rw [bilin_eq_mul_det b B hB u v] at huv ⊢
  rw [bilin_eq_mul_det b B' hB' u v, bilin_eq_mul_det b B' hB', bilin_eq_mul_det b B hB x y]
  have h1 := left_ne_zero_of_mul huv
  have h2 := right_ne_zero_of_mul huv
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
/-- An element of `G` mapping `W` onto `J W` maps `J W` onto `W`. -/
theorem map_mapSubmodule_eq
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hgW : W.map (linMap g) = J.mapSubmodule W) : (J.mapSubmodule W).map (linMap g) = W := by
  rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hg (Or.inr rfl :
    J.mapSubmodule W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V))) with h | h
  · exact h
  · exact absurd (map_linMap_injective g (hgW.trans h.symm)) hne

/-- **Reflections interchanging `W` and `J W` have order `2`** [Coh80, proof of Lemma 3.3]. Let
`r ∈ G` be a symplectic reflection with `r W = J W`. For `x ∈ W` the vector `c = r² x - x` lies
in `W` and in the range `L` of `1 - r`. If `c ≠ 0`, then `L = span {c, J c}`, and a nonzero
`y ∈ W` orthogonal to `c` is orthogonal to `J c ∈ J W` as well, so `r y = y`, which is
impossible. Hence `r² = 1` on `W`, and so on `J W` and on `V`. -/
theorem apply_apply_eq_of_map_eq (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) (hrW : W.map (linMap r) = J.mapSubmodule W)
    (x : V) : r (r x) = x := by
  have hW : W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V)) := Or.inl rfl
  have hJW : J.mapSubmodule W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V)) := Or.inr rfl
  have hrJW := map_mapSubmodule_eq h𝒲 hne hrG hrW
  have hortho : ∀ {a b : V}, a ∈ W → b ∈ J.mapSubmodule W → ⟪a, b⟫_ℂ = 0 := fun ha hb =>
    inner_eq_zero_of_mem hirr h𝒲 hW hJW hne ha hb
  set L := LinearMap.range (1 - linMap r)
  have hLJ : J.IsStable L := isStable_range (hGJ r hrG)
  have hL2 : finrank ℂ L = 2 := hr.2
  -- `r² = 1` on `W`.
  have hW1 : ∀ x ∈ W, r (r x) = x := by
    intro x hx
    have hrx : r x ∈ J.mapSubmodule W := hrW ▸ ⟨x, hx, rfl⟩
    have hrrx : r (r x) ∈ W := hrJW ▸ ⟨r x, hrx, rfl⟩
    set c := r (r x) - x
    have hcW : c ∈ W := W.sub_mem hrrx hx
    have hcL : c ∈ L := ⟨-(r x + x), by simp [c, linMap_apply]; abel⟩
    by_contra hc
    have hc0 : c ≠ 0 := sub_ne_zero.mpr hc
    have hJcL : J c ∈ L := hLJ c hcL
    have hJc : J c ∈ J.mapSubmodule W := J.map_mem_mapSubmodule hcW
    -- `L = span {c, J c}`.
    have hcJc : ⟪c, J c⟫_ℂ = 0 := hortho hcW hJc
    have hJc0 : J c ≠ 0 := fun h => hc0 (by simpa using congrArg J h)
    have hind : LinearIndependent ℂ ![c, J c] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg (fun v => ⟪c, v⟫_ℂ) hab
      have h2 := congrArg (fun v => ⟪J c, v⟫_ℂ) hab
      simp only [inner_add_right, inner_smul_right, hcJc, inner_zero_right, mul_zero,
        add_zero] at h1
      rw [inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm (J c) c, hcJc,
        map_zero, mul_zero, zero_add, inner_zero_right] at h2
      exact ⟨(mul_eq_zero.mp h1).resolve_right (inner_self_ne_zero.mpr hc0),
        (mul_eq_zero.mp h2).resolve_right (inner_self_ne_zero.mpr hJc0)⟩
    have hLspan : L = span ℂ {c, J c} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        exacts [hcL, hJcL]
      · rw [hL2, show ({c, J c} : Set V) = Set.range ![c, J c] by simp [Set.pair_comm],
          finrank_span_eq_card hind, Fintype.card_fin]
    -- A nonzero `y ∈ W` orthogonal to `c`.
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ W ⊓ (ℂ ∙ c)ᗮ, y ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hbot
      have e1 := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ c)ᗮ
      have e2 := (ℂ ∙ c).finrank_add_finrank_orthogonal
      have e3 := Submodule.finrank_le (W ⊔ (ℂ ∙ c)ᗮ)
      rw [hbot, finrank_bot, hdim] at e1
      rw [finrank_span_singleton hc0] at e2
      omega
    have hyc : ⟪c, y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy.2
    have hyL : y ∈ Lᗮ := by
      rw [hLspan, Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
      rw [inner_add_left, inner_smul_left, inner_smul_left, hyc,
        ← inner_conj_symm, hortho hy.1 hJc]
      simp
    have hry : r y = y := apply_eq_of_mem_orthogonal hyL
    have hryJ : r y ∈ J.mapSubmodule W := hrW ▸ ⟨y, hy.1, rfl⟩
    rw [hry] at hryJ
    exact hy0 (inner_self_eq_zero.mp (hortho hy.1 hryJ))
  -- `r² = 1` on `V = W ⊕ J W`.
  have htop : W ⊔ J.mapSubmodule W = ⊤ := by rw [← sSup_pair]; exact h𝒲.sSup_eq_top
  have hx : x ∈ W ⊔ J.mapSubmodule W := by rw [htop]; exact mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have hb' : r (r b) = b := by
    have h := hW1 (J b) (J.mem_mapSubmodule.mp hb)
    rw [← hGJ r hrG, ← hGJ r hrG] at h
    simpa using congrArg J h
  rw [map_add, map_add, hW1 a ha, hb']

omit [FiniteDimensional ℂ V] in
/-- If a unitary transformation `s` commuting with `J` satisfies `s² = 1`, then
`⟪J (s x), x⟫ = 0` for all `x`. -/
theorem inner_map_apply_self_eq_zero {s : V ≃ₗᵢ[ℂ] V} (hsJ : ∀ x, J (s x) = s (J x))
    (hss : ∀ x, s (s x) = x) (x : V) : ⟪J (s x), x⟫_ℂ = 0 := by
  have h1 : ⟪J (s x), x⟫_ℂ = -⟪J (s x), x⟫_ℂ :=
    calc ⟪J (s x), x⟫_ℂ = ⟪s (J (s x)), s x⟫_ℂ := (s.inner_map_map _ _).symm
      _ = ⟪J (s (s x)), s x⟫_ℂ := by rw [hsJ (s x)]
      _ = ⟪J x, s x⟫_ℂ := by rw [hss]
      _ = _ := inner_map_antisymm _ _
  linear_combination h1 / 2

/-- If a unitary transformation maps `W` into itself, then so does its inverse. -/
theorem inv_apply_mem_of_forall_mem {g : V ≃ₗᵢ[ℂ] V} (hgW : ∀ x ∈ W, g x ∈ W) {y : V}
    (hy : y ∈ W) : g⁻¹ y ∈ W := by
  have hmap : W.map (linMap g) = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.map_le_iff_le_comap.mpr fun x hx => hgW x hx)
    (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
  rw [← hmap] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  change g.symm (g y') ∈ W
  rwa [g.symm_apply_apply]

variable (J W) in
/-- The bilinear form `(x, y) ↦ ⟪J (s x), y⟫` on `W`. -/
noncomputable def swapForm (s : V ≃ₗᵢ[ℂ] V) : W →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b : W => ⟪J (s a), (b : V)⟫_ℂ)
    (fun a a' b => by simp [inner_add_left])
    (fun c a b => by simp [J.map_smul, inner_smul_left])
    (fun a b b' => by simp [inner_add_right])
    (fun c a b => by simp [inner_smul_right])

omit [FiniteDimensional ℂ V] in
theorem swapForm_apply (s : V ≃ₗᵢ[ℂ] V) (a b : W) :
    swapForm J W s a b = ⟪J (s a), (b : V)⟫_ℂ := rfl

/-- The determinant condition without a group: let `s` be a unitary transformation commuting
with `J` with `s² = 1` and `J s W ⊆ W`, and let `g` be a unitary transformation commuting with `J`
and mapping the plane `W` into itself. Then `s g⁻¹ s g` acts on `W` as the scalar `det (g|_W)`. -/
theorem apply_eq_det_smul_of (hdim : finrank ℂ W = 2) {s : V ≃ₗᵢ[ℂ] V}
    (hsJ' : ∀ x, J (s x) = s (J x)) (hss : ∀ x, s (s x) = x) (hsJ : ∀ y ∈ W, J (s y) ∈ W)
    {g : V ≃ₗᵢ[ℂ] V} (hgJ : ∀ x, J (g x) = g (J x)) (hgW : ∀ x ∈ W, g x ∈ W) {x : V}
    (hx : x ∈ W) :
    s (g⁻¹ (s (g x))) = LinearMap.det ((linMap g).restrict hgW) • x := by
  have hgi : ∀ w, g (g⁻¹ w) = w := fun w => g.apply_symm_apply w
  have hgiJ : ∀ w, J (g⁻¹ w) = g⁻¹ (J w) := fun w => by
    apply g.injective
    rw [← hgJ, hgi, hgi]
  set d := LinearMap.det ((linMap g).restrict hgW)
  set B := swapForm J W s
  have hBapp : ∀ a b : W, B a b = ⟪J (s a), (b : V)⟫_ℂ := fun _ _ => rfl
  have hB : ∀ a : W, B a a = 0 := fun a => by
    rw [hBapp]
    exact inner_map_apply_self_eq_zero hsJ' hss a
  set u := g⁻¹ (s (g x)) - d • s x
  have hJu : J u ∈ W := by
    simp only [u, map_sub, J.map_smul]
    refine W.sub_mem ?_ (W.smul_mem _ (hsJ x hx))
    rw [hgiJ]
    exact inv_apply_mem_of_forall_mem hgW (hsJ _ (hgW x hx))
  have horth : ∀ y ∈ W, ⟪J u, y⟫_ℂ = 0 := by
    intro y hy
    have key := bilin_map_map_of_finrank_eq_two hdim B hB ((linMap g).restrict hgW) ⟨x, hx⟩
      ⟨y, hy⟩
    rw [hBapp, hBapp] at key
    simp only [LinearMap.restrict_apply, linMap_apply] at key
    simp only [u, map_sub, J.map_smul, inner_sub_left, inner_smul_left, Complex.conj_conj]
    rw [hgiJ, ← g.inner_map_map, hgi]
    exact sub_eq_zero.mpr key
  have hu : u = 0 := by
    have : J u = 0 := inner_self_eq_zero.mp (horth _ hJu)
    simpa using congrArg J this
  have : g⁻¹ (s (g x)) = d • s x := sub_eq_zero.mp hu
  rw [this, map_smul, hss]

/-- **The determinant condition** ([Coh80, proof of Lemma 3.3]; [Wal26b, Equation (2.9)]). Let
`s ∈ G` be a symplectic reflection with `s W = J W`, and let `g ∈ G` map `W` into itself, with
restriction `h` to `W`. Then `s g⁻¹ s g` acts on `W` as the scalar `det h`.

The form `β(x, y) = ⟪J (s x), y⟫` on `W` is bilinear and alternating, so
`β(h x, h y) = det h · β(x, y)`. Since `G` preserves the symplectic form, this says that
`g⁻¹ s g x - det h · s x ∈ J W` is orthogonal to `J W`; hence `g⁻¹ s g = det h · s` on `W`, and
`s² = 1` gives the claim. -/
theorem apply_eq_det_smul (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {s : V ≃ₗᵢ[ℂ] V} (hsG : s ∈ G)
    (hs : IsSymplecticReflection (linMap s)) (hsW : W.map (linMap s) = J.mapSubmodule W)
    {g : V ≃ₗᵢ[ℂ] V} (hgG : g ∈ G) (hgW : ∀ x ∈ W, g x ∈ W) {x : V} (hx : x ∈ W) :
    s (g⁻¹ (s (g x))) = LinearMap.det ((linMap g).restrict hgW) • x := by
  have hss := apply_apply_eq_of_map_eq hirr hGJ h𝒲 hne hdim hsG hs hsW
  have hsJ : ∀ y ∈ W, J (s y) ∈ W := fun y hy =>
    J.mem_mapSubmodule.mp (hsW ▸ ⟨y, hy, rfl⟩ : s y ∈ J.mapSubmodule W)
  exact apply_eq_det_smul_of hdim (hGJ s hsG) hss hsJ (hGJ g hgG) hgW hx

/-- **The determinant condition** [Coh80, Lemma 3.3]: if `g ∈ G` maps `W` into itself, then
some element of `G` acts on `W` as the scalar `det (g|_W)`. In Cohen's notation,
`det(h) 1 ∈ H` for every `h ∈ H`. -/
theorem exists_apply_eq_det_smul (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {g : V ≃ₗᵢ[ℂ] V} (hgG : g ∈ G)
    (hgW : ∀ x ∈ W, g x ∈ W) :
    ∃ k ∈ G, ∀ x ∈ W, k x = LinearMap.det ((linMap g).restrict hgW) • x := by
  obtain ⟨s, hsG, hs, hsW⟩ := exists_map_ne hG hirr h𝒲 (Or.inl rfl) (Or.inr rfl) hne.symm
  have hsW' : W.map (linMap s) = J.mapSubmodule W := by
    rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hsG (Or.inl rfl :
      W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V))) with h | h
    · exact absurd h hsW
    · exact h
  exact ⟨s * g⁻¹ * s * g, G.mul_mem (G.mul_mem (G.mul_mem hsG (G.inv_mem hgG)) hsG) hgG,
    fun x hx => apply_eq_det_smul hirr hG.2.1 h𝒲 hne hdim hsG hs hsW' hgG hgW hx⟩

omit [FiniteDimensional ℂ V] in
/-- `J` commutes with the images of subspaces under maps commuting with `J`. -/
theorem mapSubmodule_map {g : V ≃ₗᵢ[ℂ] V} (hg : ∀ x, J (g x) = g (J x)) (X : Submodule ℂ V) :
    (J.mapSubmodule X).map (linMap g) = J.mapSubmodule (X.map (linMap g)) := by
  ext v
  simp only [Submodule.mem_map, J.mem_mapSubmodule, linMap_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨J y, hy, (hg y).symm⟩
  · rintro ⟨z, hz, hgz⟩
    refine ⟨-J z, by simpa using hz, ?_⟩
    rw [map_neg, ← hg, hgz, J.map_map, neg_neg]

/-- The orthogonal complement of a line `m` in a plane `W` is a line. -/
theorem finrank_inf_orthogonal {m : Submodule ℂ V} (hmW : m ≤ W) (hdim : finrank ℂ W = 2)
    (hm : finrank ℂ m = 1) : finrank ℂ (W ⊓ mᗮ : Submodule ℂ V) = 1 := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq W mᗮ
  have e2 := m.finrank_add_finrank_orthogonal
  have e3 := Submodule.finrank_le (W ⊔ mᗮ)
  have e4 := Submodule.finrank_sup_add_finrank_inf_eq m (W ⊓ mᗮ)
  have hbot : m ⊓ (W ⊓ mᗮ) = ⊥ :=
    eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr
      (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hx.2.2 x hx.1))
  have e5 := Submodule.finrank_mono (sup_le hmW (inf_le_left : W ⊓ mᗮ ≤ W))
  rw [hbot, finrank_bot] at e4
  omega

/-- **The group `H` is irreducible and primitive** [Coh80, proof of Lemma 3.3]. Suppose that `G`
is primitive over the quaternions. Then for every line `ℓ` in `W` there is an element of `G`
mapping `W` into itself which maps `ℓ` neither onto `ℓ` nor onto its orthogonal complement `ℓ'`
in `W`. Hence the group `H` of restrictions to `W` acts on `W` irreducibly and primitively.

Otherwise the subspaces `ℓ + J ℓ` and `ℓ' + J ℓ'` form a system of imprimitivity of `J`-stable
subspaces: the stabilizer of `W` permutes them, and a reflection `s` with `s W = J W` maps `ℓ`
onto `J ℓ'`, since `⟪J (s x), x⟫ = 0`. Cohen derives primitivity of `H` from the assumption that
the complexification is not monomial. -/
theorem exists_map_ne_of_finrank_eq_one (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hprim : ∀ 𝒲', IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) 𝒲' →
      ¬ ∀ W ∈ 𝒲', J.IsStable W)
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {ℓ : Submodule ℂ V} (hℓW : ℓ ≤ W)
    (hℓ : finrank ℂ ℓ = 1) :
    ∃ g ∈ G, (∀ x ∈ W, g x ∈ W) ∧ ℓ.map (linMap g) ≠ ℓ ∧ ℓ.map (linMap g) ≠ W ⊓ ℓᗮ := by
  have hGJ := hG.2.1
  by_contra hcon
  push Not at hcon
  have hW : W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V)) := Or.inl rfl
  have hJW : J.mapSubmodule W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V)) := Or.inr rfl
  have hWJW : W ⟂ J.mapSubmodule W := isOrtho_of_isIrreducible hirr h𝒲 hW hJW hne
  set ℓ' := W ⊓ ℓᗮ
  have hℓ'W : ℓ' ≤ W := inf_le_left
  have hℓ' : finrank ℂ ℓ' = 1 := finrank_inf_orthogonal hℓW hdim hℓ
  have h1 : ℓ ⟂ ℓ' := (Submodule.isOrtho_orthogonal_right ℓ).mono_right inf_le_right
  have hℓℓ' : W ⊓ ℓ'ᗮ = ℓ := (Submodule.eq_of_le_of_finrank_eq
    (le_inf hℓW (Submodule.isOrtho_iff_le.mp h1))
    (by rw [hℓ, finrank_inf_orthogonal hℓ'W hdim hℓ'])).symm
  -- The stabilizer of `W` permutes `ℓ` and `ℓ'`.
  have hstab : ∀ g ∈ G, (∀ x ∈ W, g x ∈ W) →
      (ℓ.map (linMap g) = ℓ ∧ ℓ'.map (linMap g) = ℓ') ∨
        (ℓ.map (linMap g) = ℓ' ∧ ℓ'.map (linMap g) = ℓ) := by
    intro g hg hgW
    have hWg : W.map (linMap g) = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.map_le_iff_le_comap.mpr fun x hx => hgW x hx)
      (LinearEquiv.finrank_map_eq g.toLinearEquiv W)
    have hℓ'g : ℓ'.map (linMap g) = W ⊓ (ℓ.map (linMap g))ᗮ := by
      rw [Submodule.map_inf _ g.injective, hWg]
      exact congrArg (W ⊓ ·) (Submodule.map_orthogonal_equiv ℓ g)
    by_cases h : ℓ.map (linMap g) = ℓ
    · exact Or.inl ⟨h, by rw [hℓ'g, h]⟩
    · have h' := hcon g hg hgW h
      exact Or.inr ⟨h', by rw [hℓ'g, h', hℓℓ']⟩
  -- A reflection `s` interchanging `W` and `J W` maps `ℓ` onto `J ℓ'`.
  obtain ⟨s, hsG, hs, hsW⟩ := exists_map_ne hG hirr h𝒲 hW hJW hne.symm
  have hsW' : W.map (linMap s) = J.mapSubmodule W := by
    rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hsG hW with h | h
    · exact absurd h hsW
    · exact h
  have hss := apply_apply_eq_of_map_eq hirr hGJ h𝒲 hne hdim hsG hs hsW'
  have hsJW := map_mapSubmodule_eq h𝒲 hne hsG hsW'
  have hsJ : ∀ y ∈ W, J (s y) ∈ W := fun y hy =>
    J.mem_mapSubmodule.mp (hsW' ▸ ⟨y, hy, rfl⟩ : s y ∈ J.mapSubmodule W)
  have hsℓ : ℓ.map (linMap s) = J.mapSubmodule ℓ' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine J.mem_mapSubmodule.mpr (Submodule.mem_inf.mpr ⟨hsJ x (hℓW hx), ?_⟩)
      rw [Submodule.mem_orthogonal]
      intro u hu
      by_cases hx0 : x = 0
      · simp [hx0]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((eq_span_of_mem hℓ hx hx0) ▸ hu)
      rw [inner_smul_left, ← inner_conj_symm, linMap_apply,
        inner_map_apply_self_eq_zero (hGJ s hsG) hss x, map_zero, mul_zero]
    · rw [J.finrank_mapSubmodule, hℓ', LinearEquiv.finrank_map_eq s.toLinearEquiv, hℓ]
  have hsJℓ : (J.mapSubmodule ℓ).map (linMap s) = ℓ' := by
    rw [mapSubmodule_map (hGJ s hsG), hsℓ, J.mapSubmodule_mapSubmodule]
  set U₁ := ℓ ⊔ J.mapSubmodule ℓ
  set U₂ := ℓ' ⊔ J.mapSubmodule ℓ'
  have hsU₁ : U₁.map (linMap s) = U₂ := by rw [Submodule.map_sup, hsℓ, hsJℓ, sup_comm]
  have hmapmap : ∀ X : Submodule ℂ V, (X.map (linMap s)).map (linMap s) = X := fun X => by
    rw [← Submodule.map_comp]
    have : linMap s ∘ₗ linMap s = LinearMap.id := LinearMap.ext fun x => hss x
    rw [this, Submodule.map_id]
  have hsU₂ : U₂.map (linMap s) = U₁ := by rw [← hsU₁, hmapmap]
  have hG₁ : ∀ g ∈ G, (∀ x ∈ W, g x ∈ W) → ∀ U ∈ ({U₁, U₂} : Set (Submodule ℂ V)),
      U.map (linMap g) ∈ ({U₁, U₂} : Set (Submodule ℂ V)) := by
    intro g hg hgW U hU
    rcases hstab g hg hgW with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hU with rfl | rfl <;>
      simp only [U₁, U₂, Submodule.map_sup, mapSubmodule_map (hGJ g hg), e1, e2] <;>
      first | exact Or.inl rfl | exact Or.inr rfl
  have hmap : ∀ g ∈ G, ∀ U ∈ ({U₁, U₂} : Set (Submodule ℂ V)),
      U.map (linMap g) ∈ ({U₁, U₂} : Set (Submodule ℂ V)) := by
    intro g hg U hU
    rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hg hW with hgW | hgW
    · exact hG₁ g hg (fun x hx => hgW ▸ ⟨x, hx, rfl⟩) U hU
    · have hg'W : ∀ x ∈ W, (s * g) x ∈ W := fun x hx => by
        have : g x ∈ J.mapSubmodule W := hgW ▸ ⟨x, hx, rfl⟩
        exact hsJW ▸ ⟨g x, this, rfl⟩
      have hU' : U.map (linMap g) = (U.map (linMap (s * g))).map (linMap s) := by
        rw [← Submodule.map_comp]
        congr 1
        exact LinearMap.ext fun x => (hss (g x)).symm
      rw [hU']
      rcases hG₁ (s * g) (G.mul_mem hsG hg) hg'W U hU with h | h <;> rw [h]
      · exact Or.inr hsU₁
      · exact Or.inl hsU₂
  -- `{U₁, U₂}` is a system of imprimitivity of `J`-stable subspaces.
  have h2 : ℓ ⟂ J.mapSubmodule ℓ' := hWJW.mono hℓW (J.mapSubmodule_mono hℓ'W)
  have h3 : J.mapSubmodule ℓ ⟂ ℓ' := hWJW.symm.mono (J.mapSubmodule_mono hℓW) hℓ'W
  have h4 : J.mapSubmodule ℓ ⟂ J.mapSubmodule ℓ' := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [← J.inner_map_map v u]
    exact Submodule.isOrtho_iff_inner_eq.mp h1.symm _ (J.mem_mapSubmodule.mp hv) _
      (J.mem_mapSubmodule.mp hu)
  have hortho : U₁ ⟂ U₂ := Submodule.isOrtho_sup_left.mpr
    ⟨Submodule.isOrtho_sup_right.mpr ⟨h1, h2⟩, Submodule.isOrtho_sup_right.mpr ⟨h3, h4⟩⟩
  have hℓ0 : ℓ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hℓ; exact zero_ne_one hℓ
  have hU₁0 : U₁ ≠ ⊥ := fun h => hℓ0 (eq_bot_iff.mpr (h ▸ le_sup_left))
  have hU₂0 : U₂ ≠ ⊥ := fun h => by
    have : ℓ' = ⊥ := eq_bot_iff.mpr (h ▸ le_sup_left)
    rw [this, finrank_bot] at hℓ'
    exact zero_ne_one hℓ'
  have hU₁₂ : U₁ ≠ U₂ := fun h => hU₁0 (disjoint_self.mp (h ▸ hortho.disjoint))
  have hsup : ℓ ⊔ ℓ' = W := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hℓW hℓ'W) ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq ℓ ℓ'
    rw [h1.disjoint.eq_bot, finrank_bot, hℓ, hℓ'] at this
    rw [hdim]
    omega
  refine hprim {U₁, U₂} ⟨⟨U₁, Or.inl rfl, U₂, Or.inr rfl, hU₁₂⟩, ?_, ?_, ?_, ?_⟩ ?_
  · rintro (h | h)
    exacts [hU₁0 h.symm, hU₂0 h.symm]
  · exact (sSupIndep_pair hU₁₂).mpr hortho.disjoint
  · rw [sSup_pair, sup_sup_sup_comm, ← J.mapSubmodule_sup, hsup, ← sSup_pair]
    exact h𝒲.sSup_eq_top
  · rintro _ ⟨g, hg, rfl⟩ U hU
    exact hmap g hg U hU
  · rintro U (rfl | rfl) <;> exact J.isStable_sup _

omit [FiniteDimensional ℂ V] in
/-- A symplectic reflection of `G` interchanging `W` and `J W`, see `exists_map_ne`. -/
theorem exists_swap_of_pair (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) :
    ∃ s ∈ G, IsSymplecticReflection (linMap s) ∧ W.map (linMap s) = J.mapSubmodule W := by
  obtain ⟨s, hsG, hs, hsW⟩ := exists_map_ne hG hirr h𝒲 (Or.inl rfl) (Or.inr rfl) hne.symm
  refine ⟨s, hsG, hs, ?_⟩
  rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hsG (Or.inl rfl :
    W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V))) with h | h
  · exact absurd h hsW
  · exact h

/-- **Two reflections interchanging `W` and `J W` differ by a scalar on `W`**
([Wal26b, Lemma 2.1 (ii)]). If `s, t ∈ G` are symplectic reflections with `s W = t W = J W`,
then `t = c s` on `W` for some `c ∈ ℂ`: the alternating forms `⟪J (s x), y⟫` and `⟪J (t x), y⟫`
on the plane `W` are proportional. -/
theorem exists_apply_eq_smul_apply (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {s t : V ≃ₗᵢ[ℂ] V} (hsG : s ∈ G)
    (hs : IsSymplecticReflection (linMap s)) (hsW : W.map (linMap s) = J.mapSubmodule W)
    (htG : t ∈ G) (ht : IsSymplecticReflection (linMap t))
    (htW : W.map (linMap t) = J.mapSubmodule W) : ∃ c : ℂ, ∀ x ∈ W, t x = c • s x := by
  have hss := apply_apply_eq_of_map_eq hirr hGJ h𝒲 hne hdim hsG hs hsW
  have htt := apply_apply_eq_of_map_eq hirr hGJ h𝒲 hne hdim htG ht htW
  have hJ : ∀ {u : V ≃ₗᵢ[ℂ] V}, W.map (linMap u) = J.mapSubmodule W → ∀ y ∈ W, J (u y) ∈ W :=
    fun hu y hy => J.mem_mapSubmodule.mp (hu ▸ ⟨y, hy, rfl⟩)
  obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun h => by
    rw [h, finrank_bot] at hdim; exact absurd hdim (by norm_num) : W ≠ ⊥)
  let u : W := ⟨x₀, hx₀⟩
  let v : W := ⟨J (s x₀), hJ hsW x₀ hx₀⟩
  have huv : swapForm J W s u v ≠ 0 := by
    rw [swapForm_apply]
    change ⟪J (s x₀), J (s x₀)⟫_ℂ ≠ 0
    refine inner_self_ne_zero.mpr fun h => hx₀0 ?_
    simpa using congrArg J h
  set c := swapForm J W t u v / swapForm J W s u v
  have hprop := bilin_eq_mul_of_finrank_eq_two hdim (swapForm J W s) (swapForm J W t)
    (fun a => inner_map_apply_self_eq_zero (hGJ s hsG) hss a)
    (fun a => inner_map_apply_self_eq_zero (hGJ t htG) htt a) huv
  refine ⟨c, fun x hx => ?_⟩
  have hmem : J (t x - c • s x) ∈ W := by
    rw [map_sub, J.map_smul]
    exact W.sub_mem (hJ htW x hx) (W.smul_mem _ (hJ hsW x hx))
  have horth : ∀ y ∈ W, ⟪J (t x - c • s x), y⟫_ℂ = 0 := by
    intro y hy
    have := hprop ⟨x, hx⟩ ⟨y, hy⟩
    rw [swapForm_apply (J := J) (W := W) t ⟨x, hx⟩ ⟨y, hy⟩,
      swapForm_apply (J := J) (W := W) s ⟨x, hx⟩ ⟨y, hy⟩] at this
    rw [map_sub, J.map_smul, inner_sub_left, inner_smul_left, Complex.conj_conj, this, sub_self]
  have h0 : J (t x - c • s x) = 0 := inner_self_eq_zero.mp (horth _ hmem)
  have : J (J (t x - c • s x)) = 0 := by rw [h0, J.map_zero]
  rw [J.map_map, neg_eq_zero] at this
  exact sub_eq_zero.mp this

/-- **Reflections stabilizing `W` restrict to complex reflections.** If a symplectic reflection
`r ∈ G` maps `W` into itself, then `(1 - r) W` is a line: the range of `1 - r` is
`(1 - r) W ⊕ J ((1 - r) W)`. -/
theorem finrank_map_sub_eq_one (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) {r : V ≃ₗᵢ[ℂ] V} (hrG : r ∈ G)
    (hr : IsSymplecticReflection (linMap r)) (hrW : ∀ x ∈ W, r x ∈ W) :
    finrank ℂ (W.map (1 - linMap r)) = 1 := by
  set M := W.map (1 - linMap r)
  have hJM : (J.mapSubmodule W).map (1 - linMap r) = J.mapSubmodule M := by
    ext v
    simp only [Submodule.mem_map, J.mem_mapSubmodule, LinearMap.sub_apply, one_apply_eq_self,
      linMap_apply, M]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨J y, hy, by rw [map_sub, hGJ r hrG]⟩
    · rintro ⟨z, hz, hzv⟩
      refine ⟨-J z, by simpa using hz, ?_⟩
      rw [map_neg, ← hGJ r hrG, ← neg_sub', ← map_sub, hzv, J.map_map, neg_neg]
  have hMW : M ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact W.sub_mem hx (hrW x hx)
  have hdis : Disjoint M (J.mapSubmodule M) :=
    ((isOrtho_of_isIrreducible hirr h𝒲 (Or.inl rfl) (Or.inr rfl) hne).mono hMW
      (J.mapSubmodule_mono hMW)).disjoint
  have htop : W ⊔ J.mapSubmodule W = ⊤ := by rw [← sSup_pair]; exact h𝒲.sSup_eq_top
  have hL : LinearMap.range (1 - linMap r) = M ⊔ J.mapSubmodule M := by
    rw [LinearMap.range_eq_map, ← htop, Submodule.map_sup, hJM]
  have := Submodule.finrank_sup_add_finrank_inf_eq M (J.mapSubmodule M)
  rw [← hL, hr.2, hdis.eq_bot, finrank_bot, J.finrank_mapSubmodule] at this
  omega

/-- **`H = Z(H) H₀`** [Coh80, proof of Lemma 3.3]. The elements of `G` mapping `W` into itself
form the subgroup generated by the symplectic reflections among them, which act on `W` as complex
reflections (`finrank_map_sub_eq_one`), and the elements of `G` acting on `W` as scalars.

Let `S` be this subgroup and `s` a reflection with `s W = J W`. Conjugation by `s` preserves `S`,
and every reflection of `G` lies in `S` or in `s S`, by `exists_apply_eq_smul_apply`. Hence
`G = S ∪ s S`, and `s S` consists of elements mapping `W` onto `J W`. -/
theorem mem_closure_of_forall_mem (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (h𝒲 : IsSystemOfImprimitivity (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) {W, J.mapSubmodule W})
    (hne : W ≠ J.mapSubmodule W) (hdim : finrank ℂ W = 2) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ G)
    (hgW : ∀ x ∈ W, g x ∈ W) :
    g ∈ Subgroup.closure {r | r ∈ G ∧ ((IsSymplecticReflection (linMap r) ∧ ∀ x ∈ W, r x ∈ W) ∨
      ∃ c : ℂ, ∀ x ∈ W, r x = c • x)} := by
  have hGJ := hG.2.1
  set R := {r | r ∈ G ∧ ((IsSymplecticReflection (linMap r) ∧ ∀ x ∈ W, r x ∈ W) ∨
      ∃ c : ℂ, ∀ x ∈ W, r x = c • x)}
  set S := Subgroup.closure R
  obtain ⟨s, hsG, hs, hsW⟩ := exists_swap_of_pair hG hirr h𝒲 hne
  have hss := apply_apply_eq_of_map_eq hirr hGJ h𝒲 hne hdim hsG hs hsW
  have hsJW := map_mapSubmodule_eq h𝒲 hne hsG hsW
  have hs1 : s * s = 1 := LinearIsometryEquiv.ext hss
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs1
  have hsW' : ∀ x ∈ W, s x ∈ J.mapSubmodule W := fun x hx => hsW ▸ ⟨x, hx, rfl⟩
  have hsJW' : ∀ y ∈ J.mapSubmodule W, s y ∈ W := fun y hy => hsJW ▸ ⟨y, hy, rfl⟩
  -- Elements mapping `W` into itself map `J W` into itself.
  have hJW : ∀ a ∈ G, (∀ x ∈ W, a x ∈ W) → ∀ y ∈ J.mapSubmodule W, a y ∈ J.mapSubmodule W :=
    fun a ha haW y hy => J.mem_mapSubmodule.mpr (by rw [hGJ a ha]; exact haW _ (J.mem_mapSubmodule.mp hy))
  -- Elements of `S` map `W` into itself.
  have hSW : ∀ a ∈ S, ∀ x ∈ W, a x ∈ W := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      rcases ha.2 with ⟨-, h⟩ | ⟨c, h⟩
      · exact h
      · intro x hx; rw [h x hx]; exact W.smul_mem c hx
    | one => intro x hx; exact hx
    | mul a b _ _ ha hb => intro x hx; exact ha _ (hb x hx)
    | inv a _ ha => intro x hx; exact inv_apply_mem_of_forall_mem ha hx
  have hSG : S ≤ G := (Subgroup.closure_le G).mpr fun r hr => hr.1
  -- Conjugation by `s` preserves `S`.
  have hconjR : ∀ a ∈ R, s * a * s ∈ R := by
    intro a ha
    refine ⟨G.mul_mem (G.mul_mem hsG ha.1) hsG, ?_⟩
    rcases ha.2 with ⟨har, haW⟩ | ⟨c, hc⟩
    · refine Or.inl ⟨?_, fun x hx => hsJW' _ (hJW a ha.1 haW _ (hsW' x hx))⟩
      have := isSymplecticReflection_conj s har
      rwa [hsinv] at this
    · refine Or.inr ⟨starRingEnd ℂ c, fun x hx => ?_⟩
      have hcJ : ∀ y ∈ J.mapSubmodule W, a y = starRingEnd ℂ c • y := by
        intro y hy
        have h1 : J (a y) = J (starRingEnd ℂ c • y) := by
          rw [hGJ a ha.1, hc _ (J.mem_mapSubmodule.mp hy), J.map_smul, Complex.conj_conj]
        simpa using congrArg J h1
      change s (a (s x)) = _
      rw [hcJ _ (hsW' x hx), map_smul, hss]
  have hconj : ∀ a ∈ S, s * a * s ∈ S := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha => exact Subgroup.subset_closure (hconjR a ha)
    | one => rw [mul_one, hs1]; exact S.one_mem
    | mul a b _ _ ha hb =>
      have : s * (a * b) * s = s * a * s * (s * b * s) := by
        rw [show s * a * s * (s * b * s) = s * a * (s * s) * b * s by simp only [mul_assoc], hs1,
          mul_one, mul_assoc s a b]
      rw [this]; exact S.mul_mem ha hb
    | inv a _ ha =>
      have : s * a⁻¹ * s = (s * a * s)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, hsinv, mul_assoc]
      rw [this]; exact S.inv_mem ha
  -- Every element of `G` lies in `S` or in `s S`.
  have hcases' : ∀ g ∈ G, g ∈ S ∨ s * g ∈ S := by
    intro g hg
    rw [← hG.2.2] at hg
    induction hg using Subgroup.closure_induction with
    | mem r hr =>
      rcases ComplexReflectionGroup.map_mem_of_mem h𝒲 hr.1 (Or.inl rfl :
        W ∈ ({W, J.mapSubmodule W} : Set (Submodule ℂ V))) with h | h
      · exact Or.inl (Subgroup.subset_closure ⟨hr.1, Or.inl ⟨hr.2, fun x hx => h ▸ ⟨x, hx, rfl⟩⟩⟩)
      · obtain ⟨c, hc⟩ := exists_apply_eq_smul_apply hirr hGJ h𝒲 hne hdim hsG hs hsW hr.1 hr.2 h
        refine Or.inr (Subgroup.subset_closure ⟨G.mul_mem hsG hr.1, Or.inr ⟨c, fun x hx => ?_⟩⟩)
        change s (r x) = _
        rw [hc x hx, map_smul, hss]
    | one => exact Or.inl S.one_mem
    | mul a b _ _ ha hb =>
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (S.mul_mem ha hb)
      · refine Or.inr ?_
        have : s * (a * b) = s * a * s * (s * b) := by
          rw [show s * a * s * (s * b) = s * a * (s * s) * b by simp only [mul_assoc], hs1, mul_one,
            mul_assoc]
        rw [this]; exact S.mul_mem (hconj a ha) hb
      · refine Or.inr ?_
        rw [← mul_assoc]; exact S.mul_mem ha hb
      · refine Or.inl ?_
        have : a * b = s * (s * a) * s * (s * b) := by
          rw [show s * (s * a) * s * (s * b) = (s * s) * a * (s * s) * b by simp only [mul_assoc],
            hs1, one_mul, mul_one]
        rw [this]; exact S.mul_mem (hconj _ ha) hb
    | inv a _ ha =>
      rcases ha with ha | ha
      · exact Or.inl (S.inv_mem ha)
      · refine Or.inr ?_
        have : s * a⁻¹ = s * (s * a)⁻¹ * s := by rw [mul_inv_rev, hsinv, mul_assoc, mul_assoc, hs1, mul_one]
        rw [this]; exact hconj _ (S.inv_mem ha)
  rcases hcases' g hg with h | h
  · exact h
  · exfalso
    obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun h => by
      rw [h, finrank_bot] at hdim; exact absurd hdim (by norm_num) : W ≠ ⊥)
    have h1 : g x₀ = s ((s * g) x₀) := by change g x₀ = s (s (g x₀)); rw [hss]
    have h2 : g x₀ ∈ J.mapSubmodule W := by rw [h1]; exact hsW' _ (hSW _ h x₀ hx₀)
    have h3 : g x₀ = 0 := inner_self_eq_zero.mp
      (inner_eq_zero_of_mem hirr h𝒲 (Or.inl rfl) (Or.inr rfl) hne (hgW x₀ hx₀) h2)
    exact hx₀0 (g.injective (h3.trans (map_zero g).symm))

end SymplecticReflectionGroup