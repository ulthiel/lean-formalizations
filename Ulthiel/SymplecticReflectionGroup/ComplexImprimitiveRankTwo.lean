module

public import Ulthiel.SymplecticReflectionGroup.ComplexImprimitive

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
[Wal26b, (2.9)].

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
* [Wal26b] S. Waldron, *The quaternionic reflection groups with imprimitive complexifications
  and the finite subgroups of GL(C²)*, arXiv:2611.08691.
-/

@[expose] public section

open Module End Submodule UnitaryGroup
open scoped InnerProductSpace

namespace SymplecticReflectionGroup

/-- An alternating bilinear form on a space of dimension `2` is multiplied by the determinant
under a linear map. -/
theorem bilin_map_map_of_finrank_eq_two {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hW : finrank ℂ W = 2) (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (f : W →ₗ[ℂ] W)
    (x y : W) : B (f x) (f y) = LinearMap.det f * B x y := by
  classical
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_eq_succ hW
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
  have hA : ∀ v : Fin 2 → W, A v = B (v 0) (v 1) := fun _ => rfl
  let b := Module.finBasisOfFinrankEq ℂ W hW
  have key := A.eq_smul_basis_det b
  have h1 : B (f x) (f y) = A (f ∘ ![x, y]) := by rw [hA]; rfl
  have h2 : B x y = A ![x, y] := by rw [hA]; rfl
  rw [h1, h2, key]
  simp only [_root_.smul_apply, smul_eq_mul, Basis.det_comp]
  ring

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

/-- **The determinant condition** ([Coh80, proof of Lemma 3.3]; [Wal26b, (2.9)]). Let `s ∈ G` be
a symplectic reflection with `s W = J W`, and let `g ∈ G` map `W` into itself, with restriction
`h` to `W`. Then `s g⁻¹ s g` acts on `W` as the scalar `det h`.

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
  have hgi : ∀ w, g (g⁻¹ w) = w := fun w => g.apply_symm_apply w
  set d := LinearMap.det ((linMap g).restrict hgW)
  let B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun a b : W => ⟪J (s a), (b : V)⟫_ℂ)
    (fun a a' b => by simp [inner_add_left])
    (fun c a b => by simp [J.map_smul, inner_smul_left])
    (fun a b b' => by simp [inner_add_right])
    (fun c a b => by simp [inner_smul_right])
  have hBapp : ∀ a b : W, B a b = ⟪J (s a), (b : V)⟫_ℂ := fun _ _ => rfl
  have hB : ∀ a : W, B a a = 0 := by
    intro a
    rw [hBapp]
    have h1 : ⟪J (s a), (a : V)⟫_ℂ = -⟪J (s a), (a : V)⟫_ℂ :=
      calc ⟪J (s a), (a : V)⟫_ℂ = ⟪s (J (s a)), s a⟫_ℂ := (s.inner_map_map _ _).symm
        _ = ⟪J (s (s a)), s a⟫_ℂ := by rw [hGJ s hsG (s a)]
        _ = ⟪J a, s a⟫_ℂ := by rw [hss]
        _ = _ := inner_map_antisymm _ _
    linear_combination h1 / 2
  -- `u = g⁻¹ s g x - d s x` satisfies `J u ∈ W` and `J u ⟂ W`.
  set u := g⁻¹ (s (g x)) - d • s x
  have hJu : J u ∈ W := by
    simp only [u, map_sub, J.map_smul]
    refine W.sub_mem ?_ (W.smul_mem _ (hsJ x hx))
    rw [hGJ _ (G.inv_mem hgG)]
    exact inv_apply_mem_of_forall_mem hgW (hsJ _ (hgW x hx))
  have horth : ∀ y ∈ W, ⟪J u, y⟫_ℂ = 0 := by
    intro y hy
    have key := bilin_map_map_of_finrank_eq_two hdim B hB ((linMap g).restrict hgW) ⟨x, hx⟩
      ⟨y, hy⟩
    rw [hBapp, hBapp] at key
    simp only [LinearMap.restrict_apply, linMap_apply] at key
    simp only [u, map_sub, J.map_smul, inner_sub_left, inner_smul_left, Complex.conj_conj]
    rw [hGJ _ (G.inv_mem hgG), ← g.inner_map_map, hgi]
    exact sub_eq_zero.mpr key
  have hu : u = 0 := by
    have : J u = 0 := inner_self_eq_zero.mp (horth _ hJu)
    simpa using congrArg J this
  have : g⁻¹ (s (g x)) = d • s x := sub_eq_zero.mp hu
  rw [this, map_smul, hss]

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

end SymplecticReflectionGroup