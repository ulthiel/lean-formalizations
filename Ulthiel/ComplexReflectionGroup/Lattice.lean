module

public import Ulthiel.ComplexReflectionGroup.LineSystem

/-!
# Line systems from integral lattices

Let `O ⊆ ℂ` be a subring. An *integral lattice* over `O` is a subset `Λ ⊆ V` closed under
addition and under multiplication by `O`, such that `(u, v) ∈ O` for all `u, v ∈ Λ`. Its *roots*
are the vectors `v ∈ Λ` with `(v, v) = 2`. The reflection in a root `v` maps `u ∈ Λ` to
`u - (v, u) v ∈ Λ` and preserves norms. Hence the lines spanned by the roots form a star-closed
line system. If every positive real element of `O` is at least `1`, as for `ℤ`, `ℤ[i]` and
`ℤ[ω]`, then distinct roots have distance at least `1`, and there are only finitely many roots.

This is how we construct the exceptional line systems of [LT, Chapter 7] without enumerating
their roots; compare the root systems over rings of definition in [LT, §8.8].

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End Submodule UnitaryGroup

namespace ComplexReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An *integral lattice* over the subring `O ⊆ ℂ`: a subset of `V` closed under addition and
multiplication by elements of `O`, on which the inner product takes values in `O`. -/
structure IsIntegralLattice (O : Subring ℂ) (Λ : Set V) : Prop where
  add_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, u + v ∈ Λ
  smul_mem : ∀ c ∈ O, ∀ v ∈ Λ, c • v ∈ Λ
  inner_mem : ∀ u ∈ Λ, ∀ v ∈ Λ, inner ℂ u v ∈ O

/-- The roots of a lattice: its vectors `v` with `(v, v) = 2`. -/
def latticeRoots (Λ : Set V) : Set V := {v | v ∈ Λ ∧ inner ℂ v v = (2 : ℂ)}

/-- The line system of a lattice: the lines spanned by its roots. -/
def latticeLines (Λ : Set V) : Set (Submodule ℂ V) := (fun v => ℂ ∙ v) '' latticeRoots Λ

variable {O : Subring ℂ} {Λ : Set V}

theorem IsIntegralLattice.sub_mem (hΛ : IsIntegralLattice O Λ) {u v : V} (hu : u ∈ Λ)
    (hv : v ∈ Λ) : u - v ∈ Λ := by
  rw [sub_eq_add_neg, show -v = (-1 : ℂ) • v by simp]
  exact hΛ.add_mem _ hu _ (hΛ.smul_mem _ (O.neg_mem O.one_mem) _ hv)

theorem isLineSystem_latticeLines : IsLineSystem (latticeLines Λ) := by
  rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact finrank_span_singleton hv0

variable [FiniteDimensional ℂ V]

/-- The lines spanned by the roots of an integral lattice form a star-closed line system. -/
theorem isStarClosed_latticeLines (hΛ : IsIntegralLattice O Λ) :
    IsStarClosed (latticeLines Λ) := by
  rintro _ ⟨v, ⟨hvΛ, hvv⟩, rfl⟩ _ ⟨u, ⟨huΛ, huu⟩, rfl⟩
  have hmap : (ℂ ∙ u).map (linMap (lineReflection (ℂ ∙ v))) =
      ℂ ∙ (lineReflection (ℂ ∙ v) u) := by
    rw [Submodule.map_span, Set.image_singleton, linMap_apply]
  rw [hmap]
  refine ⟨lineReflection (ℂ ∙ v) u, ⟨?_, ?_⟩, rfl⟩
  · rw [lineReflection_apply_of_inner_self_eq_two hvv]
    exact hΛ.sub_mem huΛ (hΛ.smul_mem _ (hΛ.inner_mem _ hvΛ _ huΛ) _ hvΛ)
  · rw [LinearIsometryEquiv.inner_map_map, huu]

/-- If every positive real element of `O` is at least `1`, an integral lattice over `O` has
only finitely many roots: distinct roots have distance at least `1`, and the roots lie in a
compact ball. -/
theorem finite_latticeRoots (hΛ : IsIntegralLattice O Λ)
    (hO : ∀ z ∈ O, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r) : (latticeRoots Λ).Finite := by
  -- Distinct roots have distance at least `1`.
  have hsep : ∀ u ∈ latticeRoots Λ, ∀ v ∈ latticeRoots Λ, u ≠ v → 1 ≤ ‖u - v‖ := by
    rintro u ⟨huΛ, -⟩ v ⟨hvΛ, -⟩ huv
    have hmem := hΛ.inner_mem _ (hΛ.sub_mem huΛ hvΛ) _ (hΛ.sub_mem huΛ hvΛ)
    rw [inner_self_eq_norm_sq_to_K] at hmem
    have hpos : 0 < ‖u - v‖ ^ 2 := by
      have : u - v ≠ 0 := sub_ne_zero.mpr huv
      positivity
    have h1 := hO _ hmem (‖u - v‖ ^ 2) (by push_cast; rfl) hpos
    nlinarith [norm_nonneg (u - v)]
  -- The roots lie in the closed ball of radius `2`.
  have hball : latticeRoots Λ ⊆ Metric.closedBall 0 2 := by
    rintro v ⟨-, hvv⟩
    have : ‖v‖ ^ 2 = 2 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hvv]; simp
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg v]
  obtain ⟨t, -, htfin, htcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : V) 2) (by norm_num : (0 : ℝ) < 1 / 2)
  -- Choosing for each root a center of a ball containing it is injective.
  have hcenter : ∀ v ∈ latticeRoots Λ, ∃ x ∈ t, v ∈ Metric.ball x (1 / 2) := fun v hv => by
    have := htcover (hball hv)
    simpa using this
  choose! g hgt hgv using hcenter
  refine Set.Finite.of_finite_image (f := g) (htfin.subset ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; exact hgt v hv
  · intro u hu v hv huv
    by_contra hne
    have h1 := hsep u hu v hv hne
    have hu' := hgv u hu
    have hv' := hgv v hv
    rw [Metric.mem_ball] at hu' hv'
    rw [huv] at hu'
    have : ‖u - v‖ < 1 := by
      calc ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
        _ ≤ dist u (g v) + dist v (g v) := dist_triangle_right u v (g v)
        _ < 1 / 2 + 1 / 2 := add_lt_add hu' hv'
        _ = 1 := by norm_num
    linarith

section Constructions

/-- Positive real integers are at least `1`. -/
theorem one_le_of_mem_bot : ∀ z ∈ (⊥ : Subring ℂ), ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r := by
  rintro z hz r hrz hr
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  have hrn : r = n := by exact_mod_cast hrz
  rw [hrn] at hr ⊢
  have : (0 : ℤ) < n := by exact_mod_cast hr
  exact_mod_cast this

theorem int_mem_bot (n : ℤ) : (n : ℂ) ∈ (⊥ : Subring ℂ) := Subring.mem_bot.mpr ⟨n, rfl⟩

theorem conj_mem_bot : ∀ z ∈ (⊥ : Subring ℂ), starRingEnd ℂ z ∈ (⊥ : Subring ℂ) := by
  rintro z hz
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hz
  rw [map_intCast]; exact int_mem_bot n

variable {ι : Type*} [Fintype ι]

/-- The lattice `D_n` over `O` with respect to `π ∈ O`: the combinations `∑ x i • e i` with
`x i ∈ O` and `∑ x i ∈ π O`. For `O = ℤ` and `π = 2` this is the lattice `D_n`; for
`O = ℤ[ω]` and `π = θ` it is the lattice of the line system `D_n^{(3)}`. -/
def dLattice (O : Subring ℂ) (π : ℂ) (e : ι → V) : Set V :=
  {v | ∃ x : ι → ℂ, (∀ i, x i ∈ O) ∧ (∃ c ∈ O, ∑ i, x i = π * c) ∧ v = ∑ i, x i • e i}

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_dLattice {O : Subring ℂ} (hconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O)
    (π : ℂ) {e : ι → V} (he : Orthonormal ℂ e) : IsIntegralLattice O (dLattice O π e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩ _ ⟨y, hy, ⟨d, hd, hyd⟩, rfl⟩
    refine ⟨x + y, fun i => O.add_mem (hx i) (hy i), ⟨c + d, O.add_mem hc hd, ?_⟩, ?_⟩
    · simp [Finset.sum_add_distrib, hxc, hyd, mul_add]
    · simp [add_smul, Finset.sum_add_distrib]
  · rintro a ha _ ⟨x, hx, ⟨c, hc, hxc⟩, rfl⟩
    refine ⟨a • x, fun i => O.mul_mem ha (hx i), ⟨a * c, O.mul_mem ha hc, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxc]; ring
    · simp [Finset.smul_sum, smul_smul]
  · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨y, hy, -, rfl⟩
    rw [he.inner_sum]
    exact Subring.sum_mem _ fun i _ => O.mul_mem (hconj _ (hx i)) (hy i)

/-- Gluing: the set `M + O h` of the vectors `m + c • h` with `m ∈ M` and `c ∈ O`. -/
def glue (O : Subring ℂ) (M : Set V) (h : V) : Set V := {v | ∃ m ∈ M, ∃ c ∈ O, v = m + c • h}

omit [FiniteDimensional ℂ V] in
/-- If `O` is closed under complex conjugation, `M` is an integral lattice over `O`, and
`(h, M)` and `(h, h)` lie in `O`, then `M + O h` is an integral lattice over `O`. -/
theorem isIntegralLattice_glue {O : Subring ℂ} (hconj : ∀ z ∈ O, starRingEnd ℂ z ∈ O)
    {M : Set V} (hM : IsIntegralLattice O M) {h : V} (hhM : ∀ m ∈ M, inner ℂ h m ∈ O)
    (hhh : inner ℂ h h ∈ O) : IsIntegralLattice O (glue O M h) := by
  have hmh : ∀ m ∈ M, inner ℂ m h ∈ O := fun m hm => by
    rw [← inner_conj_symm]; exact hconj _ (hhM m hm)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨m, hm, c, hc, rfl⟩ _ ⟨m', hm', c', hc', rfl⟩
    exact ⟨m + m', hM.add_mem _ hm _ hm', c + c', O.add_mem hc hc', by rw [add_smul]; abel⟩
  · rintro d hd _ ⟨m, hm, c, hc, rfl⟩
    exact ⟨d • m, hM.smul_mem _ hd _ hm, d * c, O.mul_mem hd hc, by rw [smul_add, smul_smul]⟩
  · rintro _ ⟨m, hm, c, hc, rfl⟩ _ ⟨m', hm', c', hc', rfl⟩
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    repeat
      first
        | exact hM.inner_mem _ hm _ hm' | exact hmh m hm | exact hhM m' hm' | exact hhh
        | exact hc' | exact hconj _ hc | apply O.add_mem | apply O.mul_mem

/-- The lattice `E_8` with respect to an orthonormal family `e₀, …, e₇`: the lattice `D_8`
glued with `z = ½ (e₀ + ⋯ + e₇)` ([LT, §7.6.1]). -/
noncomputable def e8Lattice (e : Fin 8 → V) : Set V :=
  glue ⊥ (dLattice ⊥ 2 e) (∑ i, (1 / 2 : ℂ) • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_e8Lattice {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice ⊥ (e8Lattice e) := by
  refine isIntegralLattice_glue conj_mem_bot (isIntegralLattice_dLattice conj_mem_bot 2 he) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, ← Finset.mul_sum, hxc]
    convert hc using 1
    simp only [map_div₀, map_one, map_ofNat]; ring
  · rw [he.inner_sum]
    simp only [map_div₀, map_one, map_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    convert int_mem_bot 2 using 1
    norm_num

/-- The primitive cube root of unity `ω = ½ (-1 + i √3)`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem omega_sq : omega ^ 2 = -1 - omega := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, sq] <;> nlinarith

theorem conj_omega : starRingEnd ℂ omega = -1 - omega := by
  apply Complex.ext <;> simp [omega]
  ring

/-- The ring `ℤ[ω]` of Eisenstein integers. -/
noncomputable def eisenstein : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * omega}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c - b * d, by
      push_cast; linear_combination (b * d : ℂ) * omega_sq⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

theorem mem_eisenstein {z : ℂ} : z ∈ eisenstein ↔ ∃ a b : ℤ, z = a + b * omega := Iff.rfl

theorem int_mem_eisenstein (n : ℤ) : (n : ℂ) ∈ eisenstein := ⟨n, 0, by simp⟩

theorem conj_mem_eisenstein : ∀ z ∈ eisenstein, starRingEnd ℂ z ∈ eisenstein := by
  rintro _ ⟨a, b, rfl⟩
  refine ⟨a - b, -b, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_omega]
  push_cast; ring

/-- Positive real Eisenstein integers are at least `1`. -/
theorem one_le_of_mem_eisenstein :
    ∀ z ∈ eisenstein, ∀ r : ℝ, (r : ℂ) = z → 0 < r → 1 ≤ r := by
  rintro _ ⟨a, b, rfl⟩ r hr hpos
  have him := congrArg Complex.im hr
  have hre := congrArg Complex.re hr
  simp [omega] at him hre
  subst him
  simp at hre
  rw [hre] at hpos ⊢
  have : (0 : ℤ) < a := by exact_mod_cast hpos
  exact_mod_cast this

/-- `θ = ω - ω² = 1 + 2ω = i √3`. -/
noncomputable def theta : ℂ := 1 + 2 * omega

theorem theta_mem_eisenstein : theta ∈ eisenstein := ⟨1, 2, by simp [theta]⟩

theorem conj_theta : starRingEnd ℂ theta = -theta := by
  simp only [theta, map_add, map_one, map_mul, map_ofNat, conj_omega]; ring

theorem theta_mul_theta : theta * theta = -3 := by
  have h := omega_sq
  simp only [theta]; linear_combination 4 * h

theorem theta_ne_zero : theta ≠ 0 := by
  intro h; have := theta_mul_theta; rw [h] at this; norm_num at this

/-- [LT, §7.6.1] The lattice `K_6` over `ℤ[ω]` with respect to an orthonormal family
`e₀, …, e₅`: the lattice of `D_6^{(3)}` glued with `θ⁻¹ (e₀ + ⋯ + e₅)`. -/
noncomputable def k6Lattice (e : Fin 6 → V) : Set V :=
  glue eisenstein (dLattice eisenstein theta e) (∑ i, theta⁻¹ • e i)

omit [FiniteDimensional ℂ V] in
theorem isIntegralLattice_k6Lattice {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsIntegralLattice eisenstein (k6Lattice e) := by
  refine isIntegralLattice_glue conj_mem_eisenstein
    (isIntegralLattice_dLattice conj_mem_eisenstein theta he) ?_ ?_
  · rintro _ ⟨x, -, ⟨c, hc, hxc⟩, rfl⟩
    rw [he.inner_sum, ← Finset.mul_sum, hxc, map_inv₀, conj_theta]
    convert eisenstein.neg_mem hc using 1
    field_simp [theta_ne_zero]
  · rw [he.inner_sum]
    simp only [map_inv₀, conj_theta, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    convert int_mem_eisenstein 2 using 1
    rw [inv_neg, neg_mul, ← mul_inv, theta_mul_theta]
    norm_num

/-- The sublattice of the vectors of `Λ` orthogonal to every vector of `S`. -/
def orthLattice (Λ S : Set V) : Set V := {v | v ∈ Λ ∧ ∀ s ∈ S, inner ℂ s v = 0}

omit [FiniteDimensional ℂ V] in
theorem IsIntegralLattice.orthLattice {O : Subring ℂ} {Λ : Set V} (hΛ : IsIntegralLattice O Λ)
    (S : Set V) : IsIntegralLattice O (orthLattice Λ S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
    exact ⟨hΛ.add_mem _ hu _ hv, fun s hs => by rw [inner_add_right, hu' s hs, hv' s hs, add_zero]⟩
  · rintro c hc v ⟨hv, hv'⟩
    exact ⟨hΛ.smul_mem _ hc _ hv, fun s hs => by rw [inner_smul_right, hv' s hs, mul_zero]⟩
  · rintro u ⟨hu, -⟩ v ⟨hv, -⟩
    exact hΛ.inner_mem _ hu _ hv

omit [FiniteDimensional ℂ V] in
/-- The line system of `orthLattice Λ S` consists of the lines of `Λ` orthogonal to `S`. -/
theorem latticeLines_orthLattice (Λ S : Set V) :
    latticeLines (orthLattice Λ S) = {ℓ | ℓ ∈ latticeLines Λ ∧ ∀ s ∈ S, ℓ ≤ (ℂ ∙ s)ᗮ} := by
  ext ℓ
  constructor
  · rintro ⟨v, ⟨⟨hv, hvS⟩, hvv⟩, rfl⟩
    refine ⟨⟨v, ⟨hv, hvv⟩, rfl⟩, fun s hs => ?_⟩
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hvS s hs
  · rintro ⟨⟨v, ⟨hv, hvv⟩, rfl⟩, hS⟩
    refine ⟨v, ⟨⟨hv, fun s hs => ?_⟩, hvv⟩, rfl⟩
    have := hS s hs
    rw [Submodule.span_singleton_le_iff_mem,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact this

/-- [LT, §7.6.1] The lattice `E_7`: the vectors of `E_8` orthogonal to the root
`z = ½ (e₀ + ⋯ + e₇)`. -/
noncomputable def e7Lattice (e : Fin 8 → V) : Set V :=
  orthLattice (e8Lattice e) {∑ i, (1 / 2 : ℂ) • e i}

/-- [LT, §7.6.1] The lattice `E_6`: the vectors of `E_8` orthogonal to the star with roots
`e₀ - e₁`, `e₁ - e₂` and `e₀ - e₂`. -/
noncomputable def e6Lattice (e : Fin 8 → V) : Set V :=
  orthLattice (e8Lattice e) {e 0 - e 1, e 1 - e 2}

/-- [LT, §7.6.1] The line system `E_8` of the roots of the lattice `E_8` is star-closed and
finite. -/
theorem e8Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e8Lattice e)) ∧ IsStarClosed (latticeLines (e8Lattice e)) ∧
      (latticeRoots (e8Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_e8Lattice he),
    finite_latticeRoots (isIntegralLattice_e8Lattice he) one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The line system `E_7`, the lines of `E_8` orthogonal to `z`, is star-closed and
finite. -/
theorem e7Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e7Lattice e)) ∧ IsStarClosed (latticeLines (e7Lattice e)) ∧
      (latticeRoots (e7Lattice e)).Finite :=
  have h := (isIntegralLattice_e8Lattice he).orthLattice {∑ i, (1 / 2 : ℂ) • e i}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h, finite_latticeRoots h one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The line system `E_6`, the lines of `E_8` orthogonal to a star, is star-closed
and finite. -/
theorem e6Lines_spec {e : Fin 8 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (e6Lattice e)) ∧ IsStarClosed (latticeLines (e6Lattice e)) ∧
      (latticeRoots (e6Lattice e)).Finite :=
  have h := (isIntegralLattice_e8Lattice he).orthLattice {e 0 - e 1, e 1 - e 2}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h, finite_latticeRoots h one_le_of_mem_bot⟩

/-- [LT, §7.6.1] The lattice `K_5`: the vectors of `K_6` orthogonal to the root
`θ⁻¹ (e₀ + ⋯ + e₅)`. -/
noncomputable def k5Lattice (e : Fin 6 → V) : Set V :=
  orthLattice (k6Lattice e) {∑ i, theta⁻¹ • e i}

/-- [LT, §7.6.1] The line system `K_6` of the roots of the lattice `K_6` is star-closed and
finite. -/
theorem k6Lines_spec {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (k6Lattice e)) ∧ IsStarClosed (latticeLines (k6Lattice e)) ∧
      (latticeRoots (k6Lattice e)).Finite :=
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines (isIntegralLattice_k6Lattice he),
    finite_latticeRoots (isIntegralLattice_k6Lattice he) one_le_of_mem_eisenstein⟩

/-- [LT, §7.6.1] The line system `K_5`, the lines of `K_6` orthogonal to `θ⁻¹ (e₀ + ⋯ + e₅)`,
is star-closed and finite. -/
theorem k5Lines_spec {e : Fin 6 → V} (he : Orthonormal ℂ e) :
    IsLineSystem (latticeLines (k5Lattice e)) ∧ IsStarClosed (latticeLines (k5Lattice e)) ∧
      (latticeRoots (k5Lattice e)).Finite :=
  have h := (isIntegralLattice_k6Lattice he).orthLattice {∑ i, theta⁻¹ • e i}
  ⟨isLineSystem_latticeLines, isStarClosed_latticeLines h,
    finite_latticeRoots h one_le_of_mem_eisenstein⟩

end Constructions

end ComplexReflectionGroup
