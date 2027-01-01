/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RingOfDefinitionClassification
public import Ulthiel.ComplexReflectionGroup.ReflectionRepresentation.RingOfDefinitionPrimitiveRings
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.ComplexTraceField
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.ComplexTraceFieldList
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.QuadraticIntegers

/-!
# Complex symplectic reflection groups over the integers of the trace field

A complex symplectic reflection group `G` acts on `V = W ⊕ J W` for a unitary reflection group `H`
on `W`. By [LT, Theorem 8.31], `H` can be written by matrices over the ring of integers `𝓞_F` of its
field of definition `F`. The trace field `K` of `G` is the field of real numbers in `F`
(`IsInvLagrangian.mem_traceField_iff`), and we show that `G` can be written by matrices over the
ring of integers `𝓞_K` of `K`:

* `isDefinedOverIntegers_of_isComplex`: if `G` is symplectically irreducible and complex, `V` has a
  basis in which the elements of `G` have their matrix entries in the ring of algebraic integers of
  the trace field.

The proof uses that `𝓞_F` stabilizes a lattice `𝓞_K + 𝓞_K x` in `ℂ` (`HasRealLattice`). If `bᵢ` is a
basis of `W` in which `H` has its entries in `𝓞_F`, then the vectors `u + J u` for `u = bᵢ` and
`u = x bᵢ` form a basis of `V` as required (`IsInvLagrangian.isDefinedOverIntegers`).

If `F` is not real, the statement on the lattice holds if `𝓞_F = 𝓞_K + 𝓞_K x` for some `x`, that is,
if `𝓞_F` has a basis over `𝓞_K`. We find such an `x` for the field of definition of every
irreducible unitary reflection group (`hasRealLattice_of_isOfClass`).

## Reference

* [LT] G. I. Lehrer, D. E. Taylor, *Unitary reflection groups*, Australian Mathematical Society
  Lecture Series 20, Cambridge University Press, 2009.
-/

@[expose] public section

open Module End UnitaryGroup ComplexReflectionGroup
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

/-! ### Lattices over the real integers of a field -/

section Lattice

variable {F : Subfield ℂ} {x y z : ℂ}

/-- The number `y` is of the form `p + q x` with real algebraic integers `p` and `q` in `F`. -/
def IsRealIntComb (F : Subfield ℂ) (x y : ℂ) : Prop :=
  ∃ p q : ℝ, (p : ℂ) ∈ F.integers ∧ (q : ℂ) ∈ F.integers ∧ y = p + q * x

theorem IsRealIntComb.ofReal {r : ℝ} (hr : (r : ℂ) ∈ F.integers) : IsRealIntComb F x r :=
  ⟨r, 0, hr, by simp, by simp⟩

theorem IsRealIntComb.self : IsRealIntComb F x x :=
  ⟨0, 1, by simp, by simp, by simp⟩

theorem IsRealIntComb.add (hy : IsRealIntComb F x y) (hz : IsRealIntComb F x z) :
    IsRealIntComb F x (y + z) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hy
  obtain ⟨p', q', hp', hq', rfl⟩ := hz
  exact ⟨p + p', q + q', by push_cast; exact add_mem hp hp', by push_cast; exact add_mem hq hq',
    by push_cast; ring⟩

theorem IsRealIntComb.smul {r : ℝ} (hr : (r : ℂ) ∈ F.integers) (hy : IsRealIntComb F x y) :
    IsRealIntComb F x (r * y) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hy
  exact ⟨r * p, r * q, by push_cast; exact mul_mem hr hp, by push_cast; exact mul_mem hr hq,
    by push_cast; ring⟩

theorem IsRealIntComb.neg (hy : IsRealIntComb F x y) : IsRealIntComb F x (-y) := by
  have h := hy.smul (r := -1) (by simp)
  simpa using h

theorem IsRealIntComb.mul (hy : IsRealIntComb F x y) (hz : IsRealIntComb F x z)
    (hzx : IsRealIntComb F x (z * x)) : IsRealIntComb F x (y * z) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hy
  rw [show (p + q * x) * z = p * z + q * (z * x) by ring]
  exact (hz.smul hp).add (hzx.smul hq)

/-- Let `𝓞` be the ring of real algebraic integers in `F`. There is a number `x` which is not real
such that the lattice `𝓞 + 𝓞 x` in `ℂ` is stable under multiplication by the algebraic integers in
`F`. -/
def HasRealLattice (F : Subfield ℂ) : Prop :=
  ∃ x : ℂ, x.im ≠ 0 ∧ ∀ y ∈ F.integers, IsRealIntComb F x y ∧ IsRealIntComb F x (y * x)

/-- It suffices to check generators of the ring of algebraic integers in `F`. -/
theorem hasRealLattice_of_closure {T : Set ℂ} (hF : F.integers = Subring.closure T)
    (hx : x.im ≠ 0) (hT : ∀ t ∈ T, IsRealIntComb F x t ∧ IsRealIntComb F x (t * x)) :
    HasRealLattice F := by
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hF] at hy
  induction hy using Subring.closure_induction with
  | mem t ht => exact hT t ht
  | zero =>
    have h : IsRealIntComb F x 0 := by
      simpa using IsRealIntComb.ofReal (x := x) (r := 0) (by simp)
    rw [zero_mul]; exact ⟨h, h⟩
  | one =>
    refine ⟨?_, by rw [one_mul]; exact .self⟩
    simpa using IsRealIntComb.ofReal (x := x) (r := 1) (by simp)
  | add y z _ _ hy hz => rw [add_mul]; exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | neg y _ hy => rw [neg_mul]; exact ⟨hy.1.neg, hy.2.neg⟩
  | mul y z _ _ hy hz =>
    refine ⟨hy.1.mul hz.1 hz.2, ?_⟩
    rw [show y * z * x = y * x * z by ring]
    exact hy.2.mul hz.1 hz.2

/-- If `F` consists of real numbers, every lattice `𝓞 + 𝓞 x` is stable. -/
theorem hasRealLattice_of_real (hF : ∀ y ∈ F, y.im = 0) : HasRealLattice F := by
  refine ⟨Complex.I, by simp, fun y hy => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = y := ⟨y.re, Complex.ext rfl (hF y hy.1).symm⟩
  exact ⟨.ofReal hy, .smul hy .self⟩

/-- Let `F` be stable under complex conjugation and let `x ∈ F` be an algebraic integer which is not
real. If the ring of algebraic integers in `F` is generated by elements of `𝓞 + 𝓞 x`, it is equal to
`𝓞 + 𝓞 x`. -/
theorem hasRealLattice_of_mem (hc : ∀ y ∈ F, conj y ∈ F) (hxF : x ∈ F.integers) (hx : x.im ≠ 0)
    {T : Set ℂ} (hF : F.integers = Subring.closure T) (hT : ∀ t ∈ T, IsRealIntComb F x t) :
    HasRealLattice F := by
  refine hasRealLattice_of_closure hF hx fun t ht => ⟨hT t ht, ?_⟩
  have hx' : conj x ∈ F.integers :=
    ⟨hc x hxF.1, IsIntegral.map (starRingEnd ℂ).toIntAlgHom hxF.2⟩
  have h1 : ((2 * x.re : ℝ) : ℂ) ∈ F.integers := Complex.add_conj x ▸ add_mem hxF hx'
  have h2 : ((Complex.normSq x : ℝ) : ℂ) ∈ F.integers := Complex.mul_conj x ▸ mul_mem hxF hx'
  have h3 : IsRealIntComb F x (x * x) := by
    have h4 : x * x = ((2 * x.re : ℝ) : ℂ) * x + -((Complex.normSq x : ℝ) : ℂ) := by
      rw [← Complex.add_conj, ← Complex.mul_conj]; ring
    rw [h4]
    exact (IsRealIntComb.self.smul h1).add (IsRealIntComb.ofReal h2).neg
  obtain ⟨p, q, hp, hq, rfl⟩ := hT t ht
  rw [show (p + q * x) * x = p * x + q * (x * x) by ring]
  exact (IsRealIntComb.self.smul hp).add (h3.smul hq)

/-- If the ring of algebraic integers in `F` is generated by a number `x` which is not real and by
real numbers, it has the basis `1, x` over its subring of real numbers. -/
theorem hasRealLattice_of_closure_insert (hc : ∀ y ∈ F, conj y ∈ F) (hx : x.im ≠ 0) {T : Set ℂ}
    (hF : F.integers = Subring.closure (insert x T)) (hT : ∀ t ∈ T, t.im = 0) :
    HasRealLattice F := by
  have hm : ∀ t ∈ insert x T, t ∈ F.integers := fun t ht => hF ▸ Subring.subset_closure ht
  refine hasRealLattice_of_mem hc (hm x (Set.mem_insert _ _)) hx hF fun t ht => ?_
  rcases ht with rfl | ht
  · exact .self
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = t := ⟨t.re, Complex.ext rfl (hT t ht).symm⟩
    exact .ofReal (hm _ (Set.mem_insert_of_mem _ ht))

end Lattice

/-! ### The groups -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : QuaternionicStructure V} {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {W : Submodule ℂ V}

/-- Let `V = W ⊕ J W` for a subspace `W` which is invariant under `G`, such that the group `H` of
restrictions to `W` is irreducible and has its matrix entries in the ring of definition of `H` in
some basis of `W`. If the field of definition of `H` has a lattice as in `HasRealLattice`, then `G`
is realized over the integers of its trace field. -/
theorem IsInvLagrangian.isDefinedOverIntegers [Finite G] [Nontrivial V]
    (hW : IsInvLagrangian J G W) (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    (hirr : IsIrreducible (linMaps (restrictGroup G W : Set (W ≃ₗᵢ[ℂ] W))))
    (hdef : IsDefinedOverRingOfDefinition (restrictGroup G W))
    (hF : HasRealLattice (fieldOfDefinition (restrictGroup G W))) :
    IsDefinedOverIntegers G (traceField G) := by
  obtain ⟨b, hb⟩ := hdef
  obtain ⟨x, hx, hF⟩ := hF
  set F := fieldOfDefinition (restrictGroup G W)
  have hreal : ∀ r : ℝ, (r : ℂ) ∈ F.integers → (r : ℂ) ∈ (traceField G).integers := fun r hr =>
    ⟨(hW.mem_traceField_iff hGJ hirr).mpr ⟨hr.1, Complex.ofReal_im r⟩, hr.2⟩
  let φ : W → V := fun u => u + J u
  have hφadd : ∀ u w, φ (u + w) = φ u + φ w := fun u w => by
    simp only [φ, Submodule.coe_add, QuaternionicStructure.map_add]; abel
  have hφsmul : ∀ (r : ℝ) u, φ ((r : ℂ) • u) = (r : ℂ) • φ u := fun r u => by
    simp only [φ, Submodule.coe_smul, QuaternionicStructure.map_smul, Complex.conj_ofReal, smul_add]
  have hφsum : ∀ f : Fin (finrank ℂ W) → W, φ (∑ i, f i) = ∑ i, φ (f i) := fun f =>
    map_sum (AddMonoidHom.mk' φ hφadd) f _
  let v : Fin (finrank ℂ W) × Fin 2 → V := fun k => ![φ (b k.1), φ (x • b k.1)] k.2
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    set S := Submodule.span ℂ (Set.range v)
    have hx0 : x - conj x ≠ 0 := fun h => hx (by
      have := congrArg Complex.im h
      simp at this; linarith)
    have h0 : ∀ i, φ (b i) ∈ S := fun i => Submodule.subset_span ⟨(i, 0), rfl⟩
    have h1 : ∀ i, J (b i) ∈ S := fun i => by
      have h2 : φ (x • b i) ∈ S := Submodule.subset_span ⟨(i, 1), rfl⟩
      have h3 : J (b i : V) = (x - conj x)⁻¹ • (x • φ (b i) - φ (x • b i)) := by
        have h4 : x • φ (b i) - φ (x • b i) = (x - conj x) • J (b i : V) := by
          simp only [φ, Submodule.coe_smul, QuaternionicStructure.map_smul, smul_add, sub_smul]
          abel
        rw [h4, smul_smul, inv_mul_cancel₀ hx0, one_smul]
      rw [h3]
      exact S.smul_mem _ (sub_mem (S.smul_mem _ (h0 i)) h2)
    have h2 : ∀ i, (b i : V) ∈ S := fun i => by
      have h3 : (b i : V) = φ (b i) - J (b i) := by simp [φ]
      rw [h3]; exact sub_mem (h0 i) (h1 i)
    have h3 : ∀ w : W, (w : V) ∈ S ∧ J w ∈ S := fun w => by
      have h4 : (w : V) = ∑ i, b.repr w i • (b i : V) := by
        refine (congrArg Subtype.val (b.sum_repr w)).symm.trans ?_
        rw [Submodule.coe_sum]; rfl
      refine ⟨h4 ▸ sum_mem fun i _ => S.smul_mem _ (h2 i), ?_⟩
      have h5 : J (w : V) = ∑ i, conj (b.repr w i) • J (b i : V) := by
        rw [h4]
        exact (map_sum J.toLinearMap _ _).trans (Finset.sum_congr rfl fun i _ => J.map_smul _ _)
      rw [h5]; exact sum_mem fun i _ => S.smul_mem _ (h1 i)
    rw [← hW.sup, sup_le_iff]
    refine ⟨fun w hw => (h3 ⟨w, hw⟩).1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (h3 ⟨w, hw⟩).2
  let B := basisOfTopLeSpanOfCardEqFinrank v hspan (by simp [hW.finrank_eq, mul_comm])
  have hB : ∀ k, B k = v k := fun k => by simp [B, coe_basisOfTopLeSpanOfCardEqFinrank]
  refine isDefinedOverIntegers_of_basis B fun g hg => ?_
  have hs : g ∈ stab W := mem_stab_of_forall_mem fun v hv => hW.1 g hg ⟨v, hv, rfl⟩
  have hgφ : ∀ u : W, g (φ u) = φ (restrictHom W ⟨g, hs⟩ u) := fun u => by
    simp only [φ, map_add, coe_restrictHom, hGJ g hg]
  have hmem : restrictHom W ⟨g, hs⟩ ∈ restrictGroup G W := mem_restrictGroup.mpr ⟨⟨g, hs⟩, hg, rfl⟩
  have key : ∀ (c : ℂ) (j), (∀ y ∈ F.integers, IsRealIntComb F x (y * c)) →
      ∃ a : Fin (finrank ℂ W) × Fin 2 → ℂ, (∀ k, a k ∈ (traceField G).integers) ∧
        g (φ (c • b j)) = ∑ k, a k • B k := fun c j hc => by
    choose p q hp hq hpq using fun i => hc _ (hb _ hmem i j)
    refine ⟨fun k => ![(p k.1 : ℂ), (q k.1 : ℂ)] k.2, fun ⟨k, l⟩ => by
      fin_cases l; exacts [hreal _ (hp k), hreal _ (hq k)], ?_⟩
    have h1 : restrictHom W ⟨g, hs⟩ (c • b j) =
        ∑ i, ((p i : ℂ) • b i + (q i : ℂ) • (x • b i)) := by
      rw [map_smul]
      conv_lhs => rw [← b.sum_repr (restrictHom W ⟨g, hs⟩ (b j)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := hpq i
      rw [LinearMap.toMatrix_apply, linMap_apply] at h2
      rw [smul_smul, smul_smul, ← add_smul, mul_comm, h2]
    rw [hgφ, h1, hφsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, hφadd, hφsmul, hφsmul, hB, hB]; rfl
  rintro ⟨j, l⟩
  rw [hB]
  fin_cases l
  · obtain ⟨a, ha, h⟩ := key 1 j fun y hy => by rw [mul_one]; exact (hF y hy).1
    exact ⟨a, ha, by rw [← h, one_smul]; rfl⟩
  · exact key x j fun y hy => (hF y hy).2

/-! ### The fields of definition of the irreducible unitary reflection groups -/

section Classes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)}

theorem hasRealLattice_zetaT {n : ℕ} (hn : 3 ≤ n)
    (h : fieldOfDefinition G = Subfield.closure {zetaT n}) :
    HasRealLattice (fieldOfDefinition G) := by
  have : NeZero n := ⟨by omega⟩
  exact hasRealLattice_of_closure_insert (T := ∅) (fun _ hy => star_mem_fieldOfDefinition hy)
    (zetaT_im_ne_zero hn) ((ringOfDefinition_eq_closure_zetaT h).trans (by simp)) (by simp)

theorem hasRealLattice_omega_tau (h : fieldOfDefinition G = Subfield.closure {omega, tau}) :
    HasRealLattice (fieldOfDefinition G) :=
  hasRealLattice_of_closure_insert (T := {tau}) (fun _ hy => star_mem_fieldOfDefinition hy)
    omega_im_ne_zero (ringOfDefinition_eq_closure_omega_tau h)
    (by rintro _ rfl; exact Complex.ofReal_im _)

/-- The ring of integers of `ℚ(ω, √-2)` has the basis `1, 1 + ω - √-2 ω` over the ring of integers
`ℤ[√6]` of its subfield of real numbers. -/
theorem hasRealLattice_g14 :
    HasRealLattice
      (fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 14) 2})) := by
  set F := fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo 14) 2})
  have hF : F.integers = Subring.closure {omega, Complex.I * ((√2 : ℝ) : ℂ)} := ringOfDefinition_g14
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = Complex.I * ((√2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs2 : s * s = -2 := by
    rw [hs]; linear_combination ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) * Complex.I_mul_I - h2
  rw [← hs] at hF
  have mω : omega ∈ F.integers := hF ▸ Subring.subset_closure (by simp)
  have ms : s ∈ F.integers := hF ▸ Subring.subset_closure (by simp)
  have h6 : ((√6 : ℝ) : ℂ) = -((2 * omega + 1) * s) := by
    have h23 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [two_mul_omega_add_one, hs, ← h23, Complex.ofReal_mul]
    linear_combination (((√2 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ)) * Complex.I_mul_I
  have m6 : ((√6 : ℝ) : ℂ) ∈ F.integers := by
    rw [h6]; exact neg_mem (mul_mem (add_mem (mul_mem (ofNat_mem _ 2) mω) (one_mem _)) ms)
  have hω := omega_sq
  refine hasRealLattice_of_mem (fun _ hy => star_mem_fieldOfDefinition hy)
    (x := 1 + omega - s * omega) (sub_mem (add_mem (one_mem _) mω) (mul_mem ms mω)) ?_ hF ?_
  · have h3 : (0 : ℝ) < √3 := by positivity
    have h4 : (0 : ℝ) < √2 := by positivity
    rw [hs]
    have h5 : (1 + omega - Complex.I * ((√2 : ℝ) : ℂ) * omega).im = (√3 + √2) / 2 := by
      simp [omega]; ring
    rw [h5]; positivity
  · rintro t (rfl | ht)
    · refine ⟨1 - √6, 3 - √6, ?_, ?_, ?_⟩
      · push_cast; exact sub_mem (one_mem _) m6
      · push_cast; exact sub_mem (ofNat_mem _ 3) m6
      · push_cast; rw [h6]; linear_combination (2 * s ^ 2 - 2 * s) * hω - (omega + 2) * hs2
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      refine ⟨√6 - 4, 2 * √6 - 4, ?_, ?_, ?_⟩
      · push_cast; exact sub_mem m6 (ofNat_mem _ 4)
      · push_cast; exact sub_mem (mul_mem (ofNat_mem _ 2) m6) (ofNat_mem _ 4)
      · push_cast; rw [h6]; linear_combination (4 * s - 4 * s ^ 2) * hω + (2 * omega + 4) * hs2

theorem hasRealLattice_rankTwo {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 22) :
    HasRealLattice
      (fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.rankTwo k) 2})) := by
  obtain ⟨h4, h22⟩ := hk
  interval_cases k
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g4
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g5
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g6
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g7
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g8
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g9
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g10
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g11
  · exact hasRealLattice_of_closure_insert (x := Complex.I * ((√2 : ℝ) : ℂ)) (T := ∅)
      (fun _ hy => star_mem_fieldOfDefinition hy) (by simp)
      (ringOfDefinition_g12.trans (by simp)) (by simp)
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g13
  · exact hasRealLattice_g14
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g15
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g16
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g17
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g18
  · exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_g19
  · exact hasRealLattice_omega_tau fieldOfDefinition_g20
  · refine hasRealLattice_of_closure_insert (x := zetaT 12) (T := {tau})
      (fun _ hy => star_mem_fieldOfDefinition hy) (zetaT_im_ne_zero (by norm_num))
      (ringOfDefinition_g21.trans ?_) (by rintro _ rfl; exact Complex.ofReal_im _)
    rw [Set.insert_eq (zetaT 12), Subring.closure_union, closure_zetaT_twelve,
      ← Subring.closure_union, Set.insert_union, Set.singleton_union]
  · exact hasRealLattice_of_closure_insert (T := {tau}) (fun _ hy => star_mem_fieldOfDefinition hy)
      (by simp) ringOfDefinition_g22 (by rintro _ rfl; exact Complex.ofReal_im _)

theorem hasRealLattice_prim {t : PrimType} {n : ℕ} (hn : STClass.Fits n (.prim t)) :
    HasRealLattice
      (fieldOfDefinition (Subgroup.closure {g | eucMatrix g ∈ stMats (.prim t) n})) := by
  have hbot : ∀ {F : Subfield ℂ}, F ≤ ⊥ → HasRealLattice F := fun hF =>
    hasRealLattice_of_real fun y hy => im_eq_zero_of_mem_bot y (hF hy)
  have hτ : ∀ {F : Subfield ℂ}, F ≤ Subfield.closure {tau} → HasRealLattice F := fun hF =>
    hasRealLattice_of_real fun y hy => im_eq_zero_of_mem_closure
      (by rintro _ rfl; exact Complex.ofReal_im _) y (hF hy)
  cases t with
  | A =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := hn.2 rfl; omega⟩
    exact hbot (fieldOfDefinition_a (by have := hn.2 rfl; omega)).le
  | E6 => obtain rfl := hn.1 6 rfl; exact hbot fieldOfDefinition_e6_le
  | E7 => obtain rfl := hn.1 7 rfl; exact hbot fieldOfDefinition_e7_le
  | E8 => obtain rfl := hn.1 8 rfl; exact hbot fieldOfDefinition_e8_le
  | F4 => obtain rfl := hn.1 4 rfl; exact hbot fieldOfDefinition_f4_le
  | K5 => obtain rfl := hn.1 5 rfl; exact hasRealLattice_zetaT le_rfl fieldOfDefinition_k5
  | K6 => obtain rfl := hn.1 6 rfl; exact hasRealLattice_zetaT le_rfl fieldOfDefinition_k6
  | N4 => obtain rfl := hn.1 4 rfl; exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_n4
  | O4 => obtain rfl := hn.1 4 rfl; exact hasRealLattice_zetaT (by norm_num) fieldOfDefinition_o4
  | L3 =>
    obtain rfl := hn.1 3 rfl
    exact hasRealLattice_zetaT le_rfl (by rw [zetaT_three_eq_omega, fieldOfDefinition_l3])
  | M3 =>
    obtain rfl := hn.1 3 rfl
    exact hasRealLattice_zetaT le_rfl (by rw [zetaT_three_eq_omega, fieldOfDefinition_m3])
  | L4 =>
    obtain rfl := hn.1 4 rfl
    exact hasRealLattice_zetaT le_rfl (by rw [zetaT_three_eq_omega, fieldOfDefinition_l4])
  | H3 => obtain rfl := hn.1 3 rfl; exact hτ fieldOfDefinition_h3_le
  | H4 => obtain rfl := hn.1 4 rfl; exact hτ fieldOfDefinition_h4_le
  | J34 =>
    obtain rfl := hn.1 3 rfl
    have h7 : (0 : ℝ) < √7 := by positivity
    exact hasRealLattice_of_closure_insert (x := lam) (T := ∅)
      (fun _ hy => star_mem_fieldOfDefinition hy)
      (show -√7 / 2 ≠ 0 from fun h => by linarith) (ringOfDefinition_j34.trans (by simp)) (by simp)
  | J35 => obtain rfl := hn.1 3 rfl; exact hasRealLattice_omega_tau fieldOfDefinition_j35

omit [FiniteDimensional ℂ V] in
/-- The field of definition of the dihedral group `G(m, m, 2)` consists of real numbers. -/
theorem im_eq_zero_of_mem_fieldOfDefinition_dihedral (b : OrthonormalBasis (Fin 2) ℂ V) {m : ℕ}
    (hm : 0 < m) : ∀ y ∈ fieldOfDefinition (ComplexReflectionGroup.monomialGroup b m m),
      y.im = 0 := by
  refine im_eq_zero_of_mem_closure ?_
  rintro _ ⟨⟨g, σ, θ, hθ, hprod, hg⟩, rfl⟩
  show (LinearMap.trace ℂ V (linMap g)).im = 0
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, toMatrix_apply_of_apply_basis b hg]
  rw [Nat.div_self hm, pow_one, Fin.prod_univ_two] at hprod
  have h1 : θ 1 = conj (θ 0) := by
    rw [← Complex.inv_eq_conj (norm_eq_one_of_pow hm (hθ 0))]
    exact eq_inv_of_mul_eq_one_right hprod
  by_cases h0 : σ 0 = 0
  · have h2 : σ 1 = 1 := by
      have : σ 1 ≠ 0 := fun h => by simpa using σ.injective (h.trans h0.symm)
      omega
    rw [ite_eq_left h0, ite_eq_left h2, h1, Complex.add_conj]; exact Complex.ofReal_im _
  · have h2 : σ 1 ≠ 1 := fun h => by
      have h3 : σ 0 = 1 := by omega
      simpa using σ.injective (h3.trans h.symm)
    rw [ite_eq_right h0, ite_eq_right h2]; simp

omit [FiniteDimensional ℂ V] in
theorem hasRealLattice_monomialGroup [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ V) {m p : ℕ} (hm : 0 < m)
    (h : zetaT m ∈ fieldOfDefinition (ComplexReflectionGroup.monomialGroup b m p)) :
    HasRealLattice (fieldOfDefinition (ComplexReflectionGroup.monomialGroup b m p)) := by
  have hF := le_antisymm (fieldOfDefinition_monomialGroup_le b (p := p) hm)
    (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr h))
  by_cases h3 : 3 ≤ m
  · exact hasRealLattice_zetaT h3 hF
  · refine hasRealLattice_of_real fun y hy => im_eq_zero_of_mem_closure ?_ y (hF.le hy)
    rintro _ rfl
    have hz := (zetaT_isPrimitiveRoot hm.ne').pow_eq_one
    have h4 : zetaT m * zetaT m = 1 := by
      obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · rw [pow_one] at hz; rw [hz, one_mul]
      · rw [← pow_two]; exact hz
    rcases mul_self_eq_one_iff.mp h4 with h | h <;> rw [h] <;> simp

/-- **The integers of the field of definition over the real integers.** Let `F` be the field of
definition of an irreducible finite unitary reflection group, and let `𝓞` be the ring of real
algebraic integers in `F`. There is a number `x` which is not real such that the lattice `𝓞 + 𝓞 x`
is stable under multiplication by the algebraic integers in `F`. -/
theorem hasRealLattice_of_isOfClass {c : STClass} (hc : c.Valid) (hG : IsOfClass G c) :
    HasRealLattice (fieldOfDefinition G) := by
  cases c with
  | cyclic m =>
    obtain ⟨b, rfl⟩ := hG
    have hm : 0 < m := hc
    have hz := (zetaT_isPrimitiveRoot hm.ne').pow_eq_one
    refine hasRealLattice_monomialGroup b hm ?_
    have h3 := sum_sub_one_mem_fieldOfDefinition b (t := fun _ => zetaT m)
      (fun _ => norm_zetaT m) (monomial_mem_monomialGroup b (p := 1) _ 1 (fun _ => hz) (by
        rw [Finset.prod_const, Nat.div_one, ← pow_mul, mul_comm, pow_mul, hz, one_pow]))
    rw [Fintype.sum_subsingleton _ 0] at h3
    have h4 := add_mem h3 (one_mem _)
    rwa [sub_add_cancel] at h4
  | monomial m p n =>
    obtain ⟨b, rfl⟩ := hG
    obtain ⟨hm, hpm, hn, h222, -⟩ := hc
    by_cases hnp : n = 2 ∧ p = m
    · obtain ⟨rfl, rfl⟩ := hnp
      exact hasRealLattice_of_real (im_eq_zero_of_mem_fieldOfDefinition_dihedral b (by omega))
    · exact hasRealLattice_monomialGroup b (by omega) (mem_fieldOfDefinition_monomialGroup b
        (by omega) hpm (by simp only [Fintype.card_fin]; omega)
        (zetaT_isPrimitiveRoot (by omega)).pow_eq_one)
  | rankTwo k =>
    have hd : finrank ℂ V = 2 := hG.1
    rw [fieldOfDefinition_eq_of_isOfClass hc hG, hd]
    exact hasRealLattice_rankTwo hc
  | prim t =>
    rw [fieldOfDefinition_eq_of_isOfClass hc hG]
    exact hasRealLattice_prim (fits_of_isOfClass hG)

end Classes

/-! ### The theorem -/

/-- **Complex symplectic reflection groups over the integers of the trace field.** Let `G` be a
symplectically irreducible symplectic reflection group on `V ≠ 0` which is complex. Then `V` has a
basis in which the elements of `G` have their matrix entries in the ring of algebraic integers of
the trace field of `G`. This is the analogue of [LT, Theorem 8.31] for these groups. -/
theorem isDefinedOverIntegers_of_isComplex [Nontrivial V] (hG : IsSymplecticReflectionGroup J G)
    (hirr : IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hcx : IsComplex J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) :
    IsDefinedOverIntegers G (traceField G) := by
  have : Finite G := hG.1
  obtain ⟨c, hc, W, hW, hWc⟩ := exists_isComplexOfClass hG hirr hcx finrank_pos
  exact hW.isDefinedOverIntegers hG.2.1 (restrictGroup_of_lagrangian hG hirr hW.1 hW.2).2.2
    (isDefinedOverRingOfDefinition_of_isOfClass hc hWc) (hasRealLattice_of_isOfClass hc hWc)

end SymplecticReflectionGroup
