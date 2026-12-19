/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.IntegralRoots

/-!
# Groups from integral roots with a Galois conjugate

The criterion of `SymplecticReflectionGroup.isSymplecticReflectionGroup_of_integral` needs a
discrete subring of `ℍ`. Coordinates in `ℚ(√5)` lead to subrings that are dense in `ℍ`. They become
discrete together with their Galois conjugates. We therefore work with a subring `O` of `ℍ × ℍ`,
thought of as pairs of an element and its conjugate, such that only finitely many `(x, x') ∈ O`
have `|x|² ≤ 4` and `|x'|² ≤ 4`. The roots come in pairs `(b, b')` as well, with
`(2 ⟨c, a⟩, 2 ⟨c', a'⟩) ∈ O` for all pairs `(a, a')`, `(c, c')` of a set `B`. Then the vectors `y`
of norm one that have a partner `y'` of norm one with `(2 ⟨b, y⟩, 2 ⟨b', y'⟩) ∈ O` for all
`(b, b') ∈ B` form a finite set that the reflections in the first components of `B` map into itself
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_of_pair`).

Used for the existence of the group of the system `R`
(`SymplecticReflectionGroup.isSymplecticReflectionGroup_rSet`) in the converse part of
`SymplecticReflectionGroup.classification_high`. The arguments are our own.
-/

@[expose] public section

open Module Quaternion QuaternionicStructure

namespace SymplecticReflectionGroup

variable {k : ℕ}

/-- The pair of doubled inner products of two pairs of coordinate vectors. -/
noncomputable def pcinner (c a : (Fin k → ℍ) × (Fin k → ℍ)) : ℍ × ℍ :=
  (2 * cinner c.1 a.1, 2 * cinner c.2 a.2)

/-- The vectors of norm one with a partner of norm one whose pair of doubled inner products with
every pair in `B` lies in `O`. -/
def pairUnits (O : Subring (ℍ × ℍ)) (B : Set ((Fin k → ℍ) × (Fin k → ℍ))) : Set (Fin k → ℍ) :=
  {y | ∃ y', ∑ i, normSq (y i) = 1 ∧ ∑ i, normSq (y' i) = 1 ∧ ∀ b ∈ B, pcinner b (y, y') ∈ O}

variable {O : Subring (ℍ × ℍ)} {B : Set ((Fin k → ℍ) × (Fin k → ℍ))}

theorem normSq_two_mul_le {y : Fin k → ℍ} (hy : ∑ i, normSq (y i) = 1) (i : Fin k) :
    normSq (2 * y i) ≤ 4 := by
  have hle : normSq (y i) ≤ 1 := le_of_le_of_eq (Finset.single_le_sum
    (f := fun i => normSq (y i)) (fun i _ => normSq_nonneg) (Finset.mem_univ i)) hy
  have h4 : normSq (2 : ℍ) = 4 := by rw [two_eq_coe, normSq_coe]; norm_num
  rw [map_mul, h4]; linarith

theorem finite_pairUnits (hO : {x : ℍ × ℍ | x ∈ O ∧ normSq x.1 ≤ 4 ∧ normSq x.2 ≤ 4}.Finite)
    (hB : ∀ i, (cbasis i, cbasis i) ∈ B) : (pairUnits O B).Finite := by
  have hpi := Set.Finite.pi (t := fun _ : Fin k => Prod.fst ''
    {x : ℍ × ℍ | x ∈ O ∧ normSq x.1 ≤ 4 ∧ normSq x.2 ≤ 4}) fun _ => hO.image _
  refine (hpi.preimage (f := fun y i => 2 * y i) ?_).subset ?_
  · intro y _ z _ h
    funext i
    have := congrFun h i
    have h2 : (2 : ℍ) ≠ 0 := by
      rw [two_eq_coe]; exact fun h => absurd (Quaternion.coe_injective h) (by norm_num)
    exact mul_left_cancel₀ h2 this
  · rintro y ⟨y', hy, hy', hyB⟩
    refine fun i _ => ⟨(2 * y i, 2 * y' i), ⟨?_, normSq_two_mul_le hy i,
      normSq_two_mul_le hy' i⟩, rfl⟩
    have := hyB _ (hB i)
    simpa only [pcinner, cinner_cbasis] using this

theorem pcinner_crefl (a c : (Fin k → ℍ) × (Fin k → ℍ)) (y y' : Fin k → ℍ) :
    pcinner c (crefl a.1 y, crefl a.2 y') =
      pcinner c (y, y') - pcinner a (y, y') * pcinner c a := by
  simp only [pcinner, two_cinner_crefl, Prod.mk_sub_mk, Prod.mk_mul_mk]

theorem crefl_mem_pairUnits (hBO : ∀ a ∈ B, ∀ c ∈ B, pcinner c a ∈ O) {a}
    (haB : a ∈ B) (ha : ∑ i, normSq (a.1 i) = 1) (ha' : ∑ i, normSq (a.2 i) = 1) {y : Fin k → ℍ}
    (hy : y ∈ pairUnits O B) : crefl a.1 y ∈ pairUnits O B := by
  obtain ⟨y', hy1, hy1', hyB⟩ := hy
  refine ⟨crefl a.2 y', by rw [sum_normSq_crefl ha]; exact hy1,
    by rw [sum_normSq_crefl ha']; exact hy1', fun c hc => ?_⟩
  rw [pcinner_crefl]
  exact O.sub_mem (hyB c hc) (O.mul_mem (hyB a haB) (hBO a haB c hc))

section Group

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {f : Fin k → V} [FiniteDimensional ℂ V]

/-- **Groups from integral roots with a Galois conjugate.** Let `O` be a subring of `ℍ × ℍ` with
only finitely many elements `(x, x')` with `|x|² ≤ 4` and `|x'|² ≤ 4`, and let `(p, p') ∈ O` be a
pair of units with `p ∉ ℂ`. Let `B` be a set of pairs of unit vectors containing the pairs
`(eᵢ, eᵢ)`, with `(2 ⟨c, a⟩, 2 ⟨c', a'⟩) ∈ O` for all `(a, a'), (c, c') ∈ B`. Let `X` be a set of
vectors obtained from the first components of `B` by unit multiples and reflections, and `f` an
orthonormal frame spanning `V`. Then the reflections in the vectors with coordinates in `X` generate
a symplectic reflection group, and these vectors are roots of reflections of order two in it. -/
theorem isSymplecticReflectionGroup_of_pair
    (hf : ∀ i j, J.qinner (f i) (f j) = if i = j then 1 else 0) (hspan : ∀ v, fproj J f v = v)
    (hO : {x : ℍ × ℍ | x ∈ O ∧ normSq x.1 ≤ 4 ∧ normSq x.2 ≤ 4}.Finite) {p : ℍ × ℍ}
    (hpO : p ∈ O) (hp : QuaternionicStructure.snd p.1 ≠ 0) (hp1 : normSq p.1 = 1)
    (hp2 : normSq p.2 = 1) (hB : ∀ i, (cbasis i, cbasis i) ∈ B)
    (hBnorm : ∀ b ∈ B, ∑ i, normSq (b.1 i) = 1 ∧ ∑ i, normSq (b.2 i) = 1)
    (hBO : ∀ a ∈ B, ∀ c ∈ B, pcinner c a ∈ O) {X : Set (Fin k → ℍ)}
    (hX : ∀ w ∈ X, ReflGen (Prod.fst '' B) w) :
    IsSymplecticReflectionGroup J (reflClosure J (fcomb J f '' X)) ∧
      fcomb J f '' X ⊆ roots2 J (reflClosure J (fcomb J f '' X)) := by
  have hbasis : ∀ i, cbasis i ∈ pairUnits O B := fun i =>
    ⟨cbasis i, (hBnorm _ (hB i)).1, (hBnorm _ (hB i)).2, fun c hc => hBO _ (hB i) c hc⟩
  have hmul : ∀ (q : ℍ) (i : Fin k), normSq q = 1 →
      ∑ j, normSq (q * cbasis i j) = 1 := fun q i hq => by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hBnorm _ (hB i)).1
    rw [map_mul, hq, one_mul]
  have hinner : ∀ (q : ℍ) (c : Fin k → ℍ) (i : Fin k),
      2 * cinner c (fun j => q * cbasis i j) = q * (2 * cinner c (cbasis i)) := fun q c i => by
    rw [show cinner c (fun j => q * cbasis i j) = q * cinner c (cbasis i) by
        simp only [cinner, Finset.mul_sum, mul_assoc], ← mul_assoc,
      (Commute.ofNat_right q 2).eq.symm, mul_assoc]
  refine isSymplecticReflectionGroup_of_reflGen hf hspan (finite_pairUnits hO hB) hp hbasis
    (fun i => ⟨fun j => p.2 * cbasis i j, hmul _ i hp1, hmul _ i hp2, fun c hc => ?_⟩) ?_ hX
  · have : pcinner c ((fun j => p.1 * cbasis i j), fun j => p.2 * cbasis i j) =
        p * pcinner c (cbasis i, cbasis i) := by
      simp only [pcinner, hinner]; rfl
    rw [this]
    exact O.mul_mem hpO (hBO _ (hB i) c hc)
  · rintro _ ⟨a, haB, rfl⟩
    exact ⟨(hBnorm a haB).1, fun _ hy =>
      crefl_mem_pairUnits hBO haB (hBnorm a haB).1 (hBnorm a haB).2 hy⟩

end Group

end SymplecticReflectionGroup
