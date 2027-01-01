/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.CohenList
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Monomial matrices over a group

The symplectic reflection groups `G(K, H)` and `G(A)` of [Coh80] permute the lines of a frame. As
abstract groups they are groups of monomial matrices whose entries lie in `ℍˣ`. This file contains
the group `MonomialMatrix ι D` of pairs of a permutation of `ι` and a family of elements of `D`, its
subgroups `MonomialMatrix.ofPair K H` and `MonomialMatrix.ofPairs A`, and the isomorphisms

* `SymplecticReflectionGroup.monomialGroupEquiv` from `monomialGroup J e K H` to `ofPair K H`,
* `SymplecticReflectionGroup.pairGroupEquiv` from `pairGroup J e₁ e₂ A` to `ofPairs A`,
* `SymplecticReflectionGroup.quatGroupEquiv` from `quatGroup J u K` to `K`.

The element with permutation `π` and entries `d` stands for the map `e i ↦ d i • e (π i)`. Since
quaternions act from the left on the vectors of the frame and commute with these maps, entries are
multiplied in the reversed order.

## References

* [Coh80] A. M. Cohen, *Finite quaternionic reflection groups*, J. Algebra 64 (1980), 293–324.
-/

@[expose] public section

open scoped Quaternion

/-- A permutation of `ι` together with a family of elements of `D`. -/
@[ext] structure MonomialMatrix (ι D : Type*) where
  /-- The permutation. -/
  perm : Equiv.Perm ι
  /-- The entries. -/
  entry : ι → D

namespace MonomialMatrix

variable {ι D : Type*} [Group D]

/-- The product of the maps `e i ↦ d i • e (π i)`. -/
instance : Mul (MonomialMatrix ι D) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => h.entry i * g.entry (h.perm i)⟩⟩

instance : One (MonomialMatrix ι D) := ⟨⟨1, fun _ => 1⟩⟩

instance : Inv (MonomialMatrix ι D) :=
  ⟨fun g => ⟨g.perm⁻¹, fun i => (g.entry (g.perm⁻¹ i))⁻¹⟩⟩

@[simp] theorem mul_perm (g h : MonomialMatrix ι D) : (g * h).perm = g.perm * h.perm := rfl

@[simp] theorem mul_entry (g h : MonomialMatrix ι D) (i : ι) :
    (g * h).entry i = h.entry i * g.entry (h.perm i) := rfl

@[simp] theorem one_perm : (1 : MonomialMatrix ι D).perm = 1 := rfl

@[simp] theorem one_entry (i : ι) : (1 : MonomialMatrix ι D).entry i = 1 := rfl

@[simp] theorem inv_perm (g : MonomialMatrix ι D) : g⁻¹.perm = g.perm⁻¹ := rfl

@[simp] theorem inv_entry (g : MonomialMatrix ι D) (i : ι) :
    g⁻¹.entry i = (g.entry (g.perm⁻¹ i))⁻¹ := rfl

omit [Group D] in
theorem ext' {g h : MonomialMatrix ι D} (h1 : g.perm = h.perm) (h2 : ∀ i, g.entry i = h.entry i) :
    g = h := MonomialMatrix.ext h1 (funext h2)

instance : Group (MonomialMatrix ι D) :=
  Group.ofLeftAxioms
    (fun a b c => ext' (mul_assoc _ _ _) fun i => by simp [mul_assoc])
    (fun a => ext' (one_mul _) fun i => by simp)
    (fun a => ext' (inv_mul_cancel _) fun i => by simp)

/-- The homomorphism to the permutations. -/
def permHom : MonomialMatrix ι D →* Equiv.Perm ι where
  toFun := perm
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem permHom_apply (g : MonomialMatrix ι D) : permHom g = g.perm := rfl

/-- The diagonal matrix with entries `t`. -/
def diag (t : ι → D) : MonomialMatrix ι D := ⟨1, t⟩

omit [Group D] in
@[simp] theorem diag_perm (t : ι → D) : (diag t).perm = 1 := rfl

omit [Group D] in
@[simp] theorem diag_entry (t : ι → D) (i : ι) : (diag t).entry i = t i := rfl

/-- The permutation matrix of `σ`. -/
def permMat (σ : Equiv.Perm ι) : MonomialMatrix ι D := ⟨σ, fun _ => 1⟩

@[simp] theorem permMat_perm (σ : Equiv.Perm ι) : (permMat σ : MonomialMatrix ι D).perm = σ := rfl

@[simp] theorem permMat_entry (σ : Equiv.Perm ι) (i : ι) :
    (permMat σ : MonomialMatrix ι D).entry i = 1 := rfl

/-- Two monomial matrices commute if and only if their permutations commute and their products have
the same entries. -/
theorem commute_iff {g h : MonomialMatrix ι D} :
    Commute g h ↔ Commute g.perm h.perm ∧
      ∀ i, h.entry i * g.entry (h.perm i) = g.entry i * h.entry (g.perm i) := by
  constructor
  · intro H
    exact ⟨congrArg perm H.eq, fun i => congrFun (congrArg entry H.eq) i⟩
  · rintro ⟨h1, h2⟩
    exact ext' h1 h2

/-- The condition for a monomial matrix to commute with a diagonal matrix. -/
theorem commute_diag_iff {g : MonomialMatrix ι D} {t : ι → D} :
    Commute g (diag t) ↔ ∀ i, t i * g.entry i = g.entry i * t (g.perm i) := by
  rw [commute_iff]
  simp

/-- The conjugate of a diagonal matrix. -/
theorem conj_diag (g : MonomialMatrix ι D) (t : ι → D) :
    g⁻¹ * diag t * g = diag fun i => g.entry i * t (g.perm i) * (g.entry i)⁻¹ := by
  refine ext' (by simp) fun i => ?_
  simp [mul_assoc]

section Subgroups

variable [Fintype ι]

/-- The group of the monomial matrices with entries in `K` whose product lies in `H`, modulo
commutators of `K`: the abstract form of `G(K, H)` [Coh80, Notation 2.8]. -/
def ofPair (K H : Subgroup ℍˣ) : Subgroup (MonomialMatrix ι ℍˣ) where
  carrier := {g | ∃ d : ι → K, (∀ i, g.entry i = d i) ∧
    (∏ i, Group.Abelianization.of (d i)) ∈ SymplecticReflectionGroup.abelImage K H}
  one_mem' := ⟨fun _ => 1, fun _ => rfl, by simp [one_mem]⟩
  mul_mem' := by
    rintro g h ⟨d, hd, hd'⟩ ⟨c, hc, hc'⟩
    refine ⟨fun i => c i * d (h.perm i), fun i => by simp [hd, hc], ?_⟩
    simp only [map_mul, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp h.perm (fun i => Group.Abelianization.of (d i))]
    exact mul_mem hc' hd'
  inv_mem' := by
    rintro g ⟨d, hd, hd'⟩
    refine ⟨fun i => (d (g.perm⁻¹ i))⁻¹, fun i => by simp [hd], ?_⟩
    simp only [map_inv, Finset.prod_inv_distrib]
    rw [Equiv.prod_comp g.perm⁻¹ (fun i => Group.Abelianization.of (d i))]
    exact inv_mem hd'

theorem mem_ofPair {K H : Subgroup ℍˣ} {g : MonomialMatrix ι ℍˣ} :
    g ∈ ofPair K H ↔ ∃ d : ι → K, (∀ i, g.entry i = d i) ∧
      (∏ i, Group.Abelianization.of (d i)) ∈ SymplecticReflectionGroup.abelImage K H := Iff.rfl

end Subgroups

/-- The group of the monomial matrices of size two with entries `(x, y) ∈ A`, the abstract form of
`G(A)`. -/
def ofPairs (A : Subgroup (ℍˣ × ℍˣ)) (hA : ∀ p ∈ A, p.swap ∈ A) :
    Subgroup (MonomialMatrix (Fin 2) ℍˣ) where
  carrier := {g | (g.entry 0, g.entry 1) ∈ A}
  one_mem' := A.one_mem
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, mul_entry] at hg hh ⊢
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0))
      h.perm with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · exact A.mul_mem hh hg
    · exact A.mul_mem hh (hA _ hg)
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq, inv_entry] at hg ⊢
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0))
      g.perm⁻¹ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · exact A.inv_mem hg
    · exact A.inv_mem (hA _ hg)

theorem mem_ofPairs {A : Subgroup (ℍˣ × ℍˣ)} {hA : ∀ p ∈ A, p.swap ∈ A}
    {g : MonomialMatrix (Fin 2) ℍˣ} : g ∈ ofPairs A hA ↔ (g.entry 0, g.entry 1) ∈ A := Iff.rfl

end MonomialMatrix

namespace SymplecticReflectionGroup

open Module UnitaryGroup QuaternionicStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {ι : Type*} [Fintype ι]

section Equiv

variable {e : ι → V} (he : J.IsFrame e) {G : Subgroup (V ≃ₗᵢ[ℂ] V)}
  {S : Subgroup (MonomialMatrix ι ℍˣ)}

include he in
omit [Fintype ι] in
/-- A monomial matrix is determined by the images of the frame vectors. -/
theorem monomialMatrix_eq_of_apply {g h : MonomialMatrix ι ℍˣ}
    (H : ∀ i, J.qsmul (g.entry i : ℍ) (e (g.perm i)) = J.qsmul (h.entry i : ℍ) (e (h.perm i))) :
    g = h := by
  classical
  have hp : ∀ i, g.perm i = h.perm i := fun i => by
    by_contra hne
    have := congrArg (J.frameCoeff e (g.perm i)) (H i)
    rw [he.coeff_qsmul, he.coeff_qsmul, ite_eq_left rfl, ite_eq_right hne] at this
    exact (g.entry i).ne_zero this
  refine MonomialMatrix.ext' (Equiv.ext hp) fun i => Units.ext ?_
  have := H i
  rw [hp i] at this
  exact he.qsmul_left_injective _ this

/-- A group of transformations permuting the lines of a frame is isomorphic to its group of
monomial matrices. -/
noncomputable def monomialEquiv (hS : ∀ s ∈ S, ∀ i, ‖(s.entry i : ℍ)‖ = 1)
    (hG : ∀ g, g ∈ G ↔ (∀ x, J (g x) = g (J x)) ∧
      ∃ s ∈ S, ∀ i, g (e i) = J.qsmul (s.entry i : ℍ) (e (s.perm i))) : S ≃* G := by
  have hf := fun s : S => he.qsmul_perm s.1.perm (d := fun i => (s.1.entry i : ℍ)) (hS s.1 s.2)
  refine MulEquiv.ofBijective (
    { toFun := fun s => ⟨he.map (hf s), (hG _).mpr ⟨he.map_comm (hf s), s.1, s.2,
        he.map_apply (hf s)⟩⟩
      map_one' := Subtype.ext (LinearIsometryEquiv.ext fun v =>
        he.ext_of_comm (he.map_comm _) (fun _ => rfl) (fun i => by
          rw [he.map_apply]; simp) v)
      map_mul' := fun s t => Subtype.ext (LinearIsometryEquiv.ext fun v =>
        he.ext_of_comm (he.map_comm _) (fun x => by
            change J (he.map (hf s) (he.map (hf t) x)) = he.map (hf s) (he.map (hf t) (J x))
            rw [he.map_comm, he.map_comm]) (fun i => by
          change _ = he.map (hf s) (he.map (hf t) (e i))
          rw [he.map_apply, he.map_apply, J.map_qsmul _ (he.map_comm (hf s)), he.map_apply,
            ← J.mul_qsmul]
          rfl) v) } : S →* G) ⟨fun s t hst => ?_, fun g => ?_⟩
  · refine Subtype.ext (monomialMatrix_eq_of_apply he fun i => ?_)
    have := congrArg (fun g : G => (g : V ≃ₗᵢ[ℂ] V) (e i)) hst
    simpa [he.map_apply] using this
  · obtain ⟨hgJ, s, hs, hgs⟩ := (hG g).mp g.2
    refine ⟨⟨s, hs⟩, Subtype.ext (LinearIsometryEquiv.ext fun v =>
      he.ext_of_comm (he.map_comm _) hgJ (fun i => ?_) v)⟩
    rw [he.map_apply, hgs]

/-- `G(K, H)` as a group of monomial matrices. -/
noncomputable def monomialGroupEquiv (K H : Subgroup ℍˣ) [Finite K] :
    MonomialMatrix.ofPair (ι := ι) K H ≃* monomialGroup J e K H :=
  monomialEquiv (S := MonomialMatrix.ofPair (ι := ι) K H) he (by
      rintro s ⟨d, hd, -⟩ i
      rw [hd]; exact norm_eq_one_of_finite (d i).2)
    (fun g => by
      constructor
      · rintro ⟨hgJ, π, d, hd, hg⟩
        exact ⟨hgJ, ⟨π, fun i => d i⟩, ⟨d, fun _ => rfl, hd⟩, hg⟩
      · rintro ⟨hgJ, s, ⟨d, hd, hd'⟩, hg⟩
        exact ⟨hgJ, s.perm, d, hd', fun i => by rw [hg, hd]⟩)

end Equiv

/-- `G(A)` as a group of monomial matrices. -/
noncomputable def pairGroupEquiv {e₁ e₂ : V} (he : J.IsFrame ![e₁, e₂]) (A : Subgroup (ℍˣ × ℍˣ))
    (hA : ∀ p ∈ A, p.swap ∈ A) (hn : ∀ p ∈ A, ‖(p.1 : ℍ)‖ = 1) :
    MonomialMatrix.ofPairs A hA ≃* pairGroup J e₁ e₂ A hA :=
  monomialEquiv he (fun s hs i => by
      fin_cases i
      · exact hn _ hs
      · exact hn _ (hA _ hs))
    (fun g => by
      constructor
      · rintro ⟨hgJ, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨hgJ, ⟨1, ![p.1, p.2]⟩, hp, fun i => ?_⟩
          fin_cases i
          · simpa using h1
          · simpa using h2
        · refine ⟨hgJ, ⟨Equiv.swap 0 1, ![p.2, p.1]⟩, hA _ hp, fun i => ?_⟩
          fin_cases i
          · simpa using h1
          · simpa using h2
      · rintro ⟨hgJ, s, hs, hg⟩
        have h0 := hg 0
        have h1 := hg 1
        rcases (by decide : ∀ σ : Equiv.Perm (Fin 2),
          (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) s.perm with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · rw [hs0] at h0; rw [hs1] at h1
          exact ⟨hgJ, _, hs, Or.inl ⟨by simpa using h0, by simpa using h1⟩⟩
        · rw [hs0] at h0; rw [hs1] at h1
          exact ⟨hgJ, _, hA _ hs, Or.inr ⟨by simpa using h0, by simpa using h1⟩⟩)

section RankOne

variable [FiniteDimensional ℂ V] (hV : finrank ℂ V = 2) {u : V} (hu : ‖u‖ = 1)
  (K : Subgroup ℍˣ) [Finite K]

/-- The element of `quatGroup J u K` given by the inverse of `k ∈ K`. -/
noncomputable def quatElem (k : K) : quatGroup J u K :=
  ⟨rmul J hV hu ((k⁻¹ : K) : ℍˣ) (norm_eq_one_of_finite (k⁻¹).2),
    (mem_iff_rmul_mem hV hu (norm_eq_one_of_finite (k⁻¹).2)).mp (k⁻¹).2⟩

theorem quatElem_apply (k : K) :
    (quatElem (J := J) hV hu K k : V ≃ₗᵢ[ℂ] V) u = J.qsmul ((k⁻¹ : K) : ℍˣ) u :=
  rmul_apply_self hV hu _ (norm_eq_one_of_finite (k⁻¹).2)

/-- The map `quatElem` is multiplicative. -/
theorem quatElem_mul (p q : K) : quatElem (J := J) hV hu K (p * q) =
    quatElem hV hu K p * quatElem hV hu K q := by
  refine Subtype.ext (eq_of_apply_eq hV hu (quatGroup_comm K _ (Subtype.prop _))
    (quatGroup_comm K _ (Subtype.prop _)) ?_)
  rw [quatElem_apply, Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    quatElem_apply, J.map_qsmul _ (quatGroup_comm K _ (Subtype.prop _)), quatElem_apply,
    ← J.mul_qsmul, mul_inv_rev, Subgroup.coe_mul, Units.val_mul]

/-- The map `quatElem` is a bijection from `K` onto `quatGroup J u K`. -/
theorem bijective_quatElem : Function.Bijective (quatElem (J := J) hV hu K) :=
  (bijective_rmul hV hu K).comp (Equiv.inv K).bijective

/-- In rank one, `quatGroup J u K` is isomorphic to `K`. -/
noncomputable def quatGroupEquiv : K ≃* quatGroup J u K :=
  MulEquiv.ofBijective (MonoidHom.mk' (quatElem hV hu K) (quatElem_mul hV hu K))
    (bijective_quatElem hV hu K)

end RankOne

end SymplecticReflectionGroup
