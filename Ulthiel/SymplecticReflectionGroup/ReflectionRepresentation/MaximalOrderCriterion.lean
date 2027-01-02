/-
Copyright (c) 2027 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-6).
-/
module

public import Ulthiel.RingTheory.MaximalOrder
public import Ulthiel.SymplecticReflectionGroup.ReflectionRepresentation.CohenEQuaternionAlgebra
public import Mathlib.RepresentationTheory.Character
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A criterion for the realization over a maximal order

Let `G` be a finite group of unitary transformations of `V` which commute with the quaternionic
structure `J` and act irreducibly, and let `K` be its trace field. Suppose that the algebra spanned
by `G` over `K` is the algebra of `n × n` matrices over a quaternion algebra `D = (α, β)`. We ask
whether the matrices of `G` can be chosen with entries in a maximal order `M` of `D`
(`SymplecticReflectionGroup.IsDefinedOverMaximalOrder`). Here `D` is regarded as an algebra over
`ℚ`, and orders are finitely generated over `ℤ`. A maximal order contains the ring of integers `𝓞`
of `K` (`Subring.IsMaximalOrder.mem_of_isIntegral`).

The criterion `isDefinedOverMaximalOrder_of_entries` says that it suffices to find a basis of `V`
over `ℍ` in which generators of `G` have their entries in `R 𝓞`, where `R` is a subring of `D ⊂ ℍ`
which is a finitely generated `ℤ`-module. For then `R 𝓞` is contained in a maximal order.

Orders and maximal orders are defined in `Ulthiel/RingTheory/MaximalOrder.lean`.
-/

@[expose] public section

open Module End UnitaryGroup Quaternion DefiniteQuaternionAlgebra
open QuaternionicStructure hiding map_add map_smul map_zero map_neg inner_map_map
open scoped InnerProductSpace ComplexConjugate

namespace SymplecticReflectionGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
  {G : Subgroup (V ≃ₗᵢ[ℂ] V)} {K : Subfield ℂ} {α β : K} {u v : ℍ} {n : ℕ}

/-- The matrix of `g` in the basis `b` of `V` over `ℍ` has its entries in `R`. -/
def HasEntriesIn (J : QuaternionicStructure V) (b : Fin n → V) (R : Subring ℍ)
    (g : V ≃ₗᵢ[ℂ] V) : Prop :=
  ∀ j, ∃ c : Fin n → ℍ, (∀ k, c k ∈ R) ∧ g (b j) = ∑ k, J.qsmul (c k) (b k)

/-- The identity has its entries in every subring. -/
theorem HasEntriesIn.one {b : Fin n → V} {R : Subring ℍ} : HasEntriesIn J b R 1 := fun j =>
  ⟨fun k => if k = j then 1 else 0, fun k => by
    dsimp only; split_ifs; exacts [one_mem _, zero_mem _], by
    let _ := J.toModule
    have hsm : ∀ (q : ℍ) (x : V), J.qsmul q x = q • x := fun q x => rfl
    simp [hsm, ite_smul]⟩

/-- If `g` and `g'` have their entries in `R`, so has `g g'`. -/
theorem HasEntriesIn.mul {b : Fin n → V} {R : Subring ℍ} {g g' : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) (hg : HasEntriesIn J b R g) (hg' : HasEntriesIn J b R g') :
    HasEntriesIn J b R (g * g') := fun j => by
  let _ := J.toModule
  have hsm : ∀ (q : ℍ) (x : V), J.qsmul q x = q • x := fun q x => rfl
  obtain ⟨c', hc', h'⟩ := hg' j
  choose c hc h using hg
  refine ⟨fun l => ∑ k, c' k * c k l, fun l => sum_mem fun k _ => mul_mem (hc' k) (hc k l), ?_⟩
  change g (g' (b j)) = _
  rw [h', map_sum]
  have h1 : ∀ k, g (J.qsmul (c' k) (b k)) = ∑ l, J.qsmul (c' k * c k l) (b l) := fun k => by
    rw [J.map_qsmul g hgJ, h]
    simp only [hsm, Finset.smul_sum, mul_smul]
  simp only [h1]
  simp only [hsm, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- If the elements of a subset of a finite group have their entries in `R`, so have the elements of
the subgroup it generates. -/
theorem HasEntriesIn.of_mem_closure [Finite G] (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x))
    {b : Fin n → V} {R : Subring ℍ} {S : Set (V ≃ₗᵢ[ℂ] V)} (hSG : S ⊆ G)
    (hS : ∀ g ∈ S, HasEntriesIn J b R g) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ Subgroup.closure S) :
    HasEntriesIn J b R g := by
  have hcl : Subgroup.closure S ≤ G := (Subgroup.closure_le G).mpr hSG
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact .one
  | mul x y hx hy h2 h3 => exact h2.mul (hGJ x (hcl hx)) h3
  | inv x hx h2 =>
    have h3 : ∀ k : ℕ, HasEntriesIn J b R (x ^ k) := fun k => by
      induction k with
      | zero => exact .one
      | succ k ih => rw [pow_succ]; exact ih.mul (hGJ _ (pow_mem (hcl hx) k)) h2
    have h4 : x⁻¹ = x ^ (Nat.card G - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hcl hx⟩ : G)))
    rw [h4]; exact h3 _

/-- A monomial matrix has its entries in `R` if its nonzero entries lie in `R`. -/
theorem hasEntriesIn_of_forall_exists {b : Fin n → V} {R : Subring ℍ} {g : V ≃ₗᵢ[ℂ] V}
    (h : ∀ j, ∃ k, ∃ q ∈ R, g (b j) = J.qsmul q (b k)) : HasEntriesIn J b R g := fun j => by
  let _ := J.toModule
  have hsm : ∀ (q : ℍ) (x : V), J.qsmul q x = q • x := fun q x => rfl
  obtain ⟨k, q, hq, hg⟩ := h j
  refine ⟨fun l => if l = k then q else 0, fun l => by
    dsimp only; split_ifs; exacts [hq, zero_mem _], ?_⟩
  rw [hg]
  simp [hsm, ite_smul]

/-- Two `2 × 2` matrices are equal if their entries are equal. -/
theorem fin_two_congr {a b c d a' b' c' d' : ℍ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

/-- If `g` has the matrix `M` in the basis `e`, and `B M = C B`, then `g` has the matrix `C` in the
basis with the coordinates `B`. So it has its entries in `R` if `C` has. -/
theorem hasEntriesIn_of_mul_eq {e : Fin n → V} {R : Subring ℍ} {g : V ≃ₗᵢ[ℂ] V}
    (hgJ : ∀ x, J (g x) = g (J x)) {B C M : Matrix (Fin n) (Fin n) ℍ}
    (hM : ∀ l, g (e l) = ∑ k, J.qsmul (M l k) (e k)) (hC : ∀ i j, C i j ∈ R) (h : B * M = C * B) :
    HasEntriesIn J (fun i => ∑ k, J.qsmul (B i k) (e k)) R g := fun j => by
  let _ := J.toModule
  have hsm : ∀ (q : ℍ) (x : V), J.qsmul q x = q • x := fun q x => rfl
  refine ⟨C j, hC j, ?_⟩
  have h1 : ∀ N N' : Matrix (Fin n) (Fin n) ℍ, ∑ k, (N j k • ∑ l, N' k l • e l) =
      ∑ l, (N * N') j l • e l := fun N N' => by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  simp only [hsm] at hM
  rw [map_sum]
  simp only [J.map_qsmul g hgJ]
  simp only [hsm, hM, h1, h]

/-- If the vectors `e` span `V` over `ℍ` and the matrix `B` is invertible, the vectors with the
coordinates `B` span `V`. -/
theorem exists_eq_sum_of_mul_eq_one {e : Fin n → V}
    (he : ∀ x, ∃ c : Fin n → ℍ, x = ∑ i, J.qsmul (c i) (e i)) {B B' : Matrix (Fin n) (Fin n) ℍ}
    (hB : B' * B = 1) (x : V) :
    ∃ c : Fin n → ℍ, x = ∑ i, J.qsmul (c i) (∑ k, J.qsmul (B i k) (e k)) := by
  let _ := J.toModule
  have hsm : ∀ (q : ℍ) (x : V), J.qsmul q x = q • x := fun q x => rfl
  obtain ⟨c, hc⟩ := he x
  refine ⟨fun i => ∑ j, c j * B' j i, ?_⟩
  simp only [hsm] at hc ⊢
  have h1 : ∀ k, ∑ i, (∑ j, c j * B' j i) * B i k = c k := fun k => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ j, ∑ i, c j * B' j i * B i k = c j * (1 : Matrix (Fin n) (Fin n) ℍ) j k :=
      fun j => by rw [← hB, Matrix.mul_apply, Finset.mul_sum]; simp only [mul_assoc]
    simp only [h2, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h1]
  exact hc

/-- The trace field of a finite group is a number field. -/
theorem finiteDimensional_traceField [FiniteDimensional ℂ V] [Finite G] :
    FiniteDimensional ℚ (traceField G) := by
  let s : Set ℂ := Set.range fun g : G => LinearMap.trace ℂ V (linMap (g : V ≃ₗᵢ[ℂ] V))
  have hint : ∀ x ∈ s, IsIntegral ℚ x := by
    rintro _ ⟨g, rfl⟩
    exact (Representation.isIntegral_character
      (linMapHom.comp G.subtype : Representation ℂ G V) g).tower_top
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ s) :=
    IntermediateField.finiteDimensional_adjoin hint
  have h2 : traceField G ≤ (IntermediateField.adjoin ℚ s).toSubfield :=
    Subfield.closure_le.mpr (by
      rintro _ ⟨g, hg, rfl⟩
      exact IntermediateField.subset_adjoin ℚ s ⟨⟨g, hg⟩, rfl⟩)
  let f : traceField G →+* IntermediateField.adjoin ℚ s := Subfield.inclusion h2
  exact Module.Finite.of_injective (f.toAddMonoidHom.toRatLinearMap) f.injective

/-- The group `G` is realized over a maximal order: there are a maximal order `M` in the quaternion
algebra `(α, β)` over `K` and an isomorphism of `K`-algebras between the algebra spanned by `G` and
the algebra of `n × n` matrices over `(α, β)` which maps the elements of `G` to matrices with
entries in `M`. Here `(α, β)` is regarded as an algebra over `ℚ`. -/
def IsDefinedOverMaximalOrder (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (n : ℕ) (K : Subfield ℂ) (α β : K) :
    Prop :=
  ∃ (M : Subring ℍ[K,α,β]) (φ : spanAlg K G ≃ₐ[K] Matrix (Fin n) (Fin n) ℍ[K,α,β]),
    M.IsMaximalOrder ∧ ∀ (g : V ≃ₗᵢ[ℂ] V) (hg : g ∈ G) (i j : Fin n),
      φ ⟨linMap g, linMap_mem_spanAlg hg⟩ i j ∈ M

/-- The homomorphism from the quaternion algebra `(α, β)` over `K` to `ℍ` is injective. -/
theorem IsQuatPair.injective_hom (h : IsQuatPair α β u v) (hK : ∀ x ∈ K, x.im = 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) : Function.Injective (h.hom hK) := by
  have := QuaternionAlgebra.isSimpleRing (two_ne_zero' K) hα hβ
  exact (h.hom hK).injective

/-- The algebraic integers in `K ∩ ℝ` as quaternions. -/
def integersIn (K : Subfield ℂ) : Set ℍ := {q | ∃ r : ℝ, r ∈ realField K ∧ IsIntegral ℤ r ∧ q = r}

/-- **Criterion for the realization over a maximal order.** Suppose that the quaternion algebra
`(α, β)` over the trace field `K` is realized in `ℍ`, and let `R` be a subring of it which is a
finitely generated `ℤ`-module. If generators of `G` have, in some basis of `V` over `ℍ`, their
entries in the ring generated by `R` and the algebraic integers of `K`, then `G` is realized over a
maximal order. -/
theorem isDefinedOverMaximalOrder_of_entries [FiniteDimensional ℂ V] [Nontrivial V] [Finite G]
    (hGJ : ∀ g ∈ G, ∀ x, J (g x) = g (J x)) (hirr : IsIrreducible (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))))
    (hn : finrank ℂ V = 2 * n) (hK : ∀ x ∈ K, x.im = 0) (htr : traceField G = K)
    (h : IsQuatPair α β u v) (hα : α ≠ 0) (hβ : β ≠ 0) {b : Fin n → V}
    (hb : ∀ x, ∃ c : Fin n → ℍ, x = ∑ i, J.qsmul (c i) (b i)) {S : Set (V ≃ₗᵢ[ℂ] V)}
    (hS : G ≤ Subgroup.closure S) (hSG : S ⊆ G) {R : Subring ℍ} (hR : R.toIntSubmodule.FG)
    (hRK : R ≤ h.ring hK)
    (hent : ∀ g ∈ S, HasEntriesIn J b (Subring.closure (R ∪ integersIn K)) g) :
    IsDefinedOverMaximalOrder G n K α β := by
  have hfK : FiniteDimensional ℚ K := htr ▸ finiteDimensional_traceField
  have hinj := h.injective_hom hK hα hβ
  have hfin : FiniteDimensional ℚ ℍ[K,α,β] := Module.Finite.trans K _
  have : NoZeroDivisors ℍ[K,α,β] := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  obtain ⟨-, φ, hφ⟩ := exists_algEquiv_spanAlg hGJ hirr hn hK h hα hβ hb hS hSG fun g hg j =>
    let ⟨c, hc, hgc⟩ := hent g hg j
    ⟨c, fun k => Subring.closure_le.mpr (Set.union_subset hRK fun q hq => by
      obtain ⟨r, hr, -, rfl⟩ := hq; exact h.ofReal_mem hK hr) (hc k), hgc⟩
  let T : Subring ℍ[K,α,β] :=
    { carrier := {m | star (h.hom hK m) ∈ R}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change star (h.hom hK (x * y)) ∈ R
        rw [map_mul, star_mul]; exact R.mul_mem hy hx
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change star (h.hom hK (x + y)) ∈ R
        rw [map_add, star_add]; exact R.add_mem hx hy
      neg_mem' := fun {x} hx => by
        change star (h.hom hK (-x)) ∈ R
        rw [map_neg, star_neg]; exact R.neg_mem hx }
  have hT : T.toIntSubmodule.FG := by
    have hNoeth : IsNoetherian ℤ R.toIntSubmodule := isNoetherian_of_fg_of_noetherian _ hR
    let ψ : T.toIntSubmodule →+ R.toIntSubmodule :=
      { toFun := fun m => ⟨star (h.hom hK m), m.2⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    have hψ : Function.Injective ψ.toIntLinearMap := fun x y hxy =>
      Subtype.ext (hinj (star_injective (congrArg Subtype.val hxy)))
    have := isNoetherian_of_injective _ hψ
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨M, hM, hTM⟩ := Subring.exists_isMaximalOrder_of_fg hT
  refine ⟨M, φ, hM, fun g hg i j => ?_⟩
  -- The elements `x` of `ℍ` such that `x*` lies in `M`.
  let R' : Subring ℍ :=
    { carrier := {q | ∃ m ∈ M, star (h.hom hK m) = q}
      one_mem' := ⟨1, M.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
        exact ⟨m' * m, M.mul_mem hm' hm, by rw [map_mul, star_mul]⟩
      zero_mem' := ⟨0, M.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
        exact ⟨m + m', M.add_mem hm hm', by rw [map_add, star_add]⟩
      neg_mem' := by
        rintro _ ⟨m, hm, rfl⟩
        exact ⟨-m, M.neg_mem hm, by rw [map_neg, star_neg]⟩ }
  have hle : Subring.closure (R ∪ integersIn K) ≤ R' := by
    refine Subring.closure_le.mpr (Set.union_subset (fun q hq => ?_) ?_)
    · obtain ⟨m, hm⟩ := h.star_mem hK (hRK hq)
      have hm' : star (h.hom hK m) = q := by rw [hm, star_star]
      exact ⟨m, hTM (show star (h.hom hK m) ∈ R from hm' ▸ hq), hm'⟩
    · rintro _ ⟨r, hr, hri, rfl⟩
      refine ⟨algebraMap K _ ⟨r, hr⟩, hM.mem_of_isIntegral ?_ fun x => Algebra.commutes _ x, ?_⟩
      · refine IsIntegral.map_of_comp_eq (RingHom.id ℤ) (algebraMap K ℍ[K,α,β])
          (RingHom.ext_int _ _) ?_
        exact (isIntegral_algHom_iff (K.subtype.toIntAlgHom) K.subtype.injective).mp
          (hri.map (Complex.ofRealHom.toIntAlgHom))
      · rw [h.hom_algebraMap]; exact Quaternion.star_coe _
  let _ := J.toModule
  obtain ⟨B, hB⟩ := exists_basis_of_span hn hb
  obtain ⟨c, hc, hgc⟩ := HasEntriesIn.of_mem_closure hGJ hSG hent (hS hg) j
  have h1 := hφ g hg j
  rw [hgc] at h1
  have h2 : ∀ d : Fin n → ℍ, B.repr (∑ k, J.qsmul (d k) (b k)) i = d i := fun d => by
    simp only [← hB, show ∀ (q : ℍ) (x : V), J.qsmul q x = q • x from fun q x => rfl]
    rw [B.repr_sum_self]
  have h3 := congrArg (fun x => B.repr x i) h1
  simp only [h2] at h3
  obtain ⟨m, hm, hmc⟩ := hle (hc i)
  rw [h3] at hmc
  rwa [hinj (star_injective hmc)] at hm

/-- The ring generated by a finite group of quaternions is a finitely generated `ℤ`-module. -/
theorem fg_closure_units (A : Subgroup ℍˣ) [Finite A] :
    (Subring.closure ((fun x : ℍˣ => (x : ℍ)) '' A)).toIntSubmodule.FG :=
  Subring.fg_closure_of_finite (A.toSubmonoid.map (Units.coeHom ℍ))
    ((Set.toFinite (A : Set ℍˣ)).image _)

/-- The ring generated by two quaternions `a` and `b` is a finitely generated `ℤ`-module if the
traces of `a`, `b` and `a b` and the norms of `a` and `b` are algebraic integers. -/
theorem fg_closure_pair {a b : ℍ} (ha : IsIntegral ℤ (2 * a.re)) (hb : IsIntegral ℤ (2 * b.re))
    (hab : IsIntegral ℤ (2 * (a * b).re)) (hna : IsIntegral ℤ (normSq a))
    (hnb : IsIntegral ℤ (normSq b)) : (Subring.closure {a, b}).toIntSubmodule.FG := by
  classical
  let S : Finset ℝ := {2 * a.re, 2 * b.re, 2 * (a * b).re, normSq a, normSq b}
  let O : Subring ℍ := Subring.closure (S.image (fun r : ℝ => (r : ℍ)) : Set ℍ)
  have hO : O.toIntSubmodule.FG := by
    refine Subring.fg_closure_of_forall_isIntegral _ fun c hc => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨?_, fun x => coe_commutes r x⟩
    have h1 : IsIntegral ℤ r := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact h1.map (algebraMap ℝ ℍ).toIntAlgHom
  have hcoe : ∀ r ∈ S, (r : ℍ) ∈ O := fun r hr =>
    Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
  have h1 := hcoe (2 * a.re) (by simp [S])
  have h2 := hcoe (2 * b.re) (by simp [S])
  have h3 := hcoe (2 * (a * b).re) (by simp [S])
  have h4 := hcoe (normSq a) (by simp [S])
  have h5 := hcoe (normSq b) (by simp [S])
  let m : ℍ → Submodule ℤ ℍ := fun q => O.toIntSubmodule.map (LinearMap.mulRight ℤ q)
  let P : Submodule ℤ ℍ := m 1 ⊔ m a ⊔ (m b ⊔ m (a * b))
  have hP : ∀ o₁ ∈ O, ∀ o₂ ∈ O, ∀ o₃ ∈ O, ∀ o₄ ∈ O,
      o₁ + o₂ * a + (o₃ * b + o₄ * (a * b)) ∈ P := fun o₁ h₁ o₂ h₂ o₃ h₃ o₄ h₄ =>
    Submodule.add_mem_sup (Submodule.add_mem_sup ⟨o₁, h₁, mul_one o₁⟩ ⟨o₂, h₂, rfl⟩)
      (Submodule.add_mem_sup ⟨o₃, h₃, rfl⟩ ⟨o₄, h₄, rfl⟩)
  have hP' : ∀ y ∈ P, ∃ o₁ ∈ O, ∃ o₂ ∈ O, ∃ o₃ ∈ O, ∃ o₄ ∈ O,
      y = o₁ + o₂ * a + (o₃ * b + o₄ * (a * b)) := fun y hy => by
    obtain ⟨_, h, _, h', rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨_, ⟨o₁, h₁, rfl⟩, _, ⟨o₂, h₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨_, ⟨o₃, h₃, rfl⟩, _, ⟨o₄, h₄, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h'
    exact ⟨o₁, h₁, o₂, h₂, o₃, h₃, o₄, h₄, by
      simp only [LinearMap.mulRight_apply, mul_one]⟩
  have e1 : a * a = ((2 * a.re : ℝ) : ℍ) * a - ((normSq a : ℝ) : ℍ) := by
    have hn := normSq_def' a
    generalize normSq a = N at hn
    ext <;> simp <;> first | ring1 | (rw [hn]; ring1)
  have e2 : b * b = ((2 * b.re : ℝ) : ℍ) * b - ((normSq b : ℝ) : ℍ) := by
    have hn := normSq_def' b
    generalize normSq b = N at hn
    ext <;> simp <;> first | ring1 | (rw [hn]; ring1)
  have e3 : b * a = ((2 * (a * b).re : ℝ) : ℍ) - ((2 * a.re : ℝ) : ℍ) * ((2 * b.re : ℝ) : ℍ) +
      ((2 * b.re : ℝ) : ℍ) * a + ((2 * a.re : ℝ) : ℍ) * b - a * b := by
    ext <;> simp <;> ring
  have e4 : a * b * a = -((normSq a : ℝ) : ℍ) * ((2 * b.re : ℝ) : ℍ) +
      ((2 * (a * b).re : ℝ) : ℍ) * a + ((normSq a : ℝ) : ℍ) * b := by
    have hn := normSq_def' a
    generalize normSq a = N at hn
    ext <;> simp <;> (rw [hn]; ring1)
  refine Subring.fg_closure_of_mul_mem (P := P) (((hO.map _).sup (hO.map _)).sup
    ((hO.map _).sup (hO.map _))) ?_ fun x hx y hy => ?_
  · simpa using hP 1 O.one_mem 0 O.zero_mem 0 O.zero_mem 0 O.zero_mem
  obtain ⟨o₁, h₁, o₂, h₂, o₃, h₃, o₄, h₄, rfl⟩ := hP' y hy
  rcases hx with rfl | rfl
  · convert hP (-(o₂ * ((normSq x : ℝ) : ℍ)) + o₃ * (((2 * (x * b).re : ℝ) : ℍ) -
        ((2 * x.re : ℝ) : ℍ) * ((2 * b.re : ℝ) : ℍ)) - o₄ * (((normSq x : ℝ) : ℍ) *
          ((2 * b.re : ℝ) : ℍ)))
      (sub_mem (add_mem (neg_mem (mul_mem h₂ h4)) (mul_mem h₃ (sub_mem h3 (mul_mem h1 h2))))
        (mul_mem h₄ (mul_mem h4 h2)))
      (o₁ + o₂ * ((2 * x.re : ℝ) : ℍ) + o₃ * ((2 * b.re : ℝ) : ℍ) +
        o₄ * ((2 * (x * b).re : ℝ) : ℍ))
      (add_mem (add_mem (add_mem h₁ (mul_mem h₂ h1)) (mul_mem h₃ h2)) (mul_mem h₄ h3))
      (o₃ * ((2 * x.re : ℝ) : ℍ) + o₄ * ((normSq x : ℝ) : ℍ))
      (add_mem (mul_mem h₃ h1) (mul_mem h₄ h4))
      (-o₃) (neg_mem h₃) using 1
    rw [show (o₁ + o₂ * x + (o₃ * b + o₄ * (x * b))) * x =
      o₁ * x + o₂ * (x * x) + (o₃ * (b * x) + o₄ * (x * b * x)) by noncomm_ring, e1, e3, e4]
    noncomm_ring
  · convert hP (-(o₃ * ((normSq x : ℝ) : ℍ))) (neg_mem (mul_mem h₃ h5))
      (-(o₄ * ((normSq x : ℝ) : ℍ)))
      (neg_mem (mul_mem h₄ h5)) (o₁ + o₃ * ((2 * x.re : ℝ) : ℍ)) (add_mem h₁ (mul_mem h₃ h2))
      (o₂ + o₄ * ((2 * x.re : ℝ) : ℍ)) (add_mem h₂ (mul_mem h₄ h2)) using 1
    rw [show (o₁ + o₂ * a + (o₃ * x + o₄ * (a * x))) * x =
      o₁ * x + o₂ * (a * x) + (o₃ * (x * x) + o₄ * (a * (x * x))) by noncomm_ring, e2,
      show a * (((2 * x.re : ℝ) : ℍ) * x - ((normSq x : ℝ) : ℍ)) =
        ((2 * x.re : ℝ) : ℍ) * (a * x) - ((normSq x : ℝ) : ℍ) * a by
          rw [mul_sub, ← mul_assoc, ← coe_commutes, ← coe_commutes, mul_assoc]]
    noncomm_ring

/-- If a group is realized over a maximal order after transport by an isometry, it is realized over
a maximal order. -/
theorem IsDefinedOverMaximalOrder.of_transport {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] (w : V ≃ₗᵢ[ℂ] V')
    (h : IsDefinedOverMaximalOrder (transport w G) n K α β) :
    IsDefinedOverMaximalOrder G n K α β := by
  obtain ⟨M, φ, hM, hφ⟩ := h
  let c : End ℂ V ≃ₐ[K] End ℂ V' := w.toLinearEquiv.conjAlgEquiv K
  have hmap : (spanAlg K G).map (c : End ℂ V →ₐ[K] End ℂ V') = spanAlg K (transport w G) := by
    rw [spanAlg, spanAlg, AlgHom.map_adjoin]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨M, ((c.subalgebraMap (spanAlg K G)).trans (Subalgebra.equivOfEq _ _ hmap)).trans φ, hM,
    fun g hg i j => ?_⟩
  exact hφ (conjIso w g) ⟨g, hg, rfl⟩ i j

end SymplecticReflectionGroup
