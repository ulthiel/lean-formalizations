/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.TensorCategory.SkeletalBraiding

/-!
# The fusion basis of the category of skeletal data

The category of skeletal data `D` has finite biproducts, and its objects `δ_c` with one element at
the label `c` carry a fusion basis whose skeletal data are `D`: the inclusion `s^{ab}_{c,μ}` picks
the index `μ` of `δ_a ⊗ δ_b` at `c`. The basis is normalized at the unit, and for a braiding defined
by R-matrices its R-matrices are these R-matrices.

With this basis, every result on fusion bases applies to the category of skeletal data. In
particular, a change of basis or of labels gives a monoidal equivalence between the categories of
gauge equivalent skeletal data, and every braiding of skeletal data is trivial at the unit label.
The arguments are our own.

## References

* [Bon07] P. Bonderson, *Non-Abelian anyons and interferometry*, PhD thesis, Caltech, 2007.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Matrix Kronecker

namespace TensorCategory

universe u w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type w} [Field K]

namespace SkeletalData

variable {D : SkeletalData K ι}

namespace Cat

theorem sum_mat {X Y : D.Cat} {T : Type*} (s : Finset T) (g : T → (X ⟶ Y)) (c : ι) :
    ((∑ j ∈ s, g j : X ⟶ Y) : Hom X Y).mat c = ∑ j ∈ s, (g j : Hom X Y).mat c :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => (f : Hom X Y).mat c) (fun f g => add_mat f g c)) g s

/-! ### Biproducts -/

section Biproduct

variable {J : Type} [Fintype J] [DecidableEq J] (f : J → D.Cat)

/-- The direct sum of a finite family of objects: the disjoint union of the multiplicity sets. -/
abbrev biprodObj : D.Cat := ⟨fun c => Σ j, (f j).V c⟩

/-- The inclusion of a summand. -/
def biprodι (j : J) : f j ⟶ biprodObj f :=
  (⟨fun c => Matrix.of fun t x => if (⟨j, x⟩ : Σ j, (f j).V c) = t then 1 else 0⟩ : Hom _ _)

/-- The projection to a summand. -/
def biprodπ (j : J) : biprodObj f ⟶ f j :=
  (⟨fun c => Matrix.of fun x (t : Σ j, (f j).V c) => if t = ⟨j, x⟩ then 1 else 0⟩ : Hom _ _)

@[simp] theorem biprodι_mat (j : J) (c : ι) (t : Σ j, (f j).V c) (x : (f j).V c) :
    (biprodι f j).mat c t x = if (⟨j, x⟩ : Σ j, (f j).V c) = t then 1 else 0 := rfl

@[simp] theorem biprodπ_mat (j : J) (c : ι) (t : Σ j, (f j).V c) (x : (f j).V c) :
    (biprodπ f j).mat c x t = if t = ⟨j, x⟩ then 1 else 0 := rfl

theorem biprodι_π (j j' : J) :
    biprodι f j ≫ biprodπ f j' = if h : j = j' then eqToHom (congrArg f h) else 0 := by
  split_ifs with h
  · subst h
    ext c x' x
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · ext c x' x
    simp [Matrix.mul_apply, h]

/-- The biproduct bicone. -/
def bicone : Bicone f where
  pt := biprodObj f
  π := biprodπ f
  ι := biprodι f
  ι_π j j' := by convert biprodι_π f j j'

theorem biprod_total : ∑ j, biprodπ f j ≫ biprodι f j = 𝟙 (biprodObj f) := by
  ext c t' t
  rw [sum_mat, Matrix.sum_apply]
  simp only [comp_mat, Matrix.mul_apply, biprodι_mat, biprodπ_mat, id_mat, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [← Fintype.sum_sigma (f := fun s : Σ j, (f j).V c => if t = s then
    (if s = t' then (1 : K) else 0) else 0)]
  simp [eq_comm]

instance : HasFiniteBiproducts D.Cat :=
  ⟨fun _ => ⟨fun f => HasBiproduct.mk ⟨bicone f, isBilimitOfTotal _ (biprod_total f)⟩⟩⟩

end Biproduct

/-! ### The simple objects -/

section Simple

variable (D) in
/-- The object with one element at the label `c`. -/
abbrev simple (c : ι) : D.Cat := ⟨fun d => {_x : PUnit.{u + 1} // d = c}⟩

/-- The element of `δ_c` at `c`. -/
def pt (c : ι) : (simple D c).V c := ⟨PUnit.unit, rfl⟩

theorem sum_simple (c d : ι) (g : (simple D c).V d → K) :
    ∑ z, g z = if h : d = c then g ⟨PUnit.unit, h⟩ else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.sum_subsingleton g _
  · exact Finset.sum_eq_zero fun z _ => absurd z.2 h

/-- The morphism `δ_c → W` picking the element `w` of `W_c`. -/
def pick (W : D.Cat) (c : ι) (w : W.V c) : simple D c ⟶ W :=
  (⟨fun d => Matrix.of fun t (z : (simple D c).V d) => if z.2 ▸ t = w then 1 else 0⟩ : Hom _ _)

/-- The morphism `W → δ_c` taking the coefficient of the element `w` of `W_c`. -/
def unpick (W : D.Cat) (c : ι) (w : W.V c) : W ⟶ simple D c :=
  (⟨fun d => Matrix.of fun (z : (simple D c).V d) t => if z.2 ▸ t = w then 1 else 0⟩ : Hom _ _)

theorem pick_mat (W : D.Cat) (c : ι) (w : W.V c) (t : W.V c) (z : (simple D c).V c) :
    (pick W c w).mat c t z = if t = w then 1 else 0 := rfl

theorem unpick_mat (W : D.Cat) (c : ι) (w : W.V c) (t : W.V c) (z : (simple D c).V c) :
    (unpick W c w).mat c z t = if t = w then 1 else 0 := rfl

/-- Two morphisms out of `δ_c` agree if their matrices at `c` agree on `pt c`. -/
theorem hom_ext_simple {W : D.Cat} {c : ι} {f g : simple D c ⟶ W}
    (h : ∀ t, f.mat c t (pt c) = g.mat c t (pt c)) : f = g := by
  ext d t ⟨⟨⟩, hd⟩
  subst hd
  exact h t

/-- Two morphisms into `δ_c` agree if their matrices at `c` agree on `pt c`. -/
theorem hom_ext_simple' {W : D.Cat} {c : ι} {f g : W ⟶ simple D c}
    (h : ∀ t, f.mat c (pt c) t = g.mat c (pt c) t) : f = g := by
  ext d ⟨⟨⟩, hd⟩ t
  subst hd
  exact h t

theorem pick_unpick (W : D.Cat) (c : ι) (w w' : W.V c) :
    pick W c w ≫ unpick W c w' = if w = w' then 𝟙 _ else 0 := by
  refine hom_ext_simple fun ⟨⟨⟩, h⟩ => ?_
  split_ifs with hw
  · subst hw
    simp [Matrix.mul_apply, pick_mat, unpick_mat]
  · simp [Matrix.mul_apply, pick_mat, unpick_mat, hw]

theorem sum_unpick_pick (W : D.Cat) : ∑ c, ∑ w, unpick W c w ≫ pick W c w = 𝟙 W := by
  ext d t' t
  simp only [sum_mat, Matrix.sum_apply, comp_mat, Matrix.mul_apply, id_mat, Matrix.one_apply]
  rw [Finset.sum_eq_single d]
  · simp only [pick, unpick, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro c _ hc
    exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => absurd z.2.symm hc
  · simp

@[reassoc]
theorem pick_comp {W W' : D.Cat} (c : ι) (w : W.V c) (f : W ⟶ W') :
    pick W c w ≫ f = ∑ w', f.mat c w' w • pick W' c w' := by
  refine hom_ext_simple fun t => ?_
  simp [sum_mat, Matrix.sum_apply, Matrix.mul_apply, pick_mat]

theorem comp_unpick {W W' : D.Cat} (c : ι) (w' : W'.V c) (f : W ⟶ W') :
    f ≫ unpick W' c w' = ∑ w, f.mat c w' w • unpick W c w := by
  refine hom_ext_simple' fun t => ?_
  simp [sum_mat, Matrix.sum_apply, Matrix.mul_apply, unpick_mat]

theorem pick_self (c : ι) : pick (simple D c) c (pt c) = 𝟙 _ :=
  hom_ext_simple fun t => by simp [pick_mat, Subsingleton.elim t (pt c)]

theorem unpick_self (c : ι) : unpick (simple D c) c (pt c) = 𝟙 _ :=
  hom_ext_simple' fun t => by simp [unpick_mat, Subsingleton.elim t (pt c)]

theorem pick_tensorHom {V W : D.Cat} (a b c : ι) (v : V.V a) (w : W.V b)
    (μ : Fin (D.N a b c)) :
    pick (tensorObj D (simple D a) (simple D b)) c ⟨(a, b), pt a, pt b, μ⟩ ≫
        tensorHom (pick V a v) (pick W b w) = pick (tensorObj D V W) c ⟨(a, b), v, w, μ⟩ := by
  refine hom_ext_simple fun t => ?_
  obtain ⟨⟨a', b'⟩, v', w', μ'⟩ := t
  simp only [comp_mat, Matrix.mul_apply, pick_mat]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    tensorHom_mat]
  by_cases h : (a', b') = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [blockDiagonal'_apply_eq, kroneckerMap_apply, pick_mat, Matrix.one_apply]
    by_cases h1 : v' = v <;> by_cases h2 : w' = w <;> by_cases h3 : μ' = μ <;> simp [*]
  · simp [blockDiagonal'_apply_ne _ _ _ h, h]

theorem tensorHom_unpick {V W : D.Cat} (a b c : ι) (v : V.V a) (w : W.V b)
    (μ : Fin (D.N a b c)) :
    tensorHom (unpick V a v) (unpick W b w) ≫
        unpick (tensorObj D (simple D a) (simple D b)) c ⟨(a, b), pt a, pt b, μ⟩ =
      unpick (tensorObj D V W) c ⟨(a, b), v, w, μ⟩ := by
  refine hom_ext_simple' fun t => ?_
  obtain ⟨⟨a', b'⟩, v', w', μ'⟩ := t
  simp only [comp_mat, Matrix.mul_apply, unpick_mat]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    tensorHom_mat]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [blockDiagonal'_apply_eq, kroneckerMap_apply, unpick_mat, Matrix.one_apply]
    by_cases h1 : v' = v <;> by_cases h2 : w' = w <;> by_cases h3 : μ' = μ <;>
      simp [h1, h2, h3, eq_comm (a := μ)]
  · simp [blockDiagonal'_apply_ne _ _ _ h, Ne.symm h]

theorem sum_tensor_simple {M : Type*} [AddCommMonoid M] (a b c : ι)
    (g : (tensorObj D (simple D a) (simple D b)).V c → M) :
    ∑ t, g t = ∑ μ, g ⟨(a, b), pt a, pt b, μ⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_subsingleton _ (pt (D := D) a)]
    rw [Fintype.sum_subsingleton _ (pt (D := D) b)]
  · intro b' _ hb
    exact Finset.sum_eq_zero fun t _ => absurd t.2.1.2 hb
  · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun t _ => absurd t.1.2 ha
  · simp

theorem tensor_simple_mk_inj (a b c : ι) (μ ν : Fin (D.N a b c)) :
    ((⟨(a, b), pt a, pt b, μ⟩ : (tensorObj D (simple D a) (simple D b)).V c) =
      ⟨(a, b), pt a, pt b, ν⟩) ↔ μ = ν := by
  simp

theorem isScalar_simple (c : ι) : IsScalar K (simple D c) := by
  refine ⟨fun x y hxy => ?_, fun f => ⟨f.mat c (pt c) (pt c), ?_⟩⟩
  · have := congrArg (fun f : simple D c ⟶ simple D c =>
      (f : Hom (simple D c) (simple D c)).mat c (pt c) (pt c)) hxy
    simpa using this
  · refine hom_ext_simple fun t => ?_
    obtain rfl := Subsingleton.elim t (pt c)
    simp

theorem simple_hom_eq_zero (i j : ι) (h : i ≠ j) (f : simple D i ⟶ simple D j) : f = 0 :=
  hom_ext_simple fun t => absurd t.2 h

/-! ### The fusion basis -/

variable [D.IsMonoidal]

variable (D) in
/-- The fusion basis of the category of skeletal data: `s^{ab}_{c,μ} : δ_c → δ_a ⊗ δ_b` picks the
index `μ`. -/
def catBasis : FusionBasis K (simple D) D.N where
  isScalar := isScalar_simple
  hom_eq_zero := simple_hom_eq_zero
  s a b c μ := pick (simple D a ⊗ simple D b) c ⟨(a, b), pt a, pt b, μ⟩
  p a b c μ := unpick (simple D a ⊗ simple D b) c ⟨(a, b), pt a, pt b, μ⟩
  s_p a b c μ ν := by
    rw [pick_unpick]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((tensor_simple_mk_inj a b c μ ν).mp h1) h2
    · exact absurd (h2 ▸ rfl) h1
    · rfl
  sum_p_s a b := by
    rw [← sum_unpick_pick (simple D a ⊗ simple D b)]
    exact Finset.sum_congr rfl fun c _ =>
      (sum_tensor_simple a b c fun w => unpick _ c w ≫ pick _ c w).symm

theorem catBasis_Ltree (a b c d : ι) (x : LeftPath D.N a b c d) :
    (catBasis D).Ltree a b c d x =
      pick ((simple D a ⊗ simple D b) ⊗ simple D c) d
        ⟨(x.1, c), ⟨(a, b), pt a, pt b, x.2.1⟩, pt c, x.2.2⟩ := by
  have h := pick_tensorHom (V := simple D a ⊗ simple D b) (W := simple D c) x.1 c d
    ⟨(a, b), pt a, pt b, x.2.1⟩ (pt c) x.2.2
  rw [pick_self] at h
  exact h

theorem catBasis_Rproj (a b c d : ι) (y : RightPath D.N a b c d) :
    (catBasis D).Rproj a b c d y =
      unpick (simple D a ⊗ (simple D b ⊗ simple D c)) d
        ⟨(a, y.1), pt a, ⟨(b, c), pt b, pt c, y.2.1⟩, y.2.2⟩ := by
  have h := tensorHom_unpick (V := simple D a) (W := simple D b ⊗ simple D c) a y.1 d
    (pt a) ⟨(b, c), pt b, pt c, y.2.1⟩ y.2.2
  rw [unpick_self] at h
  exact h

/-- The F-matrices of the fusion basis of the category of skeletal data are those of `D`. -/
theorem catBasis_Fmat : (catBasis D).Fmat = D.F := by
  funext a b c d x y
  rw [FusionBasis.Fmat, catBasis_Ltree, catBasis_Rproj]
  refine (catBasis D).scal_of_eq _ _ ?_
  change _ = pick _ d _ ≫ assocHom _ _ _ ≫ unpick _ d _
  rw [pick_comp_assoc, Preadditive.sum_comp]
  simp only [Linear.smul_comp, pick_unpick, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  obtain ⟨e, α, β⟩ := x
  obtain ⟨f, μ, ν⟩ := y
  simp [assocHom_mat, assocMat, eL, eR, blockDiagonal'_apply_eq, kroneckerMap_apply]

/-- The skeletal data of the fusion basis of the category of `D` are `D`. -/
theorem catBasis_data : (catBasis D).data D.unit = D := by
  change SkeletalData.mk D.unit D.N (catBasis D).Fmat = D
  rw [catBasis_Fmat]

variable (D) in
/-- The object `δ_1` is the unit object. -/
def unitIso : simple D D.unit ≅ 𝟙_ D.Cat := Iso.refl _

theorem catBasis_isNormalized : (catBasis D).IsNormalized (unitIso D) := by
  constructor
  · intro b μ
    have e : (unitIso D).inv ▷ simple D b = 𝟙 _ := tensorHom_id_id _ _
    simp only [FusionBasis.luIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, e]
    erw [Category.comp_id]
    change _ = leftUnitorInv (simple D b)
    refine hom_ext_simple fun t => ?_
    obtain ⟨⟨a', b'⟩, ⟨⟨⟩, ha⟩, ⟨⟨⟩, hb⟩, μ'⟩ := t
    dsimp only at ha hb
    subst ha hb
    have := subsingleton_unit_left (D := D) b'
    obtain rfl := Subsingleton.elim μ' μ
    simp only [catBasis, leftUnitorInv, pick_mat, ite_true]
    change (1 : K) = (1 : Matrix ((simple D b').V b') ((simple D b').V b') K)
      (lEquiv (simple D b') b' ⟨(D.unit, b'), ⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, rfl⟩, μ'⟩) (pt b')
    rw [Subsingleton.elim (lEquiv (simple D b') b' _) (pt b'), Matrix.one_apply_eq]
  · intro a μ
    have e : simple D a ◁ (unitIso D).inv = 𝟙 _ := tensorHom_id_id _ _
    simp only [FusionBasis.ruIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, e]
    erw [Category.comp_id]
    change _ = rightUnitorInv (simple D a)
    refine hom_ext_simple fun t => ?_
    obtain ⟨⟨a', b'⟩, ⟨⟨⟩, ha⟩, ⟨⟨⟩, hb⟩, μ'⟩ := t
    dsimp only at ha hb
    subst ha hb
    have := subsingleton_unit_right (D := D) a'
    obtain rfl := Subsingleton.elim μ' μ
    simp only [catBasis, rightUnitorInv, pick_mat, ite_true]
    change (1 : K) = (1 : Matrix ((simple D a').V a') ((simple D a').V a') K)
      (rEquiv (simple D a') a' ⟨(a', D.unit), ⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, rfl⟩, μ'⟩) (pt a')
    rw [Subsingleton.elim (rEquiv (simple D a') a' _) (pt a'), Matrix.one_apply_eq]

end Simple

/-! ### Equivalences between categories of skeletal data -/

section Equivalence

variable [D.IsMonoidal]

/-- The functor of a fusion basis of the category of `D` on the objects `δ_c` is essentially
surjective: every object is a direct sum of the `δ_c`. -/
theorem essSurj_functor {ι' : Type u} [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι)
    {N' : ι' → ι' → ι' → ℕ} (B' : FusionBasis K (fun i => simple D (σ i)) N') (o' : ι')
    [(B'.data o').IsMonoidal] : (B'.functor o').EssSurj where
  mem_essImage W := by
    let V : (B'.data o').Cat := ⟨fun c' => W.V (σ c')⟩
    refine ⟨V, ⟨B'.isoOfDecomp V (fun c' w => pick W (σ c') w) (fun c' w => unpick W (σ c') w)
      (fun c' v w => pick_unpick W (σ c') v w) ?_⟩⟩
    rw [← sum_unpick_pick W]
    exact Equiv.sum_comp σ fun c => ∑ w, unpick W c w ≫ pick W c w

/-- The functor of a fusion basis of the category of `D` on the objects `δ_c` is an equivalence. -/
theorem isEquivalence_functor {ι' : Type u} [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι)
    {N' : ι' → ι' → ι' → ℕ} (B' : FusionBasis K (fun i => simple D (σ i)) N') (o' : ι')
    [(B'.data o').IsMonoidal] : (B'.functor o').IsEquivalence where
  faithful := (B'.fullyFaithful o').faithful
  full := (B'.fullyFaithful o').full
  essSurj := essSurj_functor σ B' o'

variable {ι' : Type u} [Fintype ι'] [DecidableEq ι']

/-- The fusion basis of the category of `D` with the labels renamed along `σ`. -/
abbrev relabelBasis (σ : ι' ≃ ι) := (catBasis D).reindex σ

theorem relabelBasis_Fmat (σ : ι' ≃ ι) : (relabelBasis σ).Fmat = (D.relabel σ).F := by
  funext a b c d x y
  show (catBasis D).Fmat (σ a) (σ b) (σ c) (σ d) ⟨σ x.1, x.2⟩ ⟨σ y.1, y.2⟩ = _
  rw [catBasis_Fmat]
  rfl

theorem relabelBasis_isNormalized (σ : ι' ≃ ι) :
    (relabelBasis (D := D) σ).IsNormalized
      (eqToIso (congrArg (simple D) (σ.apply_symm_apply D.unit)) ≪≫ unitIso D) :=
  catBasis_isNormalized.reindex σ (σ.apply_symm_apply D.unit)

/-- Equivalent skeletal data have monoidally equivalent categories: a renaming of the labels and a
gauge transformation give a `K`-linear monoidal equivalence. -/
theorem exists_monoidal_equivalence {D' : SkeletalData K ι'} [D'.IsMonoidal]
    (h : D.Equivalent D') :
    ∃ e : D'.Cat ≌ D.Cat, Nonempty e.functor.Monoidal ∧ e.functor.Linear K := by
  obtain ⟨σ, hg⟩ := h
  obtain ⟨u, hu⟩ := hg.exists_eq_gauge
  let B₁ := relabelBasis (D := D) σ
  let o' := σ.symm D.unit
  have hB₁ := relabelBasis_isNormalized (D := D) σ
  let B' := B₁.rebase u
  have hE : B'.data o' = D' := by
    rw [hu, ← B₁.data_gauge o' u]
    change SkeletalData.mk o' _ (gaugeF u B₁.Fmat) = SkeletalData.mk o' _ (gaugeF u _)
    rw [relabelBasis_Fmat]
  clear hu hg
  subst hE
  -- the gauge transformation is a scalar on the unit spaces
  have hD₁ := hB₁.data_unitNormalized
  have hD' : ((B₁.data o').gauge u).UnitNormalized := by
    rw [B₁.data_gauge o' u]
    exact IsMonoidal.unitNormalized
  have hN : (B₁.data o').N o' o' o' = 1 := by
    rw [hD₁.N_unit_left, ite_eq_left rfl]
  let α : Fin ((B₁.data o').N o' o' o') := ⟨0, by rw [hN]; exact one_pos⟩
  obtain ⟨hl, hr⟩ := UnitNormalized.gauge_unit (B₁.data o') u hD₁ hD' α
  have : Subsingleton (Fin ((D.relabel σ).N o' o' o')) := by
    rw [Fin.subsingleton_iff_le_one]
    exact hN.le
  have hB' := hB₁.rebase u (Units.mk0 _ (u.apply_ne_zero o' o' o' α)) hl hr
  have := isEquivalence_functor σ B' o'
  exact ⟨(B'.functor o').asEquivalence, ⟨B'.monoidal o' _ hB'⟩, B'.functor_linear⟩

end Equivalence

/-! ### Braided equivalences -/

section Braided

variable [D.IsMonoidal] (R : D.RSymbols) (hR : D.IsBraiding R)

/-- The R-matrices of the fusion basis of the category of `D` with the braiding of `R` are `R`. -/
theorem catBasis_Rmat : letI := braided R hR; (catBasis D).Rmat = R := by
  let := braided R hR
  funext a b c μ ν
  refine (catBasis D).scal_of_eq _ _ ?_
  change _ = pick (tensorObj D (simple D a) (simple D b)) c _ ≫ brHom _ _ R ≫
    unpick (tensorObj D (simple D b) (simple D a)) c ⟨(b, a), pt b, pt a, ν⟩
  rw [pick_comp_assoc, Preadditive.sum_comp]
  simp only [Linear.smul_comp, pick_unpick, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  simp [brMat, eS, eT, blockDiagonal'_apply_eq, kroneckerMap_apply]

include hR in
/-- Braiding with the unit label is trivial: every braiding of skeletal data as in the theorem on
the category of skeletal data has `R^{1b}_b = R^{a1}_a = 1` [Bon07, Eq. (2.59)]. -/
theorem R_unit (a : ι) :
    (∀ μ ν, R D.unit a a μ ν = 1) ∧ ∀ μ ν, R a D.unit a μ ν = 1 := by
  let := braided R hR
  have h := catBasis_Rmat R hR
  refine ⟨fun μ ν => ?_, fun μ ν => ?_⟩
  · rw [← h]
    exact FusionBasis.IsNormalized.Rmat_left _ catBasis_isNormalized a μ ν
  · rw [← h]
    exact FusionBasis.IsNormalized.Rmat_right _ catBasis_isNormalized a μ ν

variable {ι' : Type u} [Fintype ι'] [DecidableEq ι']

/-- Equivalent braided skeletal data have braided equivalent categories: a renaming of the labels
and a gauge transformation give a `K`-linear braided monoidal equivalence. -/
theorem exists_braided_equivalence {D' : SkeletalData K ι'} [D'.IsMonoidal] (R' : D'.RSymbols)
    (hR' : D'.IsBraiding R') (h : D.BraidedEquivalent R D' R') :
    ∃ e : D'.Cat ≌ D.Cat, letI := braided R hR; letI := braided R' hR'
      Nonempty e.functor.Braided ∧ e.functor.Linear K := by
  let := braided R hR
  obtain ⟨σ, hN, u, hunit, hF, hRel⟩ := h
  let B₁ := relabelBasis (D := D) σ
  let o' := σ.symm D.unit
  have hB₁ := relabelBasis_isNormalized (D := D) σ
  let B' := B₁.rebase u
  have hE : B'.data o' = D' := by
    obtain ⟨o'', N'', F''⟩ := D'
    dsimp only at hN hunit hF
    subst hN hunit hF
    rw [← B₁.data_gauge o' u]
    change SkeletalData.mk o' _ (gaugeF u B₁.Fmat) = SkeletalData.mk o' _ (gaugeF u _)
    rw [relabelBasis_Fmat]
  subst hE
  have h1 : B₁.Rmat = D.relabelR R σ := by
    funext a b c
    exact congrFun (congrFun (congrFun (catBasis_Rmat R hR) _) _) _
  have hRR : R' = B'.Rmat := by
    funext a b c
    ext μ ν
    have h2 := B₁.rebase_Rmat u
    rw [h1] at h2
    exact ((congrArg (fun M => M a b c μ ν) h2).trans (hRel a b c μ ν)).symm
  subst hRR
  have hD₁ := hB₁.data_unitNormalized
  have hD' : ((B₁.data o').gauge u).UnitNormalized := by
    rw [B₁.data_gauge o' u]
    exact IsMonoidal.unitNormalized
  have hN1 : (B₁.data o').N o' o' o' = 1 := by
    rw [hD₁.N_unit_left, ite_eq_left rfl]
  let α : Fin ((B₁.data o').N o' o' o') := ⟨0, by rw [hN1]; exact one_pos⟩
  obtain ⟨hl, hr⟩ := UnitNormalized.gauge_unit (B₁.data o') u hD₁ hD' α
  have : Subsingleton (Fin ((D.relabel σ).N o' o' o')) := by
    rw [Fin.subsingleton_iff_le_one]
    exact hN1.le
  have hB' := hB₁.rebase u (Units.mk0 _ (u.apply_ne_zero o' o' o' α)) hl hr
  have := isEquivalence_functor σ B' o'
  let := B'.monoidal o' _ hB'
  let := braided _ hR'
  exact ⟨(B'.functor o').asEquivalence,
    ⟨{ B'.monoidal o' _ hB' with braided := fun V W => B'.μ_braiding V W }⟩,
    B'.functor_linear⟩

end Braided

end Cat

end SkeletalData

end TensorCategory
