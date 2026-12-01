module

public import Common.TensorCategory.Duals
public import Common.TensorCategory.Kink
public import Common.TensorCategory.RibbonSimple
public import Common.TensorCategory.Unitary

/-!
# The ribbon structure of a unitary braided fusion category

We show that a unitary braided fusion category has a ribbon structure, see `exists_ribbonStructure`. For the canonical
spherical structure of a unitary (more generally, pseudo-unitary) fusion category see [EGNO, Proposition 9.5.1].

Let `T` be a simple object with dual `T*`, coevaluation `η` and evaluation `ε`. The right partial trace of the braiding
of `T` with itself with respect to `η` and `η†` is a scalar. If `η` and `ε` are rescaled, this scalar is multiplied by
a positive number, so its phase `twistScalar T` does not depend on the choice of the dual. To see that the double
braiding acts on `Hom(S, X ⊗ Y)` by `θ_S / (θ_X θ_Y)`, we show that the quotient of these two operators is positive.
Since it is unitary, it is the identity.

## Comparison with the literature

* Usually, one normalizes the duals and shows that they define a spherical structure. Instead, we construct the
  twist directly. We do not show that the corresponding dimensions are positive.
* The unit has to be simple, but the proof that the twist is compatible with the tensor product does not use this.

## Reference

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TensorCategory

set_option linter.unusedSectionVars false

section Positive

/-- A unitary operator `A` for which all `⟨A f, f⟩` are nonnegative is the identity. -/
theorem eq_of_unitary_of_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ)
    (hal : ∀ f g h, ip (f + g) h = ip f h + ip g h) (har : ∀ f g h, ip f (g + h) = ip f g + ip f h)
    (hsl : ∀ (c : ℂ) f g, ip (c • f) g = c * ip f g) (hsr : ∀ (c : ℂ) f g, ip f (c • g) = star c * ip f g)
    (hherm : ∀ f g, ip f g = star (ip g f)) (hdef : ∀ f, ip f f = 0 → f = 0)
    (hpos : ∀ f, ∃ r : ℝ, 0 ≤ r ∧ ip f f = r)
    (A : V →ₗ[ℂ] V) (hA : ∀ f g, ip (A f) (A g) = ip f g) (hA' : ∀ f, ∃ r : ℝ, 0 ≤ r ∧ ip (A f) f = r) (f : V) :
    A f = f := by
  obtain ⟨n, hn, hn'⟩ := hpos f
  obtain ⟨a, ha, ha'⟩ := hA' f
  have key : ∀ z : ℂ, ip (A (A f + z • f)) (A f + z • f) =
      a + star z * ip (A (A f)) f + z * n + z * star z * a := by
    intro z
    simp only [map_add, map_smul, hal, har, hsl, hsr, hA, ha', hn']
    ring
  obtain ⟨r, hr, hr'⟩ := hA' (A f + Complex.I • f)
  obtain ⟨s, hs, hs'⟩ := hA' (A f + (-1 : ℂ) • f)
  rw [key] at hr' hs'
  obtain ⟨x, hx⟩ : ∃ x, x = ip (A (A f)) f := ⟨_, rfl⟩
  rw [← hx] at hr' hs'
  have h1 := congrArg Complex.im hr'
  have h2 := congrArg Complex.re hs'
  simp at h1 h2
  obtain ⟨q, hq, hq'⟩ := hpos (A f + (-1 : ℂ) • f)
  have h3 : ip (A f + (-1 : ℂ) • f) (A f + (-1 : ℂ) • f) = ((2 * n - 2 * a : ℝ) : ℂ) := by
    have : ip f (A f) = a := by rw [hherm, ha']; simp
    simp only [hal, har, hsl, hsr, hA, ha', hn', this]
    push_cast
    simp
    ring
  have h4 : q = 2 * n - 2 * a := by
    rw [h3] at hq'
    exact_mod_cast hq'.symm
  have h5 : q = 0 := by linarith
  have h6 := hdef _ (by rw [hq', h5]; simp)
  have : A f - f = 0 := by rw [← h6]; simp [sub_eq_add_neg]
  exact sub_eq_zero.mp this

end Positive

section Pairing

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The endomorphism of `Z` corresponding to a morphism `W ⊗ Z ⟶ 𝟙`. -/
def mate {Z W : C} [ExactPairing Z W] (m : W ⊗ Z ⟶ 𝟙_ C) : Z ⟶ Z :=
  (λ_ Z).inv ≫ η_ Z W ▷ Z ≫ (α_ Z W Z).hom ≫ Z ◁ m ≫ (ρ_ Z).hom

theorem mate_eq {Z W : C} [ExactPairing Z W] (m : W ⊗ Z ⟶ 𝟙_ C) : W ◁ mate m ≫ ε_ Z W = m := by
  have h := (tensorLeftHomEquiv Z Z W (𝟙_ C)).symm_apply_apply m
  have h1 : mate m = tensorLeftHomEquiv Z Z W (𝟙_ C) m ≫ (ρ_ Z).hom := by
    simp [mate, tensorLeftHomEquiv]
  have h2 : W ◁ (ρ_ Z).hom ≫ ε_ Z W = (α_ W Z (𝟙_ C)).inv ≫ ε_ Z W ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    monoidal
  rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc, h2]
  exact h

theorem eq_smul_of_mate {Z W : C} [ExactPairing Z W] {m : W ⊗ Z ⟶ 𝟙_ C} {c : k} (h : mate m = c • 𝟙 Z) :
    m = c • ε_ Z W := by
  rw [← mate_eq m, h]
  simp

variable [BraidedCategory C] in
theorem kink_smul {Z W : C} (c : k) (cup : 𝟙_ C ⟶ Z ⊗ W) (cap : Z ⊗ W ⟶ 𝟙_ C) :
    kink cup (c • cap) = c • kink cup cap := by
  simp [kink]

end Pairing

section Unitary

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [Dagger C]
  [UnitaryMonoidal C] [UnitaryBraided C]

open UnitaryMonoidal UnitaryBraided

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [UnitaryBraided C] in
theorem dag_associator_inv (P Q R : C) : dag (α_ P Q R).inv = (α_ P Q R).hom :=
  dag_iso_inv _ (dag_associator P Q R)

theorem dag_leftUnitor_inv (P : C) : dag (λ_ P).inv = (λ_ P).hom := dag_iso_inv _ (dag_leftUnitor P)

theorem dag_rightUnitor_inv (P : C) : dag (ρ_ P).inv = (ρ_ P).hom := dag_iso_inv _ (dag_rightUnitor P)

theorem dag_tensorCup {X Y X' Y' : C} (cX : 𝟙_ C ⟶ X ⊗ X') (cY : 𝟙_ C ⟶ Y ⊗ Y') :
    dag (tensorCup cX cY) = tensorCap (dag cX) (dag cY) := by
  simp only [tensorCup, tensorCap, Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator,
    dag_associator_inv, dag_leftUnitor_inv, Category.assoc]

/-- The dagger of a pairing. -/
@[reducible] def daggerPairing (Z W : C) [ExactPairing Z W] : ExactPairing W Z where
  coevaluation' := dag (ε_ Z W)
  evaluation' := dag (η_ Z W)
  coevaluation_evaluation' := by
    have h := congrArg dag (ExactPairing.evaluation_coevaluation Z W)
    simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator, dag_leftUnitor,
      dag_rightUnitor_inv, Category.assoc] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg dag (ExactPairing.coevaluation_evaluation Z W)
    simp only [Dagger.dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_associator_inv, dag_rightUnitor,
      dag_leftUnitor_inv, Category.assoc] at h
    exact h

section Split

variable [IsSplit ℂ C]

theorem exists_scalar {T : C} [Simple T] (f : T ⟶ T) : ∃ c : ℂ, f = c • 𝟙 T := by
  obtain ⟨c, hc⟩ := (IsSplit.isScalar (k := ℂ) T).2 f
  exact ⟨c, hc.symm⟩

theorem scalar_unique {T : C} [Simple T] {c d : ℂ} (h : c • 𝟙 T = d • 𝟙 T) : c = d :=
  (IsSplit.isScalar (k := ℂ) T).1 h

theorem exists_nonneg {T P : C} [Simple T] (f : T ⟶ P) : ∃ r : ℝ, 0 ≤ r ∧ f ≫ dag f = (r : ℂ) • 𝟙 T := by
  by_cases hf : f = 0
  · exact ⟨0, le_rfl, by simp [hf]⟩
  · obtain ⟨r, hr, h⟩ := Dagger.pos f hf
    exact ⟨r, hr.le, h⟩

/-- The dual of a simple object is simple. -/
theorem simple_dual [IsSemisimple C] (T : C) [Simple T] : Simple Tᘁ := by
  apply IsScalar.simple ℂ
  have hev : ε_ T Tᘁ ≠ 0 := by
    intro h
    have := mate_eq (Z := T) (W := Tᘁ) 0
    have h2 : (𝟙 T : T ⟶ T) = 0 := by
      have h3 := ExactPairing.evaluation_coevaluation T Tᘁ
      rw [h] at h3
      simp at h3
      rw [← cancel_epi (λ_ T).hom, ← cancel_mono (ρ_ T).inv]
      simp [← h3]
    exact id_ne_zero T h2
  have hinj : ∀ n n' : Tᘁ ⟶ Tᘁ, n ▷ T ≫ ε_ T Tᘁ = n' ▷ T ≫ ε_ T Tᘁ → n = n' := by
    intro n n' h
    have e := (tensorRightHomEquiv Tᘁ T Tᘁ (𝟙_ C))
    have h1 : ∀ m : Tᘁ ⟶ Tᘁ, (tensorRightHomEquiv Tᘁ T Tᘁ (𝟙_ C)) (m ▷ T ≫ ε_ T Tᘁ) = m ≫ (λ_ _).inv :=
      fun m => tensorRightHomEquiv_whiskerRight_comp_evaluation m
    have := h1 n
    rw [h, h1 n'] at this
    simpa using this.symm
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · have h1 : (a • 𝟙 Tᘁ) ▷ T ≫ ε_ T Tᘁ = (b • 𝟙 Tᘁ) ▷ T ≫ ε_ T Tᘁ := by
      change a • 𝟙 Tᘁ = b • 𝟙 Tᘁ at hab
      rw [hab]
    simp at h1
    exact smul_left_injective ℂ hev h1
  · obtain ⟨c, hc⟩ := exists_scalar (mate (n ▷ T ≫ ε_ T Tᘁ))
    refine ⟨c, hinj _ _ ?_⟩
    rw [eq_smul_of_mate hc]
    simp

/-- The scalar by which the kink of a simple object acts. -/
theorem exists_kinkScalar (T : C) [Simple T] : ∃ c : ℂ, kink (η_ T Tᘁ) (dag (η_ T Tᘁ)) = c • 𝟙 T :=
  exists_scalar _

open Classical in
def kinkScalar (T : C) : ℂ := if _h : Simple T then (exists_kinkScalar T).choose else 1

theorem kinkScalar_spec (T : C) [Simple T] : kink (η_ T Tᘁ) (dag (η_ T Tᘁ)) = kinkScalar T • 𝟙 T := by
  rw [kinkScalar, dite_eq_left ‹_›]
  exact (exists_kinkScalar T).choose_spec

theorem coev_ne_zero {Z W : C} [ExactPairing Z W] (hZ : 𝟙 Z ≠ 0) : η_ Z W ≠ 0 := by
  intro h
  have h3 := ExactPairing.evaluation_coevaluation Z W
  rw [h] at h3
  simp at h3
  apply hZ
  rw [← cancel_epi (λ_ Z).hom, ← cancel_mono (ρ_ Z).inv]
  simp [← h3]

theorem kink_ne_zero {Z W : C} [ExactPairing Z W] (cap : Z ⊗ W ⟶ 𝟙_ C) (hcap : cap ≠ 0) :
    kink (η_ Z W) cap ≠ 0 := by
  intro h
  rw [kink_eq] at h
  have h1 : mate (Z := Z) (W := W) ((β_ Z W).inv ≫ cap) = (0 : ℂ) • 𝟙 Z := by rw [mate, h, zero_smul]
  have h2 := eq_smul_of_mate h1
  rw [zero_smul] at h2
  exact hcap ((cancel_epi (β_ Z W).inv).mp (by rw [h2, comp_zero]))

theorem dag_ne_zero {P Q : C} {f : P ⟶ Q} (hf : f ≠ 0) : dag f ≠ 0 := by
  intro h
  apply hf
  rw [← Dagger.dag_dag f, h, dag_zero]

theorem kinkScalar_ne_zero (T : C) [Simple T] : kinkScalar T ≠ 0 := by
  intro h
  have h1 := kinkScalar_spec T
  rw [h, zero_smul] at h1
  exact kink_ne_zero _ (dag_ne_zero (coev_ne_zero (id_ne_zero T))) h1

/-- For every morphism `𝟙 ⟶ T ⊗ W`, the corresponding kink is a nonnegative multiple of the kink of `T`. -/
theorem kink_nonneg [IsSemisimple C] (T : C) [Simple T] {W : C} (ω : 𝟙_ C ⟶ T ⊗ W) :
    ∃ γ : ℝ, 0 ≤ γ ∧ kink ω (dag ω) = ((γ : ℂ) * kinkScalar T) • 𝟙 T := by
  have := simple_dual T
  let g : Tᘁ ⟶ W := (ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ C) T Tᘁ W).symm ω
  have hg : ω = η_ T Tᘁ ≫ T ◁ g := by
    have h := (tensorLeftHomEquiv (𝟙_ C) T Tᘁ W).apply_symm_apply ω
    conv_lhs => rw [← h]
    simp only [g, tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp]
    generalize Tᘁ ◁ ω ≫ _ = f
    monoidal
  obtain ⟨γ, hγ, h⟩ := exists_nonneg g
  refine ⟨γ, hγ, ?_⟩
  rw [hg, Dagger.dag_comp, dag_whiskerLeft, kink_dual, h, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, mul_smul, ← kinkScalar_spec, kink_smul]

/-- The twist of a simple object. -/
def twistScalar (T : C) : ℂ := kinkScalar T / ‖kinkScalar T‖

theorem norm_twistScalar (T : C) [Simple T] : ‖twistScalar T‖ = 1 := by
  rw [twistScalar, norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr (kinkScalar_ne_zero T))

theorem twistScalar_ne_zero (T : C) [Simple T] : twistScalar T ≠ 0 := by
  intro h
  have := norm_twistScalar T
  rw [h] at this
  simp at this

theorem twistScalar_mul (T : C) [Simple T] : twistScalar T * ‖kinkScalar T‖ = kinkScalar T :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (kinkScalar_ne_zero T))

/-- If the kinks agree up to nonnegative real numbers, then the twists agree. -/
theorem twistScalar_eq_of {S T : C} [Simple S] [Simple T] {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (h : kinkScalar S * r = s * kinkScalar T) : twistScalar S = twistScalar T := by
  have hS := norm_ne_zero_iff.mpr (kinkScalar_ne_zero S)
  have hT := norm_ne_zero_iff.mpr (kinkScalar_ne_zero T)
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs]
    at hn
  have h2 : twistScalar S * (‖kinkScalar S‖ * r : ℝ) = twistScalar T * (‖kinkScalar S‖ * r : ℝ) := by
    conv_rhs => rw [hn]
    push_cast
    calc _ = (twistScalar S * ‖kinkScalar S‖) * r := by ring
      _ = s * (twistScalar T * ‖kinkScalar T‖) := by rw [twistScalar_mul, twistScalar_mul, h]
      _ = _ := by ring
  exact mul_right_cancel₀ (by exact_mod_cast mul_ne_zero hS hr.ne') h2

theorem twistScalar_iso [IsSemisimple C] {S T : C} [Simple S] [Simple T] (e : S ≅ T) :
    twistScalar S = twistScalar T := by
  have hne : e.hom ≠ 0 := fun h => id_ne_zero S (by rw [← e.hom_inv_id, h, zero_comp])
  obtain ⟨r, hr, h1⟩ := Dagger.pos e.hom hne
  obtain ⟨γ, hγ, h2⟩ := kink_nonneg S (η_ T Tᘁ ≫ dag e.hom ▷ Tᘁ)
  have h3 := kink_natural e.hom (dag e.hom) (η_ T Tᘁ) (dag (η_ T Tᘁ))
  rw [kinkScalar_spec] at h3
  rw [Dagger.dag_comp, dag_whiskerRight, Dagger.dag_dag, ← h3] at h2
  simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul] at h2
  rw [h1, smul_smul] at h2
  exact (twistScalar_eq_of hr hγ (scalar_unique h2)).symm

/-- The double braiding in terms of the twists. -/
theorem double_braiding_twistScalar [IsSemisimple C] {S X Y : C} [Simple S] [Simple X] [Simple Y] (f : S ⟶ X ⊗ Y) :
    (twistScalar X * twistScalar Y) • (f ≫ (β_ X Y).hom ≫ (β_ Y X).hom) = twistScalar S • f := by
  let U : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
  have hU : U ≫ dag U = 𝟙 _ := by simp [U, Dagger.dag_comp, dag_braiding]
  let κ : ℂ := twistScalar X * twistScalar Y / twistScalar S
  have hκ : κ * star κ = 1 := by
    have : ‖κ‖ = 1 := by simp [κ, norm_twistScalar]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]
    simp
  choose ip hip using fun f g : S ⟶ X ⊗ Y => exists_scalar (f ≫ dag g)
  have hipU : ∀ {f g : S ⟶ X ⊗ Y} {c : ℂ}, f ≫ dag g = c • 𝟙 S → ip f g = c :=
    fun {f g c} h => scalar_unique (by rw [← hip, h])
  let A : (S ⟶ X ⊗ Y) →ₗ[ℂ] (S ⟶ X ⊗ Y) := κ • Linear.rightComp ℂ S U
  have hAf : ∀ g, A g = κ • (g ≫ U) := fun g => rfl
  have hpos : ∀ g, ∃ r : ℝ, 0 ≤ r ∧ ip (A g) g = r := by
    intro g
    obtain ⟨γ, hγ, h2⟩ := kink_nonneg S (tensorCup (η_ X Xᘁ) (η_ Y Yᘁ) ≫ dag g ▷ (Yᘁ ⊗ Xᘁ))
    have h3 := kink_natural g (dag g) (tensorCup (η_ X Xᘁ) (η_ Y Yᘁ)) (dag (tensorCup (η_ X Xᘁ) (η_ Y Yᘁ)))
    rw [Dagger.dag_comp, dag_whiskerRight, Dagger.dag_dag, ← h3, dag_tensorCup, kink_tensor, kinkScalar_spec,
      kinkScalar_spec] at h2
    have h4 : g ≫ U ≫ dag g = (γ * kinkScalar S / (kinkScalar X * kinkScalar Y)) • 𝟙 S := by
      have hX := kinkScalar_ne_zero X
      have hY := kinkScalar_ne_zero Y
      rw [div_eq_inv_mul, mul_smul, ← h2]
      simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Category.comp_id, smul_smul, Category.assoc, U]
      rw [show (kinkScalar X * kinkScalar Y)⁻¹ * (kinkScalar Y * kinkScalar X) = 1 by field_simp, one_smul]
    refine ⟨γ * ‖kinkScalar S‖ / (‖kinkScalar X‖ * ‖kinkScalar Y‖), by positivity, hipU ?_⟩
    rw [hAf, Linear.smul_comp, Category.assoc, h4, smul_smul]
    congr 1
    have hX := twistScalar_ne_zero X
    have hY := twistScalar_ne_zero Y
    have hS := twistScalar_ne_zero S
    have hX' : (‖kinkScalar X‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (kinkScalar_ne_zero X)
    have hY' : (‖kinkScalar Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (kinkScalar_ne_zero Y)
    have eX := twistScalar_mul X
    have eY := twistScalar_mul Y
    have eS := twistScalar_mul S
    simp only [κ]
    push_cast
    generalize ‖kinkScalar X‖ = NX at eX hX' ⊢
    generalize ‖kinkScalar Y‖ = NY at eY hY' ⊢
    generalize ‖kinkScalar S‖ = NS at eS ⊢
    rw [← eX, ← eY, ← eS]
    field_simp
  have key := eq_of_unitary_of_nonneg ip
    (fun f g h => hipU (by rw [Preadditive.add_comp, hip f h, hip g h, add_smul]))
    (fun f g h => hipU (by rw [Dagger.dag_add, Preadditive.comp_add, hip f g, hip f h, add_smul]))
    (fun c f g => hipU (by rw [Linear.smul_comp, hip f g, smul_smul]))
    (fun c f g => hipU (by rw [Dagger.dag_smul, Linear.comp_smul, hip f g, smul_smul]))
    (fun f g => hipU (by rw [← Dagger.dag_dag f, ← Dagger.dag_comp, hip g f, Dagger.dag_smul, dag_id, Dagger.dag_dag]))
    (fun f h => by
      by_contra hf
      obtain ⟨r, hr, h1⟩ := Dagger.pos f hf
      rw [hipU h1] at h
      exact hr.ne' (by exact_mod_cast h))
    (fun f => by obtain ⟨r, hr, h⟩ := exists_nonneg f; exact ⟨r, hr, hipU h⟩)
    A
    (fun f g => hipU (by
      rw [hAf, hAf, Dagger.dag_smul, Dagger.dag_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, hκ, one_smul,
        Category.assoc, reassoc_of% hU, hip f g]))
    hpos f
  rw [hAf] at key
  calc _ = twistScalar S • (κ • (f ≫ U)) := by
        rw [smul_smul]
        congr 1
        simp only [κ]
        rw [mul_div_cancel₀ _ (twistScalar_ne_zero S)]
    _ = _ := by rw [key]

/-- The twist of the dual. -/
theorem twistScalar_dual [IsSemisimple C] (X : C) [Simple X] [Simple (𝟙_ C)] [Simple Xᘁ] :
    twistScalar Xᘁ = twistScalar X := by
  let P : ExactPairing Xᘁ X := daggerPairing X Xᘁ
  have hη : η_ Xᘁ X = dag (ε_ X Xᘁ) := rfl
  have hε : ε_ Xᘁ X = dag (η_ X Xᘁ) := rfl
  obtain ⟨γ, hγ, h1⟩ := kink_nonneg Xᘁ (dag (ε_ X Xᘁ))
  rw [Dagger.dag_dag] at h1
  set d : ℂ := γ * kinkScalar Xᘁ with hd
  have h2 : mate (Z := Xᘁ) (W := X) ((β_ Xᘁ X).inv ≫ ε_ X Xᘁ) = d • 𝟙 Xᘁ := by
    rw [← h1, kink_eq]; rfl
  have h3 := eq_smul_of_mate h2
  have h4 : kink' (dag (ε_ X Xᘁ)) (ε_ X Xᘁ) = d • 𝟙 X := by
    rw [kink'_eq, h3]
    have := ExactPairing.coevaluation_evaluation Xᘁ X
    rw [hη] at this
    simp [reassoc_of% this]
  have h5 := kink_trace (η_ X Xᘁ) (dag (η_ X Xᘁ)) (dag (ε_ X Xᘁ)) (ε_ X Xᘁ)
  rw [h4, kinkScalar_spec] at h5
  have hη0 : η_ X Xᘁ ≠ 0 := coev_ne_zero (id_ne_zero X)
  have hε0 : dag (ε_ X Xᘁ) ≠ 0 := by
    rw [← hη]; exact coev_ne_zero (id_ne_zero Xᘁ)
  obtain ⟨p, hp, hp'⟩ := Dagger.pos _ hη0
  obtain ⟨q, hq, hq'⟩ := Dagger.pos _ hε0
  rw [Dagger.dag_dag] at hq'
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h5
  rw [hp', hq', smul_smul, smul_smul] at h5
  have h6 := scalar_unique h5
  symm
  refine twistScalar_eq_of (r := q) (s := γ * p) hq (by positivity) ?_
  rw [h6, hd]
  push_cast
  ring

end Split

/-- A unitary braided fusion category has a ribbon structure. -/
theorem exists_ribbonStructure [IsFusion ℂ C] : Nonempty (RibbonStructure C) := by
  obtain ⟨r, -⟩ := exists_ribbon (k := ℂ) (twistScalar (C := C)) (fun S _ => twistScalar_ne_zero S)
    (fun S T _ _ ⟨e⟩ => twistScalar_iso e) (fun S X Y _ _ _ f => double_braiding_twistScalar f)
    (fun X _ => simple_dual X) (fun X _ => by
      have := simple_dual X
      exact twistScalar_dual X)
  exact ⟨r⟩

end Unitary
end TensorCategory
