/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RepresentationTheory.Basic
public import Ulthiel.TensorCategory.Ribbon

/-!
# Braid group actions on tensor powers

The braid group `B_n` on `n` strands has generators `σ_1, …, σ_{n-1}` and the relations
`σ_i σ_j = σ_j σ_i` for `|i - j| > 1` and `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` [EGNO, Example 8.2.4]. In Lean,
generators are indexed from `0`: `BraidGroup.σ n i` is `σ_{i+1}`.

Let `X` be an object of a braided monoidal category. Its left-bracketed tensor power is `P_0 = 𝟙`, `P_1 = X` and
`P_n = P_{n-1} ⊗ X`. The generator `σ_i` acts on `P_n` by the crossing `γ_i` of the factors `i` and `i+1`: for
`i < n - 1` it is `γ_i ⊗ id_X` with `γ_i` on `P_{n-1}`, and `γ_{n-1}` is `a⁻¹ ∘ (id ⊗ c_{X,X}) ∘ a` with the
associator `a = a_{P_{n-2},X,X}` (and `c_{X,X}` for `n = 2`). In Lean, `γ_i` is `braidGenerator X n (i - 1)`.
These morphisms satisfy the braid relations by the Yang–Baxter equation [EGNO, Equation (8.6)], see `braidAction`. For a
strict category this is the action of [EGNO, Remark 8.2.5]. A product `σ_{i₁} ⋯ σ_{iₖ}` acts by
`γ_{i₁} ∘ ⋯ ∘ γ_{iₖ}`, hence `B_n` acts on `Hom(T, P_n)` by postcomposition, see `braidRepresentation`.

For a twist `θ` [EGNO, Definition 8.10.1], the full twist `(σ_1 ⋯ σ_{n-1})^n` acts on `P_n` by
`θ_{P_n} ∘ (θ_X^{-1})^{⊗n}`, see `braidAction_fullTwist`. The proof is by induction on `n`. In `B_n`,
`(σ_1 ⋯ σ_{n-1})^n = (σ_1 ⋯ σ_{n-2})^{n-1} σ_{n-1} ⋯ σ_1 σ_1 ⋯ σ_{n-1}`, and `σ_{n-1} ⋯ σ_1 σ_1 ⋯ σ_{n-1}` acts
on `P_n = P_{n-1} ⊗ X` by `c_{X,P_{n-1}} ∘ c_{P_{n-1},X}`, so that [EGNO, Equation (8.32)] applies. If the twists of `T`
and `X` are scalars `t` and `x`, the full twist acts on `Hom(T, P_n)` by the scalar `t x^{-n}`, see
`fullTwist_smul`. This holds for simple `T` and `X` if the category is split. The computation of
the full twist is our own.

The conventions are those of TensorCategories.jl: the braiding `c_{X,Y} : X ⊗ Y → Y ⊗ X` is that of
[EGNO, Definition 8.1.1] and the associator is `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`.

## References

* [EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, AMS, 2015.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCategory

/-! ### The braid group -/

/-- The relations of the Artin braid group on `n` strands, with generators indexed by `Fin (n - 1)`. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1),
    (i.val + 1 = j.val ∧ r = .of i * .of j * .of i * (.of j * .of i * .of j)⁻¹) ∨
    (i.val + 2 ≤ j.val ∧ r = .of i * .of j * (.of j * .of i)⁻¹)}

/-- The braid group on `n` strands, given by generators and relations [EGNO, Example 8.2.4]. For `n ≤ 1` it is
trivial. -/
def BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)

instance (n : ℕ) : Group (BraidGroup n) := inferInstanceAs (Group (PresentedGroup _))

namespace BraidGroup

variable {n : ℕ}

/-- The generator `σ_{i+1}` of `B_n` for `i < n - 1`, and `1` otherwise. -/
def σ (n : ℕ) (i : ℕ) : BraidGroup n :=
  if h : i < n - 1 then PresentedGroup.of (⟨i, h⟩ : Fin (n - 1)) else 1

theorem σ_far {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n - 1) : σ n i * σ n j = σ n j * σ n i := by
  have hi : i < n - 1 := by omega
  simp only [σ, hi, hj, ↓reduceDIte, PresentedGroup.of]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr ⟨hij, rfl⟩⟩

theorem σ_adj {i : ℕ} (hi : i + 1 < n - 1) :
    σ n i * σ n (i + 1) * σ n i = σ n (i + 1) * σ n i * σ n (i + 1) := by
  have hi' : i < n - 1 := by omega
  simp only [σ, hi, hi', ↓reduceDIte, PresentedGroup.of]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨⟨i, hi'⟩, ⟨i + 1, hi⟩, Or.inl ⟨rfl, rfl⟩⟩

variable {G : Type*} [Group G]

/-- The group morphism `B_n → G` sending `σ_{i+1}` to `s i`, for elements satisfying the braid relations. -/
def lift (s : ℕ → G) (hfar : ∀ i j, i + 2 ≤ j → j < n - 1 → s i * s j = s j * s i)
    (hadj : ∀ i, i + 1 < n - 1 → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => s i) (by
    rintro r ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · obtain ⟨j, hj⟩ := j
      simp only at h
      subst h
      rw [map_mul, map_inv, mul_inv_eq_one]
      simpa using hadj i hj
    · rw [map_mul, map_inv, mul_inv_eq_one]
      simpa using hfar i j h j.2)

theorem lift_σ (s : ℕ → G) hfar hadj {i : ℕ} (hi : i < n - 1) :
    lift (n := n) s hfar hadj (σ n i) = s i := by
  simp only [σ, hi, ↓reduceDIte, lift]
  exact PresentedGroup.toGroup.of _

/-! ### Words in braid generators -/

variable (s : ℕ → G)

/-- The product `s 0 * s 1 * ⋯ * s (p - 1)`. -/
def prodUp : ℕ → G
  | 0 => 1
  | p + 1 => prodUp p * s p

/-- The product `s (a + l - 1) * ⋯ * s (a + 1) * s a`. -/
def prodDown (a : ℕ) : ℕ → G
  | 0 => 1
  | l + 1 => s (a + l) * prodDown a l

variable {s}

theorem prodUp_congr {t : ℕ → G} {p : ℕ} (h : ∀ i < p, s i = t i) : prodUp s p = prodUp t p := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [prodUp, ih (fun i hi => h i (by omega)), h p (by omega)]

theorem prodDown_congr {t : ℕ → G} {a l : ℕ} (h : ∀ i < a + l, s i = t i) :
    prodDown s a l = prodDown t a l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [prodDown, ih (fun i hi => h i (by omega)), h (a + l) (by omega)]

theorem map_prodUp {H : Type*} [Group H] (f : G →* H) (p : ℕ) :
    f (prodUp s p) = prodUp (fun i => f (s i)) p := by
  induction p with
  | zero => simp [prodUp]
  | succ p ih => simp [prodUp, ih]

theorem map_prodDown {H : Type*} [Group H] (f : G →* H) (a l : ℕ) :
    f (prodDown s a l) = prodDown (fun i => f (s i)) a l := by
  induction l with
  | zero => simp [prodDown]
  | succ l ih => simp [prodDown, ih]

theorem prodDown_succ' (a l : ℕ) : prodDown s a (l + 1) = prodDown s (a + 1) l * s a := by
  induction l with
  | zero => simp [prodDown]
  | succ l ih =>
    rw [prodDown, ih, prodDown, mul_assoc, show a + (l + 1) = a + 1 + l by omega]

section Relations

variable {m : ℕ} (hfar : ∀ i j, i + 2 ≤ j → j < m → s i * s j = s j * s i)
  (hadj : ∀ i, i + 1 < m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
include hfar

theorem commute_prodUp {p q : ℕ} (hpq : p + 1 ≤ q) (hq : q < m) : Commute (s q) (prodUp s p) := by
  induction p with
  | zero => exact Commute.one_right _
  | succ p ih => exact (ih (by omega)).mul_right (hfar p q (by omega) hq).symm

theorem commute_prodDown {a l q : ℕ} (h : a + l + 1 ≤ q) (hq : q < m) :
    Commute (s q) (prodDown s a l) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ l ih =>
    exact (show Commute (s q) (s (a + l)) from (hfar (a + l) q (by omega) hq).symm).mul_right
      (ih (by omega))

include hadj

/-- Conjugation by `s 0 * ⋯ * s (p - 1)` shifts the generators. -/
theorem mul_prodUp {j p : ℕ} (hjp : j + 2 ≤ p) (hp : p ≤ m) :
    s (j + 1) * prodUp s p = prodUp s p * s j := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_or_ge (j + 2) (p + 1) with h | h
    · rw [prodUp, ← mul_assoc, ih (by omega) (by omega), mul_assoc, mul_assoc,
        hfar j p (by omega) (by omega)]
    · obtain rfl : p = j + 1 := by omega
      rw [prodUp, prodUp, ← mul_assoc, ← mul_assoc,
        (commute_prodUp hfar (p := j) (q := j + 1) le_rfl (by omega)).eq, mul_assoc, mul_assoc,
        ← mul_assoc (s (j + 1)), ← hadj j (by omega)]
      simp only [mul_assoc]

theorem prodDown_mul_prodUp {a l p : ℕ} (h : a + l + 1 ≤ p) (hp : p ≤ m) :
    prodDown s (a + 1) l * prodUp s p = prodUp s p * prodDown s a l := by
  induction l with
  | zero => simp [prodDown]
  | succ l ih =>
    rw [prodDown, prodDown, mul_assoc, ih (by omega), ← mul_assoc,
      show a + 1 + l = a + l + 1 by omega, mul_prodUp hfar hadj (by omega) hp, mul_assoc]

/-- The powers of `s 0 * ⋯ * s M` in terms of those of `s 0 * ⋯ * s (M - 1)`. -/
theorem prodUp_pow {M : ℕ} (hm : m = M + 1) :
    ∀ k a, a + k = M + 1 → prodUp s (M + 1) ^ k = prodUp s M ^ k * prodDown s a k := by
  subst hm
  intro k
  induction k with
  | zero => simp [prodDown]
  | succ k ih =>
    intro a hak
    rw [pow_succ, ih (a + 1) (by omega), pow_succ, mul_assoc, mul_assoc]
    congr 1
    rw [prodUp]
    rcases k with _ | k
    · obtain rfl : a = M := by omega
      simp [prodDown]
    · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
      have hM : a + 1 + k = N + 1 := by omega
      rw [prodDown, hM, prodDown, prodDown, show a + (k + 1) = N + 1 by omega,
        show a + k = N by omega]
      rw [mul_assoc, ← mul_assoc (prodDown s (a + 1) k),
        prodDown_mul_prodUp hfar hadj (show a + k + 1 ≤ N + 1 by omega) (by omega),
        mul_assoc, (commute_prodDown hfar (q := N + 1) (show a + k + 1 ≤ N + 1 by omega) (by omega)).eq.symm]
      rw [prodUp, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (commute_prodUp hfar (p := N) (q := N + 1) le_rfl (by omega)).eq,
        mul_assoc (prodUp s N), mul_assoc (prodUp s N), ← mul_assoc (s (N + 1)),
        ← hadj N (by omega)]
      simp only [mul_assoc]

/-- The full twist: `(s 0 ⋯ s M)^{M+2} = (s 0 ⋯ s (M-1))^{M+1} (s M ⋯ s 0) (s 0 ⋯ s M)`. -/
theorem prodUp_pow_succ {M : ℕ} (hm : m = M + 1) :
    prodUp s (M + 1) ^ (M + 2) = prodUp s M ^ (M + 1) * prodDown s 0 (M + 1) * prodUp s (M + 1) := by
  rw [pow_succ, prodUp_pow hfar hadj hm (M + 1) 0 (by omega)]

end Relations

/-- The full twist `(σ_1 ⋯ σ_{n-1})^n` in `B_n`. -/
def fullTwist (n : ℕ) : BraidGroup n := prodUp (σ n) (n - 1) ^ n

end BraidGroup

/-! ### Tensor powers -/

section Braided

open BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The left-bracketed tensor power: `P_0 = 𝟙`, `P_1 = X` and `P_n = P_{n-1} ⊗ X`. -/
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => X
  | n + 2 => tensorPow X (n + 1) ⊗ X

/-- The tensor power `f^{⊗n} : P_n → P_n` of an endomorphism `f` of `X`. -/
def tensorPowHom {X : C} (f : X ⟶ X) : (n : ℕ) → (tensorPow X n ⟶ tensorPow X n)
  | 0 => 𝟙 _
  | 1 => f
  | n + 2 => tensorPowHom f (n + 1) ⊗ₘ f

/-- The crossing of the last two factors of `P_{n+2} = P_{n+1} ⊗ X`: it is `c_{X,X}` for `n = 0` and
`a⁻¹ ∘ (id ⊗ c_{X,X}) ∘ a` with `a = a_{P_n,X,X}` otherwise. -/
def lastCrossing (X : C) : (n : ℕ) → (tensorPow X (n + 2) ≅ tensorPow X (n + 2))
  | 0 => β_ X X
  | n + 1 => α_ (tensorPow X (n + 1)) X X ≪≫ whiskerLeftIso _ (β_ X X) ≪≫ (α_ _ X X).symm

/-- The morphism `Aut(P_{n+1}) → Aut(P_{n+2})`, `g ↦ g ⊗ id_X`. -/
def whiskerAut (X : C) (n : ℕ) : Aut (tensorPow X (n + 1)) →* Aut (tensorPow X (n + 2)) where
  toFun g := .of (whiskerRightIso g.asIso X)
  map_one' := by ext1; ext1; exact id_whiskerRight _ _
  map_mul' g h := by ext1; ext1; exact comp_whiskerRight _ _ _

omit [BraidedCategory C] in
theorem whiskerAut_hom (X : C) {n : ℕ} (g : Aut (tensorPow X (n + 1))) :
    (whiskerAut X n g).asIso.hom = g.asIso.hom ▷ X := rfl

/-- The crossing `γ_i` of the factors `i + 1` and `i + 2` of `P_n`, for `i < n - 1`, and the identity otherwise.
It is `γ_i ⊗ id_X` for `i < n - 2` and `lastCrossing` for `i = n - 2`. -/
def braidGenerator (X : C) : (n : ℕ) → ℕ → Aut (tensorPow X n)
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, i =>
    if i < n then whiskerAut X n (braidGenerator X (n + 1) i)
    else if i = n then .of (lastCrossing X n) else 1

theorem braidGenerator_of_lt (X : C) {n i : ℕ} (h : i < n) :
    braidGenerator X (n + 2) i = whiskerAut X n (braidGenerator X (n + 1) i) := by
  simp [braidGenerator, h]

theorem braidGenerator_last (X : C) (n : ℕ) : braidGenerator X (n + 2) n = .of (lastCrossing X n) := by
  simp [braidGenerator]

/-- The Yang–Baxter equation in the form of the braid relation on `(X ⊗ X) ⊗ X`. -/
theorem yangBaxter_braid (X : C) :
    (β_ X X).hom ▷ X ≫ ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ≫ (β_ X X).hom ▷ X =
      ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ≫ (β_ X X).hom ▷ X ≫
        ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) := by
  have h := BraidedCategory.yang_baxter' X X X
  calc _ = (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom) ⊗≫ 𝟙 _ := h
    _ = _ := by monoidal

/-- The Yang–Baxter equation in the form of the braid relation on `((Q ⊗ X) ⊗ X) ⊗ X`. -/
theorem yangBaxter_braid_whisker (Q X : C) :
    ((α_ Q X X).hom ≫ Q ◁ (β_ X X).hom ≫ (α_ Q X X).inv) ▷ X ≫
        ((α_ (Q ⊗ X) X X).hom ≫ (Q ⊗ X) ◁ (β_ X X).hom ≫ (α_ (Q ⊗ X) X X).inv) ≫
          ((α_ Q X X).hom ≫ Q ◁ (β_ X X).hom ≫ (α_ Q X X).inv) ▷ X =
      ((α_ (Q ⊗ X) X X).hom ≫ (Q ⊗ X) ◁ (β_ X X).hom ≫ (α_ (Q ⊗ X) X X).inv) ≫
        ((α_ Q X X).hom ≫ Q ◁ (β_ X X).hom ≫ (α_ Q X X).inv) ▷ X ≫
          ((α_ (Q ⊗ X) X X).hom ≫ (Q ⊗ X) ◁ (β_ X X).hom ≫ (α_ (Q ⊗ X) X X).inv) := by
  have h := BraidedCategory.yang_baxter' X X X
  calc _ = 𝟙 (((Q ⊗ X) ⊗ X) ⊗ X) ⊗≫
          Q ◁ ((β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ⊗≫ 𝟙 (((Q ⊗ X) ⊗ X) ⊗ X) := by
        monoidal
    _ = 𝟙 (((Q ⊗ X) ⊗ X) ⊗ X) ⊗≫
          Q ◁ (𝟙 _ ⊗≫ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom) ⊗≫ 𝟙 _) ⊗≫
            𝟙 (((Q ⊗ X) ⊗ X) ⊗ X) := by rw [h]
    _ = _ := by monoidal

/-- The braid relation for the last two crossings. -/
theorem lastCrossing_braid (X : C) (n : ℕ) :
    (lastCrossing X n).hom ▷ X ≫ (lastCrossing X (n + 1)).hom ≫ (lastCrossing X n).hom ▷ X =
      (lastCrossing X (n + 1)).hom ≫ (lastCrossing X n).hom ▷ X ≫ (lastCrossing X (n + 1)).hom := by
  rcases n with _ | n
  · exact yangBaxter_braid X
  · exact yangBaxter_braid_whisker (tensorPow X (n + 1)) X

/-- A crossing of the last two factors commutes with endomorphisms of the remaining ones. -/
theorem whiskerRight_whiskerRight_comm (X : C) {Y : C} (g : Y ⟶ Y) :
    (g ▷ X) ▷ X ≫ (α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv =
      ((α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv) ≫ (g ▷ X) ▷ X := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp

theorem braidGenerator_far (X : C) :
    ∀ n i j : ℕ, i + 2 ≤ j → j < n - 1 →
      braidGenerator X n i * braidGenerator X n j = braidGenerator X n j * braidGenerator X n i
  | 0, _, _, _, hj => by omega
  | 1, _, _, _, hj => by omega
  | n + 2, i, j, hij, hj => by
    rcases Nat.lt_or_ge j n with h | h
    · rw [braidGenerator_of_lt X h, braidGenerator_of_lt X (show i < n by omega), ← map_mul, ← map_mul,
        braidGenerator_far X (n + 1) i j hij (by omega)]
    · obtain rfl : j = n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [braidGenerator_last, braidGenerator_of_lt X (show i < k + 2 by omega),
        braidGenerator_of_lt X (show i < k + 1 by omega)]
      ext1; ext1
      exact (whiskerRight_whiskerRight_comm X (braidGenerator X (k + 2) i).asIso.hom).symm

theorem braidGenerator_adj (X : C) :
    ∀ n i : ℕ, i + 1 < n - 1 →
      braidGenerator X n i * braidGenerator X n (i + 1) * braidGenerator X n i =
        braidGenerator X n (i + 1) * braidGenerator X n i * braidGenerator X n (i + 1)
  | 0, _, hi => by omega
  | 1, _, hi => by omega
  | n + 2, i, hi => by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [braidGenerator_of_lt X h, braidGenerator_of_lt X (show i < n by omega), ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, braidGenerator_adj X (n + 1) i (by omega)]
    · obtain rfl : n = i + 1 := by omega
      rw [braidGenerator_last, braidGenerator_of_lt X (show i < i + 1 by omega), braidGenerator_last]
      ext1; ext1
      simp only [Aut.mul_asIso, Iso.trans_hom, whiskerAut_hom]
      exact lastCrossing_braid X i

/-! ### The braid group action -/

/-- The action of `B_n` on `P_n`: the generator `σ_{i+1}` acts by `braidGenerator X n i`. Since multiplication in
`Aut` is composition, `σ_{i₁} ⋯ σ_{iₖ}` acts by `γ_{i₁} ∘ ⋯ ∘ γ_{iₖ}`. For a strict category this is the action
of [EGNO, Remark 8.2.5]. -/
def braidAction (X : C) (n : ℕ) : BraidGroup n →* Aut (tensorPow X n) :=
  BraidGroup.lift (braidGenerator X n) (braidGenerator_far X n) (braidGenerator_adj X n)

theorem braidAction_σ (X : C) {n i : ℕ} (hi : i < n - 1) :
    braidAction X n (BraidGroup.σ n i) = braidGenerator X n i :=
  BraidGroup.lift_σ _ _ _ hi

/-! ### The full twist -/

open BraidGroup

/-- The isomorphism `X ⊗ P_{m+1} ≅ P_{m+2}` made of associators. -/
def rotationAssoc (X : C) : (m : ℕ) → (X ⊗ tensorPow X (m + 1) ≅ tensorPow X (m + 2))
  | 0 => Iso.refl _
  | m + 1 => (α_ X (tensorPow X (m + 1)) X).symm ≪≫ whiskerRightIso (rotationAssoc X m) X

theorem prodUp_braidGenerator_succ (X : C) (m : ℕ) :
    prodUp (braidGenerator X (m + 2)) m = whiskerAut X m (prodUp (braidGenerator X (m + 1)) m) := by
  rw [map_prodUp]
  exact prodUp_congr fun i hi => braidGenerator_of_lt X hi

theorem prodDown_braidGenerator_succ (X : C) (m : ℕ) :
    prodDown (braidGenerator X (m + 2)) 0 m =
      whiskerAut X m (prodDown (braidGenerator X (m + 1)) 0 m) := by
  rw [map_prodDown]
  exact prodDown_congr fun i hi => braidGenerator_of_lt X (by omega)

/-- `σ_1 ⋯ σ_{n-1}` acts on `P_n = P_{n-1} ⊗ X` by `c_{P_{n-1},X}` followed by associators. -/
theorem prodUp_braidGenerator (X : C) (m : ℕ) :
    (prodUp (braidGenerator X (m + 2)) (m + 1)).asIso.hom =
      (β_ (tensorPow X (m + 1)) X).hom ≫ (rotationAssoc X m).hom := by
  induction m with
  | zero =>
    simp only [prodUp, one_mul, braidGenerator_last]
    exact (Category.comp_id _).symm
  | succ m ih =>
    rw [prodUp, prodUp_braidGenerator_succ, braidGenerator_last]
    simp only [Aut.mul_asIso, Iso.trans_hom, whiskerAut_hom, ih]
    simp [lastCrossing, rotationAssoc, tensorPow]
    rfl

/-- `σ_{n-1} ⋯ σ_1` acts on `P_n = P_{n-1} ⊗ X` by associators followed by `c_{X,P_{n-1}}`. -/
theorem prodDown_braidGenerator (X : C) (m : ℕ) :
    (prodDown (braidGenerator X (m + 2)) 0 (m + 1)).asIso.hom =
      (rotationAssoc X m).inv ≫ (β_ X (tensorPow X (m + 1))).hom := by
  induction m with
  | zero =>
    simp only [prodDown, mul_one, zero_add, braidGenerator_last]
    exact (Category.id_comp _).symm
  | succ m ih =>
    rw [prodDown, prodDown_braidGenerator_succ, zero_add, braidGenerator_last]
    simp only [Aut.mul_asIso, Iso.trans_hom, whiskerAut_hom, ih]
    simp [lastCrossing, rotationAssoc, tensorPow]
    rfl

variable [TwistStructure C]

theorem fullTwist_step (X Y : C) (r : X ⊗ Y ≅ Y ⊗ X) (f : Y ⟶ Y) :
    ((β_ Y X).hom ≫ r.hom) ≫ (r.inv ≫ (β_ X Y).hom) ≫ (f ≫ (twist Y).hom) ▷ X =
      (f ⊗ₘ (twist X).inv) ≫ (twist (Y ⊗ X)).hom := by
  rw [twist_tensor, braiding_naturality_assoc, braiding_naturality_assoc, tensorHom_comp_tensorHom]
  simp [tensorHom_id]

theorem twist_tensorUnit : (twist (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h1 : ((twist (𝟙_ C)).hom ⊗ₘ (twist (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom =
      (λ_ _).hom ≫ (twist (𝟙_ C)).hom ≫ (twist (𝟙_ C)).hom := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, unitors_equal,
      rightUnitor_naturality, Category.assoc]
  have h := twist_naturality (λ_ (𝟙_ C)).hom
  rw [twist_tensor, hβ, Category.id_comp, Category.id_comp, h1, cancel_epi] at h
  rw [← cancel_mono (twist (𝟙_ C)).hom, Category.id_comp]
  exact h.symm

theorem prodUp_pow_braidGenerator (X : C) (n : ℕ) :
    (prodUp (braidGenerator X (n + 1)) n ^ (n + 1)).asIso.hom =
      tensorPowHom (twist X).inv (n + 1) ≫ (twist (tensorPow X (n + 1))).hom := by
  induction n with
  | zero =>
    simp only [prodUp, pow_one, zero_add]
    exact (twist X).inv_hom_id.symm
  | succ M ih =>
    rw [prodUp_pow_succ (m := M + 1) (braidGenerator_far X (M + 2)) (braidGenerator_adj X (M + 2)) rfl,
      prodUp_braidGenerator_succ, ← map_pow]
    simp only [Aut.mul_asIso, Iso.trans_hom, whiskerAut_hom, ih, prodUp_braidGenerator,
      prodDown_braidGenerator]
    exact fullTwist_step X (tensorPow X (M + 1)) (rotationAssoc X M) (tensorPowHom (twist X).inv (M + 1))

/-- The full twist `(σ_1 ⋯ σ_{n-1})^n` acts on `P_n` by `θ_{P_n} ∘ (θ_X^{-1})^{⊗n}`, for a twist `θ`
[EGNO, Definition 8.10.1]. -/
theorem braidAction_fullTwist (X : C) (n : ℕ) :
    (braidAction X n (fullTwist n)).asIso.hom =
      tensorPowHom (twist X).inv n ≫ (twist (tensorPow X n)).hom := by
  rw [fullTwist, map_pow, map_prodUp, prodUp_congr (t := braidGenerator X n) fun i hi => braidAction_σ X hi]
  rcases n with _ | n
  · rw [pow_zero]
    show 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ (twist (𝟙_ C)).hom
    rw [twist_tensorUnit, Category.comp_id]
  · exact prodUp_pow_braidGenerator X n

end Braided

/-! ### The representation on spaces of morphisms -/

section Linear

open BraidGroup

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The representation of `B_n` on `Hom(T, P_n)` by postcomposition with `braidAction`. -/
def braidRepresentation (X T : C) (n : ℕ) : Representation k (BraidGroup n) (T ⟶ tensorPow X n) where
  toFun g := Linear.rightComp k T (braidAction X n g).asIso.hom
  map_one' := by ext f; simp [Linear.rightComp]
  map_mul' g h := by ext f; simp [Linear.rightComp]

theorem braidRepresentation_apply (X T : C) (n : ℕ) (g : BraidGroup n) (f : T ⟶ tensorPow X n) :
    braidRepresentation k X T n g f = f ≫ (braidAction X n g).asIso.hom := rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [BraidedCategory C] in
theorem tensorPowHom_smul_id (X : C) (c : k) :
    ∀ n : ℕ, tensorPowHom (c • 𝟙 X) n = c ^ n • 𝟙 (tensorPow X n)
  | 0 => by simp [tensorPowHom]
  | 1 => by rw [pow_one]; rfl
  | n + 2 => by
    rw [tensorPowHom, tensorPowHom_smul_id X c (n + 1), tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, pow_succ, mul_comm]
    rfl

variable [TwistStructure C] {k}

/-- If the twists of `T` and `X` are the scalars `t` and `x`, then the full twist `(σ_1 ⋯ σ_{n-1})^n` acts on
`Hom(T, P_n)` by `t x^{-n}`. -/
theorem fullTwist_smul {T X : C} {t : k} {x : kˣ} (ht : (twist T).hom = t • 𝟙 T)
    (hx : (twist X).hom = (x : k) • 𝟙 X) (n : ℕ) (f : T ⟶ tensorPow X n) :
    braidRepresentation k X T n (fullTwist n) f = (t * ((x⁻¹ : kˣ) : k) ^ n) • f := by
  have hx' : (twist X).inv = ((x⁻¹ : kˣ) : k) • 𝟙 X := by
    apply Iso.inv_ext
    rw [hx, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  rw [braidRepresentation_apply, braidAction_fullTwist, hx', tensorPowHom_smul_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, twist_naturality, ht, Linear.smul_comp, Category.id_comp, smul_smul,
    mul_comm]

end Linear

end TensorCategory
