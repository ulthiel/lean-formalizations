/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
module

public import Ulthiel.SymplecticReflectionGroup.Classification.RankTwoDicyclic

/-!
# Taylor's groups `G(D_m, C_ℓ, ψ_r)`

Taylor parametrizes the imprimitive groups of rank two with `K = D_m` and `H = C_ℓ` cyclic,
`2m = nℓ`, by Cohen's groups `G(D_m, C_ℓ, ψ_r)`, where `ψ_r` is the automorphism of `D_m / C_ℓ`
with `ψ_r(Hx) = Hx^r` and `ψ_r(Hy) = Hy⁻¹` [Tay26, Definition 4.13]. By [Tay26, Theorem 4.14],
such a group is a reflection group if and only if, up to conjugacy, `r = 1` or `1 < r ≤ n/2`,
and `gcd(r, n) = gcd(κ, ν) = 1` for `κ = n / gcd(n, r + 1)` and `ν = n / gcd(n, r - 1)`.

This file compares these groups with Waldron's groups `G_m(a, b, n)` of the classification:
the group of pairs of `G(D_m, C_ℓ, ψ_r)` is that of `G_m(a, b, n)` whenever `n ∣ a(r + 1)`,
`n ∣ b(r - 1)` and `gcd(a, b) = 1` (`mem_taylorPairs_iff`). Taylor's conditions give such
`a = κ` and `b = ν` satisfying the conditions of the classification (`taylor_params`), and
conversely every group `G_m(a, b, n)` of the classification arises from some `r` satisfying
Taylor's conditions (`exists_taylor_param`).

For example, the group `G(D_12, 1, ψ_7)` of the row `G(D_m, 1, ψ_r)`, `r ≠ 1`, of
[Tay26, Table 5] is `G_12(3, 4, 24)`, a symplectic reflection group which is not complex
(`taylorPairs_twelve`).

So the list of `SymplecticReflectionGroup.cohen_rankTwo` agrees with Taylor's revision of Cohen's
Table I for `K = D_m` [Tay26, Table 5]. No other file depends on this comparison.

## References

* [Tay26] D. E. Taylor, *Systems of imprimitivity for rank two quaternionic reflection groups*,
  J. London Math. Soc. 114 (2026), e70751; arXiv:2510.22134.
-/

@[expose] public section

open Module End Submodule UnitaryGroup Quaternion

namespace SymplecticReflectionGroup

section Taylor

variable {m : ℕ}

/-- **Taylor's group `G(D_m, C_ℓ, ψ_r)`** [Tay26, Definition 4.13], for `2m = nℓ`, as a set of
pairs, with `x = ω` and `y = k`: the pairs `(x, y) ∈ D_m × D_m` with `yH = ψ_r(xH)`, where
`H = ⟨ω^n⟩` and `ψ_r(ω^i) = ω^(ri)`, `ψ_r(ω^i k) = ω^(ri) k⁻¹ = ω^(ri + m) k`. -/
def taylorPairs (m n : ℕ) (r : ℤ) : Set (ℍˣ × ℍˣ) :=
  {p | ∃ i j : ℤ, (n : ℤ) ∣ j - r * i ∧
    (p = (ωD m ^ i, ωD m ^ j) ∨ p = (ωD m ^ i * kD, ωD m ^ (j + m) * kD))}

/-- **Taylor's groups are Waldron's groups.** If `n ∣ a(r + 1)`, `n ∣ b(r - 1)` and
`gcd(a, b) = 1`, the pairs of `G(D_m, C_ℓ, ψ_r)` are those of `G_m(a, b, n)`. -/
theorem mem_taylorPairs_iff (hm : 0 < m) {a b n : ℕ} {r : ℤ} (hbm : b ∣ m)
    (hab : Nat.Coprime a b) (ha : (n : ℤ) ∣ a * (r + 1)) (hb : (n : ℤ) ∣ b * (r - 1))
    (p : ℍˣ × ℍˣ) : p ∈ dicPairs m a b n ↔ p ∈ taylorPairs m n r := by
  constructor
  · intro hp
    obtain ⟨i, j, ⟨x, y, z, w, h1, h2⟩, hp⟩ := mem_dicPairs_cases hm hbm hp
    refine ⟨i, j, ?_, hp⟩
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨-(x * c) - y * d + w - r * z, by
      rw [h1, h2]; linear_combination (-x) * hc - y * hd⟩
  · rintro ⟨i, j, hij, hp⟩
    -- `i = x a + y b` by Bézout, and then `j ≡ -x a + y b (mod n)`.
    obtain ⟨u, v, huv⟩ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    set x := u * i
    set y := v * i
    have hi : i = x * a + y * b := by rw [← one_mul i, ← huv]; ring
    obtain ⟨t, ht⟩ : (n : ℤ) ∣ j - (-(x * a) + y * b) := by
      have : j - (-(x * a) + y * b) = (j - r * i) + x * (a * (r + 1)) + y * (b * (r - 1)) := by
        rw [hi]; ring
      rw [this]
      exact dvd_add (dvd_add hij (dvd_mul_of_dvd_right ha _)) (dvd_mul_of_dvd_right hb _)
    have hj : j = -(x * a) + y * b + t * n := by linear_combination ht
    have h2m : 0 < 2 * m := by omega
    have hA : (ωD m ^ (a : ℤ), ωD m ^ (-(a : ℤ))) ∈ dicPairs m a b n := by
      have h : (ωD m ^ a, (ωD m ^ a)⁻¹) ∈ dicPairs m a b n := dicGens_mem₁
      simpa [zpow_neg] using h
    have hF : (ωD m ^ (b : ℤ), ωD m ^ (b : ℤ)) ∈ dicPairs m a b n := by
      have h := dicGens_mem_F (m := m) (a := a) (b := b) (r := n) hm (one_mem (cyclicQ (2 * m)))
      rw [one_mul] at h
      have h' : (ωD m ^ b, ωD m ^ b) ∈ dicPairs m a b n := h
      simpa using h'
    have hN : ((1 : ℍˣ), ωD m ^ (n : ℤ)) ∈ dicPairs m a b n := by
      have h : ((1 : ℍˣ), ωD m ^ n) ∈ dicPairs m a b n := dicGens_mem₅
      simpa using h
    have hrot : (ωD m ^ i, ωD m ^ j) ∈ dicPairs m a b n := by
      have := (dicPairs m a b n).mul_mem ((dicPairs m a b n).mul_mem
        ((dicPairs m a b n).zpow_mem hA x) ((dicPairs m a b n).zpow_mem hF y))
        ((dicPairs m a b n).zpow_mem hN t)
      convert this using 1
      simp only [Prod.pow_mk, Prod.mk_mul_mk, ← zpow_mul, ← zpow_add, one_zpow, mul_one]
      rw [hi, hj]
      congr 2 <;> ring
    rcases hp with rfl | rfl
    · exact hrot
    · have hk : (kD, ωD m ^ (m : ℤ) * kD) ∈ dicPairs m a b n := by
        have := dicGens_mem₂ (m := m) (a := a) (b := b) (r := n) (l := kD)
        have hinv := inv_ωD_zpow_mul_kD hm 0
        simp only [zpow_zero, one_mul, zero_add] at hinv
        rwa [hinv] at this
      have := (dicPairs m a b n).mul_mem hrot hk
      convert this using 1
      simp only [Prod.mk_mul_mk, ← mul_assoc, ← zpow_add]

/-! ### Taylor's conditions and the conditions of the classification -/

/-- If `n ∣ a c`, then `n / gcd(n, c) ∣ a`. -/
theorem div_gcd_dvd_of_dvd_mul {n a c : ℕ} (hn : 0 < n) (h : n ∣ a * c) : n / Nat.gcd n c ∣ a := by
  have hg : 0 < Nat.gcd n c := Nat.gcd_pos_of_pos_left _ hn
  have hcop := Nat.coprime_div_gcd_div_gcd (m := n) (n := c) hg
  refine hcop.dvd_of_dvd_mul_right ?_
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  have h1 : n / Nat.gcd n c * Nat.gcd n c = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n c)
  have h2 : c / Nat.gcd n c * Nat.gcd n c = c := Nat.div_mul_cancel (Nat.gcd_dvd_right n c)
  apply Nat.eq_of_mul_eq_mul_right hg
  calc a * (c / Nat.gcd n c) * Nat.gcd n c = a * c := by rw [mul_assoc, h2]
    _ = n * d := hd
    _ = n / Nat.gcd n c * d * Nat.gcd n c := by rw [mul_right_comm, h1]

/-- `n ∣ (n / gcd(n, c)) c`. -/
theorem dvd_div_gcd_mul (n c : ℕ) : n ∣ n / Nat.gcd n c * c := by
  obtain ⟨e, he⟩ := Nat.gcd_dvd_right n c
  refine ⟨e, ?_⟩
  calc n / Nat.gcd n c * c = n / Nat.gcd n c * (Nat.gcd n c * e) := by rw [← he]
    _ = n * e := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left n c)]


/-- **Taylor's conditions give the conditions of the classification** [Tay26, Theorem 4.14]. Let
`n ∣ 2m`, `1 ≤ r`, `gcd(r, n) = 1`, and `gcd(κ, ν) = 1` for `κ = n / gcd(n, r + 1)` and
`ν = n / gcd(n, r - 1)`. Then `n ∣ κ(r + 1)`, `n ∣ ν(r - 1)`, `κ` and `ν` divide `m`, and
`n = 2κν`, or `n = κν` with `κν` odd. So `G(D_m, C_ℓ, ψ_r)` is `G_m(κ, ν, n)`. -/
theorem taylor_params {n r : ℕ} (hn : 0 < n) (hnm : n ∣ 2 * m) (hr : 1 ≤ r)
    (hrn : Nat.Coprime r n)
    (hκν : Nat.Coprime (n / Nat.gcd n (r + 1)) (n / Nat.gcd n (r - 1))) :
    ((n : ℤ) ∣ (n / Nat.gcd n (r + 1) : ℕ) * ((r : ℤ) + 1)) ∧
    ((n : ℤ) ∣ (n / Nat.gcd n (r - 1) : ℕ) * ((r : ℤ) - 1)) ∧
    n / Nat.gcd n (r + 1) ∣ m ∧ n / Nat.gcd n (r - 1) ∣ m ∧
    (n = 2 * (n / Nat.gcd n (r + 1) * (n / Nat.gcd n (r - 1))) ∨
      (n = n / Nat.gcd n (r + 1) * (n / Nat.gcd n (r - 1)) ∧
        Odd (n / Nat.gcd n (r + 1) * (n / Nat.gcd n (r - 1))))) := by
  set gp := Nat.gcd n (r + 1)
  set gm := Nat.gcd n (r - 1)
  set κ := n / gp
  set ν := n / gm
  have hgp : gp ∣ n := Nat.gcd_dvd_left n (r + 1)
  have hgm : gm ∣ n := Nat.gcd_dvd_left n (r - 1)
  have hκg : κ * gp = n := Nat.div_mul_cancel hgp
  have hνg : ν * gm = n := Nat.div_mul_cancel hgm
  have hκn : κ ∣ n := Dvd.intro _ hκg
  have hνn : ν ∣ n := Dvd.intro _ hνg
  have hdp : n ∣ κ * (r + 1) := dvd_div_gcd_mul n (r + 1)
  have hdm : n ∣ ν * (r - 1) := dvd_div_gcd_mul n (r - 1)
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by rw [Nat.cast_sub hr]; rfl
  -- If `n` is even, then `r` is odd and `gcd(n, r ± 1)` is even.
  have heven : 2 ∣ n → 2 ∣ gp ∧ 2 ∣ gm := by
    intro h2
    have hro : ¬ 2 ∣ r := fun h => by
      have := Nat.dvd_gcd h h2
      rw [hrn.gcd_eq_one] at this
      omega
    exact ⟨Nat.dvd_gcd h2 (by omega), Nat.dvd_gcd h2 (by omega)⟩
  -- `κ` and `ν` divide `m`.
  have hdvdm : ∀ {c g : ℕ}, c * g = n → (2 ∣ n → 2 ∣ g) → c ∣ m := by
    intro c g hcg hg
    by_cases h2 : 2 ∣ n
    · obtain ⟨g', rfl⟩ := hg h2
      have hc2 : c * 2 ∣ n := ⟨g', by rw [← hcg]; ring⟩
      have : c * 2 ∣ 2 * m := hc2.trans hnm
      rw [mul_comm c 2] at this
      exact Nat.dvd_of_mul_dvd_mul_left two_pos this
    · have hn2 : Nat.Coprime n 2 :=
        (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr h2))
      exact (Dvd.intro _ hcg).trans (hn2.dvd_of_dvd_mul_left hnm)
  refine ⟨by exact_mod_cast hdp, by rw [← hr1]; exact_mod_cast hdm,
    hdvdm hκg (fun h => (heven h).1), hdvdm hνg (fun h => (heven h).2), ?_⟩
  -- `κν ∣ n ∣ 2κν`.
  have h1 : κ * ν ∣ n := hκν.mul_dvd_of_dvd_of_dvd hκn hνn
  have h2 : n ∣ 2 * (κ * ν) := by
    have ha : n ∣ κ * ν * (r + 1) := by
      rw [mul_right_comm]; exact hdp.mul_right ν
    have hb : n ∣ κ * ν * (r - 1) := by
      rw [mul_assoc, mul_comm κ, mul_assoc ν]
      exact (hdm.mul_right κ).trans ⟨1, by ring⟩
    have := Nat.dvd_sub ha hb
    rwa [← Nat.mul_sub, show r + 1 - (r - 1) = 2 by omega, mul_comm] at this
  obtain ⟨c, hc⟩ := h1
  have hκν0 : 0 < κ * ν := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hc; omega)
  have hc2 : c ∣ 2 := by
    rw [hc, mul_comm] at h2
    exact Nat.dvd_of_mul_dvd_mul_right hκν0 h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with rfl | rfl
  · right
    rw [mul_one] at hc
    refine ⟨hc, ?_⟩
    rw [← hc, Nat.odd_iff]
    by_contra hodd
    have h2n : 2 ∣ n := by omega
    obtain ⟨hgp2, hgm2⟩ := heven h2n
    -- `gcd(n, r + 1) = ν` and `gcd(n, r - 1) = κ`, both even.
    have hκ0 : 0 < κ := Nat.pos_of_mul_pos_right hκν0
    have hν0 : 0 < ν := Nat.pos_of_mul_pos_left hκν0
    have e1 : gp = ν := Nat.eq_of_mul_eq_mul_left hκ0 (by rw [hκg, hc])
    have e2 : gm = κ := Nat.eq_of_mul_eq_mul_left hν0 (by rw [hνg, hc, mul_comm])
    have := Nat.dvd_gcd (e2 ▸ hgm2) (e1 ▸ hgp2)
    rw [hκν.gcd_eq_one] at this
    omega
  · left; rw [hc, mul_comm]

/-- **The groups of the classification are Taylor's groups.** For `a, b ∣ m` with
`gcd(a, b) = 1` and `n = 2ab`, or `n = ab` with `ab` odd, there is `r ≥ 1` with
`gcd(r, n) = gcd(κ, ν) = 1` such that `G_m(a, b, n)` is `G(D_m, C_ℓ, ψ_r)`, `2m = nℓ`. -/
theorem exists_taylor_param (hm : 0 < m) {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hbm : b ∣ m)
    (hab : Nat.Coprime a b) (hn : n = 2 * (a * b) ∨ (n = a * b ∧ Odd (a * b))) :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.Coprime r n ∧
      Nat.Coprime (n / Nat.gcd n (r + 1)) (n / Nat.gcd n (r - 1)) ∧
      ∀ p, p ∈ dicPairs m a b n ↔ p ∈ taylorPairs m n r := by
  -- Find `r` with `n ∣ a(r + 1)` and `n ∣ b(r - 1)`.
  obtain ⟨r, hr, hra, hrb⟩ : ∃ r : ℕ, 1 ≤ r ∧ n ∣ a * (r + 1) ∧ n ∣ b * (r - 1) := by
    -- `x ≡ b - 1 (mod b)` gives `b ∣ x + 1`.
    have hsucc : ∀ {x : ℕ}, x ≡ b - 1 [MOD b] → b ∣ x + 1 := fun h =>
      Nat.modEq_zero_iff_dvd.mp ((h.add_right 1).trans (by
        rw [Nat.sub_add_cancel hb]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    rcases hn with rfl | ⟨rfl, -⟩
    · obtain ⟨s, hs1, hs2⟩ := Nat.chineseRemainder hab 0 (b - 1)
      refine ⟨2 * s + 1, by omega, ?_, ?_⟩
      · obtain ⟨c, hc⟩ := hsucc hs2
        exact ⟨c, by rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring, hc]; ring⟩
      · obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.mp hs1
        exact ⟨c, by rw [show 2 * s + 1 - 1 = 2 * s by omega, hc]; ring⟩
    · obtain ⟨s, hs1, hs2⟩ := Nat.chineseRemainder hab 1 (b - 1)
      have hab0 : 0 < a * b := Nat.mul_pos ha hb
      have h1 : s + a * b ≡ 1 [MOD a] := by
        unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]; exact hs1
      have h2 : s + a * b ≡ b - 1 [MOD b] := by
        unfold Nat.ModEq; rw [mul_comm, Nat.add_mul_mod_self_left]; exact hs2
      refine ⟨s + a * b, by omega, ?_, ?_⟩
      · obtain ⟨c, hc⟩ := hsucc h2
        exact ⟨c, by rw [hc]; ring⟩
      · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (by omega)).mp h1.symm
        exact ⟨c, by rw [hc]; ring⟩
  have hn0 : 0 < n := by rcases hn with rfl | ⟨rfl, -⟩ <;> positivity
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by rw [Nat.cast_sub hr]; rfl
  refine ⟨r, hr, ?_, ?_, mem_taylorPairs_iff hm hbm hab (by exact_mod_cast hra)
    (by rw [← hr1]; exact_mod_cast hrb)⟩
  · -- A common divisor of `r` and `n` divides `a` and `b`.
    refine Nat.coprime_of_dvd' fun d _ hdr hdn => ?_
    have hda : d ∣ a := by
      have h1 : d ∣ a * (r + 1) := hdn.trans hra
      have h2 : d ∣ a * r := hdr.mul_left a
      have := Nat.dvd_sub h1 h2
      rwa [← Nat.mul_sub, show r + 1 - r = 1 by omega, mul_one] at this
    have hdb : d ∣ b := by
      have h1 : d ∣ b * (r - 1) := hdn.trans hrb
      have h2 : d ∣ b * r := hdr.mul_left b
      have := Nat.dvd_sub h2 h1
      rwa [← Nat.mul_sub, show r - (r - 1) = 1 by omega, mul_one] at this
    exact hab ▸ Nat.dvd_gcd hda hdb
  · exact (hab.coprime_dvd_left (div_gcd_dvd_of_dvd_mul hn0 hra)).coprime_dvd_right
      (div_gcd_dvd_of_dvd_mul hn0 hrb)

/-- Replacing `r` by `n - r` exchanges `a` and `b`: `G(D_m, C_ℓ, ψ_(n-r))` is `G_m(b, a, n)`,
which is conjugate to `G_m(a, b, n)` (`map_dicPairs`). -/
theorem mem_taylorPairs_sub_iff (hm : 0 < m) {a b n : ℕ} {r : ℤ} (ham : a ∣ m)
    (hab : Nat.Coprime a b) (ha : (n : ℤ) ∣ a * (r + 1)) (hb : (n : ℤ) ∣ b * (r - 1))
    (p : ℍˣ × ℍˣ) : p ∈ dicPairs m b a n ↔ p ∈ taylorPairs m n (n - r) := by
  refine mem_taylorPairs_iff hm ham hab.symm ?_ ?_ p
  · obtain ⟨c, hc⟩ := hb
    exact ⟨b - c, by linear_combination (-1 : ℤ) * hc⟩
  · obtain ⟨c, hc⟩ := ha
    exact ⟨a - c, by linear_combination (-1 : ℤ) * hc⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : QuaternionicStructure V}
variable {e₁ e₂ : V} (hfr : J.IsFrame ![e₁, e₂])

include hfr in
/-- **An example from [Tay26, Table 5].** The group `G(D_12, 1, ψ_7)` (`m = 12`, `n = 24`,
`r = 7`) of the row `G(D_m, 1, ψ_r)`, `r ≠ 1`, satisfies the conditions of [Tay26, Theorem 4.14],
with `κ = 3` and `ν = 4`, and it is `G_12(3, 4, 24)`, a symplectic reflection group which is not
complex. -/
theorem taylorPairs_twelve [FiniteDimensional ℂ V] :
    Nat.Coprime 7 24 ∧ Nat.Coprime (24 / Nat.gcd 24 (7 + 1)) (24 / Nat.gcd 24 (7 - 1)) ∧
    (∀ p, p ∈ dicPairs 12 3 4 24 ↔ p ∈ taylorPairs 12 24 7) ∧
    IsSymplecticReflectionGroup J
      (pairGroup J e₁ e₂ (dicPairs 12 3 4 24) (swap_mem_dicPairs 12 3 4 24)) ∧
    ¬ IsComplex J (linMaps (pairGroup J e₁ e₂ (dicPairs 12 3 4 24) (swap_mem_dicPairs 12 3 4 24) :
      Set (V ≃ₗᵢ[ℂ] V))) :=
  ⟨by norm_num, by norm_num,
    mem_taylorPairs_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    dicPairs_proper hfr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) (by norm_num)⟩

end Taylor

end SymplecticReflectionGroup
