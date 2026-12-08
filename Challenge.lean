module

public import Mathlib

/-!
# Lonely runner conjecture (`K = 18` companion theorems): Palomar challenge surface

Statement module (imports Lean core and Mathlib only). Every theorem listed here is proved
unconditionally in `Solution.lean` using only the three standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`),
and zero custom axioms.

Convention: `LRC m` states the lonely runner conjecture for `m` distinct positive integer speeds
(`m + 1` total runners including the stationary runner `0`).

Results on this challenge surface:
1. Tight-orbit polynomial-method theorems for `K = 18` (`tight_18_325` at `Q0 = 325` and
   `tight_18_343` at `Q0 = 343`): for every modulus `Q ≥ Q0` coprime to `19` and every integer tuple
   `x : Fin 18 → ℤ` with `x j ≡ j + 1 (mod Q)` for all `j` and at least one entry not divisible by
   `19`, there exists a real time `t` such that `dist1 (t * x j) ≥ 1 / 19` for every `j`.
2. Prime-count two-layer equivalence (`lrc_pred_prime_iff_heavyPairs`): for every prime `p ≥ 5`,
   `LRC (p - 1)` holds if and only if every heavy pair `(U, W)` (where `U` consists of positive
   integers not divisible by `p` with `(p + 1) / 2 ≤ |U| ≤ p - 2`, and `W` consists of positive
   integers with `1 ≤ |W| ≤ p - 1 - |U|`) admits `x : ℝ` and `j : ℤ` clearing `W` at `x` and `U` at
   `(x + j) / p` to distance at least `1 / p`.
3. Dyadic critical-split theorems (`dyadic_critical_odd_mod4_eq_3`, `dyadic_critical_odd_le_5000`,
   `dyadic_critical_mixed_ge_19`): on the dyadic grid `k / (H * p)` with `H = 2 ^ ⌊log₂ (p - 1)⌋`,
   every critical split `(U, W)` with `|U| = (p + 1) / 2` (positive, coprime to `p`) and
   `|W| ≤ (p - 3) / 2` (positive) admits an integer grid witness `k` clearing both `U` and `p * W`
   to distance at least `1 / p` whenever:
   - `p ≥ 5` is prime with `p ≡ 3 (mod 4)` and all `w ∈ W` are odd; or
   - `p` is any prime with `5 ≤ p ≤ 5000` and all `w ∈ W` are odd; or
   - `p ≥ 19` is prime with `p ≡ 3 (mod 4)` and `4 ∤ w` for all `w ∈ W`.
4. Bounded speeds beyond `2K` (`hasLR_of_prime_offset`, `hasLR_of_two_mul_add_three_prime`,
   `hasLR_punctured_triple_box`):
   - if `1 ≤ c`, `3 * c ≤ K + 1`, and `2 * (K + 1) + c` is prime, then every `K`-element subset of
     `{1, ..., 2 * (K + 1) - 2 * c + 2}` satisfies the lonely runner bound `1 / (K + 1)`;
   - in particular, when `2 * K + 3` is prime, every `K`-element subset of `{1, ..., 2 * K + 2}`
     satisfies the bound `1 / (K + 1)`;
   - when `2 * K + 3` is prime, every `K`-element subset of `{1, ..., 3 * K + 2} \ {2 * K + 3}`
     satisfies the bound `1 / (K + 1)`, and up to `{1, ..., 3 * K + 3} \ {2 * K + 3}` when `K + 1`
     is also prime.
-/

namespace LonelyRunner

/-- Distance `‖x‖` from a real number `x` to the nearest integer. -/
public noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

/-- `LRC m`: every set of `m` distinct positive integer speeds has a lonely time `t` with
`‖t * a‖ ≥ 1 / (m + 1)` for all `a ∈ s`. -/
public def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- Tight-orbit lifting property `Tight K Q0`: for every modulus `Q ≥ Q0` coprime to `K + 1` and
every integer tuple `x : Fin K → ℤ` satisfying `x j ≡ j + 1 (mod Q)` for all `j` with at least one
entry not divisible by `K + 1`, there exists a real time `t` such that
`dist1 (t * x j) ≥ 1 / (K + 1)` for all `j`. -/
public def Tight (K Q0 : ℕ) : Prop :=
  ∀ Q : ℕ, Q0 ≤ Q → Nat.Coprime Q (K + 1) → ∀ x : Fin K → ℤ,
    (∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) →
    (¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j) →
    ∃ t : ℝ, ∀ j, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x j : ℝ))

/-- Heavy pair `(U, W)` for a prime `p`: `U` has `(p + 1) / 2 ≤ |U| ≤ p - 2` positive elements not
divisible by `p`, and `W` has `1 ≤ |W| ≤ p - 1 - |U|` positive elements. -/
public def IsHeavyPair (p : ℕ) (U W : Finset ℕ) : Prop :=
  (∀ u ∈ U, 0 < u ∧ ¬ p ∣ u) ∧
  (∀ w ∈ W, 0 < w) ∧
  (p + 1) / 2 ≤ U.card ∧
  U.card ≤ p - 2 ∧
  1 ≤ W.card ∧
  W.card ≤ p - 1 - U.card

/-- Dyadic grid factor `H = 2 ^ ⌊log₂ (p - 1)⌋`. -/
public def dyadicH (p : ℕ) : ℕ :=
  2 ^ Nat.log 2 (p - 1)

/-! ## 1. Tight-orbit polynomial-method theorems for `K = 18` -/

public theorem tight_18_325 : Tight 18 325 := by sorry

public theorem tight_18_343 : Tight 18 343 := by sorry

/-! ## 2. Prime-count two-layer equivalence -/

public theorem lrc_pred_prime_iff_heavyPairs {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    LRC (p - 1) ↔
      ∀ U W : Finset ℕ, IsHeavyPair p U W →
        ∃ (x : ℝ) (j : ℤ),
          (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 ((w : ℝ) * x)) ∧
          (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ))) := by sorry

/-! ## 3. Dyadic critical-split theorems -/

public theorem dyadic_critical_odd_mod4_eq_3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod4 : p % 4 = 3)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (_hW_card : W.card ≤ (p - 3) / 2)
    (hW_odd : ∀ w ∈ W, w % 2 = 1) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  sorry

public theorem dyadic_critical_odd_le_5000 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp5000 : p ≤ 5000)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (hW_card : W.card ≤ (p - 3) / 2)
    (hW_odd : ∀ w ∈ W, w % 2 = 1) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  sorry

public theorem dyadic_critical_mixed_ge_19 {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (hmod4 : p % 4 = 3)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (_hW_card : W.card ≤ (p - 3) / 2)
    (hW_no4 : ∀ w ∈ W, ¬ 4 ∣ w) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  sorry

/-! ## 4. Bounded speeds beyond `2K` -/

public theorem hasLR_of_prime_offset {K c : ℕ} (hc1 : 1 ≤ c) (hc3 : 3 * c ≤ K + 1)
    (hD_prime : (2 * (K + 1) + c).Prime)
    {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * (K + 1) - 2 * c + 2) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by sorry

public theorem hasLR_of_two_mul_add_three_prime {K : ℕ} (hp : (2 * K + 3).Prime)
    {V : Finset ℕ} (hcard : V.card = K) (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * K + 2) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by sorry

public theorem hasLR_punctured_triple_box {K : ℕ} (hp : (2 * K + 3).Prime) :
    (∀ V : Finset ℕ, V.card = K →
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 2 ∧ v ≠ 2 * K + 3) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ))) ∧
    ((K + 1).Prime → ∀ V : Finset ℕ, V.card = K →
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 3 ∧ v ≠ 2 * K + 3) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ))) := by sorry

end LonelyRunner
