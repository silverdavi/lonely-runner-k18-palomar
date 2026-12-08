module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Criterion
public import LonelyRunner.Level1Cover

@[expose] public section

/-!
# Dyadic Critical-Split Witnesses for Prime Runner Counts `p = K + 1`

Formalizes §4.2–§4.4 (`04_prime_critical_split.tex`) and Theorem 1.3(b)–(c)
(`thm:critical_split` in `01_introduction.tex`) unconditionally inside the Lean 4 kernel,
using elementary integer-valued normal operators, `𝔽₂`-Frobenius squaring, geometric-series
Vandermonde inversion, and congruence nonresidue witnesses (zero complex analysis,
zero cyclotomic rings, zero external prime sweeps):

1. **Dyadic Scale `H = 2 ^ ⌊log₂ (p - 1)⌋` (`dyadicH`):**
   Proves `4 ≤ dyadicH p`, `dyadicH p < p < 2 * dyadicH p` for `p ≥ 5`, and `16 ≤ dyadicH p`
   for `p ≥ 19`.

2. **Lemma 4.4 (`dyadic_partition_of_no_witness`):**
   Under the no-witness assumption on `(1 / (H * p)) ℤ` for a critical split `|U| = (p + 1) / 2`,
   `|W| ≤ (p - 3) / 2` with `2 ^ (S + 1) ∤ w` (`S ∈ {0, 1}`), proves there is a unique `E ∈ U`
   divisible by `H`, every `u ∈ U \ {E}` satisfies `2 ^ (S + 1) ∤ u`, and the bad sets
   `badBlock (2 ^ c) p u` (`u ∈ U \ {E}`) form an exact pairwise-disjoint partition of
   `dyadicUnits (2 ^ c) p` for every `S + 1 ≤ c ≤ log₂ (p - 1)`.

3. **Lemma 4.5 (`parity_obstruction_dyadic`):**
   Via `𝔽₂`-Frobenius squaring on `(ZMod m)ˣ → ZMod 2` and commuting normal operators on the
   integer inner-product space `(ZMod m)ˣ → ℤ`, proves both the `S = 0` (`u` odd) and `S = 1`
   (`4 ∤ u`) parity obstructions forcing `quadChi p d = 1` on odd `1 ≤ d < H` (resp. `1 ≤ d < m`).

4. **Lemma 4.6 (`vandermonde_odd_moment`):**
   Proves that an `S = 0` dyadic partition forces a common odd exponent `1 ≤ j ≤ p - 2` at which
   `oddMomentMod p (2 ^ c) j = 0` in `ZMod p` for every `2 ≤ c ≤ log₂ (p - 1)`.

5. **Lemma 4.7 (`exists_odd_nonres_lt_H`, `exists_odd_nonres_lt_half_H`):**
   Proves unconditionally via `q = (p - 7) / 4` (`p ≡ 3 mod 8`) and `q = (p - 3) / 4`
   (`p ≡ 7 mod 8`) that every prime `p ≡ 3 (mod 4)` with `p ≥ 7` has an odd nonresidue `< H`,
   and every prime `p ≡ 3 (mod 4)` with `p ≥ 19` has an odd nonresidue `< H / 2`.

6. **Unconditional Headline Theorems (Theorem 1.3(b)–(c)):**
   * `dyadic_critical_odd_mod4_eq_3`: settles all primes `p ≡ 3 (mod 4)`, `p ≥ 5`.
   * `dyadic_critical_odd_of_moments`: settles any prime `p ≥ 5` satisfying the odd-moment
     nonvanishing condition, together with `checkOddMomentsPrime` and `dyadic_critical_odd_le_5000`
     settling **all 667 primes `5 ≤ p ≤ 5000`** inside the Lean 4 kernel via `decide +kernel`.
   * `dyadic_critical_mixed_ge_19`: settles all primes `p ≡ 3 (mod 4)`, `p ≥ 19` with `4 ∤ w`
     for all `w ∈ W`.
   * `p7_grid_blocked` and `p11_grid_blocked`: kernel-checked sharpness of `p ≥ 19` on `(1/28)ℤ`
     (`p = 7`) and `(1/88)ℤ` (`p = 11`).
-/

namespace LonelyRunner

/-! ## §1  Dyadic Scale `H = 2 ^ ⌊log₂ (p - 1)⌋` and Euler Quadratic Character -/

/-- Dyadic grid factor `H = 2 ^ ⌊log₂ (p - 1)⌋` of Theorem 1.3. -/
def dyadicH (p : ℕ) : ℕ :=
  2 ^ Nat.log 2 (p - 1)

theorem log2_pred_ge_two {p : ℕ} (hp5 : 5 ≤ p) : 2 ≤ Nat.log 2 (p - 1) :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)

theorem log2_pred_ge_four {p : ℕ} (hp19 : 19 ≤ p) : 4 ≤ Nat.log 2 (p - 1) :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)

theorem dyadicH_ge_four {p : ℕ} (hp5 : 5 ≤ p) : 4 ≤ dyadicH p :=
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ Nat.log 2 (p - 1) := Nat.pow_le_pow_right (by decide) (log2_pred_ge_two hp5)

theorem dyadicH_ge_sixteen {p : ℕ} (hp19 : 19 ≤ p) : 16 ≤ dyadicH p :=
  calc 16 = 2 ^ 4 := by decide
    _ ≤ 2 ^ Nat.log 2 (p - 1) := Nat.pow_le_pow_right (by decide) (log2_pred_ge_four hp19)

theorem dyadicH_lt {p : ℕ} (hp5 : 5 ≤ p) : dyadicH p < p := by
  have hle : dyadicH p ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
  omega

theorem lt_two_mul_dyadicH {p : ℕ} (hp_odd : p % 2 = 1) : p < 2 * dyadicH p := by
  have hlt : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
  have hpow : 2 ^ (Nat.log 2 (p - 1) + 1) = 2 * dyadicH p := by
    unfold dyadicH; rw [Nat.pow_succ, mul_comm]
  rw [hpow] at hlt
  omega

private theorem two_pow_pred_mul {c : ℕ} (hc : 1 ≤ c) : 2 * 2 ^ (c - 1) = 2 ^ c := by
  rcases c with _ | c'
  · omega
  · simp [pow_succ']

private theorem two_dvd_two_pow {c : ℕ} (hc : 1 ≤ c) : 2 ∣ 2 ^ c :=
  ⟨2 ^ (c - 1), (two_pow_pred_mul hc).symm⟩

private theorem two_pow_even {c : ℕ} (hc : 1 ≤ c) : (2 ^ c) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (two_dvd_two_pow hc)

/-- Odd integers in `[0, m)`: `{1, 3, ..., m - 1}` when `m` is even. -/
def oddBelow (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun d => d % 2 = 1

theorem mem_oddBelow_iff {m d : ℕ} :
    d ∈ oddBelow m ↔ d < m ∧ d % 2 = 1 := by
  simp [oddBelow]

theorem card_oddBelow {m : ℕ} (hm : m % 2 = 0) :
    (oddBelow m).card = m / 2 := by
  have hbij : oddBelow m = (Finset.range (m / 2)).image (fun i => 2 * i + 1) := by
    ext d
    simp only [oddBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hodd⟩
      exact ⟨d / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- Euler-criterion quadratic character modulo `p`, taking values in `{-1, 0, 1} ⊂ ℤ`. -/
def quadChi (p : ℕ) (a : ℤ) : ℤ :=
  if (a : ZMod p) = 0 then 0
  else if (a : ZMod p) ^ ((p - 1) / 2) = 1 then 1
  else -1

theorem quadChi_congr {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    quadChi p a = quadChi p b := by
  have hz : (a : ZMod p) = (b : ZMod p) := (ZMod.intCast_eq_intCast_iff a b p).mpr h
  unfold quadChi
  rw [hz]

theorem quadChi_eq_one_or_neg_one {p : ℕ} {a : ℤ} (h0 : (a : ZMod p) ≠ 0) :
    quadChi p a = 1 ∨ quadChi p a = -1 := by
  unfold quadChi
  simp only [h0, ↓reduceIte]
  split_ifs <;> simp

theorem quadChi_abs_le_one (p : ℕ) (a : ℤ) : |quadChi p a| ≤ 1 := by
  unfold quadChi
  split_ifs <;> norm_num

private theorem quadChi_cast_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℤ) :
    ((quadChi p a : ℤ) : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
  unfold quadChi
  by_cases ha0 : (a : ZMod p) = 0
  · simp only [ha0, ↓reduceIte, Int.cast_zero]
    rw [zero_pow (by omega)]
  · simp only [ha0, ↓reduceIte]
    have hsq : ((a : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show ((p - 1) / 2) * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ha0
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · simp only [h1, ↓reduceIte, Int.cast_one]
    · have h1_ne_m1 : (-1 : ZMod p) ≠ 1 := by
        intro heq
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by
          calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
            _ = -1 + 1 := by rw [heq]
            _ = 0 := neg_add_cancel 1
        have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h20
        have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
        omega
      simp only [hm1, h1_ne_m1, ↓reduceIte, Int.cast_neg, Int.cast_one]

theorem quadChi_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a b : ℤ) :
    quadChi p (a * b) = quadChi p a * quadChi p b := by
  set lhs := quadChi p (a * b)
  set rhs := quadChi p a * quadChi p b
  have hlhs_le : |lhs| ≤ 1 := quadChi_abs_le_one p (a * b)
  have hrhs_le : |rhs| ≤ 1 := by
    dsimp only [rhs]
    rw [abs_mul]
    have ha := quadChi_abs_le_one p a
    have hb := quadChi_abs_le_one p b
    nlinarith [abs_nonneg (quadChi p a), abs_nonneg (quadChi p b)]
  have hz : ((lhs - rhs : ℤ) : ZMod p) = 0 := by
    dsimp only [lhs, rhs]
    push_cast
    rw [quadChi_cast_zmod hp hp3 (a * b), quadChi_cast_zmod hp hp3 a,
      quadChi_cast_zmod hp hp3 b, Int.cast_mul, mul_pow, sub_self]
  have hdvd : (p : ℤ) ∣ lhs - rhs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  obtain ⟨k, hk⟩ := hdvd
  rw [abs_le] at hlhs_le hrhs_le
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hneg | hpos
    · have : (p : ℤ) * k ≤ (p : ℤ) * (-1) :=
         mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    · have : (p : ℤ) * 1 ≤ (p : ℤ) * k :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
  rw [hk0, mul_zero] at hk
  linarith

theorem quadChi_one {p : ℕ} (hp3 : 3 ≤ p) : quadChi p 1 = 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  unfold quadChi
  simp only [Int.cast_one, one_ne_zero, ↓reduceIte, one_pow]

theorem quadChi_sq_of_not_dvd {p : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    quadChi p a * quadChi p a = 1 := by
  have h0 : (a : ZMod p) ≠ 0 := fun hz => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
  rcases quadChi_eq_one_or_neg_one h0 with h | h <;> rw [h] <;> ring

theorem quadChi_neg_one_of_mod4_eq_3 {p : ℕ} (hp : p.Prime) (hmod4 : p % 4 = 3) :
    quadChi p (-1) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have hm1_ne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  have hpow : ((-1 : ℤ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [Int.cast_neg, Int.cast_one]
    exact hodd.neg_one_pow
  have h1_ne_m1 : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [heq]
        _ = 0 := neg_add_cancel 1
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  unfold quadChi
  simp only [hm1_ne0, ↓reduceIte, hpow, h1_ne_m1]

theorem sum_quadChi_zmod_erase_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hmod4 : p % 4 = 3) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, quadChi p (x.val : ℤ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  set S := ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, quadChi p (x.val : ℤ)
  have hneg : S = -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun (x : ZMod p) _ => -x)
    · intro x hx
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h; exact neg_inj.mp h
    · intro y hy
      exact ⟨-y, Finset.mem_erase.mpr
        ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, neg_neg y⟩
    · intro x _
      have hmod : (((-x).val : ℕ) : ℤ) ≡ -(x.val : ℤ) [ZMOD (p : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [quadChi_congr hmod, show -(x.val : ℤ) = (-1) * (x.val : ℤ) by ring,
        quadChi_mul hp hp3, quadChi_neg_one_of_mod4_eq_3 hp hmod4]
      ring
  omega

/-! ## §2  Odd Nonresidue Bounds (Lemma 4.7) -/

/-- **Lemma 4.7(b) (`exists_odd_nonres_lt_half_H`).**
For every prime `p ≡ 3 (mod 4)` with `p ≥ 19`, there exists an odd integer
`1 ≤ d < dyadicH p / 2` with `quadChi p d = -1`. -/
theorem exists_odd_nonres_lt_half_H {p : ℕ} (hp : p.Prime) (hmod4 : p % 4 = 3) (hp19 : 19 ≤ p) :
    ∃ d : ℕ, 1 ≤ d ∧ d < dyadicH p / 2 ∧ d % 2 = 1 ∧ quadChi p (d : ℤ) = -1 := by
  have hp3 : 3 ≤ p := by omega
  have hH16 : 16 ≤ dyadicH p := dyadicH_ge_sixteen hp19
  have hp_lt_2H : p < 2 * dyadicH p := lt_two_mul_dyadicH (by omega)
  have hH_even : dyadicH p % 2 = 0 := two_pow_even (by have := log2_pred_ge_four hp19; omega)
  set M := dyadicH p / 2
  have hM8 : 8 ≤ M := by omega
  have hp_lt_4M : p < 4 * M := by omega
  have h2_nd : ¬ (p : ℤ) ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp hd); omega
  have hchi4 : quadChi p 4 = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, quadChi_mul hp hp3]
    exact quadChi_sq_of_not_dvd h2_nd
  have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hmod8 with hm3 | hm7
  · -- Case 1: `p % 8 = 3`, put `q = (p - 7) / 4` (odd, `3 ≤ q < M`)
    set q : ℕ := (p - 7) / 4
    have hq_odd : q % 2 = 1 := by omega
    have hq_bounds : 1 ≤ q ∧ q < M := by omega
    have hcong : (7 : ℤ) ≡ -((4 * q : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
    have hrel : quadChi p 7 = -quadChi p (q : ℤ) := by
      rw [quadChi_congr hcong, show -((4 * q : ℕ) : ℤ) = (-1) * 4 * (q : ℤ) by push_cast; ring,
        quadChi_mul hp hp3, quadChi_mul hp hp3,
        quadChi_neg_one_of_mod4_eq_3 hp hmod4, hchi4]
      ring
    have h7_nz : ((7 : ℤ) : ZMod p) ≠ 0 := fun h0 => by
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd 7 p).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 7) (Int.natCast_dvd_natCast.mp hdvd)
      omega
    rcases quadChi_eq_one_or_neg_one h7_nz with h7_pos | h7_neg
    · exact ⟨q, hq_bounds.1, hq_bounds.2, hq_odd, by omega⟩
    · exact ⟨7, by omega, by omega, by decide, h7_neg⟩
  · -- Case 2: `p % 8 = 7` (`p ≥ 23`), put `q = (p - 3) / 4` (odd, `5 ≤ q < M`)
    set q : ℕ := (p - 3) / 4
    have hq_odd : q % 2 = 1 := by omega
    have hq_bounds : 1 ≤ q ∧ q < M := by omega
    have hcong : (3 : ℤ) ≡ -((4 * q : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
    have hrel : quadChi p 3 = -quadChi p (q : ℤ) := by
      rw [quadChi_congr hcong, show -((4 * q : ℕ) : ℤ) = (-1) * 4 * (q : ℤ) by push_cast; ring,
        quadChi_mul hp hp3, quadChi_mul hp hp3,
        quadChi_neg_one_of_mod4_eq_3 hp hmod4, hchi4]
      ring
    have h3_nz : ((3 : ℤ) : ZMod p) ≠ 0 := fun h0 => by
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 3) (Int.natCast_dvd_natCast.mp hdvd)
      omega
    rcases quadChi_eq_one_or_neg_one h3_nz with h3_pos | h3_neg
    · exact ⟨q, hq_bounds.1, hq_bounds.2, hq_odd, by omega⟩
    · exact ⟨3, by omega, by omega, by decide, h3_neg⟩

/-- **Lemma 4.7(a) (`exists_odd_nonres_lt_H`).**
For every prime `p ≡ 3 (mod 4)` with `p ≥ 5` (hence `p ≥ 7`), there exists an odd integer
`1 ≤ d < dyadicH p` with `quadChi p d = -1`. -/
theorem exists_odd_nonres_lt_H {p : ℕ} (hp : p.Prime) (hmod4 : p % 4 = 3) (hp5 : 5 ≤ p) :
    ∃ d : ℕ, 1 ≤ d ∧ d < dyadicH p ∧ d % 2 = 1 ∧ quadChi p (d : ℤ) = -1 := by
  by_cases hp19 : 19 ≤ p
  · obtain ⟨d, hd1, hd_lt, hd_odd, hchi⟩ := exists_odd_nonres_lt_half_H hp hmod4 hp19
    exact ⟨d, hd1, by omega, hd_odd, hchi⟩
  · have hp_cases : p = 7 ∨ p = 11 ∨ p = 15 := by omega
    rcases hp_cases with rfl | rfl | rfl
    · refine ⟨3, by decide, show 3 < dyadicH 7 by decide, by decide, ?_⟩
      change quadChi 7 3 = -1
      have hcong : (3 : ℤ) ≡ (-1) * (2 * 2) [ZMOD 7] := Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩
      rw [quadChi_congr hcong, quadChi_mul hp (by decide),
        quadChi_neg_one_of_mod4_eq_3 hp hmod4, quadChi_mul hp (by decide),
        quadChi_sq_of_not_dvd (by omega)]
      ring
    · refine ⟨7, by decide, show 7 < dyadicH 11 by decide, by decide, ?_⟩
      change quadChi 11 7 = -1
      have hcong : (7 : ℤ) ≡ (-1) * (2 * 2) [ZMOD 11] := Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩
      rw [quadChi_congr hcong, quadChi_mul hp (by decide),
        quadChi_neg_one_of_mod4_eq_3 hp hmod4, quadChi_mul hp (by decide),
        quadChi_sq_of_not_dvd (by omega)]
      ring
    · exfalso
      have h15 : ¬ Nat.Prime 15 := by decide
      exact h15 hp

/-! ## §3  Dyadic Unit Group `G_h` and Exact-Tiling Reduction (Lemma 4.4) -/

/-- Canonical representatives `[0, h * p)` of `G_h = (ℤ / hpℤ)ˣ` for an even dyadic scale `h` and
odd prime `p`. -/
def dyadicUnits (h p : ℕ) : Finset ℕ :=
  (Finset.range (h * p)).filter fun k => k % 2 = 1 ∧ k % p ≠ 0

/-- Fiber `{k ∈ G_h : k % h = a}` over an odd residue `a < h`. -/
def dyadicFiber (h p a : ℕ) : Finset ℕ :=
  (dyadicUnits h p).filter fun k => k % h = a

/-- Bad residue block `B_h(u) = {k ∈ G_h : dist1 (u * k / (h * p)) < 1 / p}`. -/
noncomputable def badBlock (h p u : ℕ) : Finset ℕ :=
  open Classical in
  (dyadicUnits h p).filter fun k =>
    dist1 ((u : ℝ) * (k : ℝ) / ((h * p : ℕ) : ℝ)) < 1 / (p : ℝ)

private theorem badBlock_mem_iff_classOf_lt {h p u k : ℕ} (hh : 0 < h) (hp : 0 < p) :
    k ∈ badBlock h p u ↔ k ∈ dyadicUnits h p ∧ classOf (h * p) ((u : ℤ) * (k : ℤ)) < h := by
  unfold badBlock
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have hhp_pos : 0 < h * p := Nat.mul_pos hh hp
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hhpR : (0 : ℝ) < ((h * p : ℕ) : ℝ) := Nat.cast_pos.mpr hhp_pos
  have heq : (u : ℝ) * (k : ℝ) / ((h * p : ℕ) : ℝ) =
      (((u : ℤ) * (k : ℤ) : ℤ) : ℝ) / ((h * p : ℕ) : ℝ) := by push_cast; ring
  rw [heq, dist1_div_eq_classOf_div hhp_pos, div_lt_div_iff₀ hhpR hpR, one_mul,
    ← Nat.cast_mul, Nat.cast_lt]
  exact Nat.mul_lt_mul_right hp

private theorem coprime_two_pow_prime {c p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.Coprime (2 ^ c) p := by
  apply Nat.Coprime.pow_left
  exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
    omega

/-- Explicit bijection `dyadicFiber (2^c) p a ≃ (ZMod p) \ {0}` via `k ↦ (k : ZMod p)`. -/
private theorem dyadicFiber_bij_zmod {c p a : ℕ} [NeZero p] (hc : 1 ≤ c) (hp : p.Prime)
    (_hp3 : 3 ≤ p) (ha : a ∈ oddBelow (2 ^ c)) :
    (∀ k ∈ dyadicFiber (2 ^ c) p a, (k : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0) ∧
    Set.InjOn (fun k : ℕ => (k : ZMod p)) (dyadicFiber (2 ^ c) p a : Set ℕ) ∧
    (∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ∃ k ∈ dyadicFiber (2 ^ c) p a, (k : ZMod p) = x) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := 2 ^ c
  have hh_even : 2 ∣ h := two_dvd_two_pow hc
  have hcop : Nat.Coprime h p := coprime_two_pow_prime hp _hp3
  obtain ⟨ha_lt, ha_odd⟩ := mem_oddBelow_iff.mp ha
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hkp : k % p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.2
    exact Finset.mem_erase.mpr ⟨fun h0 =>
      hkp (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff k p).mp h0)), Finset.mem_univ _⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : k₁ < h * p := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).1
    have hk₂_lt : k₂ < h * p := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1
    have hm₁ : k₁ % h = a := (Finset.mem_filter.mp hk₁).2
    have hm₂ : k₂ % h = a := (Finset.mem_filter.mp hk₂).2
    have hd_h : (h : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hm₁.trans hm₂.symm)).symm
    have hd_p : (p : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast; exact sub_eq_zero.mpr heq
    have hd_hp : ((h * p : ℕ) : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hd_h hd_p
    obtain ⟨q_d, hq_d⟩ := hd_hp
    have hq0 : q_d = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hneg | hpos
      · have : ((h * p : ℕ) : ℤ) * q_d ≤ ((h * p : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      · have : ((h * p : ℕ) : ℤ) * 1 ≤ ((h * p : ℕ) : ℤ) * q_d :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
    rw [hq0, mul_zero] at hq_d
    omega
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hh_nz : (h : ZMod p) ≠ 0 := fun h0 => by
      have hdvd := (ZMod.natCast_eq_zero_iff h p).mp h0
      exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < p) hdvd (dvd_refl p) hcop
    set t : ℕ := ((x - (a : ZMod p)) * (h : ZMod p)⁻¹).val
    have ht_lt : t < p := ZMod.val_lt _
    set k : ℕ := a + h * t
    have hk_lt : k < h * p := by
      dsimp only [k]
      have : h * (t + 1) ≤ h * p := Nat.mul_le_mul_left h (by omega)
      nlinarith
    have hk_mod_h : k % h = a := by
      dsimp only [k]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
    have hk_odd : k % 2 = 1 := by
      have h1 : k % 2 = (k % h) % 2 := (Nat.mod_mod_of_dvd k hh_even).symm
      rw [h1, hk_mod_h]; exact ha_odd
    have hk_zmod : (k : ZMod p) = x := by
      dsimp only [k, t]
      push_cast
      rw [ZMod.natCast_zmod_val, mul_comm (h : ZMod p), mul_assoc, inv_mul_cancel₀ hh_nz, mul_one,
        add_sub_cancel]
    have hk_not_p : k % p ≠ 0 := fun h0 =>
      hx0 (hk_zmod ▸ (ZMod.natCast_eq_zero_iff k p).mpr (Nat.dvd_of_mod_eq_zero h0))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk_lt, hk_odd, hk_not_p⟩, hk_mod_h⟩, hk_zmod⟩

private theorem card_dyadicFiber {c p a : ℕ} (hc : 1 ≤ c) (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a ∈ oddBelow (2 ^ c)) :
    (dyadicFiber (2 ^ c) p a).card = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hmaps, hinj, hsurj⟩ := dyadicFiber_bij_zmod hc hp hp3 ha
  have hcard : (dyadicFiber (2 ^ c) p a).card =
      ((Finset.univ : Finset (ZMod p)).erase 0).card := by
    apply Finset.card_bij (fun (k : ℕ) _ => (k : ZMod p))
    · exact hmaps
    · intro k₁ hk₁ k₂ hk₂ heq; exact hinj hk₁ hk₂ heq
    · intro y hy; obtain ⟨k, hk, hky⟩ := hsurj y hy; exact ⟨k, hk, hky⟩
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]

private theorem dyadicUnits_eq_biUnion_fiber {c : ℕ} (hc : 1 ≤ c) (p : ℕ) :
    dyadicUnits (2 ^ c) p = (oddBelow (2 ^ c)).biUnion (dyadicFiber (2 ^ c) p) := by
  set h := 2 ^ c
  have hh_pos : 0 < h := Nat.pow_pos (by decide)
  have hh_even : 2 ∣ h := two_dvd_two_pow hc
  ext k
  simp only [Finset.mem_biUnion, dyadicFiber, Finset.mem_filter]
  constructor
  · intro hk
    have hk_odd : k % 2 = 1 := (Finset.mem_filter.mp hk).2.1
    have ha_odd : (k % h) % 2 = 1 := by rw [Nat.mod_mod_of_dvd k hh_even]; exact hk_odd
    exact ⟨k % h, mem_oddBelow_iff.mpr ⟨Nat.mod_lt k hh_pos, ha_odd⟩, hk, rfl⟩
  · rintro ⟨_, _, hk, _⟩; exact hk

private theorem card_dyadicUnits {c p : ℕ} (hc : 1 ≤ c) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (dyadicUnits (2 ^ c) p).card = (2 ^ (c - 1)) * (p - 1) := by
  rw [dyadicUnits_eq_biUnion_fiber hc p, Finset.card_biUnion]
  · have hsum : ∑ a ∈ oddBelow (2 ^ c), (dyadicFiber (2 ^ c) p a).card =
        ∑ _a ∈ oddBelow (2 ^ c), (p - 1) :=
      Finset.sum_congr rfl fun a ha => card_dyadicFiber hc hp hp3 ha
    have hh_even : (2 ^ c) % 2 = 0 := two_pow_even hc
    have hhalf : (2 ^ c) / 2 = 2 ^ (c - 1) := by
      rw [← two_pow_pred_mul hc, Nat.mul_div_right _ (by decide)]
    rw [hsum, Finset.sum_const, card_oddBelow hh_even, hhalf, smul_eq_mul]
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    exact hne (((Finset.mem_filter.mp hk₁).2).symm.trans (Finset.mem_filter.mp hk₂).2)

/-- Modular inverse in `[0, m)` for `Nat.Coprime u m` (`m > 1`). -/
private theorem exists_mod_inv_lt {u m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime u m) :
    ∃ inv : ℕ, inv < m ∧ (u * inv) % m = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab u m
  rw [hcop] at hbez
  change (1 : ℤ) = (u : ℤ) * Nat.gcdA u m + (m : ℤ) * Nat.gcdB u m at hbez
  set A : ℤ := Nat.gcdA u m % (m : ℤ)
  have hA0 : 0 ≤ A := Int.emod_nonneg _ (by omega)
  have hAlt : A < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨A.toNat, by omega, ?_⟩
  have hAZ : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA0
  have hmZ : ((u * A.toNat : ℕ) : ℤ) % (m : ℤ) = 1 % (m : ℤ) := by
    push_cast
    rw [hAZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (u : ℤ) * Nat.gcdA u m = 1 + (m : ℤ) * (-Nat.gcdB u m) := by linarith
    rw [h1, Int.add_mul_emod_self_left]
  have hm1 : (1 : ℤ) % (m : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm1] at hmZ
  exact_mod_cast hmZ

/-- Explicit parameterization of `badBlock h p v` for ODD `v` (`h = 2^r ≥ 2`, `h < p`):
`(d, sgn) ∈ oddBelow h ×ˢ {true, false} ↦ (v⁻¹ * (if sgn then d else h * p - d)) % (h * p)`. -/
private theorem badBlock_odd_param {r p v : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hh_lt_p : 2 ^ r < p) (hv_odd : v % 2 = 1) (hv_nd : ¬ p ∣ v) :
    ∃ v_inv : ℕ, v_inv < 2 ^ r * p ∧ (v * v_inv) % (2 ^ r * p) = 1 ∧
      let f : ℕ × Bool → ℕ := fun ds =>
        (v_inv * (if ds.2 then ds.1 else 2 ^ r * p - ds.1)) % (2 ^ r * p)
      Set.InjOn f ((oddBelow (2 ^ r) ×ˢ ({true, false} : Finset Bool) : Finset (ℕ × Bool)) :
        Set (ℕ × Bool)) ∧
      (oddBelow (2 ^ r) ×ˢ ({true, false} : Finset Bool)).image f = badBlock (2 ^ r) p v := by
  classical
  set h := 2 ^ r
  have hh_pos : 0 < h := Nat.pow_pos (by decide)
  have hh2 : 2 ≤ h := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  have hh_even : 2 ∣ h := two_dvd_two_pow hr
  have hhp_gt1 : 1 < h * p := by nlinarith
  have hcop_vh : Nat.Coprime v h :=
    Nat.Coprime.pow_right r (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hv_odd))
  have hcop_vp : Nat.Coprime v p := (hp.coprime_iff_not_dvd.mpr hv_nd).symm
  have hcop_vhp : Nat.Coprime v (h * p) := hcop_vh.mul_right hcop_vp
  obtain ⟨v_inv, hinv_lt, hinv_mul⟩ := exists_mod_inv_lt hhp_gt1 hcop_vhp
  refine ⟨v_inv, hinv_lt, hinv_mul, ?_⟩
  intro f
  have hmul_f : ∀ d ∈ oddBelow h, ∀ b : Bool,
      (v * f (d, b)) % (h * p) = if b then d else h * p - d := by
    intro d hd b
    obtain ⟨hd_lt, _⟩ := mem_oddBelow_iff.mp hd
    set rad := if b then d else h * p - d
    have hrad_lt : rad < h * p := by
      dsimp only [rad]; split_ifs
      · nlinarith
      · have : 0 < d := by have := (mem_oddBelow_iff.mp hd).2; omega
        have : d ≤ h * p := by nlinarith
        omega
    dsimp only [f]
    change (v * ((v_inv * rad) % (h * p))) % (h * p) = rad
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (v * v_inv), hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hrad_lt]
  refine ⟨?_, ?_⟩
  · intro ⟨d₁, b₁⟩ h₁ ⟨d₂, b₂⟩ h₂ heq
    have hd₁ : d₁ ∈ oddBelow h := (Finset.mem_product.mp h₁).1
    have hd₂ : d₂ ∈ oddBelow h := (Finset.mem_product.mp h₂).1
    obtain ⟨hd₁_lt, hd₁_odd⟩ := mem_oddBelow_iff.mp hd₁
    obtain ⟨hd₂_lt, hd₂_odd⟩ := mem_oddBelow_iff.mp hd₂
    have hd₁_le_hp : d₁ ≤ h * p := by nlinarith
    have hd₂_le_hp : d₂ ≤ h * p := by nlinarith
    have h2h_lt_hp : 2 * h < h * p := by nlinarith
    have hr_eq : (if b₁ then d₁ else h * p - d₁) = (if b₂ then d₂ else h * p - d₂) := by
      rw [← hmul_f d₁ hd₁ b₁, ← hmul_f d₂ hd₂ b₂, heq]
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hr_eq
    · exact Prod.ext (by omega) rfl
    · exfalso; omega
    · exfalso; omega
    · exact Prod.ext hr_eq rfl
  · ext k
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    rw [badBlock_mem_iff_classOf_lt hh_pos hp.pos]
    constructor
    · rintro ⟨⟨d, b⟩, ⟨hd, rfl | rfl⟩, rfl⟩
      · obtain ⟨hd_lt, hd_odd⟩ := mem_oddBelow_iff.mp hd
        dsimp only at hd hd_lt hd_odd
        have hd_pos : 0 < d := by omega
        have hk_lt : f (d, true) < h * p := Nat.mod_lt _ (by positivity)
        have hvk : (v * f (d, true)) % (h * p) = d := hmul_f d hd true
        have hk_odd : f (d, true) % 2 = 1 := by
          have h2dvd : 2 ∣ h * p := dvd_mul_of_dvd_left hh_even p
          have h1 : (v * f (d, true)) % 2 = d % 2 := by
            rw [← Nat.mod_mod_of_dvd (v * _) h2dvd, hvk]
          rw [Nat.mul_mod, hv_odd, one_mul, Nat.mod_mod] at h1
          exact h1.trans hd_odd
        have hk_np : f (d, true) % p ≠ 0 := by
          intro h0
          have hp_dvd : p ∣ h * p := dvd_mul_left p h
          have h1 : (v * f (d, true)) % p = d % p := by
            rw [← Nat.mod_mod_of_dvd (v * _) hp_dvd, hvk]
          rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_odd, hk_np⟩, ?_⟩
        unfold classOf
        have hremZ : (((v : ℤ) * (f (d, true) : ℤ)) % ((h * p : ℕ) : ℤ)).toNat = d := by
          rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, hvk]
        rw [hremZ]
        exact lt_of_le_of_lt (Nat.min_le_left _ _) hd_lt
      · obtain ⟨hd_lt, hd_odd⟩ := mem_oddBelow_iff.mp hd
        dsimp only at hd hd_lt hd_odd
        have hd_pos : 0 < d := by omega
        have hd_le_hp : d ≤ h * p := by nlinarith
        have hk_lt : f (d, false) < h * p := Nat.mod_lt _ (by positivity)
        have hvk : (v * f (d, false)) % (h * p) = h * p - d := hmul_f d hd false
        have hk_odd : f (d, false) % 2 = 1 := by
          have h2dvd : 2 ∣ h * p := dvd_mul_of_dvd_left hh_even p
          have h1 : (v * f (d, false)) % 2 = (h * p - d) % 2 := by
            rw [← Nat.mod_mod_of_dvd (v * _) h2dvd, hvk]
          obtain ⟨m2, hm2⟩ := h2dvd
          rw [Nat.mul_mod, hv_odd, one_mul, Nat.mod_mod] at h1
          omega
        have hk_np : f (d, false) % p ≠ 0 := by
          intro h0
          have hp_dvd : p ∣ h * p := dvd_mul_left p h
          have h1 : (v * f (d, false)) % p = (h * p - d) % p := by
            rw [← Nat.mod_mod_of_dvd (v * _) hp_dvd, hvk]
          have hsub_mod : (h * p - d) % p = p - d := by
            have hrew : h * p - d = (p - d) + p * (h - 1) := by
              have hh1 : (h - 1) + 1 = h := by omega
              have : p * (h - 1) + p = h * p := by
                calc p * (h - 1) + p = p * ((h - 1) + 1) := by ring
                  _ = p * h := by rw [hh1]
                  _ = h * p := mul_comm p h
              omega
            rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod, hsub_mod] at h1
          omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_odd, hk_np⟩, ?_⟩
        unfold classOf
        have hremZ : (((v : ℤ) * (f (d, false) : ℤ)) % ((h * p : ℕ) : ℤ)).toNat = h * p - d := by
          rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, hvk]
        rw [hremZ, show h * p - (h * p - d) = d by omega]
        exact lt_of_le_of_lt (Nat.min_le_right _ _) hd_lt
    · rintro ⟨hkU, hcl_lt⟩
      rcases Finset.mem_filter.mp hkU with ⟨hk_lt_r, hk_odd, hk_np⟩
      have hk_lt : k < h * p := Finset.mem_range.mp hk_lt_r
      set rem := (v * k) % (h * p)
      have hrem_lt : rem < h * p := Nat.mod_lt _ (by positivity)
      have h2dvd : 2 ∣ h * p := dvd_mul_of_dvd_left hh_even p
      have hrem_odd : rem % 2 = 1 := by
        dsimp only [rem]
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hv_odd, hk_odd]
      unfold classOf at hcl_lt
      have hremZ : (((v : ℤ) * (k : ℤ)) % ((h * p : ℕ) : ℤ)).toNat = rem := by
        rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
      rw [hremZ] at hcl_lt
      have hk_rec : (v_inv * rem) % (h * p) = k := by
        dsimp only [rem]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm v_inv v, Nat.mul_mod (v * v_inv), hinv_mul, one_mul,
          Nat.mod_mod, Nat.mod_eq_of_lt hk_lt]
      -- Split directly on `rem < h` vs `h * p - rem < h`:
      rcases Nat.lt_or_ge rem h with hlt_h | hge_h
      · refine ⟨(rem, true), ⟨mem_oddBelow_iff.mpr ⟨hlt_h, hrem_odd⟩, Or.inl rfl⟩, ?_⟩
        dsimp only [f]; simp only [↓reduceIte]; exact hk_rec
      · have hsub_lt : h * p - rem < h := by
          have hmin : min rem (h * p - rem) < h := hcl_lt
          omega
        set d := h * p - rem
        have hd_odd : d % 2 = 1 := by
          obtain ⟨m2, hm2⟩ := h2dvd
          omega
        refine ⟨(d, false), ⟨mem_oddBelow_iff.mpr ⟨hsub_lt, hd_odd⟩, Or.inr rfl⟩, ?_⟩
        dsimp only [f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show h * p - d = rem by omega]
        exact hk_rec

private theorem card_badBlock_odd {r p v : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hh_lt_p : 2 ^ r < p) (hv_odd : v % 2 = 1) (hv_nd : ¬ p ∣ v) :
    (badBlock (2 ^ r) p v).card = 2 ^ r := by
  obtain ⟨v_inv, _, _, hinj, himg⟩ := badBlock_odd_param hr hp hp5 hh_lt_p hv_odd hv_nd
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]
  have hh_even : (2 ^ r) % 2 = 0 := two_pow_even hr
  have hbool : (({true, false} : Finset Bool)).card = 2 := by decide
  rw [card_oddBelow hh_even, hbool, ← two_pow_pred_mul hr]
  have hhalf : (2 * 2 ^ (r - 1)) / 2 = 2 ^ (r - 1) := Nat.mul_div_right _ (by decide)
  rw [hhalf, Nat.mul_comm]

/-- Exact `2^s`-to-1 lift of `badBlock (2^r) p v` to `badBlock (2^(s + r)) p (2^s * v)`:
`(q, k₀) ∈ range (2^s) ×ˢ badBlock (2^r) p v ↦ q * (2^r * p) + k₀`. -/
private theorem badBlock_pow_two_mul_bij {s r p v : ℕ} (hr : 1 ≤ r) (hp : p.Prime) :
    let ell := 2 ^ r
    let liftFn : ℕ × ℕ → ℕ := fun qk => qk.1 * (ell * p) + qk.2
    Set.InjOn liftFn ((Finset.range (2 ^ s) ×ˢ badBlock ell p v : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
    (Finset.range (2 ^ s) ×ˢ badBlock ell p v).image liftFn =
      badBlock (2 ^ s * ell) p (2 ^ s * v) := by
  classical
  intro ell liftFn
  have hell_pos : 0 < ell := Nat.pow_pos (by decide)
  have hell_even : 2 ∣ ell := two_dvd_two_pow hr
  have h2dvd_ep : 2 ∣ ell * p := dvd_mul_of_dvd_left hell_even p
  have hep_pos : 0 < ell * p := Nat.mul_pos hell_pos hp.pos
  refine ⟨?_, ?_⟩
  · intro ⟨q₁, k₁⟩ h₁ ⟨q₂, k₂⟩ h₂ heq
    have hk₁_lt : k₁ < ell * p :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1).1
    have hk₂_lt : k₂ < ell * p :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1).1
    dsimp only [liftFn] at heq
    have hmod : (q₁ * (ell * p) + k₁) % (ell * p) = (q₂ * (ell * p) + k₂) % (ell * p) :=
      congrArg (· % (ell * p)) heq
    rw [Nat.mul_comm q₁, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk₁_lt,
        Nat.mul_comm q₂, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk₂_lt] at hmod
    subst hmod
    have hq_eq : q₁ * (ell * p) = q₂ * (ell * p) := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hep_pos hq_eq) rfl
  · ext k
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    have hdist_eq : ∀ q k₀ : ℕ,
        dist1 (((2 ^ s * v : ℕ) : ℝ) * ((q * (ell * p) + k₀ : ℕ) : ℝ) /
          (((2 ^ s * ell) * p : ℕ) : ℝ)) =
        dist1 ((v : ℝ) * (k₀ : ℝ) / ((ell * p : ℕ) : ℝ)) := by
      intro q k₀
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      have hell_ne : (ell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hell_pos.ne'
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      have halg : ((2 ^ s * v : ℕ) : ℝ) * ((q * (ell * p) + k₀ : ℕ) : ℝ) /
          (((2 ^ s * ell) * p : ℕ) : ℝ) =
          (v : ℝ) * (k₀ : ℝ) / ((ell * p : ℕ) : ℝ) + (((v * q : ℕ) : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [halg, dist1_add_int]
    constructor
    · rintro ⟨⟨q, k₀⟩, ⟨hq_lt, hk₀_bad⟩, rfl⟩
      dsimp only [liftFn]
      rcases Finset.mem_filter.mp hk₀_bad with ⟨hk₀_U, hk₀_dist⟩
      rcases Finset.mem_filter.mp hk₀_U with ⟨hk₀_r, hk₀_odd, hk₀_np⟩
      have hk₀_lt : k₀ < ell * p := Finset.mem_range.mp hk₀_r
      have hk_lt : q * (ell * p) + k₀ < (2 ^ s * ell) * p := by
        have h1 : (q + 1) * (ell * p) ≤ 2 ^ s * (ell * p) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hk_odd : (q * (ell * p) + k₀) % 2 = 1 := by
        obtain ⟨m2, hm2⟩ := h2dvd_ep
        rw [hm2, show q * (2 * m2) + k₀ = k₀ + 2 * (q * m2) by ring,
          Nat.add_mul_mod_self_left]
        exact hk₀_odd
      have hk_np : (q * (ell * p) + k₀) % p ≠ 0 := by
        rw [show q * (ell * p) + k₀ = k₀ + p * (q * ell) by ring, Nat.add_mul_mod_self_left]
        exact hk₀_np
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk_lt, hk_odd, hk_np⟩, ?_⟩
      rwa [hdist_eq q k₀]
    · intro hk_bad
      rcases Finset.mem_filter.mp hk_bad with ⟨hk_U, hk_dist⟩
      rcases Finset.mem_filter.mp hk_U with ⟨hk_r, hk_odd, hk_np⟩
      have hk_lt : k < 2 ^ s * (ell * p) := by
        have := Finset.mem_range.mp hk_r; nlinarith
      set q := k / (ell * p)
      set k₀ := k % (ell * p)
      have hdiv : q * (ell * p) + k₀ = k := by
        dsimp only [q, k₀]; rw [mul_comm]; exact Nat.div_add_mod k (ell * p)
      have hq_lt : q < 2 ^ s := Nat.div_lt_of_lt_mul (by nlinarith)
      have hk₀_lt : k₀ < ell * p := Nat.mod_lt k hep_pos
      have hk₀_odd : k₀ % 2 = 1 := by
        dsimp only [k₀]; rw [Nat.mod_mod_of_dvd k h2dvd_ep]; exact hk_odd
      have hk₀_np : k₀ % p ≠ 0 := by
        dsimp only [k₀]
        rw [Nat.mod_mod_of_dvd k (dvd_mul_left p ell)]
        exact hk_np
      refine ⟨(q, k₀), ⟨hq_lt, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk₀_lt, hk₀_odd, hk₀_np⟩, ?_⟩⟩, hdiv⟩
      rw [← hdiv, hdist_eq q k₀] at hk_dist
      exact hk_dist

/-- Factor a positive natural number `u` with `¬ 2^c ∣ u` as `2^s * v` with `s < c` and `v` odd. -/
private theorem factor_two_pow_odd :
    ∀ (u c : ℕ), 0 < u → ¬ 2 ^ c ∣ u →
      ∃ s v : ℕ, s < c ∧ v % 2 = 1 ∧ u = 2 ^ s * v
  | u, 0, _, hnd => absurd (one_dvd u) hnd
  | u, c + 1, hu, hnd => by
    rcases Nat.mod_two_eq_zero_or_one u with heven | hodd
    · have hu2_pos : 0 < u / 2 := by omega
      have hu_eq : u = 2 * (u / 2) := by omega
      have hnd' : ¬ 2 ^ c ∣ u / 2 := fun hd => by
        apply hnd
        rw [hu_eq, Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
      obtain ⟨s, v, hs, hv_odd, hv_eq⟩ := factor_two_pow_odd (u / 2) c hu2_pos hnd'
      exact ⟨s + 1, v, Nat.succ_lt_succ hs, hv_odd, by rw [hu_eq, hv_eq, Nat.pow_succ']; ring⟩
    · exact ⟨0, u, Nat.succ_pos c, hodd, by simp⟩

private theorem card_badBlock_general {c p u : ℕ} (_hc : 1 ≤ c) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hh_lt_p : 2 ^ c < p) (hu_pos : 0 < u) (hu_nd_p : ¬ p ∣ u) (hu_nd_h : ¬ 2 ^ c ∣ u) :
    (badBlock (2 ^ c) p u).card = 2 ^ c := by
  obtain ⟨s, v, hs_lt, hv_odd, rfl⟩ := factor_two_pow_odd u c hu_pos hu_nd_h
  have hr : 1 ≤ c - s := by omega
  have hc_eq : c = s + (c - s) := by omega
  have hpow_eq : 2 ^ c = 2 ^ s * 2 ^ (c - s) := by rw [← Nat.pow_add, ← hc_eq]
  have hv_nd_p : ¬ p ∣ v := fun hd => hu_nd_p (dvd_mul_of_dvd_right hd (2 ^ s))
  have hell_lt_p : 2 ^ (c - s) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : c - s ≤ c)) hh_lt_p
  obtain ⟨hinj, himg⟩ := badBlock_pow_two_mul_bij (s := s) (r := c - s) (p := p) (v := v) hr hp
  rw [hpow_eq, ← himg, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_range, card_badBlock_odd hr hp hp5 hell_lt_p hv_odd hv_nd_p]

/-- Pairwise disjointness from cardinality equality `(s.biUnion f).card = ∑ x ∈ s, (f x).card`. -/
private theorem pairwiseDisjoint_of_card_biUnion_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (hcard : (s.biUnion f).card = ∑ x ∈ s, (f x).card) :
    (s : Set α).PairwiseDisjoint f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert hat] at hcard
    have hle_t : (t.biUnion f).card ≤ ∑ x ∈ t, (f x).card := Finset.card_biUnion_le
    have h_union := Finset.card_union_add_card_inter (f a) (t.biUnion f)
    have hinter0 : (f a ∩ t.biUnion f).card = 0 := by omega
    have hdisj_at : Disjoint (f a) (t.biUnion f) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
    have hcard_t : (t.biUnion f).card = ∑ x ∈ t, (f x).card := by omega
    have hpd_t := ih hcard_t
    intro x hx y hy hne
    simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxt <;> rcases hy with rfl | hyt
    · exact (hne rfl).elim
    · exact hdisj_at.mono_right (Finset.subset_biUnion_of_mem f hyt)
    · exact (hdisj_at.mono_right (Finset.subset_biUnion_of_mem f hxt)).symm
    · exact hpd_t hxt hyt hne

/-- **Lemma 4.4 (`dyadic_partition_of_no_witness`).**
Suppose `p ≥ 5` is prime, `S ≤ 1`, `2 ^ (S + 1) ≤ dyadicH p`, `U` has cardinality `(p + 1) / 2`
with `0 < u` and `¬ p ∣ u` for all `u ∈ U`, `W` satisfies `0 < w` and `¬ 2 ^ (S + 1) ∣ w` for all
`w ∈ W`, and no `k : ℤ` clears `U ∪ pW` at `t = k / (dyadicH p * p)`.
Then there is a unique `E ∈ U` divisible by `dyadicH p`, every `u ∈ U.erase E` satisfies
`¬ 2 ^ (S + 1) ∣ u`, and for every `S + 1 ≤ c ≤ Nat.log 2 (p - 1)`, `badBlock (2 ^ c) p` over
`U.erase E` forms a pairwise-disjoint partition of `dyadicUnits (2 ^ c) p`. -/
theorem dyadic_partition_of_no_witness {p S : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hS : S ≤ 1) (h0_le : 2 ^ (S + 1) ≤ dyadicH p)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (_hW_pos : ∀ w ∈ W, 0 < w) (hW_val2 : ∀ w ∈ W, ¬ 2 ^ (S + 1) ∣ w)
    (hno : ∀ k : ℤ,
      (∃ u ∈ U, dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) ∨
      (∃ w ∈ W, dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ))) :
    ∃ E ∈ U, dyadicH p ∣ E ∧
      (∀ u ∈ U.erase E, ¬ 2 ^ (S + 1) ∣ u) ∧
      (∀ c : ℕ, S + 1 ≤ c → c ≤ Nat.log 2 (p - 1) →
        ((U.erase E : Set ℕ).PairwiseDisjoint (badBlock (2 ^ c) p) ∧
         (U.erase E).biUnion (badBlock (2 ^ c) p) = dyadicUnits (2 ^ c) p)) := by
  classical
  have hp3 : 3 ≤ p := by omega
  obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
  set L := Nat.log 2 (p - 1)
  have hH_lt_p : dyadicH p < p := dyadicH_lt hp5
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  -- Core level analysis for any `S + 1 ≤ c ≤ L` (`h = 2 ^ c`)
  have hlevel : ∀ c : ℕ, S + 1 ≤ c → c ≤ L →
      (U.filter (fun u => 2 ^ c ∣ u)).card = 1 ∧
      ((U.filter (fun u => ¬ 2 ^ c ∣ u) : Set ℕ).PairwiseDisjoint (badBlock (2 ^ c) p)) ∧
      (U.filter (fun u => ¬ 2 ^ c ∣ u)).biUnion (badBlock (2 ^ c) p) = dyadicUnits (2 ^ c) p := by
    intro c hc_lo hc_hi
    have hc1 : 1 ≤ c := by omega
    set h := 2 ^ c
    have hh_pos : 0 < h := Nat.pow_pos (by decide)
    have hh_lt_p : h < p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hc_hi) hH_lt_p
    have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
    have h1h_gt_1p : 1 / (p : ℝ) < 1 / (h : ℝ) :=
      one_div_lt_one_div_of_lt hhR (Nat.cast_lt.mpr hh_lt_p)
    have hh_dvd_H : h ∣ dyadicH p := Nat.pow_dvd_pow 2 hc_hi
    have hh0_dvd_h : 2 ^ (S + 1) ∣ h := Nat.pow_dvd_pow 2 hc_lo
    set qH : ℕ := dyadicH p / h
    have hH_eq : dyadicH p = h * qH := (Nat.mul_div_cancel' hh_dvd_H).symm
    have hqH_pos : 0 < qH := by
      rcases Nat.eq_zero_or_pos qH with h0 | hpos
      · rw [h0, mul_zero] at hH_eq; have := dyadicH_ge_four hp5; omega
      · exact hpos
    -- Step 1: Testing `t = 1 / h` (`k = qH * p`) forces `U.filter (h ∣ ·)` nonempty!
    have hdiv_nonempty : (U.filter (fun u => h ∣ u)).Nonempty := by
      set k₁ : ℤ := ((qH * p : ℕ) : ℤ)
      have hscale₁ : ∀ m : ℕ,
          (m : ℝ) * ((k₁ : ℝ) / ((dyadicH p * p : ℕ) : ℝ)) = (m : ℝ) / (h : ℝ) := by
        intro m
        dsimp only [k₁]
        rw [hH_eq]
        have hqR : (qH : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqH_pos.ne'
        have hpR_ne : (p : ℝ) ≠ 0 := hpR.ne'
        push_cast; field_simp
      rcases hno k₁ with ⟨u, huU, hbad_u⟩ | ⟨w, hwW, hbad_w⟩
      · rw [hscale₁ u] at hbad_u
        by_cases hdu : h ∣ u
        · exact ⟨u, Finset.mem_filter.mpr ⟨huU, hdu⟩⟩
        · exfalso
          have hge := dist1_div_ge_of_not_dvd hh_pos hdu
          linarith
      · exfalso
        rw [hscale₁ (p * w)] at hbad_w
        have hnd_pw : ¬ h ∣ p * w := by
          intro hd
          have hcop_hp : Nat.Coprime h p := coprime_two_pow_prime hp hp3
          have hdw : h ∣ w := hcop_hp.dvd_of_dvd_mul_left hd
          exact hW_val2 w hwW (dvd_trans hh0_dvd_h hdw)
        have hge := dist1_div_ge_of_not_dvd hh_pos hnd_pw
        linarith
    -- Step 2: Every `k₀ ∈ dyadicUnits h p` (`k = qH * k₀`) is blocked by some `u ∈ U` with `¬ h ∣ u`
    have hcover : dyadicUnits h p ⊆
        (U.filter (fun u => ¬ h ∣ u)).biUnion (badBlock h p) := by
      intro k₀ hk₀
      rcases Finset.mem_filter.mp hk₀ with ⟨_, hk₀_odd, hk₀_np⟩
      set k₂ : ℤ := ((qH * k₀ : ℕ) : ℤ)
      have hscale₂ : ∀ m : ℕ,
          (m : ℝ) * ((k₂ : ℝ) / ((dyadicH p * p : ℕ) : ℝ)) =
            (m : ℝ) * (k₀ : ℝ) / ((h * p : ℕ) : ℝ) := by
        intro m
        dsimp only [k₂]
        rw [hH_eq]
        have hqR : (qH : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqH_pos.ne'
        push_cast; field_simp
      rcases hno k₂ with ⟨u, huU, hbad_u⟩ | ⟨w, hwW, hbad_w⟩
      · rw [hscale₂ u] at hbad_u
        by_cases hdu : h ∣ u
        · exfalso
          obtain ⟨u', rfl⟩ := hdu
          have halg : ((h * u' : ℕ) : ℝ) * (k₀ : ℝ) / ((h * p : ℕ) : ℝ) =
              ((u' * k₀ : ℕ) : ℝ) / (p : ℝ) := by
            have hh_ne : (h : ℝ) ≠ 0 := hhR.ne'
            push_cast; field_simp
          rw [halg] at hbad_u
          have hnd_p : ¬ p ∣ u' * k₀ := by
            intro hd
            rcases hp.dvd_mul.mp hd with hd1 | hd2
            · exact hU_nd (h * u') huU (dvd_mul_of_dvd_right hd1 h)
            · exact hk₀_np (Nat.mod_eq_zero_of_dvd hd2)
          have hge := dist1_div_ge_of_not_dvd hp.pos hnd_p
          linarith
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hdu⟩,
            Finset.mem_filter.mpr ⟨hk₀, hbad_u⟩⟩
      · exfalso
        rw [hscale₂ (p * w)] at hbad_w
        have halg : ((p * w : ℕ) : ℝ) * (k₀ : ℝ) / ((h * p : ℕ) : ℝ) =
            ((w * k₀ : ℕ) : ℝ) / (h : ℝ) := by
          have hp_ne : (p : ℝ) ≠ 0 := hpR.ne'
          push_cast; field_simp
        rw [halg] at hbad_w
        have hnd_h : ¬ h ∣ w * k₀ := by
          intro hd
          have hcop_hk : Nat.Coprime h k₀ :=
            Nat.Coprime.pow_left c (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hk₀_odd))
          have hdw : h ∣ w := hcop_hk.dvd_of_dvd_mul_right hd
          exact hW_val2 w hwW (dvd_trans hh0_dvd_h hdw)
        have hge := dist1_div_ge_of_not_dvd hh_pos hnd_h
        linarith
    have hsub_G : (U.filter (fun u => ¬ h ∣ u)).biUnion (badBlock h p) ⊆ dyadicUnits h p := by
      intro k hk
      obtain ⟨u, _, hku⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_filter.mp hku).1
    have heq_G : (U.filter (fun u => ¬ h ∣ u)).biUnion (badBlock h p) = dyadicUnits h p :=
      Finset.Subset.antisymm hsub_G hcover
    -- Step 3: Cardinality squeeze forces `|(U.filter (h ∣ ·))| = 1` and pairwise disjointness!
    have hsplit_U : (U.filter (fun u => h ∣ u)).card + (U.filter (fun u => ¬ h ∣ u)).card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have hdiv_ge1 : 1 ≤ (U.filter (fun u => h ∣ u)).card := Finset.one_le_card.mpr hdiv_nonempty
    have hnd_le : (U.filter (fun u => ¬ h ∣ u)).card ≤ (p - 1) / 2 := by omega
    have hG_card : (dyadicUnits h p).card = ((p - 1) / 2) * h := by
      rw [card_dyadicUnits hc1 hp hp3]
      have hh_2 : h = 2 * 2 ^ (c - 1) := (two_pow_pred_mul hc1).symm
      have hp1_even : 2 * ((p - 1) / 2) = p - 1 := by omega
      calc 2 ^ (c - 1) * (p - 1) = 2 ^ (c - 1) * (2 * ((p - 1) / 2)) := by rw [hp1_even]
        _ = ((p - 1) / 2) * (2 * 2 ^ (c - 1)) := by ring
        _ = ((p - 1) / 2) * h := by rw [← hh_2]
    have hsum_blocks : ∑ u ∈ U.filter (fun u => ¬ h ∣ u), (badBlock h p u).card =
        (U.filter (fun u => ¬ h ∣ u)).card * h := by
      have hcongr : ∑ u ∈ U.filter (fun u => ¬ h ∣ u), (badBlock h p u).card =
          ∑ _u ∈ U.filter (fun u => ¬ h ∣ u), h := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rcases Finset.mem_filter.mp hu with ⟨huU, hnd⟩
        exact card_badBlock_general hc1 hp hp5 hh_lt_p (hU_pos u huU) (hU_nd u huU) hnd
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hbiU_le : ((U.filter (fun u => ¬ h ∣ u)).biUnion (badBlock h p)).card ≤
        ∑ u ∈ U.filter (fun u => ¬ h ∣ u), (badBlock h p u).card := Finset.card_biUnion_le
    rw [heq_G, hG_card, hsum_blocks] at hbiU_le
    have hmul_le : (U.filter (fun u => ¬ h ∣ u)).card * h ≤ ((p - 1) / 2) * h :=
      Nat.mul_le_mul_right h hnd_le
    have hnd_eq : (U.filter (fun u => ¬ h ∣ u)).card = (p - 1) / 2 := by
      have heq_mul : (U.filter (fun u => ¬ h ∣ u)).card * h = ((p - 1) / 2) * h := by omega
      exact Nat.eq_of_mul_eq_mul_right hh_pos heq_mul
    have hdiv_eq1 : (U.filter (fun u => h ∣ u)).card = 1 := by omega
    have hcard_eq_sum : ((U.filter (fun u => ¬ h ∣ u)).biUnion (badBlock h p)).card =
        ∑ u ∈ U.filter (fun u => ¬ h ∣ u), (badBlock h p u).card := by
      rw [heq_G, hG_card, hsum_blocks, hnd_eq]
    exact ⟨hdiv_eq1, pairwiseDisjoint_of_card_biUnion_eq _ _ hcard_eq_sum, heq_G⟩
  -- Extract unique `E ∈ U` with `dyadicH p ∣ E` from `c = L`
  have hS_le_L : S + 1 ≤ L := by
    by_contra hgt
    have hpow : 2 ^ L < 2 ^ (S + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h0_le' : 2 ^ (S + 1) ≤ 2 ^ L := h0_le
    omega
  obtain ⟨hH_card1, _, _⟩ := hlevel L hS_le_L le_rfl
  obtain ⟨E, hE_filt⟩ := Finset.card_eq_one.mp hH_card1
  have hE_mem_filt : E ∈ U.filter (fun u => dyadicH p ∣ u) :=
    hE_filt ▸ Finset.mem_singleton_self E
  rcases Finset.mem_filter.mp hE_mem_filt with ⟨hEU, hHE⟩
  -- For every `S + 1 ≤ c ≤ L`, since `2 ^ c ∣ dyadicH p ∣ E` and `|(U.filter (2^c ∣ ·))| = 1`,
  -- we have `U.filter (¬ 2^c ∣ ·) = U.erase E`!
  have hfilt_eq_erase : ∀ c : ℕ, S + 1 ≤ c → c ≤ L →
      U.filter (fun u => ¬ 2 ^ c ∣ u) = U.erase E := by
    intro c hc_lo hc_hi
    obtain ⟨hc_card1, _, _⟩ := hlevel c hc_lo hc_hi
    have hE_div_c : 2 ^ c ∣ E := dvd_trans (Nat.pow_dvd_pow 2 hc_hi) hHE
    have hE_in_c : E ∈ U.filter (fun u => 2 ^ c ∣ u) := Finset.mem_filter.mpr ⟨hEU, hE_div_c⟩
    obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hc_card1
    have he'_E : E = e' := Finset.mem_singleton.mp (he'_eq ▸ hE_in_c)
    subst he'_E
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨huU, hnd⟩
      exact ⟨fun h => by subst h; exact hnd hE_div_c, huU⟩
    · rintro ⟨hne, huU⟩
      refine ⟨huU, fun hd => hne ?_⟩
      exact Finset.mem_singleton.mp (he'_eq ▸ Finset.mem_filter.mpr ⟨huU, hd⟩)
  refine ⟨E, hEU, hHE, ?_, ?_⟩
  · intro u hu
    rw [← hfilt_eq_erase (S + 1) le_rfl hS_le_L] at hu
    exact (Finset.mem_filter.mp hu).2
  · intro c hc_lo hc_hi
    obtain ⟨_, hpd, hbiU⟩ := hlevel c hc_lo hc_hi
    rw [hfilt_eq_erase c hc_lo hc_hi] at hpd hbiU
    exact ⟨hpd, hbiU⟩

/-! ## §4  Normal-Operator and `𝔽₂`-Frobenius Parity Obstruction (Lemma 4.5) -/

/-- Lift an odd natural number `u` to a unit in `(ZMod (2 ^ r))ˣ`. -/
def unitOfOdd (r u : ℕ) (hu : u % 2 = 1) : (ZMod (2 ^ r))ˣ :=
  ZMod.unitOfCoprime u (Nat.Coprime.pow_right r (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu)))

theorem val_unitOfOdd {r u : ℕ} (hu : u % 2 = 1) :
    ((unitOfOdd r u hu : ZMod (2 ^ r))).val = u % (2 ^ r) := by
  have : NeZero (2 ^ r) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  unfold unitOfOdd
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]

theorem val_unit_odd_and_lt {r : ℕ} (hr : 1 ≤ r) (a : (ZMod (2 ^ r))ˣ) :
    1 ≤ (a : ZMod (2 ^ r)).val ∧ (a : ZMod (2 ^ r)).val < 2 ^ r ∧
    (a : ZMod (2 ^ r)).val % 2 = 1 := by
  have : NeZero (2 ^ r) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  have hlt : (a : ZMod (2 ^ r)).val < 2 ^ r := ZMod.val_lt _
  have hcop : Nat.Coprime (a : ZMod (2 ^ r)).val (2 ^ r) := ZMod.val_coe_unit_coprime a
  have h2dvd : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  have hodd : (a : ZMod (2 ^ r)).val % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (a : ZMod (2 ^ r)).val with hev | hod
    · exfalso
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (Nat.dvd_of_mod_eq_zero hev) h2dvd hcop
    · exact hod
  exact ⟨by omega, hlt, hodd⟩

/-- Integer-valued antisymmetric Legendre difference
`Δ_{2^r}(a) = (χ(ã) - χ(2^r - ã)) / 2 ∈ {-1, 0, 1}`. -/
def deltaDyadic (p r : ℕ) (a : (ZMod (2 ^ r))ˣ) : ℤ :=
  (quadChi p ((a : ZMod (2 ^ r)).val : ℤ) -
   quadChi p (((2 ^ r - (a : ZMod (2 ^ r)).val : ℕ)) : ℤ)) / 2

private theorem two_mul_deltaDyadic {p r : ℕ} (hr : 1 ≤ r) (hh_lt_p : 2 ^ r < p)
    (a : (ZMod (2 ^ r))ˣ) :
    2 * deltaDyadic p r a =
      quadChi p ((a : ZMod (2 ^ r)).val : ℤ) -
      quadChi p (((2 ^ r - (a : ZMod (2 ^ r)).val : ℕ)) : ℤ) ∧
    |deltaDyadic p r a| ≤ 1 := by
  obtain ⟨ha1, ha_lt, _⟩ := val_unit_odd_and_lt hr a
  have h1_nz : (((a : ZMod (2 ^ r)).val : ℤ) : ZMod p) ≠ 0 := fun h0 => by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have := Nat.le_of_dvd ha1 (Int.natCast_dvd_natCast.mp hd)
    omega
  have h2_nz : ((((2 ^ r - (a : ZMod (2 ^ r)).val : ℕ)) : ℤ) : ZMod p) ≠ 0 := fun h0 => by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have := Nat.le_of_dvd (by omega : 0 < 2 ^ r - (a : ZMod (2 ^ r)).val)
      (Int.natCast_dvd_natCast.mp hd)
    omega
  unfold deltaDyadic
  rcases quadChi_eq_one_or_neg_one h1_nz with c1 | c1 <;>
    rcases quadChi_eq_one_or_neg_one h2_nz with c2 | c2 <;>
    rw [c1, c2] <;> norm_num

private theorem deltaDyadic_eq_zero_of_zmod2 {p r : ℕ} (hr : 1 ≤ r) (hh_lt_p : 2 ^ r < p)
    (a : (ZMod (2 ^ r))ˣ) (hz2 : (deltaDyadic p r a : ZMod 2) = 0) :
    deltaDyadic p r a = 0 := by
  have habs := (two_mul_deltaDyadic hr hh_lt_p a).2
  rw [abs_le] at habs
  have hdvd : (2 : ℤ) ∣ deltaDyadic p r a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz2
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- Translation endomorphism `(L_g f)(a) = f(g * a)` on `(Γ → ZMod 2)`. -/
def transEndF2 {Γ : Type*} [CommGroup Γ] (g : Γ) : Module.End (ZMod 2) (Γ → ZMod 2) where
  toFun f a := f (g * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem commute_transEndF2 {Γ : Type*} [CommGroup Γ] (g₁ g₂ : Γ) :
    Commute (transEndF2 g₁) (transEndF2 g₂) := by
  apply LinearMap.ext; intro f; funext a
  change f (g₂ * (g₁ * a)) = f (g₁ * (g₂ * a))
  rw [← mul_assoc, mul_comm g₂ g₁, mul_assoc]

private theorem add_sq_char_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hchar : ∀ v : V, v + v = 0)
    (X Y : Module.End (ZMod 2) V) (hcomm : Commute X Y) :
    (X + Y) ^ 2 = X ^ 2 + Y ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, hcomm.eq, sq, sq]
  apply LinearMap.ext; intro v
  simp only [LinearMap.add_apply]
  rw [add_assoc ((X * X) v) ((Y * X) v) ((Y * X) v + (Y * Y) v),
    ← add_assoc ((Y * X) v) ((Y * X) v) ((Y * Y) v), hchar ((Y * X) v), zero_add]

private theorem sum_sq_char_two {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hchar : ∀ v : V, v + v = 0)
    (s : Finset ι) (E : ι → Module.End (ZMod 2) V)
    (hcomm : ∀ i j, Commute (E i) (E j)) :
    (∑ i ∈ s, E i) ^ 2 = ∑ i ∈ s, (E i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hcomm_sum : Commute (E a) (∑ i ∈ t, E i) :=
      Commute.sum_right t _ _ fun i _ => hcomm a i
    rw [add_sq_char_two hchar _ _ hcomm_sum, ih]

private theorem sum_pow_two_pow_char_two {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hchar : ∀ v : V, v + v = 0)
    (s : Finset ι) (E : ι → Module.End (ZMod 2) V)
    (hcomm : ∀ i j, Commute (E i) (E j)) :
    ∀ k : ℕ, (∑ i ∈ s, E i) ^ (2 ^ k) = ∑ i ∈ s, (E i) ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, pow_mul, sum_pow_two_pow_char_two hchar s E hcomm k,
      sum_sq_char_two hchar s (fun i => (E i) ^ (2 ^ k))
        (fun i j => (hcomm i j).pow_pow _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]

private theorem transEndF2_pow_apply {Γ : Type*} [CommGroup Γ] (g : Γ) :
    ∀ (m : ℕ) (f : Γ → ZMod 2) (a : Γ),
      (((transEndF2 g) ^ m) f) a = f (g ^ m * a)
  | 0, _, a => by simp
  | m + 1, f, a => by
    rw [pow_succ']
    change (transEndF2 g) (((transEndF2 g) ^ m) f) a = _
    change (((transEndF2 g) ^ m) f) (g * a) = _
    rw [transEndF2_pow_apply g m f (g * a), ← mul_assoc, ← pow_succ]

/-- `𝔽₂`-Frobenius injectivity on `Γ_m = (ZMod (2^r))ˣ` (`r ≥ 1`): an odd sum of translation
operators is invertible (`T ^ (2^(r-1)) = id`), hence `T f = 0 → f = 0`. -/
private theorem frobenius_f2_inj {ι : Type*} {r : ℕ} (hr : 1 ≤ r)
    (s : Finset ι) (hs_odd : s.card % 2 = 1)
    (g : ι → (ZMod (2 ^ r))ˣ)
    (f : (ZMod (2 ^ r))ˣ → ZMod 2)
    (hzero : ∀ a : (ZMod (2 ^ r))ˣ, ∑ i ∈ s, f (g i * a) = 0) :
    ∀ a : (ZMod (2 ^ r))ˣ, f a = 0 := by
  have : NeZero (2 ^ r) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  have hcard_Γ : Fintype.card (ZMod (2 ^ r))ˣ = 2 ^ (r - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hr]
    simp
  have hchar : ∀ fn : (ZMod (2 ^ r))ˣ → ZMod 2, fn + fn = 0 :=
    fun fn => funext fun a => zmod2_add_self (fn a)
  set T : Module.End (ZMod 2) ((ZMod (2 ^ r))ˣ → ZMod 2) := ∑ i ∈ s, transEndF2 (g i)
  have hTf : T f = 0 := by
    funext a
    dsimp only [T]
    rw [LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
    exact hzero a
  have hT_pow0 : (T ^ (2 ^ (r - 1))) f = 0 := by
    have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by decide)
    rw [← Nat.sub_add_cancel hpos, pow_succ]
    change (T ^ (2 ^ (r - 1) - 1)) (T f) = 0
    rw [hTf, map_zero]
  have hT_pow_id : T ^ (2 ^ (r - 1)) = 1 := by
    dsimp only [T]
    rw [sum_pow_two_pow_char_two hchar s (fun i => transEndF2 (g i))
      (fun i j => commute_transEndF2 (g i) (g j)) (r - 1)]
    have hterm_id : ∀ i ∈ s, (transEndF2 (g i)) ^ (2 ^ (r - 1)) = 1 := by
      intro i _
      apply LinearMap.ext; intro fn; funext a
      rw [transEndF2_pow_apply, ← hcard_Γ, pow_card_eq_one, one_mul]
      rfl
    rw [Finset.sum_congr rfl hterm_id, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    have hcast_odd : (s.card : ZMod 2) = 1 := by
      have hm : (s.card : ZMod 2) = ((s.card % 2 : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_mod]
      rw [hm, hs_odd, Nat.cast_one]
    rw [hcast_odd, one_smul]
  intro a
  have h := congrFun hT_pow0 a
  rw [hT_pow_id, Pi.zero_apply] at h
  exact h

/-- Fiber Legendre sum on `badBlock (2^r) p v` (`r ≥ 2`, `v` odd, `p % 4 = 3`):
`∑ k ∈ badBlock ∩ fiber(a), quadChi p k = 2 * quadChi p v * deltaDyadic p r (v * a)`. -/
private theorem sum_quadChi_badBlock_odd_fiber {r p v : ℕ} (hr : 2 ≤ r)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hmod4 : p % 4 = 3) (hh_lt_p : 2 ^ r < p)
    (hv_odd : v % 2 = 1) (hv_nd : ¬ p ∣ v)
    (a : (ZMod (2 ^ r))ˣ) :
    ∑ k ∈ (badBlock (2 ^ r) p v).filter (fun k => k % (2 ^ r) = (a : ZMod (2 ^ r)).val),
      quadChi p (k : ℤ) =
    2 * quadChi p (v : ℤ) * deltaDyadic p r (unitOfOdd r v hv_odd * a) := by
  have hp3 : 3 ≤ p := by omega
  have hr1 : 1 ≤ r := by omega
  have : NeZero (2 ^ r) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  obtain ⟨v_inv, hinv_lt, hinv_mul, hinj, himg⟩ :=
    badBlock_odd_param hr1 hp hp5 hh_lt_p hv_odd hv_nd
  set f : ℕ × Bool → ℕ :=
    fun ds => (v_inv * (if ds.2 then ds.1 else 2 ^ r * p - ds.1)) % (2 ^ r * p)
  set va : (ZMod (2 ^ r))ˣ := unitOfOdd r v hv_odd * a
  obtain ⟨hva1, hva_lt, hva_odd⟩ := val_unit_odd_and_lt hr1 va
  set d₀ : ℕ := (va : ZMod (2 ^ r)).val
  have hd₀_mem : d₀ ∈ oddBelow (2 ^ r) := mem_oddBelow_iff.mpr ⟨hva_lt, hva_odd⟩
  have hd₁_mem : 2 ^ r - d₀ ∈ oddBelow (2 ^ r) := mem_oddBelow_iff.mpr ⟨by omega, by
    obtain ⟨m2, hm2⟩ := two_dvd_two_pow hr1; omega⟩
  have hva_mod : (v * (a : ZMod (2 ^ r)).val) % (2 ^ r) = d₀ := by
    dsimp only [d₀, va]
    rw [Units.val_mul, ZMod.val_mul, val_unitOfOdd hv_odd, Nat.mod_mul_mod]
  have hmul_f : ∀ d ∈ oddBelow (2 ^ r), ∀ b : Bool,
      (v * f (d, b)) % (2 ^ r * p) = if b then d else 2 ^ r * p - d := by
    intro d hd b
    obtain ⟨hd_lt, _⟩ := mem_oddBelow_iff.mp hd
    set rad := if b then d else 2 ^ r * p - d
    have hrad_lt : rad < 2 ^ r * p := by
      dsimp only [rad]; split_ifs
      · nlinarith
      · have : 0 < d := by have := (mem_oddBelow_iff.mp hd).2; omega
        have : d ≤ 2 ^ r * p := by nlinarith
        omega
    dsimp only [f]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (v * v_inv), hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hrad_lt]
  have hcop_vh : Nat.Coprime v (2 ^ r) :=
    Nat.Coprime.pow_right r (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hv_odd))
  -- Identify the exact two `(d, b)` pairs whose `f (d, b) % (2^r) = a.val`
  have hfiber_iff : ∀ d ∈ oddBelow (2 ^ r), ∀ b : Bool,
      f (d, b) % (2 ^ r) = (a : ZMod (2 ^ r)).val ↔
        ((b = true ∧ d = d₀) ∨ (b = false ∧ d = 2 ^ r - d₀)) := by
    intro d hd b
    obtain ⟨hd_lt, _⟩ := mem_oddBelow_iff.mp hd
    have hhdvd : 2 ^ r ∣ 2 ^ r * p := dvd_mul_right (2 ^ r) p
    have hvf_mod : (v * (f (d, b) % (2 ^ r))) % (2 ^ r) =
        (if b then d else 2 ^ r * p - d) % (2 ^ r) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.mod_mod_of_dvd (v * f (d, b)) hhdvd, hmul_f d hd b]
    have hsub_mod_h : (2 ^ r * p - d) % (2 ^ r) = 2 ^ r - d := by
      have hrew : 2 ^ r * p - d = (2 ^ r - d) + 2 ^ r * (p - 1) := by
        have : 2 ^ r * (p - 1) + 2 ^ r = 2 ^ r * p := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hp.pos]
        omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hmod_eq
      rw [hmod_eq, hva_mod] at hvf_mod
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hsub_mod_h] at hvf_mod
        exact Or.inr ⟨rfl, by omega⟩
      · simp only [↓reduceIte, Nat.mod_eq_of_lt hd_lt] at hvf_mod
        exact Or.inl ⟨rfl, hvf_mod.symm⟩
    · intro hor
      have h1 : (v * (f (d, b) % (2 ^ r))) % (2 ^ r) =
          (v * (a : ZMod (2 ^ r)).val) % (2 ^ r) := by
        rw [hva_mod, hvf_mod]
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [↓reduceIte, Nat.mod_eq_of_lt hva_lt]
        · simp only [Bool.false_eq_true, ↓reduceIte, hsub_mod_h]
          omega
      set rem_f : ℕ := f (d, b) % (2 ^ r)
      have hdvd_diff : ((2 ^ r : ℕ) : ℤ) ∣
          (v : ℤ) * ((rem_f : ℤ) - ((a : ZMod (2 ^ r)).val : ℤ)) := by
        have hm : (v : ℤ) * (rem_f : ℤ) ≡
            (v : ℤ) * ((a : ZMod (2 ^ r)).val : ℤ) [ZMOD ((2 ^ r : ℕ) : ℤ)] :=
          by exact_mod_cast Int.natCast_modEq_iff.mpr h1
        have hd := Int.modEq_iff_dvd.mp hm.symm
        convert hd using 1; ring
      have hdvd2 := (Nat.isCoprime_iff_coprime.mpr hcop_vh).symm.dvd_of_dvd_mul_left hdvd_diff
      obtain ⟨q_d, hq_d⟩ := hdvd2
      have hf_lt : rem_f < 2 ^ r := Nat.mod_lt _ (Nat.pow_pos (by decide))
      obtain ⟨_, ha_lt, _⟩ := val_unit_odd_and_lt hr1 a
      have hf0Z : (0 : ℤ) ≤ (rem_f : ℤ) := Nat.cast_nonneg _
      have ha0Z : (0 : ℤ) ≤ (((a : ZMod (2 ^ r)).val : ℕ) : ℤ) := Nat.cast_nonneg _
      have hf_ltZ : (rem_f : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast hf_lt
      have ha_ltZ : (((a : ZMod (2 ^ r)).val : ℕ) : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast ha_lt
      have hq0 : q_d = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
      rw [hq0, mul_zero] at hq_d
      have heqZ : (rem_f : ℤ) = (((a : ZMod (2 ^ r)).val : ℕ) : ℤ) := by linarith
      exact_mod_cast heqZ
  -- Hence the filtered fiber is the 2-element set `{f (d₀, true), f (2^r - d₀, false)}`!
  have hfilt_eq : (badBlock (2 ^ r) p v).filter (fun k => k % (2 ^ r) = (a : ZMod (2 ^ r)).val) =
      ({(d₀, true), (2 ^ r - d₀, false)} : Finset (ℕ × Bool)).image f := by
    rw [← himg]
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨d, b⟩, ⟨hd, hb⟩, rfl⟩, hmod⟩
      rcases (hfiber_iff d hd b).mp hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(d₀, true), Or.inl rfl, rfl⟩
      · exact ⟨(2 ^ r - d₀, false), Or.inr rfl, rfl⟩
    · rintro ⟨⟨d, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨⟨(d₀, true), ⟨hd₀_mem, Or.inl rfl⟩, rfl⟩,
          (hfiber_iff d₀ hd₀_mem true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨⟨(2 ^ r - d₀, false), ⟨hd₁_mem, Or.inr rfl⟩, rfl⟩,
          (hfiber_iff (2 ^ r - d₀) hd₁_mem false).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hne_pair : f (d₀, true) ≠ f (2 ^ r - d₀, false) := by
    intro heq
    have hsub : ({(d₀, true), (2 ^ r - d₀, false)} : Finset (ℕ × Bool)) ⊆
        oddBelow (2 ^ r) ×ˢ ({true, false} : Finset Bool) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_product.mpr ⟨hd₀_mem, by simp⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_product.mpr ⟨hd₁_mem, by simp⟩
    have hinj_eq := hinj (hsub (Finset.mem_insert_self _ _))
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) heq
    simp at hinj_eq
  rw [hfilt_eq, Finset.image_insert, Finset.image_singleton, Finset.sum_pair hne_pair]
  -- Evaluate `quadChi p` on `f (d₀, true)` and `f (2^r - d₀, false)`
  have hv_ndZ : ¬ (p : ℤ) ∣ (v : ℤ) := fun hd => hv_nd (Int.natCast_dvd_natCast.mp hd)
  have hchi_v_sq : quadChi p (v : ℤ) * quadChi p (v : ℤ) = 1 := quadChi_sq_of_not_dvd hv_ndZ
  have hchi_t : quadChi p (f (d₀, true) : ℤ) = quadChi p (v : ℤ) * quadChi p (d₀ : ℤ) := by
    have hm1 : (v * f (d₀, true)) % (2 ^ r * p) = d₀ := hmul_f d₀ hd₀_mem true
    have hm_p : (v : ℤ) * (f (d₀, true) : ℤ) ≡ (d₀ : ℤ) [ZMOD (p : ℤ)] := by
      have hp_dvd : p ∣ 2 ^ r * p := dvd_mul_left p (2 ^ r)
      have hnat : (v * f (d₀, true)) % p = d₀ % p := by
        rw [← Nat.mod_mod_of_dvd (v * _) hp_dvd, hm1]
      exact_mod_cast Int.natCast_modEq_iff.mpr hnat
    have hprod := quadChi_congr hm_p
    rw [quadChi_mul hp hp3] at hprod
    calc quadChi p (f (d₀, true) : ℤ)
        = (quadChi p (v : ℤ) * quadChi p (v : ℤ)) * quadChi p (f (d₀, true) : ℤ) := by
            rw [hchi_v_sq, one_mul]
      _ = quadChi p (v : ℤ) * (quadChi p (v : ℤ) * quadChi p (f (d₀, true) : ℤ)) := by ring
      _ = quadChi p (v : ℤ) * quadChi p (d₀ : ℤ) := by rw [hprod]
  have hchi_f : quadChi p (f (2 ^ r - d₀, false) : ℤ) =
      -quadChi p (v : ℤ) * quadChi p (((2 ^ r - d₀ : ℕ)) : ℤ) := by
    have hm1 : (v * f (2 ^ r - d₀, false)) % (2 ^ r * p) = 2 ^ r * p - (2 ^ r - d₀) :=
      hmul_f (2 ^ r - d₀) hd₁_mem false
    have hm_p : (v : ℤ) * (f (2 ^ r - d₀, false) : ℤ) ≡
        -(((2 ^ r - d₀ : ℕ)) : ℤ) [ZMOD (p : ℤ)] := by
      have hdiv := Nat.div_add_mod (v * f (2 ^ r - d₀, false)) (2 ^ r * p)
      rw [hm1] at hdiv
      refine Int.modEq_iff_dvd.mpr
        ⟨-(((2 ^ r * ((v * f (2 ^ r - d₀, false)) / (2 ^ r * p) + 1) : ℕ)) : ℤ), ?_⟩
      have hnat : v * f (2 ^ r - d₀, false) + (2 ^ r - d₀) =
          p * (2 ^ r * ((v * f (2 ^ r - d₀, false)) / (2 ^ r * p) + 1)) := by
        have hpos_sub : 2 ^ r - d₀ ≤ 2 ^ r * p :=
          le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ hp.pos)
        have hmul_Dist : p * (2 ^ r * ((v * f (2 ^ r - d₀, false)) / (2 ^ r * p) + 1)) =
            (2 ^ r * p) * ((v * f (2 ^ r - d₀, false)) / (2 ^ r * p)) + 2 ^ r * p := by ring
        omega
      have hZ : (v : ℤ) * (f (2 ^ r - d₀, false) : ℤ) + (((2 ^ r - d₀ : ℕ)) : ℤ) =
          (p : ℤ) * (((2 ^ r * ((v * f (2 ^ r - d₀, false)) / (2 ^ r * p) + 1) : ℕ)) : ℤ) := by
        exact_mod_cast hnat
      linarith
    have hprod := quadChi_congr hm_p
    rw [quadChi_mul hp hp3,
      show -(((2 ^ r - d₀ : ℕ)) : ℤ) = (-1) * (((2 ^ r - d₀ : ℕ)) : ℤ) by ring,
      quadChi_mul hp hp3, quadChi_neg_one_of_mod4_eq_3 hp hmod4] at hprod
    calc quadChi p (f (2 ^ r - d₀, false) : ℤ)
        = (quadChi p (v : ℤ) * quadChi p (v : ℤ)) * quadChi p (f (2 ^ r - d₀, false) : ℤ) := by
            rw [hchi_v_sq, one_mul]
      _ = quadChi p (v : ℤ) * (quadChi p (v : ℤ) * quadChi p (f (2 ^ r - d₀, false) : ℤ)) := by
            ring
      _ = -quadChi p (v : ℤ) * quadChi p (((2 ^ r - d₀ : ℕ)) : ℤ) := by rw [hprod]; ring
  rw [hchi_t, hchi_f]
  have h2delta := (two_mul_deltaDyadic hr1 hh_lt_p va).1
  dsimp only [d₀]
  calc quadChi p (v : ℤ) * quadChi p ((va : ZMod (2 ^ r)).val : ℤ) +
        -quadChi p (v : ℤ) * quadChi p (((2 ^ r - (va : ZMod (2 ^ r)).val : ℕ)) : ℤ)
      = quadChi p (v : ℤ) * (quadChi p ((va : ZMod (2 ^ r)).val : ℤ) -
          quadChi p (((2 ^ r - (va : ZMod (2 ^ r)).val : ℕ)) : ℤ)) := by ring
    _ = quadChi p (v : ℤ) * (2 * deltaDyadic p r va) := by rw [← h2delta]
    _ = 2 * quadChi p (v : ℤ) * deltaDyadic p r va := by ring

private theorem add_half_mod_two_mul_ne {M x : ℕ} (hM : 0 < M) (hx : x < 2 * M) :
    (x + M) % (2 * M) ≠ x := by
  by_cases hlt : x + M < 2 * M
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hmod : (x + M) % (2 * M) = x + M - 2 * M := by
      have hrew : x + M = (x + M - 2 * M) + (2 * M) * 1 := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

private theorem mod_lt_two_mul_eq {M x : ℕ} (hx : x < 2 * M) :
    (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M = x - M) := by
  rcases Nat.lt_or_ge x M with hlt | hge
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · refine Or.inr ⟨hge, ?_⟩
    have hrew : x = (x - M) + M * 1 := by omega
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem mod_two_mul_cases_of_mod_eq {M x y : ℕ} (_hM : 0 < M)
    (hx : x < 2 * M) (hy : y < 2 * M) (hmod : x % M = y % M) :
    x = y ∨ (x + M) % (2 * M) = y := by
  rcases mod_lt_two_mul_eq hx with ⟨hx_lt, hxm⟩ | ⟨hx_ge, hxm⟩ <;>
    rcases mod_lt_two_mul_eq hy with ⟨hy_lt, hym⟩ | ⟨hy_ge, hym⟩
  · left; omega
  · right
    have hx_eq : x + M = y := by omega
    rw [hx_eq, Nat.mod_eq_of_lt hy]
  · right
    have hx_eq : x + M = y + (2 * M) * 1 := by omega
    rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · left; omega

/-- Fiber Legendre sum on `badBlock (2 * M) p (2 * v)` (`M = 2^m_exp`, `m_exp ≥ 1`, `v` odd):
equals `0` when `m_exp = 1` (`M = 2`), and `2 * quadChi p v * deltaDyadic p m_exp (v * (a mod M))`
when `m_exp ≥ 2` (`M ≥ 4`). -/
private theorem sum_quadChi_badBlock_two_mul_fiber {m_exp p v : ℕ} (hm : 1 ≤ m_exp)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hmod4 : p % 4 = 3) (h2M_lt_p : 2 ^ (m_exp + 1) < p)
    (hv_odd : v % 2 = 1) (hv_nd : ¬ p ∣ v)
    (a : (ZMod (2 ^ (m_exp + 1)))ˣ) :
    ∑ k ∈ (badBlock (2 ^ (m_exp + 1)) p (2 * v)).filter
        (fun k => k % (2 ^ (m_exp + 1)) = (a : ZMod (2 ^ (m_exp + 1))).val),
      quadChi p (k : ℤ) =
    if _hm2 : 2 ≤ m_exp then
      2 * quadChi p (v : ℤ) *
        deltaDyadic p m_exp
          (unitOfOdd m_exp v hv_odd *
            unitOfOdd m_exp (a : ZMod (2 ^ (m_exp + 1))).val
              (val_unit_odd_and_lt (Nat.le_succ_of_le hm) a).2.2)
    else 0 := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
  set M := 2 ^ m_exp
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hM_lt_p : M < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) h2M_lt_p
  have h2M_eq : 2 ^ (m_exp + 1) = 2 * M := by dsimp only [M]; rw [Nat.pow_succ']
  obtain ⟨hinj_lift, himg_lift⟩ :=
    badBlock_pow_two_mul_bij (s := 1) (r := m_exp) (p := p) (v := v) hm hp
  rw [pow_one] at hinj_lift himg_lift
  obtain ⟨ha1, ha_lt, ha_odd⟩ := val_unit_odd_and_lt (Nat.le_succ_of_le hm) a
  -- Projection `k ↦ k % (M * p)` maps the `2M`-fiber bijectively onto the `M`-fiber at `a.val % M`!
  have hbij_proj :
      ∑ k ∈ (badBlock (2 ^ (m_exp + 1)) p (2 * v)).filter
          (fun k => k % (2 ^ (m_exp + 1)) = (a : ZMod (2 ^ (m_exp + 1))).val),
        quadChi p (k : ℤ) =
      ∑ k₀ ∈ (badBlock M p v).filter (fun k₀ => k₀ % M = (a : ZMod (2 ^ (m_exp + 1))).val % M),
        quadChi p (k₀ : ℤ) := by
    apply Finset.sum_bij (fun (k : ℕ) _ => k % (M * p))
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_bad, hk_mod⟩
      rw [h2M_eq, ← himg_lift] at hk_bad
      obtain ⟨⟨q, k₀⟩, hqk, hqk_eq⟩ := Finset.mem_image.mp hk_bad
      rcases Finset.mem_product.mp hqk with ⟨hq_r, hk₀_bad⟩
      have hk₀_lt : k₀ < M * p :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀_bad).1).1
      have hrem_eq : k % (M * p) = k₀ := by
        rw [← hqk_eq, Nat.mul_comm q, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk₀_lt]
      rw [hrem_eq]
      refine Finset.mem_filter.mpr ⟨hk₀_bad, ?_⟩
      have hM_dvd_2M : M ∣ 2 ^ (m_exp + 1) := ⟨2, by rw [h2M_eq, mul_comm]⟩
      have hM_dvd_Mp : M ∣ M * p := dvd_mul_right M p
      rw [← hrem_eq, Nat.mod_mod_of_dvd k hM_dvd_Mp, ← hk_mod,
        Nat.mod_mod_of_dvd k hM_dvd_2M]
    · intro k₁ hk₁ k₂ hk₂ hrem_eq
      rcases Finset.mem_filter.mp hk₁ with ⟨hk₁_bad, hk₁_mod⟩
      rcases Finset.mem_filter.mp hk₂ with ⟨hk₂_bad, hk₂_mod⟩
      rw [h2M_eq] at hk₁_bad hk₂_bad
      have hk₁_lt : k₁ < 2 * (M * p) := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁_bad).1).1
        nlinarith
      have hk₂_lt : k₂ < 2 * (M * p) := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂_bad).1).1
        nlinarith
      have hMp_mod_2M : (M * p) % (2 * M) = M := by
        have hrew : M * p = M + (2 * M) * (p / 2) := by
          have : 2 * (p / 2) + 1 = p := by omega
          calc M * p = M * (2 * (p / 2) + 1) := by rw [this]
            _ = M + (2 * M) * (p / 2) := by ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hm_eq : k₁ % (2 * M) = k₂ % (2 * M) := by
        rw [← h2M_eq]; exact hk₁_mod.trans hk₂_mod.symm
      rcases mod_lt_two_mul_eq hk₁_lt with ⟨_, hm₁⟩ | ⟨_, hm₁⟩ <;>
        rcases mod_lt_two_mul_eq hk₂_lt with ⟨_, hm₂⟩ | ⟨_, hm₂⟩
      · omega
      · exfalso
        have hk₂_eq : k₂ = k₁ + M * p := by omega
        rw [hk₂_eq, Nat.add_mod, hMp_mod_2M] at hm_eq
        exact add_half_mod_two_mul_ne hM_pos (Nat.mod_lt k₁ (by omega)) hm_eq.symm
      · exfalso
        have hk₁_eq : k₁ = k₂ + M * p := by omega
        rw [hk₁_eq, Nat.add_mod, hMp_mod_2M] at hm_eq
        exact add_half_mod_two_mul_ne hM_pos (Nat.mod_lt k₂ (by omega)) hm_eq
      · omega
    · intro k₀ hk₀
      rcases Finset.mem_filter.mp hk₀ with ⟨hk₀_bad, hk₀_mod⟩
      have hk₀_lt : k₀ < M * p :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀_bad).1).1
      have hMp_mod_2M : (M * p) % (2 * M) = M := by
        have hrew : M * p = M + (2 * M) * (p / 2) := by
          have : 2 * (p / 2) + 1 = p := by omega
          calc M * p = M * (2 * (p / 2) + 1) := by rw [this]
            _ = M + (2 * M) * (p / 2) := by ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hk₀_2M_cases : k₀ % (2 * M) = (a : ZMod (2 ^ (m_exp + 1))).val ∨
          (k₀ + M * p) % (2 * M) = (a : ZMod (2 ^ (m_exp + 1))).val := by
        have hm1 : (k₀ % (2 * M)) % M = (a : ZMod (2 ^ (m_exp + 1))).val % M := by
          rw [Nat.mod_mod_of_dvd k₀ ⟨2, mul_comm 2 M⟩]; exact hk₀_mod
        have hlt1 : k₀ % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
        have hlt2 : (a : ZMod (2 ^ (m_exp + 1))).val < 2 * M := by
          have : 2 ^ (m_exp + 1) = 2 * M := h2M_eq
          omega
        have hm2 : (k₀ + M * p) % (2 * M) = (k₀ % (2 * M) + M) % (2 * M) := by
          rw [Nat.add_mod, hMp_mod_2M]
        rw [hm2]
        exact mod_two_mul_cases_of_mod_eq hM_pos hlt1 hlt2 hm1
      rcases hk₀_2M_cases with hc0 | hc1
      · refine ⟨k₀, Finset.mem_filter.mpr ⟨?_, ?_⟩, Nat.mod_eq_of_lt hk₀_lt⟩
        · rw [h2M_eq, ← himg_lift]
          exact Finset.mem_image.mpr ⟨(0, k₀),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp), hk₀_bad⟩, by simp⟩
        · rwa [← h2M_eq] at hc0
      · refine ⟨1 * (M * p) + k₀, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [h2M_eq, ← himg_lift]
          exact Finset.mem_image.mpr ⟨(1, k₀),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp), hk₀_bad⟩, rfl⟩
        · rw [one_mul, Nat.add_comm]; rwa [← h2M_eq] at hc1
        · rw [one_mul, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hk₀_lt]
    · intro k _
      apply quadChi_congr
      have hp_dvd : p ∣ M * p := dvd_mul_left p M
      have hmod_p : k % p = (k % (M * p)) % p := (Nat.mod_mod_of_dvd k hp_dvd).symm
      exact_mod_cast Int.natCast_modEq_iff.mpr hmod_p
  rw [hbij_proj]
  by_cases hm2 : 2 ≤ m_exp
  · simp only [hm2, ↓reduceDIte]
    set a_M : (ZMod M)ˣ := unitOfOdd m_exp (a : ZMod (2 ^ (m_exp + 1))).val ha_odd
    have ha_M_val : (a_M : ZMod M).val = (a : ZMod (2 ^ (m_exp + 1))).val % M :=
      val_unitOfOdd ha_odd
    rw [← ha_M_val]
    exact sum_quadChi_badBlock_odd_fiber hm2 hp hp5 hmod4 hM_lt_p hv_odd hv_nd a_M
  · simp only [hm2, ↓reduceDIte]
    have hm1_eq : m_exp = 1 := by omega
    subst hm1_eq
    have hM2 : M = 2 := rfl
    -- For `M = 2`, every element of `badBlock 2 p v` is odd, so the filter `% 2 = 1` keeps all of
    -- `badBlock 2 p v = {f(1, true), f(1, false)}` whose `quadChi` values cancel!
    have ha_mod2 : (a : ZMod (2 ^ (1 + 1))).val % M = 1 := by rw [hM2]; exact ha_odd
    have hfilt_all : (badBlock M p v).filter
        (fun k₀ => k₀ % M = (a : ZMod (2 ^ (1 + 1))).val % M) = badBlock 2 p v := by
      rw [ha_mod2, hM2]
      ext k₀
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun hk₀ => ⟨hk₀, (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀).1).2.1⟩⟩
    rw [hfilt_all]
    obtain ⟨v_inv, _, hinv_mul, hinj, himg⟩ :=
      badBlock_odd_param (r := 1) le_rfl hp hp5 (by omega) hv_odd hv_nd
    rw [pow_one] at hinv_mul hinj himg
    have hodd2 : oddBelow 2 = {1} := by decide
    rw [hodd2] at hinj himg
    set f : ℕ × Bool → ℕ := fun ds => (v_inv * (if ds.2 then ds.1 else 2 * p - ds.1)) % (2 * p)
    have hprod_pair : ({1} : Finset ℕ) ×ˢ ({true, false} : Finset Bool) = {(1, true), (1, false)} :=
      by decide
    rw [← himg]
    change ∑ x ∈ Finset.image f (({1} : Finset ℕ) ×ˢ ({true, false} : Finset Bool)),
      quadChi p (x : ℤ) = 0
    rw [hprod_pair, Finset.image_insert, Finset.image_singleton]
    have hne : f (1, true) ≠ f (1, false) := fun heq => by
      have h1 := hinj (by rw [hprod_pair]; decide) (by rw [hprod_pair]; decide) heq
      simp at h1
    rw [Finset.sum_pair hne]
    have hv_ndZ : ¬ (p : ℤ) ∣ (v : ℤ) := fun hd => hv_nd (Int.natCast_dvd_natCast.mp hd)
    have hchi_v_sq : quadChi p (v : ℤ) * quadChi p (v : ℤ) = 1 := quadChi_sq_of_not_dvd hv_ndZ
    have hvt : (v * f (1, true)) % (2 * p) = 1 := by
      dsimp only [f]; simp only [↓reduceIte, mul_one]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hinv_mul]
    have hvf : (v * f (1, false)) % (2 * p) = 2 * p - 1 := by
      dsimp only [f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (v * v_inv), hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hchi_t : quadChi p (f (1, true) : ℤ) = quadChi p (v : ℤ) := by
      have hm_p : (v : ℤ) * (f (1, true) : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
        have hnat : (v * f (1, true)) % p = 1 % p := by
          rw [← Nat.mod_mod_of_dvd (v * _) (dvd_mul_left p 2), hvt]
        exact_mod_cast Int.natCast_modEq_iff.mpr hnat
      have hpr := quadChi_congr hm_p
      rw [quadChi_mul hp hp3, quadChi_one hp3] at hpr
      calc quadChi p (f (1, true) : ℤ)
          = (quadChi p (v : ℤ) * quadChi p (v : ℤ)) * quadChi p (f (1, true) : ℤ) := by
              rw [hchi_v_sq, one_mul]
        _ = quadChi p (v : ℤ) * (quadChi p (v : ℤ) * quadChi p (f (1, true) : ℤ)) := by ring
        _ = quadChi p (v : ℤ) := by rw [hpr, mul_one]
    have hchi_f : quadChi p (f (1, false) : ℤ) = -quadChi p (v : ℤ) := by
      have hm_p : (v : ℤ) * (f (1, false) : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
        have hdiv := Nat.div_add_mod (v * f (1, false)) (2 * p)
        rw [hvf] at hdiv
        refine Int.modEq_iff_dvd.mpr ⟨-(((2 * ((v * f (1, false)) / (2 * p) + 1) : ℕ)) : ℤ), ?_⟩
        have hnat : v * f (1, false) + 1 = p * (2 * ((v * f (1, false)) / (2 * p) + 1)) := by
          have : p * (2 * ((v * f (1, false)) / (2 * p) + 1)) =
              (2 * p) * ((v * f (1, false)) / (2 * p)) + 2 * p := by ring
          omega
        have hZ : (v : ℤ) * (f (1, false) : ℤ) + 1 =
            (p : ℤ) * (((2 * ((v * f (1, false)) / (2 * p) + 1) : ℕ)) : ℤ) := by
          exact_mod_cast hnat
        linarith
      have hpr := quadChi_congr hm_p
      rw [quadChi_mul hp hp3, quadChi_neg_one_of_mod4_eq_3 hp hmod4] at hpr
      calc quadChi p (f (1, false) : ℤ)
          = (quadChi p (v : ℤ) * quadChi p (v : ℤ)) * quadChi p (f (1, false) : ℤ) := by
              rw [hchi_v_sq, one_mul]
        _ = quadChi p (v : ℤ) * (quadChi p (v : ℤ) * quadChi p (f (1, false) : ℤ)) := by ring
        _ = -quadChi p (v : ℤ) := by rw [hpr]; ring
    rw [hchi_t, hchi_f, add_neg_cancel]

/-- Standard `ℤ`-valued inner product on `Γ → ℤ`. -/
def innerGamma {Γ : Type*} [Fintype Γ] (f g : Γ → ℤ) : ℤ :=
  ∑ a : Γ, f a * g a

private theorem innerGamma_comm {Γ : Type*} [Fintype Γ] (f g : Γ → ℤ) :
    innerGamma f g = innerGamma g f :=
  Finset.sum_congr rfl fun a _ => mul_comm (f a) (g a)

private theorem innerGamma_self_eq_zero_iff {Γ : Type*} [Fintype Γ] (f : Γ → ℤ) :
    innerGamma f f = 0 ↔ ∀ a : Γ, f a = 0 := by
  unfold innerGamma
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (f a))]
  simp

private theorem filter_biUnion_eq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (P : β → Prop) [DecidablePred P] :
    (s.biUnion f).filter P = s.biUnion (fun a => (f a).filter P) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun ⟨⟨a, ha, hxa⟩, hpx⟩ => ⟨a, ha, hxa, hpx⟩,
         fun ⟨a, ha, hxa, hpx⟩ => ⟨⟨a, ha, hxa⟩, hpx⟩⟩

private theorem biUnion_union_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s t : Finset α) (f : α → Finset β) :
    (s ∪ t).biUnion f = s.biUnion f ∪ t.biUnion f := by
  ext x; simp [or_and_right, exists_or]

private theorem filter_union_neg_eq {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private theorem disjoint_filter_neg {α : Type*}
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    Disjoint (s.filter P) (s.filter (fun x => ¬ P x)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2

/-- **Lemma 4.5 (`parity_obstruction_dyadic`, Parts (a) and (b)).**
1. (`S = 0`) If `U₀` has odd size `(p - 1) / 2` (`p % 4 = 3`), all `u ∈ U₀` are odd and coprime
   to `p`, and `badBlock (2^c) p` partitions `dyadicUnits (2^c) p` for all `2 ≤ c ≤ log₂(p - 1)`,
   then `quadChi p d = 1` for every odd `1 ≤ d < dyadicH p`.
2. (`S = 1`) If `U₀` has odd size `(p - 1) / 2` (`p % 4 = 3`), all `u ∈ U₀` satisfy `0 < u`,
   `¬ p ∣ u`, `¬ 4 ∣ u`, `2 ≤ r`, `r + 1 ≤ log₂(p - 1)`, `badBlock` partitions `dyadicUnits` at
   both `2^r` and `2^(r + 1)`, and `quadChi p d = 1` for all odd `1 ≤ d < 2^(r - 1)`, then
   `quadChi p d = 1` for all odd `1 ≤ d < 2^r`. -/
theorem parity_obstruction_dyadic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod4 : p % 4 = 3)
    {U₀ : Finset ℕ} (hU₀_card : U₀.card = (p - 1) / 2)
    (_hU₀_pos : ∀ u ∈ U₀, 0 < u) (hU₀_nd : ∀ u ∈ U₀, ¬ p ∣ u) :
    ((∀ u ∈ U₀, u % 2 = 1) →
      (∀ c : ℕ, 2 ≤ c → c ≤ Nat.log 2 (p - 1) →
        (U₀ : Set ℕ).PairwiseDisjoint (badBlock (2 ^ c) p) ∧
        U₀.biUnion (badBlock (2 ^ c) p) = dyadicUnits (2 ^ c) p) →
      (∀ d : ℕ, 1 ≤ d → d < dyadicH p → d % 2 = 1 → quadChi p (d : ℤ) = 1)) ∧
    ((∀ u ∈ U₀, ¬ 4 ∣ u) →
      ∀ r : ℕ, 2 ≤ r → r + 1 ≤ Nat.log 2 (p - 1) →
        ((U₀ : Set ℕ).PairwiseDisjoint (badBlock (2 ^ r) p) ∧
         U₀.biUnion (badBlock (2 ^ r) p) = dyadicUnits (2 ^ r) p) →
        ((U₀ : Set ℕ).PairwiseDisjoint (badBlock (2 ^ (r + 1)) p) ∧
         U₀.biUnion (badBlock (2 ^ (r + 1)) p) = dyadicUnits (2 ^ (r + 1)) p) →
        (∀ d : ℕ, 1 ≤ d → d < 2 ^ (r - 1) → d % 2 = 1 → quadChi p (d : ℤ) = 1) →
        (∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d % 2 = 1 → quadChi p (d : ℤ) = 1)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  have hU₀_odd : U₀.card % 2 = 1 := by rw [hU₀_card]; omega
  let unitSafe : ∀ k : ℕ, ℕ → (ZMod (2 ^ k))ˣ := fun k x =>
    if hx : x % 2 = 1 then unitOfOdd k x hx else 1
  have hunitSafe_eq : ∀ (k x : ℕ) (hx : x % 2 = 1), unitSafe k x = unitOfOdd k x hx :=
    fun k x hx => by simp only [unitSafe, hx, ↓reduceDIte]
  -- Helper: fiber sum of `quadChi p` over `dyadicUnits (2^c) p` at `a` is `0`!
  have hfiber_zero : ∀ (c : ℕ) (hc1 : 1 ≤ c) (a : (ZMod (2 ^ c))ˣ),
      ∑ k ∈ (dyadicUnits (2 ^ c) p).filter (fun k => k % (2 ^ c) = (a : ZMod (2 ^ c)).val),
        quadChi p (k : ℤ) = 0 := by
    intro c hc1 a
    obtain ⟨_, ha_lt, ha_odd⟩ := val_unit_odd_and_lt hc1 a
    have ha_mem : (a : ZMod (2 ^ c)).val ∈ oddBelow (2 ^ c) := mem_oddBelow_iff.mpr ⟨ha_lt, ha_odd⟩
    obtain ⟨hmaps, hinj, hsurj⟩ := dyadicFiber_bij_zmod hc1 hp hp3 ha_mem
    have hsum_eq :
        ∑ k ∈ dyadicFiber (2 ^ c) p (a : ZMod (2 ^ c)).val, quadChi p (k : ℤ) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, quadChi p (x.val : ℤ) := by
      apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod p))
      · exact hmaps
      · intro k₁ hk₁ k₂ hk₂ heq; exact hinj hk₁ hk₂ heq
      · intro y hy; obtain ⟨k, hk, hky⟩ := hsurj y hy; exact ⟨k, hk, hky⟩
      · intro k _
        apply quadChi_congr
        rw [ZMod.val_natCast]
        exact Int.natCast_modEq_iff.mpr (Nat.mod_mod k p).symm
    exact hsum_eq.trans (sum_quadChi_zmod_erase_zero hp hmod4)
  -- Helper: reflecting `quadChi p d = 1` from `[1, 2^(c-1))` to `[1, 2^c)` when `deltaDyadic p c = 0`
  have hreflect : ∀ (c : ℕ), 2 ≤ c → 2 ^ c < p →
      (∀ a : (ZMod (2 ^ c))ˣ, deltaDyadic p c a = 0) →
      (∀ d : ℕ, 1 ≤ d → d < 2 ^ (c - 1) → d % 2 = 1 → quadChi p (d : ℤ) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2 ^ c → d % 2 = 1 → quadChi p (d : ℤ) = 1) := by
    intro c hc2 hh_lt_p hdelta_zero hprev d hd1 hd_lt hd_odd
    by_cases hd_half : d < 2 ^ (c - 1)
    · exact hprev d hd1 hd_half hd_odd
    · have hh_eq : 2 ^ c = 2 * 2 ^ (c - 1) := (two_pow_pred_mul (by omega : 1 ≤ c)).symm
      have hpow_even : (2 ^ (c - 1)) % 2 = 0 := two_pow_even (by omega : 1 ≤ c - 1)
      have hd_gt_half : 2 ^ (c - 1) < d := by omega
      set d' : ℕ := 2 ^ c - d
      have hd'_odd : d' % 2 = 1 := by omega
      have hd'_bounds : 1 ≤ d' ∧ d' < 2 ^ (c - 1) := by omega
      have hchi_d' : quadChi p (d' : ℤ) = 1 := hprev d' hd'_bounds.1 hd'_bounds.2 hd'_odd
      set a := unitOfOdd c d hd_odd
      have ha_val : (a : ZMod (2 ^ c)).val = d := by
        rw [val_unitOfOdd hd_odd, Nat.mod_eq_of_lt hd_lt]
      have h2d := (two_mul_deltaDyadic (by omega : 1 ≤ c) hh_lt_p a).1
      rw [hdelta_zero a, mul_zero, ha_val] at h2d
      dsimp only [d'] at hchi_d'
      linarith
  constructor
  · -- Part (a): `S = 0` (`∀ u ∈ U₀, u % 2 = 1`)
    intro hU₀_all_odd hpart
    have hdelta_all : ∀ c : ℕ, 2 ≤ c → c ≤ Nat.log 2 (p - 1) →
        ∀ a : (ZMod (2 ^ c))ˣ, deltaDyadic p c a = 0 := by
      intro c hc2 hc_hi
      have hh_lt_p : 2 ^ c < p :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hc_hi) (dyadicH_lt hp5)
      obtain ⟨hpd, hbiU⟩ := hpart c hc2 hc_hi
      -- Fiber identity: `∑ u ∈ U₀, quadChi p u * deltaDyadic p c (unitSafe c u * a) = 0`
      have hsum_zero : ∀ a : (ZMod (2 ^ c))ˣ,
          ∑ u ∈ U₀, quadChi p (u : ℤ) *
            deltaDyadic p c (unitSafe c u * a) = 0 := by
        intro a
        have hf0 := hfiber_zero c (by omega) a
        rw [← hbiU, filter_biUnion_eq] at hf0
        have hpd_filt : (U₀ : Set ℕ).PairwiseDisjoint
            (fun u => (badBlock (2 ^ c) p u).filter
              (fun k => k % (2 ^ c) = (a : ZMod (2 ^ c)).val)) :=
          fun u₁ hu₁ u₂ hu₂ hne =>
            (hpd hu₁ hu₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.sum_biUnion hpd_filt] at hf0
        have hterms :
            ∑ u ∈ U₀,
              ∑ k ∈ (badBlock (2 ^ c) p u).filter
                  (fun k => k % (2 ^ c) = (a : ZMod (2 ^ c)).val),
                quadChi p (k : ℤ) =
            2 * ∑ u ∈ U₀, quadChi p (u : ℤ) *
              deltaDyadic p c (unitSafe c u * a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hod := hU₀_all_odd u hu
          rw [hunitSafe_eq c u hod,
            sum_quadChi_badBlock_odd_fiber hc2 hp hp5 hmod4 hh_lt_p hod (hU₀_nd u hu) a]
          ring
        rw [hterms] at hf0
        linarith
      -- Reduce mod 2 and invoke `frobenius_f2_inj`
      have hf2_zero : ∀ a : (ZMod (2 ^ c))ˣ, (deltaDyadic p c a : ZMod 2) = 0 := by
        apply frobenius_f2_inj (by omega : 1 ≤ c) U₀ hU₀_odd
          (fun u => unitSafe c u)
          (fun a => (deltaDyadic p c a : ZMod 2))
        intro a
        have hz := congrArg (fun n : ℤ => (n : ZMod 2)) (hsum_zero a)
        push_cast at hz
        rw [← hz]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_nz : ((u : ℤ) : ZMod p) ≠ 0 := fun h0 =>
          hU₀_nd u hu (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
        have hchi2 : (quadChi p (u : ℤ) : ZMod 2) = 1 := by
          rcases quadChi_eq_one_or_neg_one hu_nz with h1 | hm1
          · rw [h1, Int.cast_one]
          · rw [hm1]; decide
        rw [hchi2, one_mul]
      exact fun a => deltaDyadic_eq_zero_of_zmod2 (by omega) hh_lt_p a (hf2_zero a)
    -- Induct on `c` from `1` up to `Nat.log 2 (p - 1)`
    have hind : ∀ c : ℕ, 1 ≤ c → c ≤ Nat.log 2 (p - 1) →
        ∀ d : ℕ, 1 ≤ d → d < 2 ^ c → d % 2 = 1 → quadChi p (d : ℤ) = 1 := by
      intro c
      induction c with
      | zero => intro h; omega
      | succ c ih =>
        intro _ hc_hi
        by_cases hc0 : c = 0
        · subst hc0
          intro d hd1 hd_lt _
          have hd_eq1 : d = 1 := by omega
          rw [hd_eq1]; exact quadChi_one hp3
        · have hc1 : 1 ≤ c := by omega
          have hh_lt_p : 2 ^ (c + 1) < p :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hc_hi) (dyadicH_lt hp5)
          exact hreflect (c + 1) (by omega) hh_lt_p (hdelta_all (c + 1) (by omega) hc_hi)
            (ih hc1 (by omega))
    exact hind (Nat.log 2 (p - 1)) (by have := log2_pred_ge_two hp5; omega) le_rfl
  · -- Part (b): `S = 1` (`∀ u ∈ U₀, ¬ 4 ∣ u`)
    intro hU₀_no4 r hr2 hr_hi hpart_m hpart_2m hprev_chi
    have hm_lt_p : 2 ^ r < p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : r ≤ Nat.log 2 (p - 1)))
        (dyadicH_lt hp5)
    have h2m_lt_p : 2 ^ (r + 1) < p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hr_hi) (dyadicH_lt hp5)
    set m := 2 ^ r
    have : NeZero m := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
    have : NeZero (2 ^ (r + 1)) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
    -- Partition `U₀ = U_odd ∪ U_even`
    set U_odd := U₀.filter (fun u => u % 2 = 1)
    set U_even := U₀.filter (fun u => ¬ u % 2 = 1)
    have hU_union : U_odd ∪ U_even = U₀ := filter_union_neg_eq U₀ _
    have hU_disj : Disjoint U_odd U_even := disjoint_filter_neg U₀ _
    have hu_even_half : ∀ u ∈ U_even, u = 2 * (u / 2) ∧ (u / 2) % 2 = 1 ∧ ¬ p ∣ (u / 2) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hnot_odd⟩
      have hev : u % 2 = 0 := by omega
      have h4 := hU₀_no4 u huU
      have hhalf_odd : (u / 2) % 2 = 1 := by omega
      have hnd_half : ¬ p ∣ (u / 2) := fun hd =>
        hU₀_nd u huU (by rw [show u = 2 * (u / 2) by omega]; exact dvd_mul_of_dvd_right hd 2)
      exact ⟨by omega, hhalf_odd, hnd_half⟩
    let oddPart : ℕ → ℕ := fun u => if u % 2 = 1 then u else u / 2
    -- Operators `opA0`, `opA0Adj`, `opA1` on `(ZMod m)ˣ → ℤ`
    let opA0 : ((ZMod m)ˣ → ℤ) → ((ZMod m)ˣ → ℤ) := fun fn a =>
      ∑ u ∈ U_odd, quadChi p (u : ℤ) * fn (unitSafe r u * a)
    let opA0Adj : ((ZMod m)ˣ → ℤ) → ((ZMod m)ˣ → ℤ) := fun fn a =>
      ∑ u ∈ U_odd, quadChi p (u : ℤ) * fn ((unitSafe r u)⁻¹ * a)
    let opA1 : ((ZMod m)ˣ → ℤ) → ((ZMod m)ˣ → ℤ) := fun fn a =>
      ∑ u ∈ U_even, quadChi p ((u / 2 : ℕ) : ℤ) * fn (unitSafe r (u / 2) * a)
    -- Step 1: Adjointness and commutativity of `opA0`, `opA0Adj`, `opA1`
    have hadj : ∀ f₁ f₂ : (ZMod m)ˣ → ℤ,
        innerGamma (opA0 f₁) f₂ = innerGamma f₁ (opA0Adj f₂) := by
      intro f₁ f₂
      dsimp only [innerGamma, opA0, opA0Adj]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.mulLeft (unitSafe r u)) _ _ fun a => ?_
      change quadChi p (u : ℤ) * f₁ (unitSafe r u * a) * f₂ a =
        f₁ (unitSafe r u * a) * (quadChi p (u : ℤ) * f₂ ((unitSafe r u)⁻¹ * (unitSafe r u * a)))
      rw [inv_mul_cancel_left]
      ring
    have hcomm_00 : ∀ fn : (ZMod m)ˣ → ℤ, opA0 (opA0Adj fn) = opA0Adj (opA0 fn) := by
      intro fn; funext a
      dsimp only [opA0, opA0Adj]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      have hgrp : (unitSafe r u₁)⁻¹ * (unitSafe r u₂ * a) =
          unitSafe r u₂ * ((unitSafe r u₁)⁻¹ * a) := by
        rw [← mul_assoc, mul_comm (unitSafe r u₁)⁻¹, mul_assoc]
      rw [hgrp]; ring
    have hcomm_01 : ∀ fn : (ZMod m)ˣ → ℤ, opA0Adj (opA1 fn) = opA1 (opA0Adj fn) := by
      intro fn; funext a
      dsimp only [opA0Adj, opA1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      have hgrp : unitSafe r (u₁ / 2) * ((unitSafe r u₂)⁻¹ * a) =
          (unitSafe r u₂)⁻¹ * (unitSafe r (u₁ / 2) * a) := by
        rw [← mul_assoc, mul_comm (unitSafe r (u₁ / 2)), mul_assoc]
      rw [hgrp]; ring
    -- Step 2: By hypothesis `quadChi p d = 1` on `[1, 2^(r-1))`, if `2 ≤ r - 1` then `deltaDyadic p (r - 1) = 0`
    have hdelta_prev_zero : ∀ (_hr3 : 2 ≤ r - 1) (b : (ZMod (2 ^ (r - 1)))ˣ),
        deltaDyadic p (r - 1) b = 0 := by
      intro _hr3 b
      obtain ⟨hb1, hb_lt, hb_odd⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r - 1) b
      have hpow_even : (2 ^ (r - 1)) % 2 = 0 := two_pow_even (by omega : 1 ≤ r - 1)
      have hcomp_odd : (2 ^ (r - 1) - (b : ZMod (2 ^ (r - 1))).val) % 2 = 1 := by omega
      have h1 := hprev_chi (b : ZMod (2 ^ (r - 1))).val hb1 hb_lt hb_odd
      have h2 := hprev_chi (2 ^ (r - 1) - (b : ZMod (2 ^ (r - 1))).val)
        (by omega) (by omega) hcomp_odd
      unfold deltaDyadic
      rw [h1, h2, sub_self, Int.zero_ediv]
    -- Step 3: Level `h = m = 2^r` fiber sum gives `opA0 (deltaDyadic p r) = 0`!
    have heq_level_m : ∀ a : (ZMod m)ˣ, opA0 (deltaDyadic p r) a = 0 := by
      intro a
      obtain ⟨hpd_m, hbiU_m⟩ := hpart_m
      have hf0 := hfiber_zero r (by omega) a
      rw [← hbiU_m, ← hU_union, biUnion_union_eq, Finset.filter_union] at hf0
      have hdisj_f : Disjoint
          ((U_odd.biUnion (badBlock m p)).filter (fun k => k % m = (a : ZMod m).val))
          ((U_even.biUnion (badBlock m p)).filter (fun k => k % m = (a : ZMod m).val)) := by
        refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
        rw [Finset.disjoint_biUnion_left]
        intro u₁ hu₁
        rw [Finset.disjoint_biUnion_right]
        intro u₂ hu₂
        have hne : u₁ ≠ u₂ := fun h =>
          Finset.disjoint_left.mp hU_disj hu₁ (h ▸ hu₂)
        exact hpd_m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne
      rw [Finset.sum_union hdisj_f] at hf0
      have hodd_sum :
          ∑ k ∈ (U_odd.biUnion (badBlock m p)).filter (fun k => k % m = (a : ZMod m).val),
            quadChi p (k : ℤ) =
          2 * opA0 (deltaDyadic p r) a := by
        rw [filter_biUnion_eq, Finset.sum_biUnion]
        · dsimp only [opA0]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨huU, hod⟩
          rw [hunitSafe_eq r u hod,
            sum_quadChi_badBlock_odd_fiber hr2 hp hp5 hmod4 hm_lt_p hod (hU₀_nd u huU) a]
          ring
        · intro u₁ hu₁ u₂ hu₂ hne
          exact (hpd_m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have heven_sum :
          ∑ k ∈ (U_even.biUnion (badBlock m p)).filter (fun k => k % m = (a : ZMod m).val),
            quadChi p (k : ℤ) = 0 := by
        rw [filter_biUnion_eq, Finset.sum_biUnion]
        · apply Finset.sum_eq_zero
          intro u hu
          obtain ⟨hu2, hv_odd, hv_nd⟩ := hu_even_half u hu
          conv_lhs => rw [hu2]
          rcases r with _ | r'
          · omega
          · have hsub := sum_quadChi_badBlock_two_mul_fiber (m_exp := r') (by omega : 1 ≤ r')
              hp hp5 hmod4 hm_lt_p hv_odd hv_nd a
            change ∑ k ∈ (badBlock (2 ^ (r' + 1)) p (2 * (u / 2))).filter
                (fun k => k % (2 ^ (r' + 1)) = (a : ZMod (2 ^ (r' + 1))).val),
              quadChi p (k : ℤ) = 0
            rw [hsub]
            split_ifs with hm2
            · change 2 ≤ r' → ∀ b : (ZMod (2 ^ r'))ˣ, deltaDyadic p r' b = 0 at hdelta_prev_zero
              rw [hdelta_prev_zero hm2 _, mul_zero]
            · rfl
        · intro u₁ hu₁ u₂ hu₂ hne
          exact (hpd_m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hodd_sum, heven_sum, add_zero] at hf0
      linarith
    -- Deduce `opA0Adj (deltaDyadic p r) = 0` via normal-operator norm identity!
    have hadj_zero : ∀ a : (ZMod m)ˣ, opA0Adj (deltaDyadic p r) a = 0 := by
      apply (innerGamma_self_eq_zero_iff _).mp
      calc innerGamma (opA0Adj (deltaDyadic p r)) (opA0Adj (deltaDyadic p r))
          = innerGamma (opA0 (opA0Adj (deltaDyadic p r))) (deltaDyadic p r) :=
              (hadj _ _).symm
        _ = innerGamma (opA0Adj (opA0 (deltaDyadic p r))) (deltaDyadic p r) := by
              rw [hcomm_00]
        _ = innerGamma (deltaDyadic p r) (opA0Adj (opA0 (deltaDyadic p r))) :=
              innerGamma_comm _ _
        _ = innerGamma (opA0 (deltaDyadic p r)) (opA0 (deltaDyadic p r)) :=
              (hadj (deltaDyadic p r) (opA0 (deltaDyadic p r))).symm
        _ = 0 := (innerGamma_self_eq_zero_iff _).mpr heq_level_m
    -- Step 4: Level `2 * m = 2^(r + 1)` fiber sum at `lift1 a` and `μ * lift1 a`!
    have hm_add1_odd : (m + 1) % 2 = 1 := by
      have hm_ev : m % 2 = 0 := two_pow_even (by omega : 1 ≤ r)
      omega
    set μ : (ZMod (2 ^ (r + 1)))ˣ := unitOfOdd (r + 1) (m + 1) hm_add1_odd
    let lift1 : (ZMod m)ˣ → (ZMod (2 ^ (r + 1)))ˣ := fun a =>
      unitOfOdd (r + 1) (a : ZMod m).val (val_unit_odd_and_lt (by omega : 1 ≤ r) a).2.2
    let W_fn : (ZMod m)ˣ → ℤ := fun a =>
      deltaDyadic p (r + 1) (lift1 a) + deltaDyadic p (r + 1) (μ * lift1 a)
    have hμ_val : ∀ b : (ZMod (2 ^ (r + 1)))ˣ,
        ((μ * b : (ZMod (2 ^ (r + 1)))ˣ) : ZMod (2 ^ (r + 1))).val =
          ((b : ZMod (2 ^ (r + 1))).val + m) % (2 ^ (r + 1)) := by
      intro b
      obtain ⟨_, hb_lt, hb_odd⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b
      set bv := (b : ZMod (2 ^ (r + 1))).val
      rw [Units.val_mul, ZMod.val_mul, val_unitOfOdd hm_add1_odd, Nat.mod_mul_mod]
      change ((m + 1) * bv) % (2 ^ (r + 1)) = (bv + m) % (2 ^ (r + 1))
      have h2m : 2 ^ (r + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ']
      rw [h2m]
      have hmul : (m + 1) * bv = (bv + m) + (2 * m) * (bv / 2) := by
        have : 2 * (bv / 2) + 1 = bv := by omega
        calc (m + 1) * bv = m * (2 * (bv / 2) + 1) + bv := by rw [this]; ring
          _ = (bv + m) + (2 * m) * (bv / 2) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    have hμ_sq : ∀ b : (ZMod (2 ^ (r + 1)))ˣ, μ * (μ * b) = b := by
      intro b
      apply Units.ext; apply ZMod.val_injective
      obtain ⟨_, hb_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b
      set bv := (b : ZMod (2 ^ (r + 1))).val
      have h2m : 2 ^ (r + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ']
      rw [hμ_val, hμ_val]
      change ((bv + m) % (2 ^ (r + 1)) + m) % (2 ^ (r + 1)) = bv
      rw [h2m, Nat.mod_add_mod,
        show bv + m + m = bv + (2 * m) * 1 by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpair_sum_eq : ∀ b₁ b₂ : (ZMod (2 ^ (r + 1)))ˣ,
        (b₁ : ZMod (2 ^ (r + 1))).val % m = (b₂ : ZMod (2 ^ (r + 1))).val % m →
        deltaDyadic p (r + 1) b₁ + deltaDyadic p (r + 1) (μ * b₁) =
        deltaDyadic p (r + 1) b₂ + deltaDyadic p (r + 1) (μ * b₂) := by
      intro b₁ b₂ hmod_eq
      obtain ⟨_, hb₁_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b₁
      obtain ⟨_, hb₂_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b₂
      have h2m : 2 ^ (r + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ']
      have hm_pos : 0 < m := Nat.pow_pos (by decide)
      rcases mod_two_mul_cases_of_mod_eq hm_pos (by omega) (by omega) hmod_eq with heq_v | hshift_v
      · have hb_eq : b₁ = b₂ := Units.ext (ZMod.val_injective _ heq_v)
        rw [hb_eq]
      · have hb₂_eq_μ : b₂ = μ * b₁ := by
          apply Units.ext; apply ZMod.val_injective
          rw [← h2m] at hshift_v
          rw [hμ_val]
          exact hshift_v.symm
        rw [hb₂_eq_μ, hμ_sq, add_comm]
    -- Fiber sum at single `b : (ZMod (2^(r+1)))ˣ` on level `2^(r+1)`
    have hlevel_2m_single : ∀ b : (ZMod (2 ^ (r + 1)))ˣ,
        (∑ u ∈ U_odd, quadChi p (u : ℤ) * deltaDyadic p (r + 1) (unitSafe (r + 1) u * b)) +
        (∑ u ∈ U_even, quadChi p ((u / 2 : ℕ) : ℤ) *
          deltaDyadic p r (unitSafe r (u / 2) *
            unitOfOdd r (b : ZMod (2 ^ (r + 1))).val
              (val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b).2.2)) = 0 := by
      intro b
      obtain ⟨hpd_2m, hbiU_2m⟩ := hpart_2m
      have hf0 := hfiber_zero (r + 1) (by omega) b
      rw [← hbiU_2m, ← hU_union, biUnion_union_eq, Finset.filter_union] at hf0
      have hdisj_f : Disjoint
          ((U_odd.biUnion (badBlock (2 ^ (r + 1)) p)).filter
            (fun k => k % (2 ^ (r + 1)) = (b : ZMod (2 ^ (r + 1))).val))
          ((U_even.biUnion (badBlock (2 ^ (r + 1)) p)).filter
            (fun k => k % (2 ^ (r + 1)) = (b : ZMod (2 ^ (r + 1))).val)) := by
        refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
        rw [Finset.disjoint_biUnion_left]
        intro u₁ hu₁
        rw [Finset.disjoint_biUnion_right]
        intro u₂ hu₂
        have hne : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hU_disj hu₁ (h ▸ hu₂)
        exact hpd_2m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne
      rw [Finset.sum_union hdisj_f] at hf0
      have hodd_s :
          ∑ k ∈ (U_odd.biUnion (badBlock (2 ^ (r + 1)) p)).filter
              (fun k => k % (2 ^ (r + 1)) = (b : ZMod (2 ^ (r + 1))).val),
            quadChi p (k : ℤ) =
          2 * ∑ u ∈ U_odd, quadChi p (u : ℤ) * deltaDyadic p (r + 1) (unitSafe (r + 1) u * b) := by
        rw [filter_biUnion_eq, Finset.sum_biUnion, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨huU, hod⟩
          rw [hunitSafe_eq (r + 1) u hod, sum_quadChi_badBlock_odd_fiber (by omega : 2 ≤ r + 1)
            hp hp5 hmod4 h2m_lt_p hod (hU₀_nd u huU) b]
          ring
        · intro u₁ hu₁ u₂ hu₂ hne
          exact (hpd_2m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have heven_s :
          ∑ k ∈ (U_even.biUnion (badBlock (2 ^ (r + 1)) p)).filter
              (fun k => k % (2 ^ (r + 1)) = (b : ZMod (2 ^ (r + 1))).val),
            quadChi p (k : ℤ) =
          2 * ∑ u ∈ U_even, quadChi p ((u / 2 : ℕ) : ℤ) *
            deltaDyadic p r (unitSafe r (u / 2) *
              unitOfOdd r (b : ZMod (2 ^ (r + 1))).val
                (val_unit_odd_and_lt (by omega : 1 ≤ r + 1) b).2.2) := by
        rw [filter_biUnion_eq, Finset.sum_biUnion, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨hu2, hv_odd, hv_nd⟩ := hu_even_half u hu
          conv_lhs => rw [hu2]
          rw [hunitSafe_eq r (u / 2) hv_odd,
            sum_quadChi_badBlock_two_mul_fiber (m_exp := r) (by omega : 1 ≤ r)
              hp hp5 hmod4 h2m_lt_p hv_odd hv_nd b]
          simp only [hr2, ↓reduceDIte]
          ring
        · intro u₁ hu₁ u₂ hu₂ hne
          exact (hpd_2m (Finset.filter_subset _ _ hu₁) (Finset.filter_subset _ _ hu₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hodd_s, heven_s] at hf0
      linarith
    -- Add `hlevel_2m_single (lift1 a)` and `hlevel_2m_single (μ * lift1 a)`:
    have heq_level_2m : ∀ a : (ZMod m)ˣ, opA0 W_fn a + 2 * opA1 (deltaDyadic p r) a = 0 := by
      intro a
      have heq1 := hlevel_2m_single (lift1 a)
      have heq2 := hlevel_2m_single (μ * lift1 a)
      have hproj1 : unitOfOdd r (lift1 a : ZMod (2 ^ (r + 1))).val
          (val_unit_odd_and_lt (by omega : 1 ≤ r + 1) (lift1 a)).2.2 = a := by
        apply Units.ext; apply ZMod.val_injective
        obtain ⟨_, ha_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r) a
        have hlt2 : (a : ZMod m).val < 2 ^ (r + 1) :=
          lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
        rw [val_unitOfOdd, val_unitOfOdd, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt ha_lt]
      have hproj2 : unitOfOdd r ((μ * lift1 a : (ZMod (2 ^ (r + 1)))ˣ) : ZMod (2 ^ (r + 1))).val
          (val_unit_odd_and_lt (by omega : 1 ≤ r + 1) (μ * lift1 a)).2.2 = a := by
        apply Units.ext; apply ZMod.val_injective
        obtain ⟨_, ha_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r) a
        have hlt2 : (a : ZMod m).val < 2 ^ (r + 1) :=
          lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
        rw [val_unitOfOdd, hμ_val, val_unitOfOdd, Nat.mod_eq_of_lt hlt2,
          Nat.mod_mod_of_dvd _ ⟨2, by rw [Nat.pow_succ, mul_comm]⟩,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
      simp_rw [hproj1] at heq1
      simp_rw [hproj2] at heq2
      have hcomb_odd :
          (∑ u ∈ U_odd, quadChi p (u : ℤ) * deltaDyadic p (r + 1) (unitSafe (r + 1) u * lift1 a)) +
          (∑ u ∈ U_odd, quadChi p (u : ℤ) *
            deltaDyadic p (r + 1) (unitSafe (r + 1) u * (μ * lift1 a))) =
          opA0 W_fn a := by
        rw [← Finset.sum_add_distrib]
        dsimp only [opA0, W_fn]
        refine Finset.sum_congr rfl fun u hu => ?_
        rcases Finset.mem_filter.mp hu with ⟨_, hod⟩
        have hcomm_μ : unitSafe (r + 1) u * (μ * lift1 a) =
            μ * (unitSafe (r + 1) u * lift1 a) := by
          rw [← mul_assoc, mul_comm (unitSafe (r + 1) u) μ, mul_assoc]
        rw [hcomm_μ, ← mul_add]
        congr 1
        apply hpair_sum_eq
        obtain ⟨_, ha_lt, _⟩ := val_unit_odd_and_lt (by omega : 1 ≤ r) a
        have hlt2 : (a : ZMod m).val < 2 ^ (r + 1) :=
          lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
        have hm_dvd : m ∣ 2 ^ (r + 1) := ⟨2, by dsimp only [m]; rw [Nat.pow_succ]⟩
        rw [hunitSafe_eq (r + 1) u hod, hunitSafe_eq r u hod,
          Units.val_mul, ZMod.val_mul, val_unitOfOdd hod, val_unitOfOdd, Nat.mod_eq_of_lt hlt2,
          Nat.mod_mod_of_dvd _ hm_dvd, Nat.mul_mod, Nat.mod_mod_of_dvd u hm_dvd, ← Nat.mul_mod]
        rw [val_unitOfOdd, Units.val_mul, ZMod.val_mul, val_unitOfOdd hod, Nat.mod_mul_mod]
        have hlt_prod : ((u * (a : ZMod m).val) % m) < 2 ^ (r + 1) :=
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
        rw [Nat.mod_eq_of_lt hlt_prod, Nat.mod_mod]
      change opA0 W_fn a + 2 * (∑ u ∈ U_even, quadChi p ((u / 2 : ℕ) : ℤ) *
        deltaDyadic p r (unitSafe r (u / 2) * a)) = 0
      linarith
    -- Step 5: Inner product with `opA1 (deltaDyadic p r)` forces `opA1 (deltaDyadic p r) = 0`!
    have hA1_zero : ∀ a : (ZMod m)ˣ, opA1 (deltaDyadic p r) a = 0 := by
      apply (innerGamma_self_eq_zero_iff _).mp
      have h0 : innerGamma (fun a => opA0 W_fn a + 2 * opA1 (deltaDyadic p r) a)
          (opA1 (deltaDyadic p r)) = 0 := by
        unfold innerGamma
        apply Finset.sum_eq_zero
        intro a _
        dsimp only
        rw [heq_level_2m a, zero_mul]
      have hlin : innerGamma (fun a => opA0 W_fn a + 2 * opA1 (deltaDyadic p r) a)
          (opA1 (deltaDyadic p r)) =
          innerGamma (opA0 W_fn) (opA1 (deltaDyadic p r)) +
          2 * innerGamma (opA1 (deltaDyadic p r)) (opA1 (deltaDyadic p r)) := by
        unfold innerGamma
        simp_rw [add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hterm1_zero : innerGamma (opA0 W_fn) (opA1 (deltaDyadic p r)) = 0 := by
        rw [hadj, hcomm_01]
        unfold innerGamma
        apply Finset.sum_eq_zero
        intro a _
        have hzero_fn : opA0Adj (deltaDyadic p r) = 0 := funext hadj_zero
        rw [hzero_fn]
        dsimp only [opA1]
        simp
      linarith
    -- Step 6: `(opA0 + opA1) (deltaDyadic p r) = 0` mod `2` forces `deltaDyadic p r = 0`!
    have hdelta_m_zero : ∀ a : (ZMod m)ˣ, deltaDyadic p r a = 0 := by
      have hf2_zero : ∀ a : (ZMod m)ˣ, (deltaDyadic p r a : ZMod 2) = 0 := by
        apply frobenius_f2_inj (by omega : 1 ≤ r) U₀ hU₀_odd
          (fun u => unitSafe r (oddPart u))
          (fun a => (deltaDyadic p r a : ZMod 2))
        intro a
        have hsum_Z : opA0 (deltaDyadic p r) a + opA1 (deltaDyadic p r) a = 0 := by
          rw [heq_level_m a, hA1_zero a, add_zero]
        dsimp only [opA0, opA1] at hsum_Z
        have hz2 := congrArg (fun n : ℤ => (n : ZMod 2)) hsum_Z
        rw [Int.cast_add, Int.cast_sum, Int.cast_sum, Int.cast_zero] at hz2
        rw [← hz2, ← hU_union, Finset.sum_union hU_disj]
        congr 1
        · refine Finset.sum_congr rfl fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨huU, hod⟩
          have hu_nz : ((u : ℤ) : ZMod p) ≠ 0 := fun h0 =>
            hU₀_nd u huU (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
          have hchi2 : (quadChi p (u : ℤ) : ZMod 2) = 1 := by
            rcases quadChi_eq_one_or_neg_one hu_nz with h1 | hm1
            · rw [h1, Int.cast_one]
            · rw [hm1]; decide
          rw [Int.cast_mul, hchi2, one_mul]
          dsimp only [oddPart]
          simp only [hod, ↓reduceIte]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨_, hnot_od⟩
          obtain ⟨_, _, hv_nd⟩ := hu_even_half u hu
          have hv_nz : (((u / 2 : ℕ) : ℤ) : ZMod p) ≠ 0 := fun h0 =>
            hv_nd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
          have hchi2 : (quadChi p ((u / 2 : ℕ) : ℤ) : ZMod 2) = 1 := by
            rcases quadChi_eq_one_or_neg_one hv_nz with h1 | hm1
            · rw [h1, Int.cast_one]
            · rw [hm1]; decide
          rw [Int.cast_mul, hchi2, one_mul]
          dsimp only [oddPart]
          simp only [hnot_od, ↓reduceIte]
      exact fun a => deltaDyadic_eq_zero_of_zmod2 (by omega) hm_lt_p a (hf2_zero a)
    exact hreflect r hr2 hm_lt_p hdelta_m_zero hprev_chi

/-! ## §5  Vandermonde Odd-Moment Criterion (Lemma 4.6) and Fast `p ≤ 5000` Replay -/

/-- Odd-moment sum `C_h(j) = ∑_{1 ≤ d < h, d odd} (-1)^((d - 1) / 2) * d^j` in `ZMod p`
(equation `\eqref{eq:odd_moment_sum}` in Theorem 1.3(b)). -/
def oddMomentMod (p h j : ℕ) : ZMod p :=
  ∑ d ∈ oddBelow h, ((-1 : ZMod p) ^ ((d - 1) / 2)) * ((d : ZMod p) ^ j)

private def epsMod4 (p b : ℕ) : ZMod p :=
  if b % 4 = 1 then 1 else -1

private theorem epsMod4_eq_pow_of_odd {p d : ℕ} (hd : d % 2 = 1) :
    epsMod4 p d = (-1 : ZMod p) ^ ((d - 1) / 2) := by
  unfold epsMod4
  by_cases hm1 : d % 4 = 1
  · simp only [hm1, ↓reduceIte]
    have hev : Even ((d - 1) / 2) := ⟨(d - 1) / 4, by omega⟩
    exact hev.neg_one_pow.symm
  · simp only [hm1, ↓reduceIte]
    have hod : Odd ((d - 1) / 2) := ⟨(d - 3) / 4, by omega⟩
    exact hod.neg_one_pow.symm

private theorem epsMod4_mul_odd {p a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    epsMod4 p (a * b) = epsMod4 p a * epsMod4 p b := by
  unfold epsMod4
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  have hab : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rcases ha4 with h1 | h1 <;> rcases hb4 with h2 | h2 <;>
    simp [hab, h1, h2]

private theorem epsMod4_sq (p b : ℕ) : epsMod4 p b * epsMod4 p b = 1 := by
  unfold epsMod4
  split_ifs <;> ring

private theorem epsMod4_sub_of_four_dvd {p M d : ℕ} (h4 : 4 ∣ M) (hd_lt : d < M) (hd_odd : d % 2 = 1) :
    epsMod4 p (M - d) = -epsMod4 p d := by
  obtain ⟨q, rfl⟩ := h4
  unfold epsMod4
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  rcases hd4 with h1 | h3
  · have hm : (4 * q - d) % 4 = 3 := by omega
    simp [h1, hm]
  · have hm : (4 * q - d) % 4 = 1 := by omega
    simp [h3, hm]

/-- **Lemma 4.6 (`vandermonde_odd_moment`).**
For any prime `p ≥ 5`, if `U₀` (`|U₀| = (p - 1) / 2`, all `u ∈ U₀` odd and coprime to `p`)
partitions `dyadicUnits (2^c) p` via `badBlock (2^c) p` for all `1 ≤ c ≤ log₂(p - 1)`,
then there exists an odd integer `1 ≤ j ≤ p - 2` such that `oddMomentMod p (2^c) j = 0`
for every `2 ≤ c ≤ Nat.log 2 (p - 1)`. -/
theorem vandermonde_odd_moment {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {U₀ : Finset ℕ} (hU₀_card : U₀.card = (p - 1) / 2)
    (hU₀_odd : ∀ u ∈ U₀, u % 2 = 1) (hU₀_nd : ∀ u ∈ U₀, ¬ p ∣ u)
    (hpart : ∀ c : ℕ, 1 ≤ c → c ≤ Nat.log 2 (p - 1) →
      (U₀ : Set ℕ).PairwiseDisjoint (badBlock (2 ^ c) p) ∧
      U₀.biUnion (badBlock (2 ^ c) p) = dyadicUnits (2 ^ c) p) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 2 ∧ j % 2 = 1 ∧
      ∀ c : ℕ, 2 ≤ c → c ≤ Nat.log 2 (p - 1) → oddMomentMod p (2 ^ c) j = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp3, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
  have h2_nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have h1_ne_m1 : (1 : ZMod p) ≠ -1 := fun h => by
    apply h2_nz
    calc (2 : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  -- Define `vu u = epsMod4 p u * (u : ZMod p)⁻¹`
  let vu : ℕ → ZMod p := fun u => epsMod4 p u * (u : ZMod p)⁻¹
  have hvu_nz : ∀ u ∈ U₀, vu u ≠ 0 := by
    intro u hu
    have hu_nz : (u : ZMod p) ≠ 0 := fun h0 =>
      hU₀_nd u hu ((ZMod.natCast_eq_zero_iff u p).mp h0)
    have heps_nz : epsMod4 p u ≠ 0 := by
      intro h0
      have := epsMod4_sq p u
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    exact mul_ne_zero heps_nz (inv_ne_zero hu_nz)
  -- Step 1: Using the `c = 1` (`h = 2`) partition, `vu` is injective on `U₀` and `Y ∩ (-Y) = ∅`!
  have hL_ge2 : 2 ≤ Nat.log 2 (p - 1) := log2_pred_ge_two hp5
  obtain ⟨hpd2, _⟩ := hpart 1 le_rfl (by omega)
  have hvu_pm_inj : ∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀, (vu u₁ = vu u₂ ∨ vu u₁ = -vu u₂) → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ hpm
    by_contra hne
    have hu₁_nz : (u₁ : ZMod p) ≠ 0 := fun h0 =>
      hU₀_nd u₁ hu₁ ((ZMod.natCast_eq_zero_iff u₁ p).mp h0)
    have hu₂_nz : (u₂ : ZMod p) ≠ 0 := fun h0 =>
      hU₀_nd u₂ hu₂ ((ZMod.natCast_eq_zero_iff u₂ p).mp h0)
    -- `u₂ * u₁⁻¹ = ±1` in `ZMod p`
    have hrat_pm1 : (u₂ : ZMod p) * (u₁ : ZMod p)⁻¹ = 1 ∨
        (u₂ : ZMod p) * (u₁ : ZMod p)⁻¹ = -1 := by
      have hsq : ((u₂ : ZMod p) * (u₁ : ZMod p)⁻¹) ^ 2 = 1 := by
        have hveq : (vu u₁) ^ 2 = (vu u₂) ^ 2 := by
          rcases hpm with h | h
          · rw [h]
          · rw [h]; ring
        dsimp only [vu] at hveq
        rw [mul_pow, mul_pow, sq (epsMod4 p u₁), epsMod4_sq, one_mul,
          sq (epsMod4 p u₂), epsMod4_sq, one_mul] at hveq
        rw [mul_pow, hveq, ← mul_pow, mul_inv_cancel₀ hu₂_nz, one_pow]
      exact sq_eq_one_iff.mp hsq
    -- Pick unique `k ∈ dyadicUnits 2 p` with `(k : ZMod p) = (u₁ : ZMod p)⁻¹`
    have h1_mem_odd : 1 ∈ oddBelow (2 ^ 1) := by decide
    obtain ⟨_, _, hsurj2⟩ := dyadicFiber_bij_zmod (c := 1) le_rfl hp hp3 h1_mem_odd
    obtain ⟨k, hk_fib, hk_zmod⟩ := hsurj2 ((u₁ : ZMod p)⁻¹)
      (Finset.mem_erase.mpr ⟨inv_ne_zero hu₁_nz, Finset.mem_univ _⟩)
    have hk_U : k ∈ dyadicUnits 2 p := (Finset.mem_filter.mp hk_fib).1
    have hk_odd : k % 2 = 1 := (Finset.mem_filter.mp hk_U).2.1
    have hk_in_bad : ∀ u ∈ U₀, ((u : ZMod p) * (k : ZMod p) = 1 ∨
        (u : ZMod p) * (k : ZMod p) = -1) → k ∈ badBlock 2 p u := by
      intro u hu hor
      rw [badBlock_mem_iff_classOf_lt (by decide) hp.pos]
      refine ⟨hk_U, ?_⟩
      set rem := (u * k) % (2 * p)
      have hrem_lt : rem < 2 * p := Nat.mod_lt _ (by omega)
      have hrem_odd : rem % 2 = 1 := by
        dsimp only [rem]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p), Nat.mul_mod, hU₀_odd u hu, hk_odd]
      have hrem_zmod : (rem : ZMod p) = (u : ZMod p) * (k : ZMod p) := by
        have hm : rem % p = (u * k) % p := Nat.mod_mod_of_dvd (u * k) (dvd_mul_left p 2)
        rw [← ZMod.natCast_mod rem p, hm, ZMod.natCast_mod, Nat.cast_mul]
      unfold classOf
      have hremZ : (((u : ℤ) * (k : ℤ)) % ((2 * p : ℕ) : ℤ)).toNat = rem := by
        rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
      rw [hremZ]
      rcases hor with hp1 | hm1
      · rw [hp1] at hrem_zmod
        have hdvd : p ∣ rem - 1 := by
          have hz0 : (((rem : ℤ) - 1 : ℤ) : ZMod p) = 0 := by push_cast; rw [hrem_zmod, sub_self]
          have hdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0
          have hge1 : 1 ≤ rem := by omega
          exact Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_sub hge1, Nat.cast_one])
        obtain ⟨q_r, hq_r⟩ := hdvd
        have hrem1 : rem = 1 := by
          rcases q_r with _ | _ | q'
          · omega
          · exfalso; omega
          · exfalso
            have hge2p : p * 2 ≤ p * (q' + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            omega
        rw [hrem1]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
      · rw [hm1] at hrem_zmod
        have hdvd : p ∣ rem + 1 := by
          have hz0 : (((rem + 1 : ℕ) : ℤ) : ZMod p) = 0 := by
            push_cast; rw [hrem_zmod, neg_add_cancel]
          exact (ZMod.natCast_eq_zero_iff _ p).mp (by exact_mod_cast hz0)
        obtain ⟨q_r, hq_r⟩ := hdvd
        have hrem_last : rem = 2 * p - 1 := by
          rcases q_r with _ | _ | _ | q'
          · exfalso; omega
          · exfalso; omega
          · omega
          · exfalso; nlinarith
        rw [hrem_last, show 2 * p - (2 * p - 1) = 1 by omega]
        exact lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
    have hk1 : k ∈ badBlock 2 p u₁ :=
      hk_in_bad u₁ hu₁ (Or.inl (by rw [hk_zmod, mul_inv_cancel₀ hu₁_nz]))
    have hk2 : k ∈ badBlock 2 p u₂ :=
      hk_in_bad u₂ hu₂ (by rwa [hk_zmod])
    exact Finset.disjoint_left.mp (hpd2 hu₁ hu₂ hne) hk1 hk2
  -- Step 2: `Y = U₀.image vu` has `Y ∪ (-Y) = (ZMod p) \ {0}`, so some odd `j` has `∑_{y ∈ Y} y^j ≠ 0`!
  set Y : Finset (ZMod p) := U₀.image vu
  have hvu_inj : Set.InjOn vu (U₀ : Set ℕ) :=
    fun u₁ hu₁ u₂ hu₂ heq => hvu_pm_inj u₁ hu₁ u₂ hu₂ (Or.inl heq)
  have hY_card : Y.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn hvu_inj, hU₀_card]
  set negY : Finset (ZMod p) := Y.image (fun y => -y)
  have hnegY_card : negY.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injective _ neg_injective, hY_card]
  have hY_disj : Disjoint Y negY := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨y', hy', heq_neg⟩ := Finset.mem_image.mp hy₂
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy'
    have hu_eq : u₁ = u₂ := hvu_pm_inj u₁ hu₁ u₂ hu₂ (Or.inr heq_neg.symm)
    subst hu_eq
    have h2y : (2 : ZMod p) * vu u₁ = 0 := by linear_combination heq_neg.symm
    exact mul_ne_zero h2_nz (hvu_nz u₁ hu₁) h2y
  have hY_union_eq : Y ∪ negY = (Finset.univ : Finset (ZMod p)).erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with hxY | hxN
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxY
        exact Finset.mem_erase.mpr ⟨hvu_nz u hu, Finset.mem_univ _⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxN
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (hvu_nz u hu), Finset.mem_univ _⟩
    · rw [Finset.card_union_of_disjoint hY_disj, hY_card, hnegY_card,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
      omega
  -- Prove existence of odd `1 ≤ j ≤ p - 2` with `∑ y ∈ Y, y ^ j ≠ 0` by geometric-series inversion!
  have hex_odd_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 2 ∧ j % 2 = 1 ∧ (∑ y ∈ Y, y ^ j) ≠ 0 := by
    by_contra hall_zero
    push Not at hall_zero
    let g : ZMod p → ZMod p := fun x => if x ∈ Y then 1 else -1
    have hg_negY : ∀ y ∈ Y, g (-y) = -1 := by
      intro y hy
      have hnot : -y ∉ Y := fun hm =>
        Finset.disjoint_left.mp hY_disj hm (Finset.mem_image_of_mem _ hy)
      dsimp only [g]; simp [hnot]
    have hmom_all : ∀ j < p - 1,
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g x * x ^ j = 0 := by
      intro j hj
      rw [← hY_union_eq, Finset.sum_union hY_disj]
      have hs1 : ∑ x ∈ Y, g x * x ^ j = ∑ y ∈ Y, y ^ j := by
        refine Finset.sum_congr rfl fun y hy => ?_
        dsimp only [g]; simp [hy]
      have hs2 : ∑ x ∈ negY, g x * x ^ j = ∑ y ∈ Y, (-1 : ZMod p) * (-y) ^ j := by
        dsimp only [negY]
        rw [Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hg_negY y hy]
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      rcases Nat.mod_two_eq_zero_or_one j with hj_ev | hj_od
      · apply Finset.sum_eq_zero
        intro y _
        have hye : (-y) ^ j = y ^ j := (Nat.even_iff.mpr hj_ev).neg_pow y
        rw [hye]; ring
      · have hodd_j : Odd j := Nat.odd_iff.mpr hj_od
        have hsum_2 : ∑ y ∈ Y, (y ^ j + (-1 : ZMod p) * (-y) ^ j) =
            (2 : ZMod p) * ∑ y ∈ Y, y ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hodd_j.neg_pow]; ring
        rw [hsum_2, hall_zero j (by omega) (by omega) hj_od, mul_zero]
    -- Pick `y₀ ∈ Y` (`Y` nonempty since `(p - 1) / 2 ≥ 2`)
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_card]; omega)
    obtain ⟨y₀, hy₀Y⟩ := hY_ne
    have hy₀_mem : y₀ ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
      hY_union_eq ▸ Finset.mem_union_left _ hy₀Y
    have hy₀_nz : y₀ ≠ 0 := (Finset.mem_erase.mp hy₀_mem).1
    have hdouble :
        ∑ j ∈ Finset.range (p - 1),
          (y₀⁻¹) ^ j * (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g x * x ^ j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hmom_all j (Finset.mem_range.mp hj), mul_zero]
    have hswap :
        ∑ j ∈ Finset.range (p - 1),
          (y₀⁻¹) ^ j * (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g x * x ^ j) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          g x * (∑ j ∈ Finset.range (p - 1), (x * y₀⁻¹) ^ j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [hswap] at hdouble
    have hgeom : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ j ∈ Finset.range (p - 1), (x * y₀⁻¹) ^ j = if x = y₀ then -1 else 0 := by
      intro x hx
      have hx_nz : x ≠ 0 := (Finset.mem_erase.mp hx).1
      by_cases hxy : x = y₀
      · subst hxy
        simp only [↓reduceIte, mul_inv_cancel₀ hx_nz, one_pow, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        have hp_sub1 : (((p - 1) : ℕ) : ZMod p) = -1 := by
          have : ((((p - 1) + 1) : ℕ) : ZMod p) = ((p : ℕ) : ZMod p) :=
            congrArg Nat.cast (Nat.sub_add_cancel hp.pos)
          push_cast at this
          rw [ZMod.natCast_self] at this
          exact eq_neg_of_add_eq_zero_left this
        exact hp_sub1
      · simp only [hxy, ↓reduceIte]
        set rx := x * y₀⁻¹
        have hrx_nz : rx ≠ 0 := mul_ne_zero hx_nz (inv_ne_zero hy₀_nz)
        have hrx_ne1 : rx - 1 ≠ 0 := sub_ne_zero.mpr fun h1 =>
          hxy (by
            dsimp only [rx] at h1
            calc x = (x * y₀⁻¹) * y₀ := by rw [inv_mul_cancel_right₀ hy₀_nz]
              _ = 1 * y₀ := by rw [h1]
              _ = y₀ := one_mul _)
        have hmul0 : (∑ j ∈ Finset.range (p - 1), rx ^ j) * (rx - 1) = 0 := by
          rw [geom_sum_mul, ZMod.pow_card_sub_one_eq_one hrx_nz, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_right hrx_ne1
    have hcollapse :
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          g x * (∑ j ∈ Finset.range (p - 1), (x * y₀⁻¹) ^ j) = -g y₀ := by
      rw [Finset.sum_congr rfl fun x hx => by rw [hgeom x hx]]
      simp_rw [mul_ite, mul_neg, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' _ y₀]
      simp [hy₀_mem]
    rw [hcollapse] at hdouble
    have hgy₀ : g y₀ = 1 := by dsimp only [g]; simp [hy₀Y]
    rw [hgy₀] at hdouble
    exact one_ne_zero (neg_eq_zero.mp hdouble)
  -- Step 3: For this `j`, evaluate `∑_{k ∈ dyadicUnits (2^c) p} (epsMod4 p k * k)^j` both ways!
  obtain ⟨j, hj1, hj_hi, hj_odd, hsumY_nz⟩ := hex_odd_j
  refine ⟨j, hj1, hj_hi, hj_odd, ?_⟩
  intro c hc2 hc_hi
  set h := 2 ^ c
  have hh_lt_p : h < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hc_hi) (dyadicH_lt hp5)
  have h4_dvd_h : 4 ∣ h := by
    change 2 ^ 2 ∣ 2 ^ c
    exact Nat.pow_dvd_pow 2 hc2
  -- First way: fiber sum over `oddBelow h` vanishes by `a ↦ h - a` involution!
  have htotal_zero :
      ∑ k ∈ dyadicUnits h p, (epsMod4 p k * (k : ZMod p)) ^ j = 0 := by
    rw [dyadicUnits_eq_biUnion_fiber (by omega : 1 ≤ c) p, Finset.sum_biUnion]
    · have hfactor :
          ∑ a ∈ oddBelow h, ∑ k ∈ dyadicFiber h p a, (epsMod4 p k * (k : ZMod p)) ^ j =
          ∑ a ∈ oddBelow h,
            (epsMod4 p a) ^ j * (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ j) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨hmaps, hinj, hsurj⟩ := dyadicFiber_bij_zmod (by omega : 1 ≤ c) hp hp3 ha
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod p))
        · exact hmaps
        · intro k₁ hk₁ k₂ hk₂ heq; exact hinj hk₁ hk₂ heq
        · intro y hy; obtain ⟨k, hk, hky⟩ := hsurj y hy; exact ⟨k, hk, hky⟩
        · intro k hk
          have hk_mod_h : k % h = a := (Finset.mem_filter.mp hk).2
          have hk_mod4 : k % 4 = a % 4 := by
            rw [← Nat.mod_mod_of_dvd k h4_dvd_h, hk_mod_h]
          have heps : epsMod4 p k = epsMod4 p a := by unfold epsMod4; rw [hk_mod4]
          rw [heps, mul_pow]
      rw [hfactor, ← Finset.sum_mul]
      have ha_zero : ∑ a ∈ oddBelow h, (epsMod4 p a) ^ j = 0 := by
        set Sa := ∑ a ∈ oddBelow h, (epsMod4 p a) ^ j
        have hSa_neg : Sa = -Sa := by
          dsimp only [Sa]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_bij (fun a _ => h - a)
          · intro a ha
            obtain ⟨ha_lt, ha_od⟩ := mem_oddBelow_iff.mp ha
            obtain ⟨q4, hq4⟩ := h4_dvd_h
            exact mem_oddBelow_iff.mpr ⟨by omega, by omega⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 := (mem_oddBelow_iff.mp ha₁).1
            have h2 := (mem_oddBelow_iff.mp ha₂).1
            omega
          · intro b hb
            obtain ⟨hb_lt, hb_od⟩ := mem_oddBelow_iff.mp hb
            obtain ⟨q4, hq4⟩ := h4_dvd_h
            exact ⟨h - b, mem_oddBelow_iff.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha
            obtain ⟨ha_lt, ha_od⟩ := mem_oddBelow_iff.mp ha
            rw [epsMod4_sub_of_four_dvd h4_dvd_h ha_lt ha_od,
              (Nat.odd_iff.mpr hj_odd).neg_pow]
            ring
        have h2Sa : (2 : ZMod p) * Sa = 0 := by linear_combination hSa_neg
        exact (mul_eq_zero.mp h2Sa).resolve_left h2_nz
      rw [ha_zero, zero_mul]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      exact hne (((Finset.mem_filter.mp hk₁).2).symm.trans (Finset.mem_filter.mp hk₂).2)
  -- Second way: sum over `badBlock h p u` (`u ∈ U₀`) gives `2 * (∑ y ∈ Y, y^j) * oddMomentMod p h j`!
  obtain ⟨hpd_c, hbiU_c⟩ := hpart c (by omega) hc_hi
  rw [← hbiU_c, Finset.sum_biUnion hpd_c] at htotal_zero
  have hblock_sum : ∀ u ∈ U₀,
      ∑ k ∈ badBlock h p u, (epsMod4 p k * (k : ZMod p)) ^ j =
      (2 : ZMod p) * (vu u) ^ j * oddMomentMod p h j := by
    intro u hu
    have hu_odd := hU₀_odd u hu
    have hu_nd := hU₀_nd u hu
    have hu_nz : (u : ZMod p) ≠ 0 := fun h0 => hu_nd ((ZMod.natCast_eq_zero_iff u p).mp h0)
    obtain ⟨u_inv, _, hinv_mul, hinj, himg⟩ :=
      badBlock_odd_param (by omega : 1 ≤ c) hp hp5 hh_lt_p hu_odd hu_nd
    set f : ℕ × Bool → ℕ := fun ds => (u_inv * (if ds.2 then ds.1 else h * p - ds.1)) % (h * p)
    have hmul_f : ∀ d ∈ oddBelow h, ∀ b : Bool,
        (u * f (d, b)) % (h * p) = if b then d else h * p - d := by
      intro d hd b
      obtain ⟨hd_lt, _⟩ := mem_oddBelow_iff.mp hd
      set rad := if b then d else h * p - d
      have hrad_lt : rad < h * p := by
        dsimp only [rad]; split_ifs
        · nlinarith
        · have : 0 < d := by have := (mem_oddBelow_iff.mp hd).2; omega
          have : d ≤ h * p := by nlinarith
          omega
      dsimp only [f]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (u * u_inv), hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hrad_lt]
    have hval_f : ∀ d ∈ oddBelow h, ∀ b : Bool,
        epsMod4 p (f (d, b)) * (f (d, b) : ZMod p) =
        vu u * (epsMod4 p d * (d : ZMod p)) := by
      intro d hd b
      obtain ⟨hd_lt, hd_odd⟩ := mem_oddBelow_iff.mp hd
      have hd_pos : 0 < d := by omega
      have huf := hmul_f d hd b
      have h4_dvd_hp : 4 ∣ h * p := dvd_mul_of_dvd_left h4_dvd_h p
      have hf_odd : f (d, b) % 2 = 1 := by
        have h2_dvd_hp : 2 ∣ h * p := dvd_trans (by decide : 2 ∣ 4) h4_dvd_hp
        have h1 : (u * f (d, b)) % 2 = (if b then d else h * p - d) % 2 := by
          rw [← Nat.mod_mod_of_dvd (u * _) h2_dvd_hp, huf]
        rw [Nat.mul_mod, hu_odd, one_mul, Nat.mod_mod] at h1
        rw [h1]
        cases b
        · obtain ⟨q2, hq2⟩ := h2_dvd_hp
          have : d ≤ h * p := by nlinarith
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · exact hd_odd
      have heps_eq : epsMod4 p u * epsMod4 p (f (d, b)) =
          epsMod4 p (if b then d else h * p - d) := by
        rw [← epsMod4_mul_odd hu_odd hf_odd]
        have hm4 : (u * f (d, b)) % 4 = (if b then d else h * p - d) % 4 := by
          rw [← Nat.mod_mod_of_dvd (u * _) h4_dvd_hp, huf]
        unfold epsMod4; rw [hm4]
      have heps_f : epsMod4 p (f (d, b)) =
          epsMod4 p u * epsMod4 p (if b then d else h * p - d) := by
        calc epsMod4 p (f (d, b))
            = (epsMod4 p u * epsMod4 p u) * epsMod4 p (f (d, b)) := by rw [epsMod4_sq, one_mul]
          _ = epsMod4 p u * (epsMod4 p u * epsMod4 p (f (d, b))) := by ring
          _ = epsMod4 p u * epsMod4 p (if b then d else h * p - d) := by rw [heps_eq]
      have hz_eq : (u : ZMod p) * (f (d, b) : ZMod p) =
          (((if b then d else h * p - d : ℕ)) : ZMod p) := by
        have hm_p : (u * f (d, b)) % p = (if b then d else h * p - d) % p := by
          rw [← Nat.mod_mod_of_dvd (u * _) (dvd_mul_left p h), huf]
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hm_p, ZMod.natCast_mod]
      have hf_zmod : (f (d, b) : ZMod p) =
          (u : ZMod p)⁻¹ * (((if b then d else h * p - d : ℕ)) : ZMod p) := by
        rw [← hz_eq, inv_mul_cancel_left₀ hu_nz]
      rw [heps_f, hf_zmod]
      dsimp only [vu]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [epsMod4_sub_of_four_dvd h4_dvd_hp (by nlinarith) hd_odd]
        have hsub_zmod : (((h * p - d : ℕ)) : ZMod p) = -(d : ZMod p) := by
          have : (((h * p - d : ℕ)) : ZMod p) + (d : ZMod p) = (((h * p : ℕ)) : ZMod p) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by nlinarith)]
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [hsub_zmod]
        ring
      · simp only [↓reduceIte]
        ring
    rw [← himg, Finset.sum_image hinj, Finset.sum_product]
    have hpair : ({true, false} : Finset Bool) = insert true {false} := rfl
    have hsum_d :
        ∑ d ∈ oddBelow h, ∑ b ∈ ({true, false} : Finset Bool),
          (epsMod4 p (f (d, b)) * (f (d, b) : ZMod p)) ^ j =
        ∑ d ∈ oddBelow h,
          (2 : ZMod p) * (vu u) ^ j * (((-1 : ZMod p) ^ ((d - 1) / 2)) * (d : ZMod p) ^ j) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_pair (by decide : true ≠ false), hval_f d hd true, hval_f d hd false,
        epsMod4_eq_pow_of_odd (mem_oddBelow_iff.mp hd).2]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm ((d - 1) / 2) j, pow_mul,
        (Nat.odd_iff.mpr hj_odd).neg_one_pow]
      ring
    rw [hsum_d, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl hblock_sum] at htotal_zero
  have hfact_all :
      (∑ u ∈ U₀, (2 : ZMod p) * (vu u) ^ j * oddMomentMod p h j) =
      (2 : ZMod p) * (∑ y ∈ Y, y ^ j) * oddMomentMod p h j := by
    dsimp only [Y]
    rw [Finset.sum_image hvu_inj, Finset.mul_sum, Finset.sum_mul]
  rw [hfact_all] at htotal_zero
  have h2Y_nz : (2 : ZMod p) * (∑ y ∈ Y, y ^ j) ≠ 0 := mul_ne_zero h2_nz hsumY_nz
  exact (mul_eq_zero.mp htotal_zero).resolve_left h2Y_nz

/-! ### Fast Computable Odd-Moment Checker (`checkOddMomentsPrime`) up to `p ≤ 5000` -/

/-- Structural-recursion binary modular exponentiation `acc * b^e % m` for `e < 2^fuel`.
Uses `Nat.rec` on `fuel` (no `WellFounded.fix`), so `decide +kernel` evaluates via native GMP
integer arithmetic in `O(fuel)` primitive steps. -/
def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModFuel m fuel ((b * b) % m) (e / 2) acc'

private theorem powModFuel_eq {m : ℕ} (hm : 0 < m) :
    ∀ (fuel b e acc : ℕ), acc < m → e < 2 ^ fuel →
      powModFuel m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, hacc, he => by
    have he0 : e = 0 := by simp at he; exact he
    subst he0
    simp [powModFuel, Nat.mod_eq_of_lt hacc]
  | fuel + 1, b, e, acc, hacc, he => by
    unfold powModFuel
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte]
      have he_eq : e = 0 := beq_iff_eq.mp he0
      subst he_eq
      simp [Nat.mod_eq_of_lt hacc]
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have he_div_lt : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      have hacc'_lt : (if e % 2 == 1 then (acc * b) % m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [powModFuel_eq hm fuel ((b * b) % m) (e / 2) _ hacc'_lt he_div_lt]
      have hsq_mod : (((b * b) % m) ^ (e / 2)) % m = (b ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hod : e % 2 == 1
      · simp only [hod, ↓reduceIte]
        have hod' : e % 2 = 1 := beq_iff_eq.mp hod
        have he_eq : 2 * (e / 2) + 1 = e := by omega
        rw [Nat.mul_mod ((acc * b) % m), hsq_mod, ← Nat.mul_mod,
          Nat.mod_mul_mod, mul_assoc acc b, ← pow_succ', he_eq]
      · simp only [hod, Bool.false_eq_true, ↓reduceIte]
        have hod' : e % 2 ≠ 1 := fun h => hod (beq_iff_eq.mpr h)
        have he_eq : 2 * (e / 2) = e := by omega
        rw [Nat.mul_mod acc, hsq_mod, ← Nat.mul_mod, he_eq]

/-- Fast `(b ^ e) % m` for `e < 2^16 = 65536` (covers all `j ≤ p - 2` up to `p ≤ 65537`). -/
def powMod16 (b e m : ℕ) : ℕ :=
  powModFuel m 16 b e (1 % m)

private theorem powMod16_eq_pow_mod {b e m : ℕ} (hm : 0 < m) (he : e < 65536) :
    powMod16 b e m = (b ^ e) % m := by
  unfold powMod16
  rw [powModFuel_eq hm 16 b e (1 % m) (Nat.mod_lt 1 hm) (by omega)]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, one_mul]

/-- Compute `(oddMomentMod p (2 * k) j)` as a natural number `< p` by summing `k` odd terms. -/
def oddMomentEvenNat (p j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let d := 2 * k + 1
    let term := powMod16 d j p
    let signed := if k % 2 == 0 then term else (p - term) % p
    (oddMomentEvenNat p j k + signed) % p

private theorem oddMomentEvenNat_lt {p j : ℕ} (hp : 0 < p) :
    ∀ k : ℕ, oddMomentEvenNat p j k < p
  | 0 => hp
  | _ + 1 => Nat.mod_lt _ hp

private theorem oddMomentEvenNat_cast_zmod {p j : ℕ} (hp : 0 < p) (hj : j < 65536) :
    ∀ k : ℕ, (oddMomentEvenNat p j k : ZMod p) = oddMomentMod p (2 * k) j
  | 0 => by simp [oddMomentEvenNat, oddMomentMod, oddBelow]
  | k + 1 => by
    have hod_split : oddBelow (2 * (k + 1)) = insert (2 * k + 1) (oddBelow (2 * k)) := by
      ext d
      simp only [oddBelow, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      omega
    have hnot_mem : 2 * k + 1 ∉ oddBelow (2 * k) := by simp [oddBelow]
    unfold oddMomentEvenNat
    dsimp only
    rw [ZMod.natCast_mod]
    push_cast
    rw [oddMomentEvenNat_cast_zmod hp hj k]
    unfold oddMomentMod
    rw [hod_split, Finset.sum_insert hnot_mem, add_comm]
    congr 1
    have hpow : (powMod16 (2 * k + 1) j p : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) ^ j := by
      rw [powMod16_eq_pow_mod hp hj, ZMod.natCast_mod, Nat.cast_pow]
    have hhalf : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hhalf]
    have hlt_p : powMod16 (2 * k + 1) j p < p := by
      rw [powMod16_eq_pow_mod hp hj]
      exact Nat.mod_lt _ hp
    by_cases hev : k % 2 == 0
    · simp only [hev, ↓reduceIte]
      have hk_ev : Even k := Nat.even_iff.mpr (beq_iff_eq.mp hev)
      rw [hk_ev.neg_one_pow, one_mul, hpow]
    · simp only [hev, Bool.false_eq_true, ↓reduceIte]
      have hk_ne : k % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
      have hk_od : Odd k := Nat.odd_iff.mpr (by omega)
      rw [hk_od.neg_one_pow, neg_one_mul, ZMod.natCast_mod]
      have hneg : ((p - powMod16 (2 * k + 1) j p : ℕ) : ZMod p) =
          -(powMod16 (2 * k + 1) j p : ZMod p) := by
        have : (((p - powMod16 (2 * k + 1) j p) + powMod16 (2 * k + 1) j p : ℕ) : ZMod p) =
            (p : ZMod p) :=
          congrArg Nat.cast (Nat.sub_add_cancel hlt_p.le)
        push_cast at this
        rw [ZMod.natCast_self] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [hneg, hpow]

/-- Search `c = c_cur .. L` (`c_cur ≥ 2`) for `oddMomentEvenNat p j (2 ^ (c - 1)) != 0`. -/
def existsNonzeroLevelAux (p j : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | c, fuel + 1 =>
    (oddMomentEvenNat p j (2 ^ (c - 1)) != 0) ||
    existsNonzeroLevelAux p j (c + 1) fuel

private theorem existsNonzeroLevelAux_sound {p j : ℕ} (hp : 0 < p) (hj : j < 65536) :
    ∀ (c fuel : ℕ), c ≥ 1 →
      existsNonzeroLevelAux p j c fuel = true →
      ∃ c' : ℕ, c ≤ c' ∧ c' < c + fuel ∧ oddMomentMod p (2 ^ c') j ≠ 0
  | _, 0, _, h => by simp [existsNonzeroLevelAux] at h
  | c, fuel + 1, hc1, h => by
    unfold existsNonzeroLevelAux at h
    rcases Bool.or_eq_true_iff.mp h with hnz | hrec
    · refine ⟨c, le_rfl, by omega, ?_⟩
      have hne0 : oddMomentEvenNat p j (2 ^ (c - 1)) ≠ 0 := bne_iff_ne.mp hnz
      have hlt : oddMomentEvenNat p j (2 ^ (c - 1)) < p := oddMomentEvenNat_lt hp _
      intro hmod0
      have hz : (oddMomentEvenNat p j (2 ^ (c - 1)) : ZMod p) = 0 := by
        rw [oddMomentEvenNat_cast_zmod hp hj, two_pow_pred_mul hc1, hmod0]
      have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hz
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · obtain ⟨c', hc'_lo, hc'_hi, hc'_nz⟩ :=
        existsNonzeroLevelAux_sound hp hj (c + 1) fuel (by omega) hrec
      exact ⟨c', by omega, by omega, hc'_nz⟩

/-- Tail-recursive loop checking odd `j = 1, 3, ..., 2 * rem - 1` using incremental `pow3` at
`c = 2` (`h = 4`, where `C_4(j) = 1 - 3^j`) and falling back to `existsNonzeroLevelAux` for
`c = 3 .. L` only on the rare `(p, j)` pairs where `3^j ≡ 1 (mod p)`. -/
def checkOddJLoop (p L step9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, j, pow3 =>
    ((pow3 != 1) || existsNonzeroLevelAux p j 3 (L - 2)) &&
    checkOddJLoop p L step9 rem (j + 2) ((pow3 * step9) % p)

/-- Structural-recursion `⌊log₂ n⌋` for `1 ≤ n < 2^fuel` (avoids `WellFounded.fix` in kernel). -/
def log2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else log2Fuel fuel (n / 2) + 1

private theorem log2Fuel_eq_natLog :
    ∀ (fuel n : ℕ), 1 ≤ n → n < 2 ^ fuel → log2Fuel fuel n = Nat.log 2 n
  | 0, n, hn1, hn => by simp at hn; omega
  | fuel + 1, n, hn1, hn => by
    unfold log2Fuel
    by_cases hlt2 : n < 2
    · simp only [hlt2, ↓reduceIte]
      have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      simp
    · simp only [hlt2, ↓reduceIte]
      have hn_div1 : 1 ≤ n / 2 := by omega
      have hn_div_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [log2Fuel_eq_natLog fuel (n / 2) hn_div1 hn_div_lt,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n)]

/-- Fast computable odd-moment checker `checkOddMomentsPrime p` referenced in §6 (`sec:lean`). -/
def checkOddMomentsPrime (p : ℕ) : Bool :=
  if p < 5 then false
  else
    let L := log2Fuel 16 (p - 1)
    checkOddJLoop p L (9 % p) ((p - 1) / 2) 1 (3 % p)

private theorem oddMomentMod_four_eq {p j : ℕ} :
    oddMomentMod p 4 j = 1 - (3 : ZMod p) ^ j := by
  have hod4 : oddBelow 4 = {1, 3} := by decide
  unfold oddMomentMod
  rw [hod4, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  norm_num
  ring

private theorem checkOddJLoop_sound {p L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hL2 : 2 ≤ L) :
    ∀ (rem j : ℕ), j % 2 = 1 → j + 2 * rem ≤ 65536 →
      checkOddJLoop p L (9 % p) rem j ((3 ^ j) % p) = true →
      ∀ m < rem, ∃ c ∈ Finset.Icc 2 L, oddMomentMod p (2 ^ c) (j + 2 * m) ≠ 0
  | 0, _, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | rem + 1, j, hj_odd, hj_bound, hloop, m, hm => by
    unfold checkOddJLoop at hloop
    rcases Bool.and_eq_true_iff.mp hloop with ⟨hok, htail⟩
    rcases m with _ | m'
    · rw [mul_zero, add_zero]
      rcases Bool.or_eq_true_iff.mp hok with hp3_ne1 | hex_aux
      · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hL2⟩, ?_⟩
        change oddMomentMod p 4 j ≠ 0
        rw [oddMomentMod_four_eq]
        intro h0
        have h3_eq1 : ((3 : ZMod p) ^ j) = 1 := (sub_eq_zero.mp h0).symm
        have hz : (((3 ^ j) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, h3_eq1, Nat.cast_one]
        have hmod_eq := (ZMod.natCast_eq_natCast_iff' ((3 ^ j) % p) 1 p).mp hz
        rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod_eq
        exact (bne_iff_ne.mp hp3_ne1) hmod_eq
      · obtain ⟨c', hc'_lo, hc'_hi, hc'_nz⟩ :=
          existsNonzeroLevelAux_sound hp.pos (by omega) 3 (L - 2) (by decide) hex_aux
        exact ⟨c', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc'_nz⟩
    · have hstep_pow : ((3 ^ j) % p * (9 % p)) % p = (3 ^ (j + 2)) % p := by
        rw [← Nat.mul_mod, pow_add]; rfl
      rw [hstep_pow] at htail
      have hih := checkOddJLoop_sound hp hp5 hL2 rem (j + 2) (by omega) (by omega)
        htail m' (by omega)
      rwa [show (j + 2) + 2 * m' = j + 2 * (m' + 1) by ring] at hih

theorem checkOddMomentsPrime_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp_hi : p ≤ 65535)
    (hok : checkOddMomentsPrime p = true) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → j % 2 = 1 →
      ∃ c ∈ Finset.Icc 2 (Nat.log 2 (p - 1)), oddMomentMod p (2 ^ c) j ≠ 0 := by
  obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
  unfold checkOddMomentsPrime at hok
  have hnot_lt5 : ¬ (p < 5) := by omega
  simp only [hnot_lt5, ↓reduceIte] at hok
  have hlog_eq : log2Fuel 16 (p - 1) = Nat.log 2 (p - 1) :=
    log2Fuel_eq_natLog 16 (p - 1) (by omega) (by omega)
  rw [hlog_eq] at hok
  have hL2 : 2 ≤ Nat.log 2 (p - 1) := log2_pred_ge_two hp5
  rw [show 3 % p = (3 ^ 1) % p by rw [pow_one]] at hok
  intro j hj1 hj_hi hj_odd
  set m := (j - 1) / 2
  have hm_lt : m < (p - 1) / 2 := by omega
  have hj_eq : 1 + 2 * m = j := by omega
  rw [← hj_eq]
  exact checkOddJLoop_sound hp hp5 hL2 ((p - 1) / 2) 1 rfl (by omega) hok m hm_lt

/-- Trial-division pre-filter up to `71` (`73^2 = 5329 > 5000`), satisfied by every prime `p ≥ 5`. -/
def isPrimeCandidate5000 (p : ℕ) : Bool :=
  (p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23 ||
   p == 29 || p == 31 || p == 37 || p == 41 || p == 43 || p == 47 || p == 53 ||
   p == 59 || p == 61 || p == 67 || p == 71) ||
  (p % 2 == 1 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
   p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 &&
   p % 31 != 0 && p % 37 != 0 && p % 41 != 0 && p % 43 != 0 && p % 47 != 0 &&
   p % 53 != 0 && p % 59 != 0 && p % 61 != 0 && p % 67 != 0 && p % 71 != 0)

private theorem prime_ge_five_isPrimeCandidate5000 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    isPrimeCandidate5000 p = true := by
  unfold isPrimeCandidate5000
  by_cases hsmall :
      (p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23 ||
       p == 29 || p == 31 || p == 37 || p == 41 || p == 43 || p == 47 || p == 53 ||
       p == 59 || p == 61 || p == 67 || p == 71) = true
  · rw [hsmall, Bool.true_or]
  · simp only [Bool.not_eq_true] at hsmall
    rw [hsmall, Bool.false_or]
    have hnot : ∀ q ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ),
        p ≠ q := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsmall
      rcases hsmall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩,
        h31⟩, h37⟩, h41⟩, h43⟩, h47⟩, h53⟩, h59⟩, h61⟩, h67⟩, h71⟩
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnd : ∀ q : ℕ, 1 < q → p ≠ q → p % q ≠ 0 := by
      intro q hq1 hpq hmod0
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod0) with rfl | rfl
      · omega
      · exact hpq rfl
    obtain ⟨_, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp_odd,
      hnd 3 (by decide) (by omega)⟩,
      hnd 5 (by decide) (hnot 5 (by simp))⟩,
      hnd 7 (by decide) (hnot 7 (by simp))⟩,
      hnd 11 (by decide) (hnot 11 (by simp))⟩,
      hnd 13 (by decide) (hnot 13 (by simp))⟩,
      hnd 17 (by decide) (hnot 17 (by simp))⟩,
      hnd 19 (by decide) (hnot 19 (by simp))⟩,
      hnd 23 (by decide) (hnot 23 (by simp))⟩,
      hnd 29 (by decide) (hnot 29 (by simp))⟩,
      hnd 31 (by decide) (hnot 31 (by simp))⟩,
      hnd 37 (by decide) (hnot 37 (by simp))⟩,
      hnd 41 (by decide) (hnot 41 (by simp))⟩,
      hnd 43 (by decide) (hnot 43 (by simp))⟩,
      hnd 47 (by decide) (hnot 47 (by simp))⟩,
      hnd 53 (by decide) (hnot 53 (by simp))⟩,
      hnd 59 (by decide) (hnot 59 (by simp))⟩,
      hnd 61 (by decide) (hnot 61 (by simp))⟩,
      hnd 67 (by decide) (hnot 67 (by simp))⟩,
      hnd 71 (by decide) (hnot 71 (by simp))⟩

/-- Tail-recursive sweep over `p = cur .. 5000` checking `checkOddMomentsPrime p` on all prime
candidates. -/
def checkAllCandidatesRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, fuel + 1 =>
    (if isPrimeCandidate5000 p then checkOddMomentsPrime p else true) &&
    checkAllCandidatesRange (p + 1) fuel

private theorem checkAllCandidatesRange_sound :
    ∀ (fuel p₀ : ℕ),
      checkAllCandidatesRange p₀ fuel = true →
      ∀ p : ℕ, p₀ ≤ p → p < p₀ + fuel → isPrimeCandidate5000 p = true →
        checkOddMomentsPrime p = true
  | 0, _, _, p, hp_lo, hp_hi, _ => by omega
  | fuel + 1, p₀, hall, p, hp_lo, hp_hi, hcand => by
    unfold checkAllCandidatesRange at hall
    simp only [Bool.and_eq_true] at hall
    rcases eq_or_lt_of_le hp_lo with rfl | hgt
    · have h1 := hall.1
      simp only [hcand, ↓reduceIte] at h1
      exact h1
    · exact checkAllCandidatesRange_sound fuel (p₀ + 1) hall.2 p (by omega) (by omega) hcand

set_option maxRecDepth 65536 in
private theorem checkAllCandidates_5_to_5000 :
    checkAllCandidatesRange 5 4996 = true := by
  decide +kernel

/-- Exact kernel verification that `checkOddMomentsPrime p = true` holds for ALL 667 primes
`5 ≤ p ≤ 5000` (`\mOddUpMaxPrime` in Theorem 1.3(b) and §6). -/
theorem checkOddMomentsPrime_of_prime_le_5000 {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hp5000 : p ≤ 5000) :
    checkOddMomentsPrime p = true :=
  checkAllCandidatesRange_sound 4996 5 checkAllCandidates_5_to_5000
    p hp5 (by omega) (prime_ge_five_isPrimeCandidate5000 hp hp5)

/-! ## §6  Headline Theorems: Theorem 1.3(b), Theorem 1.3(c), and `p = 7, 11` Sharpness -/

/-- **Theorem 1.3(b), `p ≡ 3 (mod 4)` branch (`dyadic_critical_odd_mod4_eq_3`).**
For every prime `p ≡ 3 (mod 4)` with `p ≥ 5`, every critical-split pair `(U, W)` with
`|U| = (p + 1) / 2` (`U ⊆ ℕ_{>0} \ pℕ`) and `W ⊆ ℕ_{>0}` all odd admits an integer `k` such
that `t = k / (dyadicH p * p)` clears `U ∪ pW` at threshold `1 / p`. -/
theorem dyadic_critical_odd_mod4_eq_3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod4 : p % 4 = 3)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (_hW_card : W.card ≤ (p - 3) / 2)
    (hW_odd : ∀ w ∈ W, w % 2 = 1) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  classical
  by_contra hno_wit
  have hno : ∀ k : ℤ,
      (∃ u ∈ U, dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) ∨
      (∃ w ∈ W, dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) := by
    intro k
    by_contra hk_good
    push Not at hk_good
    exact hno_wit ⟨k, hk_good⟩
  have hW_val2 : ∀ w ∈ W, ¬ 2 ^ (0 + 1) ∣ w := by
    intro w hw hd
    have := hW_odd w hw; omega
  have h0_le : 2 ^ (0 + 1) ≤ dyadicH p := le_trans (by decide : 2 ≤ 4) (dyadicH_ge_four hp5)
  obtain ⟨E, hEU, _, hU₀_no2, hpart⟩ :=
    dyadic_partition_of_no_witness hp hp5 (Nat.zero_le 1) h0_le
      hU_pos hU_nd hU_card hW_pos hW_val2 hno
  set U₀ := U.erase E
  have hU₀_card : U₀.card = (p - 1) / 2 := by
    rw [Finset.card_erase_of_mem hEU, hU_card]; omega
  have hU₀_pos : ∀ u ∈ U₀, 0 < u := fun u hu => hU_pos u (Finset.mem_of_mem_erase hu)
  have hU₀_nd : ∀ u ∈ U₀, ¬ p ∣ u := fun u hu => hU_nd u (Finset.mem_of_mem_erase hu)
  have hU₀_odd : ∀ u ∈ U₀, u % 2 = 1 := by
    intro u hu; have := hU₀_no2 u hu; omega
  have hall_chi1 := (parity_obstruction_dyadic hp hp5 hmod4 hU₀_card hU₀_pos hU₀_nd).1
    hU₀_odd (fun c hc2 hc_hi => hpart c (by omega) hc_hi)
  obtain ⟨d, hd1, hd_lt, hd_odd, hchi_neg⟩ := exists_odd_nonres_lt_H hp hmod4 hp5
  have hchi_pos := hall_chi1 d hd1 hd_lt hd_odd
  omega

/-- **Theorem 1.3(b), Vandermonde odd-moment branch (`dyadic_critical_odd_of_moments`).**
For any prime `p ≥ 5` satisfying the odd-moment nonvanishing condition `\eqref{eq:odd_moment_sum}`,
every critical-split pair `(U, W)` with `|U| = (p + 1) / 2` and odd upper cofactors `W` clears
`1 / p` on `(1 / (dyadicH p * p)) ℤ`. -/
theorem dyadic_critical_odd_of_moments {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → j % 2 = 1 →
      ∃ c ∈ Finset.Icc 2 (Nat.log 2 (p - 1)), oddMomentMod p (2 ^ c) j ≠ 0)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (_hW_card : W.card ≤ (p - 3) / 2)
    (hW_odd : ∀ w ∈ W, w % 2 = 1) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  classical
  by_contra hno_wit
  have hno : ∀ k : ℤ,
      (∃ u ∈ U, dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) ∨
      (∃ w ∈ W, dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) := by
    intro k
    by_contra hk_good
    push Not at hk_good
    exact hno_wit ⟨k, hk_good⟩
  have hW_val2 : ∀ w ∈ W, ¬ 2 ^ (0 + 1) ∣ w := by
    intro w hw hd; have := hW_odd w hw; omega
  have h0_le : 2 ^ (0 + 1) ≤ dyadicH p := le_trans (by decide : 2 ≤ 4) (dyadicH_ge_four hp5)
  obtain ⟨E, hEU, _, hU₀_no2, hpart⟩ :=
    dyadic_partition_of_no_witness hp hp5 (Nat.zero_le 1) h0_le
      hU_pos hU_nd hU_card hW_pos hW_val2 hno
  set U₀ := U.erase E
  have hU₀_card : U₀.card = (p - 1) / 2 := by
    rw [Finset.card_erase_of_mem hEU, hU_card]; omega
  have hU₀_nd : ∀ u ∈ U₀, ¬ p ∣ u := fun u hu => hU_nd u (Finset.mem_of_mem_erase hu)
  have hU₀_odd : ∀ u ∈ U₀, u % 2 = 1 := by
    intro u hu; have := hU₀_no2 u hu; omega
  obtain ⟨j, hj1, hj_hi, hj_odd, hj_zero⟩ :=
    vandermonde_odd_moment hp hp5 hU₀_card hU₀_odd hU₀_nd hpart
  obtain ⟨c, hc_mem, hc_nz⟩ := hmom j hj1 hj_hi hj_odd
  rcases Finset.mem_Icc.mp hc_mem with ⟨hc2, hc_hi⟩
  exact hc_nz (hj_zero c hc2 hc_hi)

/-- **Unconditional Corollary of Theorem 1.3(b) for ALL Primes `5 ≤ p ≤ 5000`
(`dyadic_critical_odd_le_5000`).** -/
theorem dyadic_critical_odd_le_5000 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp5000 : p ≤ 5000)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (hW_card : W.card ≤ (p - 3) / 2)
    (hW_odd : ∀ w ∈ W, w % 2 = 1) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) :=
  dyadic_critical_odd_of_moments hp hp5
    (checkOddMomentsPrime_sound hp hp5 (by omega)
      (checkOddMomentsPrime_of_prime_le_5000 hp hp5 hp5000))
    hU_pos hU_nd hU_card hW_pos hW_card hW_odd

/-- **Theorem 1.3(c) (`dyadic_critical_mixed_ge_19`).**
For every prime `p ≡ 3 (mod 4)` with `p ≥ 19`, every critical-split pair `(U, W)` with
`|U| = (p + 1) / 2` (`U ⊆ ℕ_{>0} \ pℕ`) and `W ⊆ ℕ_{>0}` satisfying `¬ 4 ∣ w` for all `w ∈ W`
admits an integer `k` such that `t = k / (dyadicH p * p)` clears `U ∪ pW` at threshold `1 / p`. -/
theorem dyadic_critical_mixed_ge_19 {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (hmod4 : p % 4 = 3)
    {U W : Finset ℕ}
    (hU_pos : ∀ u ∈ U, 0 < u) (hU_nd : ∀ u ∈ U, ¬ p ∣ u)
    (hU_card : U.card = (p + 1) / 2)
    (hW_pos : ∀ w ∈ W, 0 < w) (_hW_card : W.card ≤ (p - 3) / 2)
    (hW_no4 : ∀ w ∈ W, ¬ 4 ∣ w) :
    ∃ k : ℤ,
      (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) ∧
      (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ)))) := by
  classical
  have hp5 : 5 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  by_contra hno_wit
  have hno : ∀ k : ℤ,
      (∃ u ∈ U, dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) ∨
      (∃ w ∈ W, dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH p * p : ℕ) : ℝ))) < 1 / (p : ℝ)) := by
    intro k
    by_contra hk_good
    push Not at hk_good
    exact hno_wit ⟨k, hk_good⟩
  have h0_le : 2 ^ (1 + 1) ≤ dyadicH p := le_trans (by decide : 4 ≤ 16) (dyadicH_ge_sixteen hp19)
  obtain ⟨E, hEU, _, hU₀_no4, hpart⟩ :=
    dyadic_partition_of_no_witness hp hp5 le_rfl h0_le
      hU_pos hU_nd hU_card hW_pos hW_no4 hno
  set U₀ := U.erase E
  have hU₀_card : U₀.card = (p - 1) / 2 := by
    rw [Finset.card_erase_of_mem hEU, hU_card]; omega
  have hU₀_pos : ∀ u ∈ U₀, 0 < u := fun u hu => hU_pos u (Finset.mem_of_mem_erase hu)
  have hU₀_nd : ∀ u ∈ U₀, ¬ p ∣ u := fun u hu => hU_nd u (Finset.mem_of_mem_erase hu)
  have hstep_mixed := (parity_obstruction_dyadic hp hp5 hmod4 hU₀_card hU₀_pos hU₀_nd).2 hU₀_no4
  -- Induct on `r` from `1` up to `Nat.log 2 (p - 1) - 1`: `quadChi p d = 1` for all odd `d < 2^r`!
  set L := Nat.log 2 (p - 1)
  have hL4 : 4 ≤ L := log2_pred_ge_four hp19
  have hind_half : ∀ r : ℕ, 1 ≤ r → r ≤ L - 1 →
      ∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d % 2 = 1 → quadChi p (d : ℤ) = 1 := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr_hi
      by_cases hr0 : r = 0
      · subst hr0
        intro d hd1 hd_lt _
        have hd_eq1 : d = 1 := by omega
        rw [hd_eq1]; exact quadChi_one hp3
      · have hr1 : 1 ≤ r := by omega
        exact hstep_mixed (r + 1) (by omega) (by omega)
          (hpart (r + 1) (by omega) (by omega))
          (hpart (r + 2) (by omega) (by omega))
          (ih hr1 (by omega))
  have hall_half := hind_half (L - 1) (by omega) le_rfl
  have hhalf_eq : dyadicH p / 2 = 2 ^ (L - 1) := by
    change 2 ^ L / 2 = 2 ^ (L - 1)
    rw [← two_pow_pred_mul (by omega : 1 ≤ L), Nat.mul_div_right _ (by decide)]
  obtain ⟨d, hd1, hd_lt, hd_odd, hchi_neg⟩ := exists_odd_nonres_lt_half_H hp hmod4 hp19
  rw [hhalf_eq] at hd_lt
  have hchi_pos := hall_half d hd1 hd_lt hd_odd
  omega

/-! ### Sharpness of `p ≥ 19`: Kernel Verification of `p = 7` and `p = 11` Grid Blockings -/

private theorem blocked_on_dyadic_grid_of_finset {p H : ℕ} (hp : 0 < p) (hH : 0 < H)
    {U W : Finset ℕ}
    (hfin : ∀ r ∈ Finset.range (H * p),
      (∃ u ∈ U, classOf (H * p) ((u : ℤ) * (r : ℤ)) < H) ∨
      (∃ w ∈ W, classOf (H * p) (((p * w : ℕ) : ℤ) * (r : ℤ)) < H)) :
    ∀ k : ℤ,
      (∃ u ∈ U, dist1 ((u : ℝ) * ((k : ℝ) / ((H * p : ℕ) : ℝ))) < 1 / (p : ℝ)) ∨
      (∃ w ∈ W, dist1 (((p * w : ℕ) : ℝ) * ((k : ℝ) / ((H * p : ℕ) : ℝ))) < 1 / (p : ℝ)) := by
  intro k
  have hHp_pos : 0 < H * p := Nat.mul_pos hH hp
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hHpR : (0 : ℝ) < ((H * p : ℕ) : ℝ) := Nat.cast_pos.mpr hHp_pos
  set r : ℕ := (k % ((H * p : ℕ) : ℤ)).toNat
  have hr0 : 0 ≤ k % ((H * p : ℕ) : ℤ) := Int.emod_nonneg k (by positivity)
  have hr_lt : r < H * p := by
    have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < ((H * p : ℕ) : ℤ))
    omega
  have hk_mod : (r : ℤ) ≡ k [ZMOD ((H * p : ℕ) : ℤ)] := by
    change (r : ℤ) % ((H * p : ℕ) : ℤ) = k % ((H * p : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hr0, Int.emod_emod]
  have hdist_iff : ∀ m : ℕ,
      classOf (H * p) ((m : ℤ) * (r : ℤ)) < H →
      dist1 ((m : ℝ) * ((k : ℝ) / ((H * p : ℕ) : ℝ))) < 1 / (p : ℝ) := by
    intro m hcl
    have hcl_k : classOf (H * p) ((m : ℤ) * k) < H := by
      rwa [← classOf_congr (hk_mod.mul_left (m : ℤ))]
    have heq : (m : ℝ) * ((k : ℝ) / ((H * p : ℕ) : ℝ)) =
        (((m : ℤ) * k : ℤ) : ℝ) / ((H * p : ℕ) : ℝ) := by push_cast; ring
    rw [heq, dist1_div_eq_classOf_div hHp_pos, div_lt_div_iff₀ hHpR hpR, one_mul,
      ← Nat.cast_mul, Nat.cast_lt]
    exact (Nat.mul_lt_mul_right hp).mpr hcl_k
  rcases hfin r (Finset.mem_range.mpr hr_lt) with ⟨u, huU, hcu⟩ | ⟨w, hwW, hcw⟩
  · exact Or.inl ⟨u, huU, hdist_iff u hcu⟩
  · exact Or.inr ⟨w, hwW, hdist_iff (p * w) hcw⟩

private theorem p7_finset_check :
    ∀ r ∈ Finset.range (dyadicH 7 * 7),
      (∃ u ∈ ({2, 4, 6, 10} : Finset ℕ),
        classOf (dyadicH 7 * 7) ((u : ℤ) * (r : ℤ)) < dyadicH 7) ∨
      (∃ w ∈ ({1, 2} : Finset ℕ),
        classOf (dyadicH 7 * 7) (((7 * w : ℕ) : ℤ) * (r : ℤ)) < dyadicH 7) := by
  decide +kernel

private theorem p11_finset_check :
    ∀ r ∈ Finset.range (dyadicH 11 * 11),
      (∃ u ∈ ({2, 8, 10, 18, 50, 74} : Finset ℕ),
        classOf (dyadicH 11 * 11) ((u : ℤ) * (r : ℤ)) < dyadicH 11) ∨
      (∃ w ∈ ({1, 2, 3, 5} : Finset ℕ),
        classOf (dyadicH 11 * 11) (((11 * w : ℕ) : ℤ) * (r : ℤ)) < dyadicH 11) := by
  decide +kernel

/-- **Sharpness at `p = 7` (`p7_grid_blocked`, Theorem 1.3(c)).**
At `p = 7` (`dyadicH 7 = 4`, `H * p = 28`), the critical-split pair `U = {2, 4, 6, 10}`,
`W = {1, 2}` (`4 ∤ w` for all `w ∈ W`) blocks every point `k / 28` (`k : ℤ`) at threshold `1 / 7`. -/
theorem p7_grid_blocked :
    ∀ k : ℤ,
      (∃ u ∈ ({2, 4, 6, 10} : Finset ℕ),
        dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH 7 * 7 : ℕ) : ℝ))) < 1 / (7 : ℝ)) ∨
      (∃ w ∈ ({1, 2} : Finset ℕ),
        dist1 (((7 * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH 7 * 7 : ℕ) : ℝ))) < 1 / (7 : ℝ)) :=
  blocked_on_dyadic_grid_of_finset (by decide) (by decide) p7_finset_check

/-- **Sharpness at `p = 11` (`p11_grid_blocked`, Theorem 1.3(c)).**
At `p = 11` (`dyadicH 11 = 8`, `H * p = 88`), the critical-split pair
`U = {2, 8, 10, 18, 50, 74}`, `W = {1, 2, 3, 5}` (`4 ∤ w` for all `w ∈ W`) blocks every point
`k / 88` (`k : ℤ`) at threshold `1 / 11`. -/
theorem p11_grid_blocked :
    ∀ k : ℤ,
      (∃ u ∈ ({2, 8, 10, 18, 50, 74} : Finset ℕ),
        dist1 ((u : ℝ) * ((k : ℝ) / ((dyadicH 11 * 11 : ℕ) : ℝ))) < 1 / (11 : ℝ)) ∨
      (∃ w ∈ ({1, 2, 3, 5} : Finset ℕ),
        dist1 (((11 * w : ℕ) : ℝ) * ((k : ℝ) / ((dyadicH 11 * 11 : ℕ) : ℝ))) < 1 / (11 : ℝ)) :=
  blocked_on_dyadic_grid_of_finset (by decide) (by decide) p11_finset_check

end LonelyRunner
