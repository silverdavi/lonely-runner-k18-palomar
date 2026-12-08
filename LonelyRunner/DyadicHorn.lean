module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Criterion
public import LonelyRunner.Level1Cover
public import LonelyRunner.UpTo15.Level1Bridge

@[expose] public section

/-!
# The Dyadic Horn Rule for `K + 1 < q < 2 * (K + 1)` and `q = 37` Trace Verification

Formalizes Proposition 2.5 (`prop:horn`, `dyadic_horn_iff`) and the worked `K = 18, q = 37`
combinatorial trace (`q37_horn_traces`) from §2.3 (`02_k18_sieve_and_horn.tex`):

1. **Proposition 2.5 (`dyadic_horn_iff`):**
   For `K ≥ 1`, `N = K + 1`, and an odd prime `q` with `N < q < 2 * N`, let
   `W ⊆ ZMod (2 * q)` be a set of `q`-unit residues (`∀ w ∈ W, w.val % q ≠ 0`) closed under
   negation (`∀ w ∈ W, -w ∈ W`). Defining `M = hornMixedClasses q W` (folded classes in
   `X_q = foldedUniv q` whose even and odd lifts mod `2 * q` both appear in `W`),
   `E = hornPureEvenClasses q W` (pure classes whose unique lift in `W` is even), and
   `R = hornOddSteps K q = {r ∈ {1, 3} : r * (K + 1) < 2 * q}`, `W` blocks every grid point
   `j / (2 * q)` (`j : ZMod (2 * q)`) at threshold `1 / (K + 1)` if and only if:
   * (i) every `x ∈ foldedUniv q` is represented in `W`,
   * (ii) `(M ∪ E).Nonempty`, and
   * (iii) for every `x ∈ foldedUniv q` with `2x ∉ M` and `∀ r ∈ R, r * x ∉ M`,
     `(∀ r ∈ R, r * x ∈ E) → 2x ∈ E`.
   Also proves the primitive-counterexample supplement (`dyadic_horn_not_all_pure_even`).

2. **Worked `K = 18, q = 37` Horn-Clause & Burnside Verification (`q37_horn_traces`):**
   * Proves the explicit bijection between Horn-closed subsets `E ⊆ foldedUniv 37` and length-18
     cyclic binary words `(Fin 18 → Bool)` avoiding `1***10` (`card_hornSubsets37_eq_words18`).
   * Proves the exact bijection between `d`-periodic Horn-closed cyclic words and closed walks of
     the `32 × 32` 5-bit transfer matrix `T` (`card_periodicHornWords_eq_trace`).
   * Verifies via `decide +kernel` (`q37_horn_traces`) that:
     - `(tr T^1, tr T^2, tr T^3, tr T^6, tr T^9, tr T^18) = (2, 2, 5, 29, 77, 16157)`,
     - non-all-odd Horn-closed binary cyclic words of length 18 (and non-empty Horn-closed subsets
       of `X_37`) number `16156`, and
     - primitive cyclic orbits (orbits of non-constant Horn-closed words under `ZMod 18` rotation,
       proved via Burnside's lemma) number `905`.
-/

namespace LonelyRunner

/-! ## §1  Even and Odd Lifts Modulo `2 * q` and Proposition 2.5 (`dyadic_horn_iff`) -/

/-- Odd integer steps `R = {r ∈ ℤ_{>0} : r odd, r * (K + 1) < 2 * q} ⊆ {1, 3}` in Prop. 2.5. -/
def hornOddSteps (K q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 3).filter fun r => r % 2 = 1 ∧ r * (K + 1) < 2 * q

theorem mem_hornOddSteps_iff {K q r : ℕ} (hq_hi : q < 2 * (K + 1)) :
    r ∈ hornOddSteps K q ↔ 1 ≤ r ∧ r % 2 = 1 ∧ r * (K + 1) < 2 * q := by
  unfold hornOddSteps
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, _⟩, hodd, hlt⟩
    exact ⟨hr1, hodd, hlt⟩
  · rintro ⟨hr1, hodd, hlt⟩
    have hr_lt4 : r < 4 := by
      by_contra hge4
      have h1 : 4 * (K + 1) ≤ r * (K + 1) := Nat.mul_le_mul_right (K + 1) (by omega)
      omega
    exact ⟨⟨hr1, by omega⟩, hodd, hlt⟩

/-- Canonical lift of folded class `x ∈ [1, (q - 1) / 2]` to an even representative in `1 .. q - 1`
modulo `2 * q` (for odd `q`). -/
def evenLift (q x : ℕ) : ZMod (2 * q) :=
  if x % 2 = 0 then (x : ZMod (2 * q)) else ((q - x : ℕ) : ZMod (2 * q))

/-- Canonical lift of folded class `x ∈ [1, (q - 1) / 2]` to an odd representative in `1 .. q - 1`
modulo `2 * q` (for odd `q`). -/
def oddLift (q x : ℕ) : ZMod (2 * q) :=
  if x % 2 = 1 then (x : ZMod (2 * q)) else ((q - x : ℕ) : ZMod (2 * q))

/-- Mixed folded classes `M ⊆ X_q`: classes whose even and odd lifts both belong to `W`. -/
def hornMixedClasses (q : ℕ) (W : Finset (ZMod (2 * q))) : Finset ℕ :=
  (foldedUniv q).filter fun x => evenLift q x ∈ W ∧ oddLift q x ∈ W

/-- Pure-even folded classes `E ⊆ X_q \ M`: classes whose even lift belongs to `W` and whose odd
lift does not. -/
def hornPureEvenClasses (q : ℕ) (W : Finset (ZMod (2 * q))) : Finset ℕ :=
  (foldedUniv q).filter fun x => evenLift q x ∈ W ∧ oddLift q x ∉ W

/-- `W ⊆ ZMod (2 * q)` blocks all grid points `j / (2 * q)` at threshold `1 / (K + 1)`. -/
def blocksModTwoMul (K q : ℕ) (W : Finset (ZMod (2 * q))) : Prop :=
  ∀ j : ZMod (2 * q), ∃ w ∈ W,
    dist1 ((w.val : ℝ) * (j.val : ℝ) / ((2 * q : ℕ) : ℝ)) < 1 / ((K : ℝ) + 1)

private theorem evenLift_props {q x : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hx : x ∈ foldedUniv q) :
    (evenLift q x).val % q ≠ 0 ∧
    (evenLift q x).val % 2 = 0 ∧
    fold q ((evenLift q x).val : ℤ) = x := by
  have : NeZero (2 * q) := ⟨by omega⟩
  rw [foldedUniv, Finset.mem_Icc] at hx
  unfold evenLift
  split_ifs with hx2
  · have hval : ((x : ZMod (2 * q))).val = x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    refine ⟨?_, hx2, classOf_natCast_of_mem_foldedUniv hq3 (Finset.mem_Icc.mpr hx)⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hval : (((q - x : ℕ) : ZMod (2 * q))).val = q - x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    refine ⟨?_, by omega, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hcast : ((q - x : ℕ) : ℤ) ≡ -(x : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
      unfold fold
      rw [classOf_congr hcast, classOf_neg (by omega)]
      exact classOf_natCast_of_mem_foldedUniv hq3 (Finset.mem_Icc.mpr hx)

private theorem oddLift_props {q x : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hx : x ∈ foldedUniv q) :
    (oddLift q x).val % q ≠ 0 ∧
    (oddLift q x).val % 2 = 1 ∧
    fold q ((oddLift q x).val : ℤ) = x := by
  have : NeZero (2 * q) := ⟨by omega⟩
  rw [foldedUniv, Finset.mem_Icc] at hx
  unfold oddLift
  split_ifs with hx2
  · have hval : ((x : ZMod (2 * q))).val = x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    refine ⟨?_, hx2, classOf_natCast_of_mem_foldedUniv hq3 (Finset.mem_Icc.mpr hx)⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hval : (((q - x : ℕ) : ZMod (2 * q))).val = q - x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    refine ⟨?_, by omega, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hcast : ((q - x : ℕ) : ℤ) ≡ -(x : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
      unfold fold
      rw [classOf_congr hcast, classOf_neg (by omega)]
      exact classOf_natCast_of_mem_foldedUniv hq3 (Finset.mem_Icc.mpr hx)

/-- CRT parity uniqueness on `ZMod (2 * q)`: for odd `q`, two elements of `ZMod (2 * q)` with the
same folded class mod `q` and the same `.val % 2` are equal up to sign in `ZMod (2 * q)`. -/
private theorem zmod_two_mul_eq_or_neg_of_fold_and_parity {q : ℕ} (hq3 : 3 ≤ q)
    (hq_odd : q % 2 = 1) {w₁ w₂ : ZMod (2 * q)}
    (hfold : fold q (w₁.val : ℤ) = fold q (w₂.val : ℤ))
    (hpar : w₁.val % 2 = w₂.val % 2) :
    w₁ = w₂ ∨ w₁ = -w₂ := by
  have : NeZero (2 * q) := ⟨by omega⟩
  have hcop2q : IsCoprime (2 : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  obtain ⟨ε₁, hε₁, hm₁⟩ := exists_sign_classOf_modEq (by omega : 0 < q) (w₁.val : ℤ)
  obtain ⟨ε₂, hε₂, hm₂⟩ := exists_sign_classOf_modEq (by omega : 0 < q) (w₂.val : ℤ)
  have hm_eq : ε₁ * (w₁.val : ℤ) ≡ ε₂ * (w₂.val : ℤ) [ZMOD (q : ℤ)] := by
    have hfc : (classOf q (w₁.val : ℤ) : ℤ) = (classOf q (w₂.val : ℤ) : ℤ) := by
      exact_mod_cast hfold
    exact hm₁.symm.trans (hfc ▸ hm₂)
  have hpm_q : (w₁.val : ℤ) ≡ (w₂.val : ℤ) [ZMOD (q : ℤ)] ∨
      (w₁.val : ℤ) ≡ -(w₂.val : ℤ) [ZMOD (q : ℤ)] := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left; simpa using hm_eq
    · right; simpa using hm_eq
    · right; simpa using hm_eq.neg
    · left; simpa using hm_eq.neg
  rcases hpm_q with hq_pos | hq_neg
  · left
    have h2 : (2 : ℤ) ∣ (w₁.val : ℤ) - (w₂.val : ℤ) := by omega
    have hq_d : (q : ℤ) ∣ (w₁.val : ℤ) - (w₂.val : ℤ) := Int.modEq_iff_dvd.mp hq_pos.symm
    have h2q : ((2 * q : ℕ) : ℤ) ∣ (w₁.val : ℤ) - (w₂.val : ℤ) := by
      push_cast; exact hcop2q.mul_dvd h2 hq_d
    have hz : (((w₁.val : ℤ) - (w₂.val : ℤ) : ℤ) : ZMod (2 * q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * q)).mpr h2q
    push_cast at hz
    simp only [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.mp hz
  · right
    have h2 : (2 : ℤ) ∣ (w₁.val : ℤ) + (w₂.val : ℤ) := by omega
    have hq_d : (q : ℤ) ∣ (w₁.val : ℤ) + (w₂.val : ℤ) := by
      have h := Int.modEq_iff_dvd.mp hq_neg.symm
      convert h using 1; ring
    have h2q : ((2 * q : ℕ) : ℤ) ∣ (w₁.val : ℤ) + (w₂.val : ℤ) := by
      push_cast; exact hcop2q.mul_dvd h2 hq_d
    have hz : (((w₁.val : ℤ) + (w₂.val : ℤ) : ℤ) : ZMod (2 * q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * q)).mpr h2q
    push_cast at hz
    simp only [ZMod.natCast_zmod_val] at hz
    exact eq_neg_of_add_eq_zero_left hz

theorem evenLift_mem_iff {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {W : Finset (ZMod (2 * q))} (hW_neg : ∀ w ∈ W, -w ∈ W)
    {x : ℕ} (hx : x ∈ foldedUniv q) :
    evenLift q x ∈ W ↔ ∃ w ∈ W, fold q (w.val : ℤ) = x ∧ w.val % 2 = 0 := by
  obtain ⟨_, hpar_e, hfold_e⟩ := evenLift_props hq3 hq_odd hx
  constructor
  · intro he
    exact ⟨evenLift q x, he, hfold_e, hpar_e⟩
  · rintro ⟨w, hwW, hfw, hpw⟩
    rcases zmod_two_mul_eq_or_neg_of_fold_and_parity hq3 hq_odd
      (hfold_e.trans hfw.symm) (hpar_e.trans hpw.symm) with heq | hneg
    · rwa [heq]
    · rw [hneg]; exact hW_neg w hwW

theorem oddLift_mem_iff {q : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    {W : Finset (ZMod (2 * q))} (hW_neg : ∀ w ∈ W, -w ∈ W)
    {x : ℕ} (hx : x ∈ foldedUniv q) :
    oddLift q x ∈ W ↔ ∃ w ∈ W, fold q (w.val : ℤ) = x ∧ w.val % 2 = 1 := by
  obtain ⟨_, hpar_o, hfold_o⟩ := oddLift_props hq3 hq_odd hx
  constructor
  · intro ho
    exact ⟨oddLift q x, ho, hfold_o, hpar_o⟩
  · rintro ⟨w, hwW, hfw, hpw⟩
    rcases zmod_two_mul_eq_or_neg_of_fold_and_parity hq3 hq_odd
      (hfold_o.trans hfw.symm) (hpar_o.trans hpw.symm) with heq | hneg
    · rwa [heq]
    · rw [hneg]; exact hW_neg w hwW

private theorem classOf_two_mul_int {q : ℕ} (hq : 0 < q) (z : ℤ) :
    classOf (2 * q) (2 * z) = 2 * classOf q z := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have hr0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqZ.ne'
  have hr_ltZ : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hmod : (2 * z) % ((2 * q : ℕ) : ℤ) = 2 * (z % (q : ℤ)) := by
    have hdiv := (Int.mul_ediv_add_emod z (q : ℤ)).symm
    have h2z : 2 * z = 2 * (z % (q : ℤ)) + ((2 * q : ℕ) : ℤ) * (z / (q : ℤ)) := by
      push_cast; linarith
    rw [h2z, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  have htoNat : ((2 * z) % ((2 * q : ℕ) : ℤ)).toNat = 2 * (z % (q : ℤ)).toNat := by
    rw [hmod]; omega
  unfold classOf
  rw [htoNat]
  set r := (z % (q : ℤ)).toNat
  have hr_lt : r < q := by omega
  rcases le_total r (q - r) with hle | hge
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right hge, Nat.min_eq_right (by omega)]
    omega

private theorem classOf_two_mul_parity {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (classOf (2 * q) z) % 2 = (z % 2).toNat := by
  have h2qZ : (0 : ℤ) < ((2 * q : ℕ) : ℤ) := by omega
  set r : ℕ := (z % ((2 * q : ℕ) : ℤ)).toNat
  have hr0 : 0 ≤ z % ((2 * q : ℕ) : ℤ) := Int.emod_nonneg z h2qZ.ne'
  have hr_lt : r < 2 * q := by
    have hlt := Int.emod_lt_of_pos z h2qZ
    omega
  have hrZ : (r : ℤ) = z % ((2 * q : ℕ) : ℤ) := Int.toNat_of_nonneg hr0
  have hpar_r : r % 2 = (z % 2).toNat := by
    have hdiv2 : (2 : ℤ) ∣ ((2 * q : ℕ) : ℤ) := ⟨(q : ℤ), by push_cast; ring⟩
    have hm : (r : ℤ) % 2 = z % 2 := by
      rw [hrZ, Int.emod_emod_of_dvd z hdiv2]
    have hz2_0 : 0 ≤ z % 2 := Int.emod_nonneg z (by omega)
    omega
  unfold classOf
  change (min r (2 * q - r)) % 2 = (z % 2).toNat
  rcases le_total r (2 * q - r) with hle | hge
  · rw [Nat.min_eq_left hle, hpar_r]
  · rw [Nat.min_eq_right hge]
    have hsub : (2 * q - r) % 2 = r % 2 := by omega
    rw [hsub, hpar_r]

private theorem classOf_two_mul_eq_iff_mod_q {q s : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hs_pos : 0 < s) (hs_le : s ≤ q) {z : ℤ} (hpar : (z % 2).toNat = s % 2) :
    classOf (2 * q) z = s ↔ (z ≡ (s : ℤ) [ZMOD (q : ℤ)] ∨ z ≡ -(s : ℤ) [ZMOD (q : ℤ)]) := by
  have h2q_pos : 0 < 2 * q := by omega
  have hcop2q : IsCoprime (2 : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  constructor
  · intro hc
    obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq h2q_pos z
    rw [hc] at hm
    have hdvd_q : ((q : ℤ) ∣ ((2 * q : ℕ) : ℤ)) := ⟨2, by push_cast; ring⟩
    have hmq : (s : ℤ) ≡ ε * z [ZMOD (q : ℤ)] := Int.ModEq.of_dvd hdvd_q hm
    rcases hε with rfl | rfl
    · left; simpa using hmq.symm
    · right; simpa using hmq.neg.symm
  · intro hpm
    have hz2 : (z % 2) = ((s % 2 : ℕ) : ℤ) := by
      have h0 : 0 ≤ z % 2 := Int.emod_nonneg z (by omega)
      omega
    have hmod2q : z ≡ (s : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] ∨
        z ≡ -(s : ℤ) [ZMOD ((2 * q : ℕ) : ℤ)] := by
      rcases hpm with hp1 | hp2
      · left
        apply Int.modEq_iff_dvd.mpr
        have hq_d : (q : ℤ) ∣ (s : ℤ) - z := Int.modEq_iff_dvd.mp hp1
        have h2_d : (2 : ℤ) ∣ (s : ℤ) - z := by omega
        have h2q_d := hcop2q.mul_dvd h2_d hq_d
        simpa [mul_comm] using h2q_d
      · right
        apply Int.modEq_iff_dvd.mpr
        have hq_d : (q : ℤ) ∣ -(s : ℤ) - z := Int.modEq_iff_dvd.mp hp2
        have h2_d : (2 : ℤ) ∣ -(s : ℤ) - z := by omega
        have h2q_d := hcop2q.mul_dvd h2_d hq_d
        simpa [mul_comm] using h2q_d
    rcases hmod2q with hm1 | hm2
    · rw [classOf_congr hm1]
      unfold classOf
      have hrem : (s : ℤ) % ((2 * q : ℕ) : ℤ) = (s : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hrem, Int.toNat_natCast]
      exact Nat.min_eq_left (by omega)
    · rw [classOf_congr hm2, classOf_neg h2q_pos]
      unfold classOf
      have hrem : (s : ℤ) % ((2 * q : ℕ) : ℤ) = (s : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hrem, Int.toNat_natCast]
      exact Nat.min_eq_left (by omega)

private theorem mul_mod_pm_iff_fold_eq_foldedMul {q w J s : ℕ} (hq : q.Prime) (_hq3 : 3 ≤ q)
    (_hw : w % q ≠ 0) (hJ : J % q ≠ 0) (_hs1 : 1 ≤ s) (_hsq : s < q) :
    (((w : ℤ) * (J : ℤ) ≡ (s : ℤ) [ZMOD (q : ℤ)]) ∨
      ((w : ℤ) * (J : ℤ) ≡ -(s : ℤ) [ZMOD (q : ℤ)])) ↔
      fold q (w : ℤ) = foldedMul q s (fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hJ0 : (J : ZMod q) ≠ 0 := fun h0 =>
    hJ (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff J q).mp h0))
  set t : ℕ := ((J : ZMod q)⁻¹).val
  have ht_mod : ((t : ℤ) * (J : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    push_cast
    dsimp only [t]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hJ0]
  have hJt_mod : ((J : ℤ) * (t : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
    simpa [mul_comm] using ht_mod
  set x : ℕ := fold q (t : ℤ)
  have hrhs : foldedMul q s x = classOf q ((s : ℤ) * (t : ℤ)) := by
    dsimp only [x]
    rw [← classOf_mul_nat hq.pos s (t : ℤ)]
  rw [hrhs]
  unfold fold
  constructor
  · intro hpm
    rcases hpm with hp1 | hp2
    · have hm := hp1.mul_right (t : ℤ)
      have h1 : (w : ℤ) * (J : ℤ) * (t : ℤ) ≡ (w : ℤ) [ZMOD (q : ℤ)] := by
        have h := hJt_mod.mul_left (w : ℤ)
        simpa [mul_assoc] using h
      exact classOf_congr (h1.symm.trans (by simpa [mul_assoc] using hm))
    · have hm := hp2.mul_right (t : ℤ)
      have h1 : (w : ℤ) * (J : ℤ) * (t : ℤ) ≡ (w : ℤ) [ZMOD (q : ℤ)] := by
        have h := hJt_mod.mul_left (w : ℤ)
        simpa [mul_assoc] using h
      have h2 : (w : ℤ) ≡ -((s : ℤ) * (t : ℤ)) [ZMOD (q : ℤ)] :=
        h1.symm.trans (by simpa [mul_assoc] using hm)
      rw [classOf_congr h2, classOf_neg hq.pos]
  · intro hceq
    obtain ⟨ε₁, hε₁, hm₁⟩ := exists_sign_classOf_modEq hq.pos (w : ℤ)
    obtain ⟨ε₂, hε₂, hm₂⟩ := exists_sign_classOf_modEq hq.pos ((s : ℤ) * (t : ℤ))
    have hm_eq : ε₁ * (w : ℤ) ≡ ε₂ * ((s : ℤ) * (t : ℤ)) [ZMOD (q : ℤ)] := by
      have hfc : (classOf q (w : ℤ) : ℤ) = (classOf q ((s : ℤ) * (t : ℤ)) : ℤ) := by
        exact_mod_cast hceq
      exact hm₁.symm.trans (hfc ▸ hm₂)
    have hm_J := hm_eq.mul_right (J : ℤ)
    have hm_J' : ε₁ * ((w : ℤ) * (J : ℤ)) ≡ ε₂ * ((s : ℤ) * (t : ℤ)) * (J : ℤ) [ZMOD (q : ℤ)] := by
      simpa [mul_assoc] using hm_J
    have hrhs_J : ε₂ * ((s : ℤ) * (t : ℤ)) * (J : ℤ) ≡ ε₂ * (s : ℤ) [ZMOD (q : ℤ)] := by
      have h := ht_mod.mul_left (ε₂ * (s : ℤ))
      simpa [mul_assoc] using h
    have hcomb : ε₁ * ((w : ℤ) * (J : ℤ)) ≡ ε₂ * (s : ℤ) [ZMOD (q : ℤ)] :=
      hm_J'.trans hrhs_J
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left; simpa using hcomb
    · right; simpa using hcomb
    · right; simpa using hcomb.neg
    · left; simpa using hcomb.neg

private theorem int_mul_emod_two_toNat (a b : ℕ) :
    (((a : ℤ) * (b : ℤ)) % 2).toNat = (a % 2 * (b % 2)) % 2 := by
  have h : ((a : ℤ) * (b : ℤ)) % 2 = (((a * b) % 2 : ℕ) : ℤ) := by omega
  rw [h, Int.toNat_natCast, Nat.mul_mod]

private theorem inv_val_pos_and_lt {q n : ℕ} [Fact q.Prime] (h0 : (n : ZMod q) ≠ 0) :
    0 < ((n : ZMod q)⁻¹).val ∧ ((n : ZMod q)⁻¹).val < q := by
  have hinv0 : (n : ZMod q)⁻¹ ≠ 0 := inv_ne_zero h0
  refine ⟨?_, ((n : ZMod q)⁻¹).val_lt⟩
  by_contra hle
  have hv0 : ((n : ZMod q)⁻¹).val = 0 := by omega
  apply hinv0
  rw [← ZMod.natCast_zmod_val ((n : ZMod q)⁻¹), hv0, Nat.cast_zero]

/-- **Proposition 2.5 (`dyadic_horn_iff`, Dyadic Horn rule for `K + 1 < q < 2 * (K + 1)`).**
For `K ≥ 1` and an odd prime `q` with `K + 1 < q < 2 * (K + 1)`, a negation-closed set
`W ⊆ ZMod (2 * q)` of `q`-unit residues blocks all of `ZMod (2 * q)` at threshold `1 / (K + 1)`
if and only if:
1. every folded class `x ∈ foldedUniv q` has its even or odd lift in `W`,
2. `(M ∪ E).Nonempty`, and
3. the Horn clause `(∀ r ∈ hornOddSteps K q, foldedMul q r x ∈ E) → foldedMul q 2 x ∈ E` holds
   for every `x ∈ foldedUniv q` with `foldedMul q 2 x ∉ M` and
   `∀ r ∈ hornOddSteps K q, foldedMul q r x ∉ M`. -/
theorem dyadic_horn_iff {K q : ℕ} (hK : 1 ≤ K) (hq : q.Prime)
    (hq_lo : K + 1 < q) (hq_hi : q < 2 * (K + 1))
    {W : Finset (ZMod (2 * q))}
    (hW_unit : ∀ w ∈ W, w.val % q ≠ 0)
    (hW_neg : ∀ w ∈ W, -w ∈ W) :
    blocksModTwoMul K q W ↔
      (∀ x ∈ foldedUniv q, evenLift q x ∈ W ∨ oddLift q x ∈ W) ∧
      (hornMixedClasses q W ∪ hornPureEvenClasses q W).Nonempty ∧
      (∀ x ∈ foldedUniv q,
        foldedMul q 2 x ∉ hornMixedClasses q W →
        (∀ r ∈ hornOddSteps K q, foldedMul q r x ∉ hornMixedClasses q W) →
        (∀ r ∈ hornOddSteps K q, foldedMul q r x ∈ hornPureEvenClasses q W) →
        foldedMul q 2 x ∈ hornPureEvenClasses q W) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 < q := by omega
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  have : NeZero (2 * q) := ⟨by omega⟩
  have h2q_pos : 0 < 2 * q := by omega
  set M := hornMixedClasses q W
  set E := hornPureEvenClasses q W
  have hbad_iff : ∀ (w j : ZMod (2 * q)),
      dist1 ((w.val : ℝ) * (j.val : ℝ) / ((2 * q : ℕ) : ℝ)) < 1 / ((K : ℝ) + 1) ↔
        (K + 1) * classOf (2 * q) ((w.val : ℤ) * (j.val : ℤ)) < 2 * q := by
    intro w j
    have heq : (w.val : ℝ) * (j.val : ℝ) / ((2 * q : ℕ) : ℝ) =
        (((j.val : ℤ) * (w.val : ℤ) : ℤ) : ℝ) / ((2 * q : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, mul_comm (w.val : ℤ) (j.val : ℤ)]
    exact badAt_iff_classOf_lt h2q_pos (fun _ : Fin K => (w.val : ℤ)) (j.val : ℤ) ⟨0, hK⟩
  have hfoldedMul_mem : ∀ {s x : ℕ}, 1 ≤ s → s < q → x ∈ foldedUniv q →
      foldedMul q s x ∈ foldedUniv q := by
    intro s x hs1 hsq hx
    have hcx : classOf q (x : ℤ) = x := classOf_natCast_of_mem_foldedUniv hq3 hx
    rw [← hcx, ← classOf_mul_nat hq.pos s (x : ℤ)]
    have hx_bounds := Finset.mem_Icc.mp hx
    have hnd_s : ¬ (q : ℤ) ∣ (s : ℤ) := fun hd => by
      have := Nat.le_of_dvd hs1 (Int.natCast_dvd_natCast.mp hd); omega
    have hnd_x : ¬ (q : ℤ) ∣ (x : ℤ) := fun hd => by
      have := Nat.le_of_dvd hx_bounds.1 (Int.natCast_dvd_natCast.mp hd); omega
    have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact classOf_mem_foldedUniv hq3 hq_odd fun hd =>
      (hpZ.dvd_or_dvd hd).elim hnd_s hnd_x
  have hME_eq : M ∪ E = (foldedUniv q).filter (fun x => evenLift q x ∈ W) := by
    ext x
    simp only [M, E, hornMixedClasses, hornPureEvenClasses, Finset.mem_union, Finset.mem_filter]
    tauto
  have hodd_J_iff : ∀ (J : ℕ), J < 2 * q → J % 2 = 1 → J % q ≠ 0 →
      ((∃ w ∈ W, (K + 1) * classOf (2 * q) ((w.val : ℤ) * (J : ℤ)) < 2 * q) ↔
        (evenLift q (foldedMul q 2 (fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ))) ∈ W ∨
          ∃ r ∈ hornOddSteps K q,
            oddLift q (foldedMul q r (fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ))) ∈ W)) := by
    intro J _hJ_lt hJ_odd hJq
    set x : ℕ := fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ)
    have hJ0 : (J : ZMod q) ≠ 0 := fun h0 =>
      hJq (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff J q).mp h0))
    obtain ⟨ht_pos, ht_lt⟩ := inv_val_pos_and_lt hJ0
    have hxU : x ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd fun hd => by
      have := Nat.le_of_dvd ht_pos (Int.natCast_dvd_natCast.mp hd); omega
    constructor
    · rintro ⟨w, hwW, hlt⟩
      set s : ℕ := classOf (2 * q) ((w.val : ℤ) * (J : ℤ))
      have hs_par : s % 2 = w.val % 2 := by
        dsimp only [s]
        rw [classOf_two_mul_parity hq.pos, int_mul_emod_two_toNat, hJ_odd, mul_one, Nat.mod_mod]
      have hs_not_q : s % q ≠ 0 := by
        intro hsq0
        obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq h2q_pos ((w.val : ℤ) * (J : ℤ))
        have hdvd_q : (q : ℤ) ∣ ((2 * q : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
        have hmq : (s : ℤ) ≡ ε * ((w.val : ℤ) * (J : ℤ)) [ZMOD (q : ℤ)] :=
          Int.ModEq.of_dvd hdvd_q hm
        have hs_dvd : (q : ℤ) ∣ (s : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hsq0)
        have hprod_dvd : (q : ℤ) ∣ ε * ((w.val : ℤ) * (J : ℤ)) :=
          (Int.ModEq.dvd_iff hmq).mp hs_dvd
        have hwJ_dvd : (q : ℤ) ∣ (w.val : ℤ) * (J : ℤ) := by
          rcases hε with rfl | rfl
          · simpa using hprod_dvd
          · simpa using dvd_neg.mpr hprod_dvd
        have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        rcases hpZ.dvd_or_dvd hwJ_dvd with hwd | hJd
        · exact hW_unit w hwW (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hwd))
        · exact hJq (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hJd))
      have hs_pos : 0 < s := by
        rcases Nat.eq_zero_or_pos s with hs0 | hp
        · rw [hs0] at hs_not_q; simp at hs_not_q
        · exact hp
      have hs_lt4 : s < 4 := by
        by_contra hge4
        have : 4 * (K + 1) ≤ (K + 1) * s := by nlinarith
        omega
      rcases Nat.mod_two_eq_zero_or_one w.val with hw_even | hw_odd
      · left
        have hs2 : s = 2 := by omega
        have hpm2 : (w.val : ℤ) * (J : ℤ) ≡ 2 [ZMOD (q : ℤ)] ∨
            (w.val : ℤ) * (J : ℤ) ≡ -2 [ZMOD (q : ℤ)] := by
          refine (classOf_two_mul_eq_iff_mod_q (s := 2) hq3 hq_odd (by omega) (by omega) ?_).mp hs2
          rw [int_mul_emod_two_toNat, hw_even]; omega
        have hfold_w : fold q (w.val : ℤ) = foldedMul q 2 x :=
          (mul_mod_pm_iff_fold_eq_foldedMul (s := 2) hq hq3 (hW_unit w hwW) hJq (by omega) (by omega)).mp hpm2
        exact (evenLift_mem_iff hq3 hq_odd hW_neg (hfoldedMul_mem (s := 2) (by omega) (by omega) hxU)).mpr
          ⟨w, hwW, hfold_w, hw_even⟩
      · right
        have hs_odd : s % 2 = 1 := by omega
        have hr_mem : s ∈ hornOddSteps K q :=
          (mem_hornOddSteps_iff hq_hi).mpr ⟨by omega, hs_odd, by nlinarith⟩
        have hs13 : s = 1 ∨ s = 3 := by omega
        have hs_lt_q : s < q := by
          rcases hs13 with hs1 | hs3
          · rw [hs1]; omega
          · have : 3 * (K + 1) < 2 * q := by nlinarith
            omega
        have hpm_s : (w.val : ℤ) * (J : ℤ) ≡ (s : ℤ) [ZMOD (q : ℤ)] ∨
            (w.val : ℤ) * (J : ℤ) ≡ -(s : ℤ) [ZMOD (q : ℤ)] := by
          refine (classOf_two_mul_eq_iff_mod_q hq3 hq_odd hs_pos hs_lt_q.le ?_).mp rfl
          rw [int_mul_emod_two_toNat, hw_odd, hJ_odd, hs_odd]
        have hfold_w : fold q (w.val : ℤ) = foldedMul q s x :=
          (mul_mod_pm_iff_fold_eq_foldedMul hq hq3 (hW_unit w hwW) hJq hs_pos hs_lt_q).mp hpm_s
        refine ⟨s, hr_mem, ?_⟩
        exact (oddLift_mem_iff hq3 hq_odd hW_neg (hfoldedMul_mem hs_pos hs_lt_q hxU)).mpr
          ⟨w, hwW, hfold_w, hw_odd⟩
    · rintro (he2 | ⟨r, hrR, hor⟩)
      · set w := evenLift q (foldedMul q 2 x)
        obtain ⟨hw_q, hw_par, hw_fold⟩ :=
          evenLift_props hq3 hq_odd (hfoldedMul_mem (s := 2) (by omega) (by omega) hxU)
        have hpm2 : (w.val : ℤ) * (J : ℤ) ≡ 2 [ZMOD (q : ℤ)] ∨
            (w.val : ℤ) * (J : ℤ) ≡ -2 [ZMOD (q : ℤ)] :=
          (mul_mod_pm_iff_fold_eq_foldedMul (s := 2) hq hq3 hw_q hJq (by omega) (by omega)).mpr hw_fold
        have hc2 : classOf (2 * q) ((w.val : ℤ) * (J : ℤ)) = 2 := by
          refine (classOf_two_mul_eq_iff_mod_q (s := 2) hq3 hq_odd (by omega) (by omega) ?_).mpr hpm2
          rw [int_mul_emod_two_toNat, hw_par]; omega
        refine ⟨w, he2, ?_⟩
        rw [hc2]; omega
      · obtain ⟨hr1, hr_odd, hr_lt⟩ := (mem_hornOddSteps_iff hq_hi).mp hrR
        have hr_le3 : r ≤ 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1).2
        have hr13 : r = 1 ∨ r = 3 := by omega
        have hr_lt_q : r < q := by rcases hr13 with rfl | rfl <;> omega
        set w := oddLift q (foldedMul q r x)
        obtain ⟨hw_q, hw_par, hw_fold⟩ :=
          oddLift_props hq3 hq_odd (hfoldedMul_mem hr1 hr_lt_q hxU)
        have hpm_r : (w.val : ℤ) * (J : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] ∨
            (w.val : ℤ) * (J : ℤ) ≡ -(r : ℤ) [ZMOD (q : ℤ)] :=
          (mul_mod_pm_iff_fold_eq_foldedMul hq hq3 hw_q hJq hr1 hr_lt_q).mpr hw_fold
        have hcr : classOf (2 * q) ((w.val : ℤ) * (J : ℤ)) = r := by
          refine (classOf_two_mul_eq_iff_mod_q hq3 hq_odd hr1 hr_lt_q.le ?_).mpr hpm_r
          rw [int_mul_emod_two_toNat, hw_par, hJ_odd, hr_odd]
        refine ⟨w, hor, ?_⟩
        rw [hcr]; nlinarith
  constructor
  · intro hblk
    have hcov : ∀ x ∈ foldedUniv q, evenLift q x ∈ W ∨ oddLift q x ∈ W := by
      intro x hx
      have hx_bounds := Finset.mem_Icc.mp hx
      have hx0 : (x : ZMod q) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd hx_bounds.1 ((ZMod.natCast_eq_zero_iff x q).mp h0); omega
      obtain ⟨ht_pos, ht_lt⟩ := inv_val_pos_and_lt hx0
      set t : ℕ := ((x : ZMod q)⁻¹).val
      set j : ZMod (2 * q) := ((2 * t : ℕ) : ZMod (2 * q))
      have hj_val : j.val = 2 * t := by
        dsimp only [j]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨w, hwW, hbad⟩ := hblk j
      rw [hbad_iff, hj_val, show (w.val : ℤ) * ((2 * t : ℕ) : ℤ) = 2 * ((w.val : ℤ) * (t : ℤ)) by
        push_cast; ring, classOf_two_mul_int hq.pos] at hbad
      have hc_lt : (K + 1) * classOf q ((w.val : ℤ) * (t : ℤ)) < q := by nlinarith
      have hc_pos : 0 < classOf q ((w.val : ℤ) * (t : ℤ)) := by
        have hnd_w : ¬ (q : ℤ) ∣ (w.val : ℤ) := fun hd =>
          hW_unit w hwW (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
        have hnd_t : ¬ (q : ℤ) ∣ (t : ℤ) := fun hd => by
          have := Nat.le_of_dvd ht_pos (Int.natCast_dvd_natCast.mp hd); omega
        have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have hmem := classOf_mem_foldedUniv hq3 hq_odd fun hd =>
          (hpZ.dvd_or_dvd hd).elim hnd_w hnd_t
        exact (Finset.mem_Icc.mp hmem).1
      have hc1 : classOf q ((w.val : ℤ) * (t : ℤ)) = 1 := by nlinarith
      obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq hq.pos ((w.val : ℤ) * (t : ℤ))
      rw [hc1] at hm
      have htx : ((t : ℤ) * (x : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
        push_cast; dsimp only [t]; rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hx0]
      have hwx : ε * (w.val : ℤ) ≡ (x : ℤ) [ZMOD (q : ℤ)] := by
        have h1 := hm.symm.mul_right (x : ℤ)
        have h2 : ε * ((w.val : ℤ) * (t : ℤ)) * (x : ℤ) ≡ ε * (w.val : ℤ) [ZMOD (q : ℤ)] := by
          have h3 := htx.mul_left (ε * (w.val : ℤ))
          simpa [mul_assoc] using h3
        exact h2.symm.trans (by simpa using h1)
      have hfw : fold q (w.val : ℤ) = x := by
        unfold fold
        have hcx : classOf q (ε * (w.val : ℤ)) = classOf q (x : ℤ) := classOf_congr hwx
        rw [classOf_natCast_of_mem_foldedUniv hq3 hx] at hcx
        rcases hε with rfl | rfl
        · simpa using hcx
        · simpa [classOf_neg hq.pos] using hcx
      rcases Nat.mod_two_eq_zero_or_one w.val with hwe | hwo
      · exact Or.inl ((evenLift_mem_iff hq3 hq_odd hW_neg hx).mpr ⟨w, hwW, hfw, hwe⟩)
      · exact Or.inr ((oddLift_mem_iff hq3 hq_odd hW_neg hx).mpr ⟨w, hwW, hfw, hwo⟩)
    have hME_ne : (M ∪ E).Nonempty := by
      set jq : ZMod (2 * q) := (q : ZMod (2 * q))
      have hjq_val : jq.val = q := by
        dsimp only [jq]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨w, hwW, hbad⟩ := hblk jq
      rw [hbad_iff, hjq_val] at hbad
      have hw_even : w.val % 2 = 0 := by
        by_contra hodd
        have hw1 : w.val % 2 = 1 := by omega
        have hw_nat : w.val * q = q + (2 * q) * (w.val / 2) := by
          have hw_div : w.val = 2 * (w.val / 2) + 1 := by omega
          conv_lhs => rw [hw_div]
          ring
        have hrem_nat : (w.val * q) % (2 * q) = q := by
          rw [hw_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hc_eq : classOf (2 * q) ((w.val : ℤ) * (q : ℤ)) = q := by
          unfold classOf
          rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, hrem_nat]
          have : 2 * q - q = q := by omega
          rw [this, min_self]
        rw [hc_eq] at hbad
        nlinarith
      have hnd_w : ¬ (q : ℤ) ∣ (w.val : ℤ) := fun hd =>
        hW_unit w hwW (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
      have hfwU : fold q (w.val : ℤ) ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd hnd_w
      rw [hME_eq]
      exact ⟨fold q (w.val : ℤ), Finset.mem_filter.mpr
        ⟨hfwU, (evenLift_mem_iff hq3 hq_odd hW_neg hfwU).mpr ⟨w, hwW, rfl, hw_even⟩⟩⟩
    refine ⟨hcov, hME_ne, ?_⟩
    intro x hx h2x_notM _hr_notM hr_inE
    have hx_bounds := Finset.mem_Icc.mp hx
    have hx0 : (x : ZMod q) ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd hx_bounds.1 ((ZMod.natCast_eq_zero_iff x q).mp h0); omega
    obtain ⟨ht_pos, ht_lt⟩ := inv_val_pos_and_lt hx0
    set t : ℕ := ((x : ZMod q)⁻¹).val
    set J : ℕ := if t % 2 = 1 then t else t + q
    have hJ_lt : J < 2 * q := by dsimp only [J]; split_ifs <;> omega
    have hJ_odd : J % 2 = 1 := by dsimp only [J]; split_ifs <;> omega
    have hJq : J % q ≠ 0 := by
      dsimp only [J]
      split_ifs
      · rw [Nat.mod_eq_of_lt ht_lt]; omega
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]; omega
    have hJ_inv_x : fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ) = x := by
      have hJz : (J : ZMod q) = (x : ZMod q)⁻¹ := by
        dsimp only [J]
        split_ifs
        · dsimp only [t]; exact ZMod.natCast_zmod_val _
        · push_cast; rw [ZMod.natCast_self, add_zero]
          dsimp only [t]; exact ZMod.natCast_zmod_val _
      rw [hJz, inv_inv]
      have hx_val : ((x : ZMod q)).val = x := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hx_val]
      exact classOf_natCast_of_mem_foldedUniv hq3 hx
    set j : ZMod (2 * q) := (J : ZMod (2 * q))
    have hj_val : j.val = J := by dsimp only [j]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hJ_lt]
    obtain ⟨w, hwW, hbad⟩ := hblk j
    rw [hbad_iff, hj_val] at hbad
    have hdisj := (hodd_J_iff J hJ_lt hJ_odd hJq).mp ⟨w, hwW, hbad⟩
    rw [hJ_inv_x] at hdisj
    rcases hdisj with he2 | ⟨r, hrR, hor⟩
    · have h2xU : foldedMul q 2 x ∈ foldedUniv q := hfoldedMul_mem (by omega) (by omega) hx
      have hnot_odd : oddLift q (foldedMul q 2 x) ∉ W := fun ho2 =>
        h2x_notM (Finset.mem_filter.mpr ⟨h2xU, he2, ho2⟩)
      exact Finset.mem_filter.mpr ⟨h2xU, he2, hnot_odd⟩
    · exfalso
      have hrxE := hr_inE r hrR
      exact (Finset.mem_filter.mp hrxE).2.2 hor
  · rintro ⟨hcov, hME_ne, hhorn⟩ j
    rw [hME_eq] at hME_ne
    obtain ⟨x₀, hx₀⟩ := hME_ne
    have hw_even_ex : evenLift q x₀ ∈ W := (Finset.mem_filter.mp hx₀).2
    set J : ℕ := j.val
    have hJ_lt : J < 2 * q := j.val_lt
    by_cases hJ0 : J = 0
    · refine ⟨evenLift q x₀, hw_even_ex, ?_⟩
      rw [hbad_iff]
      change (K + 1) * classOf (2 * q) (((evenLift q x₀).val : ℤ) * (J : ℤ)) < 2 * q
      rw [hJ0]
      simp [classOf, h2q_pos]
    · rcases Nat.mod_two_eq_zero_or_one J with hJ_even | hJ_odd
      · set t : ℕ := J / 2
        have hJ_eq : J = 2 * t := by omega
        have ht_pos : 0 < t := by omega
        have ht_lt : t < q := by omega
        have ht0 : (t : ZMod q) ≠ 0 := fun h0 => by
          have := Nat.le_of_dvd ht_pos ((ZMod.natCast_eq_zero_iff t q).mp h0); omega
        obtain ⟨hu_pos, hu_lt⟩ := inv_val_pos_and_lt ht0
        set x : ℕ := fold q (((t : ZMod q)⁻¹.val : ℕ) : ℤ)
        have hxU : x ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd fun hd => by
          have := Nat.le_of_dvd hu_pos (Int.natCast_dvd_natCast.mp hd); omega
        have hw_ex : ∃ w ∈ W, fold q (w.val : ℤ) = x := by
          rcases hcov x hxU with he | ho
          · exact ⟨evenLift q x, he, (evenLift_props hq3 hq_odd hxU).2.2⟩
          · exact ⟨oddLift q x, ho, (oddLift_props hq3 hq_odd hxU).2.2⟩
        obtain ⟨w, hwW, hfw⟩ := hw_ex
        refine ⟨w, hwW, ?_⟩
        rw [hbad_iff, show (j.val : ℤ) = 2 * (t : ℤ) by change (J : ℤ) = _; omega,
          show (w.val : ℤ) * (2 * (t : ℤ)) = 2 * ((w.val : ℤ) * (t : ℤ)) by ring,
          classOf_two_mul_int hq.pos]
        have hpm1 : (w.val : ℤ) * (t : ℤ) ≡ 1 [ZMOD (q : ℤ)] ∨
            (w.val : ℤ) * (t : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
          apply (mul_mod_pm_iff_fold_eq_foldedMul (s := 1) hq hq3 (hW_unit w hwW)
            (by rw [Nat.mod_eq_of_lt ht_lt]; omega) (by omega) (by omega)).mpr
          have h1mul : foldedMul q 1 x = x := by
            have hx_b := Finset.mem_Icc.mp hxU
            unfold foldedMul foldedMod
            rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
            omega
          rwa [h1mul]
        have hc1 : classOf q ((w.val : ℤ) * (t : ℤ)) = 1 := by
          rcases hpm1 with hp1 | hp2
          · rw [classOf_congr hp1]
            exact classOf_natCast_of_mem_foldedUniv hq3 (one_mem_foldedUniv hq3)
          · rw [classOf_congr hp2, classOf_neg hq.pos]
            exact classOf_natCast_of_mem_foldedUniv hq3 (one_mem_foldedUniv hq3)
        rw [hc1]; omega
      · by_cases hJq_eq : J = q
        · refine ⟨evenLift q x₀, hw_even_ex, ?_⟩
          rw [hbad_iff, show j.val = q from hJq_eq]
          have hw_par := (evenLift_props hq3 hq_odd (Finset.mem_filter.mp hx₀).1).2.1
          have hw_half : 2 * ((evenLift q x₀).val / 2) = (evenLift q x₀).val := by omega
          have hdvd2q : ((2 * q : ℕ) : ℤ) ∣ (((evenLift q x₀).val : ℤ) * (q : ℤ)) :=
            ⟨(((evenLift q x₀).val / 2 : ℕ) : ℤ), by
              have hnat : (evenLift q x₀).val * q = (2 * q) * ((evenLift q x₀).val / 2) := by
                calc (evenLift q x₀).val * q = 2 * ((evenLift q x₀).val / 2) * q := by rw [hw_half]
                  _ = (2 * q) * ((evenLift q x₀).val / 2) := by ring
              exact_mod_cast hnat⟩
          rw [classOf_zero_of_dvd hdvd2q, Nat.mul_zero]
          exact h2q_pos
        · have hJq : J % q ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            have hk_pos : 0 < k := by
              rcases Nat.eq_zero_or_pos k with rfl | hp; · simp at hk; omega
              · exact hp
            have hk_lt2 : k < 2 := by
              by_contra h2; have := Nat.mul_le_mul_left q (by omega : 2 ≤ k); omega
            have hk1 : k = 1 := by omega
            rw [hk1, mul_one] at hk
            exact hJq_eq hk
          have hJ0' : (J : ZMod q) ≠ 0 := fun h0 =>
            hJq (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff J q).mp h0))
          obtain ⟨hu_pos, _⟩ := inv_val_pos_and_lt hJ0'
          set x : ℕ := fold q (((J : ZMod q)⁻¹.val : ℕ) : ℤ)
          have hxU : x ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd fun hd => by
            have := Nat.le_of_dvd hu_pos (Int.natCast_dvd_natCast.mp hd); omega
          suffices hex : ∃ w ∈ W, (K + 1) * classOf (2 * q) ((w.val : ℤ) * (J : ℤ)) < 2 * q by
            obtain ⟨w, hwW, hlt⟩ := hex
            exact ⟨w, hwW, (hbad_iff w j).mpr hlt⟩
          apply (hodd_J_iff J hJ_lt hJ_odd hJq).mpr
          by_cases h_odd_r : ∃ r ∈ hornOddSteps K q, oddLift q (foldedMul q r x) ∈ W
          · exact Or.inr h_odd_r
          · left
            push Not at h_odd_r
            by_cases h2xM : foldedMul q 2 x ∈ M
            · exact (Finset.mem_filter.mp h2xM).2.1
            · have hr_notM : ∀ r ∈ hornOddSteps K q, foldedMul q r x ∉ M := by
                intro r hrR hm
                exact h_odd_r r hrR (Finset.mem_filter.mp hm).2.2
              have hr_inE : ∀ r ∈ hornOddSteps K q, foldedMul q r x ∈ E := by
                intro r hrR
                obtain ⟨hr1, _, _⟩ := (mem_hornOddSteps_iff hq_hi).mp hrR
                have hr_le3 : r ≤ 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrR).1).2
                have hr13 : r = 1 ∨ r = 3 := by omega
                have hr_lt_q : r < q := by rcases hr13 with rfl | rfl <;> omega
                have hrxU := hfoldedMul_mem hr1 hr_lt_q hxU
                have he_rx : evenLift q (foldedMul q r x) ∈ W :=
                  (hcov _ hrxU).resolve_right (h_odd_r r hrR)
                exact Finset.mem_filter.mpr ⟨hrxU, he_rx, h_odd_r r hrR⟩
              exact (Finset.mem_filter.mp (hhorn x hxU h2xM hr_notM hr_inE)).2.1

/-- Primitive-counterexample supplement to Proposition 2.5: if `W` is the negation-closed mod-`2q`
image `{±(v_i : ZMod (2*q))}` of a primitive tuple `v : Fin K → ℕ` with `K ≥ 1` and `q ∤ ∏ v_i`,
then `M.Nonempty ∨ E ≠ foldedUniv q` (at least one odd residue occurs in `W`). -/
theorem dyadic_horn_not_all_pure_even {K q : ℕ} (_hK : 1 ≤ K) (hq : q.Prime) (hq2 : 2 < q)
    {v : Fin K → ℕ} (hprim : IsPrimitive v) (hnd : ∀ i, ¬ q ∣ v i) :
    let W : Finset (ZMod (2 * q)) :=
      Finset.univ.image (fun i => (v i : ZMod (2 * q))) ∪
      Finset.univ.image (fun i => -(v i : ZMod (2 * q)))
    (hornMixedClasses q W).Nonempty ∨ hornPureEvenClasses q W ≠ foldedUniv q := by
  classical
  obtain ⟨hq3, hq_odd⟩ := prime_gt_two_ge_three_and_odd hq hq2
  have : NeZero (2 * q) := ⟨by omega⟩
  intro W
  have hW_neg : ∀ w ∈ W, -w ∈ W := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hex_odd : ∃ i : Fin K, ¬ 2 ∣ v i := by
    by_contra hall
    push Not at hall
    have := hprim 2 hall
    omega
  obtain ⟨i₀, hi₀⟩ := hex_odd
  set w₀ : ZMod (2 * q) := (v i₀ : ZMod (2 * q))
  have hw₀W : w₀ ∈ W := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
  have hw₀_odd : w₀.val % 2 = 1 := by
    dsimp only [w₀]
    rw [ZMod.val_natCast]
    have h2 : 2 ∣ 2 * q := ⟨q, rfl⟩
    rw [Nat.mod_mod_of_dvd _ h2]
    omega
  have hw₀_nd : ¬ (q : ℤ) ∣ (w₀.val : ℤ) := by
    intro hd
    have h1 : q ∣ w₀.val := Int.natCast_dvd_natCast.mp hd
    have h2 : w₀.val % q = (v i₀) % q := by
      dsimp only [w₀]; rw [ZMod.val_natCast]
      exact Nat.mod_mod_of_dvd (v i₀) ⟨2, mul_comm 2 q⟩
    have h3 : (v i₀) % q = 0 := by rw [← h2]; exact Nat.mod_eq_zero_of_dvd h1
    exact hnd i₀ (Nat.dvd_of_mod_eq_zero h3)
  set x₀ : ℕ := fold q (w₀.val : ℤ)
  have hx₀U : x₀ ∈ foldedUniv q := classOf_mem_foldedUniv hq3 hq_odd hw₀_nd
  have ho_mem : oddLift q x₀ ∈ W :=
    (oddLift_mem_iff hq3 hq_odd hW_neg hx₀U).mpr ⟨w₀, hw₀W, rfl, hw₀_odd⟩
  right
  intro hEq
  have hx₀E : x₀ ∈ hornPureEvenClasses q W := hEq ▸ hx₀U
  exact (Finset.mem_filter.mp hx₀E).2.2 ho_mem

/-! ## §2  Worked Trace at `K = 18, q = 37` (`q37_horn_traces`) -/

/-- A subset `E ⊆ foldedUniv 37` (`X_{37}`) is Horn-closed (`M = ∅`, `R = {1, 3}`) if
`(x ∈ E ∧ foldedMul 37 3 x ∈ E) → foldedMul 37 2 x ∈ E` for every `x ∈ foldedUniv 37`. -/
def isHornSubset37 (E : Finset ℕ) : Bool :=
  decide (E ⊆ foldedUniv 37) &&
  decide (∀ x ∈ foldedUniv 37, x ∈ E → foldedMul 37 3 x ∈ E → foldedMul 37 2 x ∈ E)

/-- A cyclic binary word `b : Fin d → Bool` avoids the forbidden Horn pattern `1***10`, meaning
`b t = true ∧ b ((t + 4) % d) = true → b ((t + 5) % d) = true` for all `t : Fin d`. -/
def isHornCyclicWord {d : ℕ} (hd : 0 < d) (b : Fin d → Bool) : Bool :=
  decide (∀ t : Fin d,
    b t = true → b ⟨(t.1 + 4) % d, Nat.mod_lt _ hd⟩ = true →
      b ⟨(t.1 + 5) % d, Nat.mod_lt _ hd⟩ = true)

/-- Reindexing map `z37 : Fin 18 → ℕ` sending `t ↦ [2^{11 * (t - 4)}] ∈ X_{37}` (§2.3). -/
def z37Map (t : Fin 18) : ℕ :=
  foldedMod 37 (2 ^ (11 * ((t.1 + 14) % 18)))

theorem z37Map_bijective_on_foldedUniv :
    (Finset.univ.image z37Map = foldedUniv 37) ∧
    Function.Injective z37Map ∧
    (∀ t : Fin 18, foldedMul 37 3 (z37Map t) = z37Map ⟨(t.1 + 4) % 18, by omega⟩) ∧
    (∀ t : Fin 18, foldedMul 37 2 (z37Map t) = z37Map ⟨(t.1 + 5) % 18, by omega⟩) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  exact of_decide_eq_true (by decide +kernel)

theorem pos18 : 0 < 18 := by decide

/-- Bijection between Horn-closed subsets `E ⊆ foldedUniv 37` and length-18 Horn-closed cyclic
binary words `b : Fin 18 → Bool` (`Nat.card` form, avoiding `2^18` powerset reduction). -/
theorem card_hornSubsets37_eq_words18 :
    Nat.card { E : Finset ℕ // E ⊆ foldedUniv 37 ∧ isHornSubset37 E = true } =
      Nat.card { b : Fin 18 → Bool // isHornCyclicWord pos18 b = true } := by
  obtain ⟨himg, hinj, hmul3, hmul2⟩ := z37Map_bijective_on_foldedUniv
  apply Nat.card_congr
  refine
    { toFun := fun E => ⟨fun t : Fin 18 => decide (z37Map t ∈ E.1), ?_⟩
      invFun := fun b =>
        ⟨(Finset.univ.filter (fun t : Fin 18 => b.1 t = true)).image z37Map, ?_⟩
      left_inv := fun E => ?_
      right_inv := fun b => ?_ }
  · have hhorn := E.2.2
    unfold isHornSubset37 at hhorn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhorn
    unfold isHornCyclicWord
    rw [decide_eq_true_eq]
    intro t ht0 ht4
    simp only [decide_eq_true_eq] at ht0 ht4 ⊢
    rw [← hmul3 t] at ht4
    rw [← hmul2 t]
    have hzU : z37Map t ∈ foldedUniv 37 := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    exact hhorn.2 (z37Map t) hzU ht0 ht4
  · set S : Finset ℕ := (Finset.univ.filter (fun t : Fin 18 => b.1 t = true)).image z37Map
    have hS_sub : S ⊆ foldedUniv 37 := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have hmem_z : ∀ t : Fin 18, z37Map t ∈ S ↔ b.1 t = true := by
      intro t
      constructor
      · intro hm
        obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hm
        have htt' := hinj heq
        subst htt'
        exact (Finset.mem_filter.mp ht').2
      · intro hbt
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hbt⟩, rfl⟩
    refine ⟨hS_sub, ?_⟩
    unfold isHornSubset37
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hS_sub, fun x hxU hx1 hx3 => ?_⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxU)
    rw [hmul3 t, hmem_z] at hx3
    rw [hmem_z] at hx1
    rw [hmul2 t, hmem_z]
    have hb_ok := b.2
    unfold isHornCyclicWord at hb_ok
    rw [decide_eq_true_eq] at hb_ok
    exact hb_ok t hx1 hx3
  · apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ E.2.1 hx)
      exact ⟨t, hx, rfl⟩
  · apply Subtype.ext
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨t', ht', heq⟩
      have htt' := hinj heq
      subst htt'; exact ht'
    · intro hbt
      exact ⟨t, hbt, rfl⟩

/-! ### 5-Bit `32 × 32` Transfer Matrix `T` and Exact Bijection with `d`-Periodic Words -/

/-- Valid single-bit transition from 5-bit state `s < 32` (`(b_{-5}, ..., b_{-1})`). -/
def validStep5 (s : Fin 32) (bit : Bool) : Bool :=
  !(bit == false && decide (s.1 % 2 = 1) && decide (s.1 / 16 = 1))

/-- Next 5-bit state after shifting right and inserting `bit` at bit 4 (`16`). -/
def nextState5 (s : Fin 32) (bit : Bool) : Fin 32 :=
  ⟨s.1 / 2 + (if bit then 16 else 0), by have := s.2; cases bit <;> simp <;> omega⟩

/-- Check whether `w : Fin n → Bool` is a valid walk from 5-bit state `s`. -/
def isValidWalk5 : (n : ℕ) → Fin 32 → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, s, w =>
    validStep5 s (w ⟨0, Nat.succ_pos n⟩) &&
    isValidWalk5 n (nextState5 s (w ⟨0, Nat.succ_pos n⟩)) (fun i => w i.succ)

/-- Terminal 5-bit state of walk `w : Fin n → Bool` starting from `s`. -/
def walkEnd5 : (n : ℕ) → Fin 32 → (Fin n → Bool) → Fin 32
  | 0, s, _ => s
  | n + 1, s, w => walkEnd5 n (nextState5 s (w ⟨0, Nat.succ_pos n⟩)) (fun i => w i.succ)

/-- Sparse `O(32)` step of the `32 × 32` transfer matrix `T` on `Fin 32 → ℕ`. -/
def stepVec32 (dp : Fin 32 → ℕ) (s' : Fin 32) : ℕ :=
  let b := decide (16 ≤ s'.1)
  let low := s'.1 % 16
  let s0 : Fin 32 := ⟨2 * low, by omega⟩
  let s1 : Fin 32 := ⟨2 * low + 1, by omega⟩
  (if validStep5 s0 b then dp s0 else 0) + (if validStep5 s1 b then dp s1 else 0)

/-- `List ℕ` step of length 32 for fast kernel reduction. -/
def stepList32 (v : List ℕ) : List ℕ :=
  (List.range 32).map fun s' =>
    let b := decide (16 ≤ s')
    let low := s' % 16
    let s0 := 2 * low
    let s1 := 2 * low + 1
    let ok0 := !(b == false && decide (s0 % 2 = 1) && decide (s0 / 16 = 1))
    let ok1 := !(b == false && decide (s1 % 2 = 1) && decide (s1 / 16 = 1))
    (if ok0 then v.getD s0 0 else 0) + (if ok1 then v.getD s1 0 else 0)

def iterStepList32 : ℕ → List ℕ → List ℕ
  | 0, v => v
  | n + 1, v => iterStepList32 n (stepList32 v)

/-- Power trace `tr(T^d)` of the `32 × 32` Horn transfer matrix `T`. -/
def hornTrace32 (d : ℕ) : ℕ :=
  ((List.range 32).map fun s₀ =>
    (iterStepList32 d ((List.range 32).map (fun s => if s == s₀ then 1 else 0))).getD s₀ 0).sum

private theorem list_range_map_sum (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, list_range_map_sum f m]

private theorem stepList32_getD (v : List ℕ) (s' : Fin 32) :
    (stepList32 v).getD s'.1 0 = stepVec32 (fun s : Fin 32 => v.getD s.1 0) s' := by
  unfold stepList32 stepVec32
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s'.2]
  rfl

private theorem iterStepList32_eq_iter (n : ℕ) (v : List ℕ) (s' : Fin 32) :
    (iterStepList32 n v).getD s'.1 0 =
      (stepVec32^[n] (fun s : Fin 32 => v.getD s.1 0)) s' := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterStepList32, ih (stepList32 v), Function.iterate_succ_apply]
    exact congrFun (congrArg (stepVec32^[n]) (funext fun s => stepList32_getD v s)) s'

private theorem stepVec32_eq_sum (dp : Fin 32 → ℕ) (s' : Fin 32) :
    stepVec32 dp s' =
      ∑ s : Fin 32, ∑ bit : Bool,
        if validStep5 s bit && decide (nextState5 s bit = s') then dp s else 0 := by
  unfold stepVec32
  set b0 : Bool := decide (16 ≤ s'.1)
  set low : ℕ := s'.1 % 16
  set s0 : Fin 32 := ⟨2 * low, by omega⟩
  set s1 : Fin 32 := ⟨2 * low + 1, by omega⟩
  have hterm : ∀ (s : Fin 32),
      (∑ bit : Bool, if validStep5 s bit && decide (nextState5 s bit = s') then dp s else 0) =
        if s = s0 then (if validStep5 s0 b0 then dp s0 else 0)
        else if s = s1 then (if validStep5 s1 b0 then dp s1 else 0)
        else 0 := by
    intro s
    have huniv_bool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [huniv_bool, Finset.sum_pair Bool.false_ne_true]
    have hns_iff : ∀ bit : Bool, nextState5 s bit = s' ↔ (bit = b0 ∧ (s = s0 ∨ s = s1)) := by
      intro bit
      unfold nextState5
      have hs_lt := s.2
      have hs'_lt := s'.2
      simp only [Fin.ext_iff, b0, low, s0, s1]
      cases bit <;> simp <;> omega
    by_cases hs0 : s = s0
    · subst hs0
      have hs01 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
      cases hb : b0 <;> simp [hns_iff, hb]
    · by_cases hs1 : s = s1
      · subst hs1
        cases hb : b0 <;> simp [hns_iff, hb, hs0]
      · simp [hns_iff, hs0, hs1]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hs01 : s0 ≠ s1 := by intro h; have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
  simp only [↓reduceIte]
  congr 1
  have hcongr : ∑ x ∈ Finset.univ.erase s0,
      (if x = s0 then if validStep5 s0 b0 = true then dp s0 else 0
       else if x = s1 then if validStep5 s1 b0 = true then dp s1 else 0 else 0) =
      ∑ x ∈ Finset.univ.erase s0,
        (if x = s1 then if validStep5 s1 b0 = true then dp s1 else 0 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ s0 := (Finset.mem_erase.mp hx).1
    simp [hne]
  have hs1_mem : s1 ∈ Finset.univ.erase s0 := Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ s1⟩
  rw [hcongr, Finset.sum_ite_eq']
  simp only [hs1_mem, ↓reduceIte]
  rfl

private theorem isValidWalk5_snoc :
    ∀ (n : ℕ) (s₀ : Fin 32) (w : Fin (n + 1) → Bool),
      isValidWalk5 (n + 1) s₀ w =
        (isValidWalk5 n s₀ (Fin.init w) &&
          validStep5 (walkEnd5 n s₀ (Fin.init w)) (w (Fin.last n)))
  | 0, s₀, w => by simp [isValidWalk5, walkEnd5, Fin.last]
  | n + 1, s₀, w => by
    conv_lhs => rw [isValidWalk5]
    conv_rhs => rw [isValidWalk5, walkEnd5]
    have h0 : (Fin.init w) ⟨0, Nat.succ_pos n⟩ = w ⟨0, Nat.succ_pos (n + 1)⟩ := rfl
    have hinit : (fun i : Fin n => (Fin.init w) i.succ) =
        Fin.init (fun i : Fin (n + 1) => w i.succ) := rfl
    rw [h0, hinit, isValidWalk5_snoc n (nextState5 s₀ (w ⟨0, Nat.succ_pos (n + 1)⟩))
      (fun i : Fin (n + 1) => w i.succ), Fin.succ_last, Bool.and_assoc]

private theorem walkEnd5_snoc :
    ∀ (n : ℕ) (s₀ : Fin 32) (w : Fin (n + 1) → Bool),
      walkEnd5 (n + 1) s₀ w =
        nextState5 (walkEnd5 n s₀ (Fin.init w)) (w (Fin.last n))
  | 0, _, _ => rfl
  | n + 1, s₀, w => by
    conv_lhs => rw [walkEnd5]
    conv_rhs => rw [walkEnd5]
    exact walkEnd5_snoc n (nextState5 s₀ (w ⟨0, Nat.succ_pos (n + 1)⟩))
      (fun i : Fin (n + 1) => w i.succ)

private theorem card_walks_eq_iter_stepVec32 (n : ℕ) (s₀ s' : Fin 32) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun w => isValidWalk5 n s₀ w && decide (walkEnd5 n s₀ w = s'))).card =
      (stepVec32^[n] (fun s => if s = s₀ then 1 else 0)) s' := by
  induction n generalizing s' with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    have hfilt : (Finset.univ : Finset (Fin 0 → Bool)).filter
        (fun w => isValidWalk5 0 s₀ w && decide (walkEnd5 0 s₀ w = s')) =
        (Finset.univ : Finset (Fin 0 → Bool)).filter (fun _ => s₀ = s') := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isValidWalk5, walkEnd5, Bool.true_and]
      exact decide_eq_true_iff
    rw [hfilt]
    by_cases h : s₀ = s'
    · subst h
      rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, pow_zero]
      simp
    · rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]
      simp [Ne.symm h]
  | succ n ih =>
    rw [Function.iterate_succ_apply', stepVec32_eq_sum]
    simp_rw [← ih]
    set RHS : Finset ((Fin n → Bool) × Bool) :=
      Finset.univ.biUnion fun s : Fin 32 =>
        Finset.univ.biUnion fun bit : Bool =>
          if validStep5 s bit && decide (nextState5 s bit = s') then
            ((Finset.univ.filter (fun u : Fin n → Bool =>
              isValidWalk5 n s₀ u && decide (walkEnd5 n s₀ u = s))).image (fun u => (u, bit)))
          else ∅
    have hRHS_card : RHS.card =
        ∑ s : Fin 32, ∑ bit : Bool,
          if validStep5 s bit && decide (nextState5 s bit = s') then
            (Finset.univ.filter (fun u : Fin n → Bool =>
              isValidWalk5 n s₀ u && decide (walkEnd5 n s₀ u = s))).card
          else 0 := by
      dsimp only [RHS]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun bit _ => ?_
          split_ifs
          · exact Finset.card_image_of_injective _ fun u₁ u₂ h => (Prod.mk.inj h).1
          · simp
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          split_ifs at hp₁ hp₂
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
            exact hne (Prod.mk.inj h2).2.symm
          · exact Finset.notMem_empty p hp₂
          · exact Finset.notMem_empty p hp₁
          · exact Finset.notMem_empty p hp₁
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨b₁, _, hp₁⟩ := Finset.mem_biUnion.mp hp₁
        obtain ⟨b₂, _, hp₂⟩ := Finset.mem_biUnion.mp hp₂
        split_ifs at hp₁ hp₂
        · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp hp₂
          rcases Prod.mk.inj heq with ⟨rfl, _⟩
          have e₁ : walkEnd5 n s₀ u₂ = s₁ := by
            have h := (Finset.mem_filter.mp hu₁).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.2
          have e₂ : walkEnd5 n s₀ u₂ = s₂ := by
            have h := (Finset.mem_filter.mp hu₂).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.2
          exact hne (e₁.symm.trans e₂)
        · exact Finset.notMem_empty p hp₂
        · exact Finset.notMem_empty p hp₁
        · exact Finset.notMem_empty p hp₁
    rw [← hRHS_card]
    apply Finset.card_bij (fun (w : Fin (n + 1) → Bool) _ => (Fin.init w, w (Fin.last n)))
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      rw [isValidWalk5_snoc, walkEnd5_snoc] at hw'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
      obtain ⟨⟨hvw, hstep⟩, hend⟩ := hw'
      dsimp only [RHS]
      refine Finset.mem_biUnion.mpr ⟨walkEnd5 n s₀ (Fin.init w), Finset.mem_univ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨w (Fin.last n), Finset.mem_univ _, ?_⟩
      have hcond : (validStep5 (walkEnd5 n s₀ (Fin.init w)) (w (Fin.last n)) &&
          decide (nextState5 (walkEnd5 n s₀ (Fin.init w)) (w (Fin.last n)) = s')) = true := by
        simp [hstep, hend]
      simp only [hcond, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨Fin.init w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hvw]⟩, rfl⟩
    · intro w₁ _ w₂ _ heq
      rcases Prod.mk.inj heq with ⟨hinit, hlast⟩
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun hinit j
    · intro ⟨u, bit⟩ hmem
      dsimp only [RHS] at hmem
      obtain ⟨s, _, hmem⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨bit', _, hmem⟩ := Finset.mem_biUnion.mp hmem
      split_ifs at hmem with hcond
      · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨hu_eq, hb_eq⟩ := Prod.mk.inj heq
        subst u'; subst bit'
        set w : Fin (n + 1) → Bool := Fin.snoc u bit
        have hinit_w : Fin.init w = u := by simp [w]
        have hlast_w : w (Fin.last n) = bit := by simp [w]
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, Prod.ext hinit_w hlast_w⟩
        rw [isValidWalk5_snoc, walkEnd5_snoc, hinit_w, hlast_w]
        have hu'' := (Finset.mem_filter.mp hu').2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'' hcond ⊢
        rw [hu''.2]
        exact ⟨⟨hu''.1, hcond.1⟩, hcond.2⟩
      · exact (Finset.notMem_empty _ hmem).elim

/-- Encode 5 booleans `(b0, b1, b2, b3, b4)` into `Fin 32`. -/
def pack5Bool (f : Fin 5 → Bool) : Fin 32 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) + (if f 4 then 16 else 0), by
    split_ifs <;> omega⟩

private theorem testBit_pack5Bool (f : Fin 5 → Bool) (j : Fin 5) :
    (pack5Bool f).1.testBit j.1 = f j := by
  revert f j
  decide +kernel

/-- Encode the 5-bit suffix `(b ((d - 5) % d), ..., b ((d - 1) % d))` of a `d`-periodic word. -/
def suffixState5 {d : ℕ} (hd : 0 < d) (b : Fin d → Bool) : Fin 32 :=
  pack5Bool fun j => b ⟨(j.1 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩

private theorem testBit_nextState5 (s : Fin 32) (bit : Bool) (j : Fin 5) :
    (nextState5 s bit).1.testBit j.1 = if j.1 = 4 then bit else s.1.testBit (j.1 + 1) := by
  revert s bit j
  decide +kernel

private theorem testBit_suffixState5 {d : ℕ} (hd : 0 < d) (b : Fin d → Bool)
    (j : ℕ) (hj : j < 5) :
    (suffixState5 hd b).1.testBit j = b ⟨(j + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ :=
  testBit_pack5Bool (fun i : Fin 5 => b ⟨(i.1 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩) ⟨j, hj⟩

private def walkSeq {n : ℕ} (s₀ : Fin 32) (w : Fin n → Bool) (k : ℕ) : Bool :=
  if _ : k < 5 then s₀.1.testBit k
  else if hn : k - 5 < n then w ⟨k - 5, hn⟩
  else false

private theorem walkEnd5_take_testBit :
    ∀ (m : ℕ) {n : ℕ} (hm : m ≤ n) (s₀ : Fin 32) (w : Fin n → Bool) (j : ℕ) (_hj : j < 5),
      (walkEnd5 m s₀ (fun i : Fin m => w ⟨i.1, lt_of_lt_of_le i.2 hm⟩)).1.testBit j =
        walkSeq s₀ w (m + j)
  | 0, _, _, s₀, w, j, hj => by
    simp [walkEnd5, walkSeq, hj]
  | m + 1, _, hm, s₀, w, j, hj => by
    rw [walkEnd5_snoc]
    have htn := testBit_nextState5
      (walkEnd5 m s₀ (Fin.init fun i : Fin (m + 1) => w ⟨i.1, lt_of_lt_of_le i.2 hm⟩))
      (w ⟨m, hm⟩) ⟨j, hj⟩
    dsimp only [Fin.last] at htn ⊢
    rw [htn]
    have hinit : Fin.init (fun i : Fin (m + 1) => w ⟨i.1, lt_of_lt_of_le i.2 hm⟩) =
        fun i : Fin m => w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ := rfl
    rw [hinit]
    by_cases hj4 : j = 4
    · subst hj4
      simp only [↓reduceIte, walkSeq]
      have h1 : ¬ (m + 1 + 4 < 5) := by omega
      have h2 : m + 1 + 4 - 5 = m := by omega
      simp only [h1, ↓reduceDIte, h2]
      split_ifs with hlt
      · rfl
      · omega
    · simp only [hj4, ↓reduceIte]
      rw [walkEnd5_take_testBit m (Nat.le_of_succ_le hm) s₀ w (j + 1) (by omega)]
      rw [show m + (j + 1) = m + 1 + j by omega]

private theorem testBit0_fin32 (st : Fin 32) : (st.1 % 2 = 1) ↔ st.1.testBit 0 = true := by
  revert st; decide +kernel

private theorem testBit4_fin32 (st : Fin 32) : (st.1 / 16 = 1) ↔ st.1.testBit 4 = true := by
  revert st; decide +kernel

private theorem isValidWalk5_iff_seq :
    ∀ (n : ℕ) (s₀ : Fin 32) (w : Fin n → Bool),
      isValidWalk5 n s₀ w = true ↔
        ∀ m < n, !(walkSeq s₀ w m && walkSeq s₀ w (m + 4) && !(walkSeq s₀ w (m + 5))) = true := by
  intro n
  induction n with
  | zero => simp [isValidWalk5]
  | succ n ih =>
    intro s₀ w
    rw [isValidWalk5_snoc, Bool.and_eq_true, ih]
    have hinit_seq : ∀ k < n + 5, walkSeq s₀ (Fin.init w) k = walkSeq s₀ w k := by
      intro k hk
      unfold walkSeq
      split_ifs <;> first | rfl | omega
    have hstep_n : validStep5 (walkEnd5 n s₀ (Fin.init w)) (w (Fin.last n)) =
        !(walkSeq s₀ w n && walkSeq s₀ w (n + 4) && !(walkSeq s₀ w (n + 5))) := by
      set st := walkEnd5 n s₀ (Fin.init w)
      have hb0 := testBit0_fin32 st
      have hb4 := testBit4_fin32 st
      have ht0_raw : st.1.testBit 0 = walkSeq s₀ (Fin.init w) n :=
        walkEnd5_take_testBit n le_rfl s₀ (Fin.init w) 0 (by omega)
      have ht4_raw : st.1.testBit 4 = walkSeq s₀ (Fin.init w) (n + 4) :=
        walkEnd5_take_testBit n le_rfl s₀ (Fin.init w) 4 (by omega)
      have ht0 : st.1.testBit 0 = walkSeq s₀ w n := ht0_raw.trans (hinit_seq n (by omega))
      have ht4 : st.1.testBit 4 = walkSeq s₀ w (n + 4) :=
        ht4_raw.trans (hinit_seq (n + 4) (by omega))
      have ht5 : walkSeq s₀ w (n + 5) = w (Fin.last n) := by
        unfold walkSeq
        have h1 : ¬ (n + 5 < 5) := by omega
        have h2 : n + 5 - 5 = n := by omega
        simp [h1, h2, Fin.last]
      unfold validStep5
      rw [← ht5]
      cases hbit : walkSeq s₀ w (n + 5) <;>
        cases hw0 : walkSeq s₀ w n <;>
        cases hw4 : walkSeq s₀ w (n + 4) <;>
        simp [hb0, hb4, ht0, ht4, hw0, hw4]
    rw [hstep_n]
    constructor
    · rintro ⟨hprev, hlast⟩ m hm
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
      · exact hlast
      · rw [← hinit_seq m (by omega), ← hinit_seq (m + 4) (by omega),
          ← hinit_seq (m + 5) (by omega)]
        exact hprev m hlt
    · intro hall
      refine ⟨fun m hlt => ?_, hall n (Nat.lt_succ_self n)⟩
      rw [hinit_seq m (by omega), hinit_seq (m + 4) (by omega), hinit_seq (m + 5) (by omega)]
      exact hall m (Nat.lt_succ_of_lt hlt)

private theorem walkSeq_suffixState5 {d : ℕ} (hd : 0 < d) (w : Fin d → Bool)
    (k : ℕ) (hk : k < d + 5) :
    walkSeq (suffixState5 hd w) w k = w ⟨(k + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ := by
  unfold walkSeq
  split_ifs with hk5 hkn
  · exact testBit_suffixState5 hd w k hk5
  · congr 1; apply Fin.ext; dsimp only
    have hadd : k + 5 * d - 5 = (k - 5) + d * 5 := by omega
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkn]
  · omega

private theorem walkEnd5_eq_self_iff_suffixState5 {d : ℕ} (hd : 0 < d)
    (s₀ : Fin 32) (w : Fin d → Bool) :
    walkEnd5 d s₀ w = s₀ ↔ s₀ = suffixState5 hd w := by
  constructor
  · intro hend
    have hper : ∀ j < 5, walkSeq s₀ w j = walkSeq s₀ w (d + j) := by
      intro j hj
      have ht : (walkEnd5 d s₀ w).1.testBit j = walkSeq s₀ w (d + j) :=
        walkEnd5_take_testBit d le_rfl s₀ w j hj
      rw [hend] at ht
      simpa [walkSeq, hj] using ht
    have hval : ∀ r ≤ d + 5, ∀ k < d + 5, d + 5 - k = r →
        walkSeq s₀ w k = w ⟨(k + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro _hr k hk _hkr
        by_cases hk5 : k < 5
        · rw [hper k hk5, ih (d + 5 - (d + k)) (by omega) (by omega) (d + k) (by omega) rfl]
          congr 1; apply Fin.ext; dsimp only
          have hadd : d + k + 5 * d - 5 = (k + 5 * d - 5) + d := by omega
          rw [hadd, Nat.add_mod_right]
        · unfold walkSeq
          have hk_lt : k - 5 < d := by omega
          simp only [hk5, ↓reduceDIte, hk_lt]
          congr 1; apply Fin.ext; dsimp only
          have hadd : k + 5 * d - 5 = (k - 5) + d * 5 := by omega
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_lt]
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj5 : j < 5
    · rw [testBit_suffixState5 hd w j hj5]
      have hs := hval (d + 5 - j) (by omega) j (by omega) rfl
      simpa [walkSeq, hj5] using hs
    · have h1 : s₀.1 < 2 ^ j :=
        lt_of_lt_of_le s₀.2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j))
      have h2 : (suffixState5 hd w).1 < 2 ^ j :=
        lt_of_lt_of_le (suffixState5 hd w).2
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j))
      rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
  · rintro rfl
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj5 : j < 5
    · have ht : (walkEnd5 d (suffixState5 hd w) w).1.testBit j =
          walkSeq (suffixState5 hd w) w (d + j) :=
        walkEnd5_take_testBit d le_rfl (suffixState5 hd w) w j hj5
      rw [ht, walkSeq_suffixState5 hd w (d + j) (by omega), testBit_suffixState5 hd w j hj5]
      congr 1; apply Fin.ext; dsimp only
      have hadd : d + j + 5 * d - 5 = (j + 5 * d - 5) + d := by omega
      rw [hadd, Nat.add_mod_right]
    · have h1 : (walkEnd5 d (suffixState5 hd w) w).1 < 2 ^ j :=
        lt_of_lt_of_le (walkEnd5 d (suffixState5 hd w) w).2
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j))
      have h2 : (suffixState5 hd w).1 < 2 ^ j :=
        lt_of_lt_of_le (suffixState5 hd w).2
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j))
      rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

/-- **Exact Trace Theorem (`card_periodicHornWords_eq_trace`).**
For every period `d ≥ 1`, `hornTrace32 d` equals the exact cardinality of `d`-periodic
Horn-closed cyclic binary words `{b : Fin d → Bool | isHornCyclicWord hd b = true}`. -/
theorem card_periodicHornWords_eq_trace {d : ℕ} (hd : 0 < d) :
    ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun b => isHornCyclicWord hd b = true)).card = hornTrace32 d := by
  have htrace_sum : hornTrace32 d =
      ∑ s₀ : Fin 32,
        ((Finset.univ : Finset (Fin d → Bool)).filter
          (fun w => isValidWalk5 d s₀ w && decide (walkEnd5 d s₀ w = s₀))).card := by
    unfold hornTrace32
    have hmap : ∀ s₀ : Fin 32,
        (iterStepList32 d ((List.range 32).map (fun s => if s == s₀.1 then 1 else 0))).getD s₀.1 0 =
          ((Finset.univ : Finset (Fin d → Bool)).filter
            (fun w => isValidWalk5 d s₀ w && decide (walkEnd5 d s₀ w = s₀))).card := by
      intro s₀
      rw [card_walks_eq_iter_stepVec32 d s₀ s₀, iterStepList32_eq_iter d _ s₀]
      refine congrFun (congrArg (stepVec32^[d]) (funext fun s => ?_)) s₀
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2]
      simp [Fin.ext_iff]
    rw [list_range_map_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s₀ _ => hmap s₀
  rw [htrace_sum]
  let CW_fn : Fin 32 → Finset (Fin 32 × (Fin d → Bool)) := fun s₀ =>
    ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun w => isValidWalk5 d s₀ w && decide (walkEnd5 d s₀ w = s₀))).image (fun w => (s₀, w))
  have hCW_card : (Finset.univ.biUnion CW_fn).card =
      ∑ s₀ : Fin 32,
        ((Finset.univ : Finset (Fin d → Bool)).filter
          (fun w => isValidWalk5 d s₀ w && decide (walkEnd5 d s₀ w = s₀))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s₀ _ => ?_
      exact Finset.card_image_of_injective _ fun w₁ w₂ h => (Prod.mk.inj h).2
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun, CW_fn]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hCW_card]
  apply Finset.card_bij (fun (b : Fin d → Bool) _ => (suffixState5 hd b, b))
  · intro b hb
    have hb_horn := (Finset.mem_filter.mp hb).2
    unfold isHornCyclicWord at hb_horn
    rw [decide_eq_true_eq] at hb_horn
    refine Finset.mem_biUnion.mpr ⟨suffixState5 hd b, Finset.mem_univ _, ?_⟩
    dsimp only [CW_fn]
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(isValidWalk5_iff_seq d _ b).mpr fun m hm => ?_,
      (walkEnd5_eq_self_iff_suffixState5 hd _ b).mpr rfl⟩
    rw [walkSeq_suffixState5 hd b m (by omega), walkSeq_suffixState5 hd b (m + 4) (by omega),
      walkSeq_suffixState5 hd b (m + 5) (by omega)]
    set t : Fin d := ⟨(m + 5 * d - 5) % d, Nat.mod_lt _ hd⟩
    have ht4 : (⟨(m + 4 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(t.1 + 4) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext
      dsimp only [t]
      have h1 : m + 4 + 5 * d - 5 = (m + 5 * d - 5) + 4 := by omega
      simp [h1, Nat.add_mod]
    have ht5 : (⟨(m + 5 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(t.1 + 5) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext
      dsimp only [t]
      have h1 : m + 5 + 5 * d - 5 = (m + 5 * d - 5) + 5 := by omega
      simp [h1, Nat.add_mod]
    rw [ht4, ht5]
    have himp := hb_horn t
    cases h0 : b t <;> cases h4 : b ⟨(t.1 + 4) % d, Nat.mod_lt _ hd⟩ <;>
      cases h5 : b ⟨(t.1 + 5) % d, Nat.mod_lt _ hd⟩ <;> simp_all
  · intro b₁ _ b₂ _ heq
    exact (Prod.mk.inj heq).2
  · intro ⟨s₀, b⟩ hmem
    obtain ⟨s₀', _, hmem⟩ := Finset.mem_biUnion.mp hmem
    dsimp only [CW_fn] at hmem
    obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hs_eq, hb_eq⟩ := Prod.mk.inj heq
    subst s₀'; subst b'
    have hb'_ok := (Finset.mem_filter.mp hb').2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'_ok
    have hs₀_eq : s₀ = suffixState5 hd b :=
      (walkEnd5_eq_self_iff_suffixState5 hd s₀ b).mp hb'_ok.2
    subst hs₀_eq
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
    unfold isHornCyclicWord
    rw [decide_eq_true_eq]
    intro t ht0 ht4
    have hwalk := (isValidWalk5_iff_seq d _ b).mp hb'_ok.1
    set m : ℕ := (t.1 + 5) % d
    have hm_lt : m < d := Nat.mod_lt _ hd
    have hstep := hwalk m hm_lt
    rw [walkSeq_suffixState5 hd b m (by omega), walkSeq_suffixState5 hd b (m + 4) (by omega),
      walkSeq_suffixState5 hd b (m + 5) (by omega)] at hstep
    have hm0 : (⟨(m + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ : Fin d) = t := by
      apply Fin.ext
      dsimp only [m]
      have hdiv := Nat.div_add_mod (t.1 + 5) d
      have hle5 : (t.1 + 5) / d ≤ 5 := by
        have : t.1 + 5 < 6 * d := by have := t.2; omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      have hrew : (t.1 + 5) % d + 5 * d - 5 = t.1 + d * (5 - (t.1 + 5) / d) := by
        have hmul : d * (5 - (t.1 + 5) / d) + d * ((t.1 + 5) / d) = 5 * d := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle5, mul_comm]
        omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
    have hm4 : (⟨(m + 4 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(t.1 + 4) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext; dsimp only
      have h1 : m + 4 + 5 * d - 5 = (m + 5 * d - 5) + 4 := by omega
      have h0_val : (m + 5 * d - 5) % d = t.1 := congrArg Fin.val hm0
      rw [h1, Nat.add_mod, h0_val]
      simp [Nat.add_mod]
    have hm5 : (⟨(m + 5 + 5 * d - 5) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(t.1 + 5) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext; dsimp only
      have h1 : m + 5 + 5 * d - 5 = (m + 5 * d - 5) + 5 := by omega
      have h0_val : (m + 5 * d - 5) % d = t.1 := congrArg Fin.val hm0
      rw [h1, Nat.add_mod, h0_val]
      simp [Nat.add_mod]
    rw [hm0, hm4, hm5] at hstep
    cases h5 : b ⟨(t.1 + 5) % d, Nat.mod_lt _ hd⟩ <;> simp_all

/-- Symbolic `Nat.card` form of `card_periodicHornWords_eq_trace` (valid for all `d > 0`). -/
theorem natCard_periodicHornWords_eq_trace {d : ℕ} (hd : 0 < d) :
    Nat.card { b : Fin d → Bool // isHornCyclicWord hd b = true } = hornTrace32 d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_periodicHornWords_eq_trace hd

/-- Symbolic `Nat.card` count of non-all-false `d`-periodic Horn-closed words (`hornTrace32 d - 1`). -/
theorem natCard_nonAllFalseHornWords_eq_trace {d : ℕ} (hd : 0 < d) :
    Nat.card { b : Fin d → Bool // isHornCyclicWord hd b = true ∧ ∃ t, b t = true } =
      hornTrace32 d - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let AllW := (Finset.univ : Finset (Fin d → Bool)).filter (fun b => isHornCyclicWord hd b = true)
  let w0 : Fin d → Bool := fun _ => false
  have hw0 : w0 ∈ AllW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w0, ?_⟩
    simp [w0, isHornCyclicWord]
  have heq : (Finset.univ : Finset (Fin d → Bool)).filter
      (fun b => isHornCyclicWord hd b = true ∧ ∃ t, b t = true) = AllW.erase w0 := by
    ext b
    simp only [AllW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hb, t, ht⟩
      exact ⟨fun h => by rw [h] at ht; simp [w0] at ht, hb⟩
    · rintro ⟨hne, hb⟩
      refine ⟨hb, ?_⟩
      by_contra hall; push Not at hall
      apply hne; funext t; cases hbt : b t <;> simp_all [w0]
  have hAll_card : AllW.card = hornTrace32 d := by
    rw [← natCard_periodicHornWords_eq_trace hd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [heq, Finset.card_erase_of_mem hw0, hAll_card]

/-- Symbolic `Nat.card` count of non-constant `d`-periodic Horn-closed words (`hornTrace32 d - 2`). -/
theorem natCard_nonConstantHornWords_eq_trace {d : ℕ} (hd : 0 < d) :
    Nat.card { b : Fin d → Bool //
      isHornCyclicWord hd b = true ∧ (∃ t, b t = true) ∧ (∃ t, b t = false) } =
      hornTrace32 d - 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let AllW := (Finset.univ : Finset (Fin d → Bool)).filter (fun b => isHornCyclicWord hd b = true)
  let w0 : Fin d → Bool := fun _ => false
  let w1 : Fin d → Bool := fun _ => true
  have hw0 : w0 ∈ AllW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w0, ?_⟩
    simp [w0, isHornCyclicWord]
  have hw1 : w1 ∈ AllW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w1, ?_⟩
    simp [w1, isHornCyclicWord]
  have hw01_ne : w0 ≠ w1 := by
    intro h; have := congrFun h ⟨0, hd⟩; simp [w0, w1] at this
  have heq : (Finset.univ : Finset (Fin d → Bool)).filter
      (fun b => isHornCyclicWord hd b = true ∧ (∃ t, b t = true) ∧ (∃ t, b t = false)) =
      (AllW.erase w0).erase w1 := by
    ext b
    simp only [AllW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hb, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
      exact ⟨fun h => by rw [h] at ht₂; simp [w1] at ht₂,
             fun h => by rw [h] at ht₁; simp [w0] at ht₁, hb⟩
    · rintro ⟨hne1, hne0, hb⟩
      refine ⟨hb, ?_, ?_⟩
      · by_contra hall; push Not at hall
        apply hne0; funext t; cases hbt : b t <;> simp_all [w0]
      · by_contra hall; push Not at hall
        apply hne1; funext t; cases hbt : b t <;> simp_all [w1]
  have hAll_card : AllW.card = hornTrace32 d := by
    rw [← natCard_periodicHornWords_eq_trace hd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw01_ne.symm, hw1⟩),
    Finset.card_erase_of_mem hw0, hAll_card]
  exact Nat.sub_sub (hornTrace32 d) 1 1

/-! ### Burnside Orbit Count over `ZMod 18` for Primitive Cyclic Horn Words -/

/-- Cyclic rotation of a length-18 binary word by `k : ZMod 18`. -/
def rotWord18 (k : ZMod 18) (b : Fin 18 → Bool) : Fin 18 → Bool :=
  fun t => b ⟨(t.1 + k.val) % 18, by omega⟩

theorem isHornCyclicWord18_rot (k : ZMod 18) (b : Fin 18 → Bool) :
    isHornCyclicWord pos18 (rotWord18 k b) = isHornCyclicWord pos18 b := by
  apply Bool.eq_iff_iff.mpr
  unfold isHornCyclicWord rotWord18
  simp only [decide_eq_true_eq]
  have hk_lt : k.val < 18 := k.val_lt
  constructor
  · intro h t ht0 ht4
    have ht_lt : t.1 < 18 := t.2
    set t' : Fin 18 := ⟨(t.1 + 18 - k.val) % 18, by omega⟩
    have ht'0_idx : (⟨(t'.1 + k.val) % 18, Nat.mod_lt _ pos18⟩ : Fin 18) = t := by
      apply Fin.ext; dsimp only [t']; omega
    have ht'4_idx : (⟨((t'.1 + 4) % 18 + k.val) % 18, Nat.mod_lt _ pos18⟩ : Fin 18) =
        ⟨(t.1 + 4) % 18, Nat.mod_lt _ pos18⟩ := by
      apply Fin.ext; dsimp only [t']; omega
    have ht'5_idx : (⟨((t'.1 + 5) % 18 + k.val) % 18, Nat.mod_lt _ pos18⟩ : Fin 18) =
        ⟨(t.1 + 5) % 18, Nat.mod_lt _ pos18⟩ := by
      apply Fin.ext; dsimp only [t']; omega
    have hstep := h t'
    rw [ht'0_idx, ht'4_idx, ht'5_idx] at hstep
    exact hstep ht0 ht4
  · intro h t ht0 ht4
    have ht_lt : t.1 < 18 := t.2
    have hstep := h ⟨(t.1 + k.val) % 18, Nat.mod_lt _ pos18⟩
    have h4_idx : (⟨((t.1 + k.val) % 18 + 4) % 18, Nat.mod_lt _ pos18⟩ : Fin 18) =
        ⟨((t.1 + 4) % 18 + k.val) % 18, Nat.mod_lt _ pos18⟩ := by
      apply Fin.ext; dsimp only; omega
    have h5_idx : (⟨((t.1 + k.val) % 18 + 5) % 18, Nat.mod_lt _ pos18⟩ : Fin 18) =
        ⟨((t.1 + 5) % 18 + k.val) % 18, Nat.mod_lt _ pos18⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [h4_idx, h5_idx] at hstep
    exact hstep ht0 ht4

/-- Non-constant Horn-closed cyclic binary words of length 18 (`16,155` words in `905` orbits). -/
structure PrimHornWord18 where
  word : Fin 18 → Bool
  isHorn : isHornCyclicWord pos18 word = true
  hasTrue : ∃ t, word t = true
  hasFalse : ∃ t, word t = false

theorem PrimHornWord18.ext_word {x y : PrimHornWord18} (h : x.word = y.word) : x = y := by
  cases x; cases y; congr

instance : Finite PrimHornWord18 :=
  Finite.of_injective PrimHornWord18.word fun _ _ h => PrimHornWord18.ext_word h

instance : MulAction (Multiplicative (ZMod 18)) PrimHornWord18 where
  smul g x :=
    { word := rotWord18 (Multiplicative.toAdd g) x.word
      isHorn := (isHornCyclicWord18_rot (Multiplicative.toAdd g) x.word).trans x.isHorn
      hasTrue := by
        obtain ⟨t₁, ht₁⟩ := x.hasTrue
        set k := Multiplicative.toAdd g
        have hk_lt : k.val < 18 := k.val_lt
        refine ⟨⟨(t₁.1 + 18 - k.val) % 18, by omega⟩, ?_⟩
        unfold rotWord18
        have hidx : (⟨((t₁.1 + 18 - k.val) % 18 + k.val) % 18, by omega⟩ : Fin 18) = t₁ := by
          apply Fin.ext; dsimp only; have := t₁.2; omega
        rw [hidx]; exact ht₁
      hasFalse := by
        obtain ⟨t₂, ht₂⟩ := x.hasFalse
        set k := Multiplicative.toAdd g
        have hk_lt : k.val < 18 := k.val_lt
        refine ⟨⟨(t₂.1 + 18 - k.val) % 18, by omega⟩, ?_⟩
        unfold rotWord18
        have hidx : (⟨((t₂.1 + 18 - k.val) % 18 + k.val) % 18, by omega⟩ : Fin 18) = t₂ := by
          apply Fin.ext; dsimp only; have := t₂.2; omega
        rw [hidx]; exact ht₂ }
  one_smul x := by
    apply PrimHornWord18.ext_word
    funext t
    change rotWord18 (Multiplicative.toAdd (1 : Multiplicative (ZMod 18))) x.word t = x.word t
    unfold rotWord18
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod 18))).val = 0 := rfl
    congr 1; apply Fin.ext; dsimp only
    rw [h0, Nat.add_zero, Nat.mod_eq_of_lt t.2]
  mul_smul g₁ g₂ x := by
    apply PrimHornWord18.ext_word
    funext t
    change rotWord18 (Multiplicative.toAdd (g₁ * g₂)) x.word t =
      rotWord18 (Multiplicative.toAdd g₁) (rotWord18 (Multiplicative.toAdd g₂) x.word) t
    unfold rotWord18
    congr 1; apply Fin.ext; dsimp only
    have hval : (Multiplicative.toAdd (g₁ * g₂)).val =
        ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % 18 := by
      change (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val = _
      exact ZMod.val_add _ _
    have ht := t.2
    have h1 := (Multiplicative.toAdd g₁).val_lt
    have h2 := (Multiplicative.toAdd g₂).val_lt
    rw [hval]; omega

private theorem fixed_rotWord18_iff_gcd (k : ZMod 18) (b : Fin 18 → Bool) :
    rotWord18 k b = b ↔
      ∀ t : Fin 18, b t = b ⟨t.1 % Nat.gcd 18 k.val,
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ pos18))
          (Nat.le_of_dvd pos18 (Nat.gcd_dvd_left 18 k.val))⟩ := by
  let d := Nat.gcd 18 k.val
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ pos18
  have hd18 : d ∣ 18 := Nat.gcd_dvd_left 18 k.val
  have hdk : d ∣ k.val := Nat.gcd_dvd_right 18 k.val
  constructor
  · intro hrot
    have hstep : ∀ (m : ℕ) (n : ℕ), b ⟨(n + m * k.val) % 18, by omega⟩ = b ⟨n % 18, by omega⟩ := by
      intro m
      induction m with
      | zero => intro n; simp
      | succ m ih =>
        intro n
        have hr := congrFun hrot ⟨(n + m * k.val) % 18, by omega⟩
        unfold rotWord18 at hr
        have hidx : (⟨((n + m * k.val) % 18 + k.val) % 18, by omega⟩ : Fin 18) =
            ⟨(n + (m + 1) * k.val) % 18, by omega⟩ := by
          apply Fin.ext; dsimp only
          rw [Nat.succ_mul, ← Nat.add_assoc]
          simp [Nat.add_mod]
        rw [hidx] at hr
        exact hr.trans (ih n)
    have hex_c : ∃ c : ℕ, (c * k.val) % 18 = d % 18 := by
      have hbez := Nat.gcd_eq_gcd_ab 18 k.val
      change (d : ℤ) = 18 * Nat.gcdA 18 k.val + (k.val : ℤ) * Nat.gcdB 18 k.val at hbez
      set B : ℤ := Nat.gcdB 18 k.val % 18
      have hB0 : 0 ≤ B := Int.emod_nonneg _ (by omega)
      refine ⟨B.toNat, ?_⟩
      have hBZ : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB0
      have hmZ : ((B.toNat * k.val : ℕ) : ℤ) % 18 = (d : ℤ) % 18 := by
        push_cast
        rw [hBZ, mul_comm B (k.val : ℤ), Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h2 : (k.val : ℤ) * Nat.gcdB 18 k.val = (d : ℤ) + 18 * (-Nat.gcdA 18 k.val) := by linarith
        rw [h2, Int.add_mul_emod_self_left]
      exact_mod_cast hmZ
    obtain ⟨c, hc⟩ := hex_c
    have hper_d : ∀ q_div r : ℕ, b ⟨(r + q_div * d) % 18, by omega⟩ = b ⟨r % 18, by omega⟩ := by
      intro q_div r
      have h1 := hstep (q_div * c) r
      have hidx : (⟨(r + q_div * c * k.val) % 18, by omega⟩ : Fin 18) =
          ⟨(r + q_div * d) % 18, by omega⟩ := by
        apply Fin.ext; dsimp only
        have hck : (q_div * c * k.val) % 18 = (q_div * d) % 18 := by
          rw [Nat.mul_assoc, Nat.mul_mod, hc, ← Nat.mul_mod]
        rw [Nat.add_mod, hck, ← Nat.add_mod]
      rwa [hidx] at h1
    intro t
    have hdiv := Nat.div_add_mod t.1 d
    have ht_eq : t = ⟨(t.1 % d + (t.1 / d) * d) % 18, by omega⟩ := by
      apply Fin.ext; dsimp only
      have hsum : t.1 % d + (t.1 / d) * d = t.1 := by rw [mul_comm]; omega
      rw [hsum, Nat.mod_eq_of_lt t.2]
    conv_lhs => rw [ht_eq]
    rw [hper_d (t.1 / d) (t.1 % d)]
    congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hd_pos) (Nat.le_of_dvd pos18 hd18))
  · intro hall
    funext t
    unfold rotWord18
    rw [hall ⟨(t.1 + k.val) % 18, by omega⟩, hall t]
    congr 1; apply Fin.ext; dsimp only
    change ((t.1 + k.val) % 18) % d = t.1 % d
    rw [Nat.mod_mod_of_dvd _ hd18]
    rcases hdk with ⟨m, hm⟩
    calc (t.1 + k.val) % d = (t.1 + m * d) % d := by rw [hm, mul_comm]
      _ = t.1 % d := Nat.add_mul_mod_self_right _ _ _

private theorem natCard_fixedBy_primHornWord18 (g : Multiplicative (ZMod 18)) :
    Nat.card (MulAction.fixedBy PrimHornWord18 g) =
      hornTrace32 (Nat.gcd 18 (Multiplicative.toAdd g).val) - 2 := by
  set k := Multiplicative.toAdd g
  let d := Nat.gcd 18 k.val
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ pos18
  have hd18 : d ∣ 18 := Nat.gcd_dvd_left 18 k.val
  have hd_le : d ≤ 18 := Nat.le_of_dvd pos18 hd18
  rw [← natCard_nonConstantHornWords_eq_trace hd_pos]
  apply Nat.card_congr
  refine
    { toFun := fun x =>
        ⟨fun i : Fin d => x.1.word ⟨i.1, lt_of_lt_of_le i.2 hd_le⟩, ?_⟩
      invFun := fun u =>
        ⟨{ word := fun t => u.1 ⟨t.1 % d, Nat.mod_lt _ hd_pos⟩
           isHorn := ?_
           hasTrue := ?_
           hasFalse := ?_ }, ?_⟩
      left_inv := fun x => ?_
      right_inv := fun u => ?_ }
  · have hfix : rotWord18 k x.1.word = x.1.word := congrArg PrimHornWord18.word x.2
    have hper := (fixed_rotWord18_iff_gcd k x.1.word).mp hfix
    refine ⟨?_, ?_, ?_⟩
    · unfold isHornCyclicWord
      rw [decide_eq_true_eq]
      intro i hi0 hi4
      dsimp only at hi0 hi4 ⊢
      have hb_horn := x.1.isHorn
      unfold isHornCyclicWord at hb_horn
      rw [decide_eq_true_eq] at hb_horn
      set t : Fin 18 := ⟨i.1, lt_of_lt_of_le i.2 hd_le⟩
      have h4 : x.1.word ⟨(t.1 + 4) % 18, by omega⟩ =
          x.1.word ⟨(i.1 + 4) % d, lt_of_lt_of_le (Nat.mod_lt _ hd_pos) hd_le⟩ := by
        rw [hper ⟨(t.1 + 4) % 18, by omega⟩]
        congr 1; apply Fin.ext; dsimp only
        exact Nat.mod_mod_of_dvd (i.1 + 4) hd18
      have h5 : x.1.word ⟨(t.1 + 5) % 18, by omega⟩ =
          x.1.word ⟨(i.1 + 5) % d, lt_of_lt_of_le (Nat.mod_lt _ hd_pos) hd_le⟩ := by
        rw [hper ⟨(t.1 + 5) % 18, by omega⟩]
        congr 1; apply Fin.ext; dsimp only
        exact Nat.mod_mod_of_dvd (i.1 + 5) hd18
      rw [← h5]
      exact hb_horn t hi0 (h4.trans hi4)
    · obtain ⟨t₁, ht₁⟩ := x.1.hasTrue
      refine ⟨⟨t₁.1 % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
      dsimp only
      rw [← hper t₁]; exact ht₁
    · obtain ⟨t₂, ht₂⟩ := x.1.hasFalse
      refine ⟨⟨t₂.1 % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
      dsimp only
      rw [← hper t₂]; exact ht₂
  · unfold isHornCyclicWord
    rw [decide_eq_true_eq]
    intro t ht0 ht4
    dsimp only at ht0 ht4 ⊢
    have hu_horn := u.2.1
    unfold isHornCyclicWord at hu_horn
    rw [decide_eq_true_eq] at hu_horn
    set i : Fin d := ⟨t.1 % d, Nat.mod_lt _ hd_pos⟩
    have h4 : u.1 ⟨((t.1 + 4) % 18) % d, Nat.mod_lt _ hd_pos⟩ =
        u.1 ⟨(i.1 + 4) % d, Nat.mod_lt _ hd_pos⟩ := by
      refine congrArg u.1 (Fin.ext ?_)
      dsimp only [i]
      rw [Nat.mod_mod_of_dvd _ hd18]; simp [Nat.add_mod]
    have h5 : u.1 ⟨((t.1 + 5) % 18) % d, Nat.mod_lt _ hd_pos⟩ =
        u.1 ⟨(i.1 + 5) % d, Nat.mod_lt _ hd_pos⟩ := by
      refine congrArg u.1 (Fin.ext ?_)
      dsimp only [i]
      rw [Nat.mod_mod_of_dvd _ hd18]; simp [Nat.add_mod]
    rw [h5]
    exact hu_horn i ht0 (h4 ▸ ht4)
  · obtain ⟨i₁, hi₁⟩ := u.2.2.1
    refine ⟨⟨i₁.1, lt_of_lt_of_le i₁.2 hd_le⟩, ?_⟩
    dsimp only
    have hidx : (⟨i₁.1 % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = i₁ := by
      apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt i₁.2
    rw [hidx]; exact hi₁
  · obtain ⟨i₂, hi₂⟩ := u.2.2.2
    refine ⟨⟨i₂.1, lt_of_lt_of_le i₂.2 hd_le⟩, ?_⟩
    dsimp only
    have hidx : (⟨i₂.1 % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = i₂ := by
      apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt i₂.2
    rw [hidx]; exact hi₂
  · change g • _ = _
    apply PrimHornWord18.ext_word
    exact (fixed_rotWord18_iff_gcd k (fun t => u.1 ⟨t.1 % d, Nat.mod_lt _ hd_pos⟩)).mpr fun t => by
      dsimp only
      refine congrArg u.1 (Fin.ext ?_)
      dsimp only
      exact (Nat.mod_mod _ _).symm
  · apply Subtype.ext
    apply PrimHornWord18.ext_word
    funext t
    have hfix : rotWord18 k x.1.word = x.1.word := congrArg PrimHornWord18.word x.2
    exact ((fixed_rotWord18_iff_gcd k x.1.word).mp hfix t).symm
  · apply Subtype.ext
    funext i
    dsimp only
    refine congrArg u.1 (Fin.ext ?_)
    dsimp only
    exact Nat.mod_eq_of_lt i.2

private theorem q37_trace_tuple_eq :
    (hornTrace32 1, hornTrace32 2, hornTrace32 3,
     hornTrace32 6, hornTrace32 9, hornTrace32 18) = (2, 2, 5, 29, 77, 16157) := by
  decide +kernel

private theorem q37_burnside_sum_eq :
    (Finset.range 18).sum (fun n => hornTrace32 (Nat.gcd 18 n) - 2) = 905 * 18 := by
  decide +kernel

/-- **Kernel Verification at `K = 18, q = 37` (`q37_horn_traces`).**
Verifies via `decide +kernel` and the exact transfer-matrix / Burnside theorems above that:
1. `(tr T^1, tr T^2, tr T^3, tr T^6, tr T^9, tr T^18) = (2, 2, 5, 29, 77, 16157)`,
2. non-all-odd Horn-closed cyclic binary words of length 18 number `16156`,
3. non-empty Horn-closed subsets `E ⊆ foldedUniv 37` (`X_{37}`) number `16156`, and
4. primitive cyclic orbits under `ZMod 18` rotation number `905`. -/
theorem q37_horn_traces :
    (hornTrace32 1, hornTrace32 2, hornTrace32 3,
     hornTrace32 6, hornTrace32 9, hornTrace32 18) = (2, 2, 5, 29, 77, 16157) ∧
    Nat.card { b : Fin 18 → Bool // isHornCyclicWord pos18 b = true ∧ ∃ t, b t = true } = 16156 ∧
    Nat.card { E : Finset ℕ // E ⊆ foldedUniv 37 ∧ isHornSubset37 E = true ∧ E.Nonempty } = 16156 ∧
    Nat.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod 18)) PrimHornWord18)) = 905 := by
  classical
  have htraces := q37_trace_tuple_eq
  have ht18 : hornTrace32 18 = 16157 := by
    have := htraces; simp only [Prod.mk.injEq] at this; exact this.2.2.2.2.2
  have hwords18 :
      Nat.card { b : Fin 18 → Bool // isHornCyclicWord pos18 b = true ∧ ∃ t, b t = true } =
        16156 := by
    rw [natCard_nonAllFalseHornWords_eq_trace pos18, ht18]
  have hsubs37 :
      Nat.card { E : Finset ℕ // E ⊆ foldedUniv 37 ∧ isHornSubset37 E = true ∧ E.Nonempty } =
        16156 := by
    rw [← hwords18]
    obtain ⟨himg, hinj, hmul3, hmul2⟩ := z37Map_bijective_on_foldedUniv
    apply Nat.card_congr
    refine
      { toFun := fun E => ⟨fun t : Fin 18 => decide (z37Map t ∈ E.1), ?_⟩
        invFun := fun b =>
          ⟨(Finset.univ.filter (fun t : Fin 18 => b.1 t = true)).image z37Map, ?_⟩
        left_inv := fun E => ?_
        right_inv := fun b => ?_ }
    · rcases E with ⟨S, hSub, hHorn, x₀, hx₀⟩
      unfold isHornSubset37 at hHorn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHorn
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hSub hx₀)
      refine ⟨?_, ⟨t₀, decide_eq_true hx₀⟩⟩
      unfold isHornCyclicWord
      rw [decide_eq_true_eq]
      intro t ht0 ht4
      simp only [decide_eq_true_eq] at ht0 ht4 ⊢
      rw [← hmul3 t] at ht4
      rw [← hmul2 t]
      have hzU : z37Map t ∈ foldedUniv 37 := by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      exact hHorn.2 (z37Map t) hzU ht0 ht4
    · rcases b with ⟨w, hHorn, t₀, ht₀⟩
      set S : Finset ℕ := (Finset.univ.filter (fun t : Fin 18 => w t = true)).image z37Map
      have hS_sub : S ⊆ foldedUniv 37 := by
        intro x hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      have hmem_z : ∀ t : Fin 18, z37Map t ∈ S ↔ w t = true := by
        intro t
        constructor
        · intro hm
          obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hm
          have htt' := hinj heq
          subst htt'; exact (Finset.mem_filter.mp ht').2
        · intro hbt
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hbt⟩, rfl⟩
      refine ⟨hS_sub, ?_, ⟨z37Map t₀, (hmem_z t₀).mpr ht₀⟩⟩
      unfold isHornSubset37
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hS_sub, fun x hxU hx1 hx3 => ?_⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxU)
      rw [hmul3 t, hmem_z] at hx3
      rw [hmem_z] at hx1
      rw [hmul2 t, hmem_z]
      unfold isHornCyclicWord at hHorn
      rw [decide_eq_true_eq] at hHorn
      exact hHorn t hx1 hx3
    · apply Subtype.ext; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ E.2.1 hx)
        exact ⟨t, hx, rfl⟩
    · apply Subtype.ext; funext t
      apply Bool.eq_iff_iff.mpr
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', heq⟩
        have htt' := hinj heq
        subst htt'; exact ht'
      · intro hbt; exact ⟨t, hbt, rfl⟩
  have horbits :
      Nat.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod 18)) PrimHornWord18)) = 905 := by
    let _ : Fintype PrimHornWord18 := Fintype.ofFinite PrimHornWord18
    rw [Nat.card_eq_fintype_card]
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Multiplicative (ZMod 18)) PrimHornWord18
    have hcard_grp : Fintype.card (Multiplicative (ZMod 18)) = 18 := by
      rw [Fintype.card_multiplicative, ZMod.card]
    rw [hcard_grp] at hburn
    have hfix_eq : ∀ g : Multiplicative (ZMod 18),
        Fintype.card (MulAction.fixedBy PrimHornWord18 g) =
          hornTrace32 (Nat.gcd 18 (Multiplicative.toAdd g).val) - 2 := by
      intro g
      rw [← Nat.card_eq_fintype_card]
      exact natCard_fixedBy_primHornWord18 g
    simp_rw [hfix_eq] at hburn
    have hsum_val :
        (∑ g : Multiplicative (ZMod 18),
          (hornTrace32 (Nat.gcd 18 (Multiplicative.toAdd g).val) - 2)) = 905 * 18 := by
      have heq_zmod :
          (∑ g : Multiplicative (ZMod 18),
            (hornTrace32 (Nat.gcd 18 (Multiplicative.toAdd g).val) - 2)) =
          ∑ k : Fin 18, (hornTrace32 (Nat.gcd 18 k.1) - 2) :=
        Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl
      rw [heq_zmod]
      exact (Fin.sum_univ_eq_sum_range
        (fun n => hornTrace32 (Nat.gcd 18 n) - 2) 18).trans q37_burnside_sum_eq
    rw [hsum_val] at hburn
    omega
  exact ⟨htraces, hwords18, hsubs37, horbits⟩

end LonelyRunner
