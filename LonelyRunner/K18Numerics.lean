module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.GlueNumerics
public import LonelyRunner.ForcedDivisors
public import LonelyRunner.UpTo15.TightPrime
public import LonelyRunner.ProductionNumerics

@[expose] public section

/-!
# Unconditional Inputs and Exact Logarithmic Certificates for `K = 18` (19 Runners)

Formalizes the unconditional divisor, tight-orbit, and logarithmic-capacity inputs of Theorem 1.1
(`thm:k18_reduction`) and Table 1 (`tab:k18_bounds`):

1. **Elementary forced divisor (`D18 = 232792560 = lcm(2..19)`):**
   * `lcm_Icc_2_19 : (Finset.Icc 2 19).lcm id = D18`
   * `forced_lcm_dvd_prod_18`: unconditionally (without `HypH 18` or `IsPrimitive`),
     `D18 ∣ ∏ i, v i` for every counterexample `v : Fin 18 → ℕ`.

2. **Unconditional prime-modulus tight-orbit lifting (`K + 1 = 19` prime):**
   * `tight_18_325 : Tight 18 325` (`18^2 + 1 = 325`),
   * `tight_18_of_ge : 325 ≤ Q0 → Tight 18 Q0`,
   * `tight_18_343 : Tight 18 343` (`18 * 19 + 1 = 343`, streamed-census threshold).

3. **Candidate prime-gate lists and exact kernel-checked logarithmic bounds:**
   * `P18_I_L5` (target 102-prime set `Q_18 = {31,37,53,71,73} ∪ ([127,733] \ {139,229,233})`):
     `numeric18_I_L5` proves `609.3 < log D18 + ∑_{q ∈ Q_18} log q` (`≈ 615.293767`).
   * `P18_I_L4b` (100-prime list `{37} ∪ ([127,733] \ {139})`):
     `numeric18_I_L4b` proves `609.3 < log D18 + ∑ log q` (`≈ 610.221109`).
   * `P18_II_L1` (101-prime list `{31,37,53,71,73} ∪ ([127,709] \ {139})`):
     `numeric18_II_L1` proves `606.3 < log D18 + ∑ log q` (`≈ 606.414594`).

All logarithmic inequalities reduce to exact natural-number power comparisons checked in the
Lean 4 kernel via `log_bound_of_cert_sub` and `decide +kernel` (zero `sorry`, zero `axiom`,
zero `native_decide`).
-/

namespace LonelyRunner

/-! ## §1  Elementary Forced Divisor `D18 = lcm(2..19) = 232792560` -/

/-- `D18 = lcm(2, 3, ..., 19) = 2^4 · 3^2 · 5 · 7 · 11 · 13 · 17 · 19 = 232792560`. -/
def D18 : ℕ := 232792560

theorem D18_eq : D18 = 2 ^ 4 * 3 ^ 2 * 5 * 7 * 11 * 13 * 17 * 19 := by
  norm_num [D18]

theorem lcm_Icc_2_19 : (Finset.Icc 2 19).lcm id = D18 := by
  decide

/-- **Lemma 2.1 (`forced_lcm_dvd_prod_18`).**
Every counterexample `v : Fin 18 → ℕ` to `LRC 18` satisfies `D18 ∣ ∏ i, v i`, without assuming
`HypH 18` or `IsPrimitive v`. -/
theorem forced_lcm_dvd_prod_18 {v : Fin 18 → ℕ} (hv : IsCounterexample v) :
    D18 ∣ ∏ i, v i := by
  simpa [lcm_Icc_2_19] using lcm_dvd_prod_of_counterexample hv

/-! ## §2  Unconditional Prime-Modulus Tight-Orbit Lifting (`K = 18`, `K + 1 = 19` Prime) -/

/-- **Proposition 2.2 (`tight_18_325`).**
Unconditional polynomial tight-orbit theorem over `𝔽_19` at the base threshold `18^2 + 1 = 325`. -/
theorem tight_18_325 : Tight 18 325 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- Monotonicity wrapper: `Tight 18 Q0` holds unconditionally for every `Q0 ≥ 325`. -/
theorem tight_18_of_ge {Q0 : ℕ} (hQ0 : 325 ≤ Q0) : Tight 18 Q0 :=
  tight_of_succ_prime_ge (by decide) (by norm_num) hQ0

/-- **Proposition 2.2 (`tight_18_343`).**
Unconditional tight-orbit theorem at the `K = 18` streamed-census threshold `18 * 19 + 1 = 343`. -/
theorem tight_18_343 : Tight 18 343 :=
  tight_18_of_ge (by decide)

/-! ## §3  Shared Small-Prime Supplement (`< 173` and `181`) -/

private def P18_extra : List ℕ :=
  [37, 73, 127, 131, 137, 149, 151, 157, 163, 167, 181]

private theorem P18_extra_prime : ∀ q ∈ P18_extra, Nat.Prime q := by
  norm_num [P18_extra]

private theorem mem_primes_127_172 {q : ℕ} (hlo : 127 ≤ q) (hhi : q < 173)
    (hne : q ≠ 139) (hp : q.Prime) :
    q ∈ ([127, 131, 137, 149, 151, 157, 163, 167] : List ℕ) := by
  interval_cases q <;> first
    | decide
    | exact absurd rfl hne
    | exact absurd hp (by norm_num)

/-! ## §4  Target 102-Prime Set `P18_I_L5` (`Q_18`, `B = 609.3`) -/

/-- Target 102-prime gate list `Q_18` (`I_L5`):
`{31, 37, 53, 71, 73} ∪ ({q prime : 127 ≤ q ≤ 733} \ {139, 229, 233})`. -/
def P18_I_L5 : List ℕ :=
  [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709, 719, 727, 733]

/-- Exact product `D18 * ∏_{q ∈ P18_I_L5} q` (`ln ≈ 615.293767`). -/
def N18_I_L5 : ℕ :=
  1654580602793490412369844387063833988550755014359940427745231036708049881131814001590350932679556200941942190521400909434548794857363242405899458129018053315076747415103047405162409730040711248152395274846303852786389690306166204389297029500672255660128508752092186320

private theorem P18_I_L5_mem_known : ∀ q ∈ P18_I_L5, q ∈ P17 ∨ q ∈ P18_extra := by
  decide +kernel

theorem P18_I_L5_prime : ∀ q ∈ P18_I_L5, Nat.Prime q := fun q hq => by
  rcases P18_I_L5_mem_known q hq with h17 | hex
  · exact P17_prime q h17
  · exact P18_extra_prime q hex

theorem P18_I_L5_length : P18_I_L5.length = 102 := by decide
theorem P18_I_L5_gt_19 : ∀ q ∈ P18_I_L5, 19 < q := by decide
theorem P18_I_L5_not_dvd : ∀ q ∈ P18_I_L5, ¬ q ∣ D18 := by decide

set_option maxRecDepth 32768 in
theorem P18_I_L5_nodup : P18_I_L5.Nodup := by decide +kernel

theorem P18_I_L5_bounds :
    ∀ q ∈ P18_I_L5,
      q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
      (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139 ∧ q ≠ 229 ∧ q ≠ 233) := by
  decide

private theorem sub_127_172_I_L5 :
    ∀ q ∈ ([127, 131, 137, 149, 151, 157, 163, 167] : List ℕ), q ∈ P18_I_L5 := by
  decide

private theorem P17_mem_I_L5 :
    ∀ q ∈ P17, 173 ≤ q → q ≤ 733 → q ≠ 229 → q ≠ 233 → q ∈ P18_I_L5 := by
  decide

/-- `P18_I_L5` is the exact 102-prime set `{31,37,53,71,73} ∪ ([127,733] \ {139,229,233})`. -/
theorem mem_P18_I_L5_iff (q : ℕ) :
    q ∈ P18_I_L5 ↔
      (q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
        (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139 ∧ q ≠ 229 ∧ q ≠ 233 ∧ q.Prime)) := by
  constructor
  · intro h
    rcases P18_I_L5_bounds q h with h1 | h1 | h1 | h1 | h1 | ⟨hlo, hhi, h139, h229, h233⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hlo, hhi, h139, h229, h233, P18_I_L5_prime q h⟩))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi, h139, h229, h233, hp⟩)
    · decide
    · decide
    · decide
    · decide
    · decide
    · by_cases hlt : q < 173
      · exact sub_127_172_I_L5 q (mem_primes_127_172 hlo hlt h139 hp)
      · by_cases h181 : q = 181
        · subst h181; decide
        · exact P17_mem_I_L5 q
            ((mem_P17_iff q).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h181, hp⟩))))
            (by omega) hhi h229 h233

theorem N18_I_L5_eq : D18 * P18_I_L5.prod = N18_I_L5 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- **Theorem 1.1(c) logarithmic inequality (`numeric18_I_L5`):**
`log D18 + ∑_{q ∈ P18_I_L5} log q > 609.3` (certified via `609.3 + 1 * (7 / 10) = 610` and
`13591409143^610 * 10 < N18_I_L5 * 5000000000^610 * 17`). -/
theorem numeric18_I_L5 :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_I_L5.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P18_I_L5_nodup]
  refine log_bound_of_cert_sub (609.3 : ℝ) 610 1 7 10 D18 P18_I_L5 N18_I_L5
    (by decide) (by norm_num [D18]) (fun q hq => (P18_I_L5_prime q hq).pos)
    N18_I_L5_eq (by norm_num) (by decide +kernel)

/-! ## §5  Stage 18c 100-Prime List `P18_I_L4b` (`B = 609.3`) -/

/-- Stage 18c (`I_L4b`) 100-prime list `{37} ∪ ({q prime : 127 ≤ q ≤ 733} \ {139})`. -/
def P18_I_L4b : List ℕ :=
  [37, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691,
   701, 709, 719, 727, 733]

/-- Exact product `D18 * ∏_{q ∈ P18_I_L4b} q` (`ln ≈ 610.221109`). -/
def N18_I_L4b : ℕ :=
  10367178106999258417960795207113497498212135218172916467655364766482987714476713418858383846880741866981820155251500301937430875625195216612056831634721390736599791728360191125001534931170085411688424559476681711457243665255907688239141470043911939890744560584186960

private theorem P18_I_L4b_mem_known : ∀ q ∈ P18_I_L4b, q ∈ P17 ∨ q ∈ P18_extra := by
  decide +kernel

theorem P18_I_L4b_prime : ∀ q ∈ P18_I_L4b, Nat.Prime q := fun q hq => by
  rcases P18_I_L4b_mem_known q hq with h17 | hex
  · exact P17_prime q h17
  · exact P18_extra_prime q hex

theorem P18_I_L4b_length : P18_I_L4b.length = 100 := by decide
theorem P18_I_L4b_gt_19 : ∀ q ∈ P18_I_L4b, 19 < q := by decide
theorem P18_I_L4b_not_dvd : ∀ q ∈ P18_I_L4b, ¬ q ∣ D18 := by decide

set_option maxRecDepth 32768 in
theorem P18_I_L4b_nodup : P18_I_L4b.Nodup := by decide +kernel

theorem P18_I_L4b_bounds :
    ∀ q ∈ P18_I_L4b, q = 37 ∨ (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139) := by
  decide

private theorem sub_127_172_I_L4b :
    ∀ q ∈ ([127, 131, 137, 149, 151, 157, 163, 167] : List ℕ), q ∈ P18_I_L4b := by
  decide

private theorem P17_mem_I_L4b :
    ∀ q ∈ P17, 173 ≤ q → q ≤ 733 → q ∈ P18_I_L4b := by
  decide

theorem mem_P18_I_L4b_iff (q : ℕ) :
    q ∈ P18_I_L4b ↔ (q = 37 ∨ (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139 ∧ q.Prime)) := by
  constructor
  · intro h
    rcases P18_I_L4b_bounds q h with h1 | ⟨hlo, hhi, h139⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hlo, hhi, h139, P18_I_L4b_prime q h⟩
  · rintro (rfl | ⟨hlo, hhi, h139, hp⟩)
    · decide
    · by_cases hlt : q < 173
      · exact sub_127_172_I_L4b q (mem_primes_127_172 hlo hlt h139 hp)
      · by_cases h181 : q = 181
        · subst h181; decide
        · exact P17_mem_I_L4b q
            ((mem_P17_iff q).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h181, hp⟩))))
            (by omega) hhi

theorem N18_I_L4b_eq : D18 * P18_I_L4b.prod = N18_I_L4b := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- **Stage 18c logarithmic inequality (`numeric18_I_L4b`):**
`log D18 + ∑_{q ∈ P18_I_L4b} log q > 609.3`. -/
theorem numeric18_I_L4b :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_I_L4b.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P18_I_L4b_nodup]
  refine log_bound_of_cert_sub (609.3 : ℝ) 610 1 7 10 D18 P18_I_L4b N18_I_L4b
    (by decide) (by norm_num [D18]) (fun q hq => (P18_I_L4b_prime q hq).pos)
    N18_I_L4b_eq (by norm_num) (by decide +kernel)

/-! ## §6  Stage 18e 101-Prime List `P18_II_L1` (`B = 606.3`) -/

/-- Stage 18e (`II_L1`) 101-prime list `{31,37,53,71,73} ∪ ({q prime : 127 ≤ q ≤ 709} \ {139})`. -/
def P18_II_L1 : List ℕ :=
  [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709]

/-- Exact product `D18 * ∏_{q ∈ P18_II_L1} q` (`ln ≈ 606.414594`). -/
def N18_II_L1 : ℕ :=
  230415693914050956796762508996384768812790493636878813947686845111042841569322696657375628283882180389217077061889704229371573836962184523571862728471400248002844900764745527504551493425237416333459866510377712125712433922518642674302043771810989685826271980436560

private theorem P18_II_L1_mem_known : ∀ q ∈ P18_II_L1, q ∈ P17 ∨ q ∈ P18_extra := by
  decide +kernel

theorem P18_II_L1_prime : ∀ q ∈ P18_II_L1, Nat.Prime q := fun q hq => by
  rcases P18_II_L1_mem_known q hq with h17 | hex
  · exact P17_prime q h17
  · exact P18_extra_prime q hex

theorem P18_II_L1_length : P18_II_L1.length = 101 := by decide
theorem P18_II_L1_gt_19 : ∀ q ∈ P18_II_L1, 19 < q := by decide
theorem P18_II_L1_not_dvd : ∀ q ∈ P18_II_L1, ¬ q ∣ D18 := by decide

set_option maxRecDepth 32768 in
theorem P18_II_L1_nodup : P18_II_L1.Nodup := by decide +kernel

theorem P18_II_L1_bounds :
    ∀ q ∈ P18_II_L1,
      q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
      (127 ≤ q ∧ q ≤ 709 ∧ q ≠ 139) := by
  decide

private theorem sub_127_172_II_L1 :
    ∀ q ∈ ([127, 131, 137, 149, 151, 157, 163, 167] : List ℕ), q ∈ P18_II_L1 := by
  decide

private theorem P17_mem_II_L1 :
    ∀ q ∈ P17, 173 ≤ q → q ≤ 709 → q ∈ P18_II_L1 := by
  decide

theorem mem_P18_II_L1_iff (q : ℕ) :
    q ∈ P18_II_L1 ↔
      (q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
        (127 ≤ q ∧ q ≤ 709 ∧ q ≠ 139 ∧ q.Prime)) := by
  constructor
  · intro h
    rcases P18_II_L1_bounds q h with h1 | h1 | h1 | h1 | h1 | ⟨hlo, hhi, h139⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hlo, hhi, h139, P18_II_L1_prime q h⟩))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi, h139, hp⟩)
    · decide
    · decide
    · decide
    · decide
    · decide
    · by_cases hlt : q < 173
      · exact sub_127_172_II_L1 q (mem_primes_127_172 hlo hlt h139 hp)
      · by_cases h181 : q = 181
        · subst h181; decide
        · exact P17_mem_II_L1 q
            ((mem_P17_iff q).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h181, hp⟩))))
            (by omega) hhi

theorem N18_II_L1_eq : D18 * P18_II_L1.prod = N18_II_L1 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- **Stage 18e logarithmic inequality (`numeric18_II_L1`):**
`log D18 + ∑_{q ∈ P18_II_L1} log q > 606.3` (certified via `606.3 + 7 * (1 / 10) = 607` and
`13591409143^607 * 10^7 < N18_II_L1 * 5000000000^607 * 11^7`). -/
theorem numeric18_II_L1 :
    (606.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_II_L1.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P18_II_L1_nodup]
  refine log_bound_of_cert_sub (606.3 : ℝ) 607 7 1 10 D18 P18_II_L1 N18_II_L1
    (by decide) (by norm_num [D18]) (fun q hq => (P18_II_L1_prime q hq).pos)
    N18_II_L1_eq (by norm_num) (by decide +kernel)

end LonelyRunner
