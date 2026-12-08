module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.GlueNumerics
public import LonelyRunner.ProductionNumerics

@[expose] public section

/-!
# K = 18 Ledger Inequality (Close-out Numerics)

The numeric inequalities in this file are unconditional Lean 4 kernel theorems. The glue
instantiations `lrc18_of_arrows_*` take the per-prime divisibility certificates
(`q ∣ ∏ v` for every certified prime `q`), the forced divisibility `D18 ∣ ∏ v`, and the audited
scenario bound `log ∏ v < B` as explicit hypotheses, matching `lrc17_of_arrows_prod` at `K = 17`.
All 102 prime gates in `P18_ledger` are certified (independent final audit verdict: NO GAP).

Ledger list `P18_ledger` (102 primes):
`{31, 37, 53, 71, 73} ∪ ({primes in [127, 733]} \ {139, 229, 233})`,
with `D18 = lcm(1..19) = 232792560 = 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17 * 19`.

* `log D18 + Σ_{P18_ledger} log q ≈ 615.293767 > 609.3 = B` (audited scenario bound; the computed
  scenario maximum is `607.814054` at cell `(5, 7)`).
* without `31`: `≈ 611.859780 > 609.3 ≥ 609.278`.
* without any one of `127, 131, 137, 157, 179, 191, 193`: smallest is (drop `193`) `≈ 610.031077 > 610`
  (drop `179`: `≈ 610.106`). Dropping TWO of them is NOT covered (e.g. without `191, 193`: `≈ 604.78`).
* without any ONE prime `x ≤ 397` of the list (50 choices): `> 609.3` (tightest `x = 397`: `≈ 609.309906`),
  via the offset certificate `609.3 + 70/100 ≤ 610` (`numeric18_drop_one_le397`).

Every inequality uses `m = 610` (the `≤ 397` family adds the offset `k = 70`, `c / d = 1 / 100`):
`B ≤ 610` and `E^610 < D18 * ∏ l` with `E = 2.7182818286 = 13591409143 / 5000000000 > exp 1`,
the latter an exact natural-number comparison checked by `decide +kernel`
(zero floating point, zero `sorry`, zero `axiom`, zero `native_decide`).
`610 * log E ≈ 610.0000000316`, so the tightest case (drop `193`) has margin `≈ 0.031`.
-/

namespace LonelyRunner

/-- `D18 = lcm(1, …, 19)`. -/
def D18 : ℕ := 232792560

theorem D18_eq : D18 = 2 ^ 4 * 3 ^ 2 * 5 * 7 * 11 * 13 * 17 * 19 := by norm_num [D18]

theorem D18_eq_lcm : D18 = (Finset.Icc 1 19).lcm id := by decide

/-- The K = 18 ledger list: `{31, 37, 53, 71, 73} ∪ ([127, 733] primes \ {139, 229, 233})`
(102 primes). -/
def P18_ledger : List ℕ :=
  [31, 37, 53, 71, 73, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709, 719, 727, 733]

/-- `D18 * ∏ P18_ledger`. -/
def N18_ledger : ℕ :=
  1654580602793490412369844387063833988550755014359940427745231036708049881131814001590350932679556200941942190521400909434548794857363242405899458129018053315076747415103047405162409730040711248152395274846303852786389690306166204389297029500672255660128508752092186320

theorem P18_ledger_prime : ∀ q ∈ P18_ledger, Nat.Prime q := by norm_num [P18_ledger]   -- heavy

theorem P18_ledger_not_dvd : ∀ q ∈ P18_ledger, ¬ q ∣ D18 := by decide
theorem P18_ledger_length : P18_ledger.length = 102 := by decide
set_option maxRecDepth 8192 in
theorem P18_ledger_nodup : P18_ledger.Nodup := by decide

theorem P18_ledger_bounds :
    ∀ q ∈ P18_ledger, q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
      (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139 ∧ q ≠ 229 ∧ q ≠ 233) := by
  decide

/-- `P18_ledger` is exactly `{31, 37, 53, 71, 73} ∪ {primes in [127, 733]} \ {139, 229, 233}`. -/
theorem mem_P18_ledger_iff (q : ℕ) :
    q ∈ P18_ledger ↔ (q = 31 ∨ q = 37 ∨ q = 53 ∨ q = 71 ∨ q = 73 ∨
      (127 ≤ q ∧ q ≤ 733 ∧ q ≠ 139 ∧ q ≠ 229 ∧ q ≠ 233 ∧ q.Prime)) := by   -- heavy
  constructor
  · intro h
    rcases P18_ledger_bounds q h with h1 | h1 | h1 | h1 | h1 | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h1, h2, h3, h4, h5, P18_ledger_prime q h⟩))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, hp⟩)
    · decide
    · decide
    · decide
    · decide
    · decide
    · interval_cases q <;> first
        | decide
        | exact absurd rfl h3
        | exact absurd rfl h4
        | exact absurd rfl h5
        | exact absurd hp (by norm_num)

theorem N18_ledger_eq : D18 * P18_ledger.prod = N18_ledger := by decide +kernel

/-- Generic `K = 18` certificate with `m = 610`: if `E^610 < D18 * ∏ l` (exact naturals) then
every `B ≤ 610` satisfies `B < log D18 + Σ_{q ∈ l} log q`. -/
theorem numeric18_of_cert610 (B : ℝ) (l : List ℕ) (hB : B ≤ 610) (hl : ∀ q ∈ l, 0 < q)
    (hcert : 13591409143 ^ 610 < D18 * l.prod * 5000000000 ^ 610) :
    B < Real.log (D18 : ℝ) + (l.map (fun q : ℕ => Real.log (q : ℝ))).sum :=
  log_bound_of_cert_sub B 610 0 0 1 D18 l (D18 * l.prod) (by decide) (by norm_num [D18]) hl rfl
    (by simpa using hB) (by simpa using hcert)

/-! ## Main ledger inequality (`B = 609.3`) -/

set_option maxRecDepth 8192 in
/-- **Ledger inequality, K = 18**:
`log 232792560 + Σ_{q ∈ P18_ledger} log q > 609.3` (true value `≈ 615.293767`). -/
theorem numeric18_ledger :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_ledger.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P18_ledger_nodup]
  refine log_bound_of_cert_sub (609.3 : ℝ) 610 0 0 1 D18 P18_ledger N18_ledger
    (by decide) (by norm_num [D18]) (fun q hq => (P18_ledger_prime q hq).pos)
    N18_ledger_eq (by norm_num) (by decide +kernel)

/-! ## Variant: without `31` (`≈ 611.859780` vs. `609.278`) -/

/-- `P18_ledger` without `31` (101 primes). -/
def P18_no31 : List ℕ := P18_ledger.erase 31

theorem P18_no31_sub : ∀ q ∈ P18_no31, q ∈ P18_ledger :=
  fun _ hq => List.mem_of_mem_erase hq

theorem P18_no31_nodup : P18_no31.Nodup := P18_ledger_nodup.erase 31
theorem P18_no31_length : P18_no31.length = 101 := by decide
theorem not_31_mem_P18_no31 : 31 ∉ P18_no31 := by decide

set_option maxRecDepth 8192 in
/-- Without `31`: `log D18 + Σ_{P18_ledger \ {31}} log q > 609.3` (true value `≈ 611.859780`). -/
theorem numeric18_no31 :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_no31.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P18_no31_nodup]
  exact numeric18_of_cert610 _ _ (by norm_num)
    (fun q hq => (P18_ledger_prime q (P18_no31_sub q hq)).pos) (by decide +kernel)

/-- Without `31`, against the no-31 scenario bound `609.278`. -/
theorem numeric18_no31_609278 :
    (609.278 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ P18_no31.toFinset, Real.log (q : ℝ) :=
  lt_trans (by norm_num) numeric18_no31

/-! ## Variants: drop any one of `127, 131, 137, 157, 179, 191, 193` (worst `≈ 610.031077`) -/

/-- The six tail primes whose fleet units were still running at 2026-12-03T11:38Z
(`127, 131, 137, 157, 191, 193`), plus `179` (NOT-CERTIFIED in the 2026-12-03T13:27Z table: G1,
missing size-14 unit). Dropping any ONE of them keeps the ledger above `610`. -/
def P18_tail : List ℕ := [127, 131, 137, 157, 179, 191, 193]

set_option maxRecDepth 8192 in
/-- Dropping any single tail prime keeps the ledger above `610`, hence above any `B ≤ 610`
(in particular `B = 609.3`). -/
theorem numeric18_drop_one (x : ℕ) (hx : x ∈ P18_tail) (B : ℝ) (hB : B ≤ 610) :
    B < Real.log (D18 : ℝ) + ∑ q ∈ (P18_ledger.erase x).toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ (P18_ledger_nodup.erase x)]
  refine numeric18_of_cert610 B _ hB
    (fun q hq => (P18_ledger_prime q (List.mem_of_mem_erase hq)).pos) ?_
  simp only [P18_tail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem numeric18_drop_one_6093 (x : ℕ) (hx : x ∈ P18_tail) :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ (P18_ledger.erase x).toFinset, Real.log (q : ℝ) :=
  numeric18_drop_one x hx _ (by norm_num)

/-! ## Variants: drop any ONE prime `x ∈ P18_ledger` with `x ≤ 397`, at `B = 609.3`

`log D18 + Σ log q - log 397 ≈ 609.309906 > 609.3` (the tightest of the 50 cases; `401` would give
`≈ 609.2999 < 609.3`). Certificate: `609.3 + 70 * (1/100) ≤ 610` and
`E^610 * 100^70 < D18 * ∏ (P18_ledger.erase x) * 101^70`, i.e. `log N > 610 - 70 log 1.01 ≈ 609.3035`. -/

/-- The 50 ledger primes `≤ 397` (each one can be dropped alone at `B = 609.3`). -/
def P18_droppable : List ℕ := P18_ledger.filter (· ≤ 397)

theorem P18_droppable_length : P18_droppable.length = 50 := by decide

set_option maxRecDepth 8192 in
theorem P18_droppable_cert : ∀ x ∈ P18_droppable,
    13591409143 ^ 610 * 100 ^ 70 < D18 * (P18_ledger.erase x).prod * 5000000000 ^ 610 * (1 + 100) ^ 70 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Dropping any single prime `x ≤ 397` of the ledger list keeps the sum above `609.3`. -/
theorem numeric18_drop_one_le397 (x : ℕ) (hx : x ∈ P18_ledger) (hx' : x ≤ 397) :
    (609.3 : ℝ) < Real.log (D18 : ℝ) + ∑ q ∈ (P18_ledger.erase x).toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ (P18_ledger_nodup.erase x)]
  have hmem : x ∈ P18_droppable := List.mem_filter.mpr ⟨hx, by simpa using hx'⟩
  exact log_bound_of_cert_sub (609.3 : ℝ) 610 70 1 100 D18 (P18_ledger.erase x)
    (D18 * (P18_ledger.erase x).prod) (by decide) (by norm_num [D18])
    (fun q hq => (P18_ledger_prime q (List.mem_of_mem_erase hq)).pos) rfl (by norm_num)
    (P18_droppable_cert x hmem)

/-! ## Conditional glue instantiations at K = 18 -/

/-- **Glue at K = 18 for any sublist `l ⊆ P18_ledger` (CONDITIONAL).** The hypotheses are the
audited scenario bound `hprod`, the forced divisibility `hD`, and the per-prime certificates
`hq`; the numeric side `hnum` is supplied by one of the theorems above. -/
theorem lrc18_of_arrows_sub (B : ℝ) (l : List ℕ) (hsub : ∀ q ∈ l, q ∈ P18_ledger)
    (hnum : B < Real.log (D18 : ℝ) + ∑ q ∈ l.toFinset, Real.log (q : ℝ))
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → D18 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ l, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc_of_glue 18 B D18 l.toFinset
    (fun q hq' => ⟨P18_ledger_prime q (hsub q (List.mem_toFinset.mp hq')),
      P18_ledger_not_dvd q (hsub q (List.mem_toFinset.mp hq'))⟩)
    hprod hD
    (fun v hv hp q hq' => hq v hv hp q (List.mem_toFinset.mp hq'))
    hnum.le

/-- **Glue theorem instantiated at K = 18 (`B = 609.3`, `P18_ledger`) — CONDITIONAL on the
102 per-prime certificates `hq`.** -/
theorem lrc18_of_arrows_ledger
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 609.3)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → D18 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P18_ledger, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc18_of_arrows_sub 609.3 P18_ledger (fun _ h => h) numeric18_ledger hprod hD hq

/-- K = 18 glue without `31`, against the no-31 scenario bound `609.278` — CONDITIONAL. -/
theorem lrc18_of_arrows_no31
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 609.278)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → D18 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P18_no31, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc18_of_arrows_sub 609.278 P18_no31 P18_no31_sub numeric18_no31_609278 hprod hD hq

/-- K = 18 glue with one tail prime `x ∈ {127, 131, 137, 157, 179, 191, 193}` dropped, for any
scenario bound `B ≤ 610` — CONDITIONAL. -/
theorem lrc18_of_arrows_drop_one (x : ℕ) (hx : x ∈ P18_tail) (B : ℝ) (hB : B ≤ 610)
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < B)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → D18 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P18_ledger.erase x, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc18_of_arrows_sub B (P18_ledger.erase x) (fun _ h => List.mem_of_mem_erase h)
    (numeric18_drop_one x hx B hB) hprod hD hq

/-- K = 18 glue with any one ledger prime `x ≤ 397` dropped, at `B = 609.3` — CONDITIONAL. -/
theorem lrc18_of_arrows_drop_le397 (x : ℕ) (hx : x ∈ P18_ledger) (hx' : x ≤ 397)
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 609.3)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → D18 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P18_ledger.erase x, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc18_of_arrows_sub 609.3 (P18_ledger.erase x) (fun _ h => List.mem_of_mem_erase h)
    (numeric18_drop_one_le397 x hx hx') hprod hD hq

end LonelyRunner
