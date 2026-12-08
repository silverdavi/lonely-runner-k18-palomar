module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.Shift
public import LonelyRunner.Search
public import LonelyRunner.Criterion
public import LonelyRunner.Waste
public import LonelyRunner.CertCheckers
public import LonelyRunner.Level1Cover
public import LonelyRunner.ProductionRoutes
public import LonelyRunner.K18Numerics

@[expose] public section

/-!
# `K = 18` Prime-Sieve Reduction, Partitioned Census-Tree Criterion, and Cofactor Waste

Formalizes the main structural and sieve-reduction theorems of §1–§3 for the 19-runner (`K = 18`)
pipeline:

1. **Squarefree-Cofactor Prime-Divisibility Gain (Lemma 3.1, `pdd_exponent_bound`):**
   Sharpens the waste inequality (`Waste.waste`) when a parallel class of `k ≥ 1` coordinates
   shares a common divisor `d ≥ 1` while `D * ∏_{q ∈ Q} q ∣ ∏_i v_i` for an arbitrary forced
   divisor `D ≥ 1` and a set `Q` of primes not dividing `D`:
   `d ^ (k - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p k) ≤ ∏ i, v i`.

2. **Partitioned Streamed-Census + Canonical-Tree Criterion (Theorem 1.1(b) / Theorem 2.4,
   `prime_dvd_of_hybrid_route_18`):**
   Partitions minimal level-1 covers of `(ℤ/qℤ) \ {0}` at any split threshold `s0` (in particular
   `s0 ∈ {16, 17, 18}`) into a census family (`s0 < |C| ≤ 18`) and a tree family (`|C| ≤ s0`),
   discharging `Tight 18 Q0` unconditionally for all `Q0 ≥ 325` via `tight_18_of_ge`.
   Includes the `s0 = 17` pure-18-cover census specialization (`prime_dvd_of_hybrid_route_18_s17`)
   and the `s0 = 18` pure-tree specialization (`prime_dvd_of_pure_tree_route_18`).

3. **End-to-End Conditional `LRC 18` Reduction (Theorem 1.1(c), `lrc18_of_sieve_and_routes`):**
   Combines `forced_lcm_dvd_prod_18` (`D18 = 232792560`), `tight_18_325` / `tight_18_of_ge`,
   `prime_dvd_of_hybrid_route_18`, `numeric18_I_L5` (`> 609.3`), and `lrc_of_glue` to deduce
   `LRC 18` from `HypH 18`, the `609.3` log-product ceiling, and per-prime hybrid certificates
   across `P18_I_L5`.
-/

namespace LonelyRunner

/-! ## §1  Squarefree-Cofactor Prime-Divisibility Gain (Lemma 3.1) -/

/-- Optimal residual `p`-adic exponent `e_p(k) = min_{a ∈ ℕ} (max(k * a, ν_p(D)) - (k - 1) * a)`
guaranteed beyond `(k - 1) * ν_p(d)` at each prime `p ∣ D` when `d` divides `k` coordinates. -/
def pddExp (D p k : ℕ) : ℕ :=
  (Finset.range (D.factorization p + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun a => max (k * a) (D.factorization p) - (k - 1) * a)

/-- `pddExp D p k` is bounded above by `max (k * a) (D.factorization p) - (k - 1) * a` for
**every** `a : ℕ` (not only `a ≤ D.factorization p`). -/
theorem pddExp_le (D p k a : ℕ) :
    pddExp D p k ≤ max (k * a) (D.factorization p) - (k - 1) * a := by
  unfold pddExp
  have hne : (Finset.range (D.factorization p + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  by_cases ha : a ≤ D.factorization p
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  · have h0 :
        (Finset.range (D.factorization p + 1)).inf' hne
          (fun b => max (k * b) (D.factorization p) - (k - 1) * b) ≤ D.factorization p := by
      have hm := (Finset.range (D.factorization p + 1)).inf'_le
        (f := fun b => max (k * b) (D.factorization p) - (k - 1) * b)
        (Finset.mem_range.mpr (Nat.succ_pos _))
      rw [Nat.mul_zero, Nat.mul_zero, Nat.sub_zero, Nat.zero_max] at hm
      exact hm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.zero_mul, Nat.zero_sub, Nat.sub_zero, Nat.zero_max] at h0 ⊢
      exact h0
    · have hka : D.factorization p ≤ k * a := by
        calc D.factorization p ≤ 1 * a := by omega
          _ ≤ k * a := Nat.mul_le_mul_right a hk
      have hval : max (k * a) (D.factorization p) - (k - 1) * a = a := by
        rw [Nat.max_eq_left hka]
        have hmul : k * a = (k - 1) * a + a := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, Nat.add_mul, Nat.one_mul]
        omega
      rw [hval]
      omega

/-- `pddExp D p k` is attained at some `a : ℕ`, so `pddExp D p k = min_{a ∈ ℕ} (...)`. -/
theorem exists_eq_pddExp (D p k : ℕ) :
    ∃ a : ℕ, pddExp D p k = max (k * a) (D.factorization p) - (k - 1) * a := by
  unfold pddExp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (D.factorization p + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun b => max (k * b) (D.factorization p) - (k - 1) * b)
  exact ⟨a, ha⟩

private theorem factorization_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) :
    (∏ q ∈ Q, q).factorization p = if p ∈ Q then 1 else 0 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hQ a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    rw [Finset.prod_insert ha,
      Nat.factorization_mul ha_prime.ne_zero hs_pos.ne', Finsupp.add_apply, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa
      simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by
        rw [ha_prime.factorization]
        simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

private theorem factorization_prod_prime_pows {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ S, r ^ f r).factorization p = if p ∈ S then f p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have ha_pow_ne : a ^ f a ≠ 0 := pow_ne_zero _ ha_prime.ne_zero
    have hs_pos : 0 < ∏ r ∈ s, r ^ f r :=
      Finset.prod_pos fun r hr => pow_pos (hs_prime r hr).pos _
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_pow_ne hs_pos.ne',
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs_prime]
    by_cases hpa : p = a
    · subst hpa
      simp [ha, ha_prime.factorization_self]
    · have h0 : a.factorization p = 0 := by
        rw [ha_prime.factorization]
        simp [hpa]
      simp [Finset.mem_insert, hpa, h0]

/-- Divisibility form of Lemma 3.1: under the hypotheses of `pdd_exponent_bound`,
`d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card)` divides
`∏ i, v i`. -/
theorem pdd_dvd_prod {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ ∏ i, v i)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ∣
      ∏ i, v i := by
  classical
  set Pv : ℕ := ∏ i, v i
  have hPv_pos : 0 < Pv := Finset.prod_pos fun i _ => hv i
  set NQ : ℕ := ∏ q ∈ Q, q
  have hNQ_pos : 0 < NQ := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  set PD : ℕ := ∏ p ∈ D.primeFactors, p ^ pddExp D p M.card
  have hPD_pos : 0 < PD :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd_pow_pos : 0 < d ^ (M.card - 1) := pow_pos (by omega) _
  set LHS : ℕ := d ^ (M.card - 1) * NQ * PD
  have hLHS_pos : 0 < LHS := Nat.mul_pos (Nat.mul_pos hd_pow_pos hNQ_pos) hPD_pos
  -- Both `d ^ M.card` and `D * NQ` divide `Pv`
  have hd_dvd : d ^ M.card ∣ Pv := by
    have h1 : (∏ _i ∈ M, d) ∣ ∏ i ∈ M, v i := Finset.prod_dvd_prod_of_dvd _ _ hM
    rw [Finset.prod_const] at h1
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ M))
  have hfac_d : (d ^ M.card).factorization ≤ Pv.factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) hPv_pos.ne').mpr hd_dvd
  have hfac_DNQ : (D * NQ).factorization ≤ Pv.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.mul_pos (by omega) hNQ_pos).ne' hPv_pos.ne').mpr hdvd
  -- Compare prime valuations at every `p : ℕ`
  refine (Nat.factorization_le_iff_dvd hLHS_pos.ne' hPv_pos.ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · have hLHS_p :
        LHS.factorization p =
          (M.card - 1) * d.factorization p +
            (if p ∈ Q then 1 else 0) +
            (if p ∈ D.primeFactors then pddExp D p M.card else 0) := by
      dsimp only [LHS]
      rw [Nat.factorization_mul (Nat.mul_pos hd_pow_pos hNQ_pos).ne' hPD_pos.ne',
        Finsupp.add_apply,
        Nat.factorization_mul hd_pow_pos.ne' hNQ_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        factorization_prod_primes (fun q hq => (hQ q hq).1),
        factorization_prod_prime_pows (fun r hr => Nat.prime_of_mem_primeFactors hr)]
    have hPv_ge_kd : M.card * d.factorization p ≤ Pv.factorization p := by
      have h := hfac_d p
      rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    have hPv_ge_DNQ :
        D.factorization p + (if p ∈ Q then 1 else 0) ≤ Pv.factorization p := by
      have h := hfac_DNQ p
      rwa [Nat.factorization_mul (by omega) hNQ_pos.ne', Finsupp.add_apply,
        factorization_prod_primes (fun q hq => (hQ q hq).1)] at h
    rw [hLHS_p]
    set α : ℕ := d.factorization p
    have hPv_kd' : M.card * α ≤ Pv.factorization p := hPv_ge_kd
    have hkm1_le : (M.card - 1) * α + α = M.card * α := by
      have hk1 : M.card = (M.card - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.add_mul, Nat.one_mul]
    by_cases hpD : p ∈ D.primeFactors
    · have hp_dvd_D : p ∣ D := Nat.dvd_of_mem_primeFactors hpD
      have hp_not_Q : p ∉ Q := fun hpQ => (hQ p hpQ).2 hp_dvd_D
      simp only [hp_not_Q, ↓reduceIte, hpD, Nat.add_zero] at hPv_ge_DNQ ⊢
      have hexp := pddExp_le D p M.card α
      have hmax_le : max (M.card * α) (D.factorization p) ≤ Pv.factorization p :=
        max_le hPv_kd' hPv_ge_DNQ
      omega
    · simp only [hpD, ↓reduceIte, Nat.add_zero]
      by_cases hpQ : p ∈ Q
      · simp only [hpQ, ↓reduceIte] at hPv_ge_DNQ ⊢
        rcases Nat.eq_zero_or_pos α with hα0 | hαpos
        · rw [hα0, Nat.mul_zero, Nat.zero_add]
          omega
        · omega
      · simp only [hpQ, ↓reduceIte, Nat.add_zero]
        omega
  · rw [Nat.factorization_eq_zero_of_not_prime LHS hp]
    exact Nat.zero_le _

/-- **Lemma 3.1 (`pdd_exponent_bound`, Squarefree-cofactor prime-divisibility gain).**
Let `v : Fin n → ℕ` have positive entries, `D ≥ 1`, and `Q` be a finite set of primes not dividing
`D` such that `D * (∏ q ∈ Q, q) ∣ ∏ i, v i`. If `d ≥ 1` divides every `v i` for `i ∈ M` with
`1 ≤ M.card`, then
`d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ≤ ∏ i, v i`. -/
theorem pdd_exponent_bound {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (hD : 1 ≤ D) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D)
    (hdvd : D * (∏ q ∈ Q, q) ∣ ∏ i, v i)
    (d : ℕ) (hd : 1 ≤ d) (M : Finset (Fin n)) (hM : ∀ i ∈ M, d ∣ v i) (hk : 1 ≤ M.card) :
    d ^ (M.card - 1) * (∏ q ∈ Q, q) * (∏ p ∈ D.primeFactors, p ^ pddExp D p M.card) ≤
      ∏ i, v i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ => hv i) (pdd_dvd_prod v hv D hD Q hQ hdvd d hd M hM hk)

/-! ## §2  Partitioned Census-Plus-Tree Criterion at `K = 18` (Theorem 1.1(b) / Theorem 2.4) -/

/-- **Theorem 2.4 / Theorem 1.1(b) (`prime_dvd_of_hybrid_route_18`).**
Partitioned streamed-census + canonical-tree prime-gate criterion at `K = 18` (19 runners):
assume `HypH 18`, fix a prime `q > 19`, any split threshold `s0 : ℕ` (in particular
`s0 ∈ {16, 17, 18}`), and any tight threshold `Q0 ≥ 325`. If `L_cens` covers all unit orbits of
minimal level-1 covers of size `s0 < |C| ≤ 18` and `L_tree` covers all unit orbits of minimal
level-1 covers of size `|C| ≤ s0` (`|C| ≤ 18`), and all `18`-element multiset completions close
under `Alt 18 q Q0`, then `q ∣ ∏ i, v i` for every primitive counterexample `v : Fin 18 → ℕ`.
(`Tight 18 Q0` is discharged unconditionally inside the proof via `tight_18_of_ge`.) -/
theorem prime_dvd_of_hybrid_route_18 {q s0 Q0 : ℕ} (hq : q.Prime) (hq19 : 19 < q)
    (H : HypH 18) (hQ0 : 325 ≤ Q0)
    (L_cens L_tree : Set (Finset ℕ))
    (hL_cens : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → s0 < C.card → C.card ≤ 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_cens)
    (hcert_cens : ∀ C₀ ∈ L_cens, C₀ ⊆ foldedUniv q → s0 < C₀.card → C₀.card ≤ 18 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w)
    (hL_tree : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → C.card ≤ s0 → C.card ≤ 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_tree)
    (hcert_tree : ∀ C₀ ∈ L_tree, C₀ ⊆ foldedUniv q → C₀.card ≤ s0 → C₀.card ≤ 18 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hq2 : 2 < q := by omega
  let L : Set (Finset ℕ) :=
    { C | (C ∈ L_cens ∧ s0 < C.card) ∨ (C ∈ L_tree ∧ C.card ≤ s0) }
  refine prime_dvd_of_census_route_gen (K := 18) (q := q) (Q0 := Q0)
    hq hq19 H true (tight_18_of_ge hQ0) L ?_ ?_ v hv hprim
  · intro C hCmin hCU hCK
    by_cases hgt : s0 < C.card
    · obtain ⟨a, ha, hmem⟩ := hL_cens C hCmin hCU hgt hCK
      refine ⟨a, ha, Or.inl ⟨hmem, ?_⟩⟩
      rwa [card_image_fold_mul hq hq2 ha hCU]
    · have hle : C.card ≤ s0 := Nat.not_lt.mp hgt
      obtain ⟨a, ha, hmem⟩ := hL_tree C hCmin hCU hle hCK
      refine ⟨a, ha, Or.inr ⟨hmem, ?_⟩⟩
      rwa [card_image_fold_mul hq hq2 ha hCU]
  · rintro C₀ (⟨hC₀, hgt⟩ | ⟨hC₀, hle⟩) hC₀U hC₀K F hFcard hFmem
    · obtain ⟨e, he⟩ := hcert_cens C₀ hC₀ hC₀U hgt hC₀K F hFcard hFmem
      exact ⟨e, fun w hWF hfold => altGen_true_iff.mpr (he w hWF hfold)⟩
    · obtain ⟨e, he⟩ := hcert_tree C₀ hC₀ hC₀U hle hC₀K F hFcard hFmem
      exact ⟨e, fun w hWF hfold => altGen_true_iff.mpr (he w hWF hfold)⟩

/-- Production `s0 = 17` specialization of Theorem 2.4 (used across all 31 hybrid primes
`127 ≤ q ≤ 311 \ {139, 229, 233}`): census rows have `|C₀| = 18` (`F = 0`), eliminating all
17-class cover expansions from the streamed census pass. -/
theorem prime_dvd_of_hybrid_route_18_s17 {q Q0 : ℕ} (hq : q.Prime) (hq19 : 19 < q)
    (H : HypH 18) (hQ0 : 325 ≤ Q0)
    (L_cens L_tree : Set (Finset ℕ))
    (hL_cens : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → C.card = 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_cens)
    (hcert_cens : ∀ C₀ ∈ L_cens, C₀ ⊆ foldedUniv q → C₀.card = 18 →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val → Alt 18 q Q0 e w)
    (hL_tree : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → C.card ≤ 17 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_tree)
    (hcert_tree : ∀ C₀ ∈ L_tree, C₀ ⊆ foldedUniv q → C₀.card ≤ 17 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  refine prime_dvd_of_hybrid_route_18 (s0 := 17) hq hq19 H hQ0 L_cens L_tree
    (fun C hCmin hCU hgt hle => hL_cens C hCmin hCU (by omega))
    (fun C₀ hC₀ hC₀U hgt hle F hFcard _ => ?_)
    (fun C hCmin hCU hle _ => hL_tree C hCmin hCU hle)
    (fun C₀ hC₀ hC₀U hle _ F hFcard hFmem => hcert_tree C₀ hC₀ hC₀U hle F hFcard hFmem)
    v hv hprim
  have h18 : C₀.card = 18 := by omega
  have hF0 : F = 0 := Multiset.card_eq_zero.mp (by omega)
  subst hF0
  obtain ⟨e, he⟩ := hcert_cens C₀ hC₀ hC₀U h18
  exact ⟨e, fun w hWF hfold => he w hWF (by simpa using hfold)⟩

/-- Pure-tree `s0 = 18` specialization of Theorem 2.4 (used for small primes `{31,37,53,71,73}`):
the census half `18 < |C| ≤ 18` is vacuous. -/
theorem prime_dvd_of_pure_tree_route_18 {q Q0 : ℕ} (hq : q.Prime) (hq19 : 19 < q)
    (H : HypH 18) (hQ0 : 325 ≤ Q0)
    (L_tree : Set (Finset ℕ))
    (hL_tree : ∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → C.card ≤ 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_tree)
    (hcert_tree : ∀ C₀ ∈ L_tree, C₀ ⊆ foldedUniv q → C₀.card ≤ 18 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  prime_dvd_of_hybrid_route_18 (s0 := 18) hq hq19 H hQ0 ∅ L_tree
    (fun _ _ _ hgt hle => absurd hgt (by omega))
    (fun _ hmem => hmem.elim)
    (fun C hCmin hCU _ hle => hL_tree C hCmin hCU hle)
    (fun C₀ hC₀ hC₀U _ hle => hcert_tree C₀ hC₀ hC₀U hle)
    v hv hprim

/-! ## §3  Bundled Gate Structure and Conditional `LRC 18` Reduction (Theorem 1.1(c)) -/

/-- Bundled partitioned prime-gate hypothesis at `K = 18` for a prime `q ∈ P18_I_L5`, unifying
all three `K = 18` verification routes (`s0 = 18` pure-tree, `s0 = 17` hybrid census+tree, and
clean/block `sbdd4` routes). -/
def HybridPrimeGate18 (q : ℕ) : Prop :=
  ∃ (s0 Q0 : ℕ) (L_cens L_tree : Set (Finset ℕ)),
    325 ≤ Q0 ∧
    (∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → s0 < C.card → C.card ≤ 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_cens) ∧
    (∀ C₀ ∈ L_cens, C₀ ⊆ foldedUniv q → s0 < C₀.card → C₀.card ≤ 18 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w) ∧
    (∀ C : Finset ℕ, Search.IsMinCover (coveredTimes 18 q) C →
      C ⊆ foldedUniv q → C.card ≤ s0 → C.card ≤ 18 →
      ∃ a : ℤ, ¬ (q : ℤ) ∣ a ∧ C.image (fun x : ℕ => fold q (a * (x : ℤ))) ∈ L_tree) ∧
    (∀ C₀ ∈ L_tree, C₀ ⊆ foldedUniv q → C₀.card ≤ s0 → C₀.card ≤ 18 →
      ∀ F : Multiset ℕ, F.card = 18 - C₀.card → (∀ y ∈ F, y ∈ foldedUniv q) →
      ∃ e : ℕ, ∀ w : Fin 18 → ℤ, WitnessFree 18 (2 ^ e * q) w →
        foldClasses q w = C₀.val + F → Alt 18 q Q0 e w)

theorem prime_dvd_of_hybridPrimeGate18 {q : ℕ} (hq : q.Prime) (hq19 : 19 < q)
    (H : HypH 18) (hg : HybridPrimeGate18 q)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  obtain ⟨s0, Q0, L_cens, L_tree, hQ0, hL_cens, hcert_cens, hL_tree, hcert_tree⟩ := hg
  exact prime_dvd_of_hybrid_route_18 hq hq19 H hQ0 L_cens L_tree
    hL_cens hcert_cens hL_tree hcert_tree v hv hprim

/-- Direct prime-divisibility glue form of Theorem 1.1(c) (`B = 609.3`, `D18` discharged
unconditionally via `forced_lcm_dvd_prod_18` and `numeric18_I_L5`). -/
theorem lrc18_of_sieve_divisors
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 609.3)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P18_I_L5, q ∣ ∏ i, v i) :
    LRC 18 :=
  lrc_of_glue 18 609.3 D18 P18_I_L5.toFinset
    (fun q hq_mem =>
      let h := List.mem_toFinset.mp hq_mem
      ⟨P18_I_L5_prime q h, P18_I_L5_not_dvd q h⟩)
    hprod
    (fun _ hv _ => forced_lcm_dvd_prod_18 hv)
    (fun v hv hp q hq_mem => hq v hv hp q (List.mem_toFinset.mp hq_mem))
    numeric18_I_L5.le

/-- **Theorem 1.1(c) (`lrc18_of_sieve_and_routes`).**
End-to-end conditional `K = 18` reduction: assuming `HypH 18`, the input-set I product ceiling
`log ∏_i v_i < 609.3` on primitive counterexamples, and a partitioned prime-gate certificate
`HybridPrimeGate18 q` for each `q ∈ P18_I_L5` (`Q_18`), `LRC 18` holds.
(Both `D18 ∣ ∏_i v_i` and `Tight 18 Q0` for `Q0 ≥ 325` are proved unconditionally in the kernel.) -/
theorem lrc18_of_sieve_and_routes
    (H : HypH 18)
    (hprod : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 609.3)
    (hgates : ∀ q ∈ P18_I_L5, HybridPrimeGate18 q) :
    LRC 18 :=
  lrc18_of_sieve_divisors hprod fun v hv hprim q hq =>
    prime_dvd_of_hybridPrimeGate18 (P18_I_L5_prime q hq) (P18_I_L5_gt_19 q hq)
      H (hgates q hq) v hv hprim

end LonelyRunner
