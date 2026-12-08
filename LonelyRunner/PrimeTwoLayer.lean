module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.ForcedDivisors

@[expose] public section

/-!
# Prime-Count Layer Reduction and Two-Layer Equivalence (`PrimeTwoLayer.lean`)

Formalizes §4.1 (`04_prime_critical_split.tex`) and Theorem 1.3(a) (`thm:critical_split`):

1. **Modular Fiber Kill Sets (Lemma 4.1, `killSet_card_le_two`):**
   For prime `p`, `u > 0` with `¬ p ∣ u`, and `x : ℝ` (`a = ⌊u * x⌋`), the set of bad shifts
   `killSet p u x = {j : ZMod p | dist1 (u * (x + j.val) / p) < 1 / p}` is contained in
   `{-u⁻¹ * a, -u⁻¹ * (a + 1)}` and hence has cardinality `≤ 2`.

2. **Prime Filtering Descent (Lemma 4.2, `descent_light_layer`):**
   Barajas–Serra light-layer shift: if `|A| ≤ (p - 1) / 2` has `p`-adic valuation `s` and `t₀`
   clears all speeds in `C` (which are divisible by `p ^ (s + 1)`), some shift
   `t₀ + j / p ^ (s + 1)` (`j < p`) clears `A ∪ C` without assuming `LRC m` for any `m < p - 1`.

3. **Two-Layer Equivalence for `LRC (p - 1)` (Theorem 1.3(a), `lrc_pred_prime_iff_heavyPairs`):**
   * `unique_heavy_layer`: at most one valuation layer `V_h` of a `(p - 1)`-element set has size
     `≥ (p + 1) / 2`.
   * `hasLR_pred_prime_of_no_heavy_or_top_empty`: if every layer has size `≤ (p - 1) / 2`, or some
     layer has size `p - 1`, or a heavy layer has no elements strictly above it, then `V` clears
     `1 / p` unconditionally (zero `HypH` hypothesis).
   * `lrc_pred_prime_iff_heavyPairs`: for every prime `p ≥ 5`, `LRC (p - 1)` holds if and only if
     every heavy pair `(U, W)` admits `x : ℝ` and `j : ℤ` clearing `W` at `x` and `U` at
     `(x + j) / p`.
-/

namespace LonelyRunner

/-! ## §1  Modular Fiber Kill Sets (Lemma 4.1) -/

/-- Bad residue shifts `E_u(x) = {j ∈ ZMod p : dist1 (u * (x + j.val) / p) < 1 / p}`. -/
noncomputable def killSet (p : ℕ) [NeZero p] (u : ℕ) (x : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter fun j : ZMod p =>
    dist1 ((u : ℝ) * (x + (j.val : ℝ)) / (p : ℝ)) < 1 / (p : ℝ)

theorem mem_killSet {p : ℕ} [NeZero p] {u : ℕ} {x : ℝ} {j : ZMod p} :
    j ∈ killSet p u x ↔ dist1 ((u : ℝ) * (x + (j.val : ℝ)) / (p : ℝ)) < 1 / (p : ℝ) := by
  simp [killSet]

/-- `dist1 (u * (x + j) / p)` depends only on `j mod p` (for `p > 0`). -/
theorem dist1_fiber_congr {p u : ℕ} (hp : 0 < p) (x : ℝ) {j₁ j₂ : ℤ}
    (hmod : (j₁ : ZMod p) = (j₂ : ZMod p)) :
    dist1 ((u : ℝ) * (x + (j₁ : ℝ)) / (p : ℝ)) =
      dist1 ((u : ℝ) * (x + (j₂ : ℝ)) / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hdvd : (p : ℤ) ∣ j₁ - j₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hj₁ : (j₁ : ℝ) = (j₂ : ℝ) + (p : ℝ) * (k : ℝ) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at h1
    linarith
  have heq : (u : ℝ) * (x + (j₁ : ℝ)) / (p : ℝ) =
      (u : ℝ) * (x + (j₂ : ℝ)) / (p : ℝ) + (((u : ℤ) * k : ℤ) : ℝ) := by
    rw [hj₁]
    push_cast
    field_simp
    ring
  rw [heq, dist1_add_int]

/-- **Lemma 4.1(a) (`dist1_fiber_lt_iff`).**
Exact characterization of `dist1 (u * (x + j) / p) < 1 / p` (`p > 0`, `a = ⌊u * x⌋`):
holds iff `(u : ZMod p) * j + a = 0`, or `u * x ≠ a` and `(u : ZMod p) * j + a = -1`. -/
theorem dist1_fiber_lt_iff {p u : ℕ} (hp : 0 < p) (x : ℝ) (j : ℤ) :
    dist1 ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ)) < 1 / (p : ℝ) ↔
      ((u : ZMod p) * (j : ZMod p) + (⌊(u : ℝ) * x⌋ : ZMod p) = 0) ∨
      ((u : ℝ) * x ≠ (⌊(u : ℝ) * x⌋ : ℝ) ∧
        (u : ZMod p) * (j : ZMod p) + (⌊(u : ℝ) * x⌋ : ZMod p) = -1) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set a : ℤ := ⌊(u : ℝ) * x⌋
  set f : ℝ := (u : ℝ) * x - (a : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f < 1 := by
    dsimp only [f, a]
    linarith [Int.lt_floor_add_one ((u : ℝ) * x)]
  have hux : (u : ℝ) * x = (a : ℝ) + f := by dsimp only [f]; ring
  constructor
  · intro hlt
    set z : ℤ := round ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ))
    have habs : |(u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ)| < 1 / (p : ℝ) := hlt
    have hmul : |(u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)| < 1 := by
      have h1 := mul_lt_mul_of_pos_left habs hpR
      rw [mul_one_div_cancel hpR.ne'] at h1
      have heq : (p : ℝ) * |(u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ)| =
          |(u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)| := by
        calc (p : ℝ) * |(u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ)|
            = |(p : ℝ)| * |(u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ)| := by
                rw [abs_of_pos hpR]
          _ = |(p : ℝ) * ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ))| := (abs_mul _ _).symm
          _ = |(u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)| := by
                congr 1; field_simp
      rwa [heq] at h1
    set N : ℤ := (u : ℤ) * j + a - (p : ℤ) * z
    have hNf : (u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ) = (N : ℝ) + f := by
      dsimp only [N]
      rw [mul_add, hux]
      push_cast
      ring
    rw [hNf, abs_lt] at hmul
    obtain ⟨hlo, hhi⟩ := hmul
    have hN_le : N ≤ 0 := by
      by_contra hgt
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ N)
      linarith
    have hN_ge : -1 ≤ N := by
      by_contra hlt'
      have h2 : (N : ℝ) ≤ -2 := by exact_mod_cast (by omega : N ≤ -2)
      linarith
    have hN_cases : N = 0 ∨ N = -1 := by omega
    rcases hN_cases with hN0 | hNm1
    · left
      have hdvd : (p : ℤ) ∣ (u : ℤ) * j + a := ⟨z, by dsimp only [N] at hN0; linarith⟩
      have hz0 : (((u : ℤ) * j + a : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      simpa using hz0
    · right
      have hf_pos : 0 < f := by
        have hNR : (N : ℝ) = -1 := by exact_mod_cast hNm1
        linarith
      refine ⟨by linarith, ?_⟩
      have hdvd : (p : ℤ) ∣ (u : ℤ) * j + a + 1 := ⟨z, by dsimp only [N] at hNm1; linarith⟩
      have hz0 : (((u : ℤ) * j + a + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      push_cast at hz0
      exact eq_neg_of_add_eq_zero_left hz0
  · intro hcond
    have hex : ∃ z : ℤ, |(u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)| < 1 := by
      rcases hcond with h0 | ⟨hne, hm1⟩
      · have hz0 : (((u : ℤ) * j + a : ℤ) : ZMod p) = 0 := by simpa using h0
        obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0
        refine ⟨z, ?_⟩
        have heq : (u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ) = f := by
          have hzR : ((u : ℤ) * j + a : ℝ) = (p : ℝ) * (z : ℝ) := by exact_mod_cast hz
          push_cast at hzR
          rw [mul_add, hux]
          linarith
        rw [heq, abs_lt]
        exact ⟨by linarith, hf1⟩
      · have hf_pos : 0 < f := lt_of_le_of_ne hf0 (fun h => hne (by linarith))
        have hz0 : (((u : ℤ) * j + a + 1 : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hm1, neg_add_cancel]
        obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0
        refine ⟨z, ?_⟩
        have heq : (u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ) = f - 1 := by
          have hzR : ((u : ℤ) * j + a + 1 : ℝ) = (p : ℝ) * (z : ℝ) := by exact_mod_cast hz
          push_cast at hzR
          rw [mul_add, hux]
          linarith
        rw [heq, abs_lt]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz⟩ := hex
    calc dist1 ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ))
        ≤ |(u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ)| := dist1_le_abs_sub_int _ z
      _ = |(u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)| / (p : ℝ) := by
          have hsub : (u : ℝ) * (x + (j : ℝ)) / (p : ℝ) - (z : ℝ) =
              ((u : ℝ) * (x + (j : ℝ)) - (p : ℝ) * (z : ℝ)) / (p : ℝ) := by field_simp
          rw [hsub, abs_div, abs_of_pos hpR]
      _ < 1 / (p : ℝ) := div_lt_div_of_pos_right hz hpR

/-- **Lemma 4.1 (`killSet_card_le_two`).**
For prime `p` and `u` not divisible by `p`, `|killSet p u x| ≤ 2` for every `x : ℝ`. -/
theorem killSet_card_le_two {p : ℕ} [NeZero p] {u : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ u) (x : ℝ) :
    (killSet p u x).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h0
    exact hnd ((ZMod.natCast_eq_zero_iff u p).mp h0)
  set a : ZMod p := (⌊(u : ℝ) * x⌋ : ZMod p)
  set j₁ : ZMod p := -(u : ZMod p)⁻¹ * a
  set j₂ : ZMod p := -(u : ZMod p)⁻¹ * (a + 1)
  have hsub : killSet p u x ⊆ {j₁, j₂} := by
    intro j hj
    rw [mem_killSet] at hj
    have hj' := (dist1_fiber_lt_iff hp.pos x (j.val : ℤ)).mp hj
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hj'
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hj' with h0 | ⟨_, hm1⟩
    · left
      have hmul : (u : ZMod p) * j = -a := eq_neg_of_add_eq_zero_left h0
      calc j = (u : ZMod p)⁻¹ * ((u : ZMod p) * j) := by rw [inv_mul_cancel_left₀ hu0]
        _ = (u : ZMod p)⁻¹ * (-a) := by rw [hmul]
        _ = j₁ := by dsimp only [j₁]; ring
    · right
      have hmul : (u : ZMod p) * j = -(a + 1) := by
        have h1 : (u : ZMod p) * j + (a + 1) = 0 := by linear_combination hm1
        exact eq_neg_of_add_eq_zero_left h1
      calc j = (u : ZMod p)⁻¹ * ((u : ZMod p) * j) := by rw [inv_mul_cancel_left₀ hu0]
        _ = (u : ZMod p)⁻¹ * (-(a + 1)) := by rw [hmul]
        _ = j₂ := by dsimp only [j₂]; ring
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le j₁ {j₂})

/-! ## §2  Prime Filtering Descent (Lemma 4.2) -/

private theorem coprime_div_pow_factorization {p a s : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hval : a.factorization p = s) :
    p ^ s * (a / p ^ s) = a ∧ ¬ p ∣ (a / p ^ s) := by
  have hdvd : p ^ s ∣ a := by
    rw [← hval]
    exact Nat.ordProj_dvd a p
  refine ⟨Nat.mul_div_cancel' hdvd, ?_⟩
  intro hpd
  obtain ⟨k, hk⟩ := hpd
  have hps1 : p ^ (s + 1) ∣ a := ⟨k, by
    calc a = p ^ s * (a / p ^ s) := (Nat.mul_div_cancel' hdvd).symm
      _ = p ^ s * (p * k) := by rw [hk]
      _ = p ^ (s + 1) * k := by rw [pow_succ]; ring⟩
  have hle : s + 1 ≤ a.factorization p :=
    (hp.pow_dvd_iff_le_factorization ha.ne').mp hps1
  omega

/-- **Lemma 4.2 (`descent_light_layer`, Prime filtering descent).**
Let `p` be prime, `s ≥ 0`, `A` be a finite set of positive integers with `ν_p(a) = s` and
`|A| ≤ (p - 1) / 2`, and `C` be a finite set of integers divisible by `p ^ (s + 1)`.
If `t₀` clears `C` at threshold `1 / p`, then there exists `j < p` such that
`t₁ = t₀ + j / p ^ (s + 1)` clears `A ∪ C` at threshold `1 / p`. -/
theorem descent_light_layer {p s : ℕ} (hp : p.Prime)
    {A C : Finset ℕ}
    (hA_pos : ∀ a ∈ A, 0 < a)
    (hA_val : ∀ a ∈ A, a.factorization p = s)
    (hA_card : A.card ≤ (p - 1) / 2)
    (hC_dvd : ∀ c ∈ C, p ^ (s + 1) ∣ c)
    {t₀ : ℝ} (ht₀ : ∀ c ∈ C, 1 / (p : ℝ) ≤ dist1 (t₀ * (c : ℝ))) :
    ∃ j < p, ∀ v ∈ A ∪ C,
      1 / (p : ℝ) ≤ dist1 ((t₀ + (j : ℝ) / ((p : ℝ) ^ (s + 1))) * (v : ℝ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set y : ℝ := (p : ℝ) ^ (s + 1) * t₀
  set Bad : Finset (ZMod p) := A.biUnion fun a => killSet p (a / p ^ s) y
  have hBad_lt : Bad.card < (Finset.univ : Finset (ZMod p)).card := by
    calc Bad.card
        ≤ ∑ a ∈ A, (killSet p (a / p ^ s) y).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hnd := (coprime_div_pow_factorization hp (hA_pos a ha) (hA_val a ha)).2
          exact killSet_card_le_two hp hnd y
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 hA_card
      _ < p := by
          have hp2 := hp.two_le
          omega
      _ = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
  have hex : ∃ j₀ : ZMod p, j₀ ∉ Bad := by
    by_contra hall
    push Not at hall
    have huniv : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀.val, j₀.val_lt, fun v hv => ?_⟩
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rcases Finset.mem_union.mp hv with hvA | hvC
  · obtain ⟨hmul, _⟩ := coprime_div_pow_factorization hp (hA_pos v hvA) (hA_val v hvA)
    set u : ℕ := v / p ^ s
    have hj_not : j₀ ∉ killSet p u y := fun hm => hj₀ (Finset.mem_biUnion.mpr ⟨v, hvA, hm⟩)
    rw [mem_killSet, not_lt] at hj_not
    have heq : (t₀ + (j₀.val : ℝ) / ((p : ℝ) ^ (s + 1))) * (v : ℝ) =
        (u : ℝ) * (y + (j₀.val : ℝ)) / (p : ℝ) := by
      have hvR : (v : ℝ) = (p : ℝ) ^ s * (u : ℝ) := by exact_mod_cast hmul.symm
      rw [hvR]
      dsimp only [y]
      rw [pow_succ]
      field_simp
    rwa [heq]
  · obtain ⟨m, hm⟩ := hC_dvd v hvC
    have heq : (t₀ + (j₀.val : ℝ) / ((p : ℝ) ^ (s + 1))) * (v : ℝ) =
        t₀ * (v : ℝ) + (((j₀.val * m : ℕ) : ℤ) : ℝ) := by
      have hvR : (v : ℝ) = (p : ℝ) ^ (s + 1) * (m : ℝ) := by exact_mod_cast hm
      conv_lhs => rw [hvR]
      push_cast
      rw [hvR]
      field_simp
    rw [heq, dist1_add_int]
    exact ht₀ v hvC

/-! ## §3  Multi-Layer Descent and Two-Layer Equivalence (Theorem 1.3(a)) -/

/-- `p`-adic valuation layer `V_h = {v ∈ V : ν_p(v) = h}` of a finite set `V ⊆ ℕ`. -/
def pLayer (p : ℕ) (V : Finset ℕ) (h : ℕ) : Finset ℕ :=
  V.filter fun v => v.factorization p = h

/-- Downward induction across `0 ≤ s < h`: if every layer below `h` has size `≤ (p - 1) / 2` and
`t_h` clears `{v ∈ V : h ≤ ν_p(v)}`, then `V` admits a `1 / p`-lonely time. -/
theorem descent_below_layer {p : ℕ} (hp : p.Prime) {V : Finset ℕ} (hV_pos : ∀ v ∈ V, 0 < v) :
    ∀ (h : ℕ) {t_h : ℝ},
      (∀ s < h, (pLayer p V s).card ≤ (p - 1) / 2) →
      (∀ v ∈ V, h ≤ v.factorization p → 1 / (p : ℝ) ≤ dist1 (t_h * (v : ℝ))) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / (p : ℝ) ≤ dist1 (t * (v : ℝ))
  | 0, t_0, _, ht_0 => ⟨t_0, fun v hv => ht_0 v hv (Nat.zero_le _)⟩
  | s + 1, t_succ, hlight, ht_succ => by
    set C : Finset ℕ := V.filter fun v => s + 1 ≤ v.factorization p
    have hC_dvd : ∀ c ∈ C, p ^ (s + 1) ∣ c := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcV, hval⟩
      exact (hp.pow_dvd_iff_le_factorization (hV_pos c hcV).ne').mpr hval
    have ht_C : ∀ c ∈ C, 1 / (p : ℝ) ≤ dist1 (t_succ * (c : ℝ)) := fun c hc =>
      ht_succ c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
    have hA_pos : ∀ a ∈ pLayer p V s, 0 < a := fun a ha =>
      hV_pos a (Finset.mem_filter.mp ha).1
    have hA_val : ∀ a ∈ pLayer p V s, a.factorization p = s := fun a ha =>
      (Finset.mem_filter.mp ha).2
    obtain ⟨j, _, hj⟩ := descent_light_layer hp hA_pos hA_val
      (hlight s (Nat.lt_succ_self s)) hC_dvd ht_C
    refine descent_below_layer hp hV_pos s
      (fun r hr => hlight r (Nat.lt_succ_of_lt hr))
      (t_h := t_succ + (j : ℝ) / ((p : ℝ) ^ (s + 1))) fun v hv hle => ?_
    rcases eq_or_lt_of_le hle with heq | hgt
    · exact hj v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, heq.symm⟩))
    · exact hj v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hgt⟩))

/-- **Theorem 1.3(a), uniqueness of a heavy layer (`unique_heavy_layer`).**
In any set `V` of size `≤ p - 1` (`p ≥ 3` odd), at most one `h` satisfies
`(p + 1) / 2 ≤ (pLayer p V h).card`. -/
theorem unique_heavy_layer {p : ℕ} (hp3 : 3 ≤ p) {V : Finset ℕ} (hV : V.card ≤ p - 1)
    {h₁ h₂ : ℕ} (hh₁ : (p + 1) / 2 ≤ (pLayer p V h₁).card)
    (hh₂ : (p + 1) / 2 ≤ (pLayer p V h₂).card) :
    h₁ = h₂ := by
  by_contra hne
  have hdisj : Disjoint (pLayer p V h₁) (pLayer p V h₂) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have e₁ := (Finset.mem_filter.mp hv₁).2
    have e₂ := (Finset.mem_filter.mp hv₂).2
    exact hne (e₁.symm.trans e₂)
  have hsub : pLayer p V h₁ ∪ pLayer p V h₂ ⊆ V :=
    Finset.union_subset (Finset.filter_subset _ V) (Finset.filter_subset _ V)
  have hcard : (pLayer p V h₁).card + (pLayer p V h₂).card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

/-- **Theorem 1.3(a), unconditional light / single-layer / top-empty clearance.**
For any odd prime `p` and `(p - 1)`-element set `V` of positive integers, if either
(i) every layer `V_h` has size `≤ (p - 1) / 2`,
(ii) some layer `V_h` has size `p - 1`, or
(iii) some layer `V_h` has size `≥ (p + 1) / 2` and no element of `V` has `ν_p(v) > h`,
then `∃ t : ℝ, ∀ v ∈ V, 1 / p ≤ dist1 (t * v)` (without assuming `HypH`). -/
theorem hasLR_pred_prime_of_no_heavy_or_top_empty {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {V : Finset ℕ} (hcard : V.card = p - 1) (hpos : ∀ v ∈ V, 0 < v)
    (hcases :
      (∀ h : ℕ, (pLayer p V h).card ≤ (p - 1) / 2) ∨
      (∃ h : ℕ, (pLayer p V h).card = p - 1) ∨
      (∃ h : ℕ, (p + 1) / 2 ≤ (pLayer p V h).card ∧ ∀ v ∈ V, v.factorization p ≤ h)) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / (p : ℝ) ≤ dist1 (t * (v : ℝ)) := by
  have htop_helper : ∀ h : ℕ, (p + 1) / 2 ≤ (pLayer p V h).card →
      (∀ v ∈ V, v.factorization p ≤ h) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / (p : ℝ) ≤ dist1 (t * (v : ℝ)) := by
    intro h hheavy htop
    have hlight : ∀ s < h, (pLayer p V s).card ≤ (p - 1) / 2 := by
      intro s hs
      have hdisj : Disjoint (pLayer p V s) (pLayer p V h) := by
        rw [Finset.disjoint_left]
        intro v hvs hvh
        have es := (Finset.mem_filter.mp hvs).2
        have eh := (Finset.mem_filter.mp hvh).2
        omega
      have hsub : pLayer p V s ∪ pLayer p V h ⊆ V :=
        Finset.union_subset (Finset.filter_subset _ V) (Finset.filter_subset _ V)
      have hsum : (pLayer p V s).card + (pLayer p V h).card ≤ V.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      omega
    refine descent_below_layer hp hpos h (t_h := 1 / ((p : ℝ) ^ (h + 1))) hlight ?_
    intro v hv hge
    have hval : v.factorization p = h := le_antisymm (htop v hv) hge
    obtain ⟨hmul, hnd⟩ := coprime_div_pow_factorization hp (hpos v hv) hval
    set u : ℕ := v / p ^ h
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have heq : (1 / ((p : ℝ) ^ (h + 1))) * (v : ℝ) = (u : ℝ) / (p : ℝ) := by
      have hvR : (v : ℝ) = (p : ℝ) ^ h * (u : ℝ) := by exact_mod_cast hmul.symm
      rw [hvR, pow_succ]
      field_simp
    rw [heq]
    exact dist1_div_ge_of_not_dvd hp.pos hnd
  rcases hcases with hall_light | ⟨h, hfull⟩ | ⟨h, hheavy, htop⟩
  · set Hmax : ℕ := V.sup (fun v => v.factorization p) + 1
    refine descent_below_layer hp hpos Hmax (t_h := 0) (fun s _ => hall_light s) ?_
    intro v hv hge
    have hle : v.factorization p ≤ V.sup (fun w => w.factorization p) :=
      Finset.le_sup (f := fun w => w.factorization p) hv
    omega
  · have heq : pLayer p V h = V :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ V) (by omega)
    refine htop_helper h (by omega) fun v hv => ?_
    rw [← heq] at hv
    exact ((Finset.mem_filter.mp hv).2).le
  · exact htop_helper h hheavy htop

/-- Heavy pair `(U, W)` at prime `p` (Theorem 1.3(a)):
`U ⊆ ℤ_{>0} \ pℤ` and `W ⊆ ℤ_{>0}` with `(p + 1) / 2 ≤ |U| ≤ p - 2` and
`1 ≤ |W| ≤ p - 1 - |U|`. -/
def IsHeavyPair (p : ℕ) (U W : Finset ℕ) : Prop :=
  (∀ u ∈ U, 0 < u ∧ ¬ p ∣ u) ∧
  (∀ w ∈ W, 0 < w) ∧
  (p + 1) / 2 ≤ U.card ∧
  U.card ≤ p - 2 ∧
  1 ≤ W.card ∧
  W.card ≤ p - 1 - U.card

/-- **Theorem 1.3(a) (`lrc_pred_prime_iff_heavyPairs`, Prime-count two-layer equivalence).**
For every prime `p ≥ 5`, `LRC (p - 1)` holds if and only if for every heavy pair `(U, W)`,
there exist `x : ℝ` and `j : ℤ` clearing `W` at `x` and `U` at `(x + j) / p`. -/
theorem lrc_pred_prime_iff_heavyPairs {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    LRC (p - 1) ↔
      ∀ U W : Finset ℕ, IsHeavyPair p U W →
        ∃ (x : ℝ) (j : ℤ),
          (∀ w ∈ W, 1 / (p : ℝ) ≤ dist1 ((w : ℝ) * x)) ∧
          (∀ u ∈ U, 1 / (p : ℝ) ≤ dist1 ((u : ℝ) * (x + (j : ℝ)) / (p : ℝ))) := by
  classical
  have hp3 : 3 ≤ p := by omega
  have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  constructor
  · -- Forward (`LRC (p - 1) →` every heavy pair clears): pad `U ∪ pW` to `p - 1` speeds.
    intro hLRC U W ⟨hU, hW, hU_lo, hU_hi, hW_lo, hW_hi⟩
    set pW : Finset ℕ := W.image (fun w => p * w)
    have hpW_card : pW.card = W.card :=
      Finset.card_image_of_injective W (mul_right_injective₀ hp.ne_zero)
    have hdisj_UW : Disjoint U pW := by
      rw [Finset.disjoint_left]
      intro v hvU hvpW
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvpW
      exact (hU (p * w) hvU).2 ⟨w, rfl⟩
    set r : ℕ := p - 1 - (U.card + W.card)
    set M : ℕ := U.sup id + 1
    set Pad : Finset ℕ := (Finset.range r).image (fun k => p * (M + k) + 1)
    have hPad_inj : Function.Injective (fun k : ℕ => p * (M + k) + 1) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have h1 : p * (M + k₁) = p * (M + k₂) := by omega
      have h2 : M + k₁ = M + k₂ := mul_left_cancel₀ hp.ne_zero h1
      omega
    have hPad_card : Pad.card = r := by
      rw [Finset.card_image_of_injective _ hPad_inj, Finset.card_range]
    have hdisj_UPad : Disjoint U Pad := by
      rw [Finset.disjoint_left]
      intro v hvU hvPad
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hvPad
      have hv_le : v ≤ U.sup id := Finset.le_sup (f := id) hvU
      have hv_gt : U.sup id < p * (M + k) + 1 := by
        have h1 : M ≤ M + k := Nat.le_add_right M k
        have h2 : 1 * (M + k) ≤ p * (M + k) := Nat.mul_le_mul_right _ hp.pos
        dsimp only [M] at h2 ⊢
        omega
      omega
    have hdisj_pWPad : Disjoint pW Pad := by
      rw [Finset.disjoint_left]
      intro v hvpW hvPad
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvpW
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hvPad
      have hmod : (p * (M + k) + 1) % p = 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
      rw [hk, Nat.mul_mod_right] at hmod
      omega
    set V : Finset ℕ := (U ∪ pW) ∪ Pad
    have hV_card : V.card = p - 1 := by
      have hd2 : Disjoint (U ∪ pW) Pad := Finset.disjoint_union_left.mpr ⟨hdisj_UPad, hdisj_pWPad⟩
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hdisj_UW,
        hpW_card, hPad_card]
      omega
    have hV_pos : ∀ v ∈ V, 0 < v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | hPad
      · rcases Finset.mem_union.mp h1 with hvU | hvpW
        · exact (hU v hvU).1
        · obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hvpW
          exact Nat.mul_pos hp.pos (hW w hwW)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hPad
        omega
    obtain ⟨t, ht⟩ := hLRC V hV_card hV_pos
    refine ⟨(p : ℝ) * t, 0, ?_, ?_⟩
    · intro w hwW
      have hmem : p * w ∈ V :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwW))
      have htw := ht (p * w) hmem
      rw [hp_cast] at htw
      have heq : (w : ℝ) * ((p : ℝ) * t) = t * ((p * w : ℕ) : ℝ) := by push_cast; ring
      rwa [heq]
    · intro u huU
      have hmem : u ∈ V := Finset.mem_union_left _ (Finset.mem_union_left _ huU)
      have htu := ht u hmem
      rw [hp_cast] at htu
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have heq : (u : ℝ) * ((p : ℝ) * t + ((0 : ℤ) : ℝ)) / (p : ℝ) = t * (u : ℝ) := by
        push_cast
        field_simp
        ring
      rwa [heq]
  · -- Backward: if every heavy pair clears, `LRC (p - 1)` holds!
    intro hHeavy V hV_card hV_pos
    rw [hp_cast]
    by_cases hex_heavy : ∃ h : ℕ, (p + 1) / 2 ≤ (pLayer p V h).card
    · obtain ⟨h, hheavy⟩ := hex_heavy
      set V_gt : Finset ℕ := V.filter fun v => h + 1 ≤ v.factorization p
      by_cases hgt_empty : V_gt = ∅
      · refine hasLR_pred_prime_of_no_heavy_or_top_empty hp hp3 hV_card hV_pos
          (Or.inr (Or.inr ⟨h, hheavy, fun v hv => ?_⟩))
        by_contra hlt
        have hmem : v ∈ V_gt := Finset.mem_filter.mpr ⟨hv, by omega⟩
        rw [hgt_empty] at hmem
        exact Finset.notMem_empty v hmem
      · obtain ⟨v_top, hv_top⟩ := Finset.nonempty_iff_ne_empty.mpr hgt_empty
        -- Partition `V` into `< h`, `= h`, and `≥ h + 1`
        set U : Finset ℕ := (pLayer p V h).image (fun v => v / p ^ h)
        set W : Finset ℕ := V_gt.image (fun v => v / p ^ (h + 1))
        have hU_inj : Set.InjOn (fun v : ℕ => v / p ^ h) (pLayer p V h : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          have e₁ := (coprime_div_pow_factorization hp
            (hV_pos v₁ (Finset.mem_filter.mp hv₁).1) (Finset.mem_filter.mp hv₁).2).1
          have e₂ := (coprime_div_pow_factorization hp
            (hV_pos v₂ (Finset.mem_filter.mp hv₂).1) (Finset.mem_filter.mp hv₂).2).1
          rw [← e₁, ← e₂, heq]
        have hW_inj : Set.InjOn (fun v : ℕ => v / p ^ (h + 1)) (V_gt : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          have hd₁ : p ^ (h + 1) ∣ v₁ :=
            (hp.pow_dvd_iff_le_factorization
              (hV_pos v₁ (Finset.mem_filter.mp hv₁).1).ne').mpr (Finset.mem_filter.mp hv₁).2
          have hd₂ : p ^ (h + 1) ∣ v₂ :=
            (hp.pow_dvd_iff_le_factorization
              (hV_pos v₂ (Finset.mem_filter.mp hv₂).1).ne').mpr (Finset.mem_filter.mp hv₂).2
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
        have hU_card : U.card = (pLayer p V h).card := Finset.card_image_of_injOn hU_inj
        have hW_card : W.card = V_gt.card := Finset.card_image_of_injOn hW_inj
        have hdisj_h_gt : Disjoint (pLayer p V h) V_gt := by
          rw [Finset.disjoint_left]
          intro v hvh hvgt
          have eh := (Finset.mem_filter.mp hvh).2
          have egt := (Finset.mem_filter.mp hvgt).2
          omega
        have hsum_UW : U.card + W.card ≤ p - 1 := by
          rw [hU_card, hW_card, ← Finset.card_union_of_disjoint hdisj_h_gt, ← hV_card]
          exact Finset.card_le_card
            (Finset.union_subset (Finset.filter_subset _ V) (Finset.filter_subset _ V))
        have hW_ge1 : 1 ≤ W.card := by
          rw [hW_card]
          exact Finset.one_le_card.mpr ⟨v_top, hv_top⟩
        have hHP : IsHeavyPair p U W := by
          refine ⟨?_, ?_, by omega, by omega, hW_ge1, by omega⟩
          · intro u hu
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨hmul, hnd⟩ := coprime_div_pow_factorization hp
              (hV_pos v (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2
            have hu_pos : 0 < v / p ^ h := by
              rcases Nat.eq_zero_or_pos (v / p ^ h) with h0 | hpos
              · rw [h0, mul_zero] at hmul
                exact absurd hmul.symm (hV_pos v (Finset.mem_filter.mp hv).1).ne'
              · exact hpos
            exact ⟨hu_pos, hnd⟩
          · intro w hw
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            have hdvd : p ^ (h + 1) ∣ v :=
              (hp.pow_dvd_iff_le_factorization
                (hV_pos v (Finset.mem_filter.mp hv).1).ne').mpr (Finset.mem_filter.mp hv).2
            have hmul := Nat.mul_div_cancel' hdvd
            rcases Nat.eq_zero_or_pos (v / p ^ (h + 1)) with h0 | hpos
            · rw [h0, mul_zero] at hmul
              exact absurd hmul.symm (hV_pos v (Finset.mem_filter.mp hv).1).ne'
            · exact hpos
        obtain ⟨x, j, hxW, hxU⟩ := hHeavy U W hHP
        have hlight : ∀ s < h, (pLayer p V s).card ≤ (p - 1) / 2 := by
          intro s hs
          have hdisj : Disjoint (pLayer p V s) (pLayer p V h) := by
            rw [Finset.disjoint_left]
            intro v hvs hvh
            have es := (Finset.mem_filter.mp hvs).2
            have eh := (Finset.mem_filter.mp hvh).2
            omega
          have hsum : (pLayer p V s).card + (pLayer p V h).card ≤ V.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ V) (Finset.filter_subset _ V))
          omega
        refine descent_below_layer hp hV_pos h
          (t_h := (x + (j : ℝ)) / ((p : ℝ) ^ (h + 1))) hlight ?_
        intro v hv hge
        have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hv_mem : v ∈ pLayer p V h := Finset.mem_filter.mpr ⟨hv, heq.symm⟩
          have hu_mem : v / p ^ h ∈ U := Finset.mem_image_of_mem _ hv_mem
          obtain ⟨hmul, _⟩ := coprime_div_pow_factorization hp (hV_pos v hv) heq.symm
          have hrew : ((x + (j : ℝ)) / ((p : ℝ) ^ (h + 1))) * (v : ℝ) =
              ((v / p ^ h : ℕ) : ℝ) * (x + (j : ℝ)) / (p : ℝ) := by
            have hvR : (v : ℝ) = (p : ℝ) ^ h * ((v / p ^ h : ℕ) : ℝ) := by
              exact_mod_cast hmul.symm
            rw [hvR, pow_succ]
            field_simp
          rw [hrew]
          exact hxU _ hu_mem
        · have hv_mem : v ∈ V_gt := Finset.mem_filter.mpr ⟨hv, hgt⟩
          have hw_mem : v / p ^ (h + 1) ∈ W := Finset.mem_image_of_mem _ hv_mem
          have hdvd : p ^ (h + 1) ∣ v :=
            (hp.pow_dvd_iff_le_factorization (hV_pos v hv).ne').mpr hgt
          have hmul := Nat.mul_div_cancel' hdvd
          set w : ℕ := v / p ^ (h + 1)
          have hrew : ((x + (j : ℝ)) / ((p : ℝ) ^ (h + 1))) * (v : ℝ) =
              (w : ℝ) * x + (((w : ℤ) * j : ℤ) : ℝ) := by
            have hvR : (v : ℝ) = (p : ℝ) ^ (h + 1) * (w : ℝ) := by exact_mod_cast hmul.symm
            rw [hvR]
            push_cast
            field_simp
          rw [hrew, dist1_add_int]
          exact hxW w hw_mem
    · refine hasLR_pred_prime_of_no_heavy_or_top_empty hp hp3 hV_card hV_pos (Or.inl fun h => ?_)
      have hnot : ¬ (p + 1) / 2 ≤ (pLayer p V h).card := fun hh => hex_heavy ⟨h, hh⟩
      omega

end LonelyRunner
