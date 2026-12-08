module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Shift
public import LonelyRunner.SmallLRC
public import LonelyRunner.BoundedLRC
public import LonelyRunner.Level1Cover
public import LonelyRunner.UpTo15.Level1Bridge

@[expose] public section

/-!
# Crossing the `2K` Barrier via Signed-Class Doubling Orbits (`BoundedBeyond2K.lean`)

Formalizes §5 (`05_bounded_beyond_2k.tex`) and Theorem 1.4(a)–(c) (`thm:beyond_2k`):

1. **Lemma 5.1 (`bad_perturbed_iff` and `bad_unperturbed_iff`):**
   Exact modular characterization of `dist1 (t * v) < 1 / N` for `t = a / D + s / (N * D)`
   (`D = 2 * N + c`, `1 ≤ c ≤ N - 1`, `IsCoprime a D`, `a * x ≡ 1 [ZMOD D]`, `s ≥ 0`,
   `v ∈ [1, 2 * N]`).

2. **Lemma 5.2 (`blockerSet` and `bad_singleton_shift`):**
   Singleton boundary shift `t = a / D + c / (y * N * D)` (`a * y ≡ 2 [ZMOD D]`): achieves
   `dist1 (t * y) = 1 / N` while confining all bad speeds in `[1, 2 * N]` outside `{±x, -y} mod D`
   to the explicit blocker set `blockerSet N c y`.

3. **Theorem 1.4(c) (`hasLR_of_prime_offset` and `hasLR_of_prime_offset_explicit`):**
   Whenever `1 ≤ c`, `3 * c ≤ K + 1`, and `D = 2 * (K + 1) + c` is prime, every `K`-element subset
   `V ⊆ [1, 2 * (K + 1) - 2 * c + 2]` clears `1 / (K + 1)` at a rational witness of the form
   `a / D` or `a / D + c / (y * (K + 1) * D)`.

4. **Theorem 1.4(a) (`hasLR_of_two_mul_add_three_prime`):**
   Specialization at `c = 1`: whenever `(2 * K + 3).Prime`, every `K`-element subset
   `V ⊆ [1, 2 * K + 2]` clears `1 / (K + 1)`.

5. **Theorem 1.4(b) (`hasLR_punctured_triple_box`):**
   Whenever `(2 * K + 3).Prime`, every `K`-element subset `V ⊆ [1, 3 * K + 2] \ {2 * K + 3}` clears
   `1 / (K + 1)`, and when `(K + 1).Prime` as well, every `K`-element subset
   `V ⊆ [1, 3 * K + 3] \ {2 * K + 3}` clears `1 / (K + 1)`.
-/

namespace LonelyRunner

/-! ## §1  Bad Sets of Perturbed Prime-Grid Times (Lemma 5.1) -/

/-- **Lemma 5.1 (`bad_perturbed_iff`).**
Let `N ≥ 3`, `1 ≤ c ≤ N - 1`, `D = 2 * N + c`, `a : ℤ` coprime to `D`, and `x ∈ [1, D - 1]` with
`a * x ≡ 1 [ZMOD D]`. For `s ≥ 0`, `t = a / D + s / (N * D)`, and `1 ≤ v ≤ 2 * N`,
`dist1 (t * v) < 1 / N` holds iff one of conditions (1)–(5) holds. -/
theorem bad_perturbed_iff {N c x v : ℕ} {a : ℤ} {s : ℝ}
    (hN : 3 ≤ N) (hc1 : 1 ≤ c) (hcN : c ≤ N - 1)
    (hcop : IsCoprime a (((2 * N + c : ℕ) : ℤ)))
    (_hx1 : 1 ≤ x) (_hxD : x ≤ 2 * N + c - 1)
    (hax : a * (x : ℤ) ≡ 1 [ZMOD (((2 * N + c : ℕ) : ℤ))])
    (hs : 0 ≤ s) (hv1 : 1 ≤ v) (hv2N : v ≤ 2 * N) :
    let D : ℕ := 2 * N + c
    let t : ℝ := (a : ℝ) / (D : ℝ) + s / ((N : ℝ) * (D : ℝ))
    dist1 (t * (v : ℝ)) < 1 / (N : ℝ) ↔
      ((v : ℤ) ≡ 2 * (x : ℤ) [ZMOD (D : ℤ)] ∧ (v : ℝ) * s < (c : ℝ)) ∨
      ((v : ℤ) ≡ (x : ℤ) [ZMOD (D : ℤ)] ∧ (v : ℝ) * s < (N : ℝ) + (c : ℝ)) ∨
      ((v : ℤ) ≡ -(x : ℤ) [ZMOD (D : ℤ)] ∧ (v : ℝ) * s < 3 * (N : ℝ) + (c : ℝ)) ∨
      ((v : ℤ) ≡ -2 * (x : ℤ) [ZMOD (D : ℤ)] ∧ (v : ℝ) * s < 4 * (N : ℝ) + (c : ℝ)) ∨
      (∃ m : ℕ, 3 ≤ m ∧ (v : ℤ) ≡ -(m : ℤ) * (x : ℤ) [ZMOD (D : ℤ)] ∧
        ((m : ℝ) - 2) * (N : ℝ) - (c : ℝ) < (v : ℝ) * s ∧
        (v : ℝ) * s < ((m : ℝ) + 2) * (N : ℝ) + (c : ℝ)) := by
  intro D t
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hNDR : (0 : ℝ) < (N : ℝ) * (D : ℝ) := mul_pos hNR hDR
  have hDR_eq : (D : ℝ) = 2 * (N : ℝ) + (c : ℝ) := by dsimp only [D]; push_cast; ring
  have hvs0 : 0 ≤ (v : ℝ) * s := mul_nonneg (Nat.cast_nonneg v) hs
  have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcRN : (c : ℝ) ≤ (N : ℝ) - 1 := by
    have : (c : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ N)
    linarith
  change IsCoprime a (D : ℤ) at hcop
  change a * (x : ℤ) ≡ 1 [ZMOD (D : ℤ)] at hax
  -- Equivalence: `(v : ℤ) ≡ ρ * x [ZMOD D] ↔ ∃ z : ℤ, a * v - z * D = ρ`
  have hmod_rho : ∀ ρ : ℤ,
      (v : ℤ) ≡ ρ * (x : ℤ) [ZMOD (D : ℤ)] ↔ ∃ z : ℤ, a * (v : ℤ) - z * (D : ℤ) = ρ := by
    intro ρ
    constructor
    · intro hvρ
      have h1 : a * (v : ℤ) ≡ a * (ρ * (x : ℤ)) [ZMOD (D : ℤ)] := hvρ.mul_left a
      have h2 : a * (ρ * (x : ℤ)) ≡ ρ [ZMOD (D : ℤ)] := by
        have h3 := hax.mul_left ρ
        simpa [mul_comm, mul_left_comm, mul_assoc] using h3
      obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (h1.trans h2).symm
      exact ⟨z, by linarith⟩
    · rintro ⟨z, rfl⟩
      have h1 : (a * (v : ℤ) - z * (D : ℤ)) * (x : ℤ) ≡ a * (v : ℤ) * (x : ℤ) [ZMOD (D : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨z * (x : ℤ), by ring⟩
      have h2 : a * (v : ℤ) * (x : ℤ) ≡ (v : ℤ) [ZMOD (D : ℤ)] := by
        have h3 := hax.mul_left (v : ℤ)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h3
      exact (h1.trans h2).symm
  -- Equivalence: `dist1 (t * v) < 1 / N ↔ ∃ z : ℤ, |N * (a * v - z * D) + v * s| < D`
  have hdist_iff : dist1 (t * (v : ℝ)) < 1 / (N : ℝ) ↔
      ∃ z : ℤ, |(N : ℝ) * (((a * (v : ℤ) - z * (D : ℤ) : ℤ)) : ℝ) + (v : ℝ) * s| < (D : ℝ) := by
    have htv : ∀ z : ℤ,
        t * (v : ℝ) - (z : ℝ) =
          ((N : ℝ) * (((a * (v : ℤ) - z * (D : ℤ) : ℤ)) : ℝ) + (v : ℝ) * s) /
            ((N : ℝ) * (D : ℝ)) := by
      intro z
      dsimp only [t]
      push_cast
      field_simp
      ring
    constructor
    · intro hlt
      refine ⟨round (t * (v : ℝ)), ?_⟩
      have habs : |t * (v : ℝ) - (round (t * (v : ℝ)) : ℝ)| < 1 / (N : ℝ) := hlt
      rw [htv, abs_div, abs_of_pos hNDR, div_lt_div_iff₀ hNDR hNR] at habs
      nlinarith
    · rintro ⟨z, hz⟩
      calc dist1 (t * (v : ℝ))
          ≤ |t * (v : ℝ) - (z : ℝ)| := dist1_le_abs_sub_int _ z
        _ = |(N : ℝ) * (((a * (v : ℤ) - z * (D : ℤ) : ℤ)) : ℝ) + (v : ℝ) * s| /
              ((N : ℝ) * (D : ℝ)) := by rw [htv, abs_div, abs_of_pos hNDR]
        _ < (D : ℝ) / ((N : ℝ) * (D : ℝ)) := div_lt_div_of_pos_right hz hNDR
        _ = 1 / (N : ℝ) := by field_simp
  rw [hdist_iff]
  constructor
  · rintro ⟨z, hz⟩
    set ρ : ℤ := a * (v : ℤ) - z * (D : ℤ)
    have hρ_mod : (v : ℤ) ≡ ρ * (x : ℤ) [ZMOD (D : ℤ)] := (hmod_rho ρ).mpr ⟨z, rfl⟩
    have hρ_ne0 : ρ ≠ 0 := by
      intro h0
      have hdvd_av : (D : ℤ) ∣ a * (v : ℤ) := ⟨z, by dsimp only [ρ] at h0; linarith⟩
      have hdvd_v : (D : ℤ) ∣ (v : ℤ) := hcop.symm.dvd_of_dvd_mul_left hdvd_av
      have hle := Nat.le_of_dvd hv1 (Int.natCast_dvd_natCast.mp hdvd_v)
      dsimp only [D] at hle; omega
    rw [abs_lt, hDR_eq] at hz
    obtain ⟨hlo, hhi⟩ := hz
    have hρ_le2 : ρ ≤ 2 := by
      by_contra hgt
      have h3 : (3 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ ρ)
      nlinarith
    by_cases hρ2 : ρ = 2
    · left
      rw [hρ2] at hρ_mod hhi; push_cast at hhi
      exact ⟨hρ_mod, by linarith⟩
    · by_cases hρ1 : ρ = 1
      · right; left
        rw [hρ1] at hρ_mod hhi; push_cast at hhi
        exact ⟨by simpa using hρ_mod, by linarith⟩
      · by_cases hρm1 : ρ = -1
        · right; right; left
          rw [hρm1] at hρ_mod hhi; push_cast at hhi
          exact ⟨by simpa using hρ_mod, by linarith⟩
        · by_cases hρm2 : ρ = -2
          · right; right; right; left
            rw [hρm2] at hρ_mod hhi; push_cast at hhi
            exact ⟨by simpa using hρ_mod, by linarith⟩
          · right; right; right; right
            have hρ_le_m3 : ρ ≤ -3 := by omega
            set m : ℕ := (-ρ).toNat
            have hm3 : 3 ≤ m := by omega
            have hρm : ρ = -(m : ℤ) := by omega
            have hρR : (ρ : ℝ) = -(m : ℝ) := by exact_mod_cast hρm
            rw [hρR] at hlo hhi
            exact ⟨m, hm3, by rwa [← hρm], by linarith, by linarith⟩
  · rintro (⟨hm, hs_lt⟩ | ⟨hm, hs_lt⟩ | ⟨hm, hs_lt⟩ | ⟨hm, hs_lt⟩ | ⟨m, hm3, hm, hs_lo, hs_hi⟩)
    · obtain ⟨z, hz⟩ := (hmod_rho 2).mp hm
      refine ⟨z, ?_⟩
      rw [hz, abs_lt, hDR_eq]; push_cast; constructor <;> linarith
    · obtain ⟨z, hz⟩ := (hmod_rho 1).mp (by simpa using hm)
      refine ⟨z, ?_⟩
      rw [hz, abs_lt, hDR_eq]; push_cast; constructor <;> linarith
    · obtain ⟨z, hz⟩ := (hmod_rho (-1)).mp (by simpa using hm)
      refine ⟨z, ?_⟩
      rw [hz, abs_lt, hDR_eq]; push_cast; constructor <;> linarith
    · obtain ⟨z, hz⟩ := (hmod_rho (-2)).mp (by simpa using hm)
      refine ⟨z, ?_⟩
      rw [hz, abs_lt, hDR_eq]; push_cast; constructor <;> linarith
    · obtain ⟨z, hz⟩ := (hmod_rho (-(m : ℤ))).mp hm
      refine ⟨z, ?_⟩
      rw [hz, abs_lt, hDR_eq]; push_cast; constructor <;> linarith

/-- Specialization of Lemma 5.1 at `s = 0` (`bad_unperturbed_iff`). -/
theorem bad_unperturbed_iff {N c x v : ℕ} {a : ℤ}
    (hN : 3 ≤ N) (hc1 : 1 ≤ c) (hcN : c ≤ N - 1)
    (hcop : IsCoprime a (((2 * N + c : ℕ) : ℤ)))
    (hx1 : 1 ≤ x) (hxD : x ≤ 2 * N + c - 1)
    (hax : a * (x : ℤ) ≡ 1 [ZMOD (((2 * N + c : ℕ) : ℤ))])
    (hv1 : 1 ≤ v) (hv2N : v ≤ 2 * N) :
    let D : ℕ := 2 * N + c
    dist1 (((a : ℝ) / (D : ℝ)) * (v : ℝ)) < 1 / (N : ℝ) ↔
      (v : ℤ) ≡ (x : ℤ) [ZMOD (D : ℤ)] ∨
      (v : ℤ) ≡ -(x : ℤ) [ZMOD (D : ℤ)] ∨
      (v : ℤ) ≡ 2 * (x : ℤ) [ZMOD (D : ℤ)] ∨
      (v : ℤ) ≡ -2 * (x : ℤ) [ZMOD (D : ℤ)] := by
  intro D
  have h0 := bad_perturbed_iff hN hc1 hcN hcop hx1 hxD hax le_rfl hv1 hv2N
  dsimp only at h0
  rw [zero_div, add_zero] at h0
  rw [h0]
  simp only [mul_zero]
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcRN : (c : ℝ) ≤ (N : ℝ) - 1 := by
    have : (c : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ N)
    linarith
  have hno_m : ¬ ∃ m : ℕ, 3 ≤ m ∧ (v : ℤ) ≡ -(m : ℤ) * (x : ℤ) [ZMOD (D : ℤ)] ∧
      ((m : ℝ) - 2) * (N : ℝ) - (c : ℝ) < 0 ∧ (0 : ℝ) < ((m : ℝ) + 2) * (N : ℝ) + (c : ℝ) := by
    rintro ⟨m, hm3, _, hlo, _⟩
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hm)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (hno_m hm).elim
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl ⟨h, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by linarith⟩))
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by linarith⟩)))

/-! ## §2  Blocker Set and Singleton Boundary Shift (Lemma 5.2) -/

/-- Explicit blocker set `Bl_D(y)` (`D = 2 * N + c`) of §5.1. -/
def blockerSet (N c y : ℕ) : Set ℕ :=
  let D := 2 * N + c
  if y % 2 = 0 then
    { v : ℕ | ∃ m : ℕ, 3 ≤ m ∧ 2 * c ≤ m * y ∧ m * y < 2 * c + 2 * y ∧ v = D - (m * y) / 2 }
  else if y < c then
    { D - ceilDiv c y * y } ∪
    { v : ℕ | ∃ m : ℕ, 3 ≤ m ∧ m % 2 = 1 ∧ (m - 2) * y < c ∧ v = (D - m * y) / 2 }
  else
    ∅

theorem blockerSet_c1_empty (N y : ℕ) (hy : 1 ≤ y) : blockerSet N 1 y = ∅ := by
  unfold blockerSet
  split_ifs with heven hlt
  · ext v
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, hm3, _, hhi, _⟩
    have hy2 : 2 ≤ y := by omega
    nlinarith
  · omega
  · rfl

theorem blockerSet_even_empty_of_ge {N c y : ℕ} (heven : y % 2 = 0) (hge : 2 * c ≤ y) :
    blockerSet N c y = ∅ := by
  unfold blockerSet
  simp only [heven, ↓reduceIte]
  ext v
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, hm3, _, hhi, _⟩
  nlinarith

theorem blockerSet_even_gt_bound {N c x v : ℕ} (hN : 3 ≤ N) (hcN : 3 * c ≤ N)
    (hx1 : 1 ≤ x) (hxc : x ≤ c - 1) (hv : v ∈ blockerSet N c (2 * x)) :
    2 * N - 2 * c + 2 < v := by
  unfold blockerSet at hv
  have heven : (2 * x) % 2 = 0 := by omega
  simp only [heven, ↓reduceIte, Set.mem_ofPred] at hv
  rcases hv with ⟨m, hm3, hlo, hhi, rfl⟩
  have hdiv : (m * (2 * x)) / 2 = m * x := by
    rw [show m * (2 * x) = 2 * (m * x) by ring, Nat.mul_div_right _ (by omega)]
  rw [hdiv]
  have hmx_lt : m * x < c + 2 * x := by omega
  omega

/-- **Lemma 5.2 (`bad_singleton_shift`).**
Let `N ≥ 3`, `1 ≤ c`, `3 * c ≤ N`, `D = 2 * N + c` odd, and `y ∈ [1, 2 * N]` coprime to `D`.
If `a * y ≡ 2 [ZMOD D]` and `a * x ≡ 1 [ZMOD D]` (`x ∈ [1, D - 1]`), then at
`t = a / D + c / (y * N * D)` we have `dist1 (t * y) = 1 / N`, and every `v ∈ [1, 2 * N]` with
`dist1 (t * v) < 1 / N` satisfies `v ≡ ±x [ZMOD D]`, `v ≡ -y [ZMOD D]`, or `v ∈ blockerSet N c y`. -/
theorem bad_singleton_shift {N c y x : ℕ} {a : ℤ}
    (hN : 3 ≤ N) (hc1 : 1 ≤ c) (hc3 : 3 * c ≤ N)
    (hD_odd : (2 * N + c) % 2 = 1)
    (hy1 : 1 ≤ y) (hy2N : y ≤ 2 * N)
    (_hcop_y : Nat.Coprime y (2 * N + c))
    (hx1 : 1 ≤ x) (hxD : x ≤ 2 * N + c - 1)
    (hay : a * (y : ℤ) ≡ 2 [ZMOD (((2 * N + c : ℕ) : ℤ))])
    (hax : a * (x : ℤ) ≡ 1 [ZMOD (((2 * N + c : ℕ) : ℤ))]) :
    let D : ℕ := 2 * N + c
    let t : ℝ := (a : ℝ) / (D : ℝ) + (c : ℝ) / ((y : ℝ) * (N : ℝ) * (D : ℝ))
    dist1 (t * (y : ℝ)) = 1 / (N : ℝ) ∧
    (∀ v : ℕ, 1 ≤ v → v ≤ 2 * N → dist1 (t * (v : ℝ)) < 1 / (N : ℝ) →
      (v : ℤ) ≡ (x : ℤ) [ZMOD (D : ℤ)] ∨
      (v : ℤ) ≡ -(x : ℤ) [ZMOD (D : ℤ)] ∨
      (v : ℤ) ≡ -(y : ℤ) [ZMOD (D : ℤ)] ∨
      v ∈ blockerSet N c y) := by
  intro D t
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hayD : a * (y : ℤ) ≡ 2 [ZMOD (D : ℤ)] := hay
  have haxD : a * (x : ℤ) ≡ 1 [ZMOD (D : ℤ)] := hax
  have hcop_a : IsCoprime a (D : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp haxD.symm
    exact ⟨(x : ℤ), -k, by linarith⟩
  have h2x_y : 2 * (x : ℤ) ≡ (y : ℤ) [ZMOD (D : ℤ)] := by
    have h1 : a * (2 * (x : ℤ)) ≡ 2 [ZMOD (D : ℤ)] := by
      have h := haxD.mul_left 2
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have h2 := (h1.trans hayD.symm).mul_left (x : ℤ)
    have h3 : (x : ℤ) * (a * (2 * (x : ℤ))) ≡ 2 * (x : ℤ) [ZMOD (D : ℤ)] := by
      have h := haxD.mul_right (2 * (x : ℤ))
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have h4 : (x : ℤ) * (a * (y : ℤ)) ≡ (y : ℤ) [ZMOD (D : ℤ)] := by
      have h := haxD.mul_right (y : ℤ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    exact h3.symm.trans (h2.trans h4)
  refine ⟨?_, ?_⟩
  · -- Part 1: `dist1 (t * y) = 1 / N`
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hayD.symm
    have hay_eq : a * (y : ℤ) = 2 + (D : ℤ) * z := by linarith
    have hty : t * (y : ℝ) = 1 / (N : ℝ) + (z : ℝ) := by
      have h1 : (a : ℝ) * (y : ℝ) = 2 + (D : ℝ) * (z : ℝ) := by exact_mod_cast hay_eq
      have hDR_eq : (D : ℝ) = 2 * (N : ℝ) + (c : ℝ) := by dsimp only [D]; push_cast; ring
      calc t * (y : ℝ)
          = ((a : ℝ) * (y : ℝ)) / (D : ℝ) + (c : ℝ) / ((N : ℝ) * (D : ℝ)) := by
              dsimp only [t]; field_simp
        _ = (2 + (D : ℝ) * (z : ℝ)) / (D : ℝ) + (c : ℝ) / ((N : ℝ) * (D : ℝ)) := by rw [h1]
        _ = 1 / (N : ℝ) + (z : ℝ) := by field_simp; linarith
    rw [hty, dist1_add_int]
    apply dist1_of_nonneg_le_half (by positivity)
    rw [div_le_div_iff₀ hNR two_pos]
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · -- Part 2: classify bad `v ∈ [1, 2 * N]`
    intro v hv1 hv2N hbad
    have ht_eq : t = (a : ℝ) / (D : ℝ) + ((c : ℝ) / (y : ℝ)) / ((N : ℝ) * (D : ℝ)) := by
      dsimp only [t]; field_simp
    rw [ht_eq] at hbad
    have hcN : c ≤ N - 1 := by omega
    have hcases := (bad_perturbed_iff hN hc1 hcN hcop_a hx1 hxD hax (by positivity) hv1 hv2N).mp hbad
    rcases hcases with ⟨h2x, hvs_c⟩ | ⟨hx_pos, _⟩ | ⟨hx_neg, _⟩ | ⟨h2x_neg, _⟩ |
      ⟨m, hm3, hmx, hlo, _⟩
    · -- Case (1): `v ≡ 2x ≡ y [ZMOD D]`, forcing `v = y` (`v, y ∈ [1, D - 1]`), where `v*(c/y) = c`
      exfalso
      have hvy_mod : (v : ℤ) ≡ (y : ℤ) [ZMOD (D : ℤ)] := h2x.trans h2x_y
      have hvy : v = y := by
        have hrem_v : (v : ℤ) % (D : ℤ) = (v : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by dsimp only [D]; omega)
        have hrem_y : (y : ℤ) % (D : ℤ) = (y : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by dsimp only [D]; omega)
        have heqZ : (v : ℤ) = (y : ℤ) := by
          have h : (v : ℤ) % (D : ℤ) = (y : ℤ) % (D : ℤ) := hvy_mod
          rwa [hrem_v, hrem_y] at h
        exact_mod_cast heqZ
      subst hvy
      rw [mul_div_cancel₀ _ hyR.ne'] at hvs_c
      exact lt_irrefl _ hvs_c
    · exact Or.inl hx_pos
    · exact Or.inr (Or.inl hx_neg)
    · refine Or.inr (Or.inr (Or.inl (h2x_neg.trans ?_)))
      have h : (-2 : ℤ) * (x : ℤ) ≡ -(y : ℤ) [ZMOD (D : ℤ)] := by
        simpa [neg_mul] using h2x_y.neg
      exact h
    · -- Case (5): `v ≡ -m*x [ZMOD D]` (`m ≥ 3`) and `(m - 2) * N - c < v * (c / y)`
      right; right; right
      have hmxD : (v : ℤ) ≡ -(m : ℤ) * (x : ℤ) [ZMOD (D : ℤ)] := hmx
      have h2v_my : ((2 * v + m * y : ℕ) : ℤ) ≡ 0 [ZMOD (D : ℤ)] := by
        have h1 : 2 * (v : ℤ) ≡ -(m : ℤ) * (2 * (x : ℤ)) [ZMOD (D : ℤ)] := by
          have h := hmxD.mul_left 2
          simpa [mul_comm, mul_left_comm, mul_assoc] using h
        have h2 : -(m : ℤ) * (2 * (x : ℤ)) ≡ -(m : ℤ) * (y : ℤ) [ZMOD (D : ℤ)] :=
          h2x_y.mul_left (-(m : ℤ))
        have h3 := (h1.trans h2).add_right ((m : ℤ) * (y : ℤ))
        push_cast
        simpa [add_neg_cancel] using h3
      have hdvd_nat : D ∣ 2 * v + m * y :=
        Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h2v_my)
      obtain ⟨l, hl⟩ := hdvd_nat
      have hl_pos : 0 < l := by
        rcases Nat.eq_zero_or_pos l with rfl | hp
        · simp at hl; omega
        · exact hp
      -- Deduce `y * (m - 2) < c * l` from `(m - 2) * N - c < v * (c / y)`
      have hstar : y * (m - 2) < c * l := by
        have hmul_y := mul_lt_mul_of_pos_right hlo hyR
        have hvcy : (v : ℝ) * ((c : ℝ) / (y : ℝ)) * (y : ℝ) = (v : ℝ) * (c : ℝ) := by field_simp
        rw [hvcy] at hmul_y
        have h2mul : 2 * (((m : ℝ) - 2) * (N : ℝ) - (c : ℝ)) * (y : ℝ) <
            (2 * (v : ℝ)) * (c : ℝ) := by linarith
        have h2vR : 2 * (v : ℝ) = (D : ℝ) * (l : ℝ) - (m : ℝ) * (y : ℝ) := by
          have hlR : 2 * (v : ℝ) + (m : ℝ) * (y : ℝ) = (D : ℝ) * (l : ℝ) := by exact_mod_cast hl
          linarith
        have hDR_eq : (D : ℝ) = 2 * (N : ℝ) + (c : ℝ) := by dsimp only [D]; push_cast; ring
        have hineqR : (y : ℝ) * ((m : ℝ) - 2) * (D : ℝ) < (c : ℝ) * (l : ℝ) * (D : ℝ) := by
          calc (y : ℝ) * ((m : ℝ) - 2) * (D : ℝ)
              = 2 * (((m : ℝ) - 2) * (N : ℝ) - (c : ℝ)) * (y : ℝ) + (m : ℝ) * (y : ℝ) * (c : ℝ) := by
                  rw [hDR_eq]; ring
            _ < (2 * (v : ℝ)) * (c : ℝ) + (m : ℝ) * (y : ℝ) * (c : ℝ) := by linarith
            _ = (c : ℝ) * (l : ℝ) * (D : ℝ) := by rw [h2vR]; ring
        have hltR : (y : ℝ) * ((m : ℝ) - 2) < (c : ℝ) * (l : ℝ) :=
          lt_of_mul_lt_mul_right hineqR hDR.le
        have hcast : ((y * (m - 2) : ℕ) : ℝ) < ((c * l : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat, Nat.cast_mul]
          exact hltR
        exact_mod_cast hcast
      have hmy_id : y * (m - 2) + 2 * y = m * y := by
        calc y * (m - 2) + 2 * y = ((m - 2) + 2) * y := by ring
          _ = m * y := by rw [Nat.sub_add_cancel (by omega)]
      -- Bound `l ≤ 3`, and refute `l = 3`
      have hl_le3 : l ≤ 3 := by
        by_contra hgt3
        have hl4 : 4 ≤ l := by omega
        have h1 : (2 * N + c) * l ≤ 4 * N + m * y := by dsimp only [D] at hl; omega
        have h2 : m * y < c * l + 2 * y := by omega
        have hNl : 2 * N * 4 ≤ 2 * N * l := Nat.mul_le_mul_left (2 * N) hl4
        rw [Nat.add_mul] at h1
        omega
      have hl123 : l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases hl123 with rfl | rfl | rfl
      · -- `l = 1`: `2 * v + m * y = D`, with `D` odd, forcing `m` and `y` odd and `y < c`
        rw [mul_one] at hl hstar
        have hmy_odd : (m * y) % 2 = 1 := by omega
        have hy_odd : y % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1_par
          · rw [Nat.mul_mod, hy0, mul_zero] at hmy_odd; simp at hmy_odd
          · exact hy1_par
        have hm_odd : m % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
          · rw [Nat.mul_mod, hm0, zero_mul] at hmy_odd; simp at hmy_odd
          · exact hm1
        have hy_lt_c : y < c := by
          have : y * 1 ≤ y * (m - 2) := Nat.mul_le_mul_left y (by omega)
          omega
        have hnot_even : ¬ (y % 2 = 0) := by omega
        unfold blockerSet
        simp only [hnot_even, hy_lt_c, ↓reduceIte]
        exact Or.inr ⟨m, hm3, hm_odd, by rw [mul_comm]; exact hstar, by omega⟩
      · -- `l = 2`: `2 * v + m * y = 2 * D`, so `m * y` is even and `2 * c ≤ m * y < 2 * c + 2 * y`
        have hmy_even : (m * y) % 2 = 0 := by omega
        have hmy_lo : 2 * c ≤ m * y := by dsimp only [D] at hl; omega
        have hmy_hi : m * y < 2 * c + 2 * y := by omega
        rcases Nat.mod_two_eq_zero_or_one y with hy_even | hy_odd
        · unfold blockerSet
          simp only [hy_even, ↓reduceIte, Set.mem_ofPred]
          exact ⟨m, hm3, hmy_lo, hmy_hi, by omega⟩
        · have hm_even : m % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
            · exact hm0
            · rw [Nat.mul_mod, hm1, hy_odd] at hmy_even; simp at hmy_even
          set i : ℕ := m / 2
          have hm_2i : m = 2 * i := by omega
          have hi2 : 2 ≤ i := by omega
          have h2iy : m * y = 2 * (i * y) := by rw [hm_2i, Nat.mul_assoc]
          have hiy_lo : c ≤ i * y := by omega
          have hiy_hi : i * y < c + y := by omega
          have hy_lt_c : y < c := by
            have : 2 * y ≤ i * y := Nat.mul_le_mul_right y hi2
            omega
          have hi_ceil : i = ceilDiv c y := by
            apply le_antisymm
            · have hc_le := le_mul_ceilDiv c y hy1
              have hlt' : y * i < y * (ceilDiv c y + 1) := by
                calc y * i = i * y := mul_comm _ _
                  _ < c + y := hiy_hi
                  _ ≤ y * ceilDiv c y + y := Nat.add_le_add_right hc_le y
                  _ = y * (ceilDiv c y + 1) := by ring
              have := (Nat.mul_lt_mul_left hy1).mp hlt'
              omega
            · have hmul := mul_ceilDiv_lt c y hy1
              have hlt' : y * ceilDiv c y < y * (i + 1) := by
                calc y * ceilDiv c y < c + y := hmul
                  _ ≤ i * y + y := Nat.add_le_add_right hiy_lo y
                  _ = y * (i + 1) := by ring
              have := (Nat.mul_lt_mul_left hy1).mp hlt'
              omega
          have hnot_even : ¬ (y % 2 = 0) := by omega
          unfold blockerSet
          simp only [hnot_even, hy_lt_c, ↓reduceIte]
          left
          rw [Set.mem_singleton_iff, ← hi_ceil]
          have hmy_div : (m * y) / 2 = i * y := by
            rw [h2iy, Nat.mul_div_right _ (by omega)]
          omega
      · -- `l = 3`: impossible!
        exfalso
        have h1 : (2 * N + c) * 3 ≤ 4 * N + m * y := by dsimp only [D] at hl; omega
        have h2 : m * y < 3 * c + 2 * y := by omega
        have hy_gt_N : N < y := by omega
        have hy_lt_3c : y < 3 * c := by
          have : y * 1 ≤ y * (m - 2) := Nat.mul_le_mul_left y (by omega)
          omega
        omega

/-! ## §3  Signed-Class Doubling and Proof of Theorem 1.4(c) and (a) -/

/-- Signed slice `P_z = {z, D - z} ∩ [1, 2 * N]` (`1 ≤ z ≤ (D - 1) / 2`). -/
def sliceP (N c z : ℕ) : Finset ℕ :=
  ({z, 2 * N + c - z} : Finset ℕ).filter fun v => 1 ≤ v ∧ v ≤ 2 * N

private theorem mem_sliceP_iff {N c z v : ℕ} (hN : 1 ≤ N) (hc1 : 1 ≤ c)
    (hz : z ∈ foldedUniv (2 * N + c)) :
    v ∈ sliceP N c z ↔ (1 ≤ v ∧ v ≤ 2 * N ∧ fold (2 * N + c) (v : ℤ) = z) := by
  set D := 2 * N + c
  have hD3 : 3 ≤ D := by dsimp only [D]; omega
  rw [foldedUniv, Finset.mem_Icc] at hz
  unfold sliceP
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hv1, hv2N⟩
    · exact ⟨hv1, hv2N, classOf_natCast_of_mem_foldedUniv hD3 (Finset.mem_Icc.mpr hz)⟩
    · refine ⟨hv1, hv2N, ?_⟩
      have hcast : ((D - z : ℕ) : ℤ) ≡ -(z : ℤ) [ZMOD (D : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
      unfold fold
      rw [classOf_congr hcast, classOf_neg (by omega)]
      exact classOf_natCast_of_mem_foldedUniv hD3 (Finset.mem_Icc.mpr hz)
  · rintro ⟨hv1, hv2N, hfv⟩
    refine ⟨?_, hv1, hv2N⟩
    unfold fold classOf at hfv
    have hrem : (v : ℤ) % (D : ℤ) = (v : ℤ) := Int.emod_eq_of_lt (by omega) (by dsimp only [D]; omega)
    rw [hrem, Int.toNat_natCast] at hfv
    rcases le_total v (D - v) with hle | hge
    · rw [Nat.min_eq_left hle] at hfv; exact Or.inl hfv
    · rw [Nat.min_eq_right hge] at hfv; exact Or.inr (by omega)

/-- Explicit rational-witness version of Theorem 1.4(c): clears `V` by `a / D` or
`a / D + c / (y * (K + 1) * D)` with `IsCoprime a D` and `y ∈ V`. -/
theorem hasLR_of_prime_offset_explicit {K c : ℕ} (hc1 : 1 ≤ c) (hc3 : 3 * c ≤ K + 1)
    (hD_prime : (2 * (K + 1) + c).Prime)
    {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * (K + 1) - 2 * c + 2) :
    let N : ℕ := K + 1
    let D : ℕ := 2 * N + c
    ∃ a : ℤ, IsCoprime a (D : ℤ) ∧
      ((∀ v ∈ V, 1 / (N : ℝ) ≤ dist1 (((a : ℝ) / (D : ℝ)) * (v : ℝ))) ∨
       (∃ y ∈ V, ∀ v ∈ V,
          1 / (N : ℝ) ≤
            dist1 ((((a : ℝ) / (D : ℝ)) + (c : ℝ) / ((y : ℝ) * (N : ℝ) * (D : ℝ))) * (v : ℝ)))) := by
  classical
  intro N D
  have hN3 : 3 ≤ N := by dsimp only [N]; omega
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hD_gt2 : 2 < D := by dsimp only [D]; omega
  obtain ⟨hD3, hD_odd⟩ := prime_gt_two_ge_three_and_odd hD_prime hD_gt2
  have hc_odd : c % 2 = 1 := by omega
  have : Fact D.Prime := ⟨hD_prime⟩
  have hV_2N : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * N := fun v hv => by
    obtain ⟨h1, h2⟩ := hV v hv; exact ⟨h1, by omega⟩
  by_contra hno
  push Not at hno
  -- Partition `V` across `z ∈ foldedUniv D` (`|foldedUniv D| = N + (c - 1) / 2`)
  set U := foldedUniv D
  have hU_card : U.card = N + (c - 1) / 2 := by
    dsimp only [U, foldedUniv, D]
    rw [Nat.card_Icc]
    omega
  have hV_biUnion : V = U.biUnion (fun z => sliceP N c z ∩ V) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hvV
      obtain ⟨hv1, hv2N⟩ := hV_2N v hvV
      have hnd : ¬ (D : ℤ) ∣ (v : ℤ) := fun hd => by
        have := Nat.le_of_dvd hv1 (Int.natCast_dvd_natCast.mp hd); dsimp only [D] at this; omega
      have hfvU : fold D (v : ℤ) ∈ U := classOf_mem_foldedUniv hD3 hD_odd hnd
      exact ⟨fold D (v : ℤ), hfvU,
        ⟨(mem_sliceP_iff (by omega) hc1 hfvU).mpr ⟨hv1, hv2N, rfl⟩, hvV⟩⟩
    · rintro ⟨_, _, _, hvV⟩; exact hvV
  have hdisj_slices : (U : Set ℕ).PairwiseDisjoint (fun z => sliceP N c z ∩ V) := by
    intro z₁ hz₁ z₂ hz₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have e₁ := ((mem_sliceP_iff (by omega) hc1 hz₁).mp (Finset.mem_inter.mp hv₁).1).2.2
    have e₂ := ((mem_sliceP_iff (by omega) hc1 hz₂).mp (Finset.mem_inter.mp hv₂).1).2.2
    exact hne (e₁.symm.trans e₂)
  have hsum_V : ∑ z ∈ U, (sliceP N c z ∩ V).card = K := by
    rw [← Finset.card_biUnion hdisj_slices, ← hV_biUnion, hcard]
  set E0 := U.filter (fun z => (sliceP N c z ∩ V).card = 0)
  set E2 := U.filter (fun z => (sliceP N c z ∩ V).card = 2)
  have hcard_le2 : ∀ z ∈ U, (sliceP N c z ∩ V).card ≤ 2 := by
    intro z _
    calc (sliceP N c z ∩ V).card ≤ (sliceP N c z).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ ({z, D - z} : Finset ℕ).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 2 := Finset.card_insert_le _ _
  have hpt_ineq : ∀ z ∈ U,
      1 + (if z ∈ E2 then 1 else 0) ≤
        (sliceP N c z ∩ V).card + (if z ∈ E0 then 1 else 0) := by
    intro z hz
    have hle2 := hcard_le2 z hz
    simp only [E0, E2, Finset.mem_filter, hz, true_and]
    split_ifs <;> omega
  have hE0_minus_E2 : U.card + E2.card ≤ K + E0.card := by
    have hsum := Finset.sum_le_sum hpt_ineq
    have hUE2 : U ∩ E2 = E2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
    have hUE0 : U ∩ E0 = E0 := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, hUE2, hUE0, hsum_V] at hsum
    exact hsum
  -- Doubling `z ↦ foldedMul D 2 z` is injective on `U` and maps `U → U`
  have hfn_D2 : ∀ z ∈ U, foldedMul D 2 z = fold D (2 * (z : ℤ)) := fun z hz => by
    have hcz : classOf D (z : ℤ) = z := classOf_natCast_of_mem_foldedUniv hD3 hz
    calc foldedMul D 2 z = foldedMul D 2 (classOf D (z : ℤ)) := by rw [hcz]
      _ = classOf D ((2 : ℕ) * (z : ℤ)) := (classOf_mul_nat hD_pos 2 (z : ℤ)).symm
      _ = fold D (2 * (z : ℤ)) := rfl
  have hnd2_D : ¬ (D : ℤ) ∣ (2 : ℤ) := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp hd)
    omega
  have hδ_maps : ∀ z ∈ U, foldedMul D 2 z ∈ U := by
    intro z hz
    rw [hfn_D2 z hz]
    exact image_fold_mul_subset_foldedUniv hD_prime hD_gt2 hnd2_D
      (Finset.Subset.refl U) (Finset.mem_image_of_mem _ hz)
  have hδ_inj : Set.InjOn (foldedMul D 2) (U : Set ℕ) := by
    have hcard_eq : (U.image (fun z : ℕ => fold D (2 * (z : ℤ)))).card = U.card :=
      card_image_fold_mul hD_prime hD_gt2 hnd2_D (Finset.Subset.refl U)
    rw [← Finset.image_congr hfn_D2] at hcard_eq
    exact Finset.card_image_iff.mp hcard_eq
  -- Empty slices whose double is NOT in `E2`
  set E0_good := E0.filter (fun z => foldedMul D 2 z ∉ E2)
  have hE0_bad_le : (E0.filter (fun z => foldedMul D 2 z ∈ E2)).card ≤ E2.card :=
    Finset.card_le_card_of_injOn (foldedMul D 2)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (hδ_inj.mono (by intro z hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
  have hE0_split : E0_good.card + (E0.filter (fun z => foldedMul D 2 z ∈ E2)).card = E0.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun z => foldedMul D 2 z ∈ E2)
  have hE0_good_ge : (c + 1) / 2 ≤ E0_good.card := by
    dsimp only [N] at hU_card
    omega
  -- Helper: modular inverse in `1 .. D - 1`
  have hex_inv_D : ∀ z : ℕ, 1 ≤ z → z < D →
      ∃ a : ℤ, IsCoprime a (D : ℤ) ∧ a * (z : ℤ) ≡ 1 [ZMOD (D : ℤ)] := by
    intro z hz1 hzD
    have hcop_z : Nat.Coprime z D :=
      (hD_prime.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hz1 hd; omega).symm
    obtain ⟨u, v_bez, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_z
    refine ⟨u, ?_, Int.modEq_iff_dvd.mpr ⟨v_bez, by linarith⟩⟩
    exact ⟨(z : ℤ), v_bez, by linarith⟩
  -- Every `z ∈ E0_good` yields a unique `y_z ∈ V` in `sliceP N c (foldedMul D 2 z)` with
  -- `(V : Set ℕ) ∩ blockerSet N c y_z ≠ ∅`, so `y_z` cannot be odd `≥ c` or even `≥ 2c`.
  have hz_singleton : ∀ z ∈ E0_good,
      ∃ y ∈ V, sliceP N c (foldedMul D 2 z) ∩ V = {y} ∧
        ∃ vb ∈ V, vb ∈ blockerSet N c y := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzE0, hz_notE2⟩
    rcases Finset.mem_filter.mp hzE0 with ⟨hzU, hz_card0⟩
    have hz_empty : sliceP N c z ∩ V = ∅ := Finset.card_eq_zero.mp hz_card0
    have hz_bounds := Finset.mem_Icc.mp hzU
    obtain ⟨a₀, hcop_a₀, ha₀z⟩ := hex_inv_D z hz_bounds.1 (by dsimp only [D]; omega)
    -- `sliceP N c (foldedMul D 2 z) ∩ V` cannot be empty, else `a₀ / D` clears `V`
    have h2z_nonempty : (sliceP N c (foldedMul D 2 z) ∩ V).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨v, hvV, hbad⟩ := (hno a₀ hcop_a₀).1
      obtain ⟨hv1, hv2N⟩ := hV_2N v hvV
      have hcN : c ≤ N - 1 := by omega
      have hmod := (bad_unperturbed_iff hN3 hc1 hcN hcop_a₀ hz_bounds.1 (by omega)
        ha₀z hv1 hv2N).mp hbad
      rcases hmod with h1 | h1 | h2 | h2
      · have hfv : fold D (v : ℤ) = z := by
          unfold fold; rw [classOf_congr h1]
          exact classOf_natCast_of_mem_foldedUniv hD3 hzU
        have hmem : v ∈ sliceP N c z ∩ V :=
          Finset.mem_inter.mpr ⟨(mem_sliceP_iff (by omega) hc1 hzU).mpr ⟨hv1, hv2N, hfv⟩, hvV⟩
        rw [hz_empty] at hmem; exact Finset.notMem_empty v hmem
      · have hfv : fold D (v : ℤ) = z := by
          unfold fold; rw [classOf_congr h1, classOf_neg hD_pos]
          exact classOf_natCast_of_mem_foldedUniv hD3 hzU
        have hmem : v ∈ sliceP N c z ∩ V :=
          Finset.mem_inter.mpr ⟨(mem_sliceP_iff (by omega) hc1 hzU).mpr ⟨hv1, hv2N, hfv⟩, hvV⟩
        rw [hz_empty] at hmem; exact Finset.notMem_empty v hmem
      · have hfv : fold D (v : ℤ) = foldedMul D 2 z := by
          unfold fold; rw [classOf_congr h2]; exact (hfn_D2 z hzU).symm
        have hmem : v ∈ sliceP N c (foldedMul D 2 z) ∩ V :=
          Finset.mem_inter.mpr
            ⟨(mem_sliceP_iff (by omega) hc1 (hδ_maps z hzU)).mpr ⟨hv1, hv2N, hfv⟩, hvV⟩
        rw [hempty] at hmem; exact Finset.notMem_empty v hmem
      · have hfv : fold D (v : ℤ) = foldedMul D 2 z := by
          unfold fold
          have hneg : (-2 : ℤ) * (z : ℤ) = -(2 * (z : ℤ)) := by ring
          rw [hneg] at h2
          rw [classOf_congr h2, classOf_neg hD_pos]; exact (hfn_D2 z hzU).symm
        have hmem : v ∈ sliceP N c (foldedMul D 2 z) ∩ V :=
          Finset.mem_inter.mpr
            ⟨(mem_sliceP_iff (by omega) hc1 (hδ_maps z hzU)).mpr ⟨hv1, hv2N, hfv⟩, hvV⟩
        rw [hempty] at hmem; exact Finset.notMem_empty v hmem
    have h2z_le2 := hcard_le2 (foldedMul D 2 z) (hδ_maps z hzU)
    have h2z_ne2 : (sliceP N c (foldedMul D 2 z) ∩ V).card ≠ 2 := fun h2 =>
      hz_notE2 (Finset.mem_filter.mpr ⟨hδ_maps z hzU, h2⟩)
    have h2z_pos : 1 ≤ (sliceP N c (foldedMul D 2 z) ∩ V).card := Finset.one_le_card.mpr h2z_nonempty
    have h2z_card1 : (sliceP N c (foldedMul D 2 z) ∩ V).card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h2z_card1
    have hy_mem : y ∈ sliceP N c (foldedMul D 2 z) ∩ V := hy_eq ▸ Finset.mem_singleton_self y
    have hyV : y ∈ V := (Finset.mem_inter.mp hy_mem).2
    obtain ⟨hy1, hy2N, hfy⟩ :=
      (mem_sliceP_iff (by omega) hc1 (hδ_maps z hzU)).mp (Finset.mem_inter.mp hy_mem).1
    -- Orient `a' = ±a₀` so that `a' * y ≡ 2 [ZMOD D]` (and `a' * x' ≡ 1` with `x' ∈ {z, D - z}`)
    have hy_pm2z : (y : ℤ) ≡ 2 * (z : ℤ) [ZMOD (D : ℤ)] ∨
        (y : ℤ) ≡ -2 * (z : ℤ) [ZMOD (D : ℤ)] := by
      obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq hD_pos (y : ℤ)
      obtain ⟨ε₂, hε₂, hm₂⟩ := exists_sign_classOf_modEq hD_pos (2 * (z : ℤ))
      have hfc_eq : (classOf D (y : ℤ) : ℤ) = (classOf D (2 * (z : ℤ)) : ℤ) := by
        have h1 : classOf D (y : ℤ) = foldedMul D 2 z := hfy
        have h2 : classOf D (2 * (z : ℤ)) = foldedMul D 2 z := (hfn_D2 z hzU).symm
        exact_mod_cast h1.trans h2.symm
      rw [← hfc_eq] at hm₂
      have heq_m : ε * (y : ℤ) ≡ ε₂ * (2 * (z : ℤ)) [ZMOD (D : ℤ)] := hm.symm.trans hm₂
      rcases hε with rfl | rfl <;> rcases hε₂ with rfl | rfl
      · left; simpa using heq_m
      · right; simpa [neg_mul] using heq_m
      · right; simpa [neg_mul] using heq_m.neg
      · left; simpa using heq_m.neg
    obtain ⟨a', x', hcop_a', hx'1, hx'D, ha'y, ha'x', hfold_x'⟩ :
        ∃ (a' : ℤ) (x' : ℕ), IsCoprime a' (D : ℤ) ∧ 1 ≤ x' ∧ x' ≤ D - 1 ∧
          a' * (y : ℤ) ≡ 2 [ZMOD (D : ℤ)] ∧ a' * (x' : ℤ) ≡ 1 [ZMOD (D : ℤ)] ∧
          fold D (x' : ℤ) = z := by
      rcases hy_pm2z with hp | hn
      · refine ⟨a₀, z, hcop_a₀, hz_bounds.1, by dsimp only [D]; omega, ?_, ha₀z,
          classOf_natCast_of_mem_foldedUniv hD3 hzU⟩
        have h1 := hp.mul_left a₀
        have h2 : a₀ * (2 * (z : ℤ)) ≡ 2 [ZMOD (D : ℤ)] := by
          have h := ha₀z.mul_left 2
          simpa [mul_comm, mul_left_comm, mul_assoc] using h
        exact h1.trans h2
      · refine ⟨-a₀, D - z, hcop_a₀.neg_left, by dsimp only [D]; omega, by dsimp only [D]; omega,
          ?_, ?_, ?_⟩
        · have h1 := hn.mul_left (-a₀)
          have h2 : (-a₀) * (-2 * (z : ℤ)) ≡ 2 [ZMOD (D : ℤ)] := by
            have h := ha₀z.mul_left 2
            simpa [mul_comm, mul_left_comm, mul_assoc] using h
          exact h1.trans h2
        · have hDz : ((D - z : ℕ) : ℤ) ≡ -(z : ℤ) [ZMOD (D : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨-1, by dsimp only [D]; omega⟩
          have h1 := hDz.mul_left (-a₀)
          rw [neg_mul_neg] at h1
          exact h1.trans ha₀z
        · have hDz : ((D - z : ℕ) : ℤ) ≡ -(z : ℤ) [ZMOD (D : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨-1, by dsimp only [D]; omega⟩
          unfold fold; rw [classOf_congr hDz, classOf_neg hD_pos]
          exact classOf_natCast_of_mem_foldedUniv hD3 hzU
    have hcop_yD : Nat.Coprime y D :=
      (hD_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hy1 hd; omega).symm
    obtain ⟨_, hshift⟩ := bad_singleton_shift hN3 hc1 hc3 hD_odd hy1 hy2N hcop_yD hx'1 hx'D ha'y ha'x'
    obtain ⟨vb, hvbV, hvb_bad⟩ := (hno a' hcop_a').2 y hyV
    obtain ⟨hvb1, hvb2N⟩ := hV_2N vb hvbV
    rcases hshift vb hvb1 hvb2N hvb_bad with h_px | h_nx | h_ny | h_bl
    · exfalso
      have hfv : fold D (vb : ℤ) = z := by unfold fold; rw [classOf_congr h_px]; exact hfold_x'
      have hm : vb ∈ sliceP N c z ∩ V :=
        Finset.mem_inter.mpr ⟨(mem_sliceP_iff (by omega) hc1 hzU).mpr ⟨hvb1, hvb2N, hfv⟩, hvbV⟩
      rw [hz_empty] at hm; exact Finset.notMem_empty vb hm
    · exfalso
      have hfv : fold D (vb : ℤ) = z := by
        unfold fold; rw [classOf_congr h_nx, classOf_neg hD_pos]; exact hfold_x'
      have hm : vb ∈ sliceP N c z ∩ V :=
        Finset.mem_inter.mpr ⟨(mem_sliceP_iff (by omega) hc1 hzU).mpr ⟨hvb1, hvb2N, hfv⟩, hvbV⟩
      rw [hz_empty] at hm; exact Finset.notMem_empty vb hm
    · exfalso
      have hfv : fold D (vb : ℤ) = foldedMul D 2 z := by
        unfold fold; rw [classOf_congr h_ny, classOf_neg hD_pos]; exact hfy
      have hm : vb ∈ sliceP N c (foldedMul D 2 z) ∩ V :=
        Finset.mem_inter.mpr
          ⟨(mem_sliceP_iff (by omega) hc1 (hδ_maps z hzU)).mpr ⟨hvb1, hvb2N, hfv⟩, hvbV⟩
      rw [hy_eq, Finset.mem_singleton] at hm
      subst hm
      have h2y : (D : ℤ) ∣ 2 * (vb : ℤ) := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h_ny.symm
        exact ⟨k, by linarith⟩
      have hcop2D : IsCoprime (2 : ℤ) (D : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      have hdvd_y : D ∣ vb := Int.natCast_dvd_natCast.mp (hcop2D.symm.dvd_of_dvd_mul_left h2y)
      have := Nat.le_of_dvd hvb1 hdvd_y
      dsimp only [D] at this; omega
    · exact ⟨y, hyV, hy_eq, vb, hvbV, h_bl⟩
  -- Every `z ∈ E0_good` must have `y_z` odd `< c` (otherwise `y_z = 2x < 2c` forces `vb > max V`!)
  have hz_odd_y : ∀ z ∈ E0_good, ∃ y : ℕ, 1 ≤ y ∧ y < c ∧ y % 2 = 1 ∧ foldedMul D 2 z = y := by
    intro z hz
    obtain ⟨y, hyV, hy_eq, vb, hvbV, hvb_bl⟩ := hz_singleton z hz
    have hzU : z ∈ U := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hy_sl : y ∈ sliceP N c (foldedMul D 2 z) :=
      (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
    obtain ⟨hy1, _, hfy⟩ := (mem_sliceP_iff (by omega) hc1 (hδ_maps z hzU)).mp hy_sl
    rcases Nat.mod_two_eq_zero_or_one y with hy_even | hy_odd
    · exfalso
      by_cases hge : 2 * c ≤ y
      · rw [blockerSet_even_empty_of_ge hy_even hge] at hvb_bl
        exact hvb_bl
      · set x₀ : ℕ := y / 2
        have hy_2x : y = 2 * x₀ := by omega
        rw [hy_2x] at hvb_bl
        have hgt := blockerSet_even_gt_bound hN3 hc3 (by omega) (by omega) hvb_bl
        have hle := (hV vb hvbV).2
        dsimp only [N] at hgt
        omega
    · by_cases hlt : y < c
      · have hfy_eq : fold D (y : ℤ) = y :=
          classOf_natCast_of_mem_foldedUniv hD3 (Finset.mem_Icc.mpr ⟨hy1, by dsimp only [D]; omega⟩)
        exact ⟨y, hy1, hlt, hy_odd, hfy.symm.trans hfy_eq⟩
      · exfalso
        have hnot_even : ¬ (y % 2 = 0) := by omega
        unfold blockerSet at hvb_bl
        simp only [hnot_even, hlt, ↓reduceIte] at hvb_bl
        exact hvb_bl
  -- Count: `foldedMul D 2` maps `E0_good` injectively into `{y ∈ [1, c - 1] : y % 2 = 1}`,
  -- which has cardinality `(c - 1) / 2 < (c + 1) / 2 ≤ E0_good.card`, contradiction!
  set OddLtC : Finset ℕ := (Finset.range c).filter (fun y => 1 ≤ y ∧ y % 2 = 1)
  have hmaps_odd : ∀ z ∈ E0_good, foldedMul D 2 z ∈ OddLtC := by
    intro z hz
    obtain ⟨y, hy1, hylt, hy_odd, heq⟩ := hz_odd_y z hz
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hy1, hy_odd⟩
  have hcard_le_odd : E0_good.card ≤ OddLtC.card :=
    Finset.card_le_card_of_injOn (foldedMul D 2) hmaps_odd
      (hδ_inj.mono (by intro z hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
  have hOdd_card : OddLtC.card ≤ (c - 1) / 2 := by
    have hbij : OddLtC ⊆ (Finset.range ((c - 1) / 2)).image (fun k => 2 * k + 1) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyc, hy1, hy_odd⟩
      rw [Finset.mem_range] at hyc
      exact Finset.mem_image.mpr ⟨y / 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc OddLtC.card ≤ ((Finset.range ((c - 1) / 2)).image (fun k => 2 * k + 1)).card :=
          Finset.card_le_card hbij
      _ ≤ (Finset.range ((c - 1) / 2)).card := Finset.card_image_le
      _ = (c - 1) / 2 := Finset.card_range _
  omega

/-- **Theorem 1.4(c) (`hasLR_of_prime_offset`).**
If `1 ≤ c`, `3 * c ≤ K + 1`, and `D = 2 * (K + 1) + c` is prime, then every `K`-element subset
`V ⊆ [1, 2 * (K + 1) - 2 * c + 2]` clears `1 / (K + 1)`. -/
theorem hasLR_of_prime_offset {K c : ℕ} (hc1 : 1 ≤ c) (hc3 : 3 * c ≤ K + 1)
    (hD_prime : (2 * (K + 1) + c).Prime)
    {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * (K + 1) - 2 * c + 2) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  obtain ⟨a, _, hor⟩ := hasLR_of_prime_offset_explicit hc1 hc3 hD_prime hcard hV
  have hNcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  rcases hor with h1 | ⟨y, _, h2⟩
  · exact ⟨(a : ℝ) / (((2 * (K + 1) + c : ℕ) : ℝ)), fun v hv => hNcast ▸ h1 v hv⟩
  · exact ⟨(a : ℝ) / (((2 * (K + 1) + c : ℕ) : ℝ)) +
      (c : ℝ) / ((y : ℝ) * ((K + 1 : ℕ) : ℝ) * (((2 * (K + 1) + c : ℕ) : ℝ))),
      fun v hv => hNcast ▸ h2 v hv⟩

/-- **Theorem 1.4(a) (`hasLR_of_two_mul_add_three_prime`).**
Whenever `(2 * K + 3).Prime`, every `K`-element subset `V ⊆ [1, 2 * K + 2]` clears `1 / (K + 1)`. -/
theorem hasLR_of_two_mul_add_three_prime {K : ℕ} (hp : (2 * K + 3).Prime)
    {V : Finset ℕ} (hcard : V.card = K) (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 2 * K + 2) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  rcases K with _ | _ | m
  · exact lrc_zero V hcard fun v hv => (hV v hv).1
  · exact lrc_one V hcard fun v hv => (hV v hv).1
  · have hp' : (2 * (m + 2 + 1) + 1).Prime := by
      rwa [show 2 * (m + 2 + 1) + 1 = 2 * (m + 2) + 3 by omega]
    exact hasLR_of_prime_offset (K := m + 2) (c := 1) le_rfl (by omega) hp' hcard fun v hv => by
      obtain ⟨h1, h2⟩ := hV v hv
      exact ⟨h1, by omega⟩

/-! ## §4  Punctured Triple-Width Boxes (Theorem 1.4(b)) -/

/-- Helper: centered residue `r ∈ [-N, N]` of `z : ℤ` modulo odd `p = 2 * N + 1` satisfies
`|r| = classOf p z`. -/
private theorem exists_centered_mod_two_mul_add_one {N : ℕ} (z : ℤ) :
    let p : ℕ := 2 * N + 1
    ∃ (q_div r : ℤ), z = (p : ℤ) * q_div + r ∧
      r.natAbs = classOf p z ∧ -(N : ℤ) ≤ r ∧ r ≤ (N : ℤ) := by
  intro p
  have hp_pos : (0 : ℤ) < (p : ℤ) := by dsimp only [p]; omega
  set rem : ℕ := (z % (p : ℤ)).toNat
  have hrem0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp_pos.ne'
  have hrem_lt : rem < p := by have := Int.emod_lt_of_pos z hp_pos; omega
  have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + (rem : ℤ) := by
    rw [Int.toNat_of_nonneg hrem0]
    exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
  unfold classOf
  change ∃ q_div r : ℤ, z = (p : ℤ) * q_div + r ∧
    r.natAbs = min rem (p - rem) ∧ -(N : ℤ) ≤ r ∧ r ≤ (N : ℤ)
  rcases le_total rem (p - rem) with hle | hge
  · refine ⟨z / (p : ℤ), (rem : ℤ), hdiv, ?_, by omega, by dsimp only [p] at hle; omega⟩
    rw [Nat.min_eq_left hle, Int.natAbs_natCast]
  · refine ⟨z / (p : ℤ) + 1, (rem : ℤ) - (p : ℤ), by linarith, ?_,
      by dsimp only [p] at hge; omega, by omega⟩
    rw [Nat.min_eq_right hge]
    have hneg : (rem : ℤ) - (p : ℤ) = -((p - rem : ℕ) : ℤ) := by omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

/-- Isolated real-arithmetic clearance bound for the `y ≥ 3`, `v ≠ y` case of Theorem 1.4(b). -/
private theorem punctured_triple_arith_step {N p y v : ℕ} {a q_div r : ℤ}
    (hN5 : 5 ≤ N) (hp_eq : p = 2 * N + 1) (hy3 : 3 ≤ y)
    (_hv1 : 1 ≤ v) (hv_le3N : v ≤ 3 * N)
    (hav_eq : a * (v : ℤ) = (p : ℤ) * q_div + r)
    (hr_lo : -(N : ℤ) ≤ r) (hr_hi : r ≤ (N : ℤ)) (hr_ge3 : 3 ≤ r.natAbs)
    (hr_m3_bound : y = 3 → r = -3 → v ≤ 3 * N - 3) :
    1 / (N : ℝ) ≤
      dist1 ((((a : ℝ) / (p : ℝ)) + 1 / ((N : ℝ) * (p : ℝ) * (y : ℝ))) * (v : ℝ)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpNR : (p : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast hp_eq
  have hNR5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  have hvR_3N : (v : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hv_le3N
  have hvR_4N : (v : ℝ) ≤ 4 * (N : ℝ) - 4 := by
    have : (v : ℝ) + 4 ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : v + 4 ≤ 4 * N)
    linarith
  have havR : (a : ℝ) * (v : ℝ) = (p : ℝ) * (q_div : ℝ) + (r : ℝ) := by exact_mod_cast hav_eq
  have htv_eq : (((a : ℝ) / (p : ℝ)) + 1 / ((N : ℝ) * (p : ℝ) * (y : ℝ))) * (v : ℝ) =
      (q_div : ℝ) + ((r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ))) := by
    have hp_ne : (p : ℝ) ≠ 0 := hpR.ne'
    calc (((a : ℝ) / (p : ℝ)) + 1 / ((N : ℝ) * (p : ℝ) * (y : ℝ))) * (v : ℝ)
        = ((a : ℝ) * (v : ℝ)) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) := by ring
      _ = ((p : ℝ) * (q_div : ℝ) + (r : ℝ)) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) := by
          rw [havR]
      _ = (q_div : ℝ) + ((r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ))) := by
          field_simp; ring
  by_cases hy4 : 4 ≤ y
  · have hyR4 : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
    have hshift_le : (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) ≤
        ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) := by
      have hvy_le : (v : ℝ) / (y : ℝ) ≤ (N : ℝ) - 1 :=
        (div_le_iff₀ hyR).mpr (by nlinarith)
      rw [show (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) =
        ((v : ℝ) / (y : ℝ)) / ((N : ℝ) * (p : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hvy_le (by positivity)
    rcases le_or_gt 0 r with hr_pos | hr_neg
    · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ r)
      have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_hi
      rw [htv_eq]
      apply le_dist1_of_mem q_div
      · have h1 : 1 / (N : ℝ) ≤ 3 / (p : ℝ) := by rw [div_le_div_iff₀ hNR hpR]; nlinarith
        have h2 : 3 / (p : ℝ) ≤ (r : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hr3 hpR.le
        have h3 : 0 ≤ (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) := by positivity
        linarith
      · have h1 : (r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) ≤
            (N : ℝ) / (p : ℝ) + ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) :=
          add_le_add (div_le_div_of_nonneg_right hrN hpR.le) hshift_le
        have hden : (0 : ℝ) < (N : ℝ) * (p : ℝ) := mul_pos hNR hpR
        have h2 : (N : ℝ) / (p : ℝ) + ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) ≤ 1 - 1 / (N : ℝ) := by
          rw [show (N : ℝ) / (p : ℝ) + ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) =
            ((N : ℝ) ^ 2 + (N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) by field_simp; ring,
            show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp,
            div_le_div_iff₀ hden hNR]
          nlinarith
        linarith
    · have hrm3 : (r : ℝ) ≤ -3 := by exact_mod_cast (by omega : r ≤ -3)
      have hrmN : -(N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
      have htv_eq' : (((a : ℝ) / (p : ℝ)) + 1 / ((N : ℝ) * (p : ℝ) * (y : ℝ))) * (v : ℝ) =
          (((q_div - 1 : ℤ)) : ℝ) +
            (1 + (r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ))) := by
        rw [htv_eq]; push_cast; ring
      rw [htv_eq']
      apply le_dist1_of_mem (q_div - 1)
      · have h1 : 1 / (N : ℝ) ≤ 1 - (N : ℝ) / (p : ℝ) := by
          rw [show 1 - (N : ℝ) / (p : ℝ) = ((N : ℝ) + 1) / (p : ℝ) by field_simp; linarith,
            div_le_div_iff₀ hNR hpR]
          nlinarith
        have h2 : -((N : ℝ) / (p : ℝ)) ≤ (r : ℝ) / (p : ℝ) := by
          rw [← neg_div]; exact (div_le_div_iff_of_pos_right hpR).mpr hrmN
        have h3 : 0 ≤ (v : ℝ) / ((N : ℝ) * (p : ℝ) * (y : ℝ)) := by positivity
        linarith
      · have h1 : (r : ℝ) / (p : ℝ) ≤ -3 / (p : ℝ) := (div_le_div_iff_of_pos_right hpR).mpr hrm3
        have h2 : 1 + (-3 / (p : ℝ)) + ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) = 1 - 1 / (N : ℝ) := by
          field_simp; nlinarith
        linarith
  · have hy_eq3 : y = 3 := by omega
    subst hy_eq3
    push_cast at htv_eq ⊢
    have hshift_le1 : (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hpR]; nlinarith
    rcases le_or_gt 0 r with hr_pos | hr_neg
    · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ r)
      have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_hi
      rw [htv_eq]
      apply le_dist1_of_mem q_div
      · have h1 : 1 / (N : ℝ) ≤ 3 / (p : ℝ) := by rw [div_le_div_iff₀ hNR hpR]; nlinarith
        have h2 : 3 / (p : ℝ) ≤ (r : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hr3 hpR.le
        have h3 : 0 ≤ (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) := by positivity
        linarith
      · have h1 : (r : ℝ) / (p : ℝ) ≤ (N : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hrN hpR.le
        have h2 : ((N : ℝ) + 1) / (p : ℝ) ≤ 1 - 1 / (N : ℝ) := by
          rw [show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp,
            div_le_div_iff₀ hpR hNR]
          nlinarith
        have h3 : (N : ℝ) / (p : ℝ) + 1 / (p : ℝ) = ((N : ℝ) + 1) / (p : ℝ) := by ring
        linarith
    · have htv_eq' : (((a : ℝ) / (p : ℝ)) + 1 / ((N : ℝ) * (p : ℝ) * 3)) * (v : ℝ) =
          (((q_div - 1 : ℤ)) : ℝ) +
            (1 + (r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3)) := by
        rw [htv_eq]; push_cast; ring
      rw [htv_eq']
      have hrmN : -(N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
      have hlo_bound : 1 / (N : ℝ) ≤
          1 + (r : ℝ) / (p : ℝ) + (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) := by
        have h1 : 1 / (N : ℝ) ≤ 1 - (N : ℝ) / (p : ℝ) := by
          rw [show 1 - (N : ℝ) / (p : ℝ) = ((N : ℝ) + 1) / (p : ℝ) by field_simp; linarith,
            div_le_div_iff₀ hNR hpR]
          nlinarith
        have h2 : -((N : ℝ) / (p : ℝ)) ≤ (r : ℝ) / (p : ℝ) := by
          rw [← neg_div]; exact (div_le_div_iff_of_pos_right hpR).mpr hrmN
        have h3 : 0 ≤ (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) := by positivity
        linarith
      by_cases hrm4 : r ≤ -4
      · apply le_dist1_of_mem (q_div - 1) hlo_bound
        have hr4R : (r : ℝ) ≤ -4 := by exact_mod_cast hrm4
        have h1 : (r : ℝ) / (p : ℝ) ≤ -4 / (p : ℝ) := (div_le_div_iff_of_pos_right hpR).mpr hr4R
        have h2 : 1 + (-4 / (p : ℝ)) + 1 / (p : ℝ) ≤ 1 - 1 / (N : ℝ) := by
          rw [show 1 + (-4 / (p : ℝ)) + 1 / (p : ℝ) = ((p : ℝ) - 3) / (p : ℝ) by field_simp; ring,
            show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp,
            div_le_div_iff₀ hpR hNR]
          nlinarith
        linarith
      · have hr_eq_m3 : r = -3 := by omega
        have hv_le_3Nm3 : v ≤ 3 * N - 3 := hr_m3_bound rfl hr_eq_m3
        apply le_dist1_of_mem (q_div - 1) hlo_bound
        have hvR_3Nm3 : (v : ℝ) ≤ 3 * (N : ℝ) - 3 := by
          have : (v : ℝ) + 3 ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : v + 3 ≤ 3 * N)
          linarith
        have hshift_3 : (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) ≤
            ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) := by
          have hv3_le : (v : ℝ) / 3 ≤ (N : ℝ) - 1 := by linarith
          rw [show (v : ℝ) / ((N : ℝ) * (p : ℝ) * 3) =
            ((v : ℝ) / 3) / ((N : ℝ) * (p : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hv3_le (by positivity)
        have hr3R : (r : ℝ) = -3 := by exact_mod_cast hr_eq_m3
        rw [hr3R]
        have htop : 1 + (-3 : ℝ) / (p : ℝ) + ((N : ℝ) - 1) / ((N : ℝ) * (p : ℝ)) =
            1 - 1 / (N : ℝ) := by
          field_simp; nlinarith
        linarith

/-- Unified core lemma for Theorem 1.4(b) across both `[1, 3K + 2] \ {2K + 3}` and
`[1, 3K + 3] \ {2K + 3}` (when `(K + 1).Prime`). -/
private theorem hasLR_punctured_triple_box_core {K : ℕ} (hp : (2 * K + 3).Prime)
    {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 3 ∧ v ≠ 2 * K + 3 ∧ (v = 3 * K + 3 → (K + 1).Prime)) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  classical
  -- Small `K ≤ 3` are settled unconditionally for ALL subsets of `ℕ_{>0}` by `SmallLRC`!
  by_cases hK3 : K < 4
  · exact hypH_four K hK3 V hcard fun v hv => (hV v hv).1
  have hK4 : 4 ≤ K := Nat.not_lt.mp hK3
  set N : ℕ := K + 1
  have hN5 : 5 ≤ N := by dsimp only [N]; omega
  set p : ℕ := 2 * K + 3
  have hp_eq : p = 2 * N + 1 := by dsimp only [p, N]; omega
  have hp_gt2 : 2 < p := by omega
  obtain ⟨hp3, hp_odd⟩ := prime_gt_two_ge_three_and_odd hp hp_gt2
  have : Fact p.Prime := ⟨hp⟩
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hNK_cast : ((K : ℝ) + 1) = (N : ℝ) := by dsimp only [N]; push_cast; ring
  rw [hNK_cast]
  -- Partition `V` into the `N` signed residue classes `C_z = {v ∈ V : fold p v = z}` (`z ∈ 1..N`)
  set U := foldedUniv p
  have hU_eq : U = Finset.Icc 1 N := by
    dsimp only [U, foldedUniv]; rw [hp_eq]
    congr 1; omega
  have hU_card : U.card = N := by rw [hU_eq, Nat.card_Icc]; omega
  have hv_nd_p : ∀ v ∈ V, ¬ (p : ℤ) ∣ (v : ℤ) := by
    intro v hv hd
    obtain ⟨hv1, hv3, hvne, _⟩ := hV v hv
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp hd
    have hk_pos : 0 < k := by
      rcases k with _ | k
      · simp at hk; omega
      · omega
    have hk_lt2 : k < 2 := by
      by_contra h2; have := Nat.mul_le_mul_left p (by omega : 2 ≤ k); omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hvne hk
  set classV : ℕ → Finset ℕ := fun z => V.filter (fun v => fold p (v : ℤ) = z)
  have hV_biUnion : V = U.biUnion classV := by
    ext v
    simp only [classV, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hv
      exact ⟨fold p (v : ℤ), classOf_mem_foldedUniv hp3 hp_odd (hv_nd_p v hv), hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  have hdisj_C : (U : Set ℕ).PairwiseDisjoint classV := by
    intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2)
  have hsum_V : ∑ z ∈ U, (classV z).card = K := by
    rw [← Finset.card_biUnion hdisj_C, ← hV_biUnion, hcard]
  set E0 := U.filter (fun z => (classV z).card = 0)
  set Ege2 := U.filter (fun z => 2 ≤ (classV z).card)
  have hpt : ∀ z ∈ U,
      1 + (if z ∈ Ege2 then 1 else 0) ≤ (classV z).card + (if z ∈ E0 then 1 else 0) := by
    intro z hz
    simp only [E0, Ege2, Finset.mem_filter, hz, true_and]
    split_ifs <;> omega
  have hE0_gt : Ege2.card + 1 ≤ E0.card := by
    have hsum := Finset.sum_le_sum hpt
    have hUEge2 : U ∩ Ege2 = Ege2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
    have hUE0 : U ∩ E0 = E0 := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, hUEge2, hUE0,
      hsum_V, hU_card] at hsum
    dsimp only [N] at hsum
    omega
  -- Doubling `z ↦ foldedMul p 2 z` permutes `U`
  have hfn_p2 : ∀ z ∈ U, foldedMul p 2 z = fold p (2 * (z : ℤ)) := fun z hz => by
    have hcz : classOf p (z : ℤ) = z := classOf_natCast_of_mem_foldedUniv hp3 hz
    calc foldedMul p 2 z = foldedMul p 2 (classOf p (z : ℤ)) := by rw [hcz]
      _ = classOf p ((2 : ℕ) * (z : ℤ)) := (classOf_mul_nat hp.pos 2 (z : ℤ)).symm
      _ = fold p (2 * (z : ℤ)) := rfl
  have hnd2_p : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp hd)
    omega
  have hδ_maps : ∀ z ∈ U, foldedMul p 2 z ∈ U := by
    intro z hz
    rw [hfn_p2 z hz]
    exact image_fold_mul_subset_foldedUniv hp hp_gt2 hnd2_p
      (Finset.Subset.refl U) (Finset.mem_image_of_mem _ hz)
  have hδ_inj : Set.InjOn (foldedMul p 2) (U : Set ℕ) := by
    have hcard_eq : (U.image (fun z : ℕ => fold p (2 * (z : ℤ)))).card = U.card :=
      card_image_fold_mul hp hp_gt2 hnd2_p (Finset.Subset.refl U)
    rw [← Finset.image_congr hfn_p2] at hcard_eq
    exact Finset.card_image_iff.mp hcard_eq
  -- By pigeonhole, some `z ∈ E0` has `foldedMul p 2 z ∉ Ege2`, i.e. `(classV (foldedMul p 2 z)).card ≤ 1`
  have hex_good : ∃ z ∈ U, classV z = ∅ ∧ (classV (foldedMul p 2 z)).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hmaps_ge2 : ∀ z ∈ E0, foldedMul p 2 z ∈ Ege2 := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, hz0⟩
      have hgt1 := hall z hzU (Finset.card_eq_zero.mp hz0)
      exact Finset.mem_filter.mpr ⟨hδ_maps z hzU, by omega⟩
    have hle := Finset.card_le_card_of_injOn (foldedMul p 2) hmaps_ge2
      (hδ_inj.mono (Finset.filter_subset _ U))
    omega
  obtain ⟨z, hzU, hz_empty, h2z_le1⟩ := hex_good
  have hz_bounds : 1 ≤ z ∧ z ≤ N := by rw [hU_eq, Finset.mem_Icc] at hzU; exact hzU
  -- Subcase 0: `classV (foldedMul p 2 z) = ∅` → `t = a / p` clears `V` with `dist1 ≥ 3 / p > 1 / N`
  rcases Nat.eq_zero_or_pos (classV (foldedMul p 2 z)).card with h2z_0 | h2z_pos
  · have h2z_empty : classV (foldedMul p 2 z) = ∅ := Finset.card_eq_zero.mp h2z_0
    have hcop_z : Nat.Coprime z p :=
      (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hz_bounds.1 hd; omega).symm
    obtain ⟨u, v_bez, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_z
    have huz : u * (z : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨v_bez, by linarith⟩
    refine ⟨(u : ℝ) / (p : ℝ), fun v hv => ?_⟩
    have heq : ((u : ℝ) / (p : ℝ)) * (v : ℝ) = ((u * (v : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
      push_cast; ring
    rw [heq, dist1_div_eq_classOf_div hp.pos]
    have hc_ge3 : 3 ≤ classOf p (u * (v : ℤ)) := by
      by_contra hlt3
      have hc012 : classOf p (u * (v : ℤ)) = 0 ∨ classOf p (u * (v : ℤ)) = 1 ∨
          classOf p (u * (v : ℤ)) = 2 := by omega
      obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq hp.pos (u * (v : ℤ))
      rcases hc012 with hc0 | hc1 | hc2
      · rw [hc0] at hm
        have hdvd_uv : (p : ℤ) ∣ u * (v : ℤ) := by
          have h := Int.modEq_zero_iff_dvd.mp hm.symm
          rcases hε with rfl | rfl
          · simpa using h
          · simpa using h
        have hcop_u : IsCoprime u (p : ℤ) := ⟨(z : ℤ), v_bez, by linarith⟩
        exact hv_nd_p v hv (hcop_u.symm.dvd_of_dvd_mul_left hdvd_uv)
      · rw [hc1] at hm
        have hzv : (z : ℤ) * (ε * (u * (v : ℤ))) ≡ ε * (v : ℤ) [ZMOD (p : ℤ)] := by
          have h := huz.mul_left (ε * (v : ℤ))
          simpa [mul_comm, mul_left_comm, mul_assoc] using h
        have hm_z : (z : ℤ) ≡ (z : ℤ) * (ε * (u * (v : ℤ))) [ZMOD (p : ℤ)] := by
          simpa using hm.mul_left (z : ℤ)
        have hzv' : (z : ℤ) ≡ ε * (v : ℤ) [ZMOD (p : ℤ)] := hm_z.trans hzv
        have hfv : fold p (v : ℤ) = z := by
          unfold fold
          have h1 := classOf_congr hzv'
          rw [classOf_natCast_of_mem_foldedUniv hp3 hzU] at h1
          rcases hε with rfl | rfl
          · simpa using h1.symm
          · simpa [classOf_neg hp.pos] using h1.symm
        have hmem : v ∈ classV z := Finset.mem_filter.mpr ⟨hv, hfv⟩
        rw [hz_empty] at hmem; exact Finset.notMem_empty v hmem
      · rw [hc2] at hm
        have hzv : (z : ℤ) * (ε * (u * (v : ℤ))) ≡ ε * (v : ℤ) [ZMOD (p : ℤ)] := by
          have h := huz.mul_left (ε * (v : ℤ))
          simpa [mul_comm, mul_left_comm, mul_assoc] using h
        have hm_z2 : 2 * (z : ℤ) ≡ (z : ℤ) * (ε * (u * (v : ℤ))) [ZMOD (p : ℤ)] := by
          simpa [mul_comm] using hm.mul_left (z : ℤ)
        have hzv' : 2 * (z : ℤ) ≡ ε * (v : ℤ) [ZMOD (p : ℤ)] := hm_z2.trans hzv
        have hfv : fold p (v : ℤ) = foldedMul p 2 z := by
          unfold fold
          have h1 := classOf_congr hzv'
          rw [show classOf p (2 * (z : ℤ)) = foldedMul p 2 z from (hfn_p2 z hzU).symm] at h1
          rcases hε with rfl | rfl
          · simpa using h1.symm
          · simpa [classOf_neg hp.pos] using h1.symm
        have hmem : v ∈ classV (foldedMul p 2 z) := Finset.mem_filter.mpr ⟨hv, hfv⟩
        rw [h2z_empty] at hmem; exact Finset.notMem_empty v hmem
    rw [div_le_div_iff₀ hNR hpR]
    have hcR : (3 : ℝ) ≤ (classOf p (u * (v : ℤ)) : ℝ) := by exact_mod_cast hc_ge3
    have hpNR : (p : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast hp_eq
    nlinarith
  -- Subcase 1: `classV (foldedMul p 2 z) = {y}` (`y ∈ V`)
  · have h2z_card1 : (classV (foldedMul p 2 z)).card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h2z_card1
    have hy_mem : y ∈ classV (foldedMul p 2 z) := hy_eq ▸ Finset.mem_singleton_self y
    have hyV : y ∈ V := (Finset.mem_filter.mp hy_mem).1
    have hfy : fold p (y : ℤ) = foldedMul p 2 z := (Finset.mem_filter.mp hy_mem).2
    obtain ⟨hy1, hy3, _, _⟩ := hV y hyV
    -- Split into `y = 1`, `y = 2`, and `y ≥ 3`
    by_cases hy_eq1 : y = 1
    · -- Case `y = 1`: `foldedMul p 2 z = fold p 1 = 1` forces `z = N`, so `N ∉ V` and `2 * N ∉ V`!
      subst hy_eq1
      have h2z_1 : foldedMul p 2 z = 1 := by
        rw [← hfy]; exact classOf_natCast_of_mem_foldedUniv hp3 (one_mem_foldedUniv hp3)
      have hz_eq_N : z = N := by
        unfold foldedMul foldedMod at h2z_1
        have hlt2p : 2 * z < p := by omega
        rw [Nat.mod_eq_of_lt hlt2p] at h2z_1
        rcases le_total (2 * z) (p - 2 * z) with hle | hge
        · rw [Nat.min_eq_left hle] at h2z_1; omega
        · rw [Nat.min_eq_right hge] at h2z_1; omega
      have hN_not_V : N ∉ V := by
        intro hNV
        have hfN : fold p (N : ℤ) = z := by
          rw [hz_eq_N]; exact classOf_natCast_of_mem_foldedUniv hp3 (hz_eq_N ▸ hzU)
        have hm : N ∈ classV z := Finset.mem_filter.mpr ⟨hNV, hfN⟩
        rw [hz_empty] at hm; exact Finset.notMem_empty N hm
      have h2N_not_V : 2 * N ∉ V := by
        intro h2NV
        have hf2N : fold p ((2 * N : ℕ) : ℤ) = foldedMul p 2 z := by
          rw [h2z_1]
          have hmod : ((2 * N : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
          unfold fold; rw [classOf_congr hmod, classOf_neg hp.pos]
          exact classOf_natCast_of_mem_foldedUniv hp3 (one_mem_foldedUniv hp3)
        have hm : 2 * N ∈ classV (foldedMul p 2 z) := Finset.mem_filter.mpr ⟨h2NV, hf2N⟩
        rw [hy_eq, Finset.mem_singleton] at hm; omega
      by_cases h3N_in_V : 3 * N ∈ V
      · -- `3 * N ∈ V` implies `N` is prime! Use `t* = b / N + 1 / (3 * N^2)`!
        have h3N_eq : 3 * N = 3 * K + 3 := by dsimp only [N]; omega
        have hN_prime : N.Prime := (hV (3 * N) h3N_in_V).2.2.2 h3N_eq
        have : Fact N.Prime := ⟨hN_prime⟩
        set V' := V.erase (3 * N)
        have hV'_card : V'.card = N - 2 := by
          rw [Finset.card_erase_of_mem h3N_in_V, hcard]; dsimp only [N]; omega
        have hV'_nd_N : ∀ v ∈ V', ¬ N ∣ v := by
          intro v hv hdvd
          rcases Finset.mem_erase.mp hv with ⟨hne3N, hvV⟩
          obtain ⟨hv1, hv3, _, _⟩ := hV v hvV
          obtain ⟨k, rfl⟩ := hdvd
          have hk_pos : 0 < k := by
            rcases k with _ | k
            · simp at hv1
            · omega
          have hk_lt3 : k < 3 := by
            by_contra h3
            have hmul : N * 3 ≤ N * k := Nat.mul_le_mul_left N (by omega)
            have h3N_val : N * 3 = 3 * N := mul_comm N 3
            dsimp only [N] at hv3 hmul hne3N ⊢
            omega
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with rfl | rfl
          · exact hN_not_V (by simpa using hvV)
          · exact h2N_not_V (by simpa [mul_comm] using hvV)
        -- Map `V'` into `(Finset.univ : Finset (ZMod N)).erase 0` (size `N - 1 > N - 2`)
        set Img := V'.image (fun v : ℕ => (v : ZMod N))
        have hImg_sub : Img ⊆ (Finset.univ : Finset (ZMod N)).erase 0 := by
          intro r hr
          obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_erase.mpr ⟨fun h0 =>
            hV'_nd_N v hv' ((ZMod.natCast_eq_zero_iff v N).mp h0), Finset.mem_univ _⟩
        have hImg_lt : Img.card < ((Finset.univ : Finset (ZMod N)).erase 0).card := by
          calc Img.card ≤ V'.card := Finset.card_image_le
            _ = N - 2 := hV'_card
            _ < N - 1 := by omega
            _ = ((Finset.univ : Finset (ZMod N)).erase 0).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card N]
        have hex_miss : ∃ r₀ ∈ (Finset.univ : Finset (ZMod N)).erase 0, r₀ ∉ Img := by
          by_contra hall; push Not at hall
          have hsub2 : (Finset.univ : Finset (ZMod N)).erase 0 ⊆ Img := hall
          exact lt_irrefl _ (hImg_lt.trans_le (Finset.card_le_card hsub2))
        obtain ⟨r₀, hr₀U, hr₀_not⟩ := hex_miss
        have hr₀0 : r₀ ≠ 0 := (Finset.mem_erase.mp hr₀U).1
        set b_mod : ZMod N := -r₀⁻¹
        have hb_mod0 : b_mod ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr₀0)
        set b : ℕ := b_mod.val
        refine ⟨(b : ℝ) / (N : ℝ) + 1 / (3 * (N : ℝ) ^ 2), fun v hv => ?_⟩
        by_cases hv3N : v = 3 * N
        · subst hv3N
          have heq : ((b : ℝ) / (N : ℝ) + 1 / (3 * (N : ℝ) ^ 2)) * ((3 * N : ℕ) : ℝ) =
              1 / (N : ℝ) + (((3 * b : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp; ring
          rw [heq, dist1_add_int]
          exact le_of_eq (dist1_of_nonneg_le_half (by positivity)
            (by rw [div_le_div_iff₀ hNR two_pos]; linarith [show (5 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN5])).symm
        · have hv' : v ∈ V' := Finset.mem_erase.mpr ⟨hv3N, hv⟩
          obtain ⟨hv1, hv_hi, _, _⟩ := hV v hv
          have hv_lt3N : v < 3 * N := by dsimp only [N] at hv3N ⊢; omega
          have hbv_ne0 : (b : ZMod N) * (v : ZMod N) ≠ 0 := by
            rw [show (b : ZMod N) = b_mod from ZMod.natCast_zmod_val b_mod]
            exact mul_ne_zero hb_mod0 fun h0 =>
              hV'_nd_N v hv' ((ZMod.natCast_eq_zero_iff v N).mp h0)
          have hbv_nem1 : (b : ZMod N) * (v : ZMod N) ≠ -1 := by
            rw [show (b : ZMod N) = b_mod from ZMod.natCast_zmod_val b_mod]
            intro hm1
            have hvr₀ : (v : ZMod N) = r₀ := by
              have h1 : b_mod * r₀ = -1 := by dsimp only [b_mod]; rw [neg_mul, inv_mul_cancel₀ hr₀0]
              exact mul_left_cancel₀ hb_mod0 (hm1.trans h1.symm)
            exact hr₀_not (Finset.mem_image.mpr ⟨v, hv', hvr₀⟩)
          set rem : ℕ := (b * v) % N
          have hrem_lt : rem < N := Nat.mod_lt _ (by omega)
          have hrem_ne0 : rem ≠ 0 := by
            intro h0
            apply hbv_ne0
            rw [← Nat.cast_mul]
            exact (ZMod.natCast_eq_zero_iff (b * v) N).mpr (Nat.dvd_of_mod_eq_zero h0)
          have hrem_ne_last : rem ≠ N - 1 := by
            intro hlast
            apply hbv_nem1
            have hdvd : N ∣ b * v + 1 := by
              have hdiv : N * ((b * v) / N) + rem = b * v := Nat.div_add_mod (b * v) N
              have hmul : N * ((b * v) / N + 1) = N * ((b * v) / N) + N := Nat.mul_add_one N _
              rw [hlast] at hdiv
              exact ⟨(b * v) / N + 1, by omega⟩
            have hz0 : ((b * v + 1 : ℕ) : ZMod N) = 0 :=
              (ZMod.natCast_eq_zero_iff _ N).mpr hdvd
            push_cast at hz0
            exact eq_neg_of_add_eq_zero_left hz0
          have hrem_bounds : 1 ≤ rem ∧ rem ≤ N - 2 := by omega
          set q_bv : ℕ := (b * v) / N
          have hdiv_bv : b * v = N * q_bv + rem := (Nat.div_add_mod (b * v) N).symm
          have heq : ((b : ℝ) / (N : ℝ) + 1 / (3 * (N : ℝ) ^ 2)) * (v : ℝ) =
              ((q_bv : ℤ) : ℝ) +
                ((rem : ℝ) / (N : ℝ) + (v : ℝ) / (3 * (N : ℝ) ^ 2)) := by
            have hbvR : (b : ℝ) * (v : ℝ) = (N : ℝ) * (q_bv : ℝ) + (rem : ℝ) := by
              exact_mod_cast hdiv_bv
            have hN_ne : (N : ℝ) ≠ 0 := hNR.ne'
            calc ((b : ℝ) / (N : ℝ) + 1 / (3 * (N : ℝ) ^ 2)) * (v : ℝ)
                = ((b : ℝ) * (v : ℝ)) / (N : ℝ) + (v : ℝ) / (3 * (N : ℝ) ^ 2) := by ring
              _ = ((N : ℝ) * (q_bv : ℝ) + (rem : ℝ)) / (N : ℝ) +
                    (v : ℝ) / (3 * (N : ℝ) ^ 2) := by rw [hbvR]
              _ = ((q_bv : ℤ) : ℝ) +
                    ((rem : ℝ) / (N : ℝ) + (v : ℝ) / (3 * (N : ℝ) ^ 2)) := by
                  rw [Int.cast_natCast]; field_simp; ring
          rw [heq]
          apply le_dist1_of_mem (q_bv : ℤ)
          · have h1 : 1 / (N : ℝ) ≤ (rem : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hrem_bounds.1) hNR.le
            have h2 : 0 ≤ (v : ℝ) / (3 * (N : ℝ) ^ 2) := by positivity
            linarith
          · have h1 : (rem : ℝ) / (N : ℝ) ≤ ((N : ℝ) - 2) / (N : ℝ) := by
              apply div_le_div_of_nonneg_right _ hNR.le
              have : (rem : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : rem + 2 ≤ N)
              linarith
            have h2 : (v : ℝ) / (3 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hNR]
              have hvR : (v : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hv_lt3N.le
              nlinarith
            have hsum : ((N : ℝ) - 2) / (N : ℝ) + 1 / (N : ℝ) = 1 - 1 / (N : ℝ) := by
              field_simp; ring
            linarith
      · -- `3 * N ∉ V`: `t'' = 1 / N` clears all of `V` since `N, 2N, 3N ∉ V`!
        refine ⟨1 / (N : ℝ), fun v hv => ?_⟩
        have hnd : ¬ N ∣ v := by
          intro hdvd
          obtain ⟨hv1, hv_hi, _, _⟩ := hV v hv
          obtain ⟨k, rfl⟩ := hdvd
          have hk_pos : 0 < k := by
            rcases k with _ | k
            · simp at hv1
            · omega
          have hk_le3 : k ≤ 3 := by
            by_contra h4
            have hmul : N * 4 ≤ N * k := Nat.mul_le_mul_left N (by omega)
            dsimp only [N] at hv_hi hmul; omega
          have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk123 with rfl | rfl | rfl
          · exact hN_not_V (by simpa using hv)
          · exact h2N_not_V (by simpa [mul_comm] using hv)
          · exact h3N_in_V (by simpa [mul_comm] using hv)
        rw [one_div_mul_eq_div]
        exact dist1_div_ge_of_not_dvd (by omega) hnd
    · by_cases hy_eq2 : y = 2
      · -- Case `y = 2`: `foldedMul p 2 z = 2` forces `z = 1`, so `1, 2N ∉ V` and `2N - 1 ∉ V`;
        -- test `t' = 1 / (2 * N)`!
        subst hy_eq2
        have h2_mem_U : 2 ∈ foldedUniv p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h2z_2 : foldedMul p 2 z = 2 := by
          rw [← hfy]
          exact classOf_natCast_of_mem_foldedUniv hp3 h2_mem_U
        have hz_eq1 : z = 1 := by
          unfold foldedMul foldedMod at h2z_2
          have hlt2p : 2 * z < p := by omega
          rw [Nat.mod_eq_of_lt hlt2p] at h2z_2
          rcases le_total (2 * z) (p - 2 * z) with hle | hge
          · rw [Nat.min_eq_left hle] at h2z_2; omega
          · rw [Nat.min_eq_right hge] at h2z_2; omega
        have h1_not_V : 1 ∉ V := by
          intro h1V
          have hf1 : fold p (1 : ℤ) = z := by
            rw [hz_eq1]; exact classOf_natCast_of_mem_foldedUniv hp3 (one_mem_foldedUniv hp3)
          have hm : 1 ∈ classV z := Finset.mem_filter.mpr ⟨h1V, hf1⟩
          rw [hz_empty] at hm; exact Finset.notMem_empty 1 hm
        have h2N_not_V : 2 * N ∉ V := by
          intro h2NV
          have hf2N : fold p ((2 * N : ℕ) : ℤ) = z := by
            rw [hz_eq1]
            have hmod : ((2 * N : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] :=
              Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
            unfold fold; rw [classOf_congr hmod, classOf_neg hp.pos]
            exact classOf_natCast_of_mem_foldedUniv hp3 (one_mem_foldedUniv hp3)
          have hm : 2 * N ∈ classV z := Finset.mem_filter.mpr ⟨h2NV, hf2N⟩
          rw [hz_empty] at hm; exact Finset.notMem_empty (2 * N) hm
        have h2Nm1_not_V : 2 * N - 1 ∉ V := by
          intro hV_m1
          have hf_m1 : fold p ((2 * N - 1 : ℕ) : ℤ) = foldedMul p 2 z := by
            rw [h2z_2]
            have hmod : ((2 * N - 1 : ℕ) : ℤ) ≡ -2 [ZMOD (p : ℤ)] :=
              Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
            unfold fold; rw [classOf_congr hmod, classOf_neg hp.pos]
            exact classOf_natCast_of_mem_foldedUniv hp3 h2_mem_U
          have hm : 2 * N - 1 ∈ classV (foldedMul p 2 z) := Finset.mem_filter.mpr ⟨hV_m1, hf_m1⟩
          rw [hy_eq, Finset.mem_singleton] at hm; omega
        refine ⟨1 / ((2 * N : ℕ) : ℝ), fun v hv => ?_⟩
        obtain ⟨hv1, hv_hi, hv_nep, _⟩ := hV v hv
        have hv_le3N : v ≤ 3 * N := by dsimp only [N] at hv_hi ⊢; omega
        have hrem_bounds : 2 ≤ v % (2 * N) ∧ v % (2 * N) + 2 ≤ 2 * N := by
          have hdiv := Nat.div_add_mod v (2 * N)
          have hlt := Nat.mod_lt v (by omega : 0 < 2 * N)
          have hq_le1 : v / (2 * N) ≤ 1 := by
            by_contra h2
            have hmul : (2 * N) * 2 ≤ (2 * N) * (v / (2 * N)) :=
              Nat.mul_le_mul_left (2 * N) (by omega)
            omega
          generalize v / (2 * N) = q_d at hdiv hq_le1
          generalize v % (2 * N) = r_m at hdiv hlt
          rcases (by omega : q_d = 0 ∨ q_d = 1) with rfl | rfl
          · simp only [mul_zero, zero_add] at hdiv
            subst hdiv
            refine ⟨?_, ?_⟩
            · by_contra hlt2
              have hv1_eq : r_m = 1 := by omega
              exact h1_not_V (hv1_eq ▸ hv)
            · by_contra hgt
              have hv_eq : r_m = 2 * N - 1 := by omega
              exact h2Nm1_not_V (hv_eq ▸ hv)
          · simp only [mul_one] at hdiv
            refine ⟨?_, by omega⟩
            by_contra hlt2
            rcases (by omega : r_m = 0 ∨ r_m = 1) with hr0 | hr1
            · rw [hr0, add_zero] at hdiv; exact h2N_not_V (hdiv ▸ hv)
            · rw [hr1] at hdiv; exact hv_nep (by omega)
        have hdist := dist1_div_ge_of_mod_bounds (a := v) (m := 2 * N) (k := 2)
          (by omega) hrem_bounds.1 hrem_bounds.2
        have h2_div : (2 : ℝ) / ((2 * N : ℕ) : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp
        rw [one_div_mul_eq_div, ← h2_div]
        exact hdist
      · -- Case `y ≥ 3`: choose `a` with `a * y ≡ 2 [ZMOD p]` and test `t = a / p + 1 / (N * p * y)`
        have hy3_ge : 3 ≤ y := by omega
        have hcop_yp : Nat.Coprime y p := by
          rw [Nat.coprime_comm]
          exact hp.coprime_iff_not_dvd.mpr fun hd => hv_nd_p y hyV (Int.natCast_dvd_natCast.mpr hd)
        obtain ⟨u_y, v_y, huy⟩ := Nat.isCoprime_iff_coprime.mpr hcop_yp
        set a : ℤ := 2 * u_y
        have hay : a * (y : ℤ) ≡ 2 [ZMOD (p : ℤ)] :=
          Int.modEq_iff_dvd.mpr ⟨2 * v_y, by dsimp only [a]; linarith⟩
        have hcop_ap : IsCoprime a (p : ℤ) := by
          have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
          have hcop_u : IsCoprime u_y (p : ℤ) := ⟨(y : ℤ), v_y, by linarith⟩
          exact hcop2.mul_left hcop_u
        -- Also `a * z ≡ ±1 [ZMOD p]`
        have haz_pm1 : a * (z : ℤ) ≡ 1 [ZMOD (p : ℤ)] ∨ a * (z : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
          obtain ⟨ε₁, hε₁, hm₁⟩ := exists_sign_classOf_modEq hp.pos (y : ℤ)
          obtain ⟨ε₂, hε₂, hm₂⟩ := exists_sign_classOf_modEq hp.pos (2 * (z : ℤ))
          have hfc_eq : (classOf p (y : ℤ) : ℤ) = (classOf p (2 * (z : ℤ)) : ℤ) := by
            have h1 : classOf p (y : ℤ) = foldedMul p 2 z := hfy
            have h2 : classOf p (2 * (z : ℤ)) = foldedMul p 2 z := (hfn_p2 z hzU).symm
            exact_mod_cast h1.trans h2.symm
          rw [← hfc_eq] at hm₂
          have heq_m : ε₁ * (y : ℤ) ≡ ε₂ * (2 * (z : ℤ)) [ZMOD (p : ℤ)] := hm₁.symm.trans hm₂
          have ha_mul := heq_m.mul_left a
          have hlhs : a * (ε₁ * (y : ℤ)) ≡ 2 * ε₁ [ZMOD (p : ℤ)] := by
            have h := hay.mul_left ε₁; simpa [mul_comm, mul_left_comm, mul_assoc] using h
          have hcomb : 2 * (a * (z : ℤ)) ≡ 2 * (ε₁ * ε₂) [ZMOD (p : ℤ)] := by
            have h1 := (hlhs.symm.trans ha_mul).mul_left ε₂
            have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> ring
            have heq_r : ε₂ * (a * (ε₂ * (2 * (z : ℤ)))) = (ε₂ * ε₂) * (2 * (a * (z : ℤ))) := by ring
            rw [heq_r, hε₂_sq, one_mul] at h1
            simpa [mul_comm, mul_left_comm, mul_assoc] using h1.symm
          have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
          have hdvd_sub : (p : ℤ) ∣ a * (z : ℤ) - ε₁ * ε₂ := by
            have h2d : (p : ℤ) ∣ 2 * (a * (z : ℤ) - ε₁ * ε₂) := by
              have h := Int.modEq_iff_dvd.mp hcomb.symm
              convert h using 1; ring
            exact hcop2.symm.dvd_of_dvd_mul_left h2d
          have hmod_az : a * (z : ℤ) ≡ ε₁ * ε₂ [ZMOD (p : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨-(hdvd_sub.choose), by linarith [hdvd_sub.choose_spec]⟩
          rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
          · left; simpa using hmod_az
          · right; simpa using hmod_az
          · right; simpa using hmod_az
          · left; simpa using hmod_az
        set t : ℝ := (a : ℝ) / (p : ℝ) + 1 / ((N : ℝ) * (p : ℝ) * (y : ℝ))
        have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
        refine ⟨t, fun v hv => ?_⟩
        by_cases hvy : v = y
        · -- `v = y`: `t * y ≡ (2 + 1 / N) / p = 1 / N (mod 1)`
          subst hvy
          obtain ⟨q_y, hq_y⟩ := Int.modEq_iff_dvd.mp hay.symm
          have hay_eq : a * (v : ℤ) = 2 + (p : ℤ) * q_y := by linarith
          have htv : t * (v : ℝ) = 1 / (N : ℝ) + (q_y : ℝ) := by
            have h1 : (a : ℝ) * (v : ℝ) = 2 + (p : ℝ) * (q_y : ℝ) := by exact_mod_cast hay_eq
            have hpNR : (p : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast hp_eq
            calc t * (v : ℝ)
                = ((a : ℝ) * (v : ℝ)) / (p : ℝ) + 1 / ((N : ℝ) * (p : ℝ)) := by
                    dsimp only [t]; field_simp
              _ = (2 + (p : ℝ) * (q_y : ℝ)) / (p : ℝ) + 1 / ((N : ℝ) * (p : ℝ)) := by rw [h1]
              _ = 1 / (N : ℝ) + (q_y : ℝ) := by field_simp; linarith
          rw [htv, dist1_add_int]
          exact le_of_eq (dist1_of_nonneg_le_half (by positivity)
            (by rw [div_le_div_iff₀ hNR two_pos]; linarith [show (5 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN5])).symm
        · -- `v ≠ y`: centered residue `r` of `a * v` mod `p` has `3 ≤ |r| ≤ N`
          obtain ⟨hv1, hv_hi, _, _⟩ := hV v hv
          have hv_le3N : v ≤ 3 * N := by dsimp only [N] at hv_hi ⊢; omega
          obtain ⟨q_div, r, hav_eq, hr_abs, hr_lo, hr_hi⟩ :=
            exists_centered_mod_two_mul_add_one (N := N) (a * (v : ℤ))
          rw [← hp_eq] at hav_eq hr_abs
          have hr_ge3 : 3 ≤ r.natAbs := by
            rw [hr_abs]
            by_contra hlt3
            have hc012 : classOf p (a * (v : ℤ)) = 0 ∨ classOf p (a * (v : ℤ)) = 1 ∨
                classOf p (a * (v : ℤ)) = 2 := by omega
            obtain ⟨ε, hε, hm⟩ := exists_sign_classOf_modEq hp.pos (a * (v : ℤ))
            rcases hc012 with hc0 | hc1 | hc2
            · rw [hc0] at hm
              have hdvd_av : (p : ℤ) ∣ a * (v : ℤ) := by
                have h := Int.modEq_zero_iff_dvd.mp hm.symm
                rcases hε with rfl | rfl
                · simpa using h
                · simpa using h
              exact hv_nd_p v hv (hcop_ap.symm.dvd_of_dvd_mul_left hdvd_av)
            · rw [hc1] at hm
              have hfv : fold p (v : ℤ) = z := by
                rcases haz_pm1 with haz1 | hazm1
                · have hrhs : (z : ℤ) * (ε * (a * (v : ℤ))) ≡ ε * (v : ℤ) [ZMOD (p : ℤ)] := by
                    have h := haz1.mul_left (ε * (v : ℤ))
                    simpa [mul_comm, mul_left_comm, mul_assoc] using h
                  have h1 := (hm.mul_left (z : ℤ)).trans hrhs
                  unfold fold
                  have hc_eq := classOf_congr h1
                  push_cast at hc_eq
                  rw [mul_one, classOf_natCast_of_mem_foldedUniv hp3 hzU] at hc_eq
                  rcases hε with rfl | rfl
                  · simpa using hc_eq.symm
                  · simpa [classOf_neg hp.pos] using hc_eq.symm
                · have hrhs : (z : ℤ) * (ε * (a * (v : ℤ))) ≡ -(ε * (v : ℤ)) [ZMOD (p : ℤ)] := by
                    have h := hazm1.mul_left (ε * (v : ℤ))
                    simpa [mul_comm, mul_left_comm, mul_assoc] using h
                  have h1 := (hm.mul_left (z : ℤ)).trans hrhs
                  unfold fold
                  have hc_eq := classOf_congr h1
                  push_cast at hc_eq
                  rw [mul_one, classOf_natCast_of_mem_foldedUniv hp3 hzU] at hc_eq
                  rcases hε with rfl | rfl
                  · simpa [classOf_neg hp.pos] using hc_eq.symm
                  · simpa using hc_eq.symm
              have hm_z : v ∈ classV z := Finset.mem_filter.mpr ⟨hv, hfv⟩
              rw [hz_empty] at hm_z; exact Finset.notMem_empty v hm_z
            · rw [hc2] at hm
              have h2v_pm : 2 * (v : ℤ) ≡ 2 * ε * (y : ℤ) [ZMOD (p : ℤ)] := by
                have h1 := hm.symm.mul_left (y : ℤ)
                have h2 : (y : ℤ) * (ε * (a * (v : ℤ))) ≡ ε * (2 * (v : ℤ)) [ZMOD (p : ℤ)] := by
                  have h := hay.mul_left (ε * (v : ℤ))
                  simpa [mul_comm, mul_left_comm, mul_assoc] using h
                have h3 := (h2.symm.trans h1).mul_left ε
                have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
                have heq_l : ε * (ε * (2 * (v : ℤ))) = 2 * (v : ℤ) := by
                  rw [← mul_assoc, hε_sq, one_mul]
                rw [heq_l] at h3
                simpa [mul_comm, mul_left_comm, mul_assoc] using h3
              have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) :=
                Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
              have hdvd_vy : (p : ℤ) ∣ (v : ℤ) - ε * (y : ℤ) := by
                have h2d : (p : ℤ) ∣ 2 * ((v : ℤ) - ε * (y : ℤ)) := by
                  have h := Int.modEq_iff_dvd.mp h2v_pm.symm
                  convert h using 1; ring
                exact hcop2.symm.dvd_of_dvd_mul_left h2d
              have hv_mod_y : (v : ℤ) ≡ ε * (y : ℤ) [ZMOD (p : ℤ)] :=
                Int.modEq_iff_dvd.mpr ⟨-(hdvd_vy.choose), by linarith [hdvd_vy.choose_spec]⟩
              have hfv : fold p (v : ℤ) = foldedMul p 2 z := by
                unfold fold
                rw [classOf_congr hv_mod_y]
                rcases hε with rfl | rfl
                · simpa using hfy
                · simpa [classOf_neg hp.pos] using hfy
              have hm_2z : v ∈ classV (foldedMul p 2 z) := Finset.mem_filter.mpr ⟨hv, hfv⟩
              rw [hy_eq, Finset.mem_singleton] at hm_2z
              exact hvy hm_2z
          have hr_m3_bound : y = 3 → r = -3 → v ≤ 3 * N - 3 := by
            intro hy3_eq hr_eq_m3
            by_contra hgt
            have hv_cases : v = 3 * N - 2 ∨ v = 3 * N - 1 ∨ v = 3 * N := by omega
            have hdvd_2v9 : (p : ℤ) ∣ 2 * (v : ℤ) + 9 := by
              have h1 : 3 * a * (v : ℤ) ≡ -9 [ZMOD (p : ℤ)] := by
                have hav_mod : a * (v : ℤ) ≡ -3 [ZMOD (p : ℤ)] :=
                  Int.modEq_iff_dvd.mpr ⟨-q_div, by rw [hr_eq_m3] at hav_eq; linarith⟩
                simpa [mul_assoc] using hav_mod.mul_left 3
              have h2 : 3 * a * (v : ℤ) ≡ 2 * (v : ℤ) [ZMOD (p : ℤ)] := by
                have hay3 : a * 3 ≡ 2 [ZMOD (p : ℤ)] := by simpa [hy3_eq] using hay
                have h := hay3.mul_right (v : ℤ)
                simpa [mul_comm, mul_left_comm, mul_assoc] using h
              have h3 := (h2.symm.trans h1).add_right 9
              exact Int.modEq_zero_iff_dvd.mp (by simpa using h3)
            have hdvd_nat : p ∣ 2 * v + 9 := Int.natCast_dvd_natCast.mp hdvd_2v9
            rcases hv_cases with rfl | rfl | rfl
            · have heq_m : 2 * (3 * N - 2) + 9 = 2 + p * 3 := by omega
              rw [heq_m] at hdvd_nat
              have hrem := Nat.mod_eq_zero_of_dvd hdvd_nat
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hrem
              omega
            · have heq_m : 2 * (3 * N - 1) + 9 = 4 + p * 3 := by omega
              rw [heq_m] at hdvd_nat
              have hrem := Nat.mod_eq_zero_of_dvd hdvd_nat
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hrem
              omega
            · have heq_m : 2 * (3 * N) + 9 = 6 + p * 3 := by omega
              rw [heq_m] at hdvd_nat
              have hrem := Nat.mod_eq_zero_of_dvd hdvd_nat
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hrem
              omega
          exact punctured_triple_arith_step hN5 hp_eq hy3_ge hv1 hv_le3N
            hav_eq hr_lo hr_hi hr_ge3 hr_m3_bound

/-- First part of Theorem 1.4(b): `V ⊆ [1, 3 * K + 2] \ {2 * K + 3}`. -/
theorem hasLR_punctured_triple_box_base {K : ℕ} (hp : (2 * K + 3).Prime)
    {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 2 ∧ v ≠ 2 * K + 3) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) :=
  hasLR_punctured_triple_box_core hp hcard fun v hv =>
    let ⟨h1, h2, hne⟩ := hV v hv
    ⟨h1, by omega, hne, fun heq => absurd heq (by omega)⟩

/-- Second part of Theorem 1.4(b): `(K + 1).Prime` and `V ⊆ [1, 3 * K + 3] \ {2 * K + 3}`. -/
theorem hasLR_punctured_triple_box_prime_succ {K : ℕ} (hp : (2 * K + 3).Prime)
    (hK1 : (K + 1).Prime) {V : Finset ℕ} (hcard : V.card = K)
    (hV : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 3 ∧ v ≠ 2 * K + 3) :
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) :=
  hasLR_punctured_triple_box_core hp hcard fun v hv =>
    let ⟨h1, h2, hne⟩ := hV v hv
    ⟨h1, h2, hne, fun _ => hK1⟩

/-- **Theorem 1.4(b) (`hasLR_punctured_triple_box`).**
Whenever `(2 * K + 3).Prime`:
1. every `K`-element subset `V ⊆ [1, 3 * K + 2] \ {2 * K + 3}` clears `1 / (K + 1)`, and
2. if `(K + 1).Prime`, every `K`-element subset `V ⊆ [1, 3 * K + 3] \ {2 * K + 3}` clears
   `1 / (K + 1)`. -/
theorem hasLR_punctured_triple_box {K : ℕ} (hp : (2 * K + 3).Prime) :
    (∀ V : Finset ℕ, V.card = K →
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 2 ∧ v ≠ 2 * K + 3) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ))) ∧
    ((K + 1).Prime → ∀ V : Finset ℕ, V.card = K →
      (∀ v ∈ V, 1 ≤ v ∧ v ≤ 3 * K + 3 ∧ v ≠ 2 * K + 3) →
      ∃ t : ℝ, ∀ v ∈ V, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v : ℝ))) :=
  ⟨fun _ hcard hV => hasLR_punctured_triple_box_base hp hcard hV,
   fun hK1 _ hcard hV => hasLR_punctured_triple_box_prime_succ hp hK1 hcard hV⟩

end LonelyRunner
