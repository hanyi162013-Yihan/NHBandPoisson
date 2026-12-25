module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # An elementary square-root bound for the maximal binomial layer

The squared bound follows by induction from the exact central-binomial
recurrence. No asymptotic formula for factorials is needed.
-/

@[expose] public section
namespace PeriodicBands

theorem centralBinom_squared_bound (n : ℕ) :
    (n + 1) * (Nat.centralBinom n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := Nat.succ_mul_centralBinom_succ n
    have hsq := congrArg (fun x : ℕ => x ^ 2) hr
    have hpoly : (n + 2) * (2 * n + 1) ^ 2 ≤ 4 * (n + 1) ^ 3 := by
      nlinarith
    have hmain :
        (n + 1) ^ 2 * ((n + 2) * Nat.centralBinom (n + 1) ^ 2) ≤
          (n + 1) ^ 2 * (16 * 16 ^ n) := calc
      _ = 4 * ((n + 2) * (2 * n + 1) ^ 2) * Nat.centralBinom n ^ 2 := by
        nlinarith [hsq]
      _ ≤ 4 * (4 * (n + 1) ^ 3) * Nat.centralBinom n ^ 2 := by gcongr
      _ = (n + 1) ^ 2 * (16 * ((n + 1) * Nat.centralBinom n ^ 2)) := by ring
      _ ≤ (n + 1) ^ 2 * (16 * 16 ^ n) := by gcongr
    have hh := Nat.le_of_mul_le_mul_left hmain (by positivity : 0 < (n + 1) ^ 2)
    simpa [pow_succ, Nat.mul_comm, Nat.add_assoc] using hh

theorem middle_choose_squared_bound (k : ℕ) :
    (k + 1) * (k.choose (k / 2)) ^ 2 ≤ 2 * 4 ^ k := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
  · have h := centralBinom_squared_bound n
    have hm : (2 * n + 1) ≤ 2 * (n + 1) := by omega
    simpa [Nat.centralBinom, Nat.mul_div_right, pow_mul] using
      (calc
        (2 * n + 1) * Nat.centralBinom n ^ 2 ≤
            2 * ((n + 1) * Nat.centralBinom n ^ 2) := by nlinarith
        _ ≤ 2 * 16 ^ n := Nat.mul_le_mul_left 2 h)
  · have h := centralBinom_squared_bound n
    have hc : (2 * n + 1).choose n ≤ 2 * Nat.centralBinom n := by
      by_cases hn : n = 0
      · subst n; simp [Nat.centralBinom]
      · have hp := Nat.choose_le_middle (n - 1) (2 * n)
        have hd' : 2 * n / 2 = n := by omega
        rw [hd'] at hp
        rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero hn)]
        change (2 * n).choose (n - 1) + (2 * n).choose n ≤ 2 * (2 * n).choose n
        omega
    have hd : (2 * n + 1) / 2 = n := by omega
    rw [hd]
    calc
      (2 * n + 1 + 1) * ((2 * n + 1).choose n) ^ 2 ≤
          (2 * n + 2) * (2 * Nat.centralBinom n) ^ 2 := by gcongr
      _ = 8 * ((n + 1) * Nat.centralBinom n ^ 2) := by ring
      _ ≤ 8 * 16 ^ n := Nat.mul_le_mul_left 8 h
      _ = 2 * 4 ^ (2 * n + 1) := by rw [pow_succ, pow_mul]; ring

theorem middle_choose_probability_decay (k : ℕ) :
    (k.choose (k / 2) : ℝ) / 2 ^ k ≤ Real.sqrt 2 / Real.sqrt (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hs := middle_choose_squared_bound k
  have hs' : (k + 1 : ℝ) * (k.choose (k / 2) : ℝ) ^ 2 ≤ 2 * (2 ^ k : ℝ) ^ 2 := by
    have he : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl
    rw [he] at hs
    exact_mod_cast hs
  apply (div_le_div_iff₀ hp (Real.sqrt_pos.2 hk)).2
  have hsq1 := Real.sq_sqrt hk.le
  have hsq2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : 0 ≤ (k.choose (k / 2) : ℝ) * Real.sqrt (k + 1) := by positivity
  have hn' : 0 ≤ Real.sqrt 2 * (2 : ℝ) ^ k := by positivity
  nlinarith [sq_nonneg ((k.choose (k / 2) : ℝ) * Real.sqrt (k + 1) -
    Real.sqrt 2 * (2 : ℝ) ^ k)]

end PeriodicBands
