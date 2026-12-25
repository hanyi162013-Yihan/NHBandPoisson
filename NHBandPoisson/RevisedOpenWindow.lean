module

public import NHBandPoisson.RevisedOpenTables

/-! A discrete cutoff for the integer cells in C.4. Averaging an interval
indicator twice gives the required first and mixed differences by finite
telescoping, including the case of two marks in the same cell. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {M : ℕ} {x R : ℝ} {f : ℝ → ℝ}

def smooth (M : ℕ) (f : ℝ → ℝ) (x : ℝ) := (∑ k ∈ range M, f (x+k)) / M

theorem smooth_unit (hM : 0 < M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ℝ) :
    0 ≤ smooth M f x ∧ smooth M f x ≤ 1 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  unfold smooth
  refine ⟨div_nonneg (sum_nonneg fun k _ ↦ (hf _).1) hp.le, (div_le_one hp).mpr ?_⟩
  simpa using (sum_le_sum (s := range M) fun k _ ↦ (hf (x+k)).2)

theorem smooth_constant (hM : 0 < M) {c : ℝ}
    (hc : ∀ k ∈ range M, f (x+k) = c) : smooth M f x = c := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  rw [smooth, sum_congr rfl hc, sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem smooth_step (M : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    smooth M f (x+1) - smooth M f x = (f (x+M) - f x)/M := by
  rw [smooth,smooth,← sub_div,← sum_sub_distrib]
  have he : ∀ k : ℕ, x+1+k = x+((k+1:ℕ):ℝ) := fun k ↦ by push_cast; ring
  simp_rw [he]
  simpa using congrArg (fun a : ℝ ↦ a/M) (sum_range_sub (fun k : ℕ ↦ f (x+k)) M)

theorem smooth_diff (_hM : 0 < M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ℝ) :
    |smooth M f (x+1) - smooth M f x| ≤ (M:ℝ)⁻¹ := by
  rw [smooth_step,abs_div,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M), ← one_div]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (Nat.cast_nonneg _)
  · linarith [(hf x).2,(hf (x+M)).1]
  · linarith [(hf x).1,(hf (x+M)).2]

theorem smooth_second (hM : 0 < M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ℝ) :
    |smooth M (smooth M f) (x+1+1) - smooth M (smooth M f) (x+1)
      - smooth M (smooth M f) (x+1) + smooth M (smooth M f) x| ≤ 2/(M:ℝ)^2 := by
  have he (a b c : ℝ) : a-b+c = a-(b-c) := by ring
  rw [he,smooth_step,smooth_step,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  rw [show smooth M f (x+1+M) - smooth M f (x+1) -
      (smooth M f (x+M) - smooth M f x) =
      (smooth M f (x+M+1) - smooth M f (x+M)) -
        (smooth M f (x+1) - smooth M f x) by rw [add_right_comm x]; ring]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (smooth_diff hM hf _) (smooth_diff hM hf _))) (Nat.cast_nonneg _)).trans_eq ?_
  ring

def indicator (M : ℕ) (R : ℝ) (x : ℝ) : ℝ :=
  if |x-M| ≤ R+M then 1 else 0

def window (M : ℕ) (R : ℝ) := smooth M (smooth M (indicator M R))

theorem indicator_unit (M : ℕ) (R x : ℝ) : 0 ≤ indicator M R x ∧ indicator M R x ≤ 1 := by
  unfold indicator
  split <;> simp

theorem window_unit (hM : 0 < M) (R x : ℝ) : 0 ≤ window M R x ∧ window M R x ≤ 1 :=
  smooth_unit hM (smooth_unit hM (indicator_unit _ _)) x

theorem window_diff (hM : 0 < M) (R x : ℝ) :
    |window M R (x-1) - window M R x| ≤ (M:ℝ)⁻¹ := by
  rw [abs_sub_comm]
  simpa [window] using smooth_diff hM (smooth_unit hM (indicator_unit M R)) (x-1)

theorem window_second (hM : 0 < M) (R x : ℝ) :
    |window M R (x-1-1) - window M R (x-1) - window M R (x-1) + window M R x| ≤
      2/(M:ℝ)^2 := by
  have h := smooth_second hM (indicator_unit M R) (x-1-1)
  rw [sub_add_cancel,sub_add_cancel] at h
  unfold window
  convert h using 2
  ring

theorem window_one (hM : 0 < M) (h : |x| ≤ R) : window M R x = 1 := by
  apply smooth_constant hM
  intro i hi
  apply smooth_constant hM
  intro j hj
  have hi' : (i:ℝ) < M := by exact_mod_cast mem_range.mp hi
  have hj' : (j:ℝ) < M := by exact_mod_cast mem_range.mp hj
  apply ite_eq_left
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem window_support (hM : 0 < M) (h : window M R x ≠ 0) : |x| ≤ R+2*M := by
  by_contra hn
  apply h
  apply smooth_constant hM
  intro i hi
  apply smooth_constant hM
  intro j hj
  have hi' : (i:ℝ) < M := by exact_mod_cast mem_range.mp hi
  have hj' : (j:ℝ) < M := by exact_mod_cast mem_range.mp hj
  apply ite_eq_right
  intro he
  apply hn
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
    (Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end NHBandPoisson.RevisedOpen
