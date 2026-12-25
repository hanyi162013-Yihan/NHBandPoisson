module

public import NHBandPoisson.BalancedPathPartitionProportions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integration on the unit interval is approximated by equally
weighted left endpoints of a uniform grid. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def uniformLocationGrid (k : ℕ) (i : Fin (k+1)) : ℝ := (i.val:ℝ)/(k+1:ℝ)

theorem uniformLocationGrid_mem (k : ℕ) (i : Fin (k+1)) :
    uniformLocationGrid k i∈Icc (0:ℝ) 1 := by
  have hi : (i.val:ℝ)≤(k+1:ℝ) := by exact_mod_cast i.isLt.le
  exact ⟨by unfold uniformLocationGrid; positivity,(div_le_one (by positivity)).mpr hi⟩

theorem abs_uniformLocationGrid_sum_sub_integral_le (k : ℕ) (f : ℝ→ℝ)
    (hf : Continuous f) {d η : ℝ} (hd : 1/(k+1:ℝ)≤d)
    (hMod : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |f x-f y|≤η) :
    |(∑ i : Fin (k+1),(1/(k+1:ℝ))*f (uniformLocationGrid k i))-
      (∫ t in Icc (0:ℝ) 1,f t)|≤η := by
  let a (j : ℕ) := (j:ℝ)/(k+1:ℝ)
  have hk : 0<(k+1:ℝ) := by positivity
  have hMono : Monotone a := fun i j hij ↦ div_le_div_of_nonneg_right (by exact_mod_cast hij) hk.le
  have hStart : a 0=0 := by simp [a]
  have hEnd : a (k+1)=1 := by simp [a,hk.ne']
  have hWidth (j : ℕ) : a (j+1)-a j=1/(k+1:ℝ) := by
    unfold a
    rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (n:=k+1) (a:=a)
    (f:=f) (μ:=volume) (fun j _ ↦ hf.intervalIntegrable _ _)
  rw [hStart,hEnd,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at hSum
  unfold uniformLocationGrid
  rw [← hSum,Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (1/(k+1:ℝ))*f (a j)),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j∈Finset.range (k+1),η*(1/(k+1:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hab : a j≤a (j+1) := hMono (Nat.le_succ _)
      have hLo : 0≤a j := hStart ▸ hMono (Nat.zero_le j)
      have hHi : a (j+1)≤1 := hEnd ▸ hMono (Nat.succ_le_iff.mpr hj')
      have hConst : IntervalIntegrable (fun _ : ℝ ↦ f (a j)) volume (a j) (a (j+1)) :=
        continuous_const.intervalIntegrable _ _
      have hConstEq : (∫ _ in a j..a (j+1),f (a j))=(1/(k+1:ℝ))*f (a j) := by
        rw [intervalIntegral.integral_const,hWidth,smul_eq_mul]
      rw [← hConstEq,← intervalIntegral.integral_sub hConst (hf.intervalIntegrable _ _),
        ← Real.norm_eq_abs,← hWidth j,← abs_of_nonneg (sub_nonneg.mpr hab)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact hMod (a j) ⟨hLo,hab.trans hHi⟩ t ⟨hLo.trans ht.1.le,ht.2.trans hHi⟩
        (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
            exact (sub_le_sub_right ht.2 _).trans ((hWidth j).le.trans hd))
    _ = η := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp

end NHBandPoisson
