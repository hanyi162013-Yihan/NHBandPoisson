module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! A uniform Gaussian tail permits summing the fixed-winding
limits, including signed or complex bounded tests. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def crossoverGaussianWindingWeight (T : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-(2*Real.pi^2/T)*(m:ℝ)^2)

private theorem summable_crossoverGaussianIntegerEnvelope {c : ℝ} (hc : 0<c) :
    Summable (fun m : ℤ ↦ Real.exp (-c*|(m:ℝ)|)) := by
  have h : Summable (fun j : ℕ ↦ Real.exp (-c*(j:ℝ))) := by
    simpa only [mul_comm (-c)] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hAbs (j : ℕ) : |(j:ℝ)|=(j:ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,hAbs] using h

private theorem abs_int_cast_le_sq (m : ℤ) : |(m:ℝ)|≤(m:ℝ)^2 := by
  by_cases hm : m=0
  · simp [hm]
  · have h : 1≤|(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (m:ℝ)),sq_abs (m:ℝ)]

theorem crossoverGaussianWindingWeight_le_envelope {A T : ℝ} (hT : 0<T) (hTA : T≤A) (m : ℤ) :
    crossoverGaussianWindingWeight T m≤Real.exp (-(2*Real.pi^2/A)*|(m:ℝ)|) := by
  unfold crossoverGaussianWindingWeight
  apply Real.exp_le_exp.mpr
  have hA : 0<A := hT.trans_le hTA
  rw [neg_mul,neg_mul]
  apply neg_le_neg
  have hC : 2*Real.pi^2/A≤2*Real.pi^2/T :=
    div_le_div_of_nonneg_left (by positivity) hT hTA
  exact mul_le_mul hC (abs_int_cast_le_sq m) (abs_nonneg _) (by positivity)

theorem summable_crossoverGaussianWindingWeight {T : ℝ} (hT : 0<T) :
    Summable (crossoverGaussianWindingWeight T) := by
  refine (summable_crossoverGaussianIntegerEnvelope (c:=2*Real.pi^2/T) (by positivity)).of_nonneg_of_le
    (fun m ↦ Real.exp_nonneg _) ?_
  exact fun m ↦ crossoverGaussianWindingWeight_le_envelope hT le_rfl m

set_option maxHeartbeats 3000000 in
theorem tendsto_crossoverGaussianWindingWeightedSum
    (T : ℕ → ℝ) {T₀ : ℝ} (hT₀ : 0<T₀) (hT : Tendsto T atTop (𝓝 T₀))
    (f : ℕ → ℤ → ℂ) (f₀ : ℤ → ℂ) (hF : ∀ m, Tendsto (fun n ↦ f n m) atTop (𝓝 (f₀ m)))
    {C : ℝ} (hC : 0≤C) (hBound : ∀ᶠ n in atTop, ∀ m, ‖f n m‖≤C) :
    Tendsto (fun n ↦ ∑' m : ℤ, (crossoverGaussianWindingWeight (T n) m:ℂ)*f n m) atTop
      (𝓝 (∑' m : ℤ, (crossoverGaussianWindingWeight T₀ m:ℂ)*f₀ m)) := by
  let A := T₀+1
  let c := 2*Real.pi^2/A
  have hA : 0<A := by unfold A; linarith
  have hc : 0<c := by unfold c; positivity
  have hSumm := (summable_crossoverGaussianIntegerEnvelope hc).mul_left C
  apply tendsto_tsum_of_dominated_convergence hSumm
  · intro m
    have hW : Tendsto (fun n ↦ crossoverGaussianWindingWeight (T n) m) atTop
        (𝓝 (crossoverGaussianWindingWeight T₀ m)) := by
      unfold crossoverGaussianWindingWeight
      exact (Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x:=2*Real.pi^2)).div hT hT₀.ne').neg.mul_const ((m:ℝ)^2)))
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hW).mul (hF m)
  · filter_upwards [hBound,hT.eventually (Ioi_mem_nhds hT₀),
      hT.eventually (Iio_mem_nhds (lt_add_one T₀))] with n hn hn₀ hn₁ m
    have hW : 0≤crossoverGaussianWindingWeight (T n) m := Real.exp_nonneg _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hW,mul_comm C]
    exact mul_le_mul (crossoverGaussianWindingWeight_le_envelope hn₀ hn₁.le m) (hn m) (norm_nonneg _)
      (Real.exp_nonneg _)

end NHBandPoisson
