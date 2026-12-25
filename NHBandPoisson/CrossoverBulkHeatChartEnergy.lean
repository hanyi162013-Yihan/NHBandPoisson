module

public import NHBandPoisson.CrossoverBulkRetainedHeatCutoff
public import NHBandPoisson.CrossoverBulkDecodedAngularExponentialEnergy

/-! The actual bulk heat chart provides all fixed exponential moments
of its decoded angular energy in either matrix norm. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 4500000 in
theorem exists_eventually_lintegral_exp_crossoverBulkChartDecodedAngularOperatorEnergy_le
    {T ε A : ℝ} (hT : 0<T) (hA : 0≤A)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (q : ℕ→ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n])
    (hChart : CrossoverBulkCompactChartData (k+1) l q ε ζ Z) :
    ∃ E : ℝ≥0∞,E≠⊤ ∧ ∀ᶠ n in atTop,
      (∫⁻ x,ENNReal.ofReal (Real.exp (A*∑ i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)^2))
        ∂ginibreSpectralHeatBridge (k+1) (t n) (l n))≤E := by
  obtain ⟨e,_,hHerm,hExp,hZero,hNorm⟩ := hChart.reference_log
  obtain ⟨b,C,hb,hb₁,hC,hMem⟩ := hChart.memory_bound
  let d : ℝ := ((k+1:ℕ):ℝ)
  obtain ⟨B,_,hB⟩ := exists_eventually_lintegral_exp_crossoverBulkDecodedAngularEnergy_le
    hT hb hb₁ hC.le (A:=A*d^2) (by positivity) l hl t ht ht₀ hTime ζ hHerm hExp hZero hNorm Z
    (fun _ _ ↦ (1:G)) hMem
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hB] with n hn
  refine (lintegral_mono fun x ↦ ?_).trans hn
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change A*(∑ i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)^2)≤
    (A*d^2)*(∑ i,‖crossoverCenterPhysicalAngularLog (1:G) (Z n x) i‖^2)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hNorm := ginibreMatrixOperatorNorm_le_rank_mul_l2Operator (ginibreCyclicCoordinateMatrix (Z n x) i)
  rw [norm_crossoverCenterPhysicalAngularLog_eq] 
  exact (pow_le_pow_left₀ (show 0≤ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i) from
    NNReal.coe_nonneg _) hNorm 2).trans_eq (mul_pow _ _ _)

end NHBandPoisson
