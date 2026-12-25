module

public import NHBandPoisson.UnitExponentialMaximumConcentration

/-! The variance of an average of independently sampled real observations
is the one-sample variance divided by the number of samples. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def iidRealAverage {W : ℕ} (f : Ω → ℝ) (x : Fin W → Ω) : ℝ :=
  (W : ℝ)⁻¹ * ∑ j, f (x j)

set_option maxHeartbeats 2600000 in
theorem measureReal_iidRealAverage_far_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    {W : ℕ} (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin W ↦ μ)).real {x | ε ≤ |iidRealAverage f x - ∫ y, f y ∂μ|} ≤
      (W : ℝ)⁻¹ * variance f μ / ε ^ 2 := by
  let ν := Measure.pi (fun _ : Fin W ↦ μ)
  let F (j : Fin W) (x : Fin W → Ω) := f (x j)
  have hEval (j : Fin W) : MeasurePreserving (fun x : Fin W → Ω ↦ x j) ν μ :=
    measurePreserving_eval (fun _ : Fin W ↦ μ) j
  have hF (j : Fin W) : MemLp (F j) 2 ν := hLp.comp_measurePreserving (hEval j)
  have hS := memLp_finsetSum (μ := ν) (Finset.univ : Finset (Fin W)) fun j _ ↦ hF j
  have hA : MemLp (iidRealAverage f) 2 ν := by
    change MemLp (fun x : Fin W → Ω ↦ (W : ℝ)⁻¹ * ∑ j, F j x) 2 ν
    simpa only [Finset.sum_apply] using hS.const_mul (W : ℝ)⁻¹
  have hMean (j : Fin W) : (∫ x, F j x ∂ν) = ∫ x, f x ∂μ := by
    have h := integral_map (μ := ν) (hEval j).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hEval j).map_eq] at h
    exact h.symm
  have hW₀ : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hInt : (∫ x, iidRealAverage f x ∂ν) = ∫ x, f x ∂μ := by
    change (∫ x, (W : ℝ)⁻¹ * ∑ j, F j x ∂ν) = _
    rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ (hF j).integrable (by norm_num))]
    simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hW₀, one_mul]
  have hSum : variance (∑ j, F j) ν = W * variance f μ := by
    change variance (∑ j : Fin W, fun x : Fin W → Ω ↦ f (x j)) (Measure.pi (fun _ : Fin W ↦ μ)) = _
    rw [variance_sum_pi (X := fun _ ↦ f) (fun _ ↦ hLp)]
    simp [nsmul_eq_mul]
  have hVar : variance (iidRealAverage f) ν = (W : ℝ)⁻¹ * variance f μ := by
    have hEq : iidRealAverage f = fun x : Fin W → Ω ↦ (W : ℝ)⁻¹ * (∑ j, F j) x := by
      funext x
      simp [iidRealAverage, F, Finset.sum_apply]
    rw [hEq, variance_const_mul, hSum]
    field_simp
  have h := meas_ge_le_variance_div_sq hA hε
  rw [hInt, hVar] at h
  have hNonneg : 0 ≤ (W : ℝ)⁻¹ * variance f μ / ε ^ 2 :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (variance_nonneg _ _)) (sq_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hNonneg)

theorem tendsto_measureReal_iidRealAverage_far
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (Measure.pi (fun _ : Fin W ↦ μ)).real
      {x | ε ≤ |iidRealAverage f x - ∫ y, f y ∂μ|}) atTop (𝓝 0) := by
  have hInv : Tendsto (fun W : ℕ ↦ (W : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUp : Tendsto (fun W : ℕ ↦ (W : ℝ)⁻¹ * variance f μ / ε ^ 2) atTop (𝓝 0) := by
    simpa using (hInv.mul_const (variance f μ)).div_const (ε ^ 2)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hUp
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with W hW
  exact measureReal_iidRealAverage_far_le μ hf hLp hW hε

end NHBandPoisson
