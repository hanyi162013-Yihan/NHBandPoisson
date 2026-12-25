module

public import NHBandPoisson.GaussianRowArrayTranspose
public import NHBandPoisson.GaussianRowGramCoordinateMoments
public import NHBandPoisson.IidComplexAverageConcentration

/-! The normalized Gram matrix of a fixed number of Gaussian rows
converges to the identity as the number of columns grows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def averagedComplexRowGram {W : ℕ} (z : Matrix I (Fin W) ℂ) : Matrix I I ℂ :=
  (((W : ℝ)⁻¹ : ℝ) : ℂ) • complexRowGram z

theorem averagedComplexRowGram_apply {W : ℕ} (z : Matrix I (Fin W) ℂ) (i j : I) :
    averagedComplexRowGram z i j = iidComplexAverage (circularGramProduct i j) zᵀ := rfl

theorem continuous_averagedComplexRowGram (W : ℕ) :
    Continuous (averagedComplexRowGram (I := I) (W := W)) := by
  change Continuous (fun z : Matrix I (Fin W) ℂ ↦ (((W : ℝ)⁻¹ : ℝ) : ℂ) • complexRowGram z)
  exact (continuous_const (y := (((W : ℝ)⁻¹ : ℝ) : ℂ))).smul
    (continuous_complexRowGram (I := I) (J := Fin W))

set_option maxHeartbeats 2900000 in
theorem tendsto_measureReal_averagedComplexRowGram_entry_far (i j : I)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real
      {z | ε ≤ dist (averagedComplexRowGram z i j) ((1 : Matrix I I ℂ) i j)}) atTop (𝓝 0) := by
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1 / 2))
  let f := circularGramProduct i j
  let m := (1 : Matrix I I ℂ) i j
  have hMean : (∫ x, f x ∂μ) = m := integral_circularGramProduct i j
  have h := tendsto_measureReal_iidComplexAverage_far μ (continuous_circularGramProduct i j).measurable
    (memLp_circularGramProduct_two i j) hε
  rw [hMean] at h
  refine h.congr fun W ↦ ?_
  let B : Set (Matrix (Fin W) I ℂ) := {z | ε ≤ ‖iidComplexAverage f z - m‖}
  have hF : Continuous (iidComplexAverage (W := W) f) :=
    continuous_const.mul (continuous_finsetSum _ fun j' _ ↦
      (continuous_circularGramProduct i j).comp (continuous_apply j'))
  have hB : MeasurableSet B := measurableSet_le measurable_const ((hF.sub continuous_const).norm.measurable)
  have hP := measurePreserving_transpose_circularGaussianRowArray (I := I) (J := Fin W) (1 / 2)
  have hEvent : {z : Matrix I (Fin W) ℂ | ε ≤ dist (averagedComplexRowGram z i j) m} =
      Matrix.transpose ⁻¹' B := by
    ext z
    change (ε ≤ dist (averagedComplexRowGram z i j) m) ↔ ε ≤ ‖iidComplexAverage f zᵀ - m‖
    rw [dist_eq_norm, averagedComplexRowGram_apply]
  rw [hEvent]
  change (circularGaussianRowArrayLaw (Fin W) I (1 / 2)).real B =
    (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real (Matrix.transpose ⁻¹' B)
  rw [← map_measureReal_apply hP.measurable hB, hP.map_eq]

theorem tendsto_measureReal_averagedComplexRowGram_far {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real
      {z | ε ≤ dist (averagedComplexRowGram z) (1 : Matrix I I ℂ)}) atTop (𝓝 0) := by
  let μ W := circularGaussianRowArrayLaw I (Fin W) (1 / 2)
  let B W (p : I × I) : Set (Matrix I (Fin W) ℂ) :=
    {z | ε ≤ dist (averagedComplexRowGram z p.1 p.2) ((1 : Matrix I I ℂ) p.1 p.2)}
  have hSum : Tendsto (fun W ↦ ∑ p, (μ W).real (B W p)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (I × I))
      (fun p _ ↦ tendsto_measureReal_averagedComplexRowGram_entry_far p.1 p.2 hε)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  refine Eventually.of_forall fun W ↦ (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (B W))
  intro z hz
  change ε ≤ dist (averagedComplexRowGram z) (1 : Matrix I I ℂ) at hz
  by_contra h
  apply (not_lt_of_ge hz)
  apply (dist_pi_lt_iff hε).mpr
  intro i
  apply (dist_pi_lt_iff hε).mpr
  intro j
  exact lt_of_not_ge fun hij ↦ h (mem_iUnion.mpr ⟨(i, j), hij⟩)

theorem tendsto_measureReal_averagedComplexRowGram_outside_nhds
    {V : Set (Matrix I I ℂ)} (hV : V ∈ 𝓝 (1 : Matrix I I ℂ)) :
    Tendsto (fun W : ℕ ↦ (circularGaussianRowArrayLaw I (Fin W) (1 / 2)).real
      {z | averagedComplexRowGram z ∉ V}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp hV
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_averagedComplexRowGram_far (I := I) hε)
  exact Eventually.of_forall fun _ ↦ measureReal_mono (fun z hz ↦ by
    change ε ≤ dist (averagedComplexRowGram z) (1 : Matrix I I ℂ)
    exact le_of_not_gt fun hd ↦ hz (hSub hd))

end NHBandPoisson
