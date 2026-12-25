module

public import NHBandPoisson.CrossoverCenterAngularNonlinearDeterminant
public import NHBandPoisson.CrossoverWeightedProbabilityTransfer

/-! A uniform square moment for the density transfers the center
angular determinant limit to the corresponding weighted laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ENNReal Kronecker Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ

set_option maxHeartbeats 6000000 in
private theorem continuous_crossoverCenterAngularMatrix :
    Continuous fun Y : J→M ↦ crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun i ↦ ginibreMatrixExponential ((-Complex.I) • Y i)) 0 := by
  have hExp : Continuous (fun Y : M ↦ ginibreMatrixExponential ((-Complex.I) • Y)) :=
    NormedSpace.exp_continuous.comp (continuous_const_smul _)
  have hE (i : J) (j s : F) : Continuous fun Y : J→M ↦ ginibreMatrixExponential ((-Complex.I) • Y i) j s :=
    ((continuous_apply s).comp (continuous_apply j)).comp (hExp.comp (continuous_apply i))
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;>
    simp only [crossoverLocalGaugedAugmented,crossoverLocalGaugedEdgeMatrix,zero_mul,
      star_zero,neg_zero] <;> try exact continuous_const
  split_ifs <;> fun_prop

theorem continuous_crossoverCenterAngularDeterminantPhaseRemoved :
    Continuous (crossoverCenterAngularDeterminantPhaseRemoved (k:=k) (l:=l)) := by
  let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
  let D (Y : J→M) := crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i ↦ ginibreMatrixExponential ((-Complex.I) • Y i)) 0
  have hLinear : Continuous (fun Y : J→M ↦ ((A⁻¹)*crossoverCenterAngularEdgePerturbation
      (fun i ↦ (-Complex.I) • Y i)).trace) := by
    simp only [A,trace_ginibreCenterInverse_mul_angularLinear]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (continuous_id.matrix_trace.comp (continuous_apply i)))
  have hDet : Continuous (fun Y : J→M ↦ (D Y).det) := continuous_crossoverCenterAngularMatrix.matrix_det
  exact hDet.div₀ (continuous_const.mul (Complex.continuous_exp.comp hLinear)) (fun Y ↦ by
    have hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) 0).det :=
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0 (by norm_num : (0:ℝ)<1) (by simp)).1
    have hA : IsUnit A.det := (ginibreKronecker_one_det_inv _ hG).1
    exact mul_ne_zero hA.ne_zero (Complex.exp_ne_zero _))

set_option maxHeartbeats 5700000 in
theorem tendsto_scaled_withDensity_crossoverCenterAngularDeterminantPhaseRemoved
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (k : ℕ) (l : ℕ→ℕ) (Y : ∀ n, Ω n→Fin (l n+1)→Matrix (Fin k) (Fin k) ℂ)
    (hY : ∀ n, Measurable (Y n)) (c : ℂ) (d : ∀ n, Ω n→ℝ≥0∞) (hd : ∀ n, Measurable (d n))
    (a : ℕ→ℝ≥0∞) {A B : ℝ≥0∞} (hA : A≠⊤) (hB : B≠⊤)
    (ha : ∀ᶠ n in atTop, a n≤A) (hD : ∀ᶠ n in atTop, (∫⁻ x, (d n x)^2 ∂μ n)≤B)
    (hLimit : ∀ e>0, Tendsto (fun n ↦ (μ n).real
      {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-c‖}) atTop (𝓝 0)) :
    ∀ e>0, Tendsto (fun n ↦ a n*(μ n).withDensity (d n)
      {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-c‖}) atTop (𝓝 0) := by
  intro e he
  let E n : Set (Ω n) := {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-c‖}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    let : OpensMeasurableSpace (Fin (l n+1)→Matrix (Fin k) (Fin k) ℂ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin (l n+1)→Fin k→Fin k→ℂ))
    exact measurableSet_lt measurable_const
      (((continuous_crossoverCenterAngularDeterminantPhaseRemoved.measurable.comp (hY n)).sub_const c).norm)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLimit e he)
  have hP : Tendsto (fun n ↦ (μ n) (E n)) atTop (𝓝 0) := by
    simp only [ENNReal.ofReal_zero] at h
    exact h.congr (fun n ↦ ENNReal.ofReal_toReal (measure_ne_top (μ n) (E n)))
  exact tendsto_scaled_withDensity_apply_zero μ d hd E hE a hB hA hD ha hP

end NHBandPoisson
