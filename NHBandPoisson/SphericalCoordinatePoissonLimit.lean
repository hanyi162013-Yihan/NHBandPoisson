module

public import NHBandPoisson.SphericalExtremeCoordinateProcess

/-! The point process of all centered spherical coordinate shares
converges to the real extreme-value Poisson process. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def extremeLaplaceEvaluation (f : CompactLaplaceTest ℝ) (p : ExtremeCoordinateProcess) : ℝ := laplace p f

theorem continuous_extremeLaplaceEvaluation (f : CompactLaplaceTest ℝ) :
    Continuous (extremeLaplaceEvaluation f) :=
  continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)

theorem extremeLaplaceEvaluation_mem_unitInterval (f : CompactLaplaceTest ℝ) (p : ExtremeCoordinateProcess) :
    extremeLaplaceEvaluation f p ∈ Icc (0 : ℝ) 1 := (laplace p f).property

set_option maxHeartbeats 1300000 in
theorem tendsto_real_laplace_centeredCoordinateDifference_gt (f : CompactLaplaceTest ℝ) (d : ℝ) (hd : 0 < d) :
    Tendsto (fun W : ℕ ↦ (unitExpSample W).real {x |
      d < |extremeLaplaceEvaluation f (centeredExponentialCoordinateProcess W x) -
        extremeLaplaceEvaluation f (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x))|})
      atTop (𝓝 0) := by
  obtain ⟨a, _, hBounds⟩ := exists_bounds_on_realCompactTest f.val
  have hSupport : ∀ t < a, f.val t = 0 := fun t ht ↦ not_not.mp (fun h ↦ ht.not_ge (hBounds t h).1)
  have hLog : Tendsto (fun W : ℕ ↦ Real.log (W : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  refine ⟨fun u hu ↦ Eventually.of_forall fun _ ↦ hu.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.exp (-(a - 1)) / ε)
  have hM' : (0 : ℝ) < M := (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hε).trans hM
  have hM₀ : 0 < M := by exact_mod_cast hM'
  have hMass : Real.exp (-(a - 1)) / (M : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hM').mpr
    have h := (div_lt_iff₀ hε).mp hM
    nlinarith
  let c := d / (M : ℝ)
  have hc : 0 < c := div_pos hd hM'
  obtain ⟨r, hr, hTest⟩ := Metric.uniformContinuous_iff.mp
    (CompactlySupportedContinuousMapClass.uniformContinuous f.val) c hc
  let η := min (r / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hr) (by norm_num)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηr : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hUC (u v : ℝ) (h : dist u v ≤ η) : |f.val u - f.val v| ≤ c :=
    (show dist (f.val u) (f.val v) < c from hTest (h.trans_lt hηr)).le
  have hD := tendsto_real_sphericalMaximumNormalizationError η hη
  filter_upwards [eventually_ge_atTop 1, hLog.eventually_ge_atTop (-(a - 1)),
    hD.eventually (gt_mem_nhds (half_pos hε))] with W hW hWlog hClose
  let A := {x : Fin W → ℝ | η < dist (centeredExponentialMaximum W x)
    (centeredSphericalMaximum W (normalizeCoordinateWeights x))}
  let B := {x : Fin W → ℝ | M ≤ (centeredExponentialExceedances W (a - 1) x).card}
  let E := {x : Fin W → ℝ | d < |extremeLaplaceEvaluation f (centeredExponentialCoordinateProcess W x) -
    extremeLaplaceEvaluation f (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x))|}
  have hSub : ∀ᵐ x ∂unitExpSample W, x ∈ E → x ∈ A ∪ B := by
    filter_upwards [ae_unitExpSample_positive W] with x hx hFar
    by_contra hn
    have hNear : dist (centeredExponentialMaximum W x)
        (centeredSphericalMaximum W (normalizeCoordinateWeights x)) ≤ η :=
      le_of_not_gt fun h ↦ hn (Or.inl h)
    have hCount : (centeredExponentialExceedances W (a - 1) x).card ≤ M :=
      Nat.le_of_lt (not_le.mp fun h ↦ hn (Or.inr h))
    have hGood := abs_laplace_centeredCoordinateProcesses_le_of_good hW f hSupport hη₁ hUC x hx hNear
    have hMc : (M : ℝ) * c = d := by dsimp [c]; field_simp
    have hLe : |extremeLaplaceEvaluation f (centeredExponentialCoordinateProcess W x) -
        extremeLaplaceEvaluation f (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x))| ≤ d :=
      hGood.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hc.le).trans_eq hMc)
    exact (not_lt_of_ge hLe) hFar
  have hT := ENNReal.toReal_mono (measure_ne_top (unitExpSample W) (A ∪ B)) (measure_mono_ae hSub)
  have hB : (unitExpSample W).real B < ε / 2 := by
    have hSupp : 0 ≤ (a - 1) + Real.log W := by linarith
    exact (measureReal_centeredExponentialExceedances_ge_le hW (a - 1) hSupp M hM₀).trans_lt hMass
  have hA : (unitExpSample W).real A < ε / 2 := hClose
  exact hT.trans_lt ((measureReal_union_le A B).trans_lt (by linarith))

theorem abs_integral_sub_le_of_laplace_values {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF' : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG' : ∀ x, G x ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ d + μ.real {x | d < |F x - G x|} := by
  let E := {x | d < |F x - G x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((hF.sub hG).norm)
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hF' x).1]; exact (hF' x).2)
  have hGi : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hG' x).1]; exact (hG' x).2)
  rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
  have hI : Integrable (fun x ↦ d + E.indicator (1 : Ω → ℝ) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hE)
  have hB : ∀ x, ‖F x - G x‖ ≤ d + E.indicator (1 : Ω → ℝ) x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, Pi.one_apply]
      apply abs_le.mpr
      exact ⟨by linarith [(hF' x).1, (hG' x).2], by linarith [(hF' x).2, (hG' x).1]⟩
    · rw [indicator_of_notMem hx, add_zero]
      exact le_of_not_gt hx
  apply (norm_integral_le_of_norm_le hI (ae_of_all _ hB)).trans_eq
  have hConst : Integrable (fun _ : Ω ↦ d) μ := integrable_const d
  have hInd : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hE
  rw [integral_add hConst hInd, integral_const, probReal_univ, one_smul, integral_indicator_one hE]

theorem tendsto_centeredSphericalCoordinateProcessLaw :
    Tendsto centeredSphericalCoordinateProcessLaw atTop (𝓝 extremeCoordinatePoissonLaw) := by
  apply LocallyFiniteBorelObservation.tendsto_of_laplace extremeCoordinatePoissonLaw_innerRegular
  intro f
  let h := extremeLaplaceEvaluation f
  have hH := continuous_extremeLaplaceEvaluation f
  let F (W : ℕ) (x : Fin W → ℝ) := h (centeredExponentialCoordinateProcess W x)
  let G (W : ℕ) (x : Fin W → ℝ) := h (centeredSphericalCoordinateProcess W (normalizeCoordinateWeights x))
  have hF W : Measurable (F W) := hH.measurable.comp (continuous_centeredExponentialCoordinateProcess W).measurable
  have hG W : Measurable (G W) := hH.measurable.comp
    ((continuous_centeredSphericalCoordinateProcess W).measurable.comp (measurable_normalizeCoordinateWeights W))
  have hP W : (∫ q, h q ∂(centeredExponentialCoordinateProcessLaw W : Measure ExtremeCoordinateProcess)) =
      ∫ x, F W x ∂unitExpSample W :=
    integral_map (continuous_centeredExponentialCoordinateProcess W).measurable.aemeasurable hH.measurable.aestronglyMeasurable
  have hQ W : (∫ q, h q ∂(centeredSphericalCoordinateProcessLaw W : Measure ExtremeCoordinateProcess)) =
      ∫ x, G W x ∂unitExpSample W := by
    change (∫ q, h q ∂(sphericalCoordinateShareLaw W).map (centeredSphericalCoordinateProcess W)) = _
    rw [sphericalCoordinateShareLaw_eq_map_unitExpSample,
      Measure.map_map (continuous_centeredSphericalCoordinateProcess W).measurable (measurable_normalizeCoordinateWeights W)]
    exact integral_map ((continuous_centeredSphericalCoordinateProcess W).measurable.comp
      (measurable_normalizeCoordinateWeights W)).aemeasurable hH.measurable.aestronglyMeasurable
  have hLimit := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_centeredExponentialCoordinateProcessLaw
    (BoundedContinuousFunction.ofNormedAddCommGroup h hH 1 (fun p ↦ by
      rw [Real.norm_of_nonneg (extremeLaplaceEvaluation_mem_unitInterval f p).1]
      exact (extremeLaplaceEvaluation_mem_unitInterval f p).2))
  change Tendsto (fun W ↦ ∫ q, h q ∂(centeredExponentialCoordinateProcessLaw W : Measure ExtremeCoordinateProcess))
    atTop (𝓝 (∫ q, h q ∂(extremeCoordinatePoissonLaw : Measure ExtremeCoordinateProcess))) at hLimit
  simp_rw [hP] at hLimit
  have hDist : Tendsto (fun W ↦ dist (∫ x, F W x ∂unitExpSample W) (∫ x, G W x ∂unitExpSample W))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / 2
    have hd : 0 < d := half_pos hε
    filter_upwards [(tendsto_real_laplace_centeredCoordinateDifference_gt f d hd).eventually
      (gt_mem_nhds hd)] with W hSmall
    have hB := abs_integral_sub_le_of_laplace_values (unitExpSample W) (hF W) (hG W)
      (fun _ ↦ extremeLaplaceEvaluation_mem_unitInterval f _) (fun _ ↦ extremeLaplaceEvaluation_mem_unitInterval f _) hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
    exact hB.trans_lt (by dsimp [d] at hSmall ⊢; linarith)
  change Tendsto (fun W ↦ ∫ q, h q ∂(centeredSphericalCoordinateProcessLaw W : Measure ExtremeCoordinateProcess))
    atTop (𝓝 (∫ q, h q ∂(extremeCoordinatePoissonLaw : Measure ExtremeCoordinateProcess)))
  simp_rw [hQ]
  exact hLimit.congr_dist hDist

end NHBandPoisson
