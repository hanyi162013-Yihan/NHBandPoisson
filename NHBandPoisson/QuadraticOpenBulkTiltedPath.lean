module

public import NHBandPoisson.QuadraticOpenBulkEndpointIndependence

/-! Under the terminal deletion tilt, the centered path retains its law
and the independent Gaussian endpoint acquires its drift. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

private theorem prod_tilted_snd {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) :
    (μ.prod ν).tilted (f ∘ Prod.snd) = μ.prod (ν.tilted f) := by
  have hs := Measure.map_snd_prod (μ := μ) (ν := ν)
  rw [measure_univ, one_smul] at hs
  have hG : Measurable (fun x ↦ Real.exp (f x)) := Real.measurable_exp.comp hf
  have hZ := integral_map measurable_snd.aemeasurable (μ := μ.prod ν) hG.aestronglyMeasurable
  rw [hs] at hZ
  let g (s : ℝ) := ENNReal.ofReal (Real.exp (f s) / (∫ x, Real.exp (f x) ∂ν))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hG.div_const _)
  unfold Measure.tilted
  change (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (f p.2) /
    (∫ x, Real.exp (f x.2) ∂μ.prod ν))) = μ.prod (ν.withDensity g)
  rw [← hZ, prod_withDensity_right hg]

theorem quadraticOpenBulkTilted_map_centered_endpoint {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
    (quadraticOpenBulkTiltedIncrementLaw q W n).map
        (fun x ↦ (quadraticRingInterpolatedPath (n + 1) c x, quadraticOpenEndpointSum n x)) =
      (quadraticOpenBulkCenteredPathLaw q W n : Measure C(unitInterval, ℝ)).prod
        (quadraticOpenEndpointDriftLaw q W (n + 2)) := by
  intro c
  let μ := quadraticOpenBulkIncrementLaw q W n
  let T := quadraticRingInterpolatedPath (n + 1) c
  let S := quadraticOpenEndpointSum n
  let P : Measure C(unitInterval, ℝ) := quadraticOpenBulkCenteredPathLaw q W n
  let N := gaussianReal 0 (quadraticOpenEndpointVariance q W (n + 2))
  let f (s : ℝ) := s / 2
  let g : C(unitInterval, ℝ) × ℝ → ℝ := f ∘ Prod.snd
  let e (x : EuclideanSpace ℝ (Fin (n + 1))) := (T x, S x)
  let : IsProbabilityMeasure μ := by unfold μ quadraticOpenBulkIncrementLaw; infer_instance
  have hf : Measurable f := by unfold f; fun_prop
  have he : Measurable e := T.continuous.measurable.prodMk S.continuous.measurable
  have hI := (indepFun_quadraticOpenBulkCenteredPath_endpoint hq hq' hW n c).map_prod_eq_prod_map_map
    T.continuous.measurable.aemeasurable S.continuous.measurable.aemeasurable
  have hN : μ.map S = N := quadraticOpenBulkIncrementLaw_map_endpoint hq hq' hW n
  change μ.map e = (μ.map T).prod (μ.map S) at hI
  rw [hN] at hI
  change μ.map e = P.prod N at hI
  let : IsProbabilityMeasure P := by unfold P; infer_instance
  let : IsProbabilityMeasure N := by unfold N; infer_instance
  change (μ.tilted (g ∘ e)).map e = P.prod (N.tilted f)
  rw [map_tilted_comp_of_measurable μ he (hf.comp measurable_snd), hI, prod_tilted_snd P N hf]

end NHBandPoisson
