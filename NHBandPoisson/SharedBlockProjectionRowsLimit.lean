module

public import NHBandPoisson.HaarSharedBlockProjectionRows
public import NHBandPoisson.FiniteObservationConcentration

/-! The finite shared-block array has one Gaussian Gram covariance in
each row. The covariance is zero between distinct blocks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

def applySelectedRowFactors (p : (X × Matrix R I ℂ) × (I → Matrix R R ℂ)) : X × Matrix R I ℂ :=
  (p.1.1, fun r j ↦ (p.2 j * p.1.2) r j)

theorem continuous_applySelectedRowFactors :
    Continuous (applySelectedRowFactors (X := X) (R := R) (I := I)) := by
  apply (continuous_fst.comp continuous_fst).prodMk
  apply continuous_pi
  intro r
  apply continuous_pi
  intro j
  have h : Continuous (fun p : (X × Matrix R I ℂ) × (I → Matrix R R ℂ) ↦ p.2 j * p.1.2) :=
    ((continuous_apply j).comp continuous_snd).matrix_mul (continuous_snd.comp continuous_fst)
  exact (continuous_apply j).comp ((continuous_apply r).comp h)

theorem applySelectedRowFactors_one (y : X × Matrix R I ℂ) :
    applySelectedRowFactors (y, fun _ ↦ (1 : Matrix R R ℂ)) = y := by
  refine Prod.ext rfl ?_
  ext r j
  exact congrFun (congrFun (Matrix.one_mul y.2) r) j

theorem applySelectedRowFactors_sharedBlockProjectionRows
    {n L : ℕ} (g : X) (b : I → Fin L) (a : I → Fin (n + 2) → ℂ)
    (z : Fin L → Matrix R (Fin (n + 2)) ℂ) :
    applySelectedRowFactors ((g, sharedBlockProjectionRows b a z),
      fun j ↦ inverseSqrtComplexRowGramAverage (z (b j))) =
      (g, normalizedGaussianSharedBlockProjectionRows b a z) := by
  refine Prod.ext rfl ?_
  ext r j
  change (inverseSqrtComplexRowGramAverage (z (b j)) * sharedBlockProjectionRows b a z) r j =
    complexProjectionRows a (normalizeGaussianRowFrame (z (b j))) r j
  rw [normalizeGaussianRowFrame, complexProjectionRows_mul_left, Matrix.mul_apply,
    Matrix.mul_apply]
  rfl

set_option maxHeartbeats 8400000 in
theorem tendsto_scaledHaarSharedBlockProjectionRows_with_geometry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (e : ∀ n, Fin (L n) → R ↪ Fin (W n + 2))
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {g : ∀ n, Ω n → X} (hg : ∀ n, Measurable (g n))
    {b : ∀ n, Ω n → I → Fin (L n)} (hb : ∀ n, Measurable (b n))
    {a : ∀ n, Ω n → I → Fin (W n + 2) → ℂ} (ha : ∀ n, Measurable (a n))
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))}
    (hQ : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp
        (measurable_directionsSupportedOnSelectedBlocks (hb n) (ha n))))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((μ n).prod (blockUnitaryHaar (W n + 2) (L n)))
      (((hg n).comp measurable_fst).prodMk (measurable_scaledHaarSharedBlockProjectionRows (hb n) (ha n) (e n))))
      atTop (𝓝 (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q)) := by
  let Z n := Fin (L n) → Matrix R (Fin (W n + 2)) ℂ
  let J n := Fin (L n) × Fin (W n + 2)
  let V n := Ω n × Z n
  let γ n := circularGaussianRowArrayLaw R (Fin (W n + 2)) (1 / 2)
  let κ n := gaussianBlockRowArrayLaw R (W n) (L n)
  let ν n : Measure (V n) := (μ n).prod (κ n)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((μ n).prod (gaussianBlockRowArrayLaw R (W n) (L n))))
  let w n (x : Ω n) := directionsSupportedOnSelectedBlocks (b n x) (a n x)
  have hw n : Measurable (w n) := measurable_directionsSupportedOnSelectedBlocks (hb n) (ha n)
  let S n (p : V n) := (p.1, flattenGaussianBlockRowArray p.2)
  let H n (p : Ω n × Matrix R (J n) ℂ) := (g n p.1, complexProjectionRows (w n p.1) p.2)
  let F n (p : V n) := (g n p.1, sharedBlockProjectionRows (b n p.1) (a n p.1) p.2)
  let D n (p : V n) j := inverseSqrtComplexRowGramAverage (p.2 (b n p.1 j))
  have hS n : MeasurePreserving (S n) (ν n)
      ((μ n).prod (circularGaussianRowArrayLaw R (J n) (1 / 2))) :=
    (MeasurePreserving.id (μ n)).prod (measurePreserving_flattenGaussianBlockRowArray (W n) (L n))
  have hH n : Measurable (H n) := ((hg n).comp measurable_fst).prodMk
    (continuous_complexProjectionRows_joint.measurable.comp (((hw n).comp measurable_fst).prodMk measurable_snd))
  have hF n : Measurable (F n) := ((hg n).comp measurable_fst).prodMk
    (measurable_sharedBlockProjectionRows (hb n) (ha n))
  have hEval n j : MeasurePreserving (fun p : V n ↦ p.2 (b n p.1 j)) (ν n) (γ n) :=
    measurePreserving_eval_selectedGaussianBlockRowArray (μ n) ((measurable_pi_apply j).comp (hb n))
  have hD n : Measurable (D n) := measurable_pi_iff.mpr fun j ↦
    (measurable_inverseSqrtComplexRowGramAverage _).comp (hEval n j).measurable
  have hObs n : observationLaw (ν n) (hF n) = gaussianComplexProjectionRowsWithGeometryLaw (R := R)
      (observationLaw (μ n) ((hg n).prodMk ((continuous_complexProjectionCovarianceCone (1 / 2)).measurable.comp (hw n)))) := by
    rw [← observationLaw_complexProjectionRows_eq_gaussianComplexProjectionRowsWithGeometryLaw
      (μ n) (1 / 2) (hg n) (hw n)]
    apply ProbabilityMeasure.toMeasure_injective
    change (ν n).map (F n) = ((μ n).prod (circularGaussianRowArrayLaw R (J n) (1 / 2))).map (H n)
    rw [← (hS n).map_eq, Measure.map_map (hH n) (hS n).measurable]
    exact congrArg ((ν n).map) (funext fun p ↦ Prod.ext rfl (sharedBlockProjectionRows_eq_flatten _ _ _))
  have hRaw : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop
      (𝓝 (gaussianComplexProjectionRowsWithGeometryLaw (R := R) Q)) :=
    (continuous_gaussianComplexProjectionRowsWithGeometryLaw.continuousAt.tendsto.comp hQ).congr fun n ↦ (hObs n).symm
  let c : I → Matrix R R ℂ := fun _ ↦ 1
  have hEach (j : I) (B : Set (Matrix R R ℂ)) (hB : B ∈ 𝓝 (c j)) :
      Tendsto (fun n ↦ (ν n).real {p | D n p j ∉ B}) atTop (𝓝 0) := by
    obtain ⟨A, hSub, hOpen, hOne⟩ := mem_nhds_iff.mp hB
    have hFine : Tendsto (fun n ↦ (ν n).real {p | D n p j ∉ A}) atTop (𝓝 0) := by
      have h := (tendsto_measureReal_inverseSqrtComplexRowGramAverage_outside_nhds
        (hOpen.mem_nhds hOne)).comp ((tendsto_add_atTop_nat 2).comp hW)
      refine h.congr fun n ↦ ?_
      let B₀ : Set (Matrix R (Fin (W n + 2)) ℂ) := {z | inverseSqrtComplexRowGramAverage z ∉ A}
      have hB₀ : MeasurableSet B₀ := (measurable_inverseSqrtComplexRowGramAverage _ hOpen.measurableSet).compl
      change (γ n).real B₀ = (ν n).real ((fun p : V n ↦ p.2 (b n p.1 j)) ⁻¹' B₀)
      rw [← map_measureReal_apply (hEval n j).measurable hB₀, (hEval n j).map_eq]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ measureReal_mono fun _ hp hA ↦ hp (hSub hA)) hFine
  have hClose B hB := tendsto_measureReal_outside_nhds_pi ν D c hEach (V := B) hB
  have h := tendsto_continuousObservation_of_concentrating_second ν hF hD c hRaw hClose
    continuous_applySelectedRowFactors applySelectedRowFactors_one
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let H' (p : Ω n × BlockUnitaryFamily (W n + 2) (L n)) :=
    scaledHaarSharedBlockProjectionRows (b n p.1) (a n p.1) (e n) p.2
  let G (p : V n) := normalizedGaussianSharedBlockProjectionRows (b n p.1) (a n p.1) p.2
  have hG : Measurable G := measurable_normalizedGaussianSharedBlockProjectionRows (hb n) (ha n)
  have hH' : Measurable H' := measurable_scaledHaarSharedBlockProjectionRows (hb n) (ha n) (e n)
  calc
    _ = (ν n).map (fun p ↦ (g n p.1, G p)) := by
      change (ν n).map (applySelectedRowFactors ∘ fun p ↦ (F n p, D n p)) = _
      exact congrArg ((ν n).map) (funext fun p ↦
        applySelectedRowFactors_sharedBlockProjectionRows (g n p.1) (b n p.1) (a n p.1) p.2)
    _ = _ := map_prod_of_matching_fibre_laws (μ n) (κ n) (blockUnitaryHaar (W n + 2) (L n))
      (hg n) hG hH' (ae_of_all _ fun x ↦
        (map_scaledHaarSharedBlockProjectionRows_eq_normalizedGaussian (b n x) (a n x) (e n)).symm)

end NHBandPoisson
