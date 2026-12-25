module

public import NHBandPoisson.OrderedRankGaussianMarkedLaw
public import NHBandPoisson.WeightedGaussianCovarianceFloor

/-! Positive coordinate variances give atomless rank marks. A
deterministic variance at all ranks gives an independent scalar marking law. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem map_standardGaussian_sample_covariance_coordinate (K : GaussianCovarianceCone I) (i : I) :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun z ↦ sampleGaussianAtCovariance (K, z) i) =
      gaussianReal 0 (K.val i i).toNNReal := by
  let V := EuclideanSpace ℝ I
  let A (z : V) := sampleGaussianAtCovariance (K, z)
  let e (z : V) := z i
  have hA : Measurable A := continuous_sampleGaussianAtCovariance.measurable.comp
    (measurable_const.prodMk measurable_id)
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
  change (stdGaussian V).map (e ∘ A) = _
  rw [← Measure.map_map he hA,
    show (stdGaussian V).map A = multivariateGaussian (0 : V) K.val from map_stdGaussian_sampleGaussianAtCovariance K]
  exact (measurePreserving_eval_multivariateGaussian (μ := (0 : V)) K.property (i := i)).map_eq

theorem map_infiniteStandardGaussian_rankCoordinate (K : ℕ → GaussianCovarianceCone I) (i : I) :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ I))).map
      (fun (z : ℕ → EuclideanSpace ℝ I) q ↦ sampleGaussianAtCovariance (K q, z q) i) =
        Measure.infinitePi (fun q ↦ gaussianReal 0 ((K q).val i i).toNNReal) := by
  have h (q : ℕ) : Measurable (fun z : EuclideanSpace ℝ I ↦ sampleGaussianAtCovariance (K q, z) i) :=
    (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      (continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id))
  rw [Measure.infinitePi_map_pi _ h]
  exact congrArg Measure.infinitePi (funext fun q ↦ map_standardGaussian_sample_covariance_coordinate (K q) i)

set_option maxHeartbeats 1400000 in
theorem map_orderedRankGaussianMarkedLaw_coordinate
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (i : I) (v : ℝ≥0)
    (hV : ∀ᵐ p ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))), ∀ q, ((p.2 q).val i i).toNNReal = v) :
    (orderedRankGaussianMarkedLaw Q).map (fun p ↦ (p.1, fun q ↦ p.2 q i)) =
      (Q.map Prod.fst).prod (iidOrderedAnchorDirectionLaw (zeroMeanGaussianLaw v)) := by
  let V := EuclideanSpace ℝ I
  let A := X × (ℕ → GaussianCovarianceCone I)
  let μ := (Q : Measure A)
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let κ := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 v)
  let R (p : X × (ℕ → V)) := (p.1, fun q ↦ p.2 q i)
  have hR : Measurable R := measurable_fst.prodMk
    (Measurable.of_eval fun q ↦ (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      ((measurable_pi_apply q).comp measurable_snd))
  let S (p : A × (ℕ → V)) := fun q ↦ sampleGaussianAtCovariance (p.1.2 q, p.2 q) i
  have hS : Measurable S := (hR.comp continuous_rankGaussianReadout.measurable).snd
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ.prod ν).map rankGaussianReadout).map R) = (μ.map Prod.fst).prod κ
  rw [Measure.map_map hR continuous_rankGaussianReadout.measurable,
    ← Measure.map_id (μ := κ), Measure.map_prod_map μ κ measurable_fst measurable_id]
  change (μ.prod ν).map (fun p ↦ (p.1.1, S p)) = (μ.prod κ).map (fun p ↦ (p.1.1, p.2))
  apply map_prod_of_matching_fibre_laws _ _ _ measurable_fst hS measurable_snd
  filter_upwards [hV] with p hp
  change ν.map (fun z : ℕ → V ↦ fun q ↦ sampleGaussianAtCovariance (p.2 q, z q) i) = κ.map id
  rw [map_infiniteStandardGaussian_rankCoordinate, Measure.map_id]
  exact congrArg Measure.infinitePi (funext fun q ↦ congrArg (gaussianReal 0) (hp q))

theorem ae_orderedRankGaussianMarkedLaw_coordinate_ne
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (q : ℕ) (i : I)
    {c : ℝ} (hc : 0 < c) (b : ℝ)
    (hK : ∀ᵐ p ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))), p.2 q ∈ covarianceWithFloor c) :
    ∀ᵐ p ∂(orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I))), p.2 q i ≠ b := by
  let V := EuclideanSpace ℝ I
  let A := X × (ℕ → GaussianCovarianceCone I)
  let μ := (Q : Measure A)
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let f (p : X × (ℕ → V)) := p.2 q i
  have hf : Measurable f := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
    ((measurable_pi_apply q).comp measurable_snd)
  have hE : MeasurableSet {p : X × (ℕ → V) | f p ≠ b} := (hf (measurableSet_singleton b)).compl
  change ∀ᵐ p ∂(μ.prod ν).map rankGaussianReadout, f p ≠ b
  refine (ae_map_iff continuous_rankGaussianReadout.measurable.aemeasurable hE).mpr ?_
  apply (Measure.ae_prod_iff_ae_ae (continuous_rankGaussianReadout.measurable hE)).mpr
  filter_upwards [hK] with p hp
  let K := p.2 q
  have hDiag : 0 < K.val i i := by
    have h : (K.val - c • 1).PosSemidef := hp
    have hd := h.diag_nonneg (i := i)
    change 0 ≤ K.val i i - c * (1 : Matrix I I ℝ) i i at hd
    simp [Matrix.one_apply] at hd
    linarith
  let T (z : V) := sampleGaussianAtCovariance (K, z) i
  have hT : MeasurePreserving T (stdGaussian V) (gaussianReal 0 (K.val i i).toNNReal) :=
    ⟨(PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      (continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)),
      map_standardGaussian_sample_covariance_coordinate K i⟩
  have hEval := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussian V) q
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
  exact (hT.comp hEval).quasiMeasurePreserving.ae
    ((gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.mpr hDiag).ne').ae_le h0)

end NHBandPoisson
