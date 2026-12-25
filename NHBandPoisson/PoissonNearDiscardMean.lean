module

public import NHBandPoisson.PoissonNearDiscard

/-! The cost of multiple hits on one path is a sum of the original
ordinary-path quantities. Cross-path pairs are controlled by first moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

theorem measurable_poissonMultipleLoss {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    {I : J→Type} [∀ j,Fintype (I j)] {Y : Ω→(Σ j,I j)→ℂ} (hY : Measurable Y) (R : ℝ) :
    Measurable (fun A ↦ poissonMultipleLoss (Y A) R) := by
  unfold poissonMultipleLoss
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  let X (A : Ω) (i : I j) := Y A ⟨j,i⟩
  have hm : Measurable X := measurable_pi_iff.mpr fun i ↦ hY.eval (a:=⟨j,i⟩)
  have hm' : Measurable (fun A ↦ multipleHitCount (configurationDiskCount (X A) 0 R)) :=
    measurable_multipleHitCount.comp (measurable_configurationDiskCount X hm 0 R)
  exact ENNReal.measurable_ofReal.comp hm'

theorem lintegral_poissonMultipleLoss_le (P : OpenPathPartition L) {s : ℝ} (hs : 0<s) (z : ℂ)
    (R : ℝ) :
    (∫⁻ A,poissonMultipleLoss (P.unfoldedRingLeafEigenvalues s z A) R ∂matrixLaw W L)≤
      ENNReal.ofReal (∑ j,expectedOpenDiskMultipleHit W (P.leafLength j) z (R/s)) := by
  let T (j : P.Leaf) (A : BandMatrix W L) := P.leafMatrix (cutPeriodicWrap A) j
  let G (j : P.Leaf) (A : BandMatrix W (P.leafLength j)) :=
    multipleHitCount (scaledBandWindowCount s z (ball (0:ℂ) R) A:ℝ)
  have hT (j : P.Leaf) : MeasurePreserving (T j) (matrixLaw W L) (openMatrixLaw W (P.leafLength j)) :=
    (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) j).comp
      (P.measurePreserving_ringLeafMatrix W)
  have hm (j : P.Leaf) : Measurable (fun A ↦ ENNReal.ofReal (G j A)) :=
    ENNReal.measurable_ofReal.comp (measurable_multipleHitCount.comp
      (Measurable.of_discrete.comp (measurable_scaledBandWindowCount s z measurableSet_ball)))
  have he (A : BandMatrix W L) : poissonMultipleLoss (P.unfoldedRingLeafEigenvalues s z A) R=
      ∑ j,ENNReal.ofReal (G j (T j A)) := by
    unfold poissonMultipleLoss
    simp_rw [configurationDiskCount_eq_finitePointWindowCount]
    rfl
  simp_rw [he]
  have hm' (j : P.Leaf) : Measurable (fun A ↦ ENNReal.ofReal (G j (T j A))) :=
    (hm j).comp (hT j).measurable
  rw [lintegral_finsetSum _ fun j _ ↦ hm' j,ENNReal.ofReal_sum_of_nonneg
    (fun j _ ↦ expectedOpenDiskMultipleHit_nonneg _ _ _ _)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hI : Integrable (G j) (openMatrixLaw W (P.leafLength j)) :=
    integrable_multipleHitCount_scaledBandWindowCount _ s z measurableSet_ball
  have h₀ : ∀ A,0≤G j A := fun A ↦ ite_nonneg (Nat.cast_nonneg _) le_rfl
  rw [(hT j).lintegral_comp (hm j),← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h₀)]
  exact ENNReal.ofReal_le_ofReal (integral_scaledBandWindowMultipleHit_le_expectedOpenDiskMultipleHit
    hs z measurableSet_ball (Subset.refl _))

theorem poisson_close_pairs_small
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] (tag : I→J)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω→I→ℂ} (hY : Measurable Y)
    (hi : ∀ i j,tag i≠tag j → ProbabilityTheory.IndepFun (fun A ↦ Y A i) (fun A ↦ Y A j) μ)
    {R ρ η : ℝ} (hR : 0<R) (hρ : 0<ρ) (_hη : 0<η)
    (hρ' : ρ≤1) (hArea : Real.pi*(2*ρ)^2≤η)
    (hMean : ∀ u : ℂ,∀ r : ℝ,0<r → ‖u‖+r≤R+2 →
      |(∫ A,configurationDiskCount (Y A) u r ∂μ)-volume.real (ball u r)|≤min 1 η) :
    (∫⁻ A,poissonCrossLoss tag (Y A) R (2*ρ) ∂μ)≤ENNReal.ofReal ((Real.pi*R^2+1)*(2*η)) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  apply lintegral_poissonCrossLoss_le tag hY hi
  · have h := (abs_le.mp (hMean 0 R hR (by rw [norm_zero]; linarith))).2
    rw [PlanarPoissonSample.volumeReal_complex_ball _ hR.le] at h
    linarith [min_le_left (1:ℝ) η]
  · intro x hx
    have h := (abs_le.mp (hMean x (2*ρ) (by positivity) (by linarith))).2
    rw [PlanarPoissonSample.volumeReal_complex_ball _ (by positivity)] at h
    linarith [min_le_right (1:ℝ) η]

end NHBandPoisson
