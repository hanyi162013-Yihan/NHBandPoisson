module

public import NHBandPoisson.EigenlineSitePowerMomentLimit

/-! The product law of sampled eigenline block shares lets a weighted
Gaussian approximation retain the observed spectral and block geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def markedSiteWeightedBlockReadout {W L : ℕ} (e : I → ℕ)
    (g : (Fin W → ℝ) → EuclideanSpace ℝ I) (P : BandMatrix W L) : EuclideanSpace ℝ I :=
  coordinateWeightedProductSum (fun i ↦ unitBlockPowerWeights (e i) (markedBlockMass P))
    g (eigenlineCoordinateShares P)

omit [DecidableEq I] in
theorem measurable_markedSiteWeightedBlockReadout {W L : ℕ} (e : I → ℕ)
    {g : (Fin W → ℝ) → EuclideanSpace ℝ I} (hg : Measurable g) :
    Measurable (markedSiteWeightedBlockReadout (L := L) e g) := by
  let w (m : Fin L → ℝ) (i : I) := unitBlockPowerWeights (e i) m
  have hw : Measurable w := Measurable.of_eval fun i ↦ measurable_unitBlockPowerWeights (e i)
  let M (P : BandMatrix W L) := markedBlockMass P
  have hM : Measurable M := Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable
  have hRead := measurable_coordinateWeightedProfileReadout (R := id) measurable_id hw hg
  exact measurable_snd.comp (hRead.comp (hM.prodMk measurable_eigenlineCoordinateShares))

def eigenlineWeightedBlockCovariance {L : ℕ} (e : I → ℕ) (K : GaussianCovarianceCone I)
    (m : Fin L → ℝ) : GaussianCovarianceCone I :=
  profileGaussianCovariance K.val K.property (fun i ↦ unitBlockPowerWeights (e i) m)

theorem measurable_eigenlineWeightedBlockCovariance {L : ℕ} (e : I → ℕ) (K : GaussianCovarianceCone I) :
    Measurable (eigenlineWeightedBlockCovariance (L := L) e K) :=
  measurable_profileGaussianCovariance _ _
    (Measurable.of_eval fun i ↦ measurable_unitBlockPowerWeights (e i))

def EigenlineSiteWeightedBlockJointLimit (e : I → ℕ) (K : GaussianCovarianceCone I)
    {g : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hg : ∀ n, Measurable (g n))
    (N L : ℕ → ℕ) (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n))) : Prop :=
  ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X],
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
      {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)},
      Tendsto (fun n ↦ (M n).map (fun a ↦ (R n (spectralAndBlockMasses a),
        eigenlineWeightedBlockCovariance e K (markedBlockMass a.2)))) atTop (𝓝 Q) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSiteWeightedBlockReadout e (hg (N n))).comp measurable_snd)))
        atTop (𝓝 (gaussianCovarianceMarkedLaw Q))

set_option maxHeartbeats 2300000 in
theorem eigenlineSiteWeightedBlockJointLimit_of_shareLaw (e : I → ℕ) (K : GaussianCovarianceCone I)
    {g : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hg : ∀ n, Measurable (g n))
    (hLp : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hg n) : Measure (EuclideanSpace ℝ I)))
    (hMean : ∀ n i, (∫ x : EuclideanSpace ℝ I, x i ∂
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hg n) : Measure (EuclideanSpace ℝ I))) = 0)
    (C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hC₁ : ∀ n, (C n).map Prod.fst = observationLaw (sphericalCoordinateShareLaw (n + 1)) (hg n))
    (hC₂ : ∀ n, (C n).map Prod.snd = zeroMeanMultivariateGaussianLaw K.val)
    (hMoment : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
      ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0))
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hShare : ∀ n, (M n : Measure (EigenpairMark (N n + 1) (L n))).map
      (fun a ↦ (spectralAndBlockMasses a, eigenlineCoordinateShares a.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
        (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ a ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass a.2 b ≠ 0) :
    EigenlineSiteWeightedBlockJointLimit e K hg N L M := by
  intro X _ _ _ _ R hR Q hWeak
  let P n := (M n).map spectralAndBlockMasses
  let A n := ℂ × (Fin (L n) → ℝ)
  let w n (a : A n) (i : I) := unitBlockPowerWeights (e i) a.2
  have hw n : Measurable (w n) := Measurable.of_eval fun i ↦
    (measurable_unitBlockPowerWeights (e i)).comp measurable_snd
  have hNorm n : ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1 := by
    let b : Fin (L n) := ⟨0, hL n⟩
    have hB : Measurable (fun a : A n ↦ a.2 b) := (measurable_pi_apply b).comp measurable_snd
    have hNonzero : ∀ᵐ a ∂(P n : Measure (A n)), a.2 b ≠ 0 := by
      apply (ae_map_iff measurable_spectralAndBlockMasses.aemeasurable (hB (measurableSet_singleton 0)).compl).mpr
      exact (hMass n).mono fun a ha ↦ ha b
    exact hNonzero.mono fun a ha i ↦ sum_unitBlockPowerWeights_sq (e i) a.2 ha
  have hWeak' : Tendsto (fun n ↦ (P n).map (fun a ↦ (R n a, profileGaussianCovariance K.val K.property (w n a))))
      atTop (𝓝 Q) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map ((hR n).prodMk (measurable_profileGaussianCovariance K.val K.property (hw n)))
      measurable_spectralAndBlockMasses).symm
  have h := tendsto_coordinateWeightedProfileLaw_of_covariance (J := fun n ↦ Fin (L n)) K.val K.property
    (fun n ↦ sphericalCoordinateShareLaw (N n + 1)) (fun n ↦ hg (N n))
    (fun n ↦ hLp (N n)) (fun n ↦ hMean (N n)) (C ∘ N)
    (fun n ↦ hC₁ (N n)) (fun n ↦ hC₂ (N n)) (hMoment.comp hN) P hR hw hNorm hWeak'
  apply h.congr
  intro n
  let U := Fin (L n) → Fin (N n + 1) → ℝ
  let J (a : EigenpairMark (N n + 1) (L n)) := (spectralAndBlockMasses a, eigenlineCoordinateShares a.2)
  let F : A n × U → X × EuclideanSpace ℝ I := coordinateWeightedProfileReadout (R n) (w n) (g (N n))
  have hJ : Measurable J :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hF : Measurable F := measurable_coordinateWeightedProfileReadout (hR n) (hw n) (hg (N n))
  apply ProbabilityMeasure.toMeasure_injective
  change (((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod
      (blockCoordinateShareLaw (N n + 1) (L n))).map F =
    (M n : Measure (EigenpairMark (N n + 1) (L n))).map (F ∘ J)
  rw [← hShare n, Measure.map_map hF hJ]

end NHBandPoisson
