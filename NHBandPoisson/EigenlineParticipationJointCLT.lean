module

public import NHBandPoisson.WeightedParticipationJointProfiles

/-! The effective-number-of-blocks normalization gives an independent
Gaussian mark for a sampled eigenline, jointly with any convergent
observation of its eigenvalue and block profile. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {L : ℕ}

theorem measurable_unitSquaredMassWeights : Measurable (unitSquaredMassWeights (L := L)) := by
  apply Measurable.of_eval
  intro b
  have hS : Measurable (fun a : Fin L → ℝ ↦ ∑ j, (a j) ^ 4) :=
    Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 4
  exact ((measurable_pi_apply b).pow_const 2).div (Real.continuous_sqrt.measurable.comp hS)

theorem measurable_centeredSiteToBlockParticipation_joint (n : ℕ) :
    Measurable (fun x : (Fin L → ℝ) × (Fin L → Fin (n + 1) → ℝ) ↦
      centeredSiteToBlockParticipation n x.1 x.2) := by
  have hSum (k : ℕ) : Measurable (fun x : (Fin L → ℝ) × (Fin L → Fin (n + 1) → ℝ) ↦
      ∑ j, (x.1 j) ^ k) :=
    Finset.measurable_fun_sum _ fun j _ ↦ ((measurable_pi_apply j).comp measurable_fst).pow_const k
  exact (((hSum 2).div (Real.continuous_sqrt.measurable.comp (hSum 4))).const_mul _).mul
    (measurable_siteToBlockIPRFromShares.sub_const _)

def centeredMarkedSiteParticipation (n : ℕ) (P : BandMatrix (n + 1) L) : ℝ :=
  (Real.sqrt ((n : ℝ) + 1) * ((∑ b, (markedBlockMass P b) ^ 2) /
    Real.sqrt (∑ b, (markedBlockMass P b) ^ 4))) *
    (markedSiteToBlockIPR P - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2))

theorem measurable_centeredMarkedSiteParticipation (n : ℕ) :
    Measurable (centeredMarkedSiteParticipation (L := L) n) := by
  have hSum (k : ℕ) : Measurable (fun P : BandMatrix (n + 1) L ↦ ∑ b, (markedBlockMass P b) ^ k) :=
    Finset.measurable_fun_sum _ fun b _ ↦ (continuous_markedBlockMass b).measurable.pow_const k
  exact (((hSum 2).div (Real.continuous_sqrt.measurable.comp (hSum 4))).const_mul _).mul
    (measurable_markedSiteToBlockIPR.sub_const _)

theorem centeredMarkedSiteParticipation_eq_readShares (n : ℕ) (P : BandMatrix (n + 1) L)
    (hP : ∀ b, markedBlockMass P b ≠ 0) :
    centeredMarkedSiteParticipation n P =
      centeredSiteToBlockParticipation n (markedBlockMass P) (eigenlineCoordinateShares P) := by
  rw [centeredMarkedSiteParticipation, markedSiteToBlockIPR_eq_readShares P hP]
  rfl

theorem ae_profile_squareSum_ne_zero_of_mass (n : ℕ) (hL : 0 < L)
    (μ : Measure (EigenpairMark (n + 1) L)) (hMass : ∀ᵐ p ∂μ, ∀ b, markedBlockMass p.2 b ≠ 0) :
    ∀ᵐ q ∂μ.map spectralAndBlockMasses, (∑ b, (q.2 b) ^ 2) ≠ 0 := by
  have hSum : Measurable (fun q : ℂ × (Fin L → ℝ) ↦ ∑ b, (q.2 b) ^ 2) :=
    Finset.measurable_fun_sum _ fun b _ ↦ ((measurable_pi_apply b).comp measurable_snd).pow_const 2
  apply (ae_map_iff measurable_spectralAndBlockMasses.aemeasurable
    (hSum (measurableSet_singleton 0)).compl).mpr
  let b : Fin L := ⟨0, hL⟩
  filter_upwards [hMass] with p hp
  change (∑ j, (markedBlockMass p.2 j) ^ 2) ≠ 0
  exact ((sq_pos_of_ne_zero (hp b)).trans_le (Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (markedBlockMass p.2 j)) (Finset.mem_univ b))).ne'

set_option maxHeartbeats 1700000 in
theorem tendsto_centeredMarkedSiteParticipationJointLaw_of_shareLaw {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    (hShare : ∀ n, (M n : Measure (EigenpairMark (N n + 1) (L n))).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((M n : Measure (EigenpairMark (N n + 1) (L n))).map spectralAndBlockMasses).prod (blockCoordinateShareLaw (N n + 1) (L n)))
    (hMass : ∀ n, ∀ᵐ p ∂(M n : Measure (EigenpairMark (N n + 1) (L n))), ∀ b, markedBlockMass p.2 b ≠ 0)
    {R : (n : ℕ) → (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    {Q : ProbabilityMeasure X}
    (hWeak : Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_centeredMarkedSiteParticipation (N n)).comp measurable_snd)))
      atTop (𝓝 (Q.prod participationGaussianLaw)) := by
  let P n := (M n).map spectralAndBlockMasses
  let w (n : ℕ) (q : ℂ × (Fin (L n) → ℝ)) := unitSquaredMassWeights q.2
  have hw n : Measurable (w n) := measurable_unitSquaredMassWeights.comp measurable_snd
  have hWeak' : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q) := by
    apply hWeak.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (hR n) measurable_spectralAndBlockMasses).symm
  have hProfile n : ∀ᵐ q ∂(P n : Measure (ℂ × (Fin (L n) → ℝ))), (∑ b, (q.2 b) ^ 2) ≠ 0 :=
    ae_profile_squareSum_ne_zero_of_mass (N n) (hL n) (M n : Measure (EigenpairMark (N n + 1) (L n))) (hMass n)
  have hNorm n : ∀ᵐ q ∂(P n : Measure (ℂ × (Fin (L n) → ℝ))), (∑ b, (w n q b) ^ 2) = 1 :=
    (hProfile n).mono fun q hq ↦ sum_unitSquaredMassWeights_sq q.2 hq
  have h := tendsto_weightedSphericalParticipationJointLaw N L hN P hR hWeak' hw hNorm
  apply h.congr
  intro n
  let A := ℂ × (Fin (L n) → ℝ)
  let U := Fin (L n) → Fin (N n + 1) → ℝ
  let μ := (M n : Measure (EigenpairMark (N n + 1) (L n)))
  let ν := (P n : Measure A).prod (blockCoordinateShareLaw (N n + 1) (L n))
  let J (p : EigenpairMark (N n + 1) (L n)) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  let G (q : A × U) := (R n q.1, centeredSiteToBlockParticipation (N n) q.1.2 q.2)
  have hJ : Measurable J :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hG : Measurable G := ((hR n).comp measurable_fst).prodMk
    ((measurable_centeredSiteToBlockParticipation_joint (N n)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hMP : MeasurePreserving Prod.fst ν (P n : Measure A) := measurePreserving_fst
  have hEq : ∀ᵐ q ∂ν, weightedProductReadout (R n) (w n) (centeredSphericalParticipation (N n)) q = G q := by
    filter_upwards [hMP.quasiMeasurePreserving.ae (hProfile n)] with q hq
    refine Prod.ext ?_ ?_
    · rfl
    · exact (centeredSiteToBlockParticipation_eq_weightedProductSum (N n) q.1.2 hq q.2).symm
  have hMap : μ.map J = ν := hShare n
  apply ProbabilityMeasure.toMeasure_injective
  change ν.map (weightedProductReadout (R n) (w n) (centeredSphericalParticipation (N n))) =
    μ.map (fun p ↦ (R n (spectralAndBlockMasses p), centeredMarkedSiteParticipation (N n) p.2))
  rw [Measure.map_congr hEq, ← hMap, Measure.map_map hG hJ]
  apply Measure.map_congr
  filter_upwards [hMass n] with p hp
  refine Prod.ext ?_ ?_
  · rfl
  · exact (centeredMarkedSiteParticipation_eq_readShares (N n) p.2 hp).symm

end NHBandPoisson
