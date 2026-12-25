module

public import NHBandPoisson.PeriodicGroupedPowerReadout
public import NHBandPoisson.ProfileCovarianceCompactness

/-! The limiting covariance is confined to a compact set and has
zero entries between powers assigned to different eigenlines. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I G : Type*} [Fintype I] [DecidableEq I]

def covarianceSeparatingGroups (g : I → G) : Set (GaussianCovarianceCone I) :=
  {K | ∀ i j, g i ≠ g j → K.val i j = 0}

omit [Fintype I] [DecidableEq I] in
theorem isClosed_covarianceSeparatingGroups (g : I → G) :
    IsClosed (covarianceSeparatingGroups g) := by
  have hSet : covarianceSeparatingGroups g =
      ⋂ i, ⋂ j, ⋂ (_ : g i ≠ g j), {K : GaussianCovarianceCone I | K.val i j = 0} := by
    ext K
    simp only [covarianceSeparatingGroups, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hSet]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  have hEval : Continuous (fun A : Matrix I I ℝ ↦ A i j) := (continuous_apply j).comp (continuous_apply i)
  exact isClosed_eq (hEval.comp (continuous_subtype_val :
    Continuous (fun K : GaussianCovarianceCone I ↦ K.val))) continuous_const

theorem groupedPowerMomentCovariance_mem_separatingGroups
    {J : Type*} [Fintype G] [DecidableEq G] [Fintype J]
    (p : I → ℕ) (g : I → G) (w : I → J → ℝ) :
    groupedPowerMomentCovariance p g w ∈ covarianceSeparatingGroups g := by
  intro i j h
  rw [groupedPowerMomentCovariance_apply, ite_eq_right h]

theorem ae_periodicRankFullPowerCovariance_mem_entryBox
    {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))] (hL : 4 ≤ L)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) :
    ∀ᵐ x ∂fullOrientedLineAnchorLaw (W + 1) L,
      periodicRankFullPowerCovariance p g left s z r x ∈
        gaussianCovarianceEntryBox (sphericalPowerMomentCovariance p) := by
  have h := ae_familyLineAnchorLaw_has_positiveBlockVectors (Nat.succ_pos W) hL
    (fun j : OrientedLineLabels (W + 1) L ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  filter_upwards [h] with x hx
  apply profilePowerMomentCovariance_mem_entryBox
  intro i
  rw [sum_groupedPowerWeights_sq]
  let j : OrientedLineLabels (W + 1) L :=
    (left (g i), periodicRadialRankLineIndex (left (g i)) s z (r (g i)) x.1)
  obtain ⟨v, hv, hMass⟩ := hx j
  have hPos : 0 < periodicRankFullPowerMasses left s z r x (g i) 0 := by
    change 0 < markedBlockMass (indexedOrientedEigenpair j.1 j.2 x.1).2 0
    rw [hv, markedBlockMass_lineProjector]
    exact hMass 0
  exact sum_rankPowerWeights_sq p g (periodicRankFullPowerMasses left s z r x) i hPos.ne'

theorem ae_mem_closed_of_tendsto_probabilityMeasure
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {S : Set X}
    (hS : IsClosed S) (h : Tendsto P atTop (𝓝 Q))
    (hAll : ∀ n, ∀ᵐ x ∂(P n : Measure X), x ∈ S) : ∀ᵐ x ∂(Q : Measure X), x ∈ S := by
  have hOne n : (P n : Measure X) S = 1 := by
    simpa only [measure_univ] using (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mp (hAll n)
  have hL := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hS
  rw [show (fun n ↦ (P n : Measure X) S) = fun _ ↦ 1 from funext hOne, limsup_const] at hL
  apply (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mpr
  rw [measure_univ]
  exact prob_le_one.antisymm hL

end NHBandPoisson
