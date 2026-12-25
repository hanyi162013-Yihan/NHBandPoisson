module

public import PeriodicBands.OriginalProfilePermanentMoment
public import PeriodicBands.CircularRegularizedBranch
public import EllipticLaw.Section5.StochasticBrownLaw
public import EllipticLaw.Section4.PlanarDysonPermanentComparison

/-! # The actual annealed center tends locally in L1 to the circular potential for diffuse stochastic profiles -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4 EllipticLaw.Section5 Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem stochastic_dyson_profile_circular_potential_ae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, ∑ j, S i j = 1)
    (hCols : ∀ j, ∑ i, S i j = 1) :
    dysonProfilePotential S (fun _ => 0) hS =ᵐ[(volume : Measure ℂ)] horizontalEllipticPotential 0 := by
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  have hq (i : ι) : 0 < diagonalActivity (fun _ => 0) z i := by
    simpa only [diagonalActivity, sub_zero] using sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hPotential := fockBrownMeasure_potential_eq_dyson S hS (fun _ => 0) z hq
  rw [stochastic_fockBrownMeasure_eq_circular S hS hRows hCols] at hPotential
  have hCirc : measureLogPotential (circularProbabilityMeasure : Measure ℂ) z = horizontalEllipticPotential 0 z :=
    (horizontal_circular_potential_eq z).symm
  exact (dysonProfilePotential_off_centers S (fun _ => 0) hS z hq).trans (hPotential.symm.trans hCirc)

theorem stochastic_permanent_circular_local_L1 (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    (hRows : ∀ n i, ∑ j, S.S n i j = 1) (hCols : ∀ n j, ∑ i, S.S n i j = 1) (R : ℝ) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |permanentPressure (S.S n) (fun _ => 0) z - horizontalEllipticPotential 0 z|) atTop (nhds 0) := by
  have hVariance (n : ℕ) : (∑ i, rowVarianceSum (S.S n) i) ≤ (1 : ℝ) * (n + 1 : ℝ) := by
    simp only [rowVarianceSum, hRows, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_mul, Nat.cast_add, Nat.cast_one, le_refl]
  have hLog := row_tails_imply_bounded_log_row_average S
    (bounded_average_variance_implies_row_tails S (by norm_num : (0 : ℝ) ≤ 1) hVariance)
  have h := planarLocalDistance_permanent_dyson_tendsto S hDiff hLog (fun _ _ => 0) R
  apply h.congr'
  apply Eventually.of_forall
  intro n
  unfold planarLocalDistance
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (stochastic_dyson_profile_circular_potential_ae (S.S n) (S.nonneg n)
    (hRows n) (hCols n))] with z hz
  rw [hz]

theorem original_annealed_circular_calibration (law : RealEntryLaw)
    (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S)
    (hRows : ∀ n i, ∑ j, S.S n i j = 1) (hCols : ∀ n j, ∑ i, S.S n i j = 1) (R : ℝ) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |originalProfileAnnealedLogDet (fun _ _ => law) (S.S n) z / (n + 1 : ℕ) -
        horizontalEllipticPotential 0 z|) atTop (nhds 0) := by
  simpa only [original_profile_annealed_eq_permanent_pressure law _ (S.nonneg _)] using
    stochastic_permanent_circular_local_L1 S hDiff hRows hCols R

end PeriodicBands
