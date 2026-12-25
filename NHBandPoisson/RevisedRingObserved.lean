module

public import NHBandPoisson.RevisedRingAllocation

/-! Both insertions outside the mass window are bounded through the
tilted spectral moment. No mixed-column expansion enters this step. -/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {k W m : ℕ} (i : Site W (k+1)) (z : ℂ)

def fiberObserved (y : PinnedFreeCoordinates i) :=
  densityWeight z (ringFiberVector i y) * ENNReal.ofReal
    (sumForced i.2 z (normalizedMass (ringFiberVector i y)) (observed W z 1))

theorem measurable_observed :
    Measurable (observed (n:=k+1) W z 1) :=
  (meas_intensity W z _).add (meas_mark W z _)

theorem measurable_fiberObserved : Measurable (fiberObserved i z) := by
  have hs (s : Finset (Site W (k+1))) : Measurable
      (fun y ↦ forcedWeight z s * observed W z 1 (positionAt i s y)) :=
    ((measurable_observed z).comp (measurable_positionAt i s)).const_mul _
  exact (measurable_weight i z).mul (ENNReal.measurable_ofReal.comp
    (Finset.measurable_fun_sum _ fun s _ ↦ hs s))

theorem fiberObserved_total (hW : 0<W) (hk : 4≤k+1)
    (hm : columnRingMarked W (k+1) z =
      ∫⁻ ω, ENNReal.ofReal (fullMark W z ω) ∂jointMeasure i z) :
    (∫⁻ y in pinnedFreeDomain i, fiberObserved i z y) =
      finiteRingDensity W (k+1) z + columnRingMarked W (k+1) z := by
  have hi : Measurable (fun ω : Position (k+1) ↦ ENNReal.ofReal (fullIntensity W z ω)) :=
    ENNReal.measurable_ofReal.comp (meas_intensity _ _ _)
  rw [joint_intensity i z hW hk,hm,← lintegral_add_left hi]
  refine Eq.trans (joint_sum i z (measurable_observed z)
    (fun _ h ↦ observed_nonneg _ _ (by omega) h (fun _ ↦ zero_le_one))).symm ?_
  apply lintegral_congr_ae
  filter_upwards [joint_positive i z] with ω hω
  have h := mask_nonneg (W:=W) (z:=z) (χ:=1) (by omega : 1<k+1) hω (fun _ ↦ zero_le_one)
  exact ENNReal.ofReal_add h.1 h.2

theorem fiberObserved_bound (j : Site (m+2) (k+1)) (hk : 4≤k+1) (hz : ‖z‖ ≤ 1)
    (y : PinnedFreeCoordinates j) (hy : y ∈ pinnedFreeDomain j) :
    fiberObserved j z y ≤
      5 * (fiberDensity j z y * ENNReal.ofReal (Real.exp ‖(fiberStep j y).val‖)) := by
  let v := ringFiberVector j y
  have hW : 0<m+2 := by omega
  have hv : ∀ b, 0 < blockMass v b := blockMass_pos_of_coords_ne_zero hW v hy
  have ht := lintegral_gammaAdjugateNumerator_conditioned_le hW hk z hz v hy
  rw [← gammaAverage_rows,maxRingLogMassIncrement_eq_profile] at ht
  have hI : 0 ≤ profileSum j.2 z (normalizedMass v) Profile.intensity :=
    sum_nonneg fun s _ ↦ mul_nonneg (forcedWeight_nonneg _ _)
      (mask_nonneg (W:=m+2) (z:=z) (χ:=1) (ω:=(normalizedMass v,forcedCount s))
        (by omega) (normalizedMass_pos _) (fun _ ↦ zero_le_one)).1
  have hM : 0 ≤ profileSum j.2 z (normalizedMass v) Profile.mark :=
    sum_nonneg fun s _ ↦ mul_nonneg (forcedWeight_nonneg _ _)
      (mask_nonneg (W:=m+2) (z:=z) (χ:=1) (ω:=(normalizedMass v,forcedCount s))
        (by omega) (normalizedMass_pos _) (fun _ ↦ zero_le_one)).2
  rw [fiberObserved,sum_observed,ENNReal.ofReal_add hI hM,mul_add,
    ← spectral_weight (by omega) z j.2 v hv,← gamma_weight (by omega) z j.2 v hv,
    fiberDensity_eq j z hW hk y hy]
  let E := ENNReal.ofReal (Real.exp ‖(fiberStep j y).val‖)
  let A := (((m+2)*(k+1):ℕ):ℝ≥0∞)⁻¹ * rowActionDensity v (z • v)
  let J := expectedInvariantJacobian z v
  have hE : 1 ≤ E := ENNReal.one_le_ofReal.mpr (Real.one_le_exp (norm_nonneg _))
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at ht
  rw [← mul_assoc]
  change A*J + A*gammaAverage z v ≤ 5*(A*J*E)
  calc
    _ ≤ A*J*E + A*(4*E*J) := add_le_add (le_mul_of_one_le_right' hE) (mul_le_mul' le_rfl ht)
    _ = _ := by ring

end NHBandPoisson.RevisedRing
