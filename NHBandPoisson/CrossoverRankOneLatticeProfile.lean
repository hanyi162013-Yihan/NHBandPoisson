module

public import NHBandPoisson.RingSiteLinearInterpolation
public import NHBandPoisson.CrossoverRankOnePinnedPalmLimit
public import NHBandPoisson.CrossoverRankOneChartFrames

/-! Linear interpolation of the lattice-normalized masses is
a varying readout of the same log profile. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def closeRingLogProfile (f : P) : P :=
  f-(f 1-f 0) • (⟨Subtype.val,continuous_subtype_val⟩ : P)

theorem continuous_closeRingLogProfile : Continuous closeRingLogProfile := by
  unfold closeRingLogProfile
  fun_prop

theorem closeRingLogProfile_periodic (f : P) : closeRingLogProfile f 1=closeRingLogProfile f 0 := by
  simp [closeRingLogProfile]

theorem closeRingLogProfile_eq (f : P) (hf : f 1=f 0) : closeRingLogProfile f=f := by
  simp [closeRingLogProfile,hf]

def crossoverRankOneLatticeMassFromLog (L : ℕ) (f : P) : P :=
  ringSiteLinearInterpolation L (ringScaledBlockMassPath L 1 (closeRingLogProfile f))

theorem continuous_crossoverRankOneLatticeMassFromLog {L : ℕ} (hL : 0<L) :
    Continuous (crossoverRankOneLatticeMassFromLog L) :=
  (continuous_ringSiteLinearInterpolation hL).comp
    ((continuous_ringScaledBlockMassPath hL 1).comp continuous_closeRingLogProfile)

theorem tendsto_crossoverRankOneLatticeMassFromLog
    (L : ℕ → ℕ) (hL : ∀ n, 0<L n) (hLen : Tendsto L atTop atTop)
    {f : ℕ → P} {g : P} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ crossoverRankOneLatticeMassFromLog (L n) (f n)) atTop
      (𝓝 (unitIntervalNormalizedExponentialPath 1 (closeRingLogProfile g))) := by
  have h := tendsto_ringScaledBlockMassPath_of_tendsto L hL hLen
    (tendsto_const_nhds (x:=1)) ((continuous_closeRingLogProfile.tendsto g).comp hf)
  apply tendsto_ringSiteLinearInterpolation_of_tendsto L hL hLen h
  simp only [unitIntervalNormalizedExponentialPath,ContinuousMap.smul_apply,exponentialPath_apply,
    closeRingLogProfile_periodic]

def crossoverRankOneLatticeMassFromProfile (L : ℕ) (f : P) : P :=
  ringSiteLinearInterpolation L ((ringPathSiteMean L f)⁻¹ • f)

theorem measurable_crossoverRankOneLatticeMassFromProfile {L : ℕ} (hL : 0<L) :
    Measurable (crossoverRankOneLatticeMassFromProfile L) :=
  (continuous_ringSiteLinearInterpolation hL).measurable.comp
    (((ringPathSiteMean L).continuous.measurable.inv).smul measurable_id)

theorem crossoverRankOneLatticeMassFromProfile_eq_of_periodic_log {L : ℕ} (f : P)
    (hf : f 1=f 0) :
    crossoverRankOneLatticeMassFromProfile L (unitIntervalNormalizedExponentialPath 1 f) =
      crossoverRankOneLatticeMassFromLog L f := by
  unfold crossoverRankOneLatticeMassFromProfile crossoverRankOneLatticeMassFromLog
    unitIntervalNormalizedExponentialPath ringScaledBlockMassPath
  rw [closeRingLogProfile_eq f hf,map_smul,smul_smul]
  have hP := (unitIntervalPathMean_exponentialPath_pos 1 f).ne'
  change ringSiteLinearInterpolation L
    ((((unitIntervalPathMean (exponentialPath 1 f))⁻¹ * ringPathSiteMean L (exponentialPath 1 f))⁻¹ *
      (unitIntervalPathMean (exponentialPath 1 f))⁻¹) • exponentialPath 1 f)=_
  rw [mul_inv,inv_inv,mul_assoc,
    mul_left_comm (unitIntervalPathMean (exponentialPath 1 f)),mul_inv_cancel₀ hP,mul_one]

theorem crossoverRankOneLatticeMassFromLog_at_site {l : ℕ} (b : RingIncrements (l+1)) (i : Fin (l+1)) :
    crossoverRankOneLatticeMassFromLog (l+1) (ringIncrementPathReadout (l+1) 1 b) (quadraticRingSiteTime i)=
      crossoverRankOnePhysicalMass b.val i := by
  unfold crossoverRankOneLatticeMassFromLog
  rw [ringSiteLinearInterpolation_at_site,
    closeRingLogProfile_eq _ (by rw [ringIncrementPathReadout_one,ringIncrementPathReadout_zero]),
    crossoverRankOnePhysicalMass_eq_profile]

end NHBandPoisson
