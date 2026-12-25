module

public import NHBandPoisson.SwitchProfileEnergyLimit
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeRangeTailBound

/-! The actual Poisson energy is bounded by the squared bridge
range, so its tails have a uniform inverse-square bound. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonCountNormalizedSwitchProfileEnergy_nonneg (n : ℕ) (p : State) :
    0 ≤ poissonCountNormalizedSwitchProfileEnergy n p :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem abs_poissonCountNormalizedRawSwitchBridgeProfile_le_range (n : ℕ) (p : State) (t : unitInterval) :
    |poissonCountNormalizedRawSwitchBridgeProfile n p t| ≤ poissonCountNormalizedRawSwitchBridgeRange n p := by
  let Z := poissonCountNormalizedRawSwitchBridgeProfile n p
  let M := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hB (u : unitInterval) : |Z u| ≤ M := by
    rw [show Z u = M*((poissonSwitchEmpiricalCDF n p u:ℝ)-(u:ℝ)) from
      (poissonSwitchEmpiricalCDF_discrepancy_eq n p u).symm,abs_mul,abs_of_nonneg hM]
    apply mul_le_of_le_one_right hM
    apply abs_le.mpr
    exact ⟨by linarith [(poissonSwitchEmpiricalCDF n p u).2.1,u.2.2],
      by linarith [(poissonSwitchEmpiricalCDF n p u).2.2,u.2.1]⟩
  have hUp : BddAbove (range Z) := ⟨M,by rintro _ ⟨u,rfl⟩; exact (le_abs_self _).trans (hB u)⟩
  have hLo : BddBelow (range Z) := ⟨-M,by rintro _ ⟨u,rfl⟩; exact (abs_le.mp (hB u)).1⟩
  have hZero : Z 0 = 0 := by
    rw [show Z 0 = M*((poissonSwitchEmpiricalCDF n p 0:ℝ)-((0:unitInterval):ℝ)) from
      (poissonSwitchEmpiricalCDF_discrepancy_eq n p 0).symm,poissonSwitchEmpiricalCDF_zero,sub_self,mul_zero]
  have hZeroMem : (0:ℝ) ∈ range Z := ⟨0,hZero⟩
  have hL := csInf_le hLo hZeroMem
  have hU := le_csSup hUp hZeroMem
  have hLt := csInf_le hLo (mem_range_self t)
  have hUt := le_csSup hUp (mem_range_self t)
  rw [poissonCountNormalizedRawSwitchBridgeRange_eq_csSup_sub_csInf]
  change |Z t| ≤ sSup (range Z)-sInf (range Z)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem poissonCountNormalizedSwitchProfileEnergy_le_range_sq (n : ℕ) (p : State) :
    poissonCountNormalizedSwitchProfileEnergy n p ≤ (poissonCountNormalizedRawSwitchBridgeRange n p)^2 := by
  have h := abs_unitIntervalProfileEnergy_sub_pathEnergy_le
    (Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)) (monotone_poissonSwitchEmpiricalCDF n p)
    (0 : C(unitInterval, ℝ)) (poissonCountNormalizedRawSwitchBridgeRange_nonneg n p)
    (fun t ↦ by
      rw [poissonSwitchEmpiricalCDF_discrepancy_eq]
      simpa only [ContinuousMap.zero_apply,sub_zero] using
        abs_poissonCountNormalizedRawSwitchBridgeProfile_le_range n p t)
  have he : unitIntervalPathEnergy (0 : C(unitInterval, ℝ)) = 0 := by simp [unitIntervalPathEnergy]
  have hA : |poissonCountNormalizedSwitchProfileEnergy n p| ≤ (poissonCountNormalizedRawSwitchBridgeRange n p)^2 := by
    simpa only [poissonCountNormalizedSwitchProfileEnergy,he,sub_zero,norm_zero,mul_zero,zero_add,pow_two] using h
  exact (le_abs_self _).trans hA

theorem exists_measureReal_poissonCountNormalizedSwitchProfileEnergy_gt_le :
    ∃ K ≥ (0:ℝ), ∀ n t, 0 < t →
      law.real {p | t < poissonCountNormalizedSwitchProfileEnergy n p} ≤ K/t^2 := by
  obtain ⟨K,hK,hB⟩ := exists_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt_le
  refine ⟨K,hK,fun n t ht ↦ ?_⟩
  have hSub : {p | t < poissonCountNormalizedSwitchProfileEnergy n p} ⊆
      {p | Real.sqrt t < poissonCountNormalizedRawSwitchBridgeRange n p} := by
    intro p hp
    change t < poissonCountNormalizedSwitchProfileEnergy n p at hp
    change Real.sqrt t < poissonCountNormalizedRawSwitchBridgeRange n p
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (poissonCountNormalizedRawSwitchBridgeRange_nonneg n p),
      Real.sq_sqrt ht.le]
    exact hp.trans_le (poissonCountNormalizedSwitchProfileEnergy_le_range_sq n p)
  have h := hB n (Real.sqrt t) (Real.sqrt_pos.mpr ht)
  rw [show (Real.sqrt t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht.le]] at h
  exact (measureReal_mono hSub).trans h

end NHBandPoisson.PlanarPoissonSample
