module

public import NHBandPoisson.SubcriticalRingMassSecondOrderReadout

/-! The finite quadratic readouts equal the centered participation and
entropy deficit after division by the width fluctuation variance scale. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem ringPathSiteMean_ringScaledBlockMassPath_eq_one {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : ℝ) (f : C(unitInterval, ℝ)) :
    ringPathSiteMean ℓ (ringScaledBlockMassPath ℓ a f) = 1 := by
  rw [ringScaledBlockMassPath, map_smul, smul_eq_mul,
    inv_mul_cancel₀ (ringPathSiteMean_exponentialPath_pos hℓ a f).ne']

theorem ringBlockMassSecondOrderReadout_inverseSmul_sub_one {ℓ : ℕ} (hℓ : 0 < ℓ)
    {s : ℝ} (hs : 0 < s) (g : C(unitInterval, ℝ)) (hg : ringPathSiteMean ℓ g = 1) :
    ringBlockMassSecondOrderReadout ℓ s (s⁻¹ • (g - 1)) =
      (((ringBlockMassStatistics ℓ g).1 - 1) / s ^ 2, (ringBlockMassStatistics ℓ g).2 / s ^ 2) := by
  let f := s⁻¹ • (g - 1)
  have hScale : s • f = g - 1 := by
    rw [show f = s⁻¹ • (g - 1) from rfl, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hf : ringPathSiteMean ℓ f = 0 := by
    simp only [f, map_smul, map_sub, hg, ringPathSiteMean_one hℓ, sub_self, smul_zero]
  have hG : g = 1 + s • f := by rw [hScale]; abel
  have hSq : g ^ 2 = 1 + (2 * s) • f + s ^ 2 • f ^ 2 := by
    ext t
    have hPoint : g t = 1 + s * f t := by
      have h := congrArg (fun p : C(unitInterval, ℝ) ↦ p t) hG
      simpa only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
        smul_eq_mul] using h
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.pow_apply, smul_eq_mul, hPoint]
    ring
  apply Prod.ext
  · change ringPathSiteMean ℓ (f ^ 2) = (ringPathSiteMean ℓ (g ^ 2) - 1) / s ^ 2
    have h := congrArg (ringPathSiteMean ℓ) hSq
    simp only [map_add, map_smul, hf, ringPathSiteMean_one hℓ, smul_eq_mul, mul_zero, add_zero] at h
    rw [h, add_sub_cancel_left]
    field_simp [hs.ne']
  · change ringPathSiteMean ℓ (massEntropyDensityPath (1 + s • f) - s • f) / s ^ 2 =
      ringPathSiteMean ℓ (massEntropyDensityPath g) / s ^ 2
    rw [← hG, map_sub, map_smul, hf, smul_zero, sub_zero]

def ringBlockMassSecondOrderObservation (k : ℕ) (W : ℝ) (y : RingIncrements (k + 1)) : ℝ × ℝ :=
  let p := normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y)
  let M : ℝ := (k + 1 : ℕ)
  ((W / M) * (M * (∑ j, p j ^ 2) - 1), (W / M) * ∑ j, p j * Real.log (M * p j))

theorem ringBlockMassSecondOrderReadout_eq_observation (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k + 1)) :
    let s := Real.sqrt (((k + 1 : ℕ) : ℝ) / W)
    let c := Real.sqrt (W / ((k + 1 : ℕ) : ℝ))
    ringBlockMassSecondOrderReadout (k + 1) s
      (ringBlockMassFluctuationReadout (k + 1) s (ringIncrementPathReadout (k + 1) c y)) =
      ringBlockMassSecondOrderObservation k W y := by
  intro s c
  let M : ℝ := (k + 1 : ℕ)
  let g := ringScaledBlockMassReadout (k + 1) W y
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hM hW)
  have hS : s ^ 2 = M / W := Real.sq_sqrt (div_nonneg hM.le hW.le)
  have hg : ringPathSiteMean (k + 1) g = 1 :=
    ringPathSiteMean_ringScaledBlockMassPath_eq_one (Nat.succ_pos k) s (ringIncrementPathReadout (k + 1) c y)
  change ringBlockMassSecondOrderReadout (k + 1) s (s⁻¹ • (g - 1)) = _
  rw [ringBlockMassSecondOrderReadout_inverseSmul_sub_one (Nat.succ_pos k) hs g hg,
    show ringBlockMassStatistics (k + 1) g = _ from ringBlockMassStatistics_ringScaledBlockMassReadout k hW y,
    hS]
  simp only [ringBlockMassSecondOrderObservation, div_eq_mul_inv, mul_inv_rev, inv_inv]
  congr 1 <;> ring

end NHBandPoisson

