module

public import NHBandPoisson.CriticalRingMassObservableMoments
public import NHBandPoisson.RingBlockMassSecondOrderIdentity

/-! Maximum mass, relative participation and the exponential entropy
deficit share a norm bound on each normalized profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def ringBlockMassJointMomentReadout (ℓ a b c : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  let s := ringBlockMassStatistics ℓ f
  ‖f‖^a * s.1^b * (Real.exp s.2)^c

def unitIntervalMassJointMomentReadout (a b c : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  let s := unitIntervalMassStatistics f
  ‖f‖^a * s.1^b * (Real.exp s.2)^c

theorem continuous_ringBlockMassJointMomentReadout (ℓ a b c : ℕ) :
    Continuous (ringBlockMassJointMomentReadout ℓ a b c) :=
  ((continuous_norm.pow a).mul ((continuous_ringBlockMassStatistics ℓ).fst.pow b)).mul
    ((Real.continuous_exp.comp (continuous_ringBlockMassStatistics ℓ).snd).pow c)

theorem continuous_unitIntervalMassJointMomentReadout (a b c : ℕ) :
    Continuous (unitIntervalMassJointMomentReadout a b c) :=
  ((continuous_norm.pow a).mul (continuous_unitIntervalMassStatistics.fst.pow b)).mul
    ((Real.continuous_exp.comp continuous_unitIntervalMassStatistics.snd).pow c)

theorem ringPathSiteMean_mono {ℓ : ℕ} {f g : C(unitInterval, ℝ)} (h : ∀ t, f t ≤ g t) :
    ringPathSiteMean ℓ f ≤ ringPathSiteMean ℓ g := by
  simp only [ringPathSiteMean_apply]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ h _) (Nat.cast_nonneg _)

private theorem massStatistics_max_bound
    (L : C(unitInterval, ℝ) →L[ℝ] ℝ)
    (hL : ∀ {f g}, (∀ t : unitInterval, f t ≤ g t) → L f ≤ L g)
    (f : C(unitInterval, ℝ)) (hf : ∀ t, 0 ≤ f t) (hMean : L f = 1) :
    0 ≤ L (f^2) ∧ L (f^2) ≤ ‖f‖ ∧ Real.exp (L (massEntropyDensityPath f)) ≤ ‖f‖ := by
  have hNorm : 0 < ‖f‖ := norm_pos_iff.mpr (by
    intro he
    rw [he,map_zero] at hMean
    exact zero_ne_one hMean)
  have hAb (t : unitInterval) : f t ≤ ‖f‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t)
  have hSq₀ := hL (f := 0) (g := f^2) (fun t ↦ by change 0 ≤ (f t)^2; exact sq_nonneg _)
  rw [map_zero] at hSq₀
  have hSq := hL (f := f^2) (g := ‖f‖ • f) (fun t ↦ by
    change (f t)^2 ≤ ‖f‖*f t
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hAb t) (hf t))
  rw [map_smul,hMean,smul_eq_mul,mul_one] at hSq
  have hH := hL (f := massEntropyDensityPath f) (g := Real.log ‖f‖ • f) (fun t ↦ by
    change f t*Real.log (f t) ≤ Real.log ‖f‖*f t
    by_cases h₀ : f t = 0
    · simp [h₀]
    · rw [mul_comm (Real.log ‖f‖)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne (hf t) (Ne.symm h₀)) (hAb t)) (hf t))
  rw [map_smul,hMean,smul_eq_mul,mul_one] at hH
  exact ⟨hSq₀,hSq,(Real.exp_le_exp.mpr hH).trans_eq (Real.exp_log hNorm)⟩

private theorem nonneg_and_le_massJointPower {v x y : ℝ} (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hx' : x ≤ v) (hy : Real.exp y ≤ v) (a b c : ℕ) :
    0 ≤ v^a*x^b*(Real.exp y)^c ∧ v^a*x^b*(Real.exp y)^c ≤ v^(a+b+c) := by
  refine ⟨by positivity,?_⟩
  rw [pow_add,pow_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' b) (pow_nonneg hv a))
    (pow_le_pow_left₀ (Real.exp_nonneg _) hy c) (by positivity) (by positivity)

theorem ringBlockMassJointMomentReadout_bounds (ℓ a b c : ℕ) (f : C(unitInterval, ℝ))
    (hf : ∀ t, 0 ≤ f t) (hMean : ringPathSiteMean ℓ f = 1) :
    0 ≤ ringBlockMassJointMomentReadout ℓ a b c f ∧
      ringBlockMassJointMomentReadout ℓ a b c f ≤ ‖f‖^(a+b+c) := by
  obtain ⟨h₀,hPart,hEnt⟩ := massStatistics_max_bound (ringPathSiteMean ℓ)
    (fun {_ _} h ↦ ringPathSiteMean_mono h) f hf hMean
  exact nonneg_and_le_massJointPower (norm_nonneg _) h₀ hPart hEnt a b c

theorem unitIntervalMassJointMomentReadout_bounds (a b c : ℕ) (f : C(unitInterval, ℝ))
    (hf : ∀ t, 0 ≤ f t) (hMean : unitIntervalPathMean f = 1) :
    0 ≤ unitIntervalMassJointMomentReadout a b c f ∧
      unitIntervalMassJointMomentReadout a b c f ≤ ‖f‖^(a+b+c) := by
  obtain ⟨h₀,hPart,hEnt⟩ := massStatistics_max_bound unitIntervalPathMean
    (fun {_ _} h ↦ unitIntervalPathMean_mono h) f hf hMean
  exact nonneg_and_le_massJointPower (norm_nonneg _) h₀ hPart hEnt a b c

theorem ringBlockMassJointMomentReadout_scaledReadout_bounds (k a b c : ℕ) (W : ℝ)
    (y : RingIncrements (k+1)) :
    let f := ringScaledBlockMassReadout (k+1) W y
    0 ≤ ringBlockMassJointMomentReadout (k+1) a b c f ∧
      ringBlockMassJointMomentReadout (k+1) a b c f ≤ ‖f‖^(a+b+c) := by
  intro f
  let s := Real.sqrt (((k+1:ℕ):ℝ)/W)
  let g := ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ))) y
  have hf : ∀ t, 0 ≤ f t := by
    intro t
    change 0 ≤ (ringPathSiteMean (k+1) (exponentialPath s g))⁻¹*Real.exp (s*g t)
    exact mul_nonneg (inv_nonneg.mpr (ringPathSiteMean_exponentialPath_pos (Nat.succ_pos _) _ _).le)
      (Real.exp_nonneg _)
  exact ringBlockMassJointMomentReadout_bounds (k+1) a b c f hf
    (ringPathSiteMean_ringScaledBlockMassPath_eq_one (Nat.succ_pos _) s g)

theorem tendsto_ringBlockMassJointMomentReadout_of_tendsto
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop)
    {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (h : Tendsto f atTop (𝓝 g))
    (a b c : ℕ) :
    Tendsto (fun n ↦ ringBlockMassJointMomentReadout (ℓ n) a b c (f n))
      atTop (𝓝 (unitIntervalMassJointMomentReadout a b c g)) := by
  have hS := tendsto_ringBlockMassStatistics_of_tendsto ℓ hℓ hLen h
  have hFst := (continuous_fst.tendsto (unitIntervalMassStatistics g)).comp hS
  have hSnd := (continuous_snd.tendsto (unitIntervalMassStatistics g)).comp hS
  have hE := (Real.continuous_exp.tendsto (unitIntervalMassStatistics g).2).comp hSnd
  exact ((h.norm.pow a).mul (hFst.pow b)).mul (hE.pow c)

end NHBandPoisson
