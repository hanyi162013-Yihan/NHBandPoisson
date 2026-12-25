module

public import NHBandPoisson.OpenPathCompensatedSqrtLogWidth

/-! The uncompensated homogeneous open potential at squared radius
two fifths has the same Brownian path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def openPathTwoFifthsGibbsDensity {n : ℕ} (W : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-W * openPathPotential (fun _ ↦ 2 / 5) y)

theorem measurable_openPathTwoFifthsGibbsDensity (W : ℝ) (n : ℕ) :
    Measurable (openPathTwoFifthsGibbsDensity (n := n) W) :=
  Real.measurable_exp.comp ((measurable_openPathPotential (fun _ ↦ 2 / 5)).const_mul (-W))

theorem openPathTwoFifthsGibbsDensity_eq_const_mul {n : ℕ} (W : ℝ) (y : Fin (n + 1) → ℝ) :
    openPathTwoFifthsGibbsDensity W y =
      Real.exp (-W * openPathPotential (fun _ ↦ 2 / 5) (0 : Fin (n + 1) → ℝ)) *
        openPathCompensatedGibbsDensity (2 / 5) (2 / 5) W (fun _ ↦ 0) y := by
  unfold openPathTwoFifthsGibbsDensity openPathCompensatedGibbsDensity
  rw [openPathCompensatedEnergy_twoFifths_eq, ← Real.exp_add]
  congr 1
  ring

theorem integrable_openPathTwoFifthsCompensatedGibbsDensity {W : ℝ} (hW : 1 ≤ W) (n : ℕ) :
    Integrable (openPathCompensatedGibbsDensity (n := n) (2 / 5) (2 / 5) W (fun _ ↦ 0)) :=
  integrable_openPathCompensatedGibbsDensity (L := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW
    (by positivity [openPathCoercivityConstant_pos (by norm_num : (2 / 5 : ℝ) < 2 / 3)])
    measurable_const (fun _ ↦ by simp)

theorem integrable_openPathTwoFifthsGibbsDensity {W : ℝ} (hW : 1 ≤ W) (n : ℕ) :
    Integrable (openPathTwoFifthsGibbsDensity (n := n) W) :=
  ((integrable_openPathTwoFifthsCompensatedGibbsDensity hW n).const_mul _).congr
    (ae_of_all _ fun y ↦ (openPathTwoFifthsGibbsDensity_eq_const_mul W y).symm)

def openPathTwoFifthsGibbsProbabilityLaw (n : ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ProbabilityMeasure (Fin (n + 1) → ℝ) :=
  normalizedPositiveDensityLaw volume (openPathTwoFifthsGibbsDensity W)
    (measurable_openPathTwoFifthsGibbsDensity W n) (integrable_openPathTwoFifthsGibbsDensity hW n)
    (fun _ ↦ Real.exp_pos _)

theorem openPathTwoFifthsGibbsProbabilityLaw_eq_compensated (n : ℕ) (W : ℝ) (hW : 1 ≤ W) :
    openPathTwoFifthsGibbsProbabilityLaw n W hW =
      openPathCompensatedGibbsProbabilityLaw (2 / 5) (2 / 5) W (fun _ ↦ 0) measurable_const
        (integrable_openPathTwoFifthsCompensatedGibbsDensity hW n) := by
  let X := Fin (n + 1) → ℝ
  have hId : (volume : Measure X).map id = ENNReal.ofReal (1 : ℝ) • volume := by
    rw [Measure.map_id, ENNReal.ofReal_one, one_smul]
  have h := map_normalizedPositiveDensityLaw_of_scaled_measure (volume : Measure X) volume id measurable_id
    (Real.exp_pos _) zero_lt_one hId (measurable_openPathTwoFifthsGibbsDensity W n)
    (measurable_openPathCompensatedGibbsDensity (2 / 5) (2 / 5) W measurable_const)
    (integrable_openPathTwoFifthsGibbsDensity hW n) (integrable_openPathTwoFifthsCompensatedGibbsDensity hW n)
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) (openPathTwoFifthsGibbsDensity_eq_const_mul W)
  have hM := congrArg (fun P : ProbabilityMeasure X ↦ (P : Measure X)) h
  change (openPathTwoFifthsGibbsProbabilityLaw n W hW : Measure X).map id = _ at hM
  rw [Measure.map_id] at hM
  exact ProbabilityMeasure.toMeasure_injective hM

theorem tendsto_openPathTwoFifthsGibbsPathLaw_of_sqrtLogWidth
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (openPathTwoFifthsGibbsProbabilityLaw (k n) (W n) (hW n)).map
        (quadraticOpenInterpolatedPath (k n) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  have h := tendsto_openPathCompensatedGibbsPathLaw_of_sqrtLogWidth
    (q := 2 / 5) (r := 2 / 5) (L := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl k hk W hW hWidth hScale
    (fun _ ↦ by positivity [openPathCoercivityConstant_pos (by norm_num : (2 / 5 : ℝ) < 2 / 3)])
    (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp)
  have hScale' : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hScale'] at h
  exact h.congr fun n ↦ by
    rw [openPathTwoFifthsGibbsProbabilityLaw_eq_compensated]
    rfl

end NHBandPoisson
