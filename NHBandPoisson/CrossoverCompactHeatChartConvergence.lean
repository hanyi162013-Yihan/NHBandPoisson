module

public import NHBandPoisson.CrossoverCompactHeatChartLaw
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.Matrix

/-! The standardized compact heat density on a fixed local chart
converges in weighted L1 against the product Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

theorem measurable_ginibreExponentialChartDensity :
    Measurable (@ginibreExponentialChartDensity k) := by
  have he : Measurable (@ginibreExponentialCayley k) :=
    measurable_ginibreUnitaryCayleyReadout.comp measurable_ginibreHermitianCoordinateExp
  have h := (ginibreHermitianCoordinateMap k).continuous.measurable.comp he
  unfold ginibreExponentialChartDensity
  apply Measurable.mul
  · have hD : Measurable (@ginibreCayleyDensity k) := by
      unfold ginibreCayleyDensity
      apply Measurable.inv
      apply Measurable.pow_const
      apply Measurable.norm
      have hDen : Continuous (@ginibreCayleyDenominator k) := by
        unfold ginibreCayleyDenominator
        fun_prop
      exact hDen.matrix_det.measurable
    exact hD.comp h
  · exact continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ (@ginibreExponentialCayley k)))

theorem measurable_crossoverCompactHeatGaussianDensity (t : ℝ) :
    Measurable (crossoverCompactHeatGaussianDensity (k:=k) t) := by
  let Z := crossoverCompactHeatCoordinates (k:=k) t
  have hZ : Measurable Z := (continuous_crossoverCompactHeatCoordinates t).measurable
  have hH := (continuous_ginibreUnitaryHeatReal k t).measurable.comp
    (measurable_ginibreHermitianCoordinateExp.comp hZ)
  have hE : Measurable (fun x : V ↦ Real.exp (- (∑ p,x p^2)/2)) := by
    apply Continuous.measurable
    fun_prop
  exact (hH.div (measurable_const.mul hE)).mul
    ((measurable_ginibreExponentialChartDensity.comp hZ).div_const _)

def crossoverCompactHeatGaussianChart (t ε : ℝ) (x : V) : ℝ :=
  if t*(∑ p,x p^2)<ε then crossoverCompactHeatGaussianDensity t x else 0

theorem measurable_crossoverCompactHeatGaussianChart (t ε : ℝ) :
    Measurable (crossoverCompactHeatGaussianChart (k:=k) t ε) := by
  have h : Continuous (fun x : V ↦ t*(∑ p,x p^2)) := by fun_prop
  exact Measurable.ite (measurableSet_lt h.measurable measurable_const)
    (measurable_crossoverCompactHeatGaussianDensity t) measurable_const

theorem tendsto_crossoverCompactHeatGaussianChart (ε : ℝ) (hε : 0<ε)
    (t : ℕ→ℝ) (h₀ : ∀ᶠ n in atTop,0<t n) (ht : Tendsto t atTop (𝓝 0)) (x : V) :
    Tendsto (fun n ↦ crossoverCompactHeatGaussianChart (t n) ε x) atTop (𝓝 1) := by
  refine (tendsto_crossoverCompactHeatGaussianDensity x t h₀ ht).congr' ?_
  have h := ht.mul_const (∑ p,x p^2)
  simp only [zero_mul] at h
  filter_upwards [h.eventually_lt_const hε] with n hn
  dsimp only [crossoverCompactHeatGaussianChart]
  rw [ite_eq_left hn]

theorem exists_tendsto_lintegral_crossoverCompactHeatGaussianChart_error (k : ℕ) :
    ∃ ε₀>0,∀ ε∈Ioc (0:ℝ) ε₀,∀ (t : ℕ→ℝ),
      (∀ᶠ n in atTop,0<t n) → Tendsto t atTop (𝓝 0) →
      ∀ g : (Fin k×Fin k→ℝ)→ℝ≥0∞, Measurable g →
        let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
        (∫⁻ x,g x ∂γ)<⊤ →
        Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal |crossoverCompactHeatGaussianChart (t n) ε x-1| * g x ∂γ)
          atTop (𝓝 0) := by
  obtain ⟨T,ε₀,C,hT,hε₀,hC,H⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε t h₀ ht g hg γ hgInt
  let F (n : ℕ) (x : Fin k×Fin k→ℝ) :=
    ENNReal.ofReal |crossoverCompactHeatGaussianChart (t n) ε x-1| * g x
  let D := ENNReal.ofReal (Real.exp (C*(T+ε₀))+1)
  have hMeas (n : ℕ) : Measurable (F n) :=
    (((continuous_abs.measurable.comp ((measurable_crossoverCompactHeatGaussianChart (t n) ε).sub
      measurable_const)).ennreal_ofReal).mul hg)
  have hBound : ∀ᶠ n in atTop,∀ᵐ x ∂γ,F n x≤D*g x := by
    filter_upwards [h₀,ht.eventually_lt_const hT] with n hn hSmall
    refine ae_of_all _ fun x ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    by_cases hx : t n*(∑ p,x p^2)<ε
    · rw [crossoverCompactHeatGaussianChart,ite_eq_left hx]
      obtain ⟨hp,hL⟩ := H (t n) hn hSmall.le x (hx.trans_le hε.2)
      have hL' : Real.log (crossoverCompactHeatGaussianDensity (t n) x)≤C*(T+ε₀) := by
        calc
          _ ≤ C*t n*(1+∑ p,x p^2) := (le_abs_self _).trans hL
          _ = C*(t n+t n*(∑ p,x p^2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hSmall.le (hx.le.trans hε.2)) hC.le
      have hExp := Real.exp_le_exp.mpr hL'
      rw [Real.exp_log hp] at hExp
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp.le,abs_one]; linarith only [hExp])
    · simp only [crossoverCompactHeatGaussianChart,ite_eq_right hx,zero_sub,abs_neg,abs_one]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hFin : (∫⁻ x,D*g x ∂γ)≠⊤ := by
    rw [lintegral_const_mul _ hg]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgInt.ne
  have hLim : ∀ᵐ x ∂γ,Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hg hgInt.ne] with x hx
    have h := tendsto_crossoverCompactHeatGaussianChart ε hε.1 t h₀ ht x
    have h₁ : Tendsto (fun n ↦ ENNReal.ofReal |crossoverCompactHeatGaussianChart (t n) ε x-1|)
        atTop (𝓝 0) := by
      have hC' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.sub_const 1).abs
      simpa only [Function.comp_def,sub_self,abs_zero,ENNReal.ofReal_zero] using hC'
    simpa only [F,zero_mul] using ENNReal.Tendsto.mul_const h₁ (Or.inr hx.ne)
  simpa only [F,lintegral_zero] using
    tendsto_lintegral_filter_of_dominated_convergence (μ:=γ) (fun x ↦ D*g x)
      (Eventually.of_forall hMeas) hBound hFin hLim

end NHBandPoisson
