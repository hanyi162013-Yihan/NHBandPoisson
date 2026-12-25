module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Square moments control the effect of replacing a variable by a
nearby one, and bound the square moment of a sum of errors. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators Topology

namespace NHBandPoisson

theorem integral_mul_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ p, ‖X p‖*‖Y p‖ ∂μ) ≤ Real.sqrt (∫ p, (X p)^2 ∂μ) * Real.sqrt (∫ p, (Y p)^2 ∂μ) := by
  have h₂ : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hX' : MemLp X (ENNReal.ofReal 2) μ := by simpa using hX
  have hY' : MemLp Y (ENNReal.ofReal 2) μ := by simpa using hY
  have h := integral_mul_norm_le_Lp_mul_Lq h₂ hX' hY'
  simpa only [← Real.sqrt_eq_rpow,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ p, |X p| ∂μ) ≤ Real.sqrt (∫ p, (X p)^2 ∂μ) := by
  simpa using integral_mul_norm_le_sqrt_integral_sq hX (memLp_const (1:ℝ))

theorem abs_covariance_le_sqrt_variance_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X,Y;μ]| ≤ Real.sqrt (Var[X;μ])*Real.sqrt (Var[Y;μ]) := by
  rw [variance_eq_integral hX.aemeasurable,variance_eq_integral hY.aemeasurable,covariance,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  exact integral_mul_norm_le_sqrt_integral_sq (hX.sub (memLp_const _)) (hY.sub (memLp_const _))

theorem abs_variance_sub_le_of_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |Var[Y;μ]-Var[X;μ]| ≤ Var[Y-X;μ]+2*Real.sqrt (Var[X;μ])*Real.sqrt (Var[Y-X;μ]) := by
  let D := Y-X
  have hD : MemLp D 2 μ := hY.sub hX
  have hEq : Y = X+D := by unfold D; abel
  conv_lhs => rw [hEq]
  rw [variance_add hX hD,show Var[X;μ]+2*cov[X,D;μ]+Var[D;μ]-Var[X;μ] =
    Var[D;μ]+2*cov[X,D;μ] by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (variance_nonneg D μ),abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),mul_assoc]
  gcongr
  exact abs_covariance_le_sqrt_variance_prod hX hD

theorem tendsto_variance_of_sub {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, Ω n → ℝ} (hX : ∀ n, MemLp (X n) 2 (μ n))
    (hY : ∀ n, MemLp (Y n) 2 (μ n)) {v : ℝ}
    (hVar : Tendsto (fun n ↦ Var[X n;μ n]) l (𝓝 v))
    (hDiff : Tendsto (fun n ↦ Var[Y n-X n;μ n]) l (𝓝 0)) :
    Tendsto (fun n ↦ Var[Y n;μ n]) l (𝓝 v) := by
  have hUpper : Tendsto (fun n ↦ Var[Y n-X n;μ n]+2*Real.sqrt (Var[X n;μ n])*
      Real.sqrt (Var[Y n-X n;μ n])) l (𝓝 0) := by
    have h := hDiff.add (((Real.continuous_sqrt.tendsto v).comp hVar).const_mul 2 |>.mul
      ((Real.continuous_sqrt.tendsto 0).comp hDiff))
    simpa only [Real.sqrt_zero,mul_zero,add_zero,Function.comp_apply] using h
  have hSub : Tendsto (fun n ↦ Var[Y n;μ n]-Var[X n;μ n]) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ abs_variance_sub_le_of_sub (hX n) (hY n)) hUpper
  simpa only [zero_add,sub_add_cancel] using hSub.add hVar

theorem integral_finsetSum_sq_le {I Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset I) {D : I → Ω → ℝ} (hD : ∀ i ∈ s, MemLp (D i) 2 μ) :
    (∫ p, (∑ i ∈ s, D i p)^2 ∂μ) ≤ (s.card:ℝ)*∑ i ∈ s, ∫ p, (D i p)^2 ∂μ := by
  have hS : MemLp (fun p ↦ ∑ i ∈ s, D i p) 2 μ := by
    convert memLp_finsetSum' s hD using 1
    funext p
    simp only [Finset.sum_apply]
  have hI i hi := (memLp_two_iff_integrable_sq (hD i hi).aestronglyMeasurable).mp (hD i hi)
  calc
    _ ≤ ∫ p, (s.card:ℝ)*∑ i ∈ s, (D i p)^2 ∂μ := by
      apply integral_mono ((memLp_two_iff_integrable_sq hS.aestronglyMeasurable).mp hS)
        ((integrable_finsetSum s hI).const_mul _)
      intro p
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ)) (fun i ↦ D i p)
      simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using h
    _ = _ := by rw [integral_const_mul,integral_finsetSum s hI]

end NHBandPoisson
