module

public import NHBandPoisson.CrossoverArcCircleHeatTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Poisson summation identifies the Gaussian circle density with the
winding Fourier series in the alternating arc expansion. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem crossoverArcCircleHeatValue_eq_tsum_gaussian {t : ℝ≥0} (ht : 0<t) (x : ℝ) :
    crossoverArcCircleHeatValue t x=∑' n : ℤ,gaussianPDFReal 0 t (x+(n:ℝ)) := by
  let f (n : ℤ) := gaussianPDFReal 0 t (x+(n:ℝ))
  let g (n : ℤ) : ℝ≥0 := Real.toNNReal (f n)
  have hf (n : ℤ) : 0≤f n := gaussianPDFReal_nonneg _ _ _
  have hLift : ginibreCircleHeatKernel 1 t (x : AddCircle (1:ℝ))=∑' n : ℤ,(g n : ℝ≥0∞) := by
    rw [ginibreCircleHeatKernel,ENNReal.ofReal_one,one_mul,ginibreCircleProjectedDensity_coe,
      ginibreCirclePeriodization_eq_int_sum one_ne_zero]
    apply tsum_congr
    intro n
    rw [gaussianPDF,zsmul_eq_mul,mul_one]
    rfl
  have hS : Summable (fun n ↦ f n) := by
    have hSum := (ENNReal.tsum_coe_ne_top_iff_summable_coe (f:=g)).mp
      (hLift ▸ ginibreCircleHeatKernel_ne_top t ht (x : AddCircle (1:ℝ)))
    simpa only [g,Real.coe_toNNReal _ (hf _)] using hSum
  change (ginibreCircleHeatKernel 1 t (x : AddCircle (1:ℝ))).toReal=∑' n : ℤ,f n
  rw [hLift]
  change (∑' n : ℤ,ENNReal.ofReal (f n)).toReal=∑' n : ℤ,f n
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hS]
  exact ENNReal.toReal_ofReal (tsum_nonneg hf)

theorem crossoverArcCircleHeatValue_eq_fourier {t : ℝ≥0} (ht : 0<t) (x : ℝ) :
    (crossoverArcCircleHeatValue t x:ℂ)=∑' n : ℤ,
      Complex.exp (-2*(Real.pi:ℂ)^2*((t:ℝ):ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ)) := by
  let a : ℝ := 2*Real.pi*(t:ℝ)
  let b : ℂ := (x:ℂ)*Complex.I
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have ha : 0<a := by unfold a; positivity
  have haC : 0<(a:ℂ).re := by simpa using ha
  have hΘ := Complex.tsum_exp_neg_quadratic haC b
  have hL (n : ℤ) : -((Real.pi:ℂ))*(a:ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*b*(n:ℂ)=
      -2*(Real.pi:ℂ)^2*((t:ℝ):ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ) := by
    unfold a b
    push_cast
    ring
  have hN (n : ℤ) : -((Real.pi:ℂ))/(a:ℂ)*((n:ℂ)+Complex.I*b)^2=
      ((-(x+((-n:ℤ):ℝ))^2/(2*(t:ℝ)):ℝ):ℂ) := by
    have hi : Complex.I*b=-(x:ℂ) := by
      unfold b
      calc
        _ = (x:ℂ)*Complex.I^2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hi]
    unfold a
    push_cast
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have htC : ((t:ℝ):ℂ)≠0 := by exact_mod_cast htR.ne'
    field_simp [hπ,htC]
    <;> ring
  have hP : 1/(a:ℂ)^(1/2:ℂ)=((Real.sqrt a)⁻¹:ℝ) := by
    have hHalf : (1/2:ℂ)=((1/2:ℝ):ℂ) := by push_cast; rfl
    rw [Real.sqrt_eq_rpow,Complex.ofReal_inv,hHalf,← Complex.ofReal_cpow ha.le,one_div]
  let F (n : ℤ) := Complex.exp (((-(x+(n:ℝ))^2/(2*(t:ℝ)):ℝ)):ℂ)
  have hR : (∑' n : ℤ,Complex.exp (-(Real.pi:ℂ)/(a:ℂ)*((n:ℂ)+Complex.I*b)^2))=
      ∑' n : ℤ,F n := by
    simp_rw [hN]
    exact (Equiv.neg ℤ).tsum_eq F
  rw [crossoverArcCircleHeatValue_eq_tsum_gaussian ht,Complex.ofReal_tsum]
  simp_rw [hL] at hΘ
  rw [hP,hR] at hΘ
  rw [hΘ,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [gaussianPDFReal_def,sub_zero,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

theorem crossoverArcCircleHeatValue_inv_eq_fourier {T : ℝ} (hT : 0<T) (x : ℝ) :
    (crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x:ℂ)=∑' n : ℤ,
      Complex.exp (-2*(Real.pi:ℂ)^2*(n:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ)) := by
  have ht : 0<(Real.toNNReal T⁻¹ : ℝ≥0) := Real.toNNReal_pos.mpr (inv_pos.mpr hT)
  rw [crossoverArcCircleHeatValue_eq_fourier ht,Real.coe_toNNReal _ (inv_nonneg.mpr hT.le)]
  apply tsum_congr
  intro n
  congr 1
  rw [Complex.ofReal_inv,div_eq_mul_inv]
  ring

end NHBandPoisson
