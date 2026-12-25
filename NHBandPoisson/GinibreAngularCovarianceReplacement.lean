module

public import NHBandPoisson.GinibreAngularCovarianceSum
public import NHBandPoisson.SquareMomentComparison
public import Mathlib.Probability.Independence.Integration

/-! Replacing the shared past of a later centered cubic by an
independent surrogate bounds its covariance by the replacement error. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

theorem abs_integral_mul_le_ginibreIndependentReplacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hInd : IndepFun X Z μ) (hMean : (∫ x, X x ∂μ)=0) :
    |∫ x, X x*Y x ∂μ| ≤
      Real.sqrt (∫ x, (X x)^2 ∂μ)*Real.sqrt (∫ x, (Y x-Z x)^2 ∂μ) := by
  have hXZ : (∫ x, X x*Z x ∂μ)=0 := by
    rw [hInd.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hZ.aestronglyMeasurable,hMean,zero_mul]
  have hEq : (∫ x, X x*Y x ∂μ)=∫ x, X x*(Y x-Z x) ∂μ := by
    simp only [mul_sub]
    have hXY : Integrable (fun x ↦ X x*Y x) μ := hX.integrable_mul hY
    have hXZi : Integrable (fun x ↦ X x*Z x) μ := hX.integrable_mul hZ
    rw [integral_sub hXY hXZi,hXZ,sub_zero]
  rw [hEq]
  have hAbs : |∫ x, X x*(Y x-Z x) ∂μ|≤∫ x, |X x*(Y x-Z x)| ∂μ :=
    abs_integral_le_integral_abs
  refine hAbs.trans ?_
  have h := integral_mul_norm_le_sqrt_integral_sq hX (hY.sub hZ)
  simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_mul] using h

theorem integral_sq_sum_le_of_ginibreIndependentReplacements
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (X : Fin m → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ)
    (hMean : ∀ j, (∫ x, X j x ∂μ)=0)
    {D r : ℝ} (hD : 0≤D) (hr₀ : 0≤r) (hr : r<1)
    (hSq : ∀ j, (∫ x, (X j x)^2 ∂μ)≤D^2)
    (hTail : ∀ i j : Fin m, i<j → ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ IndepFun (X i) Z μ ∧
      (∫ x, (X j x-Z x)^2 ∂μ)≤(D*r^(j.val-i.val))^2) :
    (∫ x, (∑ j, X j x)^2 ∂μ)≤(m:ℝ)*D^2*(2*(1-r)⁻¹) := by
  apply integral_sq_sum_le_of_ginibreGeometricCovariances μ X hX (sq_nonneg D) hr₀ hr
  have hUp (i j : Fin m) (h : i<j) :
      |∫ x, X i x*X j x ∂μ|≤D^2*r^(Nat.dist i.val j.val) := by
    obtain ⟨Z,hZ,hInd,hRem⟩ := hTail i j h
    have h₁ := (Real.sqrt_le_sqrt (hSq i)).trans_eq (Real.sqrt_sq hD)
    have h₂ := (Real.sqrt_le_sqrt hRem).trans_eq (Real.sqrt_sq (mul_nonneg hD (pow_nonneg hr₀ _)))
    refine (abs_integral_mul_le_ginibreIndependentReplacement (hX i) (hX j) hZ hInd (hMean i)).trans ?_
    refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hD).trans_eq ?_
    rw [Nat.dist_eq_sub_of_le (show i.val ≤ j.val from h.le)]
    ring
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact hUp i j h
  · simp only [Nat.dist_self,pow_zero,mul_one,← pow_two]
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hSq i
  · simp_rw [mul_comm (X i _) (X j _)]
    rw [Nat.dist_comm]
    exact hUp j i h

end NHBandPoisson
