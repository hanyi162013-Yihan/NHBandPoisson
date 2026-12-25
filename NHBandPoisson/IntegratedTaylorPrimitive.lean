module

public import NHBandPoisson.IntegrableTranslationBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating a Taylor remainder once in the shift variable raises
the power of its L¹ bound by one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem integrable_and_integral_abs_primitive_le_of_integral_abs_derivative_bound
    {R D : ℝ → ℝ → ℝ} {K : ℝ} {k : ℕ} (hK : 0 ≤ K)
    (hR : ∀ x, R x 0 = 0) (hDiff : ∀ x u, HasDerivAt (R x) (D x u) u)
    (hCD : ∀ x, Continuous (D x))
    (hMeas : Measurable (fun p : ℝ × ℝ ↦ D p.2 p.1))
    (hI : ∀ u : ℝ, Integrable (fun x ↦ D x u))
    (hB : ∀ u : ℝ, (∫ x, |D x u|) ≤ K*|u|^k) (d : ℝ) :
    Integrable (fun x ↦ R x d) ∧
      (∫ x, |R x d|) ≤ K*|d|^(k+1) := by
  let I := Ι (0:ℝ) d
  let μ := (volume : Measure ℝ).restrict I
  let F (p : ℝ × ℝ) := D p.2 p.1
  let B := K*|d|^k
  have hFin : IsFiniteMeasure μ :=
    ⟨by unfold μ I; rw [Measure.restrict_apply_univ,Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hSize {u : ℝ} (hu : u ∈ I) : |u| ≤ |d| := by
    change u ∈ Ι (0:ℝ) d at hu
    rcases le_total 0 d with hd | hd
    · rw [uIoc_of_le hd] at hu
      rw [abs_of_nonneg hu.1.le,abs_of_nonneg hd]
      exact hu.2
    · rw [uIoc_of_ge hd] at hu
      rw [abs_of_nonpos hu.2,abs_of_nonpos hd]
      exact neg_le_neg hu.1.le
  have hIn : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hI,?_⟩
    have hSM := hMeas.norm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    refine Integrable.of_bound hSM.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    have h : 0 ≤ (∫ x, ‖D x u‖) := integral_nonneg fun _ ↦ norm_nonneg _
    change ‖∫ x, ‖D x u‖‖ ≤ B
    rw [Real.norm_of_nonneg h]
    simp only [Real.norm_eq_abs]
    exact (hB u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hSize hu) _) hK)
  have hEq (x : ℝ) : R x d = ∫ u in 0..d, D x u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hDiff x u)
      ((hCD x).intervalIntegrable _ _),hR,sub_zero]
  have hAbs (x : ℝ) : |R x d| = |∫ u, F (u,x) ∂μ| := by
    rw [hEq]
    rcases le_total 0 d with hd | hd
    · rw [intervalIntegral.integral_of_le hd]
      unfold μ I F
      rw [uIoc_of_le hd]
    · rw [intervalIntegral.integral_of_ge hd,abs_neg]
      unfold μ I F
      rw [uIoc_of_ge hd]
  have hRInt : Integrable (fun x ↦ R x d) := by
    rcases le_total 0 d with hd | hd
    · refine hIn.integral_prod_right.congr (ae_of_all _ fun x ↦ ?_)
      change (∫ u, F (u,x) ∂μ) = R x d
      rw [hEq,intervalIntegral.integral_of_le hd]
      unfold μ I F
      rw [uIoc_of_le hd]
    · refine hIn.integral_prod_right.neg.congr (ae_of_all _ fun x ↦ ?_)
      change -(∫ u, F (u,x) ∂μ) = R x d
      rw [hEq,intervalIntegral.integral_of_ge hd]
      unfold μ I F
      rw [uIoc_of_ge hd]
  refine ⟨hRInt,?_⟩
  simp_rw [hAbs]
  calc
    _ ≤ ∫ x, ∫ u, |F (u,x)| ∂μ :=
      integral_mono hIn.integral_prod_right.abs hIn.abs.integral_prod_right
        (fun _ ↦ abs_integral_le_integral_abs)
    _ = ∫ u, (∫ x, |F (u,x)|) ∂μ :=
      (integral_integral_swap (f := fun u x ↦ |F (u,x)|) hIn.abs).symm
    _ ≤ ∫ _u : ℝ, B ∂μ := by
      refine integral_mono_ae hIn.abs.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      exact (hB u).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hSize hu) _) hK)
    _ = _ := by
      rw [integral_const,smul_eq_mul,measureReal_def]
      unfold μ I
      rw [Measure.restrict_apply_univ,Real.volume_uIoc,sub_zero,ENNReal.toReal_ofReal (abs_nonneg _)]
      unfold B
      ring

end NHBandPoisson
