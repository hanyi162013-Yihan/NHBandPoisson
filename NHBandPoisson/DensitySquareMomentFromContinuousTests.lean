module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! A Cauchy–Schwarz comparison on bounded continuous tests implies
an (L^2) bound for the Radon–Nikodym density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem sqrt_integral_sq_add_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂ν) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂ν) + Real.sqrt (∫ x, g x ^ 2 ∂ν) := by
  have hf₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hg₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hfg := hf.integrable_mul hg
  have he (x : X) : (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by ring
  simp_rw [he]
  have h₁ := integral_add (hf₂.add (hfg.const_mul (2 : ℝ))) hg₂
  have h₂ := integral_add hf₂ (hfg.const_mul (2 : ℝ))
  simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₂
  rw [h₁, h₂, integral_const_mul]
  have hBound := (integral_mono hfg (hf.norm.integrable_mul hg.norm)
    (fun x ↦ by simpa only [Real.norm_eq_abs, Pi.mul_apply, ← abs_mul] using le_abs_self (f x * g x))).trans
      (integral_mul_norm_le_sqrt_integral_sq hf hg)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  change (∫ x, f x * g x ∂ν) ≤ _ at hBound
  nlinarith only [Real.sq_sqrt (integral_nonneg (μ := ν) fun x ↦ sq_nonneg (f x)),
    Real.sq_sqrt (integral_nonneg (μ := ν) fun x ↦ sq_nonneg (g x)), hBound]

theorem abs_integral_le_sqrt_integral_sq_of_continuous_tests
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : BoundedContinuousFunction X ℝ, |∫ x, g x ∂μ| ≤ C * Real.sqrt (∫ x, g x ^ 2 ∂ν))
    {f : X → ℝ} (hf : MemLp f 2 (μ + ν)) :
    |∫ x, f x ∂μ| ≤ C * Real.sqrt (∫ x, f x ^ 2 ∂ν) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let α := ε / (1 + C)
  have hα : 0 < α := div_pos hε (by positivity)
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) (μ + ν) := by simpa using hf
  obtain ⟨g, hApprox, hg'⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (show (0 : ℝ) < 2 by norm_num) (sq_pos_of_pos hα)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hApprox
  have hg : MemLp g 2 (μ + ν) := by simpa using hg'
  have hμ : μ ≤ μ + ν := Measure.le_iff.mpr fun s _ ↦ by
    rw [Measure.add_apply]
    exact le_add_of_nonneg_right zero_le
  have hν : ν ≤ μ + ν := Measure.le_iff.mpr fun s _ ↦ by
    rw [Measure.add_apply]
    exact le_add_of_nonneg_left zero_le
  have hD := (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have hDiff (η : Measure X) (hη : η ≤ μ + ν) :
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂η) ≤ α := by
    have hB := (integral_mono_measure hη (ae_of_all _ fun x ↦ sq_nonneg (f x - g x)) hD).trans hApprox
    exact (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq hα.le)
  have hFμ : Integrable f μ := (hf.mono_measure hμ).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hGμ : Integrable g μ := (hg.mono_measure hμ).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hFν := hf.mono_measure hν
  have hGν := hg.mono_measure hν
  have hFpart :
      |∫ x, f x ∂μ| ≤ Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) + |∫ x, g x ∂μ| := by
    have hEq : (∫ x, f x ∂μ) = (∫ x, f x - g x ∂μ) + ∫ x, g x ∂μ := by
      rw [integral_sub hFμ hGμ, sub_add_cancel]
    have hD := (norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x)).trans
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        integral_abs_le_sqrt_integral_sq ((hf.sub hg).mono_measure hμ))
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hD) le_rfl)
  have hGpart : Real.sqrt (∫ x, g x ^ 2 ∂ν) ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) + α := by
    have hEq (x : X) : f x + (g x - f x) = g x := by ring
    calc
      _ = Real.sqrt (∫ x, (f x + (g x - f x)) ^ 2 ∂ν) := by simp only [hEq]
      _ ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) + Real.sqrt (∫ x, (g x - f x) ^ 2 ∂ν) :=
        sqrt_integral_sq_add_le hFν (hGν.sub hFν)
      _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have he (x : X) : (g x - f x) ^ 2 = (f x - g x) ^ 2 := by ring
        simp only [he]
        exact hDiff ν hν
  calc
    _ ≤ α + C * (Real.sqrt (∫ x, f x ^ 2 ∂ν) + α) :=
      hFpart.trans (add_le_add (hDiff μ hμ) ((h g).trans (mul_le_mul_of_nonneg_left hGpart hC)))
    _ = _ := by unfold α; field_simp [show 1 + C ≠ 0 from (by positivity : 0 < 1 + C).ne']; ring

theorem lintegral_rnDeriv_sq_le_of_continuous_tests
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : μ ≪ ν)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : BoundedContinuousFunction X ℝ, |∫ x, g x ∂μ| ≤ C * Real.sqrt (∫ x, g x ^ 2 ∂ν)) :
    (∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal) ^ 2) ∂ν) ≤ ENNReal.ofReal (C ^ 2) := by
  let f (x : X) := (μ.rnDeriv ν x).toReal
  let u (n : ℕ) (x : X) := min (f x) (n : ℝ)
  have hf : Measurable f := ENNReal.measurable_toReal.comp (μ.measurable_rnDeriv ν)
  have hU (n : ℕ) : Measurable (u n) := hf.min measurable_const
  have hU₀ (n : ℕ) (x : X) : 0 ≤ u n x := le_min ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hUB (n : ℕ) (x : X) : ‖u n x‖ ≤ (n : ℝ) := by
    rw [Real.norm_of_nonneg (hU₀ n x)]
    exact min_le_right _ _
  have hBound (n : ℕ) : (∫ x, u n x ^ 2 ∂ν) ≤ C ^ 2 := by
    have hUF : MemLp (u n) 2 (μ + ν) :=
      memLp_of_bounded (ae_of_all _ fun x ↦ ⟨hU₀ n x, min_le_right _ _⟩) (hU n).aestronglyMeasurable _
    have hUM : Integrable (u n) μ :=
      ⟨(hU n).aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ (hUB n))⟩
    have hUN : Integrable (fun x ↦ u n x ^ 2) ν := by
      have hν : ν ≤ μ + ν := Measure.le_iff.mpr fun s _ ↦ by
        rw [Measure.add_apply]
        exact le_add_of_nonneg_left zero_le
      have hLp := hUF.mono_measure hν
      exact (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
    have hP : (∫ x, u n x ^ 2 ∂ν) ≤ ∫ x, u n x ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hAC]
      exact integral_mono hUN ((integrable_toReal_rnDeriv_mul_iff hAC).mpr hUM)
        (fun x ↦ by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hU₀ n x))
    have hE := (hP.trans (le_abs_self _)).trans (abs_integral_le_sqrt_integral_sq_of_continuous_tests μ ν hC h hUF)
    let s := Real.sqrt (∫ x, u n x ^ 2 ∂ν)
    have hS₀ : 0 ≤ s := Real.sqrt_nonneg _
    have hS₂ : s ^ 2 = ∫ x, u n x ^ 2 ∂ν := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (u n x))
    rw [← hS₂] at hE ⊢
    have hsC : s ≤ C := by
      rcases hS₀.eq_or_lt with hs | hs
      · exact hs ▸ hC
      · apply le_of_mul_le_mul_right _ hs
        rw [Real.sqrt_sq hS₀] at hE
        simpa only [pow_two] using hE
    exact pow_le_pow_left₀ hS₀ hsC 2
  let v (n : ℕ) (x : X) := ENNReal.ofReal (u n x ^ 2)
  have hV (n : ℕ) : Measurable (v n) := ((hU n).pow_const _).ennreal_ofReal
  have hVM : Monotone v := by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hU₀ n x) (min_le_min_left _ (Nat.cast_le.mpr hnm)) 2)
  have hEq : (fun x ↦ ENNReal.ofReal (f x ^ 2)) = fun x ↦ ⨆ n, v n x := by
    funext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt (f x)
      exact le_iSup_of_le n (by unfold v u; rw [min_eq_left hn.le])
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hU₀ n x) (min_le_left _ _) 2)
  change (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) ≤ _
  rw [hEq, lintegral_iSup hV hVM]
  apply iSup_le
  intro n
  have hInt : Integrable (fun x ↦ u n x ^ 2) ν := by
    refine ⟨((hU n).pow_const _).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := (n : ℝ) ^ 2) ?_⟩
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hU₀ n x) (min_le_right _ _) 2
  unfold v
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦ sq_nonneg (u n x))]
  exact ENNReal.ofReal_le_ofReal (hBound n)

end NHBandPoisson
