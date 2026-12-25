module

public import NHBandPoisson.ConditionalLowerTailDeficitLaw
public import NHBandPoisson.UniformRealDistributionConvergence

/-! Uniform CDF comparison remains quantitative after conditioning
on a positive lower-tail event, including for a finite law with atoms. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem abs_measureReal_Iio_sub_Iic_le_of_uniform_Iic {P Q : ProbabilityMeasure ℝ}
    (hAtom : ∀ t : ℝ, (Q : Measure ℝ) {t} = 0) {δ : ℝ}
    (hF : ∀ t : ℝ, |(P : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| ≤ δ) (t : ℝ) :
    |(P : Measure ℝ).real (Iio t)-(Q : Measure ℝ).real (Iic t)| ≤ δ := by
  let G (x : ℝ) := (Q : Measure ℝ).real (Iic x)
  have hG : Continuous G := by
    rw [show G = (cdf (Q : Measure ℝ) : ℝ → ℝ) from funext fun x ↦ (cdf_eq_real _ _).symm]
    exact continuous_cdf_of_singletons_null _ hAtom
  have hL : G t-δ ≤ (P : Measure ℝ).real (Iio t) := by
    have h := ((hG.continuousAt (x:=t)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio t))).sub_const δ
    refine le_of_tendsto h ?_
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[<] t, x < t from self_mem_nhdsWithin] with x hx
    have h₁ : G x-δ ≤ (P : Measure ℝ).real (Iic x) := by
      have he := (abs_le.mp (hF x)).1
      unfold G
      linarith
    exact h₁.trans (measureReal_mono (Iic_subset_Iio.mpr hx))
  have hU : (P : Measure ℝ).real (Iio t) ≤ (P : Measure ℝ).real (Iic t) :=
    measureReal_mono Iio_subset_Iic_self
  apply abs_le.mpr
  exact ⟨by change -δ ≤ (P : Measure ℝ).real (Iio t)-G t; linarith only [hL],
    (sub_le_sub_right hU _).trans (abs_le.mp (hF t)).2⟩

private theorem abs_ratio_sub_ratio_le_of_order {p₀ p₁ q₀ q₁ : ℝ} (hp : 0 < p₀) (hq : 0 < q₀)
    (h₁ : 0 ≤ q₁) (h₂ : q₁ ≤ q₀) :
    |p₁/p₀-q₁/q₀| ≤ (|p₁-q₁|+|p₀-q₀|)/p₀ := by
  have hE : p₁/p₀-q₁/q₀ = ((p₁-q₁)-(q₁/q₀)*(p₀-q₀))/p₀ := by
    field_simp [hp.ne',hq.ne']
    ring
  have hQ : 0 ≤ q₁/q₀ := div_nonneg h₁ hq.le
  have hQ' : q₁/q₀ ≤ 1 := (div_le_one hq).mpr h₂
  rw [hE,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ = |(p₁-q₁)+ -((q₁/q₀)*(p₀-q₀))| := by rw [sub_eq_add_neg]
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_neg,abs_mul,abs_of_nonneg hQ]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hQ'))

theorem abs_lowerTailDeficitLaw_Ioi_sub_le_of_uniform_cdf {P Q : ProbabilityMeasure ℝ}
    (hAtom : ∀ t : ℝ, (Q : Measure ℝ) {t} = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ t : ℝ, |(P : Measure ℝ).real (Iic t)-(Q : Measure ℝ).real (Iic t)| ≤ δ)
    {x : ℝ} (hx : 0 < x) (hp : 0 < (P : Measure ℝ).real (Iic x))
    (hq : 0 < (Q : Measure ℝ).real (Iic x)) (t : ℝ) :
    |(lowerTailDeficitLaw P x : Measure ℝ).real (Ioi t)-(lowerTailDeficitLaw Q x : Measure ℝ).real (Ioi t)| ≤
      2*δ/(P : Measure ℝ).real (Iic x) := by
  rw [measureReal_lowerTailDeficitLaw_Ioi_eq_Iio_ratio P hx hp,
    measureReal_lowerTailDeficitLaw_Ioi Q hAtom hx hq]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht,ite_eq_left ht]
    have hMono : (Q : Measure ℝ).real (Iic (x-t*x^2)) ≤ (Q : Measure ℝ).real (Iic x) :=
      measureReal_mono (Iic_subset_Iic.mpr (sub_le_self _ (mul_nonneg ht (sq_nonneg _))))
    refine (abs_ratio_sub_ratio_le_of_order hp hq measureReal_nonneg hMono).trans ?_
    rw [two_mul]
    exact div_le_div_of_nonneg_right
      (add_le_add (abs_measureReal_Iio_sub_Iic_le_of_uniform_Iic hAtom hF _) (hF x)) hp.le
  · rw [ite_eq_right ht,ite_eq_right ht,sub_self,abs_zero]
    positivity

end NHBandPoisson
