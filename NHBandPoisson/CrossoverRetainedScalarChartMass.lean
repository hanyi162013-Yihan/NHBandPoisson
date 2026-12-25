module

public import NHBandPoisson.CrossoverClippedInsertionMean
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A retained scalar factor converging in mean to a nonzero constant
forces the complement of its chart to have vanishing measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measure_compl_of_retained_scalar_mean
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (S : ∀ n,Set (Ω n)) (hS : ∀ n,MeasurableSet (S n))
    (f : ∀ n,Ω n→ℂ) {c : ℂ} (hc : c≠0)
    (hMass : ∀ᶠ n in atTop,(μ n) univ<⊤)
    (hI : ∀ᶠ n in atTop,Integrable (fun x ↦ (S n).indicator (f n) x-c) (μ n))
    (hMean : Tendsto (fun n ↦ ∫ x,‖(S n).indicator (f n) x-c‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ n (S n)ᶜ) atTop (𝓝 0) := by
  have hNorm : 0<‖c‖ := norm_pos_iff.mpr hc
  have hBound : ∀ᶠ n in atTop,(μ n).real (S n)ᶜ≤
      (∫ x,‖(S n).indicator (f n) x-c‖ ∂μ n)/‖c‖ := by
    filter_upwards [hMass,hI] with n hm hi
    have hEq : (∫ x in (S n)ᶜ,‖(S n).indicator (f n) x-c‖ ∂μ n)=(μ n).real (S n)ᶜ*‖c‖ := by
      calc
        _ = ∫ _ in (S n)ᶜ,‖c‖ ∂μ n := by
          apply setIntegral_congr_fun (hS n).compl
          intro x hx
          change ‖(S n).indicator (f n) x-c‖=‖c‖
          rw [indicator_of_notMem (show x∉S n from hx),zero_sub,norm_neg]
        _ = _ := by rw [setIntegral_const,smul_eq_mul]
    exact (le_div_iff₀ hNorm).mpr (hEq ▸
      setIntegral_le_integral hi.norm (.of_forall fun _ ↦ norm_nonneg _))
  have hReal : Tendsto (fun n ↦ (μ n).real (S n)ᶜ) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ ENNReal.toReal_nonneg) hBound (by
      simpa only [zero_div] using hMean.div_const ‖c‖)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' (hMass.mono fun n hn ↦ ?_)
  exact ENNReal.ofReal_toReal ((measure_mono (subset_univ ((S n)ᶜ))).trans_lt hn).ne

end NHBandPoisson
