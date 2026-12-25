module

public import NHBandPoisson.GaussianPinnedBoxMatrix

/-! Uniform fractional moments of each conditionally sampled entry. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_gaussianPinnedBoxRowValue_prod_le {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] {W ℓ : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : 0<W) (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (A : Ω → BandMatrix W ℓ) (z : ℂ) (hz : ‖z‖≤1) (a j : Site W ℓ) (ha : P (a,a))
    (f : BoxRowColumns P a → J) (hCard : Fintype.card (BoxRowColumns P a)≤4*W)
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    (∫⁻ p, scalarSquarePower q (gaussianPinnedBoxRowValue P (A p.1) z a (p.2 ∘ f) j)
      ∂μ.prod (Measure.pi (fun _ : J ↦ entryLaw W))) ≤ ((35*W:ℕ):ℝ≥0∞) := by
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let F (v : J → ℂ) := 4*(∑ k : BoxRowColumns P a, ‖v (f k)‖)+3*‖z‖
  let G (v : J → ℂ) := ENNReal.ofReal ((F v)^(2*q))
  have hF : Measurable F :=
    ((Finset.measurable_fun_sum _ (fun k _ ↦ (measurable_pi_apply (f k)).norm)).const_mul 4).add_const _
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const (2*q)).comp hF)
  have hEnv (ω : Ω) (ξ : J → ℂ) :
      ‖gaussianPinnedBoxRowValue P (A ω) z a (ξ ∘ f) j‖≤F ξ := by
    by_cases hj : P (a,j)
    · rw [gaussianPinnedBoxRowValue,dite_eq_left hj]
      let i : BoxRowColumns P a := ⟨j,hj⟩
      have h := norm_gaussianPinnedBoxRow_le P (A ω) z a ha (ξ ∘ f) i
      have hi : ‖ξ (f i)‖≤∑ k, ‖ξ (f k)‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (ξ (f k))) (Finset.mem_univ i)
      have hS : 0≤∑ k, ‖ξ (f k)‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (ξ (f k))
      refine h.trans ?_
      unfold F
      change ‖ξ (f i)‖+(∑ k, ‖ξ (f k)‖)+‖z‖≤_
      linarith [norm_nonneg z]
    · rw [gaussianPinnedBoxRowValue,dite_eq_right hj,norm_zero]
      unfold F
      positivity
  have hC : 8*Fintype.card (BoxRowColumns P a)+3≤35*W := by omega
  calc
    _ ≤ ∫⁻ p, G p.2 ∂μ.prod ν := by
      apply lintegral_mono
      intro p
      change scalarSquarePower q (gaussianPinnedBoxRowValue P (A p.1) z a (p.2 ∘ f) j) ≤ G p.2
      rw [scalarSquarePower_eq_ofReal_norm_rpow]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hEnv p.1 p.2) (by positivity))
    _ = ∫⁻ ξ, G ξ ∂ν := (measurePreserving_snd (μ := μ) (ν := ν)).lintegral_comp hG
    _ ≤ _ := (lintegral_gaussianRowNoiseEnvelope_le hW f z hz (by positivity : 0<2*q)
      (by linarith : 2*q≤1)).trans (by exact_mod_cast hC)

end NHBandPoisson
