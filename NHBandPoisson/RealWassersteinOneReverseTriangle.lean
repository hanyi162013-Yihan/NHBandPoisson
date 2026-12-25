module

public import NHBandPoisson.RealDensitySignedTailLaplace
public import NHBandPoisson.RealWassersteinOne

/-! The integrated-tail representation gives the reverse triangle
bound for nonnegative laws with finite first moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

theorem abs_toReal_realWassersteinOne_sub_le {P Q R : ProbabilityMeasure ℝ}
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) (hQ : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x)
    (hR : ∀ᵐ x ∂(R : Measure ℝ), 0 ≤ x)
    (hPI : Integrable id (P : Measure ℝ)) (hQI : Integrable id (Q : Measure ℝ))
    (hRI : Integrable id (R : Measure ℝ)) :
    |(realWassersteinOne P R).toReal-(realWassersteinOne Q R).toReal| ≤ (realWassersteinOne P Q).toReal := by
  let A (t : ℝ) := (P : Measure ℝ).real (Ioi t)
  let B (t : ℝ) := (Q : Measure ℝ).real (Ioi t)
  let C (t : ℝ) := (R : Measure ℝ).real (Ioi t)
  have hPR := integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hP hR hPI hRI
  have hQR := integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hQ hR hQI hRI
  have hPQ := integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hP hQ hPI hQI
  rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P R hPR,
    toReal_realWassersteinOne_eq_integral_abs_tail_sub Q R hQR,
    toReal_realWassersteinOne_eq_integral_abs_tail_sub P Q hPQ,← integral_sub hPR.abs hQR.abs]
  refine abs_integral_le_integral_abs.trans (integral_mono (hPR.abs.sub hQR.abs).abs hPQ.abs ?_)
  intro t
  change |(|A t-C t|-|B t-C t|)| ≤ |A t-B t|
  have hA : |A t-C t| ≤ |A t-B t|+|B t-C t| := abs_sub_le _ _ _
  have hB : |B t-C t| ≤ |A t-B t|+|A t-C t| := by
    rw [abs_sub_comm (A t) (B t)]
    exact abs_sub_le _ _ _
  exact abs_le.mpr ⟨by linarith only [hB],by linarith only [hA]⟩

end NHBandPoisson
