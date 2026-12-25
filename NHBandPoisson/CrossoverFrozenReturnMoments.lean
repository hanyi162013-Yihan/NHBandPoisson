module

public import NHBandPoisson.CrossoverActualShearReturnSquare
public import NHBandPoisson.CrossoverFrozenLogPathMoments

/-! The actual return factor has a uniform second moment under the
frozen Gaussian reference throughout a bounded crossover window. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 4900000 in
theorem exists_integral_square_crossoverFrozenReturnRatio_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hH : 0<H) (k : ℕ) (hk : 0<k) :
    ∃ C>0,∀ (l : ℕ) {q W : ℝ},0≤q → q≤1-δ → 0<W → (l+1:ℝ)/W≤H →
      let X := GinibreTangentFrozenComponent k→RingIncrements (l+1)
      let μ : Measure X := Measure.pi (fun _ ↦ quadraticRingGaussianIncrementLaw q W l)
      let R (f : X) := ginibreRowConstraintDensityRatio
        (ginibreCyclicComplexRowCovariance l q W) (ginibreTangentFrozenClosingWeight f)
      Integrable (fun f ↦ (R f)^2) μ ∧ (∫ f,(R f)^2 ∂μ)≤C := by
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_crossoverFrozenLogPath_le hδ hδ' hH
    (t:=4*(k:ℝ)) (mul_pos (by norm_num) (Nat.cast_pos.mpr hk)) k
  let b := (2/min (2/3:ℝ) (2*δ))^k
  have hb : 0<b := by unfold b; exact pow_pos (div_pos (by norm_num) (lt_min (by norm_num) (by positivity))) _
  refine ⟨b^2*C,by positivity,?_⟩
  intro l q W hq hBulk hW hRatio X μ R
  obtain ⟨hi,hLe⟩ := hExp l hq hBulk hW hRatio
  obtain ⟨hI,hRet⟩ := integrable_square_ginibreActualFrozenShear_returnRatio μ hq hδ hBulk hW hi
  exact ⟨hI,hRet.trans (mul_le_mul_of_nonneg_left hLe (sq_nonneg b))⟩

end NHBandPoisson
