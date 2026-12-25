module

public import NHBandPoisson.PoissonDerivativeProfile
public import NHBandPoisson.BlockDecaySum

/-! The first half of Lemma 7.1 from the ordinary deleted-row estimate
(4.4). It suffices to use its unweighted version at exponent one half. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeMassRatio (i : Site W n) (b : Fin n) (v : BandVector W n) :=
  Real.sqrt (blockMass v b / blockMass v i.1)

/-- The decaying moment in (4.4) on the short paths used in Section 7. -/
def PoissonOpenRatioDecay : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ c > 0, ∃ W₀ : ℕ, ∀ W n : ℕ,
    W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 → ∀ z ∈ bulk δ,
    ∀ i : Site W n, ∀ b : Fin n,
      (∫⁻ A, ENNReal.ofReal (probeMassRatio i b (pinnedRowCandidate A z i)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(c/W) * (openBlockDistance i.1 b:ℝ)))

theorem lintegral_probeProfileCost_le (hW : 0 < W) (i : Site W n) (z : ℂ)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ b : Fin n,
      (∫⁻ A, ENNReal.ofReal (probeMassRatio i b (pinnedRowCandidate A z i)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(c/W) * (openBlockDistance i.1 b:ℝ)))) :
    (∫⁻ A, ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate A z i)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C * (2*(1+c⁻¹)) * W) := by
  have hm (b : Fin n) : Measurable fun A ↦ ENNReal.ofReal (probeMassRatio i b
      (pinnedRowCandidate A z i)) :=
    (((continuous_blockMass b).measurable.div (continuous_blockMass i.1).measurable).sqrt.comp
      (measurable_pinnedRowCandidate_fixedParameter z i)).ennreal_ofReal
  have he (v : BandVector W n) : ENNReal.ofReal (probeProfileCost i v) =
      ∑ b, ENNReal.ofReal (probeMassRatio i b v) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun b _ ↦ hm b)]
  refine (Finset.sum_le_sum fun b _ ↦ h b).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hd := (sum_openBlockDecay_le i.1 (by positivity : 0 < c / W)).trans (min_le_right _ _)
  rw [inv_div,div_eq_mul_inv (W:ℝ) c] at hd
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith

set_option maxHeartbeats 500000 in
theorem probeOpenIntensity_profile_le (hW : 0 < W) (hn : 0 < n) (i j : Site W n) (z : ℂ) :
    (∫⁻ X, probeRowWeight i z X * ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate X z i))
      ∂probeOpenIntensity j z) ≤
    ∫⁻ X, ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate X z i)) ∂openMatrixLaw W n := by
  let F (v : BandVector W n) := ENNReal.ofReal (probeProfileCost i v)
  let H (q : ℂ × BandMatrix W n) := F (pinnedRowCandidate q.2 q.1 i)
  have hF : Measurable F := (measurable_probeProfileCost i).ennreal_ofReal
  have hH : Measurable H := by
    unfold H
    simpa only [Function.comp_def,Prod.swap] using
      hF.comp ((measurable_pinnedRowCandidate_joint i).comp measurable_swap)
  change (∫⁻ X, probeRowWeight i z X * H (z,X) ∂probeOpenIntensity j z) ≤
    ∫⁻ X, F (pinnedRowCandidate X z i) ∂openMatrixLaw W n
  rw [lintegral_probeOpenIntensity_row hW hn i j z hH]
  rw [lintegral_openPinnedRowCandidate_eq_exterior z i F hF]
  apply lintegral_mono
  intro p
  unfold gaussianRowMarkedIntensity H
  simp only [pinnedRowCandidate_addGaussianRow,lintegral_const,measure_univ,mul_one]
  apply mul_le_of_le_one_left zero_le
  apply ENNReal.ofReal_le_one.mpr
  refine (div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])).trans ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by unfold gaussianRowSpectralVariance; positivity))

end NHBandPoisson

