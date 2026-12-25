module

public import NHBandPoisson.PoissonDerivativeRatio

/-! Sum the row bounds and apply the known upper bound on the path
density. No rate for the one-point density limit is used. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeOpenIntensity_regular (hW : 0 < W) (hn : 0 < n) (j : Site W n) (u : ℂ) :
    ∀ᵐ X ∂probeOpenIntensity j u, (u,X) ∈ boxSpectralRegularSet W n :=
  Measure.ae_smul_measure (ae_openPointwiseSpectralMatrixKernel_regular hW hn j u) _

theorem probeDerivativeSum_le (hW : 0 < W) (hn : 0 < n) (z : ℂ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hd : finiteOpenDensity W n z ≤ ENNReal.ofReal D)
    (h : ∀ i : Site W n,
      (∫⁻ X, ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate X z i)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * W)) :
    probeDerivativeSum W n z ≤ ENNReal.ofReal (Real.pi * (C+D) * W * ((W*n:ℕ):ℝ)) := by
  let j : Site W n := (⟨0,hn⟩,⟨0,hW⟩)
  let μ := probeOpenIntensity j z
  let F (i : Site W n) (X : BandMatrix W n) :=
    probeRowWeight i z X * ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate X z i))
  have hF (i : Site W n) : Measurable (F i) :=
    (measurable_probeRowWeight i z).mul (((measurable_probeProfileCost i).comp
      (measurable_pinnedRowCandidate_fixedParameter z i)).ennreal_ofReal)
  have hi : (∫⁻ X, ∑ i, F i X ∂μ) ≤ ENNReal.ofReal (((W*n:ℕ):ℝ) * (C * W)) := by
    rw [lintegral_finsetSum _ (fun i _ ↦ hF i)]
    refine (Finset.sum_le_sum fun i _ ↦
      (probeOpenIntensity_profile_le hW hn i j z).trans (h i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg (W*n)),ENNReal.ofReal_natCast]
  have hc : (∫⁻ _X, ENNReal.ofReal W ∂μ) ≤ ENNReal.ofReal (W * (((W*n:ℕ):ℝ)*D)) := by
    unfold μ
    rw [lintegral_const,probeOpenIntensity_univ hW hn,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    exact mul_le_mul_right (mul_le_mul_right hd _) _
  rw [probeDerivativeSum_eq hW hn j]
  refine le_trans (b := ENNReal.ofReal Real.pi * ∫⁻ X, (∑ i, F i X) + ENNReal.ofReal W ∂μ)
    (mul_le_mul_right (lintegral_mono_ae ?_) _) ?_
  · filter_upwards [probeOpenIntensity_regular hW hn j z] with X hx
    exact probeRootMarks_le_cost hx j
  rw [lintegral_add_right _ measurable_const]
  refine (mul_le_mul_right (add_le_add hi hc) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

theorem poissonOpenDerivativeMean_of_ratio_decay (h : PoissonOpenRatioDecay) :
    PoissonOpenDerivativeMean := by
  intro δ hδ hδ'
  obtain ⟨C,hC,c,hc,N,hN⟩ := h δ hδ hδ'
  obtain ⟨D,hD,_,_,_,_,M,_,hM,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  refine ⟨Real.pi * (C * (2*(1+c⁻¹)) + D),by positivity,max M N,?_⟩
  intro W n hw hW hn hn' z hz
  have hz' : z ∈ bulk (δ/2) := by
    change ‖z‖ ^ 2 ≤ 1 - δ/2
    linarith [show ‖z‖ ^ 2 ≤ 1 - δ from hz]
  exact probeDerivativeSum_le hW (hW.trans hn) z (by positivity) hD
    (hM W n hW (by omega) z hz') fun i ↦
      lintegral_probeProfileCost_le hW i z hC hc (hN W n (by omega) hW hn hn' z hz i)

end NHBandPoisson

