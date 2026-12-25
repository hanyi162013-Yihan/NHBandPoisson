module

public import NHBandPoisson.CrossoverScalarFilteredCovarianceLimit

/-! The centered scalar quartic average converges in mean
square to its stationary fourth moment times the aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverPinnedScalarQuarticAverage (q W : ℝ) {L : ℕ} (x : Fin L → ℝ) : ℝ :=
  let e := (finRotate L).symm
  let w := crossoverPinnedScalarFilter L (crossoverScalarARWeight q L)
  let X := crossoverFilteredInnovation e (Finset.range L) w x
  (∑ i, crossoverScalarActionQuartic q (X (e i)) (X i))/W

def crossoverScalarQuarticLimitConstant (q : ℝ) : ℝ :=
  crossoverScalarQuarticGaussianMean q (crossoverScalarInfiniteVariance q)
    (crossoverScalarARParameter q*crossoverScalarInfiniteVariance q)

set_option maxHeartbeats 2200000 in
theorem tendsto_crossoverPinnedScalarQuartic_mean_square
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ∫ x : Fin (l n+1) → ℝ,
      (crossoverPinnedScalarQuarticAverage (q n) (W n) x-τ*crossoverScalarQuarticLimitConstant q₀)^2
        ∂Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  let L (n : ℕ) := l n+1
  let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
  let e (n : ℕ) := (finRotate (L n)).symm
  let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
  let v (n : ℕ) := crossoverScalarFilterVariance (L n) (w n)
  let c (n : ℕ) := crossoverScalarFilterAdjacentCovariance (L n) (w n)
  let M (n : ℕ) := crossoverScalarQuarticGaussianMean (q n) (v n) (c n)
  let Z (n : ℕ) := ((L n:ℝ)/W n)*M n
  let Z₀ := τ*crossoverScalarQuarticLimitConstant q₀
  let X (n : ℕ) (x : Fin (L n) → ℝ) := crossoverPinnedScalarQuarticAverage (q n) (W n) x
  let B := crossoverCyclicMonomialVarianceBound 4*(24/δ^2)^8
  obtain ⟨hv,hc⟩ := tendsto_crossoverScalarAR_pinned_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl
  have hM : Tendsto M atTop (𝓝 (crossoverScalarQuarticLimitConstant q₀)) :=
    continuous_crossoverScalarQuarticGaussianMean.continuousAt.tendsto.comp (hq.prodMk_nhds (hv.prodMk_nhds hc))
  have hZ : Tendsto Z atTop (𝓝 Z₀) := hAspect.mul hM
  have hRatio := hAspect.mul (tendsto_inv_atTop_zero.comp hW)
  have hRate : Tendsto (fun n ↦ (L n:ℝ)/W n^2) atTop (𝓝 0) := by
    rw [mul_zero] at hRatio
    apply hRatio.congr
    intro n
    change ((L n : ℝ)/W n)*(W n)⁻¹ = (L n : ℝ)/W n^2
    simp only [div_eq_mul_inv,inv_pow,mul_assoc]
    ring
  have hDiff := ((hZ.sub_const Z₀).pow 2)
  rw [sub_self,zero_pow (by decide : (2:ℕ)≠0)] at hDiff
  have hUpper := (((hRate.mul_const B).add hDiff).const_mul 2)
  simp only [zero_mul,zero_add,mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hBulk' hW'
    let G (x : Fin (L n) → ℝ) := X n x-Z n
    have hMean (i : Fin (L n)) : crossoverScalarQuarticReferenceMean (e n) (Finset.range (L n))
        (w n) (q n) i=M n := crossoverScalarQuarticReferenceMean_formula _ _ _
    have hG (x : Fin (L n) → ℝ) : G x =
        (∑ i, (crossoverScalarActionQuartic (q n)
          (crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x (e n i))
          (crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i) - M n))/W n := by
      unfold G X Z crossoverPinnedScalarQuarticAverage
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
      change _ - (L n:ℝ)/W n*M n = _ - (L n:ℝ)*M n/W n
      ring
    have hI : Integrable (fun x : Fin (L n) → ℝ ↦ (G x)^2) (μ n) := by
      have h := integrable_sq_crossoverScalarQuarticGaussianSum (e n) (Finset.range (L n)) (w n)
        Finset.univ (q n)
      dsimp only at h
      simp_rw [hMean] at h
      simp_rw [hG,div_pow,div_eq_mul_inv]
      exact h.mul_const _
    have hBound : (∫ x, (G x)^2 ∂μ n)≤(L n:ℝ)/W n^2*B := by
      let w₀ := crossoverScalarARWeight (q n) (L n)
      have hPin (x : Fin (L n) → ℝ) (i : Fin (L n)) :
          crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x i-
            (∑ j, crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x j)/(L n:ℝ) =
          crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i :=
        (crossoverFilteredInnovation_pinned_eq w₀ x i).symm
      have h := integral_sq_crossoverPinnedScalarARQuarticAverage_le hBulk'.1 hδ hδ₁ hBulk'.2
        (Nat.succ_pos (l n)) hW'
      change (∫ x : Fin (L n) → ℝ, ((∑ i, (crossoverScalarActionQuartic (q n)
          (crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x (e n i)-
            (∑ j, crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x j)/(L n:ℝ))
          (crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x i-
            (∑ j, crossoverFilteredInnovation (e n) (Finset.range (L n)) w₀ x j)/(L n:ℝ))-
          crossoverScalarQuarticReferenceMean (e n) (Finset.range (L n)) (w n) (q n) i))/W n)^2 ∂μ n)
        ≤ (L n:ℝ)/W n^2*crossoverCyclicMonomialVarianceBound 4*(24/δ^2)^8 at h
      simp_rw [hPin,hMean,← hG] at h
      simpa only [B,mul_assoc] using h
    let D := Z n-Z₀
    let F (x : Fin (L n) → ℝ) := 2*((G x)^2+D^2)
    have hDom (x : Fin (L n) → ℝ) : (X n x-Z₀)^2≤F x := by
      unfold F G D
      nlinarith only [sq_nonneg (X n x-Z n-(Z n-Z₀))]
    have hFI : Integrable F (μ n) := (hI.add (integrable_const _)).const_mul _
    have hMeas : Measurable (X n) := by
      unfold X crossoverPinnedScalarQuarticAverage crossoverScalarActionQuartic crossoverFilteredInnovation
      fun_prop
    have hXI : Integrable (fun x ↦ (X n x-Z₀)^2) (μ n) :=
      hFI.mono' ((hMeas.sub_const _).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom x)
    change (∫ x, (X n x-Z₀)^2 ∂μ n) ≤ 2*((L n:ℝ)/W n^2*B+D^2)
    refine (integral_mono hXI hFI hDom).trans ?_
    unfold F
    have hSum : (∫ x, (G x)^2+D^2 ∂μ n)=(∫ x, (G x)^2 ∂μ n)+(∫ _ : Fin (L n) → ℝ, D^2 ∂μ n) :=
      integral_add hI (integrable_const _)
    rw [integral_const_mul,hSum,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add hBound le_rfl) (by norm_num)

end NHBandPoisson
