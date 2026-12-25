module

public import NHBandPoisson.OpenKernelTwoFifthsEndpointSecondMoment
public import NHBandPoisson.OpenKernelTwoFifthsPathObservations

/-! The second moment theorem for the actual endpoint block-mass ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem integral_scaledOpenPinnedKernelEndpoint_readout (k n : ℕ) (z : ℂ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ A, g (scaledOpenPinnedKernelEndpoint k n z A) ∂openMatrixLaw (k + 2) (n + 2)) =
      ∫ x, g (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j, x j)
        ∂(scaledOpenPinnedKernelIncrementLaw k n z : Measure (Fin (n + 1) → ℝ)) := by
  let Y := Fin (n + 1) → ℝ
  let P := scaledOpenPinnedKernelIncrementLaw k n z
  let μ := openMatrixLaw (k + 2) (n + 2)
  let M : ℝ := (n + 1 : ℕ)
  let T : Y → C(unitInterval, ℝ) := quadraticOpenInterpolatedPath n (Real.sqrt (1 / M)) ∘ WithLp.toLp 2
  let E (f : C(unitInterval, ℝ)) := f 1
  let F := scaledOpenPinnedKernelEndpoint k n z
  have hT : Measurable T :=
    (quadraticOpenInterpolatedPath n _).continuous.measurable.comp (MeasurableEquiv.toLp 2 _).measurable
  have hE : Measurable E := (continuous_eval_const (1 : unitInterval)).measurable
  have hF : Measurable F := by
    let i := pathKernelAnchor (k + 1) (n + 1)
    have hV : Measurable (fun A ↦ fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)) :=
      (measurable_fixedKernelPinnedVector i).comp (measurable_pinnedKernelFreeCoordinates z i)
    unfold F scaledOpenPinnedKernelEndpoint openPinnedKernelEndpointLogRatio
    exact (Real.measurable_log.comp
      (((continuous_blockMass (Fin.last (n + 1))).measurable.comp hV).div
        ((continuous_blockMass 0).measurable.comp hV))).const_mul _
  have hMap : ((P : Measure Y).map T).map E = μ.map F :=
    congrArg (fun P' : ProbabilityMeasure ℝ ↦ (P' : Measure ℝ)) (openPinnedKernelLogMassPathLaw_map_eval_one k n z)
  have hWeight (j : Fin (n + 1)) : quadraticRingPrefixWeight (n + 1) (1 : ℝ) j = 1 := by
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ M := by unfold M; exact_mod_cast Nat.succ_le_of_lt j.isLt
    have h : 1 ≤ M - j.val := by push_cast at hj; linarith only [hj]
    unfold quadraticRingPrefixWeight
    rw [mul_one]
    exact min_eq_left (h.trans (le_max_right _ _))
  calc
    _ = ∫ u, g u ∂μ.map F := (integral_map hF.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ u, g u ∂(P : Measure Y).map (E ∘ T) := by rw [← hMap, Measure.map_map hE hT]
    _ = ∫ x, g (E (T x)) ∂(P : Measure Y) := integral_map (hE.comp hT).aemeasurable hg.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ congrArg g ?_
      change quadraticOpenInterpolatedPath n (Real.sqrt (1 / M)) (WithLp.toLp 2 x) (1 : unitInterval) =
        Real.sqrt (1 / M) * ∑ j, x j
      rw [quadraticOpenInterpolatedPath_apply]
      change Real.sqrt (1 / M) * (∑ j, x j * quadraticRingPrefixWeight (n + 1) (1 : ℝ) j) = _
      simp only [hWeight, mul_one]

theorem integral_scaledOpenPinnedKernelEndpoint_sq_eq (k n : ℕ) (z : ℂ) :
    (∫ A, (scaledOpenPinnedKernelEndpoint k n z A) ^ 2 ∂openMatrixLaw (k + 2) (n + 2)) =
      ∫ x, openPathScaledEndpointSquare x
        ∂(scaledOpenPinnedKernelIncrementLaw k n z : Measure (Fin (n + 1) → ℝ)) := by
  let M : ℝ := (n + 1 : ℕ)
  have hMp : 0 < M := by unfold M; positivity
  have h := integral_scaledOpenPinnedKernelEndpoint_readout k n z
    (g := fun u ↦ u ^ 2) (by fun_prop)
  refine h.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  change (Real.sqrt (1 / M) * ∑ j, x j) ^ 2 = (∑ j, x j) ^ 2 / M
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 / M), one_div, div_eq_inv_mul]

theorem tendsto_integral_actualOpenKernelEndpointLogRatio_sq_twoFifths
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ A, (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n) A) ^ 2
      ∂openMatrixLaw (w n + 2) (m n + 2)) atTop (𝓝 (5 / 2)) :=
  (tendsto_integral_scaledOpenPinnedKernelEndpointSquare_twoFifths m w hm hw z hz hScale).congr
    (fun n ↦ (integral_scaledOpenPinnedKernelEndpoint_sq_eq (w n) (m n) (z n)).symm)

end NHBandPoisson
