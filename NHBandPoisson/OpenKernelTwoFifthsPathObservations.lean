module

public import NHBandPoisson.OpenKernelTwoFifthsBrownian
public import NHBandPoisson.OpenResolventEndpointColumn
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum

/-! The endpoint and the upper maximum of the row-deleted log-mass path
have Gaussian and folded Gaussian limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem sum_openKernelLogMassIncrements_eq_log_endpoint {W n : ℕ} (v : BandVector W (n + 1))
    (hv : ∀ j, 0 < blockMass v j) :
    (∑ i, openKernelLogMassIncrements v i) =
      Real.log (blockMass v (Fin.last n) / blockMass v 0) := by
  let F (j : Fin (n + 1)) := Real.log (blockMass v j)
  have h (i : Fin n) : openKernelLogMassIncrements v i = F i.succ - F i.castSucc :=
    Real.log_div (hv i.succ).ne' (hv i.castSucc).ne'
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Real.log_div (hv _).ne' (hv _).ne']
  have hLeft := Fin.sum_univ_succ F
  have hRight := Fin.sum_univ_castSucc F
  change (∑ i : Fin n, F i.succ) - (∑ i : Fin n, F i.castSucc) = F (Fin.last n) - F 0
  linarith only [hLeft, hRight]

theorem ae_openPinnedKernel_blockMass_pos (k n : ℕ) (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw (k + 1) (n + 1), ∀ b,
      0 < blockMass (fixedKernelPinnedVector (pathKernelAnchor k n)
        (pinnedKernelFreeCoordinates A z (pathKernelAnchor k n))) b := by
  filter_upwards [ae_openPinnedRowCandidate_coords_ne_zero (n := n)
    (by positivity : 0 < k + 1) z (0 : Fin (k + 1))] with A hA
  rw [fixedKernelPinnedVector_eq_pinnedRowCandidate]
  exact blockMass_pos_of_coords_ne_zero (by positivity) _ hA

def openPinnedKernelEndpointLogRatio (k n : ℕ) (z : ℂ) (A : BandMatrix (k + 2) (n + 2)) : ℝ :=
  let i := pathKernelAnchor (k + 1) (n + 1)
  let v := fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)
  Real.log (blockMass v (Fin.last (n + 1)) / blockMass v 0)

def scaledOpenPinnedKernelEndpoint (k n : ℕ) (z : ℂ) (A : BandMatrix (k + 2) (n + 2)) : ℝ :=
  Real.sqrt (((k + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * openPinnedKernelEndpointLogRatio k n z A

theorem openPinnedKernelLogMassPathLaw_map_eval_one (k n : ℕ) (z : ℂ) :
    (openPinnedKernelLogMassPathLaw k n z).map (fun f : C(unitInterval, ℝ) ↦ f 1) =
      ProbabilityMeasure.map (⟨openMatrixLaw (k + 2) (n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (k + 2) (n + 2))) (scaledOpenPinnedKernelEndpoint k n z) := by
  let W : ℝ := (k + 2 : ℕ)
  let M : ℝ := (n + 1 : ℕ)
  let U (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := Real.sqrt W * x i
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (1 / M)) ∘ WithLp.toLp 2
  let E (f : C(unitInterval, ℝ)) := f 1
  let i := pathKernelAnchor (k + 1) (n + 1)
  let v (A : BandMatrix (k + 2) (n + 2)) := fixedKernelPinnedVector i (pinnedKernelFreeCoordinates A z i)
  let Y (A : BandMatrix (k + 2) (n + 2)) := openKernelLogMassIncrements (v A)
  have hY : Measurable Y := measurable_openPinnedKernelIncrements (k + 1) (n + 1) z
  have hU : Measurable U := measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).const_mul _
  have hT : Measurable T :=
    (quadraticOpenInterpolatedPath n _).continuous.measurable.comp (MeasurableEquiv.toLp 2 _).measurable
  have hE : Measurable E := (continuous_eval_const (1 : unitInterval)).measurable
  have hWeight (j : Fin (n + 1)) : quadraticRingPrefixWeight (n + 1) (1 : ℝ) j = 1 := by
    have hj : ((j.val + 1 : ℕ) : ℝ) ≤ M := by unfold M; exact_mod_cast Nat.succ_le_of_lt j.isLt
    unfold quadraticRingPrefixWeight
    rw [mul_one]
    exact min_eq_left ((by push_cast at hj; linarith only [hj] : 1 ≤ M - (j.val : ℝ)).trans (le_max_right _ _))
  have hW : 0 ≤ W := by unfold W; positivity
  have hScale : Real.sqrt (1 / M) * Real.sqrt W = Real.sqrt (W / M) := by
    rw [mul_comm, ← Real.sqrt_mul hW, mul_one_div]
  apply ProbabilityMeasure.toMeasure_injective
  change (((((openMatrixLaw (k + 2) (n + 2)).map Y).map U).map T).map E) = _
  rw [Measure.map_map hE hT, Measure.map_map (hE.comp hT) hU, Measure.map_map ((hE.comp hT).comp hU) hY]
  apply Measure.map_congr
  filter_upwards [ae_openPinnedKernel_blockMass_pos (k + 1) (n + 1) z] with A hA
  have hV : ∀ b, 0 < blockMass (v A) b := hA
  change (T (U (Y A))) 1 = _
  unfold T
  rw [Function.comp_apply, quadraticOpenInterpolatedPath_apply]
  change Real.sqrt (1 / M) *
    (∑ j : Fin (n + 1), (Real.sqrt W * Y A j) * quadraticRingPrefixWeight (n + 1) (1 : ℝ) j) = _
  simp only [hWeight, mul_one, ← Finset.mul_sum, ← mul_assoc, hScale]
  unfold Y
  rw [sum_openKernelLogMassIncrements_eq_log_endpoint (v A) hV]
  rfl

theorem twoFifthsScaledPoissonSwitchGaussianLimitLaw :
    let a := Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate)
    poissonSwitchGaussianLimitLaw.map (fun t ↦ a * t) =
      (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  intro a
  apply ProbabilityMeasure.toMeasure_injective
  change (gaussianReal 0 poissonSwitchVarianceRate.toNNReal).map (fun t ↦ a * t) = _
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  change a ^ 2 * (poissonSwitchVarianceRate.toNNReal : ℝ) = ((5 / 2 : ℝ).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ poissonSwitchVarianceRate_pos.le, Real.coe_toNNReal _ (by norm_num)]
  unfold a
  rw [Real.sq_sqrt (div_nonneg (by norm_num) poissonSwitchVarianceRate_pos.le),
    div_mul_cancel₀ _ poissonSwitchVarianceRate_pos.ne']

section

variable (m w : ℕ → ℕ) (z : ℕ → ℂ)
variable (hPath : Tendsto (fun n ↦ openPinnedKernelLogMassPathLaw (w n) (m n) (z n))
    atTop (𝓝 (poissonSwitchBrownianPathLaw.map
      (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))))

include hPath

theorem tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let a := Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate)
  let E (f : C(unitInterval, ℝ)) := f 1
  have hE : Continuous E := continuous_eval_const 1
  have hS : Continuous (fun f : C(unitInterval, ℝ) ↦ a • f) := by fun_prop
  have h := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp
    hPath
  have he : (poissonSwitchBrownianPathLaw.map (fun f ↦ a • f)).map E =
      (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    rw [← twoFifthsScaledPoissonSwitchGaussianLimitLaw, ← poissonSwitchBrownianPathLaw_eval_one]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hA : Measurable (fun t : ℝ ↦ a * t) := by fun_prop
    change ((poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map (fun f ↦ a • f)).map E =
      ((poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map E).map (fun t ↦ a * t)
    rw [Measure.map_map hE.measurable hS.measurable, Measure.map_map hA hE.measurable]
    rfl
  rw [he] at h
  exact h.congr fun n ↦ openPinnedKernelLogMassPathLaw_map_eval_one (w n) (m n) (z n)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) := by
  let a := Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hS : Continuous (fun f : C(unitInterval, ℝ) ↦ a • f) := by fun_prop
  have hA : Continuous (fun x : ℝ ↦ a * x) := continuous_id.const_mul _
  have hU := continuous_unitIntervalSupremum
  have h := (ProbabilityMeasure.continuous_map hU).continuousAt.tendsto.comp
    hPath
  have he : (poissonSwitchBrownianPathLaw.map (fun f ↦ a • f)).map unitIntervalSupremum =
      ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) (fun t ↦ |t|) := by
    rw [← twoFifthsScaledPoissonSwitchGaussianLimitLaw]
    calc
      _ = (poissonSwitchBrownianPathLaw.map unitIntervalSupremum).map (fun x ↦ a * x) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_map hU.measurable hS.measurable, Measure.map_map hA.measurable hU.measurable]
        congr 1
        funext f
        exact (mul_csSup_range_of_nonneg ha (bddAbove_range_unitIntervalPath f)).symm
      _ = _ := by
        rw [poissonSwitchBrownianPathLaw_map_upperMaximum]
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_map hA.measurable continuous_abs.measurable,
          Measure.map_map continuous_abs.measurable hA.measurable]
        congr 1
        funext t
        change a * |t| = |a * t|
        rw [abs_mul, abs_of_nonneg ha]
  rw [he] at h
  exact h

end

section

variable (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
variable (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 = 2 / 5)
variable (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) *
  Real.sqrt (Real.log ((w n + 2 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ))) atTop (𝓝 0))

include hm hw hz hScale

theorem tendsto_openPinnedKernelEndpointLogRatio_twoFifths :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨openMatrixLaw (w n + 2) (m n + 2), inferInstance⟩ :
        ProbabilityMeasure (BandMatrix (w n + 2) (m n + 2))) (scaledOpenPinnedKernelEndpoint (w n) (m n) (z n)))
      atTop (𝓝 (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_openPinnedKernelEndpointLogRatio_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_twoFifths m w hm hw z hz hScale)

theorem tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths :
    Tendsto (fun n ↦ (openPinnedKernelLogMassPathLaw (w n) (m n) (z n)).map unitIntervalSupremum)
      atTop (𝓝 (ProbabilityMeasure.map (⟨gaussianReal 0 (5 / 2 : ℝ).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)
        (fun t ↦ |t|))) :=
  tendsto_openPinnedKernelLogMassUpperMaximum_twoFifths_of_path_limit m w z
    (tendsto_openPinnedKernelLogMassPathLaw_twoFifths m w hm hw z hz hScale)
end

end NHBandPoisson
