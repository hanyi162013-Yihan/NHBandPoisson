module

public import NHBandPoisson.QuadraticRingPathGaussianTail
public import NHBandPoisson.NonnegativeTailMomentConvergence

/-! Gaussian tails bound every fixed linear exponential moment
uniformly in the width and length of the quadratic ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem exists_integral_exp_mul_norm_quadraticRingInterpolatedPathLaw_le
    {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ {ℓ : ℕ}, 0 < ℓ →
      let μ := (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ))
      Integrable (fun f ↦ Real.exp (c*‖f‖)) μ ∧
        (∫ f, Real.exp (c*‖f‖) ∂μ) ≤ K := by
  let d := δ/288
  let X (t : ℝ) := Real.log t/c
  have hd : 0 < d := by dsimp [d]; positivity
  have hX : Tendsto X atTop atTop := by
    simpa only [X,div_eq_mul_inv,mul_comm] using Real.tendsto_log_atTop.const_mul_atTop (inv_pos.mpr hc)
  have hTail : ∀ᶠ t : ℝ in atTop, ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
      ∀ {ℓ : ℕ}, 0 < ℓ →
      (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
        {f | t < Real.exp (c*‖f‖)} ≤ 12/t^2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      hX.eventually (eventually_measureReal_quadraticRingInterpolatedPath_norm_gt_le_exp hδ hδ'),
      hX.eventually (eventually_ge_atTop (2*c/d))] with t ht htTail hRate
    intro q W hq hBulk hW ℓ hℓ
    have hX₀ : 0 ≤ X t := (by positivity : 0 ≤ 2*c/d).trans hRate
    have hD : 2*c ≤ d*X t := by
      simpa only [mul_comm d (X t)] using (div_le_iff₀ hd).mp hRate
    have hLog : c*X t = Real.log t := by dsimp [X]; field_simp [hc.ne']
    have hRate' : -d*(X t)^2 ≤ -(2*Real.log t) := by
      nlinarith only [mul_le_mul_of_nonneg_right hD hX₀,hLog]
    have hE : Real.exp (-d*(X t)^2) ≤ 1/t^2 := by
      refine (Real.exp_le_exp.mpr hRate').trans_eq ?_
      rw [Real.exp_neg,← one_div,
        show (2:ℝ)*Real.log t = (2:ℕ)*Real.log t by norm_cast,
        Real.exp_nat_mul,Real.exp_log ht]
    let μ := (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ))
    have hSub : {f : C(unitInterval, ℝ) | t < Real.exp (c*‖f‖)} ⊆ {f | X t < ‖f‖} := by
      intro f hf
      apply (lt_of_mul_lt_mul_left · hc.le)
      rw [hLog,← Real.exp_lt_exp,Real.exp_log ht]
      exact hf
    calc
      _ ≤ μ.real {f | X t < ‖f‖} := measureReal_mono hSub
      _ ≤ 12*Real.exp (-d*(X t)^2) := htTail hq hBulk hW hℓ
      _ ≤ 12*(1/t^2) := mul_le_mul_of_nonneg_left hE (by norm_num)
      _ = _ := by ring
  obtain ⟨T,hT⟩ := eventually_atTop.mp hTail
  let B := max 1 T
  let A := max 12 (B^2)
  let G := inverseSquareTailMajorant A
  have hGI : IntegrableOn G (Ioi 0) := integrableOn_inverseSquareTailMajorant A
  let M := ∫ t in Ioi (0:ℝ), G t
  refine ⟨1+|M|,by positivity,?_⟩
  intro q W hq hBulk hW ℓ hℓ μ
  let Y (f : C(unitInterval, ℝ)) := Real.exp (c*‖f‖)
  have hY : Measurable Y := (show Continuous Y by unfold Y; fun_prop).measurable
  have hY₀ : 0 ≤ᵐ[μ] Y := ae_of_all _ fun _ ↦ Real.exp_nonneg _
  have hBound (t : ℝ) (ht : 0 < t) : μ.real {f | t < Y f} ≤ G t := by
    by_cases ht₁ : t ≤ 1
    · rw [show G t = 1 by simp [G,inverseSquareTailMajorant,ht₁]]
      exact measureReal_le_one
    · rw [show G t = A/t^2 by simp [G,inverseSquareTailMajorant,ht₁]]
      by_cases htB : t ≤ B
      · refine measureReal_le_one.trans ((le_div_iff₀ (sq_pos_of_pos ht)).mpr ?_)
        rw [one_mul]
        exact (pow_le_pow_left₀ ht.le htB 2).trans (le_max_right _ _)
      · exact (hT t ((le_max_right 1 T).trans (le_of_not_ge htB)) hq hBulk hW hℓ).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
  have hI := integrable_of_nonnegative_tail_le μ hY.aemeasurable hY₀ hGI hBound
  refine ⟨hI,?_⟩
  change (∫ f, Y f ∂μ) ≤ 1+|M|
  rw [hI.integral_eq_integral_meas_lt hY₀]
  let S (t : ℝ) := μ.real {f | t < Y f}
  have hS : Measurable S := by
    have hAnti : Antitone (fun t : ℝ ↦ μ {f | t < Y f}) :=
      fun _ _ h ↦ measure_mono (fun _ ht ↦ h.trans_lt ht)
    exact hAnti.measurable.ennreal_toReal
  have hDom : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖S t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hBound t ht
  have hSI : IntegrableOn S (Ioi 0) := hGI.mono' hS.aestronglyMeasurable hDom
  have hLe : (∫ t in Ioi (0:ℝ), S t) ≤ M := by
    refine integral_mono_ae hSI hGI (hDom.mono fun t ht ↦ ?_)
    rwa [Real.norm_of_nonneg measureReal_nonneg] at ht
  linarith [le_abs_self M]

end NHBandPoisson
