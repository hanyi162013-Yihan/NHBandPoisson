module

public import NHBandPoisson.MeromorphicDivisorRemainder
public import NHBandPoisson.HolomorphicLogDerivativeMass

/-! Control the integral of the logarithmic derivative by the absolute
logarithm of the meromorphic function and its divisor mass. -/

@[expose] public section

open Filter MeasureTheory Metric Set MeromorphicOn
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1900000 in
theorem lintegral_logDeriv_le_log_and_divisorMass {f : ℂ → ℂ} (hM : Meromorphic f)
    (hN : ∃ w, meromorphicOrderAt f w≠⊤) (c : ℂ) {r R : ℝ} (hr : 0<r) (hR : r<R) :
    let U := closedBall c R
    let D := divisor f U
    let s := (D.finiteSupport (isCompact_closedBall c R)).toFinset
    let m := ∑ u ∈ s, |(D u:ℝ)|
    let a := (R-r)/2
    (∫⁻ w in ball c r, ENNReal.ofReal ‖logDeriv f w‖) ≤
      ENNReal.ofReal ((Real.pi*r^2)/(9*Real.pi*a^3/64))*
        ((∫⁻ w in ball c R, ENNReal.ofReal |Real.log ‖f w‖|)+ENNReal.ofReal (8*Real.pi*R^2*m))+
      ENNReal.ofReal (4*Real.pi*R*m) := by
  classical
  intro U D s m a
  have hR₀ : 0<R := hr.trans hR
  obtain ⟨g,hg,hg₀,hEq,hDer⟩ := exists_holomorphic_divisor_remainder hM hN c hR₀
  let H (u w : ℂ) := ENNReal.ofReal |Real.log (‖w-u‖/(2*R))|
  let J (u w : ℂ) := ENNReal.ofReal (‖w-u‖⁻¹)
  let b (u : ℂ) := ENNReal.ofReal |(D u:ℝ)|
  have hH (u : ℂ) : Measurable (H u) := by
    have hL : Measurable (fun w ↦ Real.log (‖w-u‖/(2*R))) :=
      Real.measurable_log.comp (((continuous_id.sub continuous_const).norm).measurable.div_const _)
    simpa only [H,Real.norm_eq_abs] using hL.norm.ennreal_ofReal
  have hJ (u : ℂ) : Measurable (J u) :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).ennreal_ofReal
  have hInside (u : ℂ) (hu : u∈s) : u∈U := D.supportWithinDomain
    ((D.finiteSupport (isCompact_closedBall c R)).mem_toFinset.mp hu)
  have hSum {G : ℂ → ℂ → ℝ≥0∞} (hG : ∀ u, Measurable (G u)) (μ : Measure ℂ)
      {B : ℝ} (hB : 0≤B)
      (hle : ∀ u∈s, (∫⁻ w, G u w ∂μ)≤ENNReal.ofReal B) :
      (∫⁻ w, ∑ u ∈ s, b u*G u w ∂μ)≤ENNReal.ofReal (B*m) := by
    let T (u : ℂ) (w : ℂ) := b u*G u w
    have hT (u : ℂ) : Measurable (T u) := measurable_const.mul (hG u)
    change (∫⁻ w, ∑ u ∈ s, T u w ∂μ)≤_
    rw [lintegral_finsetSum _ (fun u _ ↦ hT u)]
    have hMul (u : ℂ) (hu : u∈s) :
        (∫⁻ w, b u*G u w ∂μ)≤b u*ENNReal.ofReal B := by
      rw [lintegral_const_mul _ (hG u)]
      exact mul_le_mul_of_nonneg_left (hle u hu) zero_le
    calc
      _ ≤ ∑ u ∈ s, b u*ENNReal.ofReal B := Finset.sum_le_sum hMul
      _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [m]
        exact mul_comm _ _
  have hLog : (∫⁻ w in ball c R, ENNReal.ofReal |Real.log ‖g w‖|) ≤
      (∫⁻ w in ball c R, ENNReal.ofReal |Real.log ‖f w‖|)+ENNReal.ofReal (8*Real.pi*R^2*m) := by
    have hPoint : ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball c R),
        ENNReal.ofReal |Real.log ‖g w‖| ≤
          ENNReal.ofReal |Real.log ‖f w‖|+∑ u ∈ s, b u*H u w := by
      filter_upwards [ae_restrict_of_eventually_codiscreteWithin_compact (isCompact_closedBall c R)
        ball_subset_closedBall measurableSet_ball hEq] with w hw
      have he : Real.log ‖g w‖=Real.log ‖f w‖-∑ u ∈ s, (D u:ℝ)*Real.log (‖w-u‖/(2*R)) := by
        linarith only [hw]
      rw [he]
      have hA : |Real.log ‖f w‖-∑ u ∈ s, (D u:ℝ)*Real.log (‖w-u‖/(2*R))|≤
          |Real.log ‖f w‖|+∑ u ∈ s, |(D u:ℝ)| *|Real.log (‖w-u‖/(2*R))| := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        simpa only [Real.norm_eq_abs,abs_mul] using
          norm_sum_le s (fun u ↦ (D u:ℝ)*Real.log (‖w-u‖/(2*R)))
      refine (ENNReal.ofReal_le_ofReal hA).trans_eq ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
      rfl
    refine (lintegral_mono_ae hPoint).trans ?_
    have hMeas : Measurable (fun w ↦ ∑ u ∈ s, b u*H u w) :=
      Finset.measurable_fun_sum s (fun u _ ↦ measurable_const.mul (hH u))
    rw [lintegral_add_right _ hMeas]
    exact add_le_add le_rfl (hSum hH _ (by positivity) fun u hu ↦ lintegral_normalizedLog_dist_le hR₀ (hInside u hu))
  have hDlog : (∫⁻ w in ball c r, ENNReal.ofReal ‖logDeriv f w‖)≤
      (∫⁻ w in ball c r, ENNReal.ofReal ‖logDeriv g w‖)+ENNReal.ofReal (4*Real.pi*R*m) := by
    have hPoint : ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball c r),
        ENNReal.ofReal ‖logDeriv f w‖≤ENNReal.ofReal ‖logDeriv g w‖+∑ u ∈ s, b u*J u w := by
      filter_upwards [ae_restrict_of_eventually_codiscreteWithin_compact (isCompact_closedBall c R)
        ((ball_subset_ball hR.le).trans ball_subset_closedBall) measurableSet_ball hDer] with w hw
      rw [hw]
      have hB : ‖logDeriv g w+∑ u ∈ s, (D u:ℂ)*(w-u)⁻¹‖≤
          ‖logDeriv g w‖+∑ u ∈ s, |(D u:ℝ)| *‖w-u‖⁻¹ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans_eq ?_
        apply Finset.sum_congr rfl
        intro u _
        rw [norm_mul,norm_inv,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
      rfl
    refine (lintegral_mono_ae hPoint).trans ?_
    have hMeas : Measurable (fun w ↦ ∑ u ∈ s, b u*J u w) :=
      Finset.measurable_fun_sum s (fun u _ ↦ measurable_const.mul (hJ u))
    rw [lintegral_add_right _ hMeas]
    exact add_le_add le_rfl (hSum hJ _ (by positivity)
      fun u hu ↦ lintegral_inv_dist_le_of_mem_closedBall hR₀ hR.le (hInside u hu))
  have hG := lintegral_logDeriv_le_of_zeroFree_ball hr hR (hg.mono ball_subset_closedBall)
    (fun w hw ↦ hg₀ w (ball_subset_closedBall hw))
  simp only [logDeriv,Pi.div_apply,norm_div] at hDlog ⊢
  exact hDlog.trans (add_le_add (hG.trans (mul_le_mul_of_nonneg_left hLog zero_le)) le_rfl)

end NHBandPoisson
