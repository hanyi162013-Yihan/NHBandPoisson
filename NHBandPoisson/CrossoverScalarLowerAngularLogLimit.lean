module

public import NHBandPoisson.CrossoverScalarLowerAngularLog
public import NHBandPoisson.CrossoverScalarQuarticShift
public import NHBandPoisson.CharacteristicFunctionL2Comparison

/-! At fixed winding the lower-order angular logarithm contributes
the deterministic quadratic constant on the regular scalar chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem tendsto_crossoverWindingQuadraticShift (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) (m : ℤ) :
    Tendsto (fun n ↦ (L n:ℝ)*(2*Real.pi*(m:ℝ)/(L n:ℝ))^2/3) atTop (𝓝 0) := by
  let d := 2*Real.pi*(m:ℝ)
  have h := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hL)).const_mul (d^2/3)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  change (d^2/3)*(L n:ℝ)⁻¹=(L n:ℝ)*(d/(L n:ℝ))^2/3
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverRegularAngularLog_fixedWinding
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    let e (n : ℕ) := (finRotate (L n)).symm
    let y (n : ℕ) (x : Fin (L n) → ℝ) (i : Fin (L n)) :=
      (Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i+
        2*Real.pi*(m:ℝ)/(L n:ℝ)
    let V := crossoverScalarInfiniteVariance q₀
    let Z := τ*((2/9)*V+(1/9)*(crossoverScalarARParameter q₀*V))
    Tendsto (fun n ↦ ∫ x : Fin (L n) → ℝ,
      (if ∀ i, |y n x i|≤1/4 then
        ‖(∑ i, Complex.log (crossoverRankOneAngularFactor (y n x (e n i)) (y n x i)))+(Z:ℂ)‖
       else 0) ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) atTop (𝓝 0) := by
  intro L w e y V Z
  let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
  let P := 24/δ^2
  let t (n : ℕ) := 2*Real.pi*(m:ℝ)/(L n:ℝ)
  let X (n : ℕ) := crossoverScalarQuadraticAverage (L:=L n) (w n) (2/9) (1/9) (W n)
  let A := τ+1
  let U (n : ℕ) (x : Fin (L n) → ℝ) := crossoverRegularAngularLogError (e n) (y n x)
  let Q (n : ℕ) := (L n:ℝ)*(t n)^2/3
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤P := by
    filter_upwards [hBulk] with n hB
    have hn : 0<L n := Nat.succ_pos _
    let w₀ := crossoverScalarARWeight (q n) (L n)
    have hb : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 hn (Nat.zero_le (L n))
    exact (sum_abs_crossoverPinnedScalarFilter_le hn w₀).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by unfold P; ring))
  have hAspect' : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n := by
    have hA : τ<A := lt_add_one _
    filter_upwards [hAspect.eventually_lt_const hA,hW.eventually_gt_atTop 0] with n hn hW₀
    exact (div_le_iff₀ hW₀).mp hn.le
  have hShift : ∀ᶠ n in atTop, |t n|≤1/Real.sqrt (W n) := by
    have h := (tendsto_crossoverScalarQuarticWindingShift hτ L W m hW hAspect).abs.eventually_lt_const
      (by norm_num : |(0:ℝ)|<1)
    filter_upwards [h,hW.eventually_gt_atTop 0] with n hn hW₀
    have hz : 0<Real.sqrt (W n) := Real.sqrt_pos.mpr hW₀
    apply (le_div_iff₀ hz).mpr
    change |Real.sqrt (W n)*t n|<1 at hn
    rw [abs_mul,abs_of_nonneg hz.le,mul_comm] at hn
    exact hn.le
  have hU : Tendsto (fun n ↦ ∫ x, U n x ∂μ n) atTop (𝓝 0) :=
    tendsto_crossoverRegularAngularLogError L W t w hW (by unfold A; positivity)
      (by unfold P; positivity) zero_le_one hAspect' hWts hShift
  have hQ : Tendsto Q atTop (𝓝 0) := tendsto_crossoverWindingQuadraticShift L hL m
  have hSq : Tendsto (fun n ↦ ∫ x, (X n x-Z)^2 ∂μ n) atTop (𝓝 0) :=
    tendsto_crossoverPinnedScalarQuadratic_mean_square hδ hδ₁ h₀ h₀' q W hq hBulk l hl hW hAspect (2/9) (1/9)
  have hLp (n : ℕ) : MemLp (fun x ↦ X n x-Z) 2 (μ n) := by
    let N := (L n:ℝ)/(W n)*((2/9)*crossoverScalarFilterVariance (L n) (w n)+
      (1/9)*crossoverScalarFilterAdjacentCovariance (L n) (w n))
    have hXm : Measurable (X n) := by
      unfold X crossoverScalarQuadraticAverage crossoverFilteredInnovation
      fun_prop
    have hN : Integrable (fun x ↦ (X n x-N)^2) (μ n) :=
      (integral_sq_crossoverScalarQuadraticAverage_le (L:=L n) (w n) (2/9) (1/9) (W n)).1
    have hm := (memLp_two_iff_integrable_sq (hXm.sub_const N).aestronglyMeasurable).mpr hN
    have he : (fun x ↦ X n x-Z) = (fun x ↦ X n x-N)+(fun _ ↦ N-Z) := by
      funext x
      change X n x-Z=X n x-N+(N-Z)
      ring
    rw [he]
    exact hm.add (memLp_const _)
  have hAbs : Tendsto (fun n ↦ ∫ x, |X n x-Z| ∂μ n) atTop (𝓝 0) := by
    have hUp := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at hUp
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ integral_abs_le_sqrt_integral_sq (hLp n)) hUp
  have hUpper := (hU.add hAbs).add hQ
  simp only [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ by split_ifs <;> positivity
  · filter_upwards [hW.eventually_gt_atTop 0] with n hW₀
    let E (x : Fin (L n) → ℝ) :=
      if ∀ i, |y n x i|≤1/4 then
        ‖(∑ i, Complex.log (crossoverRankOneAngularFactor (y n x (e n i)) (y n x i)))+(Z:ℂ)‖ else 0
    have hE₀ (x : Fin (L n) → ℝ) : 0≤E x := by unfold E; split_ifs <;> positivity
    have hUi : Integrable (U n) (μ n) :=
      (integrable_and_integral_crossoverRegularAngularLogError_le (e n) (Finset.range (L n)) (w n)
        (Real.sqrt (W n))⁻¹ (t n)).1
    have hAi : Integrable (fun x ↦ |X n x-Z|) (μ n) :=
      (Integrable.norm ((hLp n).integrable (by norm_num))).congr
        (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hDom (x : Fin (L n) → ℝ) : E x≤U n x+|X n x-Z|+Q n := by
      unfold E
      split_ifs with hChart
      · let A₀ := ∑ i, Complex.log (crossoverRankOneAngularFactor (y n x (e n i)) (y n x i))
        let B₀ := ∑ i, crossoverScalarActionQuadratic 0 (y n x (e n i)) (y n x i)
        have hQx : B₀=X n x+Q n := sum_crossoverScalarQuadratic_winding_scaled (w n) x hW₀ (t n)
          (sum_crossoverPinnedScalarInnovation_eq_zero (Nat.succ_pos (l n)) _ x)
        have hUx : U n x=‖A₀+(B₀:ℂ)‖ := by
          unfold U crossoverRegularAngularLogError
          rw [if_pos hChart]
          simp only [Finset.sum_add_distrib,← Complex.ofReal_sum,A₀,B₀]
        change ‖A₀+(Z:ℂ)‖ ≤ _
        rw [show A₀+(Z:ℂ)=(A₀+(B₀:ℂ))+(↑(Z-B₀):ℂ) by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [← hUx,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,hQx,add_sub_right_comm]
        have hQ₀ : 0≤Q n := by unfold Q; positivity
        exact (add_le_add_right ((abs_add_le (X n x-Z) (Q n)).trans_eq
          (by rw [abs_of_nonneg hQ₀])) (U n x)).trans_eq (by ring)
      · have hU₀ : 0≤U n x := by unfold U crossoverRegularAngularLogError; split_ifs <;> positivity
        have hQ₀ : 0≤Q n := by unfold Q; positivity
        positivity
    change (∫ x, E x ∂μ n) ≤ (∫ x, U n x ∂μ n)+(∫ x, |X n x-Z| ∂μ n)+Q n
    refine (integral_mono_of_nonneg (ae_of_all _ hE₀)
      ((hUi.add hAi).add (integrable_const (Q n))) (ae_of_all _ hDom)).trans_eq ?_
    change (∫ x, U n x+|X n x-Z|+Q n ∂μ n) =
      (∫ x, U n x ∂μ n)+(∫ x, |X n x-Z| ∂μ n)+Q n
    have hSum : (∫ x, U n x+|X n x-Z|+Q n ∂μ n) =
        (∫ x, U n x+|X n x-Z| ∂μ n)+(∫ _ : Fin (L n) → ℝ, Q n ∂μ n) :=
      integral_add (hUi.add hAi) (integrable_const _)
    rw [hSum,integral_add hUi hAi,integral_const,probReal_univ,one_smul]

end NHBandPoisson
