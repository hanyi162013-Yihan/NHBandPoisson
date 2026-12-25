module

public import NHBandPoisson.SingleCutRectangleLimit
public import NHBandPoisson.PoissonUnfoldedOpenWindowMean

/-! Compare ring and path mean densities by averaging on a ball, and
recover a point value from a ball on which the density varies little. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem integral_eigenvalueCountIn_eq_density {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsFiniteMeasure μ] {S : Set ℂ} (hS : MeasurableSet S)
    {d : ℂ→ℝ≥0∞} (hD : Measurable d) (hDfin : ∀ z,d z≠∞)
    (hEq : expectedSpectrum μ S=((W*L:ℕ):ℝ≥0∞)*(∫⁻ z in S,d z)) :
    (∫ A,(eigenvalueCountIn A S:ℝ) ∂μ)=((W*L:ℕ):ℝ)*(∫ z in S,(d z).toReal) := by
  have h₀ (A : BandMatrix W L) : 0≤(eigenvalueCountIn A S:ℝ) := Nat.cast_nonneg _
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_eigenvalueCountIn_real μ hS) (ae_of_all _ h₀)
  rw [← expectedSpectrum_apply_eq_expected_count μ hS,hEq] at he
  have hReal := congrArg ENNReal.toReal he
  have hFinite : ∀ᵐ z : ℂ ∂(volume : Measure ℂ).restrict S,d z<∞ :=
    ae_of_all _ fun z ↦ (hDfin z).lt_top
  rw [ENNReal.toReal_ofReal (integral_nonneg h₀),ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ← integral_toReal hD.aemeasurable hFinite] at hReal
  exact hReal

/-- Mean of a real density over a planar ball. -/
noncomputable def densityBallMean (d : ℂ→ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  (∫ w in ball z r,d w)/(Real.pi*r^2)

private theorem volume_real_complex_ball (z : ℂ) {r : ℝ} (hr : 0≤r) :
    (volume : Measure ℂ).real (ball z r)=Real.pi*r^2 := by
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]

theorem densityBallMean_nonneg {d : ℂ→ℝ} (hd : ∀ w,0≤d w) (z : ℂ) (r : ℝ) :
    0≤densityBallMean d z r := by
  apply div_nonneg
  · exact integral_nonneg hd
  · positivity

theorem densityBallMean_le {d : ℂ→ℝ} (hd : Continuous d) (z : ℂ)
    {r C : ℝ} (hr : 0<r) (hC : ∀ w∈ball z r,d w≤C) :
    densityBallMean d z r≤C := by
  have hI : IntegrableOn d (ball z r) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hCI : IntegrableOn (fun _ : ℂ ↦ C) (ball z r) :=
    integrableOn_const measure_ball_lt_top.ne
  have hM : (∫ w in ball z r,d w)≤∫ w in ball z r,C :=
    integral_mono_ae hI hCI ((ae_restrict_mem measurableSet_ball).mono hC)
  rw [setIntegral_const,smul_eq_mul,volume_real_complex_ball z hr.le] at hM
  unfold densityBallMean
  exact (div_le_iff₀ (by positivity)).mpr (hM.trans_eq (mul_comm _ _))

theorem abs_densityBallMean_sub_le {d : ℂ→ℝ} (hd : Continuous d) (z : ℂ)
    {r C a : ℝ} (hr : 0<r) (hC : ∀ w∈ball z r,|d w-a|≤C) :
    |densityBallMean d z r-a|≤C := by
  have hI : IntegrableOn d (ball z r) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hAI : IntegrableOn (fun _ : ℂ ↦ a) (ball z r) := integrableOn_const measure_ball_lt_top.ne
  have hCI : IntegrableOn (fun _ : ℂ ↦ C) (ball z r) := integrableOn_const measure_ball_lt_top.ne
  have hBound : ‖∫ w in ball z r,d w-a‖≤∫ w in ball z r,C := by
    apply norm_integral_le_of_norm_le hCI
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=ball z r) measurableSet_ball] with w hw
    exact (Real.norm_eq_abs _).symm ▸ hC w hw
  let D := Real.pi*r^2
  have hArea : 0<D := by unfold D; positivity
  have hConst (a' : ℝ) : (∫ w in ball z r,a')=a'*D := by
    rw [setIntegral_const,smul_eq_mul,volume_real_complex_ball z hr.le,mul_comm]
  rw [Real.norm_eq_abs,integral_sub hI hAI,hConst,hConst] at hBound
  change |(∫ w in ball z r,d w)/D-a|≤C
  rw [div_sub' hArea.ne',abs_div,abs_of_pos hArea]
  exact (div_le_iff₀ hArea).mpr (by simpa only [mul_comm D a] using hBound)

theorem abs_ringOpenDensityBallMeans_sub_le {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (z : ℂ) {r : ℝ} (hr : 0<r) :
    |densityBallMean (fun w ↦ (finiteRingDensity W L w).toReal) z r-
      densityBallMean (fun w ↦ (finiteOpenDensity W L w).toReal) z r|≤
        ringOpenCountGap W L (ball z r)/(((W*L:ℕ):ℝ)*(Real.pi*r^2)) := by
  let F (A : BandMatrix W L) := (eigenvalueCountIn A (ball z r):ℝ)
  let Z := cutPeriodicWrap (W:=W) (ℓ:=L)
  let μ := matrixLaw W L
  let N : ℝ := ((W*L:ℕ):ℝ)
  let D := Real.pi*r^2
  have hN : 0<N := by dsimp only [N]; exact_mod_cast Nat.mul_pos hW hL
  have hD : 0<D := by unfold D; positivity
  have hMP : MeasurePreserving Z μ (openMatrixLaw W L) := measurePreserving_cutPeriodicWrap W L
  have hI : Integrable F μ := integrable_eigenvalueCountIn_real μ measurableSet_ball
  have hI' : Integrable F (openMatrixLaw W L) :=
    integrable_eigenvalueCountIn_real _ measurableSet_ball
  have hIZ : Integrable (fun A ↦ F (Z A)) μ := hMP.integrable_comp_of_integrable hI'
  have hO : (∫ A,F (Z A) ∂μ)=∫ A,F A ∂openMatrixLaw W L := by
    rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable]
    exact hMP.map_eq ▸ hI'.aestronglyMeasurable
  have hVR : (∫ A,F A ∂μ)=N*(∫ w in ball z r,(finiteRingDensity W L w).toReal) :=
    integral_eigenvalueCountIn_eq_density μ measurableSet_ball
      ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteRingDensity_ne_top hW hL)
      (expectedSpectrum_matrixLaw_apply hW hL measurableSet_ball)
  have hVO : (∫ A,F A ∂openMatrixLaw W L)=N*(∫ w in ball z r,(finiteOpenDensity W L w).toReal) :=
    integral_eigenvalueCountIn_eq_density _ measurableSet_ball
      ((measurable_gaussianSpectrumDensity _ _).const_mul _) (finiteOpenDensity_ne_top hW hL)
      (expectedSpectrum_openMatrixLaw_apply hW hL measurableSet_ball)
  have h := norm_integral_le_integral_norm (μ:=μ) (fun A ↦ F A-F (Z A))
  simp only [Real.norm_eq_abs] at h
  change |∫ A,F A-F (Z A) ∂μ|≤ringOpenCountGap W L (ball z r) at h
  rw [integral_sub hI hIZ,hO,hVR,hVO,← mul_sub,abs_mul,abs_of_pos hN] at h
  unfold densityBallMean
  change |(∫ w in ball z r,(finiteRingDensity W L w).toReal)/D-
    (∫ w in ball z r,(finiteOpenDensity W L w).toReal)/D|≤_
  rw [← sub_div,abs_div,abs_of_pos hD]
  change _≤ringOpenCountGap W L (ball z r)/(N*D)
  have hDen : ringOpenCountGap W L (ball z r)/(N*D)=
      (ringOpenCountGap W L (ball z r)/N)/D := by rw [div_div]
  rw [hDen]
  apply div_le_div_of_nonneg_right _ hD.le
  exact (le_div_iff₀ hN).mpr ((mul_comm _ _).trans_le h)

end NHBandPoisson
