module

public import NHBandPoisson.HolomorphicFractionalDiskMean
public import NHBandPoisson.OpenPencilPositiveLog
public import NHBandPoisson.BandPencilPoles

/-! An area integral of fractional resolvent moments bounds each
entry throughout a disk free of eigenvalues. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Real
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L : ℕ}

def openResolventArea (p : ℝ) (U : Set ℂ) (A : BandMatrix W L) : ℝ≥0∞ :=
  ∫⁻ z in U,squareMassPower p (shiftedBandMatrix A z)⁻¹

theorem measurable_shiftedBandMatrix_inverse_joint :
    Measurable (fun x : BandMatrix W L × ℂ ↦ (shiftedBandMatrix x.1 x.2)⁻¹) := by
  have hShift : Continuous (fun x : BandMatrix W L × ℂ ↦ shiftedBandMatrix x.1 x.2) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  exact measurable_complexMatrixInverse.comp hShift.measurable

theorem measurable_shiftedBandMatrix_inverse_squareMassPower_joint (p : ℝ) :
    Measurable (Function.uncurry (fun (A : BandMatrix W L) (z : ℂ) ↦
      squareMassPower p (shiftedBandMatrix A z)⁻¹)) :=
  (measurable_squareMassPower p).comp measurable_shiftedBandMatrix_inverse_joint

theorem measurable_openResolventArea (p : ℝ) (U : Set ℂ) :
    Measurable (openResolventArea (W:=W) (L:=L) p U) :=
  (measurable_shiftedBandMatrix_inverse_squareMassPower_joint p).lintegral_prod_right

theorem analyticAt_shiftedBandMatrix_inv_apply (A : BandMatrix W L) (i j : Site W L)
    {z : ℂ} (hz : (shiftedBandMatrix A z).det≠0) :
    AnalyticAt ℂ (fun w ↦ ((shiftedBandMatrix A w)⁻¹) i j) z := by
  classical
  let b : BandVector W L := Pi.single i 1
  have hA := analyticAt_rowResolventQuotient_of_eval_ne_zero A j b
    (show (shiftedDetPolynomial A).eval z≠0 by rwa [eval_shiftedDetPolynomial])
  apply hA.congr
  filter_upwards [eventually_shiftedDet_ne_zero_at hz] with w hw
  rw [rowResolventQuotient_eq_resolventColumn A j b w hw]
  simp [b,Matrix.vecMul,dotProduct,Pi.single_apply]

theorem ofReal_rpow_norm_entry_le_squareMassPower {p : ℝ} (hp : 0≤p)
    (A : BandMatrix W L) (i j : Site W L) :
    ENNReal.ofReal (‖A i j‖^(2*p))≤squareMassPower p A := by
  have h : ‖A i j‖^2≤matrixSquareMass A := by
    unfold matrixSquareMass
    exact (Finset.single_le_sum (f:=fun k ↦ ‖A k j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun k ↦ ∑ a : Site W L,‖A a k‖^2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  unfold squareMassPower
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_mul (norm_nonneg _) (2:ℝ) p,Real.rpow_two]
  exact Real.rpow_le_rpow (sq_nonneg _) h hp

theorem resolventEntryNorm_le_of_openResolventArea
    {p : ℝ} (hp : 0<p) (A : BandMatrix W L) {c : ℂ} {r T : ℝ} (hr : 0<r) (hT : 0≤T)
    (hZero : ∀ z∈closedBall c r,¬A.charpoly.IsRoot z)
    {U : Set ℂ} (hSub : ball c r⊆U)
    (hArea : openResolventArea p U A≤ENNReal.ofReal ((3*π*r^2/8)*T^(2*p)))
    (i j : Site W L) :
    ‖((shiftedBandMatrix A c)⁻¹) i j‖≤T := by
  let f (z : ℂ) := ((shiftedBandMatrix A z)⁻¹) i j
  have hm : Measurable f :=
    (measurable_shiftedBandMatrix_inverse_joint.comp (measurable_const.prodMk measurable_id)).eval_matrix
  have hA : AnalyticOnNhd ℂ f (closedBall c r) := by
    intro z hz
    apply analyticAt_shiftedBandMatrix_inv_apply
    exact mt (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A z).mp (hZero z hz) |>
      fun h ↦ by rwa [eval_shiftedDetPolynomial] at h
  have hMean := ofReal_rpow_mul_le_lintegral_ball hm hr (by positivity : 0<2*p) hA
  have hBound : ENNReal.ofReal ((3*π*r^2/8)*‖f c‖^(2*p))≤
      ENNReal.ofReal ((3*π*r^2/8)*T^(2*p)) := hMean.trans (by
    refine (lintegral_mono (μ:=volume.restrict (ball c r)) (fun z ↦
      ofReal_rpow_norm_entry_le_squareMassPower hp.le (shiftedBandMatrix A z)⁻¹ i j)).trans ?_
    exact (lintegral_mono_set hSub).trans hArea)
  have h₀ : 0<3*π*r^2/8 := by positivity
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBound
  rw [mul_le_mul_iff_right₀ h₀] at h
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hT (by positivity)).mp h

theorem lintegral_openResolventArea_le {δ p C : ℝ} {U : Set ℂ}
    (hU : U⊆bulk δ) (hUm : MeasurableSet U)
    (hC : ∀ z∈bulk δ,
      (∫⁻ A : BandMatrix W L,squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W L)≤
        ENNReal.ofReal (C*((W*L:ℕ):ℝ)^17)) :
    (∫⁻ A : BandMatrix W L,openResolventArea p U A ∂openMatrixLaw W L)≤
      ENNReal.ofReal (C*((W*L:ℕ):ℝ)^17)*volume U := by
  unfold openResolventArea
  rw [lintegral_lintegral_swap (measurable_shiftedBandMatrix_inverse_squareMassPower_joint p).aemeasurable]
  calc
    _≤∫⁻ _z in U,ENNReal.ofReal (C*((W*L:ℕ):ℝ)^17) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hUm] with z hz
      exact hC z (hU hz)
    _=_ := by rw [lintegral_const,Measure.restrict_apply_univ]

theorem openResolventArea_bad_le {δ p C : ℝ} {U : Set ℂ} (hU : U⊆bulk δ)
    (hUm : MeasurableSet U) (t : ℝ≥0∞)
    (hC : ∀ z∈bulk δ,
      (∫⁻ A : BandMatrix W L,squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W L)≤
        ENNReal.ofReal (C*((W*L:ℕ):ℝ)^17)) :
    t*openMatrixLaw W L {A | t<openResolventArea p U A}≤
      ENNReal.ofReal (C*((W*L:ℕ):ℝ)^17)*volume U := by
  have hSub : {A : BandMatrix W L | t<openResolventArea p U A}⊆
      {A : BandMatrix W L | t≤openResolventArea p U A} := by
    intro A h
    change t<openResolventArea p U A at h
    exact le_of_lt h
  refine le_trans (b:=t*openMatrixLaw W L {A | t≤openResolventArea p U A}) ?_ ?_
  · gcongr
  · exact (mul_meas_ge_le_lintegral (measurable_openResolventArea p U) t).trans
      (lintegral_openResolventArea_le hU hUm hC)

end NHBandPoisson
