module

public import NHBandPoisson.GaussianPairSquaredNormDensity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Away from the origin, the derivative of the two-mode density is
an angular average of the rate times the exponential density. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

def gaussianPairRadialDensity (v w : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ θ in Ioo (-Real.pi) Real.pi, gaussianPairRadialDensityKernel v w t θ

def gaussianPairSquaredNormDensityDerivMagnitude (v w : ℝ≥0) : ℝ → ℝ :=
  (Ici (0:ℝ)).indicator (fun t ↦ ∫ θ in Ioo (-Real.pi) Real.pi,
    gaussianPairRadialRate v w θ * gaussianPairRadialDensityKernel v w t θ)

def gaussianPairRadialDensityPower (v w : ℝ≥0) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ θ in Ioo (-Real.pi) Real.pi, (gaussianPairRadialRate v w θ)^j *
    gaussianPairRadialDensityKernel v w t θ

def gaussianPairSquaredNormDensityPower (v w : ℝ≥0) (j : ℕ) : ℝ → ℝ :=
  (Ici (0:ℝ)).indicator (gaussianPairRadialDensityPower v w j)

theorem gaussianPairRadialDensityPower_zero (v w : ℝ≥0) :
    gaussianPairRadialDensityPower v w 0 = gaussianPairRadialDensity v w := by
  funext t
  simp only [gaussianPairRadialDensityPower,gaussianPairRadialDensity,pow_zero,one_mul]

theorem gaussianPairSquaredNormDensityPower_zero (v w : ℝ≥0) :
    gaussianPairSquaredNormDensityPower v w 0 = gaussianPairSquaredNormDensity v w := by
  rw [gaussianPairSquaredNormDensityPower,gaussianPairRadialDensityPower_zero]
  rfl

theorem gaussianPairSquaredNormDensityPower_one (v w : ℝ≥0) :
    gaussianPairSquaredNormDensityPower v w 1 = gaussianPairSquaredNormDensityDerivMagnitude v w := by
  rw [gaussianPairSquaredNormDensityPower,gaussianPairSquaredNormDensityDerivMagnitude]
  congr 1
  funext t
  simp only [gaussianPairRadialDensityPower,pow_one]

private theorem volumeReal_gaussianPairAngle :
    volume.real (Ioo (-Real.pi) Real.pi) = 2*Real.pi := by
  rw [measureReal_def, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem continuous_gaussianPairRadialRate (v w : ℝ≥0) :
    Continuous (gaussianPairRadialRate v w) := by unfold gaussianPairRadialRate; fun_prop

theorem hasDerivAt_gaussianPairRadialDensityPower (v w : ℝ≥0) (j : ℕ) (t : ℝ) :
    HasDerivAt (gaussianPairRadialDensityPower v w j)
      (-gaussianPairRadialDensityPower v w (j+1) t) t := by
  let I := Ioo (-Real.pi) Real.pi
  let μ := (volume : Measure ℝ).restrict I
  let q := gaussianPairRadialRate v w
  let Q := gaussianPairRadialRateBound v w
  let C := gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w/2
  let K (j : ℕ) (s θ : ℝ) := (q θ)^j*gaussianPairRadialDensityKernel v w s θ
  let D (s θ : ℝ) := -K (j+1) s θ
  have hC : 0 ≤ C := by unfold C gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  have hK (j : ℕ) (s : ℝ) : Continuous (K j s) :=
    ((continuous_gaussianPairRadialRate v w).pow j).mul
      ((continuous_gaussianPairRadialDensityKernel v w).comp (continuous_const.prodMk continuous_id))
  have hD (s θ : ℝ) : HasDerivAt (fun u ↦ K j u θ) (D s θ) s := by
    have h := (((((hasDerivAt_id' s).neg.mul_const (q θ)).exp).const_mul C)).const_mul ((q θ)^j)
    convert h using 1
    · funext u
      change (q θ)^j * (C*Real.exp (-u*q θ)) = (q θ)^j * (C*Real.exp (-u*q θ))
      rfl
    · unfold D K gaussianPairRadialDensityKernel
      rw [pow_succ]
      simp only [Pi.neg_apply]
      ring
  have hI : Integrable (K j t) μ := (hK j t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hB : Integrable (fun _ : ℝ ↦ C*Q^(j+1)*Real.exp ((|t|+1)*Q)) μ := integrable_const _
  have hM : AEStronglyMeasurable (D t) μ := (hK (j+1) t).neg.aestronglyMeasurable
  have hDeriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Metric.ball t 1) (Metric.ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun s ↦ (hK j s).aestronglyMeasurable)
    hI hM ?_ hB (ae_of_all _ fun θ s _ ↦ hD s θ)
  · have h := hDeriv.2
    change HasDerivAt (gaussianPairRadialDensityPower v w j) (∫ θ, -K (j+1) t θ ∂μ) t at h
    rw [integral_neg] at h
    exact h
  · apply ae_of_all
    intro θ s hs
    have hq : 0 ≤ q θ := gaussianPairRadialRate_nonneg v w θ
    have hqQ : q θ ≤ Q := gaussianPairRadialRate_le v w θ
    have hAbs : |s| ≤ |t|+1 := by
      have h := Metric.mem_ball.mp hs
      rw [Real.dist_eq] at h
      have h' := abs_add_le (s-t) t
      rw [sub_add_cancel] at h'
      linarith
    change ‖-K (j+1) s θ‖ ≤ _
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq _)
      (gaussianPairRadialDensityKernel_nonneg v w s θ))]
    change (q θ)^(j+1) * (C*Real.exp (-s*q θ)) ≤ C*Q^(j+1)*Real.exp ((|t|+1)*Q)
    rw [← mul_assoc, mul_comm ((q θ)^(j+1)) C]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqQ _) hC
    · apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hAbs) hq).trans
        (mul_le_mul_of_nonneg_left hqQ (by positivity))
    · positivity
    · positivity

theorem hasDerivAt_gaussianPairRadialDensity (v w : ℝ≥0) (t : ℝ) :
    HasDerivAt (gaussianPairRadialDensity v w)
      (-(∫ θ in Ioo (-Real.pi) Real.pi,
        gaussianPairRadialRate v w θ * gaussianPairRadialDensityKernel v w t θ)) t := by
  have h := hasDerivAt_gaussianPairRadialDensityPower v w 0 t
  rw [gaussianPairRadialDensityPower_zero,zero_add] at h
  simpa only [gaussianPairRadialDensityPower,pow_one] using h

theorem measurable_gaussianPairSquaredNormDensityPower (v w : ℝ≥0) (j : ℕ) :
    Measurable (gaussianPairSquaredNormDensityPower v w j) := by
  have h : Continuous (fun p : ℝ × ℝ ↦
      (gaussianPairRadialRate v w p.2)^j * gaussianPairRadialDensityKernel v w p.1 p.2) :=
    (((continuous_gaussianPairRadialRate v w).comp continuous_snd).pow j).mul
      (continuous_gaussianPairRadialDensityKernel v w)
  exact h.stronglyMeasurable.integral_prod_right'.measurable.indicator measurableSet_Ici

theorem measurable_gaussianPairSquaredNormDensityDerivMagnitude (v w : ℝ≥0) :
    Measurable (gaussianPairSquaredNormDensityDerivMagnitude v w) := by
  rw [← gaussianPairSquaredNormDensityPower_one]
  exact measurable_gaussianPairSquaredNormDensityPower v w 1

theorem gaussianPairRadialDensity_zero (v w : ℝ≥0) :
    gaussianPairRadialDensity v w 0 = gaussianPairSquaredNormDensityBound v w := by
  unfold gaussianPairRadialDensity gaussianPairRadialDensityKernel gaussianPairSquaredNormDensityBound
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  rw [setIntegral_const, smul_eq_mul, volumeReal_gaussianPairAngle]
  ring

theorem gaussianPairSquaredNormDensity_eq_indicator_add_continuous (v w : ℝ≥0) (t : ℝ) :
    gaussianPairSquaredNormDensity v w t =
      (Ici (0:ℝ)).indicator (fun _ ↦ gaussianPairSquaredNormDensityBound v w) t +
        (gaussianPairRadialDensity v w (max t 0) - gaussianPairRadialDensity v w 0) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [gaussianPairSquaredNormDensity, indicator_of_mem (show t ∈ Ici (0:ℝ) from ht),
      indicator_of_mem (show t ∈ Ici (0:ℝ) from ht), max_eq_left ht, ← gaussianPairRadialDensity_zero]
    change gaussianPairRadialDensity v w t = _
    ring
  · rw [gaussianPairSquaredNormDensity, indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht),
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht), max_eq_right ht.le, sub_self, add_zero]

theorem hasDerivAt_gaussianPairRadialDensity_posPart {v w : ℝ≥0} {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s ↦ gaussianPairRadialDensity v w (max s 0) - gaussianPairRadialDensity v w 0)
      (-gaussianPairSquaredNormDensityDerivMagnitude v w t) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [gaussianPairSquaredNormDensityDerivMagnitude,
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr hneg), neg_zero]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with s hs
    simp only [max_eq_right hs.le, sub_self]
  · rw [gaussianPairSquaredNormDensityDerivMagnitude, indicator_of_mem (show t ∈ Ici (0:ℝ) from hpos.le)]
    refine ((hasDerivAt_gaussianPairRadialDensity v w t).sub_const (gaussianPairRadialDensity v w 0)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    rw [max_eq_left hs.le]

theorem gaussianPairSquaredNormDensityDerivMagnitude_eq_zero_of_neg {v w : ℝ≥0} {t : ℝ} (ht : t < 0) :
    gaussianPairSquaredNormDensityDerivMagnitude v w t = 0 :=
  indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht) _

theorem gaussianPairSquaredNormDensityPower_eq_zero_of_neg {v w : ℝ≥0} {j : ℕ} {t : ℝ}
    (ht : t < 0) : gaussianPairSquaredNormDensityPower v w j t = 0 :=
  indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht) _

theorem gaussianPairSquaredNormDensityPower_mem_Icc (v w : ℝ≥0) (j : ℕ) (t : ℝ) :
    gaussianPairSquaredNormDensityPower v w j t ∈
      Icc 0 (gaussianPairSquaredNormDensityBound v w * (gaussianPairRadialRateBound v w)^j) := by
  let d := gaussianRealDensityUpperBound v * gaussianRealDensityUpperBound w / 2
  let Q := gaussianPairRadialRateBound v w
  have hd : 0 ≤ d := by unfold d gaussianRealDensityUpperBound; positivity
  have hQ : 0 ≤ Q := by unfold Q gaussianPairRadialRateBound; positivity
  rcases le_or_gt 0 t with ht | ht
  · rw [gaussianPairSquaredNormDensityPower, indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
    have hI : IntegrableOn (fun θ ↦ (gaussianPairRadialRate v w θ)^j *
        gaussianPairRadialDensityKernel v w t θ) (Ioo (-Real.pi) Real.pi) :=
      (((continuous_gaussianPairRadialRate v w).pow j).mul
        ((continuous_gaussianPairRadialDensityKernel v w).comp (continuous_const.prodMk continuous_id))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine ⟨integral_nonneg fun θ ↦ mul_nonneg (pow_nonneg (gaussianPairRadialRate_nonneg v w θ) j)
      (gaussianPairRadialDensityKernel_nonneg v w t θ), ?_⟩
    calc
      _ ≤ ∫ _θ in Ioo (-Real.pi) Real.pi, Q^j*d := by
        refine integral_mono hI (integrable_const _) fun θ ↦ ?_
        have hq : 0 ≤ gaussianPairRadialRate v w θ := gaussianPairRadialRate_nonneg v w θ
        change (gaussianPairRadialRate v w θ)^j*(d*Real.exp (-t*gaussianPairRadialRate v w θ)) ≤ _
        apply mul_le_mul (pow_le_pow_left₀ hq (gaussianPairRadialRate_le v w θ) j) _ (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hq)) hd).trans_eq (mul_one _)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, volumeReal_gaussianPairAngle]
        unfold d Q gaussianPairSquaredNormDensityBound
        ring
  · rw [gaussianPairSquaredNormDensityPower_eq_zero_of_neg ht]
    refine ⟨le_rfl, ?_⟩
    unfold gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound gaussianPairRadialRateBound
    positivity

theorem gaussianPairSquaredNormDensityDerivMagnitude_mem_Icc (v w : ℝ≥0) (t : ℝ) :
    gaussianPairSquaredNormDensityDerivMagnitude v w t ∈
      Icc 0 (gaussianPairSquaredNormDensityBound v w * gaussianPairRadialRateBound v w) := by
  rw [← gaussianPairSquaredNormDensityPower_one]
  simpa only [pow_one] using gaussianPairSquaredNormDensityPower_mem_Icc v w 1 t

theorem abs_gaussianPairSquaredNormDensityPower_sub_le {v w : ℝ≥0} {j : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |gaussianPairSquaredNormDensityPower v w j s - gaussianPairSquaredNormDensityPower v w j t| ≤
      (gaussianPairSquaredNormDensityBound v w * (gaussianPairRadialRateBound v w)^(j+1))*|s-t| := by
  have hg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
      gaussianPairSquaredNormDensityPower v w k r = gaussianPairRadialDensityPower v w k r :=
    indicator_of_mem (show r ∈ Ici (0:ℝ) from hr) _
  rw [hg hs, hg ht]
  have h := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := gaussianPairSquaredNormDensityBound v w * (gaussianPairRadialRateBound v w)^(j+1))
    (fun x _ ↦ (hasDerivAt_gaussianPairRadialDensityPower v w j x).hasDerivWithinAt)
    (fun x hx ↦ ?_) (show t ∈ Ici (0:ℝ) from ht) (show s ∈ Ici (0:ℝ) from hs)
  · simpa only [Real.norm_eq_abs] using h
  · rw [norm_neg, ← hg hx, Real.norm_of_nonneg (gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _).1]
    exact (gaussianPairSquaredNormDensityPower_mem_Icc _ _ _ _).2

theorem abs_gaussianPairSquaredNormDensityDerivMagnitude_sub_le {v w : ℝ≥0} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |gaussianPairSquaredNormDensityDerivMagnitude v w s -
      gaussianPairSquaredNormDensityDerivMagnitude v w t| ≤
      (gaussianPairSquaredNormDensityBound v w * (gaussianPairRadialRateBound v w)^2) * |s-t| := by
  rw [← gaussianPairSquaredNormDensityPower_one]
  exact abs_gaussianPairSquaredNormDensityPower_sub_le hs ht

theorem gaussianPairSquaredNormDensityPower_eq_indicator_add_continuous
    (v w : ℝ≥0) (j : ℕ) (t : ℝ) :
    gaussianPairSquaredNormDensityPower v w j t =
      (Ici (0:ℝ)).indicator (fun _ ↦ gaussianPairRadialDensityPower v w j 0) t +
        (gaussianPairRadialDensityPower v w j (max t 0) - gaussianPairRadialDensityPower v w j 0) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [gaussianPairSquaredNormDensityPower, indicator_of_mem (show t ∈ Ici (0:ℝ) from ht),
      indicator_of_mem (show t ∈ Ici (0:ℝ) from ht), max_eq_left ht]
    ring
  · rw [gaussianPairSquaredNormDensityPower_eq_zero_of_neg ht,
      indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht), max_eq_right ht.le, sub_self, add_zero]

theorem hasDerivAt_gaussianPairRadialDensityPower_posPart
    {v w : ℝ≥0} (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s ↦ gaussianPairRadialDensityPower v w j (max s 0) -
      gaussianPairRadialDensityPower v w j 0)
      (-gaussianPairSquaredNormDensityPower v w (j+1) t) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [gaussianPairSquaredNormDensityPower_eq_zero_of_neg hneg, neg_zero]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with s hs
    simp only [max_eq_right hs.le, sub_self]
  · rw [gaussianPairSquaredNormDensityPower, indicator_of_mem (show t ∈ Ici (0:ℝ) from hpos.le)]
    refine ((hasDerivAt_gaussianPairRadialDensityPower v w j t).sub_const
      (gaussianPairRadialDensityPower v w j 0)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    rw [max_eq_left hs.le]

theorem abs_gaussianPairRadialDensityPower_posPart_sub_le (v w : ℝ≥0) (j : ℕ) (s t : ℝ) :
    |(gaussianPairRadialDensityPower v w j (max s 0) - gaussianPairRadialDensityPower v w j 0) -
      (gaussianPairRadialDensityPower v w j (max t 0) - gaussianPairRadialDensityPower v w j 0)| ≤
      (gaussianPairSquaredNormDensityBound v w * (gaussianPairRadialRateBound v w)^(j+1))*|s-t| := by
  have he (r : ℝ) : gaussianPairRadialDensityPower v w j (max r 0) =
      gaussianPairSquaredNormDensityPower v w j (max r 0) :=
    (indicator_of_mem (show max r 0 ∈ Ici (0:ℝ) from le_max_right r 0) _).symm
  rw [he, he, sub_sub_sub_cancel_right]
  exact (abs_gaussianPairSquaredNormDensityPower_sub_le (le_max_right s 0) (le_max_right t 0)).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (by
      unfold gaussianPairSquaredNormDensityBound gaussianPairRadialRateBound gaussianRealDensityUpperBound
      positivity))

theorem abs_gaussianPairRadialDensity_posPart_sub_le (v w : ℝ≥0) (s t : ℝ) :
    |(gaussianPairRadialDensity v w (max s 0) - gaussianPairRadialDensity v w 0) -
      (gaussianPairRadialDensity v w (max t 0) - gaussianPairRadialDensity v w 0)| ≤
      (gaussianPairSquaredNormDensityBound v w * gaussianPairRadialRateBound v w) * |s-t| := by
  have he (r : ℝ) : gaussianPairRadialDensity v w (max r 0) = gaussianPairSquaredNormDensity v w (max r 0) :=
    (indicator_of_mem (show max r 0 ∈ Ici (0:ℝ) from le_max_right r 0) _).symm
  rw [he, he, sub_sub_sub_cancel_right]
  exact (abs_gaussianPairSquaredNormDensity_sub_le (le_max_right s 0) (le_max_right t 0)).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (by
      unfold gaussianPairSquaredNormDensityBound gaussianPairRadialRateBound gaussianRealDensityUpperBound
      positivity))

end NHBandPoisson
