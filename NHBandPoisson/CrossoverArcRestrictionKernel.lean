module

public import NHBandPoisson.PlanarPolarProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Planar integrability of the difference kernel at the two evaluation
points in the cofactor trace restriction estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Interval

namespace NHBandPoisson

private theorem lintegral_complex_radial (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℂ,f ‖z‖) =
      ENNReal.ofReal (2*Real.pi)*(∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal r*f r) := by
  have hF : Measurable (fun z : ℂ ↦ f ‖z‖) := hf.comp continuous_norm.measurable
  rw [← measurePreserving_complexPolarSymm.lintegral_comp hF]
  have hG : Measurable (fun p : ℝ×ℝ ↦ f ‖Complex.polarCoord.symm p‖) :=
    hF.comp measurable_complexPolarSymm
  rw [lintegral_prod _ hG.aemeasurable]
  simp_rw [Complex.norm_polarCoord_symm, lintegral_const]
  have hA : polarAngleMeasure univ = ENNReal.ofReal (2*Real.pi) := by
    rw [polarAngleMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  have hm : Measurable (fun r : ℝ ↦ f |r|) := hf.comp continuous_abs.measurable
  rw [hA, lintegral_mul_const _ hm, mul_comm, polarRadiusMeasure,
    lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal hm]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ by
    change ENNReal.ofReal r*f |r|=ENNReal.ofReal r*f r
    rw [abs_of_pos hr])

theorem lintegral_complex_annulus_radius (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {a b : ℝ} (ha : 0≤a) :
    (∫⁻ z in {z : ℂ | ‖z‖∈Ioo a b},f ‖z‖) =
      ENNReal.ofReal (2*Real.pi)*(∫⁻ r in Ioo a b,ENNReal.ofReal r*f r) := by
  let E : Set ℝ := Ioo a b
  let S : Set ℂ := {z | ‖z‖∈E}
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  rw [← lintegral_indicator hS]
  have hPoint (z : ℂ) : S.indicator (fun z : ℂ ↦ f ‖z‖) z=E.indicator f ‖z‖ := by
    by_cases h : ‖z‖∈E
    · rw [indicator_of_mem (show z∈S from h), indicator_of_mem h]
    · rw [indicator_of_notMem (show z∉S from h), indicator_of_notMem h]
  simp_rw [hPoint]
  rw [lintegral_complex_radial _ (hf.indicator measurableSet_Ioo)]
  have he (r : ℝ) : ENNReal.ofReal r*E.indicator f r =
      E.indicator (fun r ↦ ENNReal.ofReal r*f r) r := by
    by_cases hr : r∈E
    · rw [indicator_of_mem hr, indicator_of_mem hr]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
  change ENNReal.ofReal (2*Real.pi)*
    (∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal r*E.indicator f r) = _
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show E⊆Ioi 0 from fun r hr ↦ ha.trans_lt hr.1)]

theorem lintegral_complex_disk_inv_norm (b : ℝ) :
    (∫⁻ z in ball (0:ℂ) b,ENNReal.ofReal (‖z‖⁻¹))=ENNReal.ofReal (2*Real.pi*b) := by
  let S := {z : ℂ | ‖z‖ ∈ Ioo (0:ℝ) b}
  have hS : S = ball (0:ℂ) b \ {0} := by
    ext z
    simp [S,mem_ball,dist_zero_right,norm_pos_iff, and_comm]
  have he : volume.restrict S = (volume : Measure ℂ).restrict (ball 0 b) := by
    rw [hS]
    exact Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right (measure_singleton _)))
  rw [← he]
  have hPolar := lintegral_complex_annulus_radius (fun r : ℝ ↦ ENNReal.ofReal r⁻¹)
    (ENNReal.measurable_ofReal.comp measurable_inv) (a:=0) (b:=b) le_rfl
  change (∫⁻ z in S,ENNReal.ofReal (‖z‖⁻¹)) = _ at hPolar
  rw [hPolar]
  have ht (r : ℝ) (hr : r∈Ioo (0:ℝ) b) : ENNReal.ofReal r*ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo ht, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,← ENNReal.ofReal_mul (by positivity)]

theorem lintegral_complex_annulus_inv_norm_sq {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫⁻ z in {z : ℂ | ‖z‖∈Ioo a b},ENNReal.ofReal ((‖z‖^2)⁻¹)) =
      ENNReal.ofReal (2*Real.pi*Real.log (b/a)) := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((r^2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2).inv
  rw [lintegral_complex_annulus_radius _ hm ha.le]
  have hPt (r : ℝ) (hr : r∈Ioo a b) :
      ENNReal.ofReal r*ENNReal.ofReal (r^2)⁻¹=ENNReal.ofReal r⁻¹ := by
    have hp := ha.trans hr.1
    rw [← ENNReal.ofReal_mul hp.le]
    congr 1
    field_simp [hp.ne']
  have hInt : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo a b) :=
    ((continuousOn_id.inv₀ (fun r hr ↦ (ha.trans_le hr.1).ne')).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [setLIntegral_congr_fun measurableSet_Ioo hPt,
    ← ofReal_integral_eq_lintegral_ofReal hInt, ← ENNReal.ofReal_mul (by positivity)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (ha.trans_le hab)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact inv_nonneg.mpr (ha.trans hr.1).le


theorem lintegral_complex_disk_inv_dist (c : ℂ) (b : ℝ) :
    (∫⁻ z in ball c b,ENNReal.ofReal (‖z-c‖⁻¹))=ENNReal.ofReal (2*Real.pi*b) := by
  have hPre : (fun z : ℂ ↦ z+(-c)) ⁻¹' ball 0 b=ball c b := by
    ext z
    change z+(-c)∈ball 0 b ↔ z∈ball c b
    simp only [mem_ball, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
  have hMP := (measurePreserving_add_right (volume : Measure ℂ) (-c)).restrict_preimage
    (measurableSet_ball (x:=0) (ε:=b))
  rw [hPre] at hMP
  have hM : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖⁻¹)) :=
    ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv
  have h := hMP.lintegral_comp hM
  exact h.trans (lintegral_complex_disk_inv_norm b)

def crossoverArcRestrictionKernel (z : ℂ) : ℝ :=
  ‖z‖⁻¹*‖z-1‖⁻¹

theorem crossoverArcRestrictionKernel_nonneg (z : ℂ) : 0≤crossoverArcRestrictionKernel z := by
  unfold crossoverArcRestrictionKernel
  positivity

theorem measurable_crossoverArcRestrictionKernel : Measurable crossoverArcRestrictionKernel := by
  unfold crossoverArcRestrictionKernel
  fun_prop

theorem norm_crossoverArcCauchyDifference_eq {z : ℂ} (h₀ : z≠0) (h₁ : z≠1) :
    ‖z⁻¹-(z-1)⁻¹‖=crossoverArcRestrictionKernel z := by
  have hz : z-1≠0 := sub_ne_zero.mpr h₁
  rw [show z⁻¹-(z-1)⁻¹ = -(z*(z-1))⁻¹ by field_simp [h₀,hz]; ring,
    norm_neg, norm_inv, norm_mul, mul_inv, crossoverArcRestrictionKernel]

private theorem crossoverArcRestrictionKernel_le_sum (z : ℂ) :
    crossoverArcRestrictionKernel z ≤ ‖z‖⁻¹+‖z-1‖⁻¹ := by
  have hTri : 1 ≤ ‖z‖+‖z-1‖ := by
    have h := norm_sub_le z (z-1)
    rw [show z-(z-1)=(1:ℂ) by ring, norm_one] at h
    exact h
  unfold crossoverArcRestrictionKernel
  by_cases h₀ : z=0
  · simp [h₀]
  by_cases h₁ : z=1
  · simp [h₁]
  have hN := norm_ne_zero_iff.mpr h₀
  have hO := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₁)
  calc
    _ = 1*(‖z‖⁻¹*‖z-1‖⁻¹) := (one_mul _).symm
    _ ≤ (‖z‖+‖z-1‖)*(‖z‖⁻¹*‖z-1‖⁻¹) := mul_le_mul_of_nonneg_right hTri (by positivity)
    _ = _ := by field_simp [hN,hO]; ring

private theorem crossoverArcRestrictionKernel_le_far {z : ℂ} (h : 2≤‖z‖) :
    crossoverArcRestrictionKernel z ≤ 2*(‖z‖^2)⁻¹ := by
  have h₀ : 0<‖z‖ := by linarith
  have ht := norm_add_le (z-1) 1
  rw [sub_add_cancel,norm_one] at ht
  have hInv : ‖z-1‖⁻¹≤(‖z‖/2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  calc
    _ ≤ ‖z‖⁻¹*(‖z‖/2)⁻¹ :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by field_simp [h₀.ne']

private theorem lintegral_crossoverArcRestrictionKernel_on_annulus {a b : ℝ}
    (ha : 2≤a) (hab : a≤b) :
    (∫⁻ z in {z : ℂ | ‖z‖∈Ioo a b}, ENNReal.ofReal (crossoverArcRestrictionKernel z)) ≤
      ENNReal.ofReal (4*Real.pi*Real.log (b/a)) := by
  have ha₀ : 0<a := by linarith
  have hf : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((‖z‖^2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const 2).inv
  calc
    _ ≤ ∫⁻ z in {z : ℂ | ‖z‖∈Ioo a b},ENNReal.ofReal (2:ℝ)*ENNReal.ofReal ((‖z‖^2)⁻¹) := by
      apply setLIntegral_mono (measurable_const.mul hf)
      intro z hz
      change ENNReal.ofReal (crossoverArcRestrictionKernel z) ≤
        ENNReal.ofReal (2:ℝ)*ENNReal.ofReal ((‖z‖^2)⁻¹)
      rw [← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
      exact ENNReal.ofReal_le_ofReal (crossoverArcRestrictionKernel_le_far (ha.trans hz.1.le))
    _ = _ := by
      rw [lintegral_const_mul _ hf,lintegral_complex_annulus_inv_norm_sq ha₀ hab,
        ← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
      congr 1
      ring

theorem lintegral_crossoverArcRestrictionKernel_shell {J : ℝ} (hJ : 2≤J) :
    (∫⁻ z in {z : ℂ | ‖z‖∈Ioo J (2*J)}, ENNReal.ofReal (crossoverArcRestrictionKernel z)) ≤
      ENNReal.ofReal (4*Real.pi*Real.log 2) := by
  have h := lintegral_crossoverArcRestrictionKernel_on_annulus hJ (show J≤2*J by linarith)
  have hEq : 2*J/J=2 := mul_div_cancel_right₀ _ (by linarith)
  rwa [hEq] at h

theorem lintegral_crossoverArcRestrictionKernel_disk {J : ℝ} (hJ : 2≤J) :
    (∫⁻ z in ball (0:ℂ) (2*J), ENNReal.ofReal (crossoverArcRestrictionKernel z)) ≤
      ENNReal.ofReal (14*Real.pi+4*Real.pi*Real.log J) := by
  let F (z : ℂ) := ENNReal.ofReal (crossoverArcRestrictionKernel z)
  let S : Set ℂ := ball 0 3
  let T : Set ℂ := {z | ‖z‖∈Ioo 2 (2*J)}
  let G (z : ℂ) := ENNReal.ofReal (‖z‖⁻¹)
  let H (z : ℂ) := ENNReal.ofReal (‖z-1‖⁻¹)
  have hg : Measurable G := ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv
  have hC : Continuous (fun z : ℂ ↦ z-1) := continuous_id.sub continuous_const
  have hh : Measurable H := ENNReal.measurable_ofReal.comp hC.norm.measurable.inv
  have hSub : S⊆ball (1:ℂ) 4 := by
    intro z hz
    have h : ‖z‖<3 := by simpa only [S, mem_ball, dist_zero_right] using hz
    have ht := norm_sub_le z (1:ℂ)
    rw [norm_one] at ht
    rw [mem_ball,dist_eq_norm]
    linarith
  have hLocal : (∫⁻ z in S, F z) ≤ ENNReal.ofReal (14*Real.pi) := by
    calc
      _ ≤ ∫⁻ z in S, (G+H) z := by
        apply setLIntegral_mono (hg.add hh)
        intro z _
        change _ ≤ ENNReal.ofReal (‖z‖⁻¹)+ENNReal.ofReal (‖z-1‖⁻¹)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (crossoverArcRestrictionKernel_le_sum z)
      _ = (∫⁻ z in S,G z)+(∫⁻ z in S,H z) := lintegral_add_left hg _
      _ ≤ (∫⁻ z in S,G z)+∫⁻ z in ball (1:ℂ) 4,H z := add_le_add le_rfl (lintegral_mono_set hSub)
      _ = _ := by
        unfold S G H
        rw [lintegral_complex_disk_inv_norm, lintegral_complex_disk_inv_dist,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hFar : (∫⁻ z in T,F z) ≤ ENNReal.ofReal (4*Real.pi*Real.log J) := by
    have h := lintegral_crossoverArcRestrictionKernel_on_annulus (a:=2) (b:=2*J) le_rfl (by linarith)
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at h
  have hCover : ball (0:ℂ) (2*J)⊆S∪T := by
    intro z hz
    by_cases h : ‖z‖<3
    · exact Or.inl (by simpa only [S,mem_ball,dist_zero_right])
    · exact Or.inr ⟨by linarith,by simpa only [mem_ball,dist_zero_right] using hz⟩
  calc
    _ ≤ ∫⁻ z in S∪T,F z := lintegral_mono_set hCover
    _ ≤ (∫⁻ z in S,F z)+(∫⁻ z in T,F z) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (14*Real.pi)+ENNReal.ofReal (4*Real.pi*Real.log J) := add_le_add hLocal hFar
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity [Real.log_nonneg (show 1≤J by linarith)])).symm

end NHBandPoisson
