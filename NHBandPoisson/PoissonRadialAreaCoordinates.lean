module

public import NHBandPoisson.PlanarVagueProperMap
public import NHBandPoisson.PlanarPoissonBorelWindowCounts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The squared distance multiplied by π sends planar area to
Lebesgue measure on the nonnegative half-line. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def radialArea (z : ℂ) : ℝ := Real.pi*‖z‖^2

theorem radialArea_nonneg (z : ℂ) : 0≤radialArea z :=
  mul_nonneg Real.pi_pos.le (sq_nonneg _)

theorem continuous_radialArea : Continuous radialArea :=
  continuous_const.mul (continuous_norm.pow 2)

theorem radialArea_preimage_Iic {t : ℝ} (ht : 0≤t) :
    radialArea ⁻¹' Iic t=closedBall (0:ℂ) (Real.sqrt (t/Real.pi)) := by
  ext z
  change radialArea z≤t ↔ z∈closedBall (0:ℂ) _
  rw [mem_closedBall,dist_zero_right,radialArea,mul_comm,← le_div_iff₀ Real.pi_pos]
  simpa only [Real.sq_sqrt (div_nonneg ht Real.pi_pos.le)] using
    (sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg (t/Real.pi)))

theorem volume_map_radialArea_Iic (t : ℝ) :
    ((volume : Measure ℂ).map radialArea) (Iic t)=ENNReal.ofReal t := by
  rw [Measure.map_apply continuous_radialArea.measurable measurableSet_Iic]
  by_cases ht : 0≤t
  · have hPi : (NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi]
    rw [radialArea_preimage_Iic ht,Complex.volume_closedBall,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg ht Real.pi_pos.le),hPi,← ENNReal.ofReal_mul (div_nonneg ht Real.pi_pos.le),
      div_mul_cancel₀ t Real.pi_ne_zero]
  · have he : radialArea ⁻¹' Iic t=∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz ↦ ht ((radialArea_nonneg z).trans hz)
    rw [he,measure_empty,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht)]

theorem volume_map_radialArea :
    (volume : Measure ℂ).map radialArea=(volume : Measure ℝ).restrict (Ici 0) := by
  let P := (volume : Measure ℂ).map radialArea
  let Q := (volume : Measure ℝ).restrict (Ici 0)
  have hQ (t : ℝ) : Q (Iic t)=ENNReal.ofReal t := by
    change ((volume : Measure ℝ).restrict (Ici 0)) (Iic t)=_
    rw [Measure.restrict_apply measurableSet_Iic,inter_comm,Ici_inter_Iic,Real.volume_Icc,sub_zero]
  have hPQ (t : ℝ) : P (Iic t)=Q (Iic t) := (volume_map_radialArea_Iic t).trans (hQ t).symm
  apply (Measure.ext_of_Ioc Q P ?_).symm
  intro a b hab
  have hPa : P (Iic a)≠∞ := by rw [volume_map_radialArea_Iic]; exact ENNReal.ofReal_ne_top
  have hQa : Q (Iic a)≠∞ := by rw [hQ]; exact ENNReal.ofReal_ne_top
  rw [← Iic_sdiff_Iic,
    measure_sdiff (μ:=P) (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet hPa,
    measure_sdiff (μ:=Q) (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet hQa,
    hPQ,hPQ]

def radialAreaComplex (z : ℂ) : ℂ := (radialArea z:ℂ)

theorem norm_radialAreaComplex (z : ℂ) : ‖radialAreaComplex z‖=radialArea z := by
  unfold radialAreaComplex
  rw [Complex.norm_real,Real.norm_of_nonneg (radialArea_nonneg z)]

theorem isProperMap_radialAreaComplex : IsProperMap radialAreaComplex := by
  have hCont : Continuous radialAreaComplex := Complex.continuous_ofReal.comp continuous_radialArea
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hCont,?_⟩
  intro K hK
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0:ℂ)
  apply (isCompact_closedBall (0:ℂ) (Real.sqrt (R/Real.pi))).of_isClosed_subset
    (hK.isClosed.preimage hCont)
  intro z hz
  rw [← radialArea_preimage_Iic hR.le]
  have h := mem_ball.mp (hKR hz)
  rw [dist_zero_right,norm_radialAreaComplex] at h
  exact h.le

end NHBandPoisson
