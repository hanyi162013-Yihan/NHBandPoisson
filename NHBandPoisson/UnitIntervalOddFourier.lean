module

public import NHBandPoisson.UnitIntervalBridgeSineModes
public import Mathlib.Analysis.Fourier.AddCircle

/-! Odd reflection of a path converts the real sine coefficients
on the unit interval into complex Fourier coefficients. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def unitIntervalOddExtension (f : C(unitInterval, ℝ)) (t : ℝ) : ℂ :=
  if 0 ≤ t then f (projIcc 0 1 zero_le_one t) else -(f (projIcc 0 1 zero_le_one (-t)):ℂ)

theorem measurable_unitIntervalOddExtension (f : C(unitInterval, ℝ)) :
    Measurable (unitIntervalOddExtension f) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let R (t : ℝ) : ℂ := f (P t)
  have hP : Continuous P := continuous_projIcc
  have hR : Measurable R := (Complex.continuous_ofReal.comp (f.continuous.comp hP)).measurable
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) hR (hR.comp measurable_neg).neg

theorem norm_unitIntervalOddExtension_le (f : C(unitInterval, ℝ)) (t : ℝ) :
    ‖unitIntervalOddExtension f t‖ ≤ ‖f‖ := by
  unfold unitIntervalOddExtension
  split_ifs <;> simp only [norm_neg,Complex.norm_real] <;> exact f.norm_coe_le_norm _

theorem memLp_unitIntervalOddExtension (f : C(unitInterval, ℝ)) :
    MemLp (unitIntervalOddExtension f) 2 (volume.restrict (Ioc (-1:ℝ) 1)) := by
  have hFin : IsFiniteMeasure (volume.restrict (Ioc (-1:ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound (measurable_unitIntervalOddExtension f).aestronglyMeasurable ‖f‖
    (ae_of_all _ (norm_unitIntervalOddExtension_le f))

set_option maxHeartbeats 10000000 in
theorem integral_norm_sq_unitIntervalOddExtension (f : C(unitInterval, ℝ)) :
    (∫ t in (-1:ℝ)..1, ‖unitIntervalOddExtension f t‖^2) = 2*unitIntervalPathEnergy f := by
  let g (t : ℝ) := ‖unitIntervalOddExtension f t‖^2
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let R (t : ℝ) := (f (P t))^2
  have hI : IntegrableOn g (Ioc (-1:ℝ) 1) := (memLp_unitIntervalOddExtension f).integrable_norm_pow (p:=2) (by decide)
  have h₁ : IntervalIntegrable g volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hI.mono_set (Ioc_subset_Ioc_right zero_le_one))
  have h₂ : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hI.mono_set (Ioc_subset_Ioc_left (by norm_num)))
  have hA : (∫ t in (-1:ℝ)..0, g t) = ∫ t in (0:ℝ)..1, R t := by
    calc
      _ = ∫ t in (-1:ℝ)..0, R (0-t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        unfold g unitIntervalOddExtension R
        simp only [ite_eq_right (not_le.mpr ht.2),zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] <;> rfl
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; norm_num
  have hB : (∫ t in (0:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    unfold g unitIntervalOddExtension R
    rw [if_pos ht.1,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (∫ t in (-1:ℝ)..1, g t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,hA,hB]
  have he : (∫ t in (0:ℝ)..1, R t) = unitIntervalPathEnergy f := by
    rw [unitIntervalPathEnergy,unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
  rw [he]
  ring

set_option maxHeartbeats 14000000 in
theorem fourierCoeffOn_unitIntervalOddExtension (f : C(unitInterval, ℝ)) (j : ℤ) :
    fourierCoeffOn (by norm_num : (-1:ℝ)<1) (unitIntervalOddExtension f) j =
      -Complex.I*(↑(∫ t, f (projIcc 0 1 zero_le_one t)*Real.sin ((j:ℝ)*Real.pi*t) ∂unitIntervalUniformReal):ℂ) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let R (t : ℝ) : ℂ := f (P t)
  let θ (t : ℝ) := (j:ℝ)*Real.pi*t
  let E (t : ℝ) := Complex.exp (-(θ t:ℂ)*Complex.I)
  let D (t : ℝ) := Complex.exp ((θ t:ℂ)*Complex.I)
  let G (t : ℝ) := E t*unitIntervalOddExtension f t
  have hP : Continuous P := continuous_projIcc
  have hR : Continuous R := Complex.continuous_ofReal.comp (f.continuous.comp hP)
  have hE : Continuous E := by dsimp [E,θ]; fun_prop
  have hD : Continuous D := by dsimp [D,θ]; fun_prop
  have hG : Measurable G := hE.measurable.mul (measurable_unitIntervalOddExtension f)
  have hB (t : ℝ) : ‖G t‖ ≤ ‖f‖ := by
    unfold G
    rw [norm_mul,show ‖E t‖ = 1 by simp [E,Complex.norm_exp],one_mul]
    exact norm_unitIntervalOddExtension_le f t
  have hI (a b : ℝ) : IntervalIntegrable G volume a b := by
    apply intervalIntegrable_iff.mpr
    have hFin : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by
      rw [Measure.restrict_apply_univ,uIoc,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    exact ⟨hG.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=‖f‖) (ae_of_all _ hB)⟩
  have hF (t : ℝ) :
      fourier (-j) (t : AddCircle ((1:ℝ)-(-1))) * unitIntervalOddExtension f t = G t := by
    rw [fourier_coe_apply]
    unfold G E θ
    congr 2
    push_cast
    ring
  rw [fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul,hF]
  have h₁ : (∫ t in (-1:ℝ)..0, G t) = -(∫ t in (0:ℝ)..1, D t*R t) := by
    calc
      _ = ∫ t in (-1:ℝ)..0, -(D (0-t)*R (0-t)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        unfold G unitIntervalOddExtension E D θ R
        simp only [if_neg (not_le.mpr ht.2),zero_sub,Complex.ofReal_mul,Complex.ofReal_neg,mul_neg]
        congr 3 <;> ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (f:=fun t ↦ -(D t*R t)) 0,intervalIntegral.integral_neg]
        norm_num
  have h₂ : (∫ t in (0:ℝ)..1, G t) = ∫ t in (0:ℝ)..1, E t*R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [G,R,unitIntervalOddExtension,ite_eq_left ht.1] <;> rfl
  have hEI : IntervalIntegrable (fun t ↦ E t*R t) volume 0 1 := (hE.mul hR).intervalIntegrable _ _
  have hDI : IntervalIntegrable (fun t ↦ D t*R t) volume 0 1 := (hD.mul hR).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-1) 0) (hI 0 1),h₁,h₂,neg_add_eq_sub,
    ← intervalIntegral.integral_sub hEI hDI]
  have he (t : ℝ) : E t*R t-D t*R t =
      (-2*Complex.I)*(↑(f (P t)*Real.sin (θ t)):ℂ) := by
    unfold E D R
    rw [← Complex.cos_add_sin_I,← Complex.cos_add_sin_I]
    simp only [Complex.cos_neg,Complex.sin_neg,Complex.ofReal_mul,Complex.ofReal_sin]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,unitIntervalUniformReal,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  norm_num [θ,Complex.real_smul] <;> ring

end NHBandPoisson
