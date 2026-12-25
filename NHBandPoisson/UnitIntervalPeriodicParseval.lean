module

public import NHBandPoisson.UnitIntervalPeriodicModes
public import NHBandPoisson.NormalizedExponentialMassBounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The centered path energy is the sum of its squared real Fourier coordinates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson

private def projectedComplexPath (f : C(unitInterval, ℝ)) (t : ℝ) : ℂ :=
  f (projIcc 0 1 zero_le_one t)

private theorem continuous_projectedComplexPath (f : C(unitInterval, ℝ)) :
    Continuous (projectedComplexPath f) :=
  Complex.continuous_ofReal.comp (f.continuous.comp continuous_projIcc)

private theorem memLp_projectedComplexPath (f : C(unitInterval, ℝ)) :
    MemLp (projectedComplexPath f) 2 (volume.restrict (Ioc 0 1)) := by
  have hFin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (continuous_projectedComplexPath f).aestronglyMeasurable ‖f‖ ?_
  filter_upwards with t
  rw [projectedComplexPath,Complex.norm_real]
  exact f.norm_coe_le_norm _

private def projectedFourierIntegral (f : C(unitInterval, ℝ)) (j : ℤ)
    (wave : ℝ → ℝ) : ℝ :=
  ∫ t, f (projIcc 0 1 zero_le_one t)*wave ((j:ℝ)*(2*Real.pi)*t) ∂unitIntervalUniformReal

set_option maxHeartbeats 9000000 in
private theorem norm_sq_fourierCoeffOn_projectedComplexPath
    (f : C(unitInterval, ℝ)) (j : ℤ) :
    ‖fourierCoeffOn (show (0:ℝ)<1 from zero_lt_one) (projectedComplexPath f) j‖^2 =
      (projectedFourierIntegral f j Real.cos)^2+(projectedFourierIntegral f j Real.sin)^2 := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let θ (t : ℝ) := (j:ℝ)*(2*Real.pi)*t
  let G (t : ℝ) := Complex.exp (-(θ t:ℂ)*Complex.I)*projectedComplexPath f t
  have hG : Continuous G := by
    have hθ : Continuous θ := continuous_id.const_mul _
    exact (((Complex.continuous_ofReal.comp hθ).neg.mul continuous_const).cexp).mul
      (continuous_projectedComplexPath f)
  have hF (t : ℝ) :
      fourier (-j) (t : AddCircle ((1:ℝ)-0))*projectedComplexPath f t = G t := by
    rw [fourier_coe_apply]
    unfold G θ
    congr 2
    push_cast
    norm_num
    ring
  have hInt : Integrable G unitIntervalUniformReal :=
    hG.continuousOn.integrableOn_compact isCompact_Icc
  have hCos (t : ℝ) : (Complex.cos (θ t : ℂ)).re = Real.cos (θ t) := by
    rw [← Complex.ofReal_cos]
    rfl
  have hSin (t : ℝ) : (Complex.sin (θ t : ℂ)).re = Real.sin (θ t) := by
    rw [← Complex.ofReal_sin]
    rfl
  have hRe (t : ℝ) : (G t).re = f (P t)*Real.cos (θ t) := by
    unfold G projectedComplexPath
    rw [← Complex.cos_add_sin_I]
    simp [Complex.mul_re,Complex.mul_im,hCos,mul_comm,P]
  have hIm (t : ℝ) : (G t).im = -(f (P t)*Real.sin (θ t)) := by
    unfold G projectedComplexPath
    rw [← Complex.cos_add_sin_I]
    simp [Complex.mul_re,Complex.mul_im,hSin,mul_comm,P]
  rw [fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul,hF,sub_zero,div_one,one_smul,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  change ‖∫ t, G t ∂unitIntervalUniformReal‖^2 = _
  have hre : (∫ t, (G t).re ∂unitIntervalUniformReal) =
      (∫ t, G t ∂unitIntervalUniformReal).re := integral_re hInt
  have him : (∫ t, (G t).im ∂unitIntervalUniformReal) =
      (∫ t, G t ∂unitIntervalUniformReal).im := integral_im hInt
  rw [Complex.sq_norm,Complex.normSq_apply,← hre,← him]
  simp_rw [hRe,hIm,integral_neg]
  unfold projectedFourierIntegral
  ring

set_option maxHeartbeats 12000000 in
theorem hasSum_unitIntervalPeriodicCoordinate_sq (f : C(unitInterval, ℝ))
    (hf : unitIntervalPathMean f = 0) :
    HasSum (fun n : ℕ ↦ (unitIntervalPeriodicCoordinate n false f)^2 +
      (unitIntervalPeriodicCoordinate n true f)^2) (unitIntervalPathEnergy f) := by
  let C (j : ℤ) :=
    ‖fourierCoeffOn (show (0:ℝ)<1 from zero_lt_one) (projectedComplexPath f) j‖^2
  have hC (j : ℤ) : C j =
      (projectedFourierIntegral f j Real.cos)^2+(projectedFourierIntegral f j Real.sin)^2 :=
    norm_sq_fourierCoeffOn_projectedComplexPath f j
  have hAll : HasSum C (unitIntervalPathEnergy f) := by
    have h := hasSum_sq_fourierCoeffOn (show (0:ℝ)<1 from zero_lt_one) (memLp_projectedComplexPath f)
    have he : (∫ t in (0:ℝ)..1, ‖projectedComplexPath f t‖^2) =
        unitIntervalPathEnergy f := by
      rw [unitIntervalPathEnergy,unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le zero_le_one]
      simp [projectedComplexPath,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simpa only [C,he,smul_eq_mul,sub_zero,inv_one,one_mul] using h
  have hEven : C.Even := by
    intro j
    simp only [hC,projectedFourierIntegral,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,
      mul_neg,integral_neg,neg_sq]
  have hZero : C 0 = 0 := by
    rw [hC]
    simp only [projectedFourierIntegral,Int.cast_zero,zero_mul,Real.cos_zero,mul_one,
      Real.sin_zero,mul_zero,integral_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    rw [← unitIntervalPathMean_eq_integral,hf]
    norm_num
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n ↦ ⟨n+1,by omega⟩
      invFun := fun n ↦ n.val-1
      left_inv := by intro n; rfl
      right_inv := by intro n; apply Subtype.ext; exact Nat.sub_add_cancel (Nat.one_le_of_lt n.2) }
  have hReindex : (∑' n : ℕ+, C (n:ℕ)) = ∑' n : ℕ, C ((n+1:ℕ):ℤ) :=
    (e.tsum_eq (fun n : ℕ+ ↦ C (n:ℕ))).symm
  have hT := tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hAll.summable
  rw [hAll.tsum_eq,hZero,zero_add,hReindex] at hT
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hT
  have hMode (n : ℕ) : (unitIntervalPeriodicCoordinate n false f)^2 +
      (unitIntervalPeriodicCoordinate n true f)^2 = 2*C ((n+1:ℕ):ℤ) := by
    rw [hC,unitIntervalPeriodicCoordinate_eq_integral,unitIntervalPeriodicCoordinate_eq_integral]
    have hc : (((n+1:ℕ):ℤ):ℝ) = (n:ℝ)+1 := by exact_mod_cast rfl
    simp only [mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),projectedFourierIntegral,
      unitIntervalPeriodicWave_false,unitIntervalPeriodicWave_true,unitIntervalPeriodicFrequency,hc]
    ring
  simp only [hMode]
  have hInj : Injective (fun n : ℕ ↦ ((n+1:ℕ):ℤ)) := by
    intro m n h
    exact Nat.succ_injective (Int.ofNat_inj.mp h)
  have hPos : Summable (fun n : ℕ ↦ C ((n+1:ℕ):ℤ)) := hAll.summable.comp_injective hInj
  have h := hPos.hasSum.mul_left 2
  rw [← hT] at h
  exact h

theorem unitIntervalPeriodicCoordinate_centeredPath (n : ℕ) (b : Bool) (f : C(unitInterval, ℝ)) :
    unitIntervalPeriodicCoordinate n b (unitIntervalCenteredPath f) =
      unitIntervalPeriodicCoordinate n b f := by
  let L := unitIntervalPeriodicCoordinate n b
  have hOne : L 1 = 0 := by
    rw [show L 1 = unitIntervalPeriodicCoordinate n b 1 from rfl,
      unitIntervalPeriodicCoordinate_eq_integral]
    simp only [ContinuousMap.one_apply,one_mul,integral_unitIntervalPeriodicWave,mul_zero]
  have he : unitIntervalCenteredPath f = f - unitIntervalPathMean f • (1 : C(unitInterval, ℝ)) := by
    ext t
    simp [unitIntervalCenteredPath_apply]
  change L (unitIntervalCenteredPath f) = L f
  simp [he,map_sub,map_smul,hOne]

theorem hasSum_centeredPath_energy_of_periodicCoordinates (f : C(unitInterval, ℝ)) :
    HasSum (fun n : ℕ ↦ (unitIntervalPeriodicCoordinate n false f)^2 +
      (unitIntervalPeriodicCoordinate n true f)^2) (unitIntervalPathEnergy (unitIntervalCenteredPath f)) := by
  simpa only [unitIntervalPeriodicCoordinate_centeredPath]
    using hasSum_unitIntervalPeriodicCoordinate_sq (unitIntervalCenteredPath f)
      (unitIntervalPathMean_centeredPath_eq_zero f)

end NHBandPoisson
