module

public import NHBandPoisson.CircleMassFourierRotation
public import NHBandPoisson.CriticalRingExpectedMassCovariance

/-! Parseval's identity decomposes the expected participation gap
into the expected energies of the centered circle Fourier modes. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integral_comp_ringPeriodicPath_eq
    (f : C(unitInterval, ℝ)) (hf : f 1 = f 0) (G : ℝ → ℝ) :
    (∫ t : UnitAddCircle, G (ringPeriodicPath f t) ∂haarAddCircle) =
      ∫ t, G (f (projIcc 0 1 zero_le_one t)) ∂unitIntervalUniformReal := by
  rw [integral_haarAddCircle,inv_one,one_smul,← UnitAddCircle.integral_preimage 0,zero_add]
  change (∫ t in Ioc (0:ℝ) 1, G (ringPeriodicPath f (t:UnitAddCircle))) =
    ∫ t in Icc (0:ℝ) 1, G (f (projIcc 0 1 zero_le_one t))
  rw [← integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ico]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
  change G (ringPeriodicPathEval f (t:UnitAddCircle)) = G (f (projIcc 0 1 zero_le_one t))
  rw [ringPeriodicPathEval_coe ht,hf,sub_self,mul_zero,sub_zero,projIcc_of_mem _ ⟨ht.1,ht.2.le⟩]

theorem integral_ringPeriodicPath_eq_unitIntervalPathMean
    (f : C(unitInterval, ℝ)) (hf : f 1 = f 0) :
    (∫ t : UnitAddCircle, ringPeriodicPath f t ∂haarAddCircle) = unitIntervalPathMean f := by
  rw [unitIntervalPathMean_eq_integral]
  exact integral_comp_ringPeriodicPath_eq f hf id

def circleMassEnergy (f : C(UnitAddCircle, ℝ)) : ℝ :=
  ∫ t : UnitAddCircle, (f t-1)^2 ∂haarAddCircle

theorem circleMassEnergy_nonneg (f : C(UnitAddCircle, ℝ)) : 0 ≤ circleMassEnergy f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem hasSum_sq_circleMassFourierCoordinate (f : C(UnitAddCircle, ℝ)) :
    HasSum (fun n : ℤ ↦ ‖circleMassFourierCoordinate n f‖^2) (circleMassEnergy f) := by
  let G : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ ((f t-1:ℝ):ℂ),Complex.continuous_ofReal.comp (f.continuous.sub continuous_const)⟩
  let H := ContinuousMap.toLp 2 (haarAddCircle (T := 1)) ℂ G
  have h := hasSum_sq_fourierCoeff H
  have hI : (∫ t : UnitAddCircle, ‖H t‖^2 ∂haarAddCircle) = circleMassEnergy f := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun (haarAddCircle (T := 1)) G] with t ht
    change H t = G t at ht
    rw [ht]
    change ‖((f t-1:ℝ):ℂ)‖^2 = (f t-1)^2
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hI] at h
  have he (n : ℤ) : fourierCoeff H n = circleMassFourierCoordinate n f :=
    fourierCoeff_toLp G n
  simpa only [he] using h

theorem circleMassFourierCoordinate_zero_of_mean_one {f : C(UnitAddCircle, ℝ)}
    (hf : (∫ t : UnitAddCircle, f t ∂haarAddCircle) = 1) :
    circleMassFourierCoordinate 0 f = 0 := by
  unfold circleMassFourierCoordinate fourierCoeff
  simp only [neg_zero,fourier_zero,one_smul]
  rw [integral_complex_ofReal (f := fun (t : UnitAddCircle) ↦ f t-1),integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _),hf,integral_const,probReal_univ,one_smul,sub_self,Complex.ofReal_zero]

theorem hasSum_integral_sq_circleMassFourierCoordinate
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(UnitAddCircle, ℝ))) :
    HasSum (fun n : ℤ ↦ ∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂(R : Measure C(UnitAddCircle, ℝ)))
      (∫ f, circleMassEnergy f ∂(R : Measure C(UnitAddCircle, ℝ))) := by
  let X := C(UnitAddCircle, ℝ)
  let μ := (R : Measure X)
  let F (n : ℤ) (f : X) := ‖circleMassFourierCoordinate n f‖^2
  have hF (n : ℤ) : Continuous (F n) := (continuous_circleMassFourierCoordinate n).norm.pow 2
  have hSum (f : X) : HasSum (fun n ↦ F n f) (circleMassEnergy f) :=
    hasSum_sq_circleMassFourierCoordinate f
  have hEnergyDom (f : X) : circleMassEnergy f ≤ 2*(‖f‖^2+1) := by
    let H (t : UnitAddCircle) := (f t-1)^2
    have hH : Integrable H haarAddCircle :=
      ((f.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono hH (integrable_const (2*(‖f‖^2+1))) fun t ↦ ?_).trans_eq ?_
    · have h : ‖f t-(1:ℝ)‖ ≤ ‖f‖+1 := (norm_sub_le (f t) (1:ℝ)).trans (by
        rw [norm_one]
        exact add_le_add (ContinuousMap.norm_coe_le_norm f t) le_rfl)
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [Real.norm_eq_abs,sq_abs] at h'
      exact h'.trans (by nlinarith [sq_nonneg (‖f‖-1)])
    · simp
  have hMeas : Measurable (fun f : X ↦ ∑' n, F n f) := Measurable.tsum (fun n ↦ (hF n).measurable)
  have hInt : Integrable (fun f : X ↦ ∑' n, F n f) μ := by
    refine ((hN.add (integrable_const 1)).const_mul 2).mono' hMeas.aestronglyMeasurable ?_
    apply ae_of_all
    intro f
    change ‖∑' n, F n f‖ ≤ 2*(‖f‖^2+1)
    rw [(hSum f).tsum_eq,Real.norm_of_nonneg (circleMassEnergy_nonneg f)]
    exact hEnergyDom f
  exact hasSum_integral_of_dominated_convergence F (fun n ↦ (hF n).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun f ↦ le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (ae_of_all _ fun f ↦ (hSum f).summable) hInt (ae_of_all _ hSum)

end NHBandPoisson
