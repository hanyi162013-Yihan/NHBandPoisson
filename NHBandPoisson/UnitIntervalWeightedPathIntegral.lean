module

public import NHBandPoisson.UnitIntervalProfileEnergy

/-! Integrating a path against a continuous weight is a bounded linear functional. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson

def unitIntervalPathProductIntegral (f g : C(unitInterval, ℝ)) : ℝ :=
  ∫ x, f (projIcc 0 1 zero_le_one x)*g (projIcc 0 1 zero_le_one x) ∂unitIntervalUniformReal

theorem integrable_unitIntervalPathProduct (f g : C(unitInterval, ℝ)) :
    Integrable (fun x ↦ f (projIcc 0 1 zero_le_one x)*g (projIcc 0 1 zero_le_one x)) unitIntervalUniformReal := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hP : Continuous P := continuous_projIcc
  refine ⟨((f.continuous.comp hP).mul (g.continuous.comp hP)).measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C:=‖f‖*‖g‖) ?_⟩
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm (P t)) (g.norm_coe_le_norm (P t)) (norm_nonneg _) (norm_nonneg _)

theorem unitIntervalPathEnergy_add_smul (f g : C(unitInterval, ℝ)) (u : ℝ) :
    unitIntervalPathEnergy (f+u • g) =
      unitIntervalPathEnergy f+(2*u)*unitIntervalPathProductIntegral f g+u^2*unitIntervalPathEnergy g := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hff : Integrable (fun x ↦ (f (P x))^2) unitIntervalUniformReal := by
    simpa only [pow_two] using integrable_unitIntervalPathProduct f f
  have hgg : Integrable (fun x ↦ (g (P x))^2) unitIntervalUniformReal := by
    simpa only [pow_two] using integrable_unitIntervalPathProduct g g
  have hfg : Integrable (fun x ↦ (2*u)*(f (P x)*g (P x))) unitIntervalUniformReal :=
    (integrable_unitIntervalPathProduct f g).const_mul (2*u)
  change (∫ x, (f (P x)+u*g (P x))^2 ∂unitIntervalUniformReal) = _
  have he (x : ℝ) : (f (P x)+u*g (P x))^2 =
      ((f (P x))^2+(2*u)*(f (P x)*g (P x)))+u^2*(g (P x))^2 := by ring
  simp_rw [he]
  calc
    _ = (∫ x, (f (P x))^2+(2*u)*(f (P x)*g (P x)) ∂unitIntervalUniformReal)+
        (∫ x, u^2*(g (P x))^2 ∂unitIntervalUniformReal) :=
      integral_add (hff.add hfg) (hgg.const_mul _)
    _ = ((∫ x, (f (P x))^2 ∂unitIntervalUniformReal)+
        (∫ x, (2*u)*(f (P x)*g (P x)) ∂unitIntervalUniformReal))+
        (∫ x, u^2*(g (P x))^2 ∂unitIntervalUniformReal) :=
      congrArg (·+_) (integral_add hff hfg)
    _ = _ := by rw [integral_const_mul,integral_const_mul]; rfl

theorem norm_unitIntervalPathProductIntegral_le (f w : C(unitInterval, ℝ)) :
    ‖unitIntervalPathProductIntegral f w‖ ≤ ‖w‖*‖f‖ := by
  have h : ∀ᵐ t ∂unitIntervalUniformReal,
      ‖f (projIcc 0 1 zero_le_one t)*w (projIcc 0 1 zero_le_one t)‖ ≤ ‖w‖*‖f‖ := by
    filter_upwards with t
    rw [norm_mul,mul_comm ‖w‖ ‖f‖]
    exact mul_le_mul (f.norm_coe_le_norm _) (w.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  simpa only [unitIntervalPathProductIntegral,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using norm_integral_le_of_norm_le_const h

def unitIntervalWeightedPathIntegralCLM (w : C(unitInterval, ℝ)) : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  (show C(unitInterval, ℝ) →ₗ[ℝ] ℝ from
    { toFun := fun f ↦ unitIntervalPathProductIntegral f w
      map_add' := by
        intro f g
        unfold unitIntervalPathProductIntegral
        simpa only [ContinuousMap.add_apply,add_mul] using
          integral_add (integrable_unitIntervalPathProduct f w) (integrable_unitIntervalPathProduct g w)
      map_smul' := by
        intro a f
        unfold unitIntervalPathProductIntegral
        simpa only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc] using
          integral_const_mul a (fun t ↦ f (projIcc 0 1 zero_le_one t)*w (projIcc 0 1 zero_le_one t)) }).mkContinuous
    ‖w‖ fun f ↦ by
      change ‖unitIntervalPathProductIntegral f w‖ ≤ ‖w‖*‖f‖
      exact norm_unitIntervalPathProductIntegral_le f w

@[simp] theorem unitIntervalWeightedPathIntegralCLM_apply (w f : C(unitInterval, ℝ)) :
    unitIntervalWeightedPathIntegralCLM w f = unitIntervalPathProductIntegral f w := rfl

end NHBandPoisson
