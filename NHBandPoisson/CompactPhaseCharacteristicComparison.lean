module

public import NHBandPoisson.BoundedVaryingMeanConvergence
public import NHBandPoisson.CharacteristicFunctionL2Comparison
public import NHBandPoisson.CompactCharacteristicCovarianceTests

/-! First-moment phase errors and rare changes of cutoff control the
characteristic marks used in compact observation covariances. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

def compactPhaseCharacter (ξ x : ℝ) : ℂ := Complex.exp (Complex.I*(↑(ξ*x):ℂ))

theorem measurable_compactPhaseCharacter (ξ : ℝ) : Measurable (compactPhaseCharacter ξ) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)))

theorem norm_compactPhaseCharacter (ξ x : ℝ) : ‖compactPhaseCharacter ξ x‖=1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem norm_compactPhaseCharacter_sub_le (ξ x y : ℝ) :
    ‖compactPhaseCharacter ξ x-compactPhaseCharacter ξ y‖≤(2*|ξ|)*|x-y| := by
  have h := norm_exp_mul_I_sub_le (ξ*x) (ξ*y)
  have hEq : |ξ*x-ξ*y|=|ξ| * |x-y| := by rw [← mul_sub,abs_mul]
  simpa only [compactPhaseCharacter,mul_comm Complex.I,hEq,mul_assoc] using h

theorem integrable_norm_compactPhaseCharacter_sub
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℝ) {F H : X→ℝ} (hF : Measurable F) (hH : Measurable H) :
    Integrable (fun x ↦ ‖compactPhaseCharacter ξ (F x)-compactPhaseCharacter ξ (H x)‖) μ := by
  have hm : Measurable (fun x ↦ ‖compactPhaseCharacter ξ (F x)-compactPhaseCharacter ξ (H x)‖) :=
    (((measurable_compactPhaseCharacter ξ).comp hF).sub ((measurable_compactPhaseCharacter ξ).comp hH)).norm
  refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans_eq (by simp only [norm_compactPhaseCharacter,one_add_one_eq_two])

theorem integral_norm_compactPhaseCharacter_sub_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℝ) {F H : X→ℝ} (hF : Measurable F) (hH : Measurable H)
    (hD : Integrable (fun x ↦ |F x-H x|) μ) :
    (∫ x,‖compactPhaseCharacter ξ (F x)-compactPhaseCharacter ξ (H x)‖ ∂μ)≤
      (2*|ξ|)*∫ x,|F x-H x| ∂μ := by
  have hI := integrable_norm_compactPhaseCharacter_sub μ ξ hF hH
  rw [← integral_const_mul]
  exact integral_mono hI (hD.const_mul _) (fun x ↦ norm_compactPhaseCharacter_sub_le ξ (F x) (H x))

theorem tendsto_integral_norm_compactPhaseCharacter_sub_zero_of_diff_measure
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,Measure (X n))
    [∀ n,IsProbabilityMeasure (μ n)] (ξ : ℝ) (F H : ∀ n,X n→ℝ)
    (hF : ∀ n,Measurable (F n)) (hH : ∀ n,Measurable (H n))
    (h : Tendsto (fun n ↦ μ n {x | F n x≠H n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖compactPhaseCharacter ξ (F n x)-compactPhaseCharacter ξ (H n x)‖ ∂μ n)
      atTop (𝓝 0) := by
  apply tendsto_integral_of_bounded_nonnegative_tails_zero μ _
    (fun n ↦ (((measurable_compactPhaseCharacter ξ).comp (hF n)).sub
      ((measurable_compactPhaseCharacter ξ).comp (hH n))).norm) 2
  · intro n x
    refine ⟨norm_nonneg _,(norm_sub_le (compactPhaseCharacter ξ (F n x))
      (compactPhaseCharacter ξ (H n x))).trans_eq ?_⟩
    simp only [norm_compactPhaseCharacter,one_add_one_eq_two]
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
    intro x hx hEq
    change ε≤‖compactPhaseCharacter ξ (F n x)-compactPhaseCharacter ξ (H n x)‖ at hx
    rw [hEq,sub_self,norm_zero] at hx
    exact (not_lt_of_ge hx) hε

end NHBandPoisson
