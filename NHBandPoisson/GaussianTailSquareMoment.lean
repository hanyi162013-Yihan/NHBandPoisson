module

public import NHBandPoisson.NonnegativeTailMomentConvergence

/-! A uniform Gaussian tail bounds an exponential moment of
the square of a nonnegative observable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_integral_exp_sq_le_of_gaussianTail
    {c C x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 ≤ x₀) :
    ∃ K > (0:ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ},
      AEMeasurable X μ → (0 ≤ᵐ[μ] X) →
      (∀ x ≥ x₀, μ.real {v | x < X v} ≤ C*Real.exp (-c*x^2)) →
      Integrable (fun v ↦ Real.exp ((c/2)*(X v)^2)) μ ∧
        (∫ v, Real.exp ((c/2)*(X v)^2) ∂μ) ≤ K := by
  let T := Real.exp ((c/2)*x₀^2)
  let B := max C (T^2)
  let G := inverseSquareTailMajorant B
  let M := ∫ t in Ioi (0:ℝ), G t
  have hGI : IntegrableOn G (Ioi 0) := integrableOn_inverseSquareTailMajorant B
  refine ⟨1+|M|,by positivity,?_⟩
  intro Ω _ μ _ X hX hX₀ hTail
  let Y (v : Ω) := Real.exp ((c/2)*(X v)^2)
  have hY : AEMeasurable Y μ := Real.measurable_exp.comp_aemeasurable ((hX.pow_const 2).const_mul _)
  have hY₀ : 0 ≤ᵐ[μ] Y := ae_of_all _ fun _ ↦ Real.exp_nonneg _
  have hBound (t : ℝ) (ht : 0 < t) : μ.real {v | t < Y v} ≤ G t := by
    by_cases ht₁ : t ≤ 1
    · simp [G,inverseSquareTailMajorant,ht₁]
    rw [show G t = B/t^2 by simp [G,inverseSquareTailMajorant,ht₁]]
    by_cases htT : t ≤ T
    · refine measureReal_le_one.trans ((le_div_iff₀ (sq_pos_of_pos ht)).mpr ?_)
      rw [one_mul]
      exact (pow_le_pow_left₀ ht.le htT 2).trans (le_max_right _ _)
    let x := Real.sqrt (Real.log t/(c/2))
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hLog : 0 ≤ Real.log t := Real.log_nonneg (le_of_not_ge ht₁)
    have hSq : x^2 = Real.log t/(c/2) := Real.sq_sqrt (div_nonneg hLog (by positivity))
    have hEq : (c/2)*x^2 = Real.log t := by rw [hSq]; field_simp [hc.ne']
    have hxT : x₀ ≤ x := by
      apply (sq_le_sq₀ hx₀ hx).mp
      apply (le_of_mul_le_mul_left · (by positivity : 0 < c/2))
      rw [hEq]
      exact Real.log_exp ((c/2)*x₀^2) ▸ Real.log_le_log (Real.exp_pos _) (le_of_not_ge htT)
    have hSets : μ.real {v | t < Y v} = μ.real {v | x < X v} := by
      apply measureReal_congr
      filter_upwards [hX₀] with v hv
      apply propext
      change t < Real.exp ((c/2)*(X v)^2) ↔ x < X v
      rw [← Real.exp_log ht,Real.exp_lt_exp,← hEq,
        mul_lt_mul_iff_right₀ (by positivity : 0 < c/2),sq_lt_sq₀ hx hv]
    have hExp : Real.exp (-c*x^2) = 1/t^2 := by
      rw [show -c*x^2 = -(2*((c/2)*x^2)) by ring,hEq,Real.exp_neg,
        show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log ht,one_div]
    rw [hSets]
    refine (hTail x hxT).trans ?_
    rw [hExp,mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg t)
  have hI := integrable_of_nonnegative_tail_le μ hY hY₀ hGI hBound
  refine ⟨hI,?_⟩
  change (∫ v, Y v ∂μ) ≤ 1+|M|
  rw [hI.integral_eq_integral_meas_lt hY₀]
  let S (t : ℝ) := μ.real {v | t < Y v}
  have hAnti : Antitone (fun t : ℝ ↦ μ {v | t < Y v}) :=
    fun _ _ h ↦ measure_mono (fun _ hf ↦ h.trans_lt hf)
  have hS : Measurable S := hAnti.measurable.ennreal_toReal
  have hDom : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖S t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hBound t ht
  have hSI : IntegrableOn S (Ioi 0) := hGI.mono' hS.aestronglyMeasurable hDom
  have hLe : (∫ t in Ioi (0:ℝ), S t) ≤ M := by
    refine integral_mono_ae hSI hGI (hDom.mono fun t ht ↦ ?_)
    rwa [Real.norm_of_nonneg measureReal_nonneg] at ht
  linarith [le_abs_self M]

end NHBandPoisson
