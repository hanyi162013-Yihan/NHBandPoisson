module

public import NHBandPoisson.CrossoverArcRestrictionKernel

/-! Quantitative integration of the interior and cutoff terms in the
Cauchy difference formula for arc trace restriction. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_crossoverArcRestrictionKernel_cutoff_terms
    {J A B E : ℝ} (hJ : 2≤J) (hA : 0≤A) (hB : 0≤B) (hE : 0≤E)
    {F G : ℂ→ℝ≥0∞} (hF : Measurable F)
    (hInterior : ∀ z∈ball (0:ℂ) (2*J), F z≤ENNReal.ofReal A)
    (hSupport : ∀ z : ℂ, ‖z‖≤J → G z=0)
    (hCollar : ∀ z : ℂ, ‖z‖∈Ioo J (2*J) → G z≤ENNReal.ofReal (B/J*(1+‖z‖*E))) :
    (∫⁻ z in ball (0:ℂ) (2*J), ENNReal.ofReal (crossoverArcRestrictionKernel z)*(F z+G z)) ≤
      ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J) +
        B*(1/J+2*E)*(4*Real.pi*Real.log 2)) := by
  let K (z : ℂ) := ENNReal.ofReal (crossoverArcRestrictionKernel z)
  let D := ball (0:ℂ) (2*J)
  let S := {z : ℂ | ‖z‖∈Ioo J (2*J)}
  let Q := B*(1/J+2*E)
  have hK : Measurable K := ENNReal.measurable_ofReal.comp measurable_crossoverArcRestrictionKernel
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSub : S⊆D := fun z hz ↦ by simpa only [D,mem_ball,dist_zero_right] using hz.2
  have hQ : 0≤Q := by unfold Q; positivity
  have hJ₀ : 0<J := by linarith
  have hBound (z : ℂ) (hz : z∈S) : G z≤ENNReal.ofReal Q := by
    refine (hCollar z hz).trans (ENNReal.ofReal_le_ofReal ?_)
    have hz' : ‖z‖≤2*J := hz.2.le
    have h := mul_le_mul_of_nonneg_right hz' hE
    have hl : 1+‖z‖*E ≤ 1+(2*J)*E := add_le_add le_rfl h
    have hb := mul_le_mul_of_nonneg_left hl (div_nonneg hB hJ₀.le)
    refine hb.trans_eq ?_
    unfold Q
    field_simp [hJ₀.ne']
  have hMain : (∫⁻ z in D,K z*F z) ≤ ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J)) := by
    calc
      _ ≤ ∫⁻ z in D,ENNReal.ofReal A*K z := by
        apply setLIntegral_mono (measurable_const.mul hK)
        intro z hz
        change K z*F z ≤ ENNReal.ofReal A*K z
        rw [mul_comm (K z)]
        exact mul_le_mul' (hInterior z hz) le_rfl
      _ = ENNReal.ofReal A*(∫⁻ z in D,K z) := lintegral_const_mul _ hK
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hA]
        exact mul_le_mul' le_rfl (lintegral_crossoverArcRestrictionKernel_disk hJ)
  have hGinteg : (∫⁻ z in D,K z*G z) = ∫⁻ z in S,K z*G z := by
    have hEq (z : ℂ) (hz : z∈D) : K z*G z = S.indicator (fun z ↦ K z*G z) z := by
      by_cases h : z∈S
      · rw [indicator_of_mem h]
      · have hZ : ‖z‖<2*J := by simpa only [D,mem_ball,dist_zero_right] using hz
        have hz' : ‖z‖≤J := le_of_not_gt fun hJ' ↦ h ⟨hJ',hZ⟩
        rw [indicator_of_notMem h, hSupport z hz', mul_zero]
    rw [setLIntegral_congr_fun measurableSet_ball hEq, lintegral_indicator hS,
      Measure.restrict_restrict hS, inter_eq_left.mpr hSub]
  have hRim : (∫⁻ z in D,K z*G z) ≤ ENNReal.ofReal (Q*(4*Real.pi*Real.log 2)) := by
    rw [hGinteg]
    calc
      _ ≤ ∫⁻ z in S,ENNReal.ofReal Q*K z := by
        apply setLIntegral_mono (measurable_const.mul hK)
        intro z hz
        change K z*G z ≤ ENNReal.ofReal Q*K z
        rw [mul_comm (K z)]
        exact mul_le_mul' (hBound z hz) le_rfl
      _ = ENNReal.ofReal Q*(∫⁻ z in S,K z) := lintegral_const_mul _ hK
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hQ]
        exact mul_le_mul' le_rfl (lintegral_crossoverArcRestrictionKernel_shell hJ)
  have hMeas : Measurable (fun z ↦ K z*F z) := hK.mul hF
  calc
    (∫⁻ z in D,K z*(F z+G z)) = (∫⁻ z in D,K z*F z)+(∫⁻ z in D,K z*G z) := by
      simp only [mul_add]
      exact lintegral_add_left hMeas _
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J)+Q*(4*Real.pi*Real.log 2))
      rw [ENNReal.ofReal_add (by positivity [Real.log_nonneg (show 1≤J by linarith)])
        (by positivity [Real.log_nonneg (by norm_num : (1:ℝ)≤2)])]
      exact add_le_add hMain hRim

end NHBandPoisson
