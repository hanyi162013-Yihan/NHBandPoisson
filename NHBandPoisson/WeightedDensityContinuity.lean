module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Continuity of the total mass of nonnegative pointwise continuous densities
also gives continuity after testing against a bounded measurable function. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem continuous_lintegral_density_mul_of_le_one_varying
    {Z X : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] [MeasurableSpace X]
    (μ : Measure X) {D F : Z → X → ℝ≥0∞}
    (hD : ∀ z,Measurable (D z)) (hCont : ∀ x,Continuous (fun z ↦ D z x))
    (hMass : Continuous (fun z ↦ ∫⁻ x,D z x ∂μ)) (hFin : ∀ z,(∫⁻ x,D z x ∂μ)≠⊤)
    (hF : ∀ z,Measurable (F z)) (hFCont : ∀ x,Continuous (fun z ↦ F z x))
    (hBound : ∀ z x,F z x≤1) :
    Continuous (fun z ↦ ∫⁻ x,D z x*F z x ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  let L (w : Z) (x : X) := min (D w x) (D z x)
  have hL (w : Z) : Measurable (L w) := (hD w).min (hD z)
  have hLF (w : Z) : Measurable (fun x ↦ L w x*F w x) := (hL w).mul (hF w)
  have hPoint (x : X) : Tendsto (fun w ↦ L w x) (𝓝 z) (𝓝 (D z x)) := by
    have hc : Continuous (fun _ : Z ↦ D z x) := continuous_const
    simpa only [min_self] using ((hCont x).min hc).tendsto z
  have hM : Tendsto (fun w ↦ ∫⁻ x,L w x ∂μ) (𝓝 z) (𝓝 (∫⁻ x,D z x ∂μ)) := by
    exact tendsto_lintegral_filter_of_dominated_convergence (D z)
      (Eventually.of_forall hL) (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ min_le_right ..) (hFin z)
      (ae_of_all _ hPoint)
  have hDom (w : Z) (x : X) : L w x*F w x≤D z x := by
    simpa only [mul_one] using mul_le_mul' (show L w x≤D z x from min_le_right ..) (hBound w x)
  have hMF : Tendsto (fun w ↦ ∫⁻ x,L w x*F w x ∂μ) (𝓝 z) (𝓝 (∫⁻ x,D z x*F z x ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (D z)
      (Eventually.of_forall hLF) (Eventually.of_forall fun w ↦ ae_of_all _ (hDom w)) (hFin z) ?_
    filter_upwards [ae_lt_top (hD z) (hFin z)] with x hx
    have hFtop : F z x≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hBound z x)
    exact ENNReal.Tendsto.mul (hPoint x) (Or.inr hFtop)
      ((hFCont x).tendsto z) (Or.inr hx.ne)
  have hRem : Tendsto (fun w ↦ (∫⁻ x,D w x ∂μ)-(∫⁻ x,L w x ∂μ)) (𝓝 z) (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub (hMass.tendsto z) hM (Or.inl (hFin z))
  have hUpper := hMF.add hRem
  simp only [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hMF hUpper (fun w ↦ ?_) (fun w ↦ ?_)
  · exact lintegral_mono fun x ↦ mul_le_mul' (show L w x≤D w x from min_le_left ..) le_rfl
  · have hLFin : (∫⁻ x,L w x ∂μ)≠⊤ :=
      ne_top_of_le_ne_top (hFin z) (lintegral_mono fun _ ↦ min_le_right ..)
    calc
      (∫⁻ x,D w x*F w x ∂μ) ≤ ∫⁻ x,L w x*F w x+(D w x-L w x) ∂μ := by
        apply lintegral_mono
        intro x
        have hLe : L w x≤D w x := min_le_left ..
        calc
          D w x*F w x = (L w x+(D w x-L w x))*F w x := by rw [add_comm,tsub_add_cancel_of_le hLe]
          _ ≤ L w x*F w x+(D w x-L w x) := by
            rw [add_mul]
            have hMul : (D w x-L w x)*F w x≤(D w x-L w x)*1 := mul_le_mul' le_rfl (hBound w x)
            rw [mul_one] at hMul
            exact add_le_add_right hMul _
      _ = (∫⁻ x,L w x*F w x ∂μ)+((∫⁻ x,D w x ∂μ)-(∫⁻ x,L w x ∂μ)) := by
        rw [lintegral_add_left (hLF w),lintegral_sub (hL w) hLFin (ae_of_all _ fun _ ↦ min_le_left ..)]

theorem continuous_lintegral_density_mul_of_le_one
    {Z X : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] [MeasurableSpace X]
    (μ : Measure X) {D : Z → X → ℝ≥0∞} {F : X → ℝ≥0∞}
    (hD : ∀ z,Measurable (D z)) (hCont : ∀ x,Continuous (fun z ↦ D z x))
    (hMass : Continuous (fun z ↦ ∫⁻ x,D z x ∂μ)) (hFin : ∀ z,(∫⁻ x,D z x ∂μ)≠⊤)
    (hF : Measurable F) (hBound : ∀ x,F x≤1) :
    Continuous (fun z ↦ ∫⁻ x,D z x*F x ∂μ) :=
  continuous_lintegral_density_mul_of_le_one_varying μ hD hCont hMass hFin
    (fun _ ↦ hF) (fun _ ↦ continuous_const) (fun _ ↦ hBound)

end NHBandPoisson
