module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Transferring vanishing events on one factor also transfers joint
events when the other factor is an independent probability law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_prod_apply_zero_of_marginal_event_transfer
    {Ω Ω' : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSpace (Ω' n)]
    (ν : ∀ n,Measure (Ω n)) (P Q : ∀ n,Measure (Ω' n))
    [∀ n,IsProbabilityMeasure (ν n)] [∀ n,SFinite (P n)] [∀ n,SFinite (Q n)]
    (hQ : ∀ᶠ n in atTop,Q n univ≤1)
    (hTransfer : ∀ S : ∀ n,Set (Ω' n), Tendsto (fun n ↦ P n (S n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ Q n (S n)) atTop (𝓝 0))
    (E : ∀ n,Set (Ω n×Ω' n)) (hE : ∀ n,MeasurableSet (E n))
    (h₀ : Tendsto (fun n ↦ ((ν n).prod (P n)) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((ν n).prod (Q n)) (E n)) atTop (𝓝 0) := by
  let F n (x : Ω' n) := ν n ((fun y ↦ (y,x)) ⁻¹' E n)
  have hF (n : ℕ) : Measurable (F n) := measurable_measure_prodMk_right (hE n)
  have hB (n : ℕ) (x : Ω' n) : F n x≤1 := (measure_mono (subset_univ _)).trans_eq (measure_univ : ν n univ=1)
  have hP₀ : Tendsto (fun n ↦ ∫⁻ x,F n x ∂P n) atTop (𝓝 0) := by
    refine h₀.congr fun n ↦ ?_
    exact Measure.prod_apply_symm (hE n)
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  have hδTop : δ≠⊤ := ne_of_lt (hδε.trans_le le_top)
  let A n : Set (Ω' n) := {x | δ≤F n x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (hF n)
  have hSmall : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const hP₀ (Or.inr hδ.ne')
    simp only [ENNReal.zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ zero_le)
      (.of_forall fun n ↦ meas_ge_le_lintegral_div (hF n).aemeasurable hδ.ne' hδTop)
  have hT := hTransfer A hSmall
  have hUpper : Tendsto (fun n ↦ δ+Q n (A n)) atTop (𝓝 δ) := by
    simpa only [add_zero] using tendsto_const_nhds.add hT
  filter_upwards [hQ,hUpper.eventually_lt_const hδε] with n hn hLimit
  refine le_of_lt ((show ((ν n).prod (Q n)) (E n)≤δ+Q n (A n) from ?_).trans_lt hLimit)
  rw [Measure.prod_apply_symm (hE n),← lintegral_add_compl _ (hA n)]
  have hYes : (∫⁻ x in A n,F n x ∂Q n)≤Q n (A n) := by
    exact (lintegral_mono (hB n)).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ,one_mul])
  have hNo : (∫⁻ x in (A n)ᶜ,F n x ∂Q n)≤δ := by
    calc
      _ ≤ ∫⁻ _ in (A n)ᶜ,δ ∂Q n := setLIntegral_mono' (hA n).compl fun x hx ↦ (lt_of_not_ge (show ¬δ≤F n x from hx)).le
      _ = δ*Q n ((A n)ᶜ) := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ δ*1 := mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans hn)
      _ = δ := mul_one _
  exact (add_le_add hYes hNo).trans_eq (add_comm _ _)

end NHBandPoisson
