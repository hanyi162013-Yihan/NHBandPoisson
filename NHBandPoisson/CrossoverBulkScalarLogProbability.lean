module

public import NHBandPoisson.CrossoverBulkNormalizedScalarFactor
public import NHBandPoisson.CrossoverBulkTraceProbability

/-! A pointwise logarithm on retained charts suffices for convergence
of the scalar factor. The logarithm need not be chosen measurably. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem tendsto_measureReal_norm_exp_sub_of_log_control
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsFiniteMeasure (μ n)]
    (f Q : ∀ n,Ω n→ℂ) (E : ∀ n,Ω n→ℝ) (A : ∀ n,Set (Ω n)) (c : ℂ)
    (hExit : Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0))
    (hQ : ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e<‖Q n x-c‖}) atTop (𝓝 0))
    (hE : ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e<E n x}) atTop (𝓝 0))
    (hLog : ∀ᶠ n in atTop,∀ x∈A n,∃ z : ℂ,f n x=Complex.exp z ∧ ‖z-Q n x‖≤E n x) :
    ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e<‖f n x-Complex.exp c‖}) atTop (𝓝 0) := by
  intro e he
  obtain ⟨b,hb,hbnd⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt e he
  let s := b/3
  have hs : 0<s := by unfold s; positivity
  let C n : Set (Ω n) := {x | s<‖Q n x-c‖}
  let D n : Set (Ω n) := {x | s<E n x}
  have h := (hExit.add (hQ s hs)).add (hE s hs)
  simp only [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h
  filter_upwards [hLog] with n hn
  refine (measureReal_mono (s₂:=(A n)ᶜ∪C n∪D n) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  intro x hx
  by_contra hOut
  have hA : x∈A n := by
    by_contra ha
    exact hOut (Or.inl (Or.inl ha))
  have hSmallQ : ‖Q n x-c‖≤s := le_of_not_gt fun h' ↦ hOut (Or.inl (Or.inr h'))
  have hSmallE : E n x≤s := le_of_not_gt fun h' ↦ hOut (Or.inr h')
  obtain ⟨z,hz,hzq⟩ := hn x hA
  have hDist : dist z c<b := by
    rw [dist_eq_norm]
    refine ((norm_sub_le_norm_sub_add_norm_sub z (Q n x) c).trans
      (add_le_add (hzq.trans hSmallE) hSmallQ)).trans_lt ?_
    unfold s
    linarith
  have hExp := hbnd hDist
  rw [dist_eq_norm,← hz] at hExp
  exact (not_lt_of_ge hExp.le) hx

end NHBandPoisson
