module

public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! Agreement of compact decoders on a small-step chart transports
weighted tightness when its complement has vanishing mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem exists_crossoverCompactWeightedTightness_of_chart_agreement
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : ∀ n,Measure (Ω n)) (f g : ∀ n,Ω n→X) (hf : ∀ n,Measurable (f n))
    (hg : ∀ n,Measurable (g n)) (A : ∀ n,Set (Ω n)) (hA : ∀ n,MeasurableSet (A n))
    (w v : ∀ n,Ω n→ℝ) (hw : ∀ n x,0≤w n x) (hv : ∀ n x,0≤v n x)
    (hEq : ∀ n x,x∈A n → f n x=g n x ∧ w n x=v n x)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (μ n) ∧ Integrable (v n) (μ n))
    (hOff : Tendsto (fun n ↦ ∫ x in (A n)ᶜ,w n x ∂μ n) atTop (𝓝 0))
    (hV : ∀ ε>0,∃ K : Set X,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ x in (g n) ⁻¹' Kᶜ,v n x ∂μ n)≤ε) :
    ∀ ε>0,∃ K : Set X,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ x in (f n) ⁻¹' Kᶜ,w n x ∂μ n)≤ε := by
  intro ε hε
  obtain ⟨K,hK,hK₀⟩ := hV (ε/2) (half_pos hε)
  refine ⟨K,hK,?_⟩
  filter_upwards [hI,hK₀,hOff.eventually_le_const (half_pos hε)] with n hn hMain hExit
  let S := (f n) ⁻¹' Kᶜ
  let T := (g n) ⁻¹' Kᶜ
  have hs : MeasurableSet S := (hf n) hK.isClosed.measurableSet.compl
  have ht : MeasurableSet T := (hg n) hK.isClosed.measurableSet.compl
  have hSub : S∩A n⊆T := fun x hx ↦ by
    rcases hx with ⟨h₁,h₂⟩
    change f n x∈Kᶜ at h₁
    change g n x∈Kᶜ
    rwa [← (hEq n x h₂).1]
  have hLeft : (∫ x in S∩A n,w n x ∂μ n)≤ε/2 := by
    rw [setIntegral_congr_fun (hs.inter (hA n)) (fun x hx ↦ (hEq n x hx.2).2)]
    exact (setIntegral_mono_set hn.2.integrableOn (.of_forall (hv n)) (.of_forall hSub)).trans hMain
  have hRight : (∫ x in S\A n,w n x ∂μ n)≤ε/2 := by
    have hSub' : S\A n⊆(A n)ᶜ := fun _ hx ↦ hx.2
    exact (setIntegral_mono_set hn.1.integrableOn (.of_forall (hw n)) (.of_forall hSub')).trans hExit
  have hSplit := integral_inter_add_sdiff (hA n) (show IntegrableOn (w n) S (μ n) from hn.1.integrableOn)
  change (∫ x in S,w n x ∂μ n)≤ε
  rw [← hSplit]
  linarith only [hLeft,hRight]

end NHBandPoisson
