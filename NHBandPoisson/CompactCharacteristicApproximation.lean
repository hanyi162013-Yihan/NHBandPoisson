module

public import NHBandPoisson.CompactCharacteristicCovarianceTests

/-! A sequence of approximants with arbitrarily small eventual mean
errors transfers characteristic factorization to the original readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 17000000 in
theorem tendsto_compactCharacteristicCovariance_of_small_errors
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
    {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : ∀ n,Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)]
    (u : ∀ n,X n→G) (c : ∀ n,X n→ℂ)
    (hu : ∀ n,Measurable (u n)) (hc : ∀ n,Measurable (c n)) (hc₁ : ∀ n x,‖c n x‖≤1)
    (g : C(G,ℂ))
    (hApprox : ∀ e>0,∃ (v : ∀ n,X n→G) (d : ∀ n,X n→ℂ)
      (hv : ∀ n,Measurable (v n)) (hd : ∀ n,Measurable (d n)) (hd₁ : ∀ n x,‖d n x‖≤1),
        (∀ᶠ n in atTop,(∫ x,‖g (u n x)-g (v n x)‖ ∂μ n)≤e ∧ (∫ x,‖c n x-d n x‖ ∂μ n)≤e) ∧
        Tendsto (fun n ↦ compactCharacteristicCovarianceCLM (μ n) (hv n) (hd n) (hd₁ n) g) atTop (𝓝 0)) :
    Tendsto (fun n ↦ compactCharacteristicCovarianceCLM (μ n) (hu n) (hc n) (hc₁ n) g) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 4+4*‖g‖
  have hK : 0<K := by unfold K; positivity
  let e := ε/K
  have he : 0<e := div_pos hε hK
  obtain ⟨v,d,hv,hd,hd₁,hErr,hCov⟩ := hApprox e he
  have hSmall := (Metric.tendsto_nhds.mp hCov) (ε/2) (half_pos hε)
  filter_upwards [hErr,hSmall] with n hn hSmallₙ
  let A := compactCharacteristicCovarianceCLM (μ n) (hu n) (hc n) (hc₁ n) g
  let B := compactCharacteristicCovarianceCLM (μ n) (hv n) (hc n) (hc₁ n) g
  let D := compactCharacteristicCovarianceCLM (μ n) (hv n) (hd n) (hd₁ n) g
  have hAB : ‖A-B‖≤2*e :=
    (norm_compactCharacteristicCovarianceCLM_sub_le_integral (μ n) (hu n) (hv n) (hc n) (hc₁ n) g).trans
      (mul_le_mul_of_nonneg_left hn.1 (by norm_num))
  have hBD : ‖B-D‖≤2*‖g‖*e :=
    (norm_compactCharacteristicCovarianceCLM_mark_sub_le_integral (μ n) (hv n) (hc n) (hd n)
      (hc₁ n) (hd₁ n) g).trans (mul_le_mul_of_nonneg_left hn.2 (by positivity))
  have hE : 2*e+2*‖g‖*e=ε/2 := by
    calc
      _ = (K*e)/2 := by unfold K; ring
      _ = _ := by
        rw [show K*e=ε by dsimp only [e]; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hK.ne']]
  rw [dist_zero_right] at hSmallₙ ⊢
  change ‖A‖<ε
  rw [show A=(A-B)+(B-D)+D by ring]
  refine (norm_add_le _ _).trans_lt ?_
  have hh := (norm_add_le (A-B) (B-D)).trans (add_le_add hAB hBD)
  exact ((add_lt_add_of_le_of_lt (hh.trans_eq hE) hSmallₙ).trans_eq (add_halves ε))

end NHBandPoisson
