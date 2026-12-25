module

public import NHBandPoisson.WeakProbabilityCouplingTail

/-! Weak convergence through successive coupled approximants, with the
approximation error taken small after the lattice limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

theorem tendsto_probabilityMeasure_map_of_coupled_approximants
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    (ν : (n : ℕ)→ProbabilityMeasure (Ω n))
    {X : (n : ℕ)→Ω n→E} {Y : ℕ→(n : ℕ)→Ω n→E}
    (hX : ∀ n,Measurable (X n)) (hY : ∀ m n,Measurable (Y m n))
    {Q : ℕ→ProbabilityMeasure E} {Q₀ : ProbabilityMeasure E}
    (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hLaw : ∀ m,Tendsto (fun n ↦ (ν n).map (Y m n)) atTop (𝓝 (Q m)))
    (hApprox : ∀ ε>0,∀ η>0,∀ᶠ m in atTop,∀ᶠ n in atTop,
      (ν n:Measure (Ω n)).real {x | ε<dist (X n x) (Y m n x)}≤η) :
    Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 Q₀) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hQ ⊢
  intro f hf hLip
  obtain ⟨B,hB⟩ := hf
  obtain ⟨K,hK⟩ := hLip
  have hB₀ : 0≤B := dist_nonneg.trans (hB (Classical.arbitrary E) (Classical.arbitrary E))
  let q (m : ℕ) := ∫ x,f x ∂(Q m:Measure E)
  let q₀ := ∫ x,f x ∂(Q₀:Measure E)
  have hq : Tendsto q atTop (𝓝 q₀) := hQ f ⟨B,hB⟩ ⟨K,hK⟩
  let I (n : ℕ) := ∫ x,f x ∂((ν n).map (X n):Measure E)
  change Tendsto I atTop (𝓝 q₀)
  rw [Metric.tendsto_nhds]
  intro t ht
  let ε := t/(8*((K:ℝ)+1))
  let η := t/(8*(B+1))
  have hε : 0<ε := by unfold ε; positivity
  have hη : 0<η := by unfold η; positivity
  have hε' : (K:ℝ)*ε≤t/8 := calc
    _ ≤ ((K:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
    _ = _ := by unfold ε; field_simp
  have hη' : B*η≤t/8 := calc
    _ ≤ (B+1)*η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
    _ = _ := by unfold η; field_simp
  have hSmall : ∀ᶠ m in atTop,dist (q m) q₀<t/4 :=
    Metric.tendsto_nhds.mp hq _ (by positivity)
  obtain ⟨m,hm,hTail⟩ := (hSmall.and (hApprox ε hε η hη)).exists
  let J (n : ℕ) := ∫ x,f x ∂((ν n).map (Y m n):Measure E)
  have hJ : Tendsto J atTop (𝓝 (q m)) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hLaw m)) f ⟨B,hB⟩ ⟨K,hK⟩
  filter_upwards [hTail,Metric.tendsto_nhds.mp hJ (t/4) (by positivity)] with n hn hn'
  have hError : dist (I n) (J n)≤(K:ℝ)*ε+B*η :=
    (dist_integral_map_le_of_lipschitz_coupling_tail (ν n) (hX n) (hY m n) f hB hK hε.le).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hn hB₀) _)
  have hD := (dist_triangle (I n) (J n) q₀).trans (add_le_add le_rfl (dist_triangle (J n) (q m) q₀))
  linarith only [hD,hError,hε',hη',hm,hn',ht]

end NHBandPoisson
