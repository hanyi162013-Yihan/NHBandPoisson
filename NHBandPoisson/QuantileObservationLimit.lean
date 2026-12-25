module

public import NHBandPoisson.UnitIntervalInverseProfile
public import NHBandPoisson.TightContinuousPathLaws

/-! Under a tight continuous approximation to a scaled empirical
process, the inverse discrepancies at fixed levels converge to the
negative of the corresponding path evaluations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 10000000 in
theorem ae_eventually_uniform_quantileDiscrepancy_add_le_on_compact
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] (μ : Measure Ω)
    (view : I → J)
    (F : ℕ → Ω → I → unitInterval → unitInterval) (hF : ∀ n p i, Monotone (F n p i))
    (r : ℕ → Ω → I → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ i, Tendsto (fun n ↦ r n p i) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i u,
      |r n p i*((F n p i u:ℝ)-(u:ℝ))-G n p (view i) u| < ε)
    {K : Set (J → C(unitInterval, ℝ))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K →
      ∀ i t, |r n p i*((unitIntervalGeneralizedInverse (F n p i) t:ℝ)-(t:ℝ))+G n p (view i) t| ≤ ε := by
  let K' : Set C(unitInterval, ℝ) := ⋃ j : J, (fun g : J → C(unitInterval, ℝ) ↦ g j) '' K
  have hK' : IsCompact K' := isCompact_pathCoordinateUnion hK
  obtain ⟨S₀,hS₀⟩ := (hK'.image continuous_norm).bddAbove
  let M := max 0 S₀
  have hM : 0 ≤ M := le_max_left _ _
  have hNorm {f : C(unitInterval, ℝ)} (hf : f ∈ K') : ‖f‖ ≤ M :=
    (hS₀ ⟨f,hf,rfl⟩).trans (le_max_right _ _)
  obtain ⟨δ,hδ,hMod⟩ := exists_path_modulus_on_compact hK' (show 0 < ε/2 by positivity)
  filter_upwards [hRate,hApprox] with p hR hA
  have hLarge : ∀ᶠ n in atTop, ∀ i : I, (M+ε/2)/δ+1 ≤ r n p i :=
    eventually_all.mpr fun i ↦ (hR i).eventually_ge_atTop _
  filter_upwards [hA (ε/2) (by positivity),hLarge] with n hn hLn
  intro hpK
  have hpK' (j : J) : G n p j ∈ K' := mem_iUnion.mpr ⟨j,⟨G n p,hpK,rfl⟩⟩
  intro i t
  have hr : 0 < r n p i := (show 0 < (M+ε/2)/δ+1 by positivity).trans_le (hLn i)
  have hRadius : (‖G n p (view i)‖+ε/2)/(r n p i) < δ := by
    have hR : (‖G n p (view i)‖+ε/2)/δ < r n p i := by
      refine ((div_le_div_of_nonneg_right (add_le_add_left (hNorm (hpK' (view i))) _) hδ.le).trans_lt ?_)
      linarith [hLn i]
    exact (div_lt_iff₀ hr).mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hR)
  have hMod' (u v : unitInterval) (huv : |(u:ℝ)-(v:ℝ)| ≤ (‖G n p (view i)‖+ε/2)/(r n p i)) :
      |G n p (view i) u-G n p (view i) v| ≤ ε/2 := (hMod (G n p (view i)) (hpK' (view i)) u v (huv.trans_lt hRadius)).le
  have hInv := abs_scaled_unitIntervalGeneralizedInverse_add_path_le (hF n p i)
    (hEnd n p (view i)).1 (hEnd n p (view i)).2 hr (by positivity : 0 ≤ ε/2) (fun u ↦ (hn i u).le) hMod' t
  exact hInv.trans_eq (by ring)

set_option maxHeartbeats 11000000 in
theorem tendsto_quantileObservationLaw_of_tight_path_approximation
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : I → unitInterval) (view : I → J)
    (F : ℕ → Ω → I → unitInterval → unitInterval) (hF : ∀ n p i, Monotone (F n p i))
    (r : ℕ → Ω → I → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ i, Tendsto (fun n ↦ r n p i) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i u,
      |r n p i*((F n p i u:ℝ)-(u:ℝ))-G n p (view i) u| < ε)
    (hY : ∀ n, Measurable (fun p i ↦
      r n p i*((unitIntervalGeneralizedInverse (F n p i) (t i):ℝ)-(t i:ℝ))))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (hY n)) atTop
      (𝓝 (Q.map (fun f i ↦ -f (view i) (t i)))) := by
  let T (f : J → C(unitInterval, ℝ)) (i : I) := -f (view i) (t i)
  let X (n : ℕ) := T ∘ G n
  let Y (n : ℕ) (p : Ω) (i : I) :=
    r n p i*((unitIntervalGeneralizedInverse (F n p i) (t i):ℝ)-(t i:ℝ))
  have hT : Continuous T := continuous_pi fun i ↦ ((continuous_eval_const (t i)).comp (continuous_apply (view i))).neg
  have hX (n : ℕ) : Measurable (X n) := hT.measurable.comp (hG n)
  have hXLaw : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (Q.map T)) := by
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (G n)).map T = μ.map (X n)
    rw [Measure.map_map hT.measurable (hG n)]
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ) hX hY hXLaw ?_
  intro ε hε
  let B (n : ℕ) := {p | ε < dist (X n p) (Y n p)}
  refine tendsto_measureReal_of_ae_eventually_avoids_on_tight_paths μ G hG hLaw B
    (fun n ↦ measurableSet_lt measurable_const ((hX n).dist (hY n))) ?_
  intro K hK
  filter_upwards [ae_eventually_uniform_quantileDiscrepancy_add_le_on_compact μ
    view F hF r G hEnd hRate hApprox hK hε] with p hp
  filter_upwards [hp] with n hn hk
  have hD : dist (X n p) (Y n p) ≤ ε := by
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    rw [dist_comm,Real.dist_eq]
    change |Y n p i-(-G n p (view i) (t i))| ≤ ε
    rw [sub_neg_eq_add]
    exact hn hk i (t i)
  exact fun hB ↦ (show ε < dist (X n p) (Y n p) from hB).not_ge hD

end NHBandPoisson
