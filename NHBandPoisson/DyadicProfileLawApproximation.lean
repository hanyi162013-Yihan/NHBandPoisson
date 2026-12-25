module

public import NHBandPoisson.TightContinuousPathLaws
public import NHBandPoisson.UnitDyadicLinearInterpolation

/-! Interpolation preserves the limit of raw path observations that
are uniformly approximated on each compact set of continuous proxies. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem tendsto_measureReal_dyadicProfilePath_approximation_dist
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q))
    (T : (J → C(unitInterval, ℝ)) → I → C(unitInterval, ℝ)) (hT : Continuous T)
    (D : ℕ → Ω → I → unitInterval → ℝ)
    (hD : ∀ n i t, Measurable (fun p ↦ D n p i t))
    (hApprox : ∀ K : Set (J → C(unitInterval, ℝ)), IsCompact K → ∀ ε > (0:ℝ),
      ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K → ∀ i t, |D n p i t-T (G n p) i t| ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {p | ε < dist (T (G n p))
      (fun i ↦ unitDyadicLinearInterpolant (m n) (D n p i))}) atTop (𝓝 0) := by
  let Y (n : ℕ) (p : Ω) (i : I) := unitDyadicLinearInterpolant (m n) (D n p i)
  have hY (n : ℕ) : Measurable (Y n) :=
    Measurable.of_eval fun i ↦ measurable_unitDyadicLinearInterpolant (m n) (hD n i)
  let X (n : ℕ) := T ∘ G n
  have hX (n : ℕ) : Measurable (X n) := hT.measurable.comp (hG n)
  let B (n : ℕ) := {p | ε < dist (X n p) (Y n p)}
  refine tendsto_measureReal_of_ae_eventually_avoids_on_tight_paths μ G hG hLaw B
    (fun n ↦ measurableSet_lt measurable_const ((hX n).dist (hY n))) ?_
  intro K hK
  let K' : Set C(unitInterval, ℝ) := ⋃ i : I, (fun g : I → C(unitInterval, ℝ) ↦ g i) '' (T '' K)
  have hK' : IsCompact K' := isCompact_pathCoordinateUnion (hK.image hT)
  obtain ⟨δ,hδ,hMod⟩ := exists_path_modulus_on_compact hK' (half_pos hε)
  have hMesh : Tendsto (fun n ↦ ((2:ℝ)^(m n))⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop).comp hm
  filter_upwards [hApprox K hK _ (half_pos hε)] with p hp
  filter_upwards [hp,hMesh.eventually (gt_mem_nhds hδ)] with n hn hmδ hk
  have hD : dist (X n p) (Y n p) ≤ ε := by
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    apply (ContinuousMap.dist_le hε.le).mpr
    intro t
    have hf : X n p i ∈ K' := mem_iUnion.mpr ⟨i,⟨X n p,⟨G n p,hk,rfl⟩,rfl⟩⟩
    rw [dist_comm,Real.dist_eq]
    exact (abs_unitDyadicLinearInterpolant_sub_le (hn hk i)
      (fun u v huv ↦ (hMod (X n p i) hf u v (huv.trans_lt hmδ)).le) t).trans_eq (add_halves ε)
  exact fun hB ↦ (show ε < dist (X n p) (Y n p) from hB).not_ge hD

set_option maxHeartbeats 9000000 in
theorem tendsto_dyadicProfilePathLaw_of_tight_path_approximation
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q))
    (T : (J → C(unitInterval, ℝ)) → I → C(unitInterval, ℝ)) (hT : Continuous T)
    (D : ℕ → Ω → I → unitInterval → ℝ)
    (hD : ∀ n i t, Measurable (fun p ↦ D n p i t))
    (hApprox : ∀ K : Set (J → C(unitInterval, ℝ)), IsCompact K → ∀ ε > (0:ℝ),
      ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K → ∀ i t, |D n p i t-T (G n p) i t| ≤ ε) :
    let Y (n : ℕ) (p : Ω) (i : I) := unitDyadicLinearInterpolant (m n) (D n p i)
    let hY (n : ℕ) : Measurable (Y n) :=
      Measurable.of_eval fun i ↦ measurable_unitDyadicLinearInterpolant (m n) (hD n i)
    Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 (Q.map T)) := by
  intro Y hY
  let X (n : ℕ) := T ∘ G n
  have hX (n : ℕ) : Measurable (X n) := hT.measurable.comp (hG n)
  have hXLaw : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (Q.map T)) := by
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (G n)).map T = μ.map (X n)
    rw [Measure.map_map hT.measurable (hG n)]
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ) hX hY hXLaw ?_
  exact tendsto_measureReal_dyadicProfilePath_approximation_dist μ m hm G hG hLaw T hT D hD hApprox

end NHBandPoisson
