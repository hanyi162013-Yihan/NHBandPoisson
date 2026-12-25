module

public import NHBandPoisson.UnitIntervalProfileEnergy
public import NHBandPoisson.UnitIntervalInverseProfile
public import NHBandPoisson.TightContinuousPathLaws
public import Mathlib.MeasureTheory.Measure.Prod

/-! The actual integrated squared discrepancies converge when the
raw empirical profiles admit tight continuous approximations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem measurable_unitIntervalProfileEnergy {Ω : Type*} [MeasurableSpace Ω]
    {r : Ω → ℝ} {F : Ω → unitInterval → unitInterval} (hR : Measurable r)
    (hF : ∀ p, Monotone (F p)) (hM : ∀ m i, Measurable (fun p ↦ F p (unitDyadicGrid m i))) :
    Measurable (fun p ↦ unitIntervalProfileEnergy (r p) (F p)) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hP : Measurable P := (show Continuous P from continuous_projIcc).measurable
  let Q (x : Ω × ℝ) := unitIntervalGeneralizedInverse (F x.1) (P x.2)
  have hf : Measurable (Prod.fst : Ω × ℝ → Ω) := measurable_fst
  have hs : Measurable (Prod.snd : Ω × ℝ → ℝ) := measurable_snd
  have hQ : Measurable Q := measurable_unitIntervalGeneralizedInverse_of_dyadic_eval_at
    (F:=fun x : Ω × ℝ ↦ F x.1) (u:=fun x : Ω × ℝ ↦ P x.2)
    (fun x ↦ hF x.1) (fun m i ↦ (hM m i).comp hf) (hP.comp hs)
  let D (x : Ω × ℝ) := (r x.1*((Q x:ℝ)-x.2))^2
  have hD : Measurable D :=
    ((hR.comp measurable_fst).mul ((measurable_subtype_coe.comp hQ).sub measurable_snd)).pow_const _
  have hEq (p : Ω) : unitIntervalProfileEnergy (r p) (F p) =
      (∫⁻ t, ENNReal.ofReal (D (p,t)) ∂unitIntervalUniformReal).toReal := by
    rw [unitIntervalProfileEnergy_eq_inverse (r p) (hF p),unitIntervalProfileEnergy]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ sq_nonneg _)
      ((hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  simp only [hEq]
  exact (hD.ennreal_ofReal.lintegral_prod_right' (ν:=unitIntervalUniformReal)).ennreal_toReal

set_option maxHeartbeats 8500000 in
theorem tendsto_measureReal_profileEnergy_approximation_dist {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (hR : ∀ n j, Measurable (fun p ↦ r n p j))
    (hM : ∀ n j m i, Measurable (fun p ↦ F n p j (unitDyadicGrid m i)))
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {p | ε < dist
      (fun j ↦ unitIntervalPathEnergy (G n p j)) (fun j ↦ unitIntervalProfileEnergy (r n p j) (F n p j))})
      atTop (𝓝 0) := by
  let T (f : J → C(unitInterval, ℝ)) (j : J) := unitIntervalPathEnergy (f j)
  let X (n : ℕ) := T ∘ G n
  let Y (n : ℕ) (p : Ω) (j : J) := unitIntervalProfileEnergy (r n p j) (F n p j)
  have hT : Continuous T := continuous_pi fun j ↦ continuous_unitIntervalPathEnergy.comp (continuous_apply j)
  have hX n : Measurable (X n) := hT.measurable.comp (hG n)
  have hY n : Measurable (Y n) := Measurable.of_eval fun j ↦
    measurable_unitIntervalProfileEnergy (hR n j) (fun p ↦ hF n p j) (hM n j)
  let B (n : ℕ) := {p | ε < dist (X n p) (Y n p)}
  refine tendsto_measureReal_of_ae_eventually_avoids_on_tight_paths μ G hG hLaw B
    (fun n ↦ measurableSet_lt measurable_const ((hX n).dist (hY n))) ?_
  intro K hK
  let K' : Set C(unitInterval, ℝ) := ⋃ j : J, (fun g : J → C(unitInterval, ℝ) ↦ g j) '' K
  have hK' : IsCompact K' := isCompact_pathCoordinateUnion hK
  obtain ⟨M₀,hM₀⟩ := (hK'.image continuous_norm).bddAbove
  let M := max 0 M₀
  have hM' : 0 ≤ M := le_max_left _ _
  have hBound {f : C(unitInterval, ℝ)} (hf : f ∈ K') : ‖f‖ ≤ M :=
    (hM₀ ⟨f,hf,rfl⟩).trans (le_max_right _ _)
  let δ := min 1 (ε/(2*M+1))
  have hDen : 0 < 2*M+1 := by positivity
  have hδ : 0 < δ := lt_min_iff.mpr ⟨zero_lt_one,div_pos hε hDen⟩
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ*(2*M+1) ≤ ε := (le_div_iff₀ hDen).mp (min_le_right _ _)
  filter_upwards [hApprox] with p hp
  filter_upwards [hp δ hδ] with n hn hk
  have hD : dist (X n p) (Y n p) ≤ ε := by
    apply (dist_pi_le_iff hε.le).mpr
    intro j
    have hj : G n p j ∈ K' := mem_iUnion.mpr ⟨j,⟨G n p,hk,rfl⟩⟩
    rw [dist_comm,Real.dist_eq]
    change |unitIntervalProfileEnergy (r n p j) (F n p j)-unitIntervalPathEnergy (G n p j)| ≤ ε
    calc
      _ ≤ δ*(2*‖G n p j‖+δ) := abs_unitIntervalProfileEnergy_sub_pathEnergy_le
        _ (hF n p j) _ hδ.le (fun u ↦ (hn j u).le)
      _ ≤ δ*(2*M+1) := mul_le_mul_of_nonneg_left (by linarith [hBound hj]) hδ.le
      _ ≤ ε := hδ₂
  exact fun hB ↦ (show ε < dist (X n p) (Y n p) from hB).not_ge hD

set_option maxHeartbeats 8500000 in
theorem tendsto_profileEnergyLaw_of_tight_path_approximation {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (hR : ∀ n j, Measurable (fun p ↦ r n p j))
    (hM : ∀ n j m i, Measurable (fun p ↦ F n p j (unitDyadicGrid m i)))
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (Measurable.of_eval fun j ↦
      measurable_unitIntervalProfileEnergy (hR n j) (fun p ↦ hF n p j) (hM n j))) atTop
      (𝓝 (Q.map (fun f j ↦ unitIntervalPathEnergy (f j)))) := by
  let T (f : J → C(unitInterval, ℝ)) (j : J) := unitIntervalPathEnergy (f j)
  let X (n : ℕ) := T ∘ G n
  let Y (n : ℕ) (p : Ω) (j : J) := unitIntervalProfileEnergy (r n p j) (F n p j)
  have hT : Continuous T := continuous_pi fun j ↦ continuous_unitIntervalPathEnergy.comp (continuous_apply j)
  have hX n : Measurable (X n) := hT.measurable.comp (hG n)
  have hY n : Measurable (Y n) := Measurable.of_eval fun j ↦
    measurable_unitIntervalProfileEnergy (hR n j) (fun p ↦ hF n p j) (hM n j)
  have hXLaw : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (Q.map T)) := by
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (G n)).map T = μ.map (X n)
    rw [Measure.map_map hT.measurable (hG n)]
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ) hX hY hXLaw ?_
  exact tendsto_measureReal_profileEnergy_approximation_dist μ F hF r hR hM G hG hApprox hLaw

end NHBandPoisson
