module

public import NHBandPoisson.CrossoverCenterLaplaceExpansion

/-! The critical factorial coefficients determine the point-process law
and transfer translation and rotation invariance to it. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported Topology

namespace NHBandPoisson

open PlanarVagueMeasure

theorem eq_of_crossoverCenterLaplaceExpansion {τ : ℝ} (hτ : 0<τ)
    {μ ν : ProbabilityMeasure PlanarVagueMeasure}
    (hμ : ∀ f : PlanarLaplaceTest,
      Tendsto (fun m : ℕ ↦ ∑ j∈Finset.range m,crossoverCenterLaplaceCoefficient hτ f j)
        atTop (𝓝 (∫ p,(laplace p f:ℝ) ∂μ)))
    (hν : ∀ f : PlanarLaplaceTest,
      Tendsto (fun m : ℕ ↦ ∑ j∈Finset.range m,crossoverCenterLaplaceCoefficient hτ f j)
        atTop (𝓝 (∫ p,(laplace p f:ℝ) ∂ν))) :
    μ=ν := by
  have hRegular (ρ : ProbabilityMeasure PlanarVagueMeasure) :
      (ρ:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
    intro U hU r hr
    obtain ⟨K,hKU,hK,hrK⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite
      (ρ:Measure PlanarVagueMeasure) hU.measurableSet r hr
    exact ⟨K,hKU,hK.1,hrK⟩
  exact probabilityMeasure_eq_of_laplace_of_innerRegular (hRegular μ) (hRegular ν)
    (fun f ↦ tendsto_nhds_unique (hμ f) (hν f))

private theorem crossoverCenterLaplaceCoefficient_mapProper {τ : ℝ} (hτ : 0<τ)
    (U : ℂ≃ₜℂ) (hU : MeasurePreserving U volume volume)
    (hInv : ∀ j (x : Fin j→ℂ),crossoverCenterWindowCanonicalDensityFamily hτ j (U ∘ x)=
      crossoverCenterWindowCanonicalDensityFamily hτ j x)
    (f : PlanarLaplaceTest) (j : ℕ) :
    let g : PlanarLaplaceTest := ⟨properMapVagueTest U.isProperMap f.val,fun z ↦ f.property (U z)⟩
    crossoverCenterLaplaceCoefficient hτ g j=crossoverCenterLaplaceCoefficient hτ f j := by
  intro g
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [crossoverCenterLaplaceCoefficient]
  let E : (Fin j→ℂ) ≃ᵐ (Fin j→ℂ) := MeasurableEquiv.piCongrRight (fun _ ↦ U.toMeasurableEquiv)
  have hE : MeasurePreserving E volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ hU)
  let H (x : Fin j→ℂ) := (∏ i, (Real.exp (-f.val (x i))-1))*
    crossoverCenterWindowCanonicalDensityFamily hτ j x
  have hH (x : Fin j→ℂ) :
      (∏ i, (Real.exp (-g.val (x i))-1))*crossoverCenterWindowCanonicalDensityFamily hτ j x=H (E x) := by
    change (∏ i, (Real.exp (-f.val (U (x i)))-1))*crossoverCenterWindowCanonicalDensityFamily hτ j x=_
    unfold H
    change _=(∏ i, (Real.exp (-f.val (U (x i)))-1))*crossoverCenterWindowCanonicalDensityFamily hτ j (U ∘ x)
    rw [hInv]
  simp only [crossoverCenterLaplaceCoefficient,ite_eq_right hj.ne',hH]
  rw [hE.integral_comp' H]

theorem IsCrossoverCenterPointProcess.mapProper_eq {τ : ℝ} (hτ : 0<τ)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    (U : ℂ≃ₜℂ) (hU : MeasurePreserving U volume volume)
    (hInv : ∀ j (x : Fin j→ℂ),crossoverCenterWindowCanonicalDensityFamily hτ j (U ∘ x)=
      crossoverCenterWindowCanonicalDensityFamily hτ j x) :
    ν.map (mapProper U.isProperMap)=ν := by
  apply eq_of_crossoverCenterLaplaceExpansion hτ _ (hν.tendsto_laplaceExpansion hτ)
  intro f
  let g : PlanarLaplaceTest := ⟨properMapVagueTest U.isProperMap f.val,fun z ↦ f.property (U z)⟩
  let T := mapProper U.isProperMap
  have hF : Measurable (fun p ↦ (laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace) |>.measurable
  have hL (p : PlanarVagueMeasure) : (laplace (T p) f:ℝ)=laplace p g :=
    congrArg (fun x : ℝ ↦ Real.exp (-x)) (testIntegral_mapProper U.isProperMap f.val p)
  have h := hν.tendsto_laplaceExpansion hτ g
  change Tendsto _ atTop (𝓝 (∫ p,(laplace p f:ℝ) ∂(ν:Measure PlanarVagueMeasure).map T))
  rw [integral_map (continuous_mapProper U.isProperMap).measurable.aemeasurable hF.aestronglyMeasurable]
  change Tendsto _ atTop (𝓝 (∫ p,(laplace (T p) f:ℝ) ∂(ν:Measure PlanarVagueMeasure)))
  rw [integral_congr_ae (.of_forall hL)]
  exact h.congr fun m ↦ Finset.sum_congr rfl fun j _ ↦
    crossoverCenterLaplaceCoefficient_mapProper hτ U hU hInv f j

theorem IsCrossoverCenterPointProcess.translate_eq {τ : ℝ} (hτ : 0<τ)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) (a : ℂ) :
    ν.map (PlanarVagueMeasure.translate a)=ν := by
  let U := Homeomorph.subRight a
  have hU : MeasurePreserving U volume volume := by
    refine ⟨U.continuous.measurable,?_⟩
    change (volume:Measure ℂ).map (fun z : ℂ ↦ z-a)=volume
    simp only [sub_eq_add_neg,map_add_right_eq_self]
  apply hν.mapProper_eq hτ U hU
  intro j x
  cases j with
  | zero => rfl
  | succ j =>
    change crossoverCenterCanonicalFactorialDensity j hτ (fun i ↦ x i-a)=crossoverCenterCanonicalFactorialDensity j hτ x
    simpa only [sub_eq_add_neg] using crossoverCenterCanonicalFactorialDensity_translate j hτ x (-a)

theorem IsCrossoverCenterPointProcess.rotate_eq {τ : ℝ} (hτ : 0<τ)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) (a : Circle) :
    ν.map (mapProper (rotation a).toHomeomorph.isProperMap)=ν := by
  apply hν.mapProper_eq hτ (rotation a).toHomeomorph (rotation a).measurePreserving
  intro j x
  cases j with
  | zero => rfl
  | succ j =>
    exact crossoverCenterCanonicalFactorialDensity_rotate j hτ x a

end NHBandPoisson
