module

public import NHBandPoisson.GinibreProcessConvergence
public import NHBandPoisson.PlanarLaplaceLawIdentity

/-! The Ginibre factorial densities uniquely determine a locally
finite configuration law on the plane. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem HasGinibreWindowLaws.unique
    {G H : ProbabilityMeasure PlanarVagueMeasure}
    (hG : HasGinibreWindowLaws G) (hH : HasGinibreWindowLaws H)
    (hGReg : (G : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (hHReg : (H : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen) : G = H := by
  apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular hGReg hHReg
  intro f
  let B := tsupport (f.val : ℂ → ℝ)
  let F (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f : ℝ)
  let σ : Measure ℂ := volume.restrict B
  have hB : IsCompact B := f.val.hasCompactSupport
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hF : Measurable F := (continuous_subtype_val.comp
    ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)).measurable
  have hF₀ (p : PlanarVagueMeasure) : 0 ≤ F p ∧ F p ≤ 1 := (PlanarVagueMeasure.laplace p f).property
  have hB₀ := hB.isClosed.measurableSet
  have hM := PlanarVagueMeasure.measurable_restrict hB₀
  obtain ⟨P,hP,hPD⟩ := hG B hB₀ hB.isBounded
  obtain ⟨Q,hQ,hQD⟩ := hH B hB₀ hB.isBounded
  have hEq (p : PlanarVagueMeasure) : F (p.restrict B) = F p :=
    PlanarVagueMeasure.laplace_restrict_of_tsupport_subset p f hB₀ Subset.rfl
  have hState := FinitePlanarPoisson.continuous_configuration.measurable
  have hInt {U : ProbabilityMeasure WindowConfigurationState}
      {V : ProbabilityMeasure PlanarVagueMeasure}
      (hU : (U : Measure WindowConfigurationState).map FinitePlanarPoisson.configuration =
        (V : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) :
      (∫ p, F (FinitePlanarPoisson.configuration p) ∂(U : Measure WindowConfigurationState)) =
        ∫ p, F p ∂(V : Measure PlanarVagueMeasure) := by
    rw [← integral_map hState.aemeasurable hF.aestronglyMeasurable,hU,
      integral_map hM.aemeasurable hF.aestronglyMeasurable]
    simp only [hEq]
  change (∫ p, F p ∂(G : Measure PlanarVagueMeasure)) = ∫ p, F p ∂(H : Measure PlanarVagueMeasure)
  rw [← hInt hP,← hInt hQ]
  by_contra hNe
  have hε := abs_pos.mpr (sub_ne_zero.mpr hNe)
  have h := eventually_uniform_ginibreWindowTests_of_factorialDensities (centers := (univ : Set Unit)) σ
    (fun _ _ ↦ (P : Measure WindowConfigurationState)) (Q : Measure WindowConfigurationState)
    (fun _ _ _ ↦ ginibreFactorialDensity) (fun j hj ↦ Eventually.of_forall fun _ _ _ ↦ hPD j hj)
    hQD (fun j hj ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε) hε
  obtain ⟨n,hn⟩ := h.exists
  exact (lt_irrefl _) (hn () (mem_univ ()) F hF hF₀)

end NHBandPoisson
