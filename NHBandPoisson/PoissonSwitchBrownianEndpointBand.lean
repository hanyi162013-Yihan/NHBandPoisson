module

public import NHBandPoisson.PoissonSwitchBrownianReflection

/-! Reflection with an endpoint cutoff also gives the exact mass
of a crossing whose endpoint lies in a bounded interval. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

def pathEndpointWindow (b c : ℝ) : Set C(unitInterval, ℝ) :=
  {f | f 1 ∈ Ioc b c}

theorem measurableSet_pathEndpointWindow (b c : ℝ) : MeasurableSet (pathEndpointWindow b c) :=
  measurableSet_Ioc.preimage (ContinuousMap.measurable_eval _)

theorem measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_window {a b c : ℝ}
    (ha : 0 ≤ a) (hbc : b ≤ c) (hc : c ≤ a) :
    (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a ∩ pathEndpointWindow b c) =
      (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioc (2*a-c) (2*a-b)) := by
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let G := (poissonSwitchGaussianLimitLaw:Measure ℝ)
  let E := pathAbove a
  let A := E ∩ pathEndpointAtMost b
  let B := E ∩ pathEndpointWindow b c
  have hU : A ∪ B = E ∩ pathEndpointAtMost c := by
    ext f
    change ((f ∈ E ∧ f 1 ≤ b) ∨ (f ∈ E ∧ b < f 1 ∧ f 1 ≤ c)) ↔ (f ∈ E ∧ f 1 ≤ c)
    constructor
    · rintro (⟨hE,hb⟩ | ⟨hE,_,hc'⟩)
      · exact ⟨hE,hb.trans hbc⟩
      · exact ⟨hE,hc'⟩
    · rintro ⟨hE,hc'⟩
      rcases le_or_gt (f 1) b with h | h
      · exact Or.inl ⟨hE,h⟩
      · exact Or.inr ⟨hE,h,hc'⟩
  have hd : Disjoint A B :=
    disjoint_left.mpr fun f hf hg ↦ (show b < f 1 from hg.2.1).not_ge hf.2
  have hQ : Q.real (E ∩ pathEndpointAtMost c) = Q.real A+Q.real B := by
    rw [← hU,measureReal_union hd ((measurableSet_pathAbove a).inter (measurableSet_pathEndpointWindow b c))]
  have hA : Q.real A = G.real (Ioi (2*a-b)) :=
    measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_le ha (hbc.trans hc)
  have hC : Q.real (E ∩ pathEndpointAtMost c) = G.real (Ioi (2*a-c)) :=
    measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_le ha hc
  let u := 2*a-c
  let v := 2*a-b
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hD : Disjoint (Ioc u v) (Ioi v) :=
    disjoint_left.mpr fun _ hx hY ↦ hY.not_ge hx.2
  have hG : G.real (Ioi u) = G.real (Ioc u v)+G.real (Ioi v) := by
    rw [← Ioc_union_Ioi_eq_Ioi huv,measureReal_union hD measurableSet_Ioi]
  change Q.real B = G.real (Ioc u v)
  change Q.real (E ∩ pathEndpointAtMost c) = Q.real A+Q.real B at hQ
  rw [hC,hA] at hQ
  change G.real (Ioi u) = G.real (Ioi v)+Q.real B at hQ
  linarith

end NHBandPoisson.PlanarPoissonSample
