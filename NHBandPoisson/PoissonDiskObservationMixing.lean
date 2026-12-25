module

public import NHBandPoisson.PoissonLineSwitchLocality
public import NHBandPoisson.ProductProbabilityVariation

/-! Local observations admitting exact disk readouts away from the
void events have a uniform error bound relative to independent marginals. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

private theorem abs_map_real_sub_le_of_ae_agree_outside
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] {X Z : Ω → Y}
    (hX : Measurable X) (hZ : Measurable Z) {E : Set Ω} (hA : ∀ᵐ p ∂P, p ∉ E → X p = Z p)
    {S : Set Y} (hS : MeasurableSet S) :
    |(P.map X).real S-(P.map Z).real S| ≤ P.real E := by
  apply (abs_measureReal_map_sub_le_of_agree_outside P hX hZ hS (B := {p | X p ≠ Z p})
    (fun p hp ↦ not_not.mp hp)).trans
  apply ENNReal.toReal_mono (measure_ne_top P E)
  apply measure_mono_ae
  filter_upwards [hA] with p hp
  exact fun h ↦ by_contra (fun hn ↦ h (hp hn))

set_option maxHeartbeats 22000000 in
theorem abs_poissonDiskObservationLaw_sub_pi_marginals_le {I Y : Type*}
    [Fintype I] [MeasurableSpace Y]
    (a r ρ : I → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (X : I → State → Y) (Z : I → FinitePlanarPoisson.State → Y)
    (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (hCoupling : ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧
      P.map Prod.snd = Measure.pi (fun i ↦ FinitePlanarPoisson.stateLaw
        ((volume : Measure ℂ).restrict (ball (a i:ℂ) (ρ i+2*r i)))) ∧
      ∀ᵐ p ∂P, ∀ i, 0 < borelWindowCount (ball (a i:ℂ) (ρ i)) p.1 → X i p.1 = Z i (p.2 i))
    {S : Set (I → Y)} (hS : MeasurableSet S) :
    |(law.map (fun p i ↦ X i p)).real S - (Measure.pi (fun i ↦ law.map (X i))).real S| ≤
      2*∑ i, Real.exp (-(Real.pi*(ρ i)^2)) := by
  let D i := ball (a i : ℂ) (ρ i+2*r i)
  let σ i := (volume : Measure ℂ).restrict (D i)
  letI (i : I) : IsFiniteMeasure (σ i) := ⟨by
    change (volume.restrict (D i)) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top isBounded_ball⟩
  let μ i := FinitePlanarPoisson.stateLaw (σ i)
  let ν := Measure.pi μ
  obtain ⟨P,hSource,hTarget,hAgree⟩ := hCoupling
  let Ω := State × (I → FinitePlanarPoisson.State)
  let U (p : State) (i : I) := X i p
  let V (q : I → FinitePlanarPoisson.State) (i : I) := Z i (q i)
  let EX (i : I) := {p : State | borelWindowCount (ball (a i : ℂ) (ρ i)) p = 0}
  let E (i : I) : Set Ω := Prod.fst ⁻¹' EX i
  let d (i : I) := Real.exp (-(Real.pi*(ρ i)^2))
  have hU : Measurable U := measurable_pi_iff.mpr hX
  have hV : Measurable V := measurable_pi_iff.mpr fun i ↦ (hZ i).comp (measurable_pi_apply i)
  have hE (i : I) : MeasurableSet (EX i) :=
    measurable_borelWindowCount measurableSet_ball (measurableSet_singleton 0)
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hSource.symm ▸ inferInstance)
  have hBound (i : I) : P.real (E i) = d i := by
    change (P (Prod.fst ⁻¹' EX i)).toReal = _
    rw [← Measure.map_apply measurable_fst (hE i),hSource]
    exact real_borelWindowCount_ball_zero (a i : ℂ) (hρ i)
  have hFactor : ν.map V = Measure.pi (fun i ↦ (μ i).map (Z i)) :=
    Measure.pi_map_pi (fun i ↦ (hZ i).aemeasurable)
  have hJoint : |(law.map U).real S-(Measure.pi (fun i ↦ (μ i).map (Z i))).real S| ≤ ∑ i,d i := by
    have hAE : ∀ᵐ p ∂P, p ∉ ⋃ i,E i → (U ∘ Prod.fst) p = (V ∘ Prod.snd) p := by
      filter_upwards [hAgree] with p hp hNo
      funext i
      exact hp i (Nat.pos_of_ne_zero fun hz ↦ hNo (mem_iUnion.mpr ⟨i,hz⟩))
    have h := abs_map_real_sub_le_of_ae_agree_outside P (hU.comp measurable_fst) (hV.comp measurable_snd) hAE hS
    rw [← Measure.map_map hU measurable_fst,← Measure.map_map hV measurable_snd,hSource,hTarget,hFactor] at h
    exact h.trans ((measureReal_iUnion_fintype_le E).trans_eq (by simp only [hBound]))
  have hMarg (i : I) (T : Set Y) (hT : MeasurableSet T) :
      |((μ i).map (Z i)).real T-(law.map (X i)).real T| ≤ d i := by
    let pr (p : Ω) := p.2 i
    have hpr : Measurable pr := (measurable_pi_apply i).comp measurable_snd
    have hAE : ∀ᵐ p ∂P, p ∉ E i → (Z i ∘ pr) p = (X i ∘ Prod.fst) p := by
      filter_upwards [hAgree] with p hp hNo
      exact (hp i (Nat.pos_of_ne_zero hNo)).symm
    have h := abs_map_real_sub_le_of_ae_agree_outside P ((hZ i).comp hpr) ((hX i).comp measurable_fst) hAE hT
    have hPr : P.map pr = μ i := by
      change P.map (Function.eval i ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,hTarget]
      exact (measurePreserving_eval μ i).map_eq
    rw [← Measure.map_map (hZ i) hpr,← Measure.map_map (hX i) measurable_fst,hPr,hSource,hBound] at h
    exact h
  haveI (i : I) : IsProbabilityMeasure ((μ i).map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).mpr inferInstance
  haveI (i : I) : IsProbabilityMeasure (law.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have hProd := abs_pi_measureReal_sub_le_sum
    (fun i ↦ (μ i).map (Z i)) (fun i ↦ law.map (X i)) d hMarg hS
  let u := (law.map U).real S
  let v := (Measure.pi (fun i ↦ (μ i).map (Z i))).real S
  let w := (Measure.pi (fun i ↦ law.map (X i))).real S
  change |u-w| ≤ _
  exact (abs_sub_le u v w).trans ((add_le_add hJoint hProd).trans_eq (by ring))

end NHBandPoisson.PlanarPoissonSample
