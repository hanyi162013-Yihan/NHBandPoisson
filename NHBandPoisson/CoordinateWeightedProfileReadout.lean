module

public import NHBandPoisson.CoordinateWeightedProductSums
public import Mathlib.Analysis.Normed.Group.Uniform

/-! The uniform vector comparison remains valid for weights determined
by an arbitrary random profile, jointly with an observed geometry. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {A B X I J : Type*} [Fintype I] [Fintype J]

def coordinateWeightedProfileReadout
    (R : A → X) (w : A → I → J → ℝ) (F : B → EuclideanSpace ℝ I) (p : A × (J → B)) :
    X × EuclideanSpace ℝ I :=
  (R p.1, coordinateWeightedProductSum (w p.1) F p.2)

theorem measurable_coordinateWeightedProfileReadout
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {R : A → X} {w : A → I → J → ℝ} {F : B → EuclideanSpace ℝ I}
    (hR : Measurable R) (hw : Measurable w) (hF : Measurable F) :
    Measurable (coordinateWeightedProfileReadout R w F) := by
  apply (hR.comp measurable_fst).prodMk
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hw.comp measurable_fst))).mul
    (((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp hF).comp
      ((measurable_pi_apply j).comp measurable_snd))

theorem map_coordinateWeightedProfileReadout_of_measurePreserving {C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X]
    (μ : Measure A) {ν : Measure B} {κ : Measure C} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {T : B → C} (hT : MeasurePreserving T ν κ)
    {R : A → X} {w : A → I → J → ℝ} {F : C → EuclideanSpace ℝ I}
    (hR : Measurable R) (hw : Measurable w) (hF : Measurable F) :
    (μ.prod (Measure.pi (fun _ : J ↦ ν))).map (coordinateWeightedProfileReadout R w (F ∘ T)) =
      (μ.prod (Measure.pi (fun _ : J ↦ κ))).map (coordinateWeightedProfileReadout R w F) := by
  let M (u : J → B) (j : J) := T (u j)
  have hM : MeasurePreserving M (Measure.pi (fun _ : J ↦ ν)) (Measure.pi (fun _ : J ↦ κ)) :=
    measurePreserving_pi _ _ fun _ ↦ hT
  have hMP := (MeasurePreserving.id μ).prod hM
  change (μ.prod (Measure.pi (fun _ : J ↦ ν))).map
      (coordinateWeightedProfileReadout R w F ∘ Prod.map id M) = _
  rw [← Measure.map_map (measurable_coordinateWeightedProfileReadout hR hw hF) hMP.measurable, hMP.map_eq]

theorem measureReal_coordinateWeightedProfileReadout_far_le
    [MeasurableSpace A] [MeasurableSpace B] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : A → X} {w : A → I → J → ℝ} {F G : B → EuclideanSpace ℝ I}
    (hR : Measurable R) (hw : Measurable w) (hF : Measurable F) (hG : Measurable G)
    (hNorm : ∀ᵐ a ∂μ, ∀ i, (∑ j, (w a i j) ^ 2) = 1)
    (hD : ∀ i, MemLp (fun x ↦ (F x) i - (G x) i) 2 ν)
    (hMean : ∀ i, (∫ x, (F x) i - (G x) i ∂ν) = 0) {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi (fun _ : J ↦ ν))).real
      {p | ε < dist (coordinateWeightedProfileReadout R w F p) (coordinateWeightedProfileReadout R w G p)} ≤
      (∫ x, ‖F x - G x‖ ^ 2 ∂ν) / ε ^ 2 := by
  let κ := Measure.pi (fun _ : J ↦ ν)
  let E := {p | ε < dist (coordinateWeightedProfileReadout R w F p) (coordinateWeightedProfileReadout R w G p)}
  let d := (∫ x, ‖F x - G x‖ ^ 2 ∂ν) / ε ^ 2
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_coordinateWeightedProfileReadout hR hw hF).dist
      (measurable_coordinateWeightedProfileReadout hR hw hG))
  have hd : 0 ≤ d := div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hSlice : ∀ᵐ a ∂μ, κ (Prod.mk a ⁻¹' E) ≤ ENNReal.ofReal d := by
    filter_upwards [hNorm] with a ha
    have hSet : Prod.mk a ⁻¹' E =
        {u | ε < dist (coordinateWeightedProductSum (w a) F u) (coordinateWeightedProductSum (w a) G u)} := by
      ext u
      simp only [E, mem_preimage, mem_ofPred_eq, coordinateWeightedProfileReadout, Prod.dist_eq,
        dist_self, max_eq_right dist_nonneg]
    have hBound := measureReal_coordinateWeightedProductSum_far_le ν (w a) ha hD hMean hε
    rw [hSet, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hBound
  have hFull : μ.prod κ E ≤ ENNReal.ofReal d := by
    rw [Measure.prod_apply hE]
    exact (lintegral_mono_ae hSlice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFull).trans_eq (ENNReal.toReal_ofReal hd)

end NHBandPoisson
