module

public import NHBandPoisson.MarkedPoissonIndependentLocations
public import Mathlib.Probability.Independence.InfinitePi

/-! Selecting distinct Poisson labels using only the spectral state
preserves their independent uniform location laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

theorem map_prod_state_dependent_readout {S T K : Type*}
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace K]
    (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
    (κ : Measure K) [IsFiniteMeasure κ] (F : S × T → K) (hF : Measurable F)
    (hLaw : ∀ᵐ s ∂μ, ν.map (fun t ↦ F (s, t)) = κ) :
    (μ.prod ν).map (fun p ↦ (p.1, F p)) = μ.prod κ := by
  let G (p : S × T) := (p.1, F p)
  have hG : Measurable G := measurable_fst.prodMk hF
  have : IsFiniteMeasure ((μ.prod ν).map G) := inferInstance
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hG (hA.prod hB), Measure.prod_apply (hG (hA.prod hB)), Measure.prod_prod]
  have he : (fun s ↦ ν (Prod.mk s ⁻¹' (G ⁻¹' (A ×ˢ B)))) =ᵐ[μ]
      A.indicator (fun _ ↦ κ B) := by
    filter_upwards [hLaw] with s h
    by_cases hs : s ∈ A
    · have hSet : Prod.mk s ⁻¹' (G ⁻¹' (A ×ˢ B)) = (fun t ↦ F (s, t)) ⁻¹' B := by
        ext t
        simp [G, hs]
      have hSlice : Measurable (fun t ↦ F (s, t)) := hF.comp (measurable_const.prodMk measurable_id)
      rw [hSet, indicator_of_mem hs, ← Measure.map_apply hSlice hB, h]
    · have hSet : Prod.mk s ⁻¹' (G ⁻¹' (A ×ˢ B)) = ∅ := by
        ext t
        simp [G, hs]
      rw [hSet, measure_empty, indicator_of_notMem hs]
  rw [lintegral_congr_ae he, lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

def nestedIIDArrayLaw {X : Type*} [MeasurableSpace X] (ν : Measure X) : Measure (ℕ → ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν))

instance {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (nestedIIDArrayLaw ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν))))

theorem map_nestedIIDArrayLaw_select {X I : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (a : I → ℕ × ℕ) (ha : Injective a) :
    (nestedIIDArrayLaw ν).map (fun u i ↦ u (a i).1 (a i).2) =
      Measure.infinitePi (fun _ : I ↦ ν) := by
  have hInd : iIndepFun (fun p : ℕ × ℕ ↦ fun u : ℕ → ℕ → X ↦ u p.1 p.2) (nestedIIDArrayLaw ν) :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ ↦ id) (fun _ _ ↦ ν) (fun _ _ ↦ measurable_id)
  have hM (i : I) : Measurable (fun u : ℕ → ℕ → X ↦ u (a i).1 (a i).2) :=
    (measurable_pi_apply (a i).2).comp (measurable_pi_apply (a i).1)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hM).mp (hInd.precomp ha)]
  congrm Measure.infinitePi (fun i ↦ ?_)
  change (nestedIIDArrayLaw ν).map
    ((fun u : ℕ → X ↦ u (a i).2) ∘ (fun u : ℕ → ℕ → X ↦ u (a i).1)) = ν
  rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _), nestedIIDArrayLaw,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

def readSelectedArray {S I X : Type*} (a : S → I → ℕ × ℕ)
    (p : S × (ℕ → ℕ → X)) (i : I) : X :=
  p.2 (a p.1 i).1 (a p.1 i).2

theorem measurable_readSelectedArray {S I X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {a : S → I → ℕ × ℕ} (ha : ∀ i, Measurable (fun s ↦ a s i)) :
    Measurable (readSelectedArray (X := X) a) := by
  apply Measurable.of_eval
  intro i
  let F (q : (ℕ × ℕ) × (ℕ → ℕ → X)) := q.2 q.1.1 q.1.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact hF.comp (((ha i).comp measurable_fst).prodMk measurable_snd)

theorem map_prod_selectedArray {S I X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν] (a : S → I → ℕ × ℕ)
    (ha : ∀ i, Measurable (fun s ↦ a s i)) (hInj : ∀ᵐ s ∂μ, Injective (a s)) :
    (μ.prod (nestedIIDArrayLaw ν)).map (fun p ↦ (p.1, readSelectedArray a p)) =
      μ.prod (Measure.infinitePi (fun _ : I ↦ ν)) :=
  map_prod_state_dependent_readout μ (nestedIIDArrayLaw ν) _ _ (measurable_readSelectedArray ha)
    (hInj.mono fun s hs ↦ map_nestedIIDArrayLaw_select ν (a s) hs)

namespace MarkedPoissonSample

theorem map_locationArrayLaw_select {I : Type*} (a : I → ℕ × ℕ) (ha : Injective a) :
    locationArrayLaw.map (fun u i ↦ u (a i).1 (a i).2) =
      Measure.infinitePi (fun _ : I ↦ uniformBlockLocationLaw) :=
  map_nestedIIDArrayLaw_select uniformBlockLocationLaw a ha

abbrev readSelectedLocations {S I : Type*} (a : S → I → ℕ × ℕ) :=
  readSelectedArray (X := ℝ) a

theorem measurable_readSelectedLocations {S I : Type*} [MeasurableSpace S]
    {a : S → I → ℕ × ℕ} (ha : ∀ i, Measurable (fun s ↦ a s i)) :
    Measurable (readSelectedLocations a) :=
  measurable_readSelectedArray ha

theorem map_prod_selectedLocations {S I : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (a : S → I → ℕ × ℕ)
    (ha : ∀ i, Measurable (fun s ↦ a s i)) (hInj : ∀ᵐ s ∂μ, Injective (a s)) :
    (μ.prod locationArrayLaw).map (fun p ↦ (p.1, readSelectedLocations a p)) =
      μ.prod (Measure.infinitePi (fun _ : I ↦ uniformBlockLocationLaw)) :=
  map_prod_selectedArray μ uniformBlockLocationLaw a ha hInj

theorem map_cond_law_selectedLocations {I : Type*} {E : Set PlanarPoissonSample.State}
    (hE : MeasurableSet E) (a : PlanarPoissonSample.State → I → ℕ × ℕ)
    (ha : ∀ i, Measurable (fun s ↦ a s i))
    (hInj : ∀ᵐ s ∂cond PlanarPoissonSample.law E, Injective (a s)) :
    (cond law (forgetLocations ⁻¹' E)).map (fun x ↦
      (forgetLocations x, fun i ↦ locationArray x (a (forgetLocations x) i).1 (a (forgetLocations x) i).2)) =
      (cond PlanarPoissonSample.law E).prod (Measure.infinitePi (fun _ : I ↦ uniformBlockLocationLaw)) := by
  let U (x : State) := (forgetLocations x, locationArray x)
  let V (p : PlanarPoissonSample.State × (ℕ → ℕ → ℝ)) := (p.1, readSelectedLocations a p)
  have hU : Measurable U := measurable_forgetLocations.prodMk measurable_locationArray
  have hV : Measurable V := measurable_fst.prodMk (measurable_readSelectedLocations ha)
  change (cond law (forgetLocations ⁻¹' E)).map (V ∘ U) = _
  rw [← Measure.map_map hV hU, map_cond_law_separateLocations hE]
  exact map_prod_selectedLocations _ a ha hInj

end MarkedPoissonSample

end NHBandPoisson
