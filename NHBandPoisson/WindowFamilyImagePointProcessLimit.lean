module

public import NHBandPoisson.WindowFamilyPointProcessLimit
public import NHBandPoisson.WindowFamilyOpenChartDecode

/-! The tuple of arbitrarily transformed bounded-window configurations
converges to the images of a common unit planar Poisson process. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

namespace PlanarVagueMeasure

def boundedWindowImage (p : PlanarVagueMeasure) {B : Set ℂ} (hBb : Bornology.IsBounded B)
    (T : ℂ → ℂ) : PlanarVagueMeasure :=
  let : IsFiniteMeasure (p.measure.restrict B) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset subset_closure hBb.isCompact_closure.measure_lt_top.ne)
  ⟨(p.measure.restrict B).map T,inferInstance⟩

theorem measure_boundedWindowImage (p : PlanarVagueMeasure)
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (T : ℂ → ℂ) :
    (p.boundedWindowImage hBb T).measure = (p.measure.restrict B).map T := rfl

theorem measurable_boundedWindowImage {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {T : ℂ → ℂ} (hT : Measurable T) :
    Measurable (fun p : PlanarVagueMeasure ↦ p.boundedWindowImage hBb T) :=
  measurable_of_measurable_measure ((Measure.measurable_map T hT).comp (measurable_measure_restrict hB))

end PlanarVagueMeasure

variable {I : Type*} [Fintype I]

def windowFamilyBandImageConfigurationLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  let F (A : BandMatrix W L) (i : I) :=
    (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))).boundedWindowImage (hBb i) (T i)
  let hF : Measurable F := Measurable.of_eval fun i ↦
    (measurable_boundedWindowImage (hB i) (hBb i) (hT i)).comp
      (continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z))
  ⟨μ.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩

namespace PlanarPoissonSample

def restrictedConfigurationImages (B : I → Set ℂ) (hBb : ∀ i,Bornology.IsBounded (B i))
    (T : I → ℂ → ℂ) (x : State) (i : I) : PlanarVagueMeasure :=
  (configuration x).boundedWindowImage (hBb i) (T i)

omit [Fintype I] in
theorem measurable_restrictedConfigurationImages {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    Measurable (restrictedConfigurationImages B hBb T) :=
  Measurable.of_eval fun i ↦ (measurable_boundedWindowImage (hB i) (hBb i) (hT i)).comp
    continuous_configuration.measurable

end PlanarPoissonSample

def unitWindowFamilyImageLaw {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨PlanarPoissonSample.law.map (PlanarPoissonSample.restrictedConfigurationImages B hBb T),
    (Measure.isProbabilityMeasure_map_iff
      (PlanarPoissonSample.measurable_restrictedConfigurationImages hB hBb hT).aemeasurable).mpr
      inferInstance⟩

theorem unitWindowFamilyImageLaw_toMeasure_eq_pi_of_areaDisjoint {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i))
    (hDis : ∀ i j,i ≠ j → volume (B i∩B j)=0) :
    let : ∀ i,IsFiniteMeasure ((volume:Measure ℂ).restrict (B i)) :=
      fun i ↦ isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top (hBb i)).ne
    (unitWindowFamilyImageLaw hB hBb hT : Measure (I → PlanarVagueMeasure)) =
      Measure.pi (fun i ↦ (FinitePlanarPoisson.law (((volume:Measure ℂ).restrict (B i)).map (T i))
        : Measure PlanarVagueMeasure)) := by
  intro hFinite
  let ν (i : I) := (FinitePlanarPoisson.law (((volume:Measure ℂ).restrict (B i)).map (T i))
    : Measure PlanarVagueMeasure)
  have : ∀ i,IsProbabilityMeasure ((ν i).map measure) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff measurable_measure.aemeasurable).mpr inferInstance
  let hM := measurableEmbedding_measureFamily I
  apply hM.map_injective
  change (PlanarPoissonSample.law.map (PlanarPoissonSample.restrictedConfigurationImages B hBb T)).map _ =
    (Measure.pi ν).map _
  rw [Measure.map_map hM.measurable (PlanarPoissonSample.measurable_restrictedConfigurationImages hB hBb hT),
    Measure.pi_map_pi (fun i ↦ measurable_measure.aemeasurable (μ:=ν i))]
  change PlanarPoissonSample.law.map (fun x i ↦ ((PlanarPoissonSample.atoms x).restrict (B i)).map (T i)) =
    Measure.pi (fun i ↦ (ν i).map measure)
  rw [PlanarPoissonSample.map_law_restrictedMeasureImages_eq_pi_of_areaDisjoint B hB hBb hDis T hT]
  congr 1
  funext i
  unfold FinitePlanarPoisson.countingMeasureLaw
  exact (Measure.map_map measurable_measure FinitePlanarPoisson.continuous_configuration.measurable).symm

theorem map_windowImageBandConfigurationLaw_decodeCharts {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    (windowImageBandConfigurationLaw μ s z hB (T:=fun i ↦ windowFamilyChartLocation i ∘ T i)
      (fun i ↦ (measurableEmbedding_windowFamilyChartLocation i).measurable.comp (hT i))).map
      decodeWindowFamilyCharts = windowFamilyBandImageConfigurationLaw μ s z hB hBb hT := by
  let G (i : I) := windowFamilyChartLocation i ∘ T i
  have hG (i : I) : Measurable (G i) := (measurableEmbedding_windowFamilyChartLocation i).measurable.comp (hT i)
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (windowImageBandConfiguration s z B G)).map decodeWindowFamilyCharts =
    μ.map (fun A i ↦ (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))).boundedWindowImage (hBb i) (T i))
  rw [Measure.map_map continuous_decodeWindowFamilyCharts.measurable
    (measurable_windowImageBandConfiguration s z hB hG)]
  congr 1
  funext A i
  let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  apply ext_measure
  change (decodeWindowFamilyCharts (FinitePlanarPoisson.windowImageConfiguration B G
    (FinitePlanarPoisson.stateOfFin x)) i).measure = ((ofFinite x).measure.restrict (B i)).map (T i)
  apply decodeWindowFamilyCharts_measure
  rw [FinitePlanarPoisson.measure_windowImageConfiguration hB hG,FinitePlanarPoisson.configuration_stateOfFin]
  apply Finset.sum_congr rfl
  intro j _
  exact (Measure.map_map (measurableEmbedding_windowFamilyChartLocation j).measurable (hT j)).symm

theorem map_unitWindowImageLaw_decodeCharts {B : I → Set ℂ} {T : I → ℂ → ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    (unitWindowImageLaw hB hBb (T:=fun i ↦ windowFamilyChartLocation i ∘ T i)
      (fun i ↦ (measurableEmbedding_windowFamilyChartLocation i).measurable.comp (hT i))).map
      decodeWindowFamilyCharts = unitWindowFamilyImageLaw hB hBb hT := by
  let G (i : I) := windowFamilyChartLocation i ∘ T i
  have hG (i : I) : Measurable (G i) := (measurableEmbedding_windowFamilyChartLocation i).measurable.comp (hT i)
  apply ProbabilityMeasure.toMeasure_injective
  change (unitWindowImageLaw hB hBb hG : Measure PlanarVagueMeasure).map decodeWindowFamilyCharts =
    PlanarPoissonSample.law.map (PlanarPoissonSample.restrictedConfigurationImages B hBb T)
  rw [← PlanarPoissonSample.map_law_imageConfiguration hB hBb hG,
    Measure.map_map continuous_decodeWindowFamilyCharts.measurable
      (PlanarPoissonSample.measurable_imageConfiguration hB hBb hG)]
  congr 1
  funext x i
  apply ext_measure
  change (decodeWindowFamilyCharts (PlanarPoissonSample.imageConfiguration B G hBb x) i).measure =
    ((PlanarPoissonSample.atoms x).restrict (B i)).map (T i)
  apply decodeWindowFamilyCharts_measure
  change (∑ j,((PlanarPoissonSample.atoms x).restrict (B j)).map (G j)) = _
  apply Finset.sum_congr rfl
  intro j _
  exact (Measure.map_map (measurableEmbedding_windowFamilyChartLocation j).measurable (hT j)).symm

universe u

def BulkWindowFamilyImagePointProcessLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ) (T : I → ℂ → ℂ),
      ∀ (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
        (hT : ∀ i,Measurable (T i)) (z : ℕ → ℂ), (∀ n,z n∈bulk δ) →
        Tendsto (fun n ↦
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
          windowFamilyBandImageConfigurationLaw (M (W n) (L n)) s (z n) hB hBb hT)
          atTop (𝓝 (unitWindowFamilyImageLaw hB hBb hT))

theorem bulkWindowFamilyImagePointProcessLimit_of_image
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ → ℂ → ℝ} (hImage : BulkWindowImagePointProcessLimit.{u} M ν) :
    BulkWindowFamilyImagePointProcessLimit.{u} M ν := by
  intro δ hδ hδ' W L hW hL hN hScale J _ B T hB hBb hT z hz
  have hG (i : J) : Measurable (windowFamilyChartLocation i ∘ T i) :=
    (measurableEmbedding_windowFamilyChartLocation i).measurable.comp (hT i)
  have h := hImage δ hδ hδ' W L hW hL hN hScale J B _ hB hBb hG z hz
  have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_decodeWindowFamilyCharts (I:=J))
  simpa only [map_windowImageBandConfigurationLaw_decodeCharts _ _ _ hB hBb hT,
    map_unitWindowImageLaw_decodeCharts hB hBb hT] using hMapped

end NHBandPoisson
