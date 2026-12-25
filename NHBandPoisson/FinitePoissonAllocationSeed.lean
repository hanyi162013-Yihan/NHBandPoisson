module

public import NHBandPoisson.FiniteMeasurePiProduct
public import NHBandPoisson.FinitePoissonPositionsScale
public import NHBandPoisson.ProportionalPoissonBorelWindowLaw

/-! A finite family of proportional Poisson processes can be sampled
from a vector of independent counts and an independent family of
identically distributed position sequences. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

abbrev PoissonAllocationSeed (I : Type*) := (I → ℕ) × (I → ℕ → ℂ)

def iidPoissonPositionFamily (I : Type*) [Fintype I] (σ : Measure ℂ) : Measure (I → ℕ → ℂ) :=
  Measure.pi (fun _ : I ↦ Measure.infinitePi (fun _ : ℕ ↦ FinitePlanarPoisson.positions σ))

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsProbabilityMeasure (iidPoissonPositionFamily I σ) := by
  unfold iidPoissonPositionFamily
  infer_instance

def poissonAllocationSeedLaw (p : I → ℝ≥0) (σ : Measure ℂ) : Measure (PoissonAllocationSeed I) :=
  (poissonCountVectorLaw (fun i ↦ p i*FinitePlanarPoisson.rate σ)).prod (iidPoissonPositionFamily I σ)

instance (p : I → ℝ≥0) (σ : Measure ℂ) [IsFiniteMeasure σ] :
    IsProbabilityMeasure (poissonAllocationSeedLaw p σ) := by
  unfold poissonAllocationSeedLaw
  infer_instance

def poissonAllocationConfiguration (x : PoissonAllocationSeed I) : Option (Option I) → PlanarVagueMeasure :=
  duplicateParentSpectrum (withSuperposedSpectrum (fun i ↦ FinitePlanarPoisson.configuration (x.1 i,x.2 i)))

theorem measurable_poissonAllocationConfiguration : Measurable (poissonAllocationConfiguration (I:=I)) :=
  (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable.comp
    (Measurable.of_eval fun i ↦ FinitePlanarPoisson.continuous_configuration.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem map_poissonAllocationSeedLaw_configuration (p : I → ℝ≥0) (hp : ∀ i,0<p i)
    (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (poissonAllocationSeedLaw p σ).map poissonAllocationConfiguration=
      ((independentPlanarLaws (fun i ↦ FinitePlanarPoisson.law (p i • σ))).map
        (duplicateParentSpectrum ∘ withSuperposedSpectrum) : ProbabilityMeasure (Option (Option I) → PlanarVagueMeasure)) := by
  let G := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  let H (x : I → FinitePlanarPoisson.State) (i : I) := FinitePlanarPoisson.configuration (x i)
  let J (x : PoissonAllocationSeed I) (i : I) : FinitePlanarPoisson.State := (x.1 i,x.2 i)
  let ρ (i : I) := poissonMeasure (p i*FinitePlanarPoisson.rate σ)
  let ν := Measure.infinitePi (fun _ : ℕ ↦ FinitePlanarPoisson.positions σ)
  have hG : Measurable G := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  have hH : Measurable H := Measurable.of_eval fun i ↦
    FinitePlanarPoisson.continuous_configuration.measurable.comp (measurable_pi_apply i)
  have hJ : MeasurePreserving J (poissonAllocationSeedLaw p σ) (Measure.pi (fun i ↦ (ρ i).prod ν)) :=
    measurePreserving_pi_prod_assemble ρ (fun _ : I ↦ ν)
  have hState (i : I) : (ρ i).prod ν=FinitePlanarPoisson.stateLaw (p i • σ) := by
    unfold ρ ν FinitePlanarPoisson.stateLaw
    rw [FinitePlanarPoisson.rate_nnreal_smul,FinitePlanarPoisson.positions_nnreal_smul σ (hp i)]
  change (poissonAllocationSeedLaw p σ).map (G ∘ H ∘ J)=_
  rw [← Measure.map_map hG (hH.comp hJ.measurable),← Measure.map_map hH hJ.measurable,hJ.map_eq]
  simp_rw [hState]
  congr 1
  change (Measure.pi (fun i ↦ FinitePlanarPoisson.stateLaw (p i • σ))).map
    (fun x i ↦ FinitePlanarPoisson.configuration (x i))=_
  rw [Measure.pi_map_pi (fun _ ↦ FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable)]
  rfl

theorem planarVagueWindowCount_univ_poissonAllocationConfiguration (x : PoissonAllocationSeed I) :
    planarVagueWindowCount univ (poissonAllocationConfiguration x (some none))=∑ i,x.1 i := by
  let q (i : I) := FinitePlanarPoisson.configuration (x.1 i,x.2 i)
  have hMeasure (i : I) : (q i).measure univ=(x.1 i:ℝ≥0∞) := by
    change (FinitePlanarPoisson.configuration (x.1 i,x.2 i)).measure univ=_
    rw [FinitePlanarPoisson.measure_configuration,Measure.finsetSum_apply]
    simp
  change ⌊((∑ i,(q i).measure) univ).toReal⌋₊=_
  rw [Measure.finsetSum_apply]
  simp_rw [hMeasure]
  rw [← Nat.cast_sum,ENNReal.toReal_natCast,Nat.floor_natCast]

end NHBandPoisson
