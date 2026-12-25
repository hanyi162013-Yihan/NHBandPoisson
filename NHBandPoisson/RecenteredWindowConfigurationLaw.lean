module

public import NHBandPoisson.TranslatedPoissonConfigurationLaw
public import NHBandPoisson.CoupledTestIntegral

/-! Laws of the configurations in translated windows after subtracting
each window's translation under a common spectral unfolding. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson

variable {I : Type*} [Fintype I]

def independentPlanarWindowFamilyLaw (B : I → Set ℂ) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨Measure.pi (fun i ↦ (windowLaw (B i) (hBb i):Measure PlanarVagueMeasure)),inferInstance⟩

theorem isBounded_translatedWindow_of_closedBall (a : ℂ)
    {B : Set ℂ} {K : ℝ} (hBK : B⊆closedBall (0:ℂ) K) :
    Bornology.IsBounded (translatedWindow a B) :=
  isBounded_closedBall.subset (translatedWindow_subset_closedBall hBK le_rfl)

omit [Fintype I] in
def recenteredBandWindowState {W L : ℕ} (s : ℝ) (z : ℂ)
    (B : I → Set ℂ) (a : I → ℂ) (A : BandMatrix W L) (i : I) : State :=
  mapLocations (fun w ↦ w-a i) (windowState (translatedWindow (a i) (B i))
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))

omit [Fintype I] in
theorem measurable_recenteredBandWindowState {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (a : I → ℂ) (i : I) :
    Measurable (fun A : BandMatrix W L ↦ recenteredBandWindowState s z B a A i) :=
  (measurable_mapLocations (measurable_id.sub_const (a i))).comp
    ((measurable_windowState (measurableSet_translatedWindow (a i) (hB i))).comp
      (measurable_unfoldedRingEigenvalues s z))

omit [Fintype I] in
def recenteredPoissonWindowState (k : ℕ) (B : I → Set ℂ) (a : I → ℂ)
    (q : PlanarPoissonSample.State) (i : I) : State :=
  mapLocations (fun w ↦ w-a i) (PlanarPoissonSample.boundedWindowState k (translatedWindow (a i) (B i)) q)

omit [Fintype I] in
theorem measurable_recenteredPoissonWindowState (k : ℕ)
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (a : I → ℂ) (i : I) :
    Measurable (fun q ↦ recenteredPoissonWindowState k B a q i) :=
  (measurable_mapLocations (measurable_id.sub_const (a i))).comp
    (PlanarPoissonSample.measurable_boundedWindowState k (measurableSet_translatedWindow (a i) (hB i)))

def recenteredBandWindowFamilyLaw {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (a : I → ℂ) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  let h : Measurable (fun A i ↦ configuration (recenteredBandWindowState (W:=W) (L:=L) s z B a A i)) :=
    Measurable.of_eval fun i ↦ continuous_configuration.measurable.comp (measurable_recenteredBandWindowState s z hB a i)
  ⟨μ.map (fun A i ↦ configuration (recenteredBandWindowState s z B a A i)),
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance⟩

theorem map_law_recenteredPoissonWindowState (k : ℕ) (a : I → ℂ)
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hUk : ∀ i,translatedWindow (a i) (B i)⊆ball (0:ℂ) k)
    (hDis : ∀ i j,i≠j → volume (translatedWindow (a i) (B i)∩translatedWindow (a j) (B j))=0) :
    PlanarPoissonSample.law.map (fun q i ↦ configuration (recenteredPoissonWindowState k B a q i)) =
      (independentPlanarWindowFamilyLaw B hBb : Measure (I → PlanarVagueMeasure)) := by
  let U i := translatedWindow (a i) (B i)
  have hU (i : I) := measurableSet_translatedWindow (a i) (hB i)
  have hUb (i : I) : Bornology.IsBounded (U i) := isBounded_ball.subset (hUk i)
  let T (i : I) (w : ℂ) := w-a i
  have hEq : (fun q i ↦ configuration (recenteredPoissonWindowState k B a q i)) =
      PlanarPoissonSample.restrictedConfigurationImages U hUb T := by
    funext q i
    apply PlanarVagueMeasure.ext_measure
    unfold recenteredPoissonWindowState
    rw [measure_configuration_mapLocations (show Measurable (T i) from measurable_id.sub_const (a i)),
      PlanarPoissonSample.configuration_boundedWindowState k (hU i) (hUk i)]
    rfl
  rw [hEq]
  exact unitWindowFamilyImageLaw_recenter_translatedWindows a hB hBb hUb hDis

end NHBandPoisson
