module

public import NHBandPoisson.ShiftedWindowConfigurationDecode
public import NHBandPoisson.WindowImagePointProcessLimit
public import NHBandPoisson.PlanarPoissonIndependentConfigurations

/-! Joint weak convergence of the unfolded spectra in a finite
family of bounded Borel windows, including overlapping windows. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

namespace FinitePlanarPoisson

theorem configuration_stateOfFin {n : ℕ} (x : Fin n → ℂ) :
    configuration (stateOfFin x) = ofFinite x := by
  apply ext_measure
  rw [measure_configuration]
  change (∑ j ∈ Finset.range n,Measure.dirac (if h : j<n then x ⟨j,h⟩ else 0)) = ∑ j,Measure.dirac (x j)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left j.isLt]

end FinitePlanarPoisson

variable {I : Type*} [Fintype I]

def windowFamilyBandConfigurationLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  let h : Measurable (fun (A : BandMatrix W L) i ↦ scaledBandWindowConfiguration s z (B i) A) :=
    Measurable.of_eval fun i ↦ measurable_scaledBandWindowConfiguration s z (hB i)
  ⟨μ.map (fun A i ↦ scaledBandWindowConfiguration s z (B i) A),
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance⟩

/-- All windows are taken from the same unit planar Poisson sample. -/
def unitWindowFamilyLaw {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBb : ∀ i,Bornology.IsBounded (B i)) : ProbabilityMeasure (I → PlanarVagueMeasure) :=
  let h : Measurable (fun x i ↦ PlanarPoissonSample.restrictedConfiguration (B i) x) :=
    Measurable.of_eval fun i ↦ PlanarPoissonSample.measurable_restrictedConfiguration (hB i) (hBb i)
  ⟨PlanarPoissonSample.law.map (fun x i ↦ PlanarPoissonSample.restrictedConfiguration (B i) x),
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance⟩

theorem unitWindowFamilyLaw_toMeasure_eq_pi_of_areaDisjoint {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i ≠ j → volume (B i∩B j)=0) :
    (unitWindowFamilyLaw hB hBb : Measure (I → PlanarVagueMeasure)) =
      Measure.pi (fun i ↦ (FinitePlanarPoisson.windowLaw (B i) (hBb i):Measure PlanarVagueMeasure)) :=
  PlanarPoissonSample.map_law_restrictedConfigurations_eq_pi_of_areaDisjoint B hB hBb hDis

theorem map_windowImageBandConfigurationLaw_decode {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    (K : ℕ) {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hBK : ∀ i,B i ⊆ closedBall (0:ℂ) (K:ℝ)) :
    (windowImageBandConfigurationLaw μ s z hB (T:=fun i w ↦ w+windowFamilyShift K i)
      (fun i ↦ measurable_id.add_const (windowFamilyShift K i))).map (decodeShiftedWindowFamily K) =
      windowFamilyBandConfigurationLaw μ s z hB := by
  let T (i : I) (w : ℂ) := w+windowFamilyShift K i
  have hT (i : I) : Measurable (T i) := measurable_id.add_const (windowFamilyShift K i)
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (windowImageBandConfiguration s z B T)).map (decodeShiftedWindowFamily K) =
    μ.map (fun A i ↦ scaledBandWindowConfiguration s z (B i) A)
  rw [Measure.map_map (continuous_decodeShiftedWindowFamily K).measurable
    (measurable_windowImageBandConfiguration s z hB hT)]
  congr 1
  funext A i
  let x := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  apply ext_measure
  change (decodeShiftedWindowFamily K (FinitePlanarPoisson.windowImageConfiguration B T
    (FinitePlanarPoisson.stateOfFin x)) i).measure =
    (FinitePlanarPoisson.configuration (FinitePlanarPoisson.windowState (B i) x)).measure
  rw [FinitePlanarPoisson.measure_configuration_windowState_eq_restrict (B i) (hB i)]
  apply decodeShiftedWindowFamily_measure K hB hBK
  rw [FinitePlanarPoisson.measure_windowImageConfiguration hB hT,FinitePlanarPoisson.configuration_stateOfFin]

theorem map_unitWindowImageLaw_decode (K : ℕ) {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hBK : ∀ i,B i ⊆ closedBall (0:ℂ) (K:ℝ)) :
    (unitWindowImageLaw hB hBb (T:=fun i w ↦ w+windowFamilyShift K i)
      (fun i ↦ measurable_id.add_const (windowFamilyShift K i))).map (decodeShiftedWindowFamily K) =
      unitWindowFamilyLaw hB hBb := by
  let T (i : I) (w : ℂ) := w+windowFamilyShift K i
  have hT (i : I) : Measurable (T i) := measurable_id.add_const (windowFamilyShift K i)
  apply ProbabilityMeasure.toMeasure_injective
  change (unitWindowImageLaw hB hBb hT : Measure PlanarVagueMeasure).map (decodeShiftedWindowFamily K) =
    PlanarPoissonSample.law.map (fun x i ↦ PlanarPoissonSample.restrictedConfiguration (B i) x)
  rw [← PlanarPoissonSample.map_law_imageConfiguration hB hBb hT,
    Measure.map_map (continuous_decodeShiftedWindowFamily K).measurable
      (PlanarPoissonSample.measurable_imageConfiguration hB hBb hT)]
  congr 1
  funext x i
  apply ext_measure
  change (decodeShiftedWindowFamily K (PlanarPoissonSample.imageConfiguration B T hBb x) i).measure =
    (PlanarPoissonSample.atoms x).restrict (B i)
  exact decodeShiftedWindowFamily_measure K hB hBK rfl i

universe u

def BulkWindowFamilyPointProcessLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ → ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (B : I → Set ℂ),
      ∀ (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
        (z : ℕ → ℂ), (∀ n,z n∈bulk δ) →
        Tendsto (fun n ↦
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
          windowFamilyBandConfigurationLaw (M (W n) (L n)) s (z n) hB)
          atTop (𝓝 (unitWindowFamilyLaw hB hBb))

theorem bulkWindowFamilyPointProcessLimit_of_image
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ → ℂ → ℝ} (hImage : BulkWindowImagePointProcessLimit.{u} M ν) :
    BulkWindowFamilyPointProcessLimit.{u} M ν := by
  intro δ hδ hδ' W L hW hL hN hScale J _ B hB hBb z hz
  obtain ⟨R,_,hBR⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  obtain ⟨K,hKR⟩ := exists_nat_gt R
  have hBK (i : J) : B i ⊆ closedBall (0:ℂ) (K:ℝ) :=
    (subset_iUnion B i).trans (hBR.trans ((ball_subset_ball hKR.le).trans ball_subset_closedBall))
  have hT (i : J) : Measurable (fun w : ℂ ↦ w+windowFamilyShift K i) :=
    measurable_id.add_const (windowFamilyShift K i)
  have h := hImage δ hδ hδ' W L hW hL hN hScale J B _ hB hBb hT z hz
  have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_decodeShiftedWindowFamily (I:=J) K)
  simpa only [map_windowImageBandConfigurationLaw_decode _ _ _ K hB hBK,
    map_unitWindowImageLaw_decode K hB hBb hBK] using hMapped

end NHBandPoisson
