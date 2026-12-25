module

public import NHBandPoisson.FinitePoissonWindowImages
public import NHBandPoisson.BorelWindowPointProcessLimit

/-! Laws of the images of selected unfolded eigenvalues, and the
corresponding laws for the unit planar Poisson process. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

noncomputable section

namespace FinitePlanarPoisson

def stateOfFin {n : ℕ} (x : Fin n→ℂ) : State :=
  (n,fun j ↦ if h : j<n then x ⟨j,h⟩ else 0)

theorem measurable_stateOfFin (n : ℕ) : Measurable (stateOfFin (n:=n)) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j<n
  · simpa only [dite_eq_left hj] using
      (measurable_pi_apply (⟨j,hj⟩:Fin n) : Measurable (fun x : Fin n→ℂ ↦ x ⟨j,hj⟩))
  · simp only [dite_eq_right hj]
    exact measurable_const

theorem stateLaplace_stateOfFin {n : ℕ} (f : ℂ→ℝ) (x : Fin n→ℂ) :
    stateLaplace f (stateOfFin x)=Real.exp (-(∑ j,f (x j))) := by
  change Real.exp (-(∑ j∈Finset.range n,f ((stateOfFin x).2 j)))=_
  rw [← Fin.sum_univ_eq_sum_range]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  change f (if h : j.val<n then x ⟨j.val,h⟩ else 0)=f (x j)
  rw [dite_eq_left j.isLt]

end FinitePlanarPoisson

variable {I : Type*} [Fintype I]

def windowImageBandConfiguration {W L : ℕ} (s : ℝ) (z : ℂ) (B : I→Set ℂ) (T : I→ℂ→ℂ)
    (A : BandMatrix W L) : PlanarVagueMeasure :=
  windowImageConfiguration B T (stateOfFin (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))

theorem measurable_windowImageBandConfiguration {W L : ℕ} (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    Measurable (windowImageBandConfiguration (W:=W) (L:=L) s z B T) :=
  (measurable_windowImageConfiguration hB hT).comp
    ((measurable_stateOfFin _).comp (measurable_unfoldedRingEigenvalues s z))

def windowImageBandConfigurationLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i)) :
    ProbabilityMeasure PlanarVagueMeasure :=
  ⟨μ.map (windowImageBandConfiguration s z B T),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_windowImageBandConfiguration s z hB hT).aemeasurable).mpr inferInstance⟩

theorem integral_windowImageBandConfigurationLaw_laplace {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} {T : I→ℂ→ℂ} (hB : ∀ i,MeasurableSet (B i)) (hT : ∀ i,Measurable (T i))
    (f : PlanarLaplaceTest) :
    (∫ p,(laplace p f:ℝ) ∂windowImageBandConfigurationLaw μ s z hB hT)=
      ∫ A,Real.exp (-(∑ j,windowImageTest B T f.val ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ := by
  have hL : Continuous (fun p : PlanarVagueMeasure ↦ (laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p,(laplace p f:ℝ) ∂μ.map (windowImageBandConfiguration s z B T))=_
  rw [integral_map (measurable_windowImageBandConfiguration s z hB hT).aemeasurable hL.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change (laplace (windowImageConfiguration B T (stateOfFin
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))) f:ℝ)=_
  rw [laplace_windowImageConfiguration hB hT,stateLaplace_stateOfFin]

/-- The window images of one unit planar Poisson process. Points in
overlapping source windows are transformed by each applicable map. -/
def unitWindowImageLaw {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    ProbabilityMeasure PlanarVagueMeasure :=
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict (⋃ i,B i)) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top (Bornology.isBounded_iUnion.mpr hBb)).ne
  windowImageLaw ((volume:Measure ℂ).restrict (⋃ i,B i)) hB hT

theorem unitWindowImageLaw_innerRegular {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    (unitWindowImageLaw hB hBb hT:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict (⋃ i,B i)) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top (Bornology.isBounded_iUnion.mpr hBb)).ne
  exact windowImageLaw_innerRegular (volume.restrict (⋃ i,B i)) hB hT

theorem windowImageTest_eq_zero_of_notMem_union {B : I→Set ℂ} (T : I→ℂ→ℂ) (f : ℂ→ℝ)
    {z : ℂ} (hz : z∉⋃ i,B i) : windowImageTest B T f z=0 :=
  Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ hz ((subset_iUnion B i) h)) _

theorem integral_unitWindowImageLaw_laplace {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i))
    (f : PlanarLaplaceTest) :
    (∫ p,(laplace p f:ℝ) ∂unitWindowImageLaw hB hBb hT)=unitPlanarPoissonLaplace (windowImageTest B T f.val) := by
  let U := ⋃ i,B i
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict U) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top (Bornology.isBounded_iUnion.mpr hBb)).ne
  change (∫ p,(laplace p f:ℝ) ∂windowImageLaw (volume.restrict U) hB hT)=_
  rw [integral_windowImageLaw_laplace,unitPlanarPoissonLaplace,← integral_indicator (MeasurableSet.iUnion hB)]
  congr 1
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change U.indicator (fun w ↦ 1-Real.exp (-windowImageTest B T f.val w)) z=
    1-Real.exp (-windowImageTest B T f.val z)
  by_cases hz : z∈U
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz,windowImageTest_eq_zero_of_notMem_union T f.val hz,neg_zero,Real.exp_zero,sub_self]

end

end NHBandPoisson
