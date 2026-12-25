module

public import NHBandPoisson.PoissonRadialDirectionIntensity
public import NHBandPoisson.FinitePoissonMeasurableMarks

/-! In a bounded time window, the Poisson times and uniform directions
are sampled independently, with the Poisson count drawn separately. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_radialDirectionCoordinates_restrict {B : Set ℝ} (hB : MeasurableSet B) :
    (((volume : Measure ℂ).restrict (radialArea ⁻¹' B)).map radialDirectionCoordinates)=
      uniformPlanarDirectionLaw.prod (radialAreaLebesgue.restrict B) := by
  have hProd : MeasurableSet ((univ : Set PlanarDirection)×ˢB) := MeasurableSet.univ.prod hB
  have hEq : (((volume : Measure ℂ).restrict (radialArea ⁻¹' B)).map radialDirectionCoordinates)=
      ((volume : Measure ℂ).map radialDirectionCoordinates).restrict ((univ : Set PlanarDirection)×ˢB) := by
    ext D hD
    rw [Measure.map_apply measurable_radialDirectionCoordinates hD,
      Measure.restrict_apply (measurable_radialDirectionCoordinates hD),
      Measure.restrict_apply hD,Measure.map_apply measurable_radialDirectionCoordinates (hD.inter hProd),
      preimage_inter]
    congr 2
    ext z
    simp [radialDirectionCoordinates]
  rw [hEq,volume_map_radialDirectionCoordinates,← Measure.prod_restrict,Measure.restrict_univ]

def radialAreaWindowCountIntensity (B : Set ℝ) : Measure ℂ :=
  (volume : Measure ℂ).restrict (radialArea ⁻¹' B)

theorem isFiniteMeasure_radialAreaWindowCountIntensity {B : Set ℝ} (hBb : Bornology.IsBounded B) :
    IsFiniteMeasure (radialAreaWindowCountIntensity B) := by
  constructor
  rw [radialAreaWindowCountIntensity,Measure.restrict_apply_univ]
  exact FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_radialArea_preimage hBb)

theorem radialAreaWindowCountIntensity_univ {B : Set ℝ} (hB : MeasurableSet B) :
    radialAreaWindowCountIntensity B univ=radialAreaLebesgue B := by
  rw [radialAreaWindowCountIntensity,Measure.restrict_apply_univ,radialAreaLebesgue_apply hB]

theorem radialArea_markedPositions {B : Set ℝ} (hB : MeasurableSet B) (hPos : radialAreaLebesgue B≠0) :
    (FinitePlanarPoisson.positions (radialAreaWindowCountIntensity B)).map radialDirectionCoordinates=
      uniformPlanarDirectionLaw.prod ((radialAreaLebesgue B)⁻¹ • radialAreaLebesgue.restrict B) := by
  unfold FinitePlanarPoisson.positions
  rw [radialAreaWindowCountIntensity_univ hB,ite_eq_right hPos,Measure.map_smul _ measurable_radialDirectionCoordinates.aemeasurable,
    show (radialAreaWindowCountIntensity B).map radialDirectionCoordinates =
      uniformPlanarDirectionLaw.prod (radialAreaLebesgue.restrict B) from map_radialDirectionCoordinates_restrict hB,
    Measure.prod_smul_right]

theorem unitPlanarPoisson_radialDirectionWindowLaw {B : Set ℝ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (hPos : radialAreaLebesgue B≠0) :
    PlanarPoissonSample.law.map (fun x ↦
      ((PlanarPoissonSample.atoms x).restrict (radialArea ⁻¹' B)).map radialDirectionCoordinates)=
      ((poissonMeasure (radialAreaLebesgue B).toNNReal).prod
        (Measure.infinitePi (fun _ : ℕ ↦
          uniformPlanarDirectionLaw.prod ((radialAreaLebesgue B)⁻¹ • radialAreaLebesgue.restrict B)))).map
        FinitePlanarPoisson.prefixCountingMeasure := by
  let U := radialArea ⁻¹' B
  have hU : MeasurableSet U := continuous_radialArea.measurable hB
  have hUb : Bornology.IsBounded U := isBounded_radialArea_preimage hBb
  let σ := radialAreaWindowCountIntensity B
  let : IsFiniteMeasure σ := isFiniteMeasure_radialAreaWindowCountIntensity hBb
  let F (x : PlanarPoissonSample.State) := (PlanarPoissonSample.atoms x).restrict U
  have hF : Measurable F := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simp_rw [F,Measure.restrict_apply hD]
    exact PlanarPoissonSample.measurable_atoms_apply (hD.inter hU)
  have hLaw : PlanarPoissonSample.law.map F=FinitePlanarPoisson.countingMeasureLaw σ := by
    rw [PlanarPoissonSample.map_law_restrictedMeasure hU hUb]
    unfold PlanarPoissonSample.restrictedMeasureLaw FinitePlanarPoisson.countingMeasureLaw
    change (((FinitePlanarPoisson.stateLaw σ).map FinitePlanarPoisson.configuration).map
      PlanarVagueMeasure.measure)=_
    rw [Measure.map_map PlanarVagueMeasure.measurable_measure
      FinitePlanarPoisson.continuous_configuration.measurable]
  change PlanarPoissonSample.law.map (Measure.map radialDirectionCoordinates ∘ F)=_
  rw [← Measure.map_map (Measure.measurable_map radialDirectionCoordinates measurable_radialDirectionCoordinates) hF,
    hLaw,FinitePlanarPoisson.map_countingMeasureLaw_eq_markedPrefix σ measurable_radialDirectionCoordinates]
  have hRate : FinitePlanarPoisson.rate σ=(radialAreaLebesgue B).toNNReal := by
    unfold FinitePlanarPoisson.rate
    rw [radialAreaWindowCountIntensity_univ hB]
  simp only [hRate,show (FinitePlanarPoisson.positions σ).map radialDirectionCoordinates=_
    from radialArea_markedPositions hB hPos]

end NHBandPoisson
