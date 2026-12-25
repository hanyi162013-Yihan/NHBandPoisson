module

public import NHBandPoisson.PlanarVagueMeasureEmbedding
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Pulling a locally finite measure back through an open chart is
continuous in the vague topology because compact tests extend by zero. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Function
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

variable {U : Set ℂ}

def openChartLocation (e : ℂ ≃ₜ U) (z : ℂ) : ℂ := (e z).val

theorem range_openChartLocation (e : ℂ ≃ₜ U) : range (openChartLocation e) = U := by
  rw [show openChartLocation e = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq,
    image_univ, Subtype.range_coe]

theorem measurableEmbedding_openChartLocation (e : ℂ ≃ₜ U) (hU : IsOpen U) :
    MeasurableEmbedding (openChartLocation e) :=
  (MeasurableEmbedding.subtype_coe hU.measurableSet).comp e.measurableEmbedding

theorem isFiniteMeasure_openChart (e : ℂ ≃ₜ U) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : PlanarVagueMeasure) : IsFiniteMeasure (p.measure.comap (openChartLocation e)) := by
  constructor
  rw [(measurableEmbedding_openChartLocation e hU).comap_apply, image_univ, range_openChartLocation]
  · exact (measure_mono subset_closure).trans_lt hUb.isCompact_closure.measure_lt_top

def readOpenChart (e : ℂ ≃ₜ U) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : PlanarVagueMeasure) : PlanarVagueMeasure :=
  let : IsFiniteMeasure (p.measure.comap (openChartLocation e)) := isFiniteMeasure_openChart e hU hUb p
  ⟨p.measure.comap (openChartLocation e),inferInstance⟩

theorem measure_readOpenChart (e : ℂ ≃ₜ U) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : PlanarVagueMeasure) :
    (readOpenChart e hU hUb p).measure = p.measure.comap (openChartLocation e) := rfl

def openChartVagueTest (e : ℂ ≃ₜ U) (hU : IsOpen U) (f : C_c(ℂ,ℝ)) : C_c(ℂ,ℝ) :=
  let g : U → ℝ := f ∘ e.symm
  let hg := f.hasCompactSupport.comp_homeomorph e.symm
  ⟨⟨Subtype.val.extend g 0,
      HasCompactSupport.continuous_extend_zero hU (f.continuous.comp e.symm.continuous) hg⟩,
    hg.extend_zero continuous_subtype_val⟩

theorem openChartVagueTest_apply_location (e : ℂ ≃ₜ U) (hU : IsOpen U) (f : C_c(ℂ,ℝ)) (z : ℂ) :
    openChartVagueTest e hU f (openChartLocation e z) = f z := by
  change Subtype.val.extend (f ∘ e.symm) 0 (e z).val = _
  rw [Subtype.val_injective.extend_apply,Function.comp_apply,e.symm_apply_apply]

theorem openChartVagueTest_eq_zero_of_notMem (e : ℂ ≃ₜ U) (hU : IsOpen U) (f : C_c(ℂ,ℝ))
    {z : ℂ} (hz : z ∉ U) : openChartVagueTest e hU f z = 0 := by
  change Subtype.val.extend (f ∘ e.symm) 0 z = _
  exact extend_apply' _ _ _ (fun ⟨w,hw⟩ ↦ hz (hw ▸ w.property))

theorem continuous_readOpenChart (e : ℂ ≃ₜ U) (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Continuous (readOpenChart e hU hUb) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  let F := openChartVagueTest e hU f
  have he : testIntegral f ∘ readOpenChart e hU hUb = testIntegral F := by
    funext p
    let hE := measurableEmbedding_openChartLocation e hU
    change (∫ z,f z ∂p.measure.comap (openChartLocation e)) = ∫ z,F z ∂p.measure
    calc
      _ = ∫ z,F (openChartLocation e z) ∂p.measure.comap (openChartLocation e) := by
        simp_rw [F,openChartVagueTest_apply_location]
      _ = ∫ z,F z ∂(p.measure.comap (openChartLocation e)).map (openChartLocation e) :=
        (hE.integral_map (fun z ↦ F z)).symm
      _ = ∫ z,F z ∂p.measure.restrict U := by rw [hE.map_comap,range_openChartLocation]
      _ = _ := by
        rw [← integral_indicator hU.measurableSet]
        apply integral_congr_ae
        exact ae_of_all _ (fun z ↦ indicator_apply_eq_self.mpr (fun hz ↦
          openChartVagueTest_eq_zero_of_notMem e hU f hz))
  rw [he]
  exact continuous_testIntegral F

end NHBandPoisson.PlanarVagueMeasure
