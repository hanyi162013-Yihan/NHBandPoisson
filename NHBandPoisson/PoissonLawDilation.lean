module

public import NHBandPoisson.PositiveVagueDilation
public import NHBandPoisson.PlanarVagueSecondCountable
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! Dilation can be performed before or after taking the distributional
limit. It changes planar Poisson intensity by the inverse square. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology CompactlySupported ENNReal

namespace NHBandPoisson

def dilatedPlanarLaw (r : Ioi (0:ℝ)) (μ : ProbabilityMeasure PlanarVagueMeasure) :
    ProbabilityMeasure PlanarVagueMeasure :=
  μ.map (PlanarVagueMeasure.dilate r)

theorem map_prod_diracProba_dilate_eq (r : Ioi (0:ℝ)) (μ : ProbabilityMeasure PlanarVagueMeasure) :
    ((diracProba r).prod μ).map (fun p : Ioi (0:ℝ) × PlanarVagueMeasure ↦
      PlanarVagueMeasure.dilate p.1 p.2)=dilatedPlanarLaw r μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.dirac r).prod (μ : Measure PlanarVagueMeasure)).map
    (fun p : Ioi (0:ℝ) × PlanarVagueMeasure ↦ PlanarVagueMeasure.dilate p.1 p.2)=_
  have hPair : Measurable (Prod.mk r : PlanarVagueMeasure → Ioi (0:ℝ) × PlanarVagueMeasure) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod,Measure.map_map PlanarVagueMeasure.continuous_dilate.measurable hPair]
  rfl

theorem tendsto_dilatedPlanarLaw {I : Type*} {l : Filter I}
    {r : I → Ioi (0:ℝ)} {a : Ioi (0:ℝ)} (hr : Tendsto r l (𝓝 a))
    {μ : I → ProbabilityMeasure PlanarVagueMeasure} {ν : ProbabilityMeasure PlanarVagueMeasure}
    (hμ : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun i ↦ dilatedPlanarLaw (r i) (μ i)) l (𝓝 (dilatedPlanarLaw a ν)) := by
  have hDir : Tendsto (fun i ↦ diracProba (r i)) l (𝓝 (diracProba a)) :=
    continuous_diracProba.continuousAt.tendsto.comp hr
  have hProd : Tendsto (fun i ↦ (diracProba (r i)).prod (μ i)) l (𝓝 ((diracProba a).prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hμ)
  simpa only [map_prod_diracProba_dilate_eq] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd PlanarVagueMeasure.continuous_dilate

theorem volume_map_positiveSmul (r : Ioi (0:ℝ)) :
    (volume : Measure ℂ).map (fun z : ℂ ↦ (r:ℝ) • z)=
      ENNReal.ofReal (((r:ℝ)^2)⁻¹) • (volume : Measure ℂ) := by
  simpa only [Complex.finrank_real_complex,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (r:ℝ)))] using
    Measure.map_addHaar_smul (volume : Measure ℂ) r.property.ne'

theorem integral_dilatedUnitPlanarPoissonLaw_laplace (r : Ioi (0:ℝ)) (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂dilatedPlanarLaw r unitPlanarPoissonLaw)=
      Real.exp (-((((r:ℝ)^2)⁻¹)*(∫ z,1-Real.exp (-f.val z)))) := by
  let g : PlanarLaplaceTest :=
    ⟨PlanarVagueMeasure.properMapVagueTest (PlanarVagueMeasure.isProperMap_positiveSmul r) f.val,
      fun z ↦ f.property ((r:ℝ) • z)⟩
  have hΦ : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  change (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂
    ((unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map (PlanarVagueMeasure.dilate r)))=_
  rw [integral_map (PlanarVagueMeasure.continuous_dilate_fixed r).measurable.aemeasurable
    hΦ.aestronglyMeasurable]
  have hLap (p : PlanarVagueMeasure) :
      (PlanarVagueMeasure.laplace (PlanarVagueMeasure.dilate r p) f : ℝ)=PlanarVagueMeasure.laplace p g := by
    change Real.exp (-PlanarVagueMeasure.testIntegral f.val (PlanarVagueMeasure.dilate r p))=
      Real.exp (-PlanarVagueMeasure.testIntegral g.val p)
    congr 2
    exact PlanarVagueMeasure.testIntegral_mapProper (PlanarVagueMeasure.isProperMap_positiveSmul r) f.val p
  simp_rw [hLap]
  rw [integral_unitPlanarPoissonLaw_laplace,unitPlanarPoissonLaplace]
  congr 2
  let H (z : ℂ) := 1-Real.exp (-f.val z)
  have hH : Continuous H :=
    continuous_const.sub (Real.continuous_exp.comp f.val.continuous.neg)
  change (∫ z,H ((r:ℝ) • z))=(((r:ℝ)^2)⁻¹)*(∫ z,H z)
  have hM : Measurable (fun z : ℂ ↦ (r:ℝ) • z) := measurable_const_smul _
  rw [← integral_map hM.aemeasurable hH.measurable.aestronglyMeasurable,volume_map_positiveSmul,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),smul_eq_mul]

end NHBandPoisson
