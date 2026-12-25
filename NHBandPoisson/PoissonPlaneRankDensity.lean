module

public import NHBandPoisson.PoissonOrderedPlanePrefixDensity
public import NHBandPoisson.PoissonArrivalGammaLaw
public import NHBandPoisson.EntryDensity

/-! Each individual planar rank has an explicit radial density. At
rank zero it is a centered circular Gaussian. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_nearestDirection_radialAreaArrival (k : ℕ) :
    law.map (fun x ↦ (nearestDirections x k, radialAreaArrival x k)) =
      uniformPlanarDirectionLaw.prod (gammaMeasure ((k : ℝ) + 1) 1) := by
  let i := Fin.last k
  let U (x : State) := ((fun j : Fin (k + 1) ↦ nearestDirections x j.val),
    fun j : Fin (k + 1) ↦ radialAreaArrival x j.val)
  let P (y : Fin (k + 1) → PlanarDirection) := y i
  let Q (y : Fin (k + 1) → ℝ) := y i
  have hU : Measurable U := (measurable_pi_iff.mpr fun j : Fin (k + 1) ↦
    (measurable_pi_apply j.val).comp measurable_nearestDirections).prodMk
    (measurable_pi_iff.mpr fun j : Fin (k + 1) ↦ (measurable_pi_apply j.val).comp measurable_radialAreaArrival)
  have hP : Measurable P := measurable_pi_apply i
  have hQ : Measurable Q := measurable_pi_apply i
  have hArea : ((volume : Measure (Fin (k + 1) → ℝ)).withDensity radialArrivalPrefixDensity).map Q =
      gammaMeasure ((k : ℝ) + 1) 1 := by
    let A (x : State) (j : Fin (k + 1)) := radialAreaArrival x j.val
    have hA : Measurable A := measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.val).comp measurable_radialAreaArrival
    rw [← map_law_radialAreaArrival_prefix k]
    change (law.map A).map Q = _
    rw [Measure.map_map hQ hA]
    exact map_law_radialAreaArrival_gamma k
  change law.map (Prod.map P Q ∘ U) = _
  rw [← Measure.map_map (hP.prodMap hQ) hU,
    show law.map U = _ from map_law_nearestDirections_radialAreaArrival_prefix k,
    ← Measure.map_prod_map _ _ hP hQ, hArea, (measurePreserving_eval (fun _ ↦ uniformPlanarDirectionLaw) i).map_eq]

private theorem withDensity_radialAreaLebesgue_gamma (k : ℕ) :
    radialAreaLebesgue.withDensity (gammaPDF ((k : ℝ) + 1) 1) = gammaMeasure ((k : ℝ) + 1) 1 := by
  unfold radialAreaLebesgue gammaMeasure
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  by_cases hx : x ∈ Ici (0 : ℝ)
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, gammaPDF_of_neg (lt_of_not_ge hx)]

theorem map_law_radialSpectralPoint_density (k : ℕ) :
    law.map (fun x ↦ radialSpectralPoint x k) =
      (volume : Measure ℂ).withDensity (fun z ↦ gammaPDF ((k : ℝ) + 1) 1 (radialArea z)) := by
  let T := radialDirectionCoordinates
  let R := pointFromRadialDirection
  let F (x : State) := radialSpectralPoint x k
  let w (a : ℝ) := gammaPDF ((k : ℝ) + 1) 1 a
  let μ : Measure ℂ := volume
  have hT : Measurable T := measurable_radialDirectionCoordinates
  have hR : Measurable R := continuous_pointFromRadialDirection.measurable
  have hF : Measurable F := measurable_radialSpectralPoint k
  have hW : Measurable w := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hRef : (μ.withDensity (w ∘ radialArea)).map T =
      uniformPlanarDirectionLaw.prod (gammaMeasure ((k : ℝ) + 1) 1) := by
    change (μ.withDensity ((w ∘ Prod.snd) ∘ T)).map T = _
    rw [map_withDensity_comp_of_measurePreserving ⟨hT, volume_map_radialDirectionCoordinates⟩ (hW.comp measurable_snd)]
    change (uniformPlanarDirectionLaw.prod radialAreaLebesgue).withDensity
      (fun p : PlanarDirection × ℝ ↦ w p.2) = _
    rw [← prod_withDensity_right hW, withDensity_radialAreaLebesgue_gamma]
  have hActual : (law.map F).map T = uniformPlanarDirectionLaw.prod (gammaMeasure ((k : ℝ) + 1) 1) := by
    rw [Measure.map_map hT hF]
    exact map_law_nearestDirection_radialAreaArrival k
  have hInv : R ∘ T = id := funext pointFromRadialDirection_radialDirectionCoordinates
  have hMap := congrArg (Measure.map R) (hActual.trans hRef.symm)
  rw [Measure.map_map hR hT, Measure.map_map hR hT, hInv, Measure.map_id, Measure.map_id] at hMap
  exact hMap

theorem map_law_radialSpectralPoint_exp_density (k : ℕ) :
    law.map (fun x ↦ radialSpectralPoint x k) =
      (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal
        (Real.exp (-radialArea z) * radialArea z ^ k / (k.factorial : ℝ))) := by
  rw [map_law_radialSpectralPoint_density]
  congr 1
  funext z
  change ENNReal.ofReal (gammaPDFReal ((k : ℝ) + 1) 1 (radialArea z)) = _
  rw [gammaPDFReal_unitRate_nat_add_one k (radialArea_nonneg z)]
  rfl

theorem map_law_nearestSpectralPoint_circularGaussian :
    law.map (fun x ↦ radialSpectralPoint x 0) = circularGaussian ((2 * Real.pi.toNNReal)⁻¹) := by
  let σ : ℝ≥0 := (2 * Real.pi.toNNReal)⁻¹
  have hσ : 0 < σ := by unfold σ; positivity
  change law.map (fun x ↦ radialSpectralPoint x 0) = circularGaussian σ
  rw [map_law_radialSpectralPoint_exp_density 0, circularGaussian_eq_withDensity hσ.ne']
  congr 1
  funext z
  have hReal : (σ : ℝ) = (2 * Real.pi)⁻¹ := by
    simp [σ, Real.toNNReal_of_nonneg Real.pi_pos.le]
  rw [circularGaussianDensity_eq_radial hσ, hReal]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  congr 1
  unfold radialArea
  field_simp [Real.pi_pos.ne']

end NHBandPoisson.PlanarPoissonSample
