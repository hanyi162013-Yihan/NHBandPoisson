module

public import NHBandPoisson.CrossoverCompactDefectHaarChart
public import NHBandPoisson.GinibreProductExponentialOpenChart
public import NHBandPoisson.DependentDensityProduct

/-! A product of intact group steps has the exact flat Haar
constant for each retained coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => (Fin k × Fin k → ℝ)

set_option maxHeartbeats 4500000 in
theorem exists_crossoverCompactFrobeniusProductHaarChart_le (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ s ∧ 0 < B ∧
      let E := @ginibreHermitianCoordinateExp k
      let C := crossoverCompactHeatCoordinates (k := k) 1
      let S := Metric.ball (0 : V[k]) r
      MeasurableSet (E '' S) ∧ ∀ {I : Type} [Fintype I],
        ∀ (f : (I → U[k]) → ℝ≥0∞), Measurable f →
        (∫⁻ u : I → U[k] in Set.univ.pi (fun _ => E '' S), f u
          ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) ≤
          ENNReal.ofReal (ginibreFlatCompactVolumeConstant k)^Fintype.card I *
            ∫⁻ x : I → V[k] in Set.univ.pi (fun _ => C ⁻¹' S),
              ENNReal.ofReal (Real.exp (B * ∑ i, ∑ p, (x i p)^2)) * f (fun i => E (C (x i))) := by
  obtain ⟨r, B, hr, hrs, hB, hS, hρ, hMap, hBound⟩ := exists_crossoverCompactFrobeniusHaarChart_density k hs
  refine ⟨r,B,hr,hrs,hB,hS,?_⟩
  intro I _ f hf
  classical
  let E := @ginibreHermitianCoordinateExp k
  let C := crossoverCompactHeatCoordinates (k := k) 1
  let S := Metric.ball (0 : V[k]) r
  let D := C ⁻¹' S
  let ρ := crossoverCompactFrobeniusHaarDensity k r
  let μ := (volume : Measure V[k]).withDensity ρ
  let ν := complexUnitaryHaar (Fin k)
  let F (x : I → V[k]) (i : I) := E (C (x i))
  let c := ENNReal.ofReal (ginibreFlatCompactVolumeConstant k)
  have hC : Continuous C := by unfold C crossoverCompactHeatCoordinates; fun_prop
  have hEC : Measurable (E ∘ C) := measurable_ginibreHermitianCoordinateExp.comp hC.measurable
  have hMF : Measurable F := measurable_pi_iff.mpr fun i => hEC.comp (measurable_pi_apply i)
  have hMap' : μ.map (E ∘ C) = ν.restrict (E '' S) := hMap
  let : IsFiniteMeasure (μ.map (E ∘ C)) := by rw [hMap']; infer_instance
  let : IsFiniteMeasure μ := ⟨by
    have hFin := measure_lt_top (μ.map (E ∘ C)) univ
    simpa only [Measure.map_apply hEC MeasurableSet.univ, preimage_univ] using hFin⟩
  have hPi : (Measure.pi (fun _ : I => μ)).map F =
      (Measure.pi (fun _ : I => ν)).restrict (Set.univ.pi (fun _ => E '' S)) := by
    have hh := Measure.pi_map_pi (μ := fun _ : I => μ) (f := fun _ => E ∘ C)
      (fun _ => hEC.aemeasurable)
    change (Measure.pi (fun _ : I => μ)).map F = _ at hh
    rw [hh]
    simp_rw [hMap']
    exact (Measure.restrict_pi_pi (fun _ : I => ν) (fun _ => E '' S)).symm
  have hDensity : Measure.pi (fun _ : I => μ) =
      (volume : Measure (I → V[k])).withDensity (fun x => ∏ i, ρ (x i)) :=
    pi_eq_withDensity_dependent_prod (fun _ : I => ρ) (fun _ => hρ) (fun _ => inferInstance)
  change (∫⁻ u, f u ∂(Measure.pi (fun _ : I => ν)).restrict (Set.univ.pi (fun _ => E '' S))) ≤
    c^Fintype.card I * ∫⁻ x in Set.univ.pi (fun _ : I => D),
      ENNReal.ofReal (Real.exp (B * ∑ i, ∑ p, (x i p)^2)) * f (F x)
  rw [← hPi, lintegral_map hf hMF, hDensity]
  have hProd : Measurable (fun x : I → V[k] => ∏ i, ρ (x i)) :=
    Finset.measurable_fun_prod _ fun i _ => hρ.comp (measurable_pi_apply i)
  have hFF : Measurable (fun x => f (F x)) := hf.comp hMF
  rw [lintegral_withDensity_eq_lintegral_mul _ hProd hFF,
    ← lintegral_indicator (MeasurableSet.univ_pi fun _ => hC.measurable Metric.isOpen_ball.measurableSet),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro x
  change (∏ i, ρ (x i)) * f (F x) ≤
    c^Fintype.card I * (Set.univ.pi fun _ : I => D).indicator
      (fun y => ENNReal.ofReal (Real.exp (B * ∑ i, ∑ p, (y i p)^2)) * f (F y)) x
  have hLocalBound (z : V[k]) :
      ρ z ≤ D.indicator (fun y => c * ENNReal.ofReal (Real.exp (B * ∑ p, (y p)^2))) z := hBound z
  by_cases hx : x ∈ Set.univ.pi (fun _ : I => D)
  · rw [indicator_of_mem hx]
    have hLocal (i : I) : ρ (x i) ≤ c * ENNReal.ofReal (Real.exp (B * ∑ p, (x i p)^2)) := by
      have hi : x i ∈ D := hx i (by simp)
      simpa only [indicator_of_mem hi] using hLocalBound (x i)
    refine (mul_le_mul' (Finset.prod_le_prod fun i _ => hLocal i) le_rfl).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc,
      Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  · have hi : ∃ i : I, x i ∉ D := by simpa only [Set.mem_univ_pi, not_forall] using hx
    obtain ⟨i,hi⟩ := hi
    have hρi : ρ (x i) = 0 := by
      have h : ρ (x i) ≤ (0 : ℝ≥0∞) := by
        simpa only [indicator_of_notMem hi] using hLocalBound (x i)
      exact le_antisymm h (by positivity)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hρi, zero_mul]
    exact bot_le

end NHBandPoisson
