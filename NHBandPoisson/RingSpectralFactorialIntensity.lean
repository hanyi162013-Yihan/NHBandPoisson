module

public import NHBandPoisson.MeanSpectralDensity
public import NHBandPoisson.FiniteWindowConfigurationState
public import NHBandPoisson.PlanarVagueMeasurableRestriction
public import Mathlib.Data.Fintype.CardEmbedding

/-! The higher factorial intensities count ordered tuples of distinct
labels of the actual Gaussian band spectrum with algebraic multiplicity. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

abbrev BandEigenvalueIndex (W L : ℕ) := Fin (Fintype.card (Site W L))

def bandSpectralFactorialIntensity {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (k : ℕ) (s : ℝ) (a : ℂ) : Measure (Fin k → ℂ) :=
  ∑ e : Fin k ↪ BandEigenvalueIndex W L, μ.map (fun A i ↦ (s:ℂ)*(orderedEigenvalues A (e i)-a))

theorem measurable_scaledBandEigenvalues {W L : ℕ} (s : ℝ) (a : ℂ) :
    Measurable (fun A : BandMatrix W L ↦ fun j : BandEigenvalueIndex W L ↦
      (s:ℂ)*(orderedEigenvalues A j-a)) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_orderedEigenvalues.eval (a := j)).sub_const a
    |>.const_mul (s:ℂ)

theorem lintegral_bandSpectralFactorialIntensity {W L k : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (a : ℂ)
    {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂bandSpectralFactorialIntensity μ k s a) =
      ∫⁻ A, ∑ e : Fin k ↪ BandEigenvalueIndex W L,
        f (fun i ↦ (s:ℂ)*(orderedEigenvalues A (e i)-a)) ∂μ := by
  have hE (e : Fin k ↪ BandEigenvalueIndex W L) :
      Measurable (fun A : BandMatrix W L ↦ fun i ↦ (s:ℂ)*(orderedEigenvalues A (e i)-a)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_scaledBandEigenvalues s a).eval (a := e i)
  have hF (e : Fin k ↪ BandEigenvalueIndex W L) :
      Measurable (fun A : BandMatrix W L ↦ f (fun i ↦ (s:ℂ)*(orderedEigenvalues A (e i)-a))) :=
    hf.comp (hE e)
  rw [bandSpectralFactorialIntensity,lintegral_finsetSum_measure,
    lintegral_finsetSum _ (fun e _ ↦ hF e)]
  exact Finset.sum_congr rfl fun e _ ↦ lintegral_map hf (hE e)

theorem bandSpectralFactorialIntensity_univ {W L k : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (a : ℂ) :
    bandSpectralFactorialIntensity μ k s a univ = ((W*L).descFactorial k : ℝ≥0∞) := by
  have hE (e : Fin k ↪ BandEigenvalueIndex W L) :
      Measurable (fun A : BandMatrix W L ↦ fun i ↦ (s:ℂ)*(orderedEigenvalues A (e i)-a)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_scaledBandEigenvalues s a).eval (a := e i)
  rw [bandSpectralFactorialIntensity,Measure.finsetSum_apply]
  simp [Measure.map_apply (hE _) MeasurableSet.univ,Fintype.card_embedding_eq,Site,Nat.mul_comm]

set_option maxHeartbeats 1800000 in
theorem bandSpectralFactorialIntensity_one_map_eval {W L : ℕ}
    (μ : Measure (BandMatrix W L)) :
    (bandSpectralFactorialIntensity μ 1 1 0).map (fun z ↦ z 0) = expectedSpectrum μ := by
  let e : (Fin 1 ↪ BandEigenvalueIndex W L) ≃ BandEigenvalueIndex W L :=
    { toFun := fun j ↦ j 0
      invFun := fun j ↦ ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim _ _⟩
      left_inv := fun j ↦ Function.Embedding.ext_iff.mpr fun i ↦ by
        have : i = 0 := Subsingleton.elim _ _
        rw [this]
        rfl
      right_inv := fun _ ↦ rfl }
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_pi_apply 0) hS,bandSpectralFactorialIntensity,
    Measure.finsetSum_apply,expectedSpectrum,Measure.finsetSum_apply]
  calc
    _ = ∑ j : Fin 1 ↪ BandEigenvalueIndex W L,
        μ ((fun A ↦ orderedEigenvalues A (e j)) ⁻¹' S) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Complex.ofReal_one,one_mul,sub_zero]
      have hJ : Measurable (fun A : BandMatrix W L ↦ fun i : Fin 1 ↦ orderedEigenvalues A (j i)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_orderedEigenvalues.eval (a := j i)
      rw [Measure.map_apply hJ ((measurable_pi_apply 0) hS)]
      rfl
    _ = ∑ j : BandEigenvalueIndex W L, μ ((fun A ↦ orderedEigenvalues A j) ⁻¹' S) :=
      e.sum_comp (fun j : BandEigenvalueIndex W L ↦ μ ((fun A ↦ orderedEigenvalues A j) ⁻¹' S))
    _ = _ := Finset.sum_congr rfl fun j _ ↦
      (Measure.map_apply (measurable_orderedEigenvalues.eval (a := j)) hS).symm

def bandWindowStateLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (a : ℂ) (B : Set ℂ) : Measure FinitePlanarPoisson.State :=
  μ.map (fun A ↦ FinitePlanarPoisson.windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-a)))

theorem bandWindowStateLaw_isProbabilityMeasure {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    IsProbabilityMeasure (bandWindowStateLaw μ s a B) :=
  (Measure.isProbabilityMeasure_map_iff ((FinitePlanarPoisson.measurable_windowState hB).comp
    (measurable_scaledBandEigenvalues s a)).aemeasurable).mpr inferInstance

theorem bandWindowStateLaw_map_configuration {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (bandWindowStateLaw μ s a B).map FinitePlanarPoisson.configuration =
      μ.map (fun A ↦ (PlanarVagueMeasure.ofFinite
        (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-a))).restrict B) := by
  have hState : Measurable (fun A : BandMatrix W L ↦
      FinitePlanarPoisson.windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-a))) :=
    (FinitePlanarPoisson.measurable_windowState hB).comp (measurable_scaledBandEigenvalues s a)
  rw [bandWindowStateLaw,Measure.map_map FinitePlanarPoisson.continuous_configuration.measurable hState]
  congr 1
  funext A
  exact PlanarVagueMeasure.ext_measure
    (FinitePlanarPoisson.measure_configuration_windowState_eq_restrict B hB _)

end NHBandPoisson
