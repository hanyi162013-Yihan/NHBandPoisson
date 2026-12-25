module

public import NHBandPoisson.MarkedDensitySmoothness

/-! The eigenvalue and a residual-matrix mark from a uniformly sampled
eigenvalue. Adding an independent scalar shift translates just the
eigenvalue coordinate of this observation. -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ} {X : Type*} [MeasurableSpace X]

def residualSpectrumObservationLaw (μ : Measure (BandMatrix W L)) (F : BandMatrix W L → X) :
    Measure (ℂ × X) :=
  ((Fintype.card (Site W L):ℕ):ℝ≥0∞)⁻¹ •
    ∑ j : Fin (Fintype.card (Site W L)), μ.map (fun A ↦
      (orderedEigenvalues A j,F (A-orderedEigenvalues A j • 1)))

theorem measurable_residualSpectrumObservation (F : BandMatrix W L → X) (hF : Measurable F)
    (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ (orderedEigenvalues A j,F (A-orderedEigenvalues A j • 1))) := by
  have hZ : Measurable (fun A : BandMatrix W L ↦ orderedEigenvalues A j) :=
    measurable_orderedEigenvalues.eval
  have hShift : Continuous (fun p : BandMatrix W L × ℂ ↦ p.1-p.2 • (1 : BandMatrix W L)) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  exact hZ.prodMk (hF.comp (hShift.measurable.comp (measurable_id.prodMk hZ)))

theorem lintegral_residualSpectrumObservationLaw (μ : Measure (BandMatrix W L))
    {F : BandMatrix W L → X} (hF : Measurable F) {H : ℂ × X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,H p ∂residualSpectrumObservationLaw μ F) =
      ((Fintype.card (Site W L):ℕ):ℝ≥0∞)⁻¹ *
        ∫⁻ A,∑ j,H (orderedEigenvalues A j,F (A-orderedEigenvalues A j • 1)) ∂μ := by
  have hHj (j : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ H (orderedEigenvalues A j,F (A-orderedEigenvalues A j • 1))) :=
    hH.comp (measurable_residualSpectrumObservation F hF j)
  rw [residualSpectrumObservationLaw, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_finsetSum _ (fun j _ ↦ hHj j), smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact lintegral_map hH (measurable_residualSpectrumObservation F hF j)

theorem isProbabilityMeasure_residualSpectrumObservationLaw (hW : 0 < W) (hL : 0 < L)
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] {F : BandMatrix W L → X}
    (hF : Measurable F) : IsProbabilityMeasure (residualSpectrumObservationLaw μ F) := by
  constructor
  have h := lintegral_residualSpectrumObservationLaw μ hF (measurable_const (a := (1:ℝ≥0∞)))
  simp only [lintegral_const, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, measure_univ] at h
  rw [h]
  apply ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _)
  have hN : 0 < Fintype.card (Site W L) := by
    simpa only [Site, Fintype.card_prod, Fintype.card_fin] using Nat.mul_pos hL hW
  exact_mod_cast hN.ne'

theorem residualSpectrumObservationLaw_independent_scalarShift
    (μ : Measure (BandMatrix W L)) [SFinite μ] (ν : Measure ℂ) [SFinite ν]
    {F : BandMatrix W L → X} (hF : Measurable F) [SFinite (residualSpectrumObservationLaw μ F)] :
    residualSpectrumObservationLaw ((ν.prod μ).map addScalarMatrix) F =
      (ν.prod (residualSpectrumObservationLaw μ F)).map
        (fun p : ℂ × (ℂ × X) ↦ (p.2.1+p.1,p.2.2)) := by
  let T (p : ℂ × (ℂ × X)) := (p.2.1+p.1,p.2.2)
  let C := ((Fintype.card (Site W L):ℕ):ℝ≥0∞)⁻¹
  have hT : Measurable T :=
    (measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd
  apply Measure.ext_of_lintegral
  intro H hH
  let G (A : BandMatrix W L) := ∑ j,H (orderedEigenvalues A j,F (A-orderedEigenvalues A j • 1))
  have hG : Measurable G := Finset.measurable_fun_sum _ fun j _ ↦
    hH.comp (measurable_residualSpectrumObservation F hF j)
  have hS : Measurable (addScalarMatrix (W := W) (ℓ := L)) :=
    (continuous_addScalarMatrix W L).measurable
  rw [lintegral_residualSpectrumObservationLaw _ hF hH, lintegral_map hG hS, lintegral_map hH hT]
  change C*(∫⁻ p,(G ∘ addScalarMatrix) p ∂ν.prod μ) =
    ∫⁻ p,(H ∘ T) p ∂ν.prod (residualSpectrumObservationLaw μ F)
  rw [lintegral_prod _ (hG.comp hS).aemeasurable, lintegral_prod _ (hH.comp hT).aemeasurable]
  have hP : Measurable (fun t : ℂ ↦ ∫⁻ A,(G ∘ addScalarMatrix) (t,A) ∂μ) :=
    (hG.comp hS).lintegral_prod_right'
  rw [← lintegral_const_mul _ hP]
  apply lintegral_congr
  intro t
  let Tt (p : ℂ × X) := (p.1+t,p.2)
  have hTt : Measurable Tt := (measurable_fst.add measurable_const).prodMk measurable_snd
  change C*(∫⁻ A,G (addScalarMatrix (t,A)) ∂μ) = ∫⁻ p,(H ∘ Tt) p ∂residualSpectrumObservationLaw μ F
  rw [lintegral_residualSpectrumObservationLaw μ hF (hH.comp hTt)]
  congr 1
  apply lintegral_congr
  intro A
  change (∑ j,H (orderedEigenvalues (A+t • 1) j,F (A+t • 1-orderedEigenvalues (A+t • 1) j • 1))) =
    ∑ j,H (orderedEigenvalues A j+t,F (A-orderedEigenvalues A j • 1))
  rw [sum_orderedEigenvalues_add_scalar A t (fun z ↦ H (z,F (A+t • 1-z • 1)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_smul]
  congr 2
  abel_nf

end NHBandPoisson

