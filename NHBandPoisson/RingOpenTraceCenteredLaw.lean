module

public import NHBandPoisson.RingOpenPoissonTraceJointLaw

/-! Removing the actual shared trace commutes with the open cut. Both
centered spectra of the same matrix still tend to one Poisson sample. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

theorem cutPeriodicWrap_traceCenteredMatrix {W L : ℕ} (A : BandMatrix W L) :
    cutPeriodicWrap (traceCenteredMatrix A) = traceCenteredMatrix (cutPeriodicWrap A) := by
  rw [traceCenteredMatrix,traceCenteredMatrix,matrixMeanTrace_cutPeriodicWrap]
  ext i j
  by_cases h : OpenAdjacent i.1 j.1
  · simp [cutPeriodicWrap,Matrix.sub_apply,h]
  · have hij : i ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [cutPeriodicWrap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hij,h]

theorem scaledSpectralConfiguration_traceCenteredMatrix {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    scaledSpectralConfiguration s z (traceCenteredMatrix A) =
      PlanarVagueMeasure.translate ((↑(s*Real.sqrt (traceShiftVariance W L:ℝ)):ℂ)*standardizedMatrixTrace A)
        (scaledSpectralConfiguration s z A) := by
  let c := Real.sqrt (traceShiftVariance W L:ℝ)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast traceShiftVariance_pos hW hL)).ne'
  have hScale : (↑(s*c):ℂ)*standardizedMatrixTrace A = (s:ℂ)*matrixMeanTrace A := by
    change (↑(s*c):ℂ)*(matrixMeanTrace A*((c⁻¹:ℝ):ℂ)) = (s:ℂ)*matrixMeanTrace A
    rw [Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp [show (c:ℂ) ≠ 0 by exact_mod_cast hc]
  have hA : addScalarMatrix (matrixMeanTrace A,traceCenteredMatrix A) = A := by
    simp [addScalarMatrix,traceCenteredMatrix]
  have hShift : PlanarVagueMeasure.translate ((s:ℂ)*matrixMeanTrace A)
      (scaledSpectralConfiguration s z (addScalarMatrix (matrixMeanTrace A,traceCenteredMatrix A))) =
        scaledSpectralConfiguration s z (traceCenteredMatrix A) :=
    translate_scaledSpectralConfiguration_addScalar s z (matrixMeanTrace A) (traceCenteredMatrix A)
  rw [hA] at hShift
  rw [show s*Real.sqrt (traceShiftVariance W L:ℝ) = s*c from rfl,hScale]
  exact hShift.symm

def ringOpenTraceCenteredReadout (r : ℝ)
    (p : (ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) :
    (ℂ × PlanarVagueMeasure) × PlanarVagueMeasure :=
  ((p.1.1,PlanarVagueMeasure.translate ((r:ℂ)*p.1.1) p.1.2),
    PlanarVagueMeasure.translate ((r:ℂ)*p.1.1) p.2)

theorem continuous_ringOpenTraceCenteredReadout :
    Continuous (fun p : ℝ × ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) ↦
      ringOpenTraceCenteredReadout p.1 p.2) := by
  have hS : Continuous (fun p : ℝ × ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) ↦
      (p.1:ℂ)*p.2.1.1) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd.fst.fst
  exact (continuous_snd.fst.fst.prodMk (PlanarVagueMeasure.continuous_translate_joint.comp
    (continuous_snd.fst.snd.prodMk hS))).prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp (continuous_snd.snd.prodMk hS))

def ringOpenTraceCenteredSpectralLaw (W L : ℕ) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure ((ℂ × PlanarVagueMeasure) × PlanarVagueMeasure) :=
  ⟨(matrixLaw W L).map (fun A ↦
    ((standardizedMatrixTrace A,scaledSpectralConfiguration s z (traceCenteredMatrix A)),
      scaledSpectralConfiguration s z (cutPeriodicWrap (traceCenteredMatrix A)))),inferInstance⟩

theorem ringOpenTraceCenteredSpectralLaw_eq_map {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (s : ℝ) (z : ℂ) :
    ringOpenTraceCenteredSpectralLaw W L s z =
      (ringOpenTraceSpectralLaw W L s z).map
        (ringOpenTraceCenteredReadout (s*Real.sqrt (traceShiftVariance W L:ℝ))) := by
  let F (A : BandMatrix W L) :=
    ((standardizedMatrixTrace A,scaledSpectralConfiguration s z A),
      scaledSpectralConfiguration s z (cutPeriodicWrap A))
  let R := ringOpenTraceCenteredReadout (s*Real.sqrt (traceShiftVariance W L:ℝ))
  have hF : Measurable F := ((continuous_standardizedMatrixTrace W L).measurable.prodMk
    (measurable_scaledSpectralConfiguration s z)).prodMk
      ((measurable_scaledSpectralConfiguration s z).comp (continuous_cutPeriodicWrap W L).measurable)
  have hR : Measurable R :=
    (continuous_ringOpenTraceCenteredReadout.comp (continuous_const.prodMk continuous_id)).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change _ = ((matrixLaw W L).map F).map R
  rw [Measure.map_map hR hF]
  change (matrixLaw W L).map (fun A ↦
    ((standardizedMatrixTrace A,scaledSpectralConfiguration s z (traceCenteredMatrix A)),
     scaledSpectralConfiguration s z (cutPeriodicWrap (traceCenteredMatrix A)))) = _
  congr 1
  funext A
  have hTrace : standardizedMatrixTrace (cutPeriodicWrap A) = standardizedMatrixTrace A := by
    simp only [standardizedMatrixTrace,matrixMeanTrace_cutPeriodicWrap]
  simp only [cutPeriodicWrap_traceCenteredMatrix,scaledSpectralConfiguration_traceCenteredMatrix hW hL,
    hTrace,Function.comp_apply,R,F,ringOpenTraceCenteredReadout]

theorem ringOpenTracePoissonLaw_map_centered (r : ℝ) :
    ringOpenTracePoissonLaw.map (ringOpenTraceCenteredReadout r) = ringOpenTracePoissonLaw := by
  let μ := ((circularGaussianProbability 1).prod unitPlanarPoissonLaw : ProbabilityMeasure (ℂ × PlanarVagueMeasure))
  let J (p : ℂ × PlanarVagueMeasure) := (p,p.2)
  let R := ringOpenTraceCenteredReadout r
  let S (p : ℂ × PlanarVagueMeasure) := (p.1,PlanarVagueMeasure.translate ((r:ℂ)*p.1) p.2)
  have hJ : Measurable J := measurable_id.prodMk measurable_snd
  have hR : Measurable R :=
    (continuous_ringOpenTraceCenteredReadout.comp (continuous_const.prodMk continuous_id)).measurable
  have hS : Measurable S := (continuous_fst.prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp
      (continuous_snd.prodMk (continuous_const.mul continuous_fst)))).measurable
  have hEq : μ.map S = μ := by
    have h := gaussianTraceTranslatedPlanarLaw_unitPlanarPoissonLaw (-r)
    have hC : gaussianTraceTranslatedPlanarLaw (-r) unitPlanarPoissonLaw = μ.map S := by
      unfold gaussianTraceTranslatedPlanarLaw
      congr 1
      funext p
      simp [S]
    exact hC.symm.trans h
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ : Measure (ℂ × PlanarVagueMeasure)).map J).map R) = (μ : Measure (ℂ × PlanarVagueMeasure)).map J
  rw [Measure.map_map hR hJ, show R ∘ J = J ∘ S from rfl, ← Measure.map_map hJ hS,
    show (μ : Measure (ℂ × PlanarVagueMeasure)).map S = μ from
      congrArg (fun P : ProbabilityMeasure (ℂ × PlanarVagueMeasure) ↦ (P : Measure (ℂ × PlanarVagueMeasure))) hEq]

end NHBandPoisson

