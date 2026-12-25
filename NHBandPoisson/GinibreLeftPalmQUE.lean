module

public import NHBandPoisson.GinibreRightPalmQUE
public import NHBandPoisson.GinibreLeftPalmHermitian

/-! The two finite-moment bounds in (1.3) also hold for the
original left one-point eigenline law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem exists_ginibreLeftPalmQUE_eLpNorm {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    {p : ℝ≥0∞} (hp : p≠⊤) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let N := ((1+n:ℕ):ℝ)*(l+1)
      let μ := ginibreRankOneFullLeftHaarPalm d q a
      IsProbabilityMeasure μ ∧
        eLpNorm (fun x ↦ ginibreEigenlineBlockMassDeviation x.2) p μ+
          eLpNorm (fun x ↦ ginibreEigenlineHermitianForm A x.2-A.trace.re/N) p μ≤
            C*ENNReal.ofReal (Real.sqrt ((l+1:ℝ)/(1+n:ℕ))) := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_ginibreRightPalmQUE_eLpNorm hδ hδ' hp
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hh a ha A hA hContract d q N μ
  let ν := ginibreRankOneFullHaarPalm d q (Complex.conjCLE a)
  let f (x : EigenpairMark (1+n) (l+1)) := ginibreEigenlineBlockMassDeviation x.2
  let g (x : EigenpairMark (1+n) (l+1)) := ginibreEigenlineHermitianForm A x.2-A.trace.re/N
  have hf : Measurable f := measurable_ginibreEigenlineBlockMassDeviation.comp measurable_snd
  have hg : Measurable g := ((continuous_ginibreEigenlineHermitianForm A).measurable.comp measurable_snd).sub_const _
  have hBulk : Complex.conjCLE a∈bulk δ := by
    change ‖a‖^2≤1-δ at ha
    change ‖Complex.conjCLE a‖^2≤1-δ
    simpa only [Complex.conjCLE_apply,Complex.norm_conj] using ha
  obtain ⟨hν,h⟩ := H hL hW hh _ hBulk A hA hContract
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_conjugateSpectralMark.aemeasurable).mpr hν
  refine ⟨hμ,?_⟩
  change eLpNorm f p (ν.map conjugateSpectralMark)+eLpNorm g p (ν.map conjugateSpectralMark)≤_
  rw [eLpNorm_map_measure hf.aestronglyMeasurable measurable_conjugateSpectralMark.aemeasurable,
    eLpNorm_map_measure hg.aestronglyMeasurable measurable_conjugateSpectralMark.aemeasurable]
  exact h

end NHBandPoisson
