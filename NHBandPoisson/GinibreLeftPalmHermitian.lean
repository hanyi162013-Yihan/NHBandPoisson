module

public import NHBandPoisson.GinibreRightPalmHermitianMoment
public import NHBandPoisson.LeftEigenlineKernel

/-! Adjoint symmetry transports the quadratic-form Palm estimate
from the original right eigenline law to the original left law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l n m : ℕ}
local notation "E" => EigenpairMark (1+n) (l+1)
local notation "R" => Fin 1⊕Fin m

def ginibreRankOneFullLeftHaarPalm (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) : Measure E :=
  (ginibreRankOneFullHaarPalm d q (Complex.conjCLE a)).map conjugateSpectralMark

theorem lintegral_ginibreRankOneFullLeftHaarPalm_snd (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    (f : BandMatrix (1+n) (l+1)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p.2 ∂ginibreRankOneFullLeftHaarPalm d q a)=
      ∫⁻ p,f p.2 ∂ginibreRankOneFullHaarPalm d q (Complex.conjCLE a) := by
  exact lintegral_map (hf.comp measurable_snd) measurable_conjugateSpectralMark

theorem exists_ginibreLeftPalmHermitian_evenMoment_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    let p := 2*(r+1)
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a∈bulk δ,
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let N := ((1+n:ℕ):ℝ)*(l+1)
      (∫⁻ x,ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/N|^p)
        ∂ginibreRankOneFullLeftHaarPalm d q a)≤C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/(1+n:ℕ)))^p) := by
  intro p
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_ginibreRightPalmHermitian_evenMoment_le hδ hδ' r
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hh a ha A hA hContract d q N
  let f (P : BandMatrix (1+n) (l+1)) := ENNReal.ofReal (|ginibreEigenlineHermitianForm A P-A.trace.re/N|^p)
  have hf : Measurable f := ((continuous_abs.measurable.comp
    ((continuous_ginibreEigenlineHermitianForm A).measurable.sub_const _)).pow_const _).ennreal_ofReal
  have hA' : Complex.conjCLE a∈bulk δ := by
    change ‖a‖^2≤1-δ at ha
    change ‖Complex.conjCLE a‖^2≤1-δ
    simpa only [Complex.conjCLE_apply,Complex.norm_conj] using ha
  change (∫⁻ x,f x.2 ∂ginibreRankOneFullLeftHaarPalm d q a)≤_
  rw [lintegral_ginibreRankOneFullLeftHaarPalm_snd d q a f hf]
  exact H hL hW hh _ hA' A hA hContract

end NHBandPoisson
