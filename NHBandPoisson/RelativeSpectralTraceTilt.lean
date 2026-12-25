module

public import NHBandPoisson.ShiftedSpectralMatrixTraceTilt

/-! Exact trace tilts and their moments between arbitrary prescribed
eigenvalues. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

theorem spectralTraceTilt_add (W : ℕ) (z w : ℂ) :
    spectralTraceTilt (L := L) W (z+w) =
      spectralTraceTilt W z + spectralTraceTilt W w := by
  funext A
  simp only [spectralTraceTilt, Pi.add_apply, add_mul, Complex.add_re, mul_add]

theorem shifted_spectralMatrixLaw_relative_traceTilt
    (K : ProbabilityTheory.Kernel ℂ (BandMatrix W L)) (d : ℂ → ℝ≥0∞)
    (hd : ∀ z, 0 < (d z).toReal)
    (hTilt : ∀ z,
      let ν := shiftedSpectralMatrixLaw K
      Integrable (fun A ↦ Real.exp (spectralTraceTilt W z A)) (ν 0) ∧
      (∫ A, Real.exp (spectralTraceTilt W z A) ∂ν 0) =
        Real.exp (3*(W:ℝ)*((W*L:ℕ):ℝ)*‖z‖^2) * (d z).toReal / (d 0).toReal ∧
      ν z = (ν 0).tilted (spectralTraceTilt W z))
    (w u : ℂ) :
    let ν := shiftedSpectralMatrixLaw K
    let κ := 3*(W:ℝ)*((W*L:ℕ):ℝ)
    Integrable (fun A ↦ Real.exp (spectralTraceTilt W u A)) (ν w) ∧
      (∫ A, Real.exp (spectralTraceTilt W u A) ∂ν w) =
        Real.exp (κ*(‖w+u‖^2-‖w‖^2)) * (d (w+u)).toReal / (d w).toReal ∧
      ν (w+u) = (ν w).tilted (spectralTraceTilt W u) := by
  dsimp only
  let ν := shiftedSpectralMatrixLaw K
  let H := spectralTraceTilt (L := L) W
  let κ := 3*(W:ℝ)*((W*L:ℕ):ℝ)
  obtain ⟨hIw, hMw, hLw⟩ := hTilt w
  obtain ⟨hI, hM, hL⟩ := hTilt (w+u)
  change Integrable (fun A ↦ Real.exp (H u A)) (ν w) ∧
    ((∫ A, Real.exp (H u A) ∂ν w) =
      Real.exp (κ*(‖w+u‖^2-‖w‖^2)) * (d (w+u)).toReal / (d w).toReal) ∧
    ν (w+u) = (ν w).tilted (H u)
  rw [show ν w = (ν 0).tilted (H w) from hLw]
  refine ⟨?_, ?_, ?_⟩
  · apply (integrable_tilted_iff hIw _).mpr
    simpa only [spectralTraceTilt_add, Pi.add_apply, Real.exp_add, smul_eq_mul] using hI
  · rw [integral_exp_tilted, ← spectralTraceTilt_add, hM, hMw, mul_sub, Real.exp_sub]
    change (Real.exp (κ*‖w+u‖^2) * (d (w+u)).toReal / (d 0).toReal) /
      (Real.exp (κ*‖w‖^2) * (d w).toReal / (d 0).toReal) = _
    rw [div_div_div_cancel_right₀ (hd 0).ne']
    ring
  · rw [tilted_tilted hIw, ← spectralTraceTilt_add]
    exact hL

end NHBandPoisson

