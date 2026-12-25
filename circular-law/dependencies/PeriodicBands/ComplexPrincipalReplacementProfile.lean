module

public import PeriodicBands.ComplexArrayPrincipalReplacement
public import PeriodicBands.PrincipalReplacementProfile

/-! # Genuine complex entry arrays with complete comparable variance profiles -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem complex_profile_amplitude_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (t : ι → ι → ℂ) :
    complexAmplitudeMatrix (fun i j => (Real.sqrt (S i j) : ℂ)) t = randomMatrix S t := rfl

theorem complex_principal_replacement_profile_weight_bounds {m w : ℕ}
    (S : Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin w) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hInside : ∀ i j : Fin w, (w : ℝ) * S (Sum.inr i) (Sum.inr j) ∈ Set.Icc (ell ^ 2) (U ^ 2)) :
    ∀ i j, ‖complexPrincipalReplacementWeights (fun i j => (Real.sqrt (S i j) : ℂ)) i j‖ ∈ Set.Icc ell U := by
  have h := principal_replacement_profile_weight_bounds S hS hell hU hInside
  intro i j
  simpa only [complexPrincipalReplacementWeights, principalReplacementWeights, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h i j

theorem complex_principal_profile_amplitude_energy_budget {m w : ℕ}
    (S : Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin w) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (V : ℝ) (hRows : ∀ i, ∑ j, S i j ≤ V) :
    (∑ i, ∑ j, ‖(Real.sqrt (S i j) : ℂ)‖ ^ 2) ≤ V * (w + m : ℕ) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    principal_profile_amplitude_energy_budget S hS V hRows

end PeriodicBands
