module

public import NHBandPoisson.PoissonShortMean
public import NHBandPoisson.PoissonShortOrdinary
public import NHBandPoisson.PoissonShortDirection
public import NHBandPoisson.PoissonShortRefresh

/-! The completed path on a bounded number of blocks. The price
of both changes of shift is exp(6 W), absorbed by taking a moment
of order W/8 before passing to the first moment. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- This inequality for the completed column is uniform in the
location of the source among the two endpoints and in the target.
The length is unrestricted in this high moment estimate. -/
theorem poisson_completed_moment_width {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → ∀ w ∈ bulk δ, ∀ i : Site W n,
    revisedCoreEnd i.1 → ∀ j : Fin n, ∀ p : ℝ, |p| ≤ (W:ℝ)/16 →
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i j (revisedCoreCompletion w X) ^ (2*p))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (Real.exp ((20*(n:ℝ)+6)*W)) := by
  filter_upwards [poisson_ordinary_moment_width hδ,eventually_gt_atTop 0]
    with W hW hw n hn w hz i hi j p hp
  have hc : PoissonShortChange W (Real.exp (3*(W:ℝ))) := by
    intro d a M b hs hb F hF
    exact hs.short_comparison hb hF
  let f (x : ℝ) := ENNReal.ofReal (x ^ (2*p))
  have hf : Measurable f := (measurable_id.pow_const (2*p)).ennreal_ofReal
  refine (poisson_short_transfer hw hn (le_trans hz (sub_le_self _ hδ.le)) hc i hi j hf).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hW n (by omega) w hz i j p hp) zero_le) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

/-- A constant independent of W for the expected ratio of target
and source block norms on every length between two and m. -/
theorem poisson_short_completed_ratio {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ A > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ m → ∀ w ∈ bulk δ,
    ∀ i : Site W n, revisedCoreEnd i.1 → ∀ j : Fin n,
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i j (revisedCoreCompletion w X))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal A := by
  refine ⟨2*Real.exp (8*(20*(m:ℝ)+6)),by positivity,?_⟩
  filter_upwards [poisson_completed_moment_width hδ,eventually_ge_atTop 8]
    with W hW hw n hn hm w hz i hi j
  refine poisson_short_mean_of_moment _ (show (8:ℝ) ≤ W by exact_mod_cast hw) _
    (fun X ↦ revisedCoreBlockQuot_nonneg i j _) ?_
  have he := hW n hn w hz i hi j ((W:ℝ)/16) (abs_of_nonneg (by positivity)).le
  rw [show (2:ℝ)*(W/16) = (W:ℝ)/8 by ring] at he
  refine he.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  gcongr

/-- Uniform control of the actual completed inverse column on all
short paths, including evaluation at either endpoint. -/
theorem poisson_short_completed_column {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ A > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ m → ∀ w ∈ bulk δ,
    ∀ i : Site W n, revisedCoreEnd i.1 → ∀ k : Fin n,
    let F := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable F (openMatrixLaw W n) ∧
    (∫ X, F X ∂openMatrixLaw W n) ≤ A * Real.sqrt W := by
  obtain ⟨A,hA,h⟩ := poisson_short_completed_ratio hδ m
  refine ⟨3 * Real.sqrt 3 * (3*A),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hm w hz i hi k
  have hb := poisson_short_window_of_blocks hw w i k hA.le (hW n hn hm w hz i hi)
  have he := poisson_column_completion_mean hw w i k (by positivity) hb
  exact ⟨he.1,he.2.trans_eq (mul_comm _ _)⟩

end NHBandPoisson
