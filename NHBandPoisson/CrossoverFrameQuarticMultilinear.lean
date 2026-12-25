module

public import NHBandPoisson.CrossoverFrameChartUniformTaylor

/-! The actual quartic Taylor term is a uniformly bounded
multilinear form on the adjacent frame coordinates. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k : ℕ}
local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)

def crossoverFrameQuarticMultilinear (k : ℕ) (q : ℝ) : (X[k] × X[k]) [×4]→L[ℝ] ℝ :=
  (((1 - q) / 24) : ℝ) •
      iteratedFDeriv ℝ 4 (crossoverCorrectedFramePairAction (k := k) 0) 0 +
    (q / 24) • iteratedFDeriv ℝ 4 (crossoverCorrectedFramePairAction (k := k) 1) 0

theorem crossoverFrameQuarticMultilinear_eq_coefficient (q : ℝ) (x y : X[k]) :
    crossoverFrameQuarticMultilinear k q (fun _ ↦ (y, x)) =
      ((crossoverFrameChartActionPolynomial q x y).coeff 4).trace.re := by
  rw [trace_re_coeff_crossoverFrameChartActionPolynomial_interpolate,
    trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor le_rfl zero_le_one x y (by decide),
    trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor zero_le_one le_rfl x y (by decide)]
  unfold crossoverFrameQuarticMultilinear
  simp only [add_apply, smul_apply, smul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem exists_norm_crossoverFrameQuarticMultilinear_le (k : ℕ) :
    ∃ C ≥ 0, ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ‖crossoverFrameQuarticMultilinear k q‖ ≤ C := by
  let F₀ := iteratedFDeriv ℝ 4 (crossoverCorrectedFramePairAction (k := k) 0) 0
  let F₁ := iteratedFDeriv ℝ 4 (crossoverCorrectedFramePairAction (k := k) 1) 0
  refine ⟨(‖F₀‖ + ‖F₁‖) / 24, by positivity, ?_⟩
  intro q hq hq'
  change ‖((1 - q) / 24) • F₀ + (q / 24) • F₁‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hq') (by norm_num)),
    Real.norm_of_nonneg (div_nonneg hq (by norm_num))]
  calc
    _ ≤ (1 / 24) * ‖F₀‖ + (1 / 24) * ‖F₁‖ := by
      gcongr
      linarith
    _ = _ := by ring

end NHBandPoisson
