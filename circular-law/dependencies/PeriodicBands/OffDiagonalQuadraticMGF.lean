module

public import PeriodicBands.SelectorCrossMGF
public import PeriodicBands.FiniteAverageIntegral

/-! # The complete off-diagonal exponential estimate in (C.17) -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem offDiagonal_quadratic_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    (t : ℝ) (ht : 8 * M ^ 4 * t ^ 2 ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (t * offDiagonalSum (fun i j => H i j * x i * x j)))
      (Measure.pi μ) ∧
    (∫ x : ι → ℝ, Real.exp (t * offDiagonalSum (fun i j => H i j * x i * x j)) ∂Measure.pi μ) ≤
      Real.exp (32 * M ^ 4 * t ^ 2 * H.trace) := by
  let ν := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have : IsProbabilityMeasure ν := EllipticLaw.subsetSamplingProbability _
  let F : (ι → Bool) → (ι → ℝ) → ℝ := fun σ x =>
    Real.exp ((4 * t) * selectorCrossSum (fun i j => H i j * x i * x j) σ)
  let G : (ι → ℝ) → ℝ := fun x => Real.exp (t * offDiagonalSum (fun i j => H i j * x i * x j))
  have hCross (σ : ι → Bool) := bounded_selector_cross_exponential_bound μ hM hBound hMean H hH hIH
    σ (4 * t) (by nlinarith [ht])
  have hFInt (σ : ι → Bool) : Integrable (F σ) (Measure.pi μ) := (hCross σ).1
  have hAverage := finite_average_integrable ν (Measure.pi μ) F hFInt
  have hGMeas : StronglyMeasurable G := by
    apply Continuous.stronglyMeasurable
    dsimp only [G, offDiagonalSum]
    apply Continuous.rexp
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    split_ifs <;> fun_prop
  have hPoint (x : ι → ℝ) : G x ≤ ∫ σ, F σ x ∂ν :=
    offDiagonal_exponential_fair_decoupling (fun i j => H i j * x i * x j) t
  have hGInt : Integrable G (Measure.pi μ) := by
    apply hAverage.mono' hGMeas.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hPoint x
  refine ⟨hGInt, ?_⟩
  calc
    _ ≤ ∫ x, ∫ σ, F σ x ∂ν ∂Measure.pi μ := integral_mono hGInt hAverage hPoint
    _ = ∫ σ, ∫ x, F σ x ∂Measure.pi μ ∂ν := integral_finite_average_comm ν (Measure.pi μ) F hFInt
    _ ≤ ∫ _ : ι → Bool, Real.exp (32 * M ^ 4 * t ^ 2 * H.trace) ∂ν := by
      have hFinite (f : (ι → Bool) → ℝ) : Integrable f ν :=
        (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)
      apply integral_mono (hFinite _) (hFinite _)
      intro σ
      have hExp : 2 * M ^ 4 * (4 * t) ^ 2 * H.trace = 32 * M ^ 4 * t ^ 2 * H.trace := by ring
      simpa only [hExp] using (hCross σ).2
    _ = _ := by simp

end PeriodicBands
