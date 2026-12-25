module

public import PeriodicBands.ComplexVarianceProfileC10
public import PeriodicBands.ComplexC10AreaLogReturn
public import PeriodicBands.ProfileDimensionGrowth
public import PeriodicBands.ComplexProfileShift
public import PeriodicBands.C10FailureTendsToZero

/-! # Comparable local squares discharge the complex C.10 logarithmic-return hypotheses -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_family_local_square_log_return
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (v : ℕ → ℕ → ℕ) (r : ℕ) (hDim : ∀ n, variableBlockDimension (v n) r = P.size n)
    (e : (n : ℕ) → VariableBlockIndex (v n) r ≃ Fin (P.size n))
    (A : ℕ) (hA : 0 < A) (hAspect : ∀ᶠ n : ℕ in atTop, ∀ k < r, P.size n ≤ A * v n k)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    (hDiag : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ hk : k < r, ∀ i j : Fin (v n k),
      profileAmbientWeights (P.S n) (e n (variableBlockInclusion (v n) r k hk i))
        (e n (variableBlockInclusion (v n) r k hk j)) ∈ Set.Icc ell L)
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ⊤)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop,
        (∫⁻ y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
          extendedEmpiricalNegativeLogTail (P.size n) δ
            (fun j => matrixSingularValues (complexVarianceProfileMatrix (P.S n) 0 y.1 -
              Matrix.scalar (Fin (P.size n)) y.2) (P.size n - j - 1))
          ∂(complexFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)) < ENNReal.ofReal ε := by
  obtain ⟨c, hc, hBounds⟩ := finite_family_complex_variance_profile_C10 laws hell hL A hA
  obtain ⟨C₀, hC₀, hTail⟩ := hBounds r
  have hSeq := P.size_tendsto_atTop.eventually hTail
  obtain ⟨n₀, hGood⟩ := eventually_atTop.mp (hSeq.and (hAspect.and hDiag))
  let rate := fun n : ℕ => 2 * r * ((1 : ℝ) + R ^ 2) / (P.size n : ℝ) ^ 3 +
    C₀ * coarseLeastSingularRate (P.size n) +
      3 * r * (P.size n : ℝ) ^ 2 * Real.exp (-c * (P.size n : ℝ) ^ (1 / 8 : ℝ))
  let p := fun n : ℕ => if n₀ ≤ n then rate n else 1
  have hp0 (n : ℕ) : 0 ≤ p n := by
    dsimp only [p]
    split
    · have hRate := coarseLeastSingularRate_nonneg (P.positive n)
      dsimp only [rate]
      positivity
    · norm_num
  have hp : Tendsto p atTop (nhds 0) := by
    have hRate := (C10_total_failure_tendsto_zero r 1 R C₀ hc).comp P.size_tendsto_atTop
    apply hRate.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [p, if_pos hn, rate, Function.comp_def]
  have hProb (n : ℕ) : ∀ᵐ z ∂volume.restrict s,
      (complexFlatEntryMeasure (fun q => laws (tags n q))).real
        {x | complexVarianceProfileMatrix (P.S n) 0 x - Matrix.scalar (Fin (P.size n)) z ∈
          FiniteMatrixSpectralFailure (v n) r (variableInverseExponent r) (5 ^ r)
            (coarsePowerQuantileConstant c r) (e n)} ≤ p n := by
    haveI := P.nonempty n
    by_cases hn : n₀ ≤ n
    · filter_upwards [ae_restrict_mem hsMeas] with z hz
      have hzNorm : ‖z‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using! hContain hz
      have hD : ‖Matrix.scalar (Fin (P.size n)) (-z)‖ ≤ R := by
        rw [matrix_scalar_l2_norm, norm_neg]
        exact hzNorm
      have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by rw [P.total_variance, one_mul]
      have h := (hGood n hn).1 (v n) (hDim n) (hGood n hn).2.1 (e n)
        (fun i j => tags n (i, j)) (P.S n) (P.nonneg n) (hGood n hn).2.2
        1 R hTotal hR (Matrix.scalar (Fin (P.size n)) (-z)) hD
      have h' := h.trans (min_le_right _ _)
      simpa only [complexVarianceProfileMatrix_negative_shift, p, if_pos hn, rate] using! h'
    · apply ae_of_all
      intro z
      dsimp only [p]
      rw [if_neg hn]
      exact measureReal_le_one
  exact complex_family_area_log_return_of_C10_failure_bound P laws tags hsMeas hs hz2 hR hContain
    v r (variableInverseExponent r) (5 ^ r) e (coarsePowerQuantileConstant_bounds c r).1 p hp0 hp hProb

end PeriodicBands
