module

public import PeriodicBands.CoarsePolynomialInvertibility
public import PeriodicBands.CoarseOutsideEnergy
public import PeriodicBands.MatrixInverseSingularQuantiles
public import PeriodicBands.SingularValueCompositionBounds

/-! # Least singular values for the concrete original block construction -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem matrix_least_singular_lower_of_inverse_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) (A : Matrix ι ι ℂ) (hA : IsUnit A)
    {K : ℝ} (hK : 0 < K) (hInv : ‖A⁻¹‖ ≤ K) :
    1 / K ≤ matrixSingularValues A (Fintype.card ι - 1) := by
  have hSing : matrixSingularValues A⁻¹ 0 ≤ K :=
    (singular_value_le_operator_norm A⁻¹.toEuclideanLin 0).trans hInv
  simpa only [Nat.sub_zero] using matrix_singular_quantile_lower_of_inverse_upper A hA
    ⟨0, hι⟩ hK hSing

theorem finite_family_original_coarse_least_singular
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) {r : ℕ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : ℕ → Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → CoarseBlockOutsideData (n + 1) r, Measurable off →
      (originalCoarseSampleLaw μ laws (n + 1) tags r).real
        {z | matrixSingularValues (coarseOriginalMatrix (n + 1) θ r off z) (r * (n + 1) - 1) <
          1 / ((r * (n + 1) : ℕ) : ℝ) ^ coarseInverseExponent r} ≤
        min 1 ((r : ℝ) * μ.real {ω | ((n + 1 : ℕ) : ℝ) ^ 2 <
            coarseOutsideNorm (n + 1) r (off ω)} + K * coarseLeastSingularRate (n + 1)) := by
  obtain ⟨K, hK, hTail⟩ := finite_family_original_coarse_polynomial_invertibility laws hell hL r
  refine ⟨K, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ Ω _mΩ μ hμ off hOff
  letI : IsProbabilityMeasure μ := hμ
  let ν := originalCoarseSampleLaw μ laws (n + 1) tags r
  have hw : 0 < n + 1 := by omega
  have hwR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hw
  have hDim : 0 < Fintype.card (CoarseBlockIndex (n + 1) r) := by
    rw [coarseBlockIndex_card]
    exact Nat.mul_pos hr hw
  have hWidth : n + 1 ≤ r * (n + 1) := by nlinarith [Nat.succ_le_of_lt hr]
  have hCut : 1 / ((r * (n + 1) : ℕ) : ℝ) ^ coarseInverseExponent r ≤
      1 / ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent r := by
    apply one_div_le_one_div_of_le (pow_pos hwR _)
    apply pow_le_pow_left₀ hwR.le
    exact_mod_cast hWidth
  have hSub : {z | matrixSingularValues (coarseOriginalMatrix (n + 1) θ r off z) (r * (n + 1) - 1) <
        1 / ((r * (n + 1) : ℕ) : ℝ) ^ coarseInverseExponent r} ⊆
      {z | ¬IsUnit (coarseOriginalMatrix (n + 1) θ r off z) ∨
        ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent r < ‖(coarseOriginalMatrix (n + 1) θ r off z)⁻¹‖} := by
    intro z hz
    by_contra hNot
    have hGood : IsUnit (coarseOriginalMatrix (n + 1) θ r off z) ∧
        ‖(coarseOriginalMatrix (n + 1) θ r off z)⁻¹‖ ≤ ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent r := by
      simpa only [Set.mem_ofPred_eq, not_or, not_not, not_lt] using hNot
    have hLower := matrix_least_singular_lower_of_inverse_norm hDim
      (coarseOriginalMatrix (n + 1) θ r off z) hGood.1 (pow_pos hwR _) hGood.2
    rw [coarseBlockIndex_card] at hLower
    exact not_lt_of_ge (hCut.trans hLower) hz
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    (hTail tags θ hθ Ω μ hμ off hOff)

theorem finite_family_original_coarse_least_singular_from_energy
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) {r : ℕ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : ℕ → Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → CoarseBlockOutsideData (n + 1) r, Measurable off →
      Integrable (fun ω => coarseOutsideEnergy (n + 1) r (off ω)) μ →
      ∀ B : ℝ, (∫ ω, coarseOutsideEnergy (n + 1) r (off ω) ∂μ) ≤ B * (n + 1 : ℕ) →
      (originalCoarseSampleLaw μ laws (n + 1) tags r).real
        {z | matrixSingularValues (coarseOriginalMatrix (n + 1) θ r off z) (r * (n + 1) - 1) <
          1 / ((r * (n + 1) : ℕ) : ℝ) ^ coarseInverseExponent r} ≤
        min 1 ((r : ℝ) * B / ((n + 1 : ℕ) : ℝ) ^ 3 + K * coarseLeastSingularRate (n + 1)) := by
  obtain ⟨K, hK, hTail⟩ := finite_family_original_coarse_least_singular laws hell hL hr
  refine ⟨K, hK, ?_⟩
  filter_upwards [hTail] with n hTail
  intro tags θ hθ Ω _mΩ μ hμ off hOff hInt B hMean
  letI : IsProbabilityMeasure μ := hμ
  apply (hTail tags θ hθ Ω μ hμ off hOff).trans
  apply min_le_min le_rfl
  have hCap := coarse_outside_norm_cap_probability μ (show 0 < n + 1 by omega) off hInt hMean
  have h := mul_le_mul_of_nonneg_left hCap (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  exact add_le_add (by simpa only [mul_div_assoc] using h) le_rfl

end PeriodicBands
