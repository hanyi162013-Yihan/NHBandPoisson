module

public import NHBandPoisson.RevisedCoreBlockMeanPinned
public import NHBandPoisson.RevisedCoreReadBlock
public import NHBandPoisson.RevisedCoreCompletion

/-! Passing between the pinned line and the inverse column preserves
the single-block quotient. In the completed matrix the endpoint shifts
are already included, so its pinned candidate is evaluated at zero. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCoreBlockQuot_eq_pinned (X : BandMatrix W n) (w : ℂ)
    (i : Site W n) (k : Fin n) (hd : (shiftedBandMatrix X w).det ≠ 0)
    (hm : (principalMinor (shiftedBandMatrix X w) i).det ≠ 0) :
    revisedCoreBlockQuot i k (shiftedBandMatrix X w) =
      probeMassRatio i k (pinnedRowCandidate X w i) := by
  have h := pinnedRowCandidate_eq_residual_smul_resolventColumn X w i hm hd
  have hp : pinnedRowResidual X w i ≠ 0 := by
    intro hz
    have hi := congrFun h i
    simp [hz] at hi
  let v := (shiftedBandMatrix X w)⁻¹.col i
  have he (a : Fin n) : blockMass (pinnedRowCandidate X w i) a =
      ‖pinnedRowResidual X w i‖^2 * blockMass v a := by
    rw [h]
    simp only [v,blockMass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  have h₀ : 0 ≤ blockMass v k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [probeMassRatio,he,he,mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)),
    Real.sqrt_div h₀]
  rfl

theorem ae_revisedCoreBlockQuot_ordinary (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    ∀ᵐ X ∂openMatrixLaw W n, revisedCoreBlockQuot i k (shiftedBandMatrix X w) =
      probeMassRatio i k (pinnedRowCandidate X w i) := by
  filter_upwards [ae_open_shiftedBandMatrix_det_ne_zero hW w,
    ae_openShiftedPrincipalMinor_ne_zero hW w i] with X hd hm
  exact revisedCoreBlockQuot_eq_pinned X w i k hd hm

theorem ae_revisedCoreBlockQuot_completion (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    ∀ᵐ X ∂openMatrixLaw W n, revisedCoreBlockQuot i k (revisedCoreCompletion w X) =
      probeMassRatio i k (pinnedRowCandidate (revisedCoreCompletion w X) 0 i) := by
  filter_upwards [ae_revisedCoreCompletion_det hW w,
    ae_revisedCore_diagonal_det hW (revisedCoreShift W n w) (Function.Embedding.subtype (fun j ↦ j ≠ i))]
    with X hd hm
  have h0 : shiftedBandMatrix (revisedCoreCompletion w X) 0 = revisedCoreCompletion w X := by
    simp [shiftedBandMatrix]
  have h := revisedCoreBlockQuot_eq_pinned (revisedCoreCompletion w X) 0 i k
    (by rwa [h0]) (by rw [h0]; exact hm)
  rwa [h0] at h

theorem revisedCore_ordinary_block_moment {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ p ∈ Icc (1/4:ℝ) (3/4),
      (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w) ^ (2*p))
        ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(openBlockDistance i.1 k:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ordinary_pinned_block_moment hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k p hp
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hW n hn hn' w hz i k p hp)
  filter_upwards [ae_revisedCoreBlockQuot_ordinary hw w i k] with X he
  exact congrArg (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2*p))) he

/-- The ordinary block ratio and its three-halves power have a common
exponential rate at the exact distance from the source block. -/
theorem revisedCore_ordinary_block_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
      (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w) +
        (revisedCoreBlockQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(openBlockDistance i.1 k:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ordinary_block_moment hδ hδ'
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with W hW n hn hn' w hz i k
  have h₁ := hW n hn hn' w hz i k (1/2) (by constructor <;> norm_num)
  have h₂ := hW n hn hn' w hz i k (3/4) (by constructor <;> norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h₁
  simp only [Real.rpow_one] at h₁
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num] at h₂
  have hm : Measurable (fun X ↦ ENNReal.ofReal (revisedCoreBlockQuot i k (shiftedBandMatrix X w))) :=
    ((measurable_revisedCoreBlockQuot i k).comp (continuous_shiftedBandMatrix w).measurable).ennreal_ofReal
  simp_rw [ENNReal.ofReal_add (revisedCoreBlockQuot_nonneg _ _ _)
    (Real.rpow_nonneg (revisedCoreBlockQuot_nonneg _ _ _) _)]
  rw [lintegral_add_left hm]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,mul_assoc]

end NHBandPoisson
