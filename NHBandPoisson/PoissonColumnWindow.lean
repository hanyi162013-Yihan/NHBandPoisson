module

public import NHBandPoisson.RevisedCoreOrdinaryMeanPower
public import NHBandPoisson.RevisedCoreSourceIntegral

/-! The column estimate at the end of Section 4.1. The matrix here is
the ordinary open matrix shifted in every row. On a block window we
first use the distance to the nearest block in that window, then give
both a window and a single-block estimate at the exact center distance. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- Apply the deleted-row integral without changing either endpoint. -/
theorem poisson_open_source_window (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n) :
    (∫⁻ X, ENNReal.ofReal ‖revisedCoreInverseWindow i k (shiftedBandMatrix X w)‖
      ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (Real.sqrt W * (3 * Real.sqrt 3)) *
        ∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w))
          ∂openMatrixLaw W n := by
  have he (X : BandMatrix W n) :
      X + Matrix.diagonal (fun _ ↦ -w) = shiftedBandMatrix X w := by
    ext a b
    by_cases h : a = b <;>
      simp [shiftedBandMatrix,h,sub_eq_add_neg]
  have h := revisedCore_source_diagonal hW (fun _ ↦ -w) i k
  simp_rw [he] at h
  have hh (X : BandMatrix W n) :
      ‖revisedCoreInverseWindow i k (shiftedBandMatrix X w)‖ =
        Real.sqrt W * revisedCoreNorm (Function.Embedding.refl _) i k 0 (shiftedBandMatrix X w) := by
    rw [revisedCoreNorm_open_eq,mul_div_cancel₀ _ (by positivity : Real.sqrt (W:ℝ) ≠ 0)]
    simp [revisedCoreInverseWindow,revisedCoreOpenWindow,revisedCoreColumn,shiftedBandMatrix]
  simp_rw [hh,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le

/-- First moment with the distance to the closest block of the observed window. -/
theorem poisson_open_window_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ d : ℕ,
    (∀ a ∈ revisedCoreBlocks k, d ≤ openBlockDistance i.1 a) →
    Integrable (fun X ↦ ‖revisedCoreInverseWindow i k (shiftedBandMatrix X w)‖)
      (openMatrixLaw W n) ∧
    (∫ X, ‖revisedCoreInverseWindow i k (shiftedBandMatrix X w)‖ ∂openMatrixLaw W n) ≤
      C * Real.sqrt W * Real.exp (-(d:ℝ)/(32*W)) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ordinary_moment hδ hδ'
  refine ⟨3 * Real.sqrt 3 * C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k d hd
  have hb := hW n hn hn' w hz i k d hd (1/2) (by constructor <;> norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at hb
  simp only [Real.rpow_one] at hb
  let F (X : BandMatrix W n) := ‖revisedCoreInverseWindow i k (shiftedBandMatrix X w)‖
  let μ := openMatrixLaw W n
  have hm : Measurable F :=
    ((measurable_revisedCoreInverseWindow i k).comp (continuous_shiftedBandMatrix w).measurable).norm
  have hp : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ norm_nonneg _
  have hi : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤
      ENNReal.ofReal (3 * Real.sqrt 3 * C * Real.sqrt W * Real.exp (-(d:ℝ)/(32*W))) := by
    refine (poisson_open_source_window hw w i k).trans
      ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  have hI : Integrable F μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hI hp).trans_le hi)⟩

/-- End of Section 4.1. For every source the actual inverse column,
restricted either to a single block or to that block with its neighbors,
has an integrable norm and the same rate as the mass-ratio estimate. -/
theorem poisson_section_4_1_column {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
    let G := fun X : BandMatrix W n ↦ (shiftedBandMatrix X w)⁻¹.col i
    let μ := openMatrixLaw W n
    Integrable (fun X ↦ Real.sqrt (blockMass (G X) k)) μ ∧
    Integrable (fun X ↦ ‖revisedCoreWindow k (G X)‖) μ ∧
    (∫ X, Real.sqrt (blockMass (G X) k) ∂μ) ≤ (∫ X, ‖revisedCoreWindow k (G X)‖ ∂μ) ∧
    (∫ X, ‖revisedCoreWindow k (G X)‖ ∂μ) ≤
      C * Real.sqrt W * Real.exp (-(openBlockDistance i.1 k:ℝ)/(32*W)) := by
  obtain ⟨C,hC,h⟩ := poisson_open_window_mean hδ hδ'
  refine ⟨C * Real.exp 1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw n hn hn' w hz i k
  intro G μ
  let d := openBlockDistance i.1 k
  have hd : ∀ a ∈ revisedCoreBlocks k, d - 1 ≤ openBlockDistance i.1 a := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    unfold OpenAdjacent at ha'
    unfold d openBlockDistance
    omega
  obtain ⟨hI,hb⟩ := hW n hn hn' w hz i k (d-1) hd
  have hg : Measurable G := measurable_pi_iff.mpr fun j ↦
    (measurable_complexMatrixInverse.eval_matrix (i:=j) (j:=i)).comp
      (continuous_shiftedBandMatrix w).measurable
  have hm := ((continuous_blockMass k).measurable.comp hg).sqrt
  have hle (X) : Real.sqrt (blockMass (G X) k) ≤ ‖revisedCoreWindow k (G X)‖ := by
    apply Real.sqrt_le_iff.mpr
    rw [revisedCore_blocks_sq (k,i.2)]
    refine ⟨norm_nonneg _,Finset.single_le_sum (f:=blockMass (G X))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
  have hJ : Integrable (fun X ↦ Real.sqrt (blockMass (G X) k)) μ :=
    hI.mono' hm.aestronglyMeasurable (.of_forall fun X ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hle X)
  refine ⟨hJ,hI,integral_mono hJ hI hle,hb.trans ?_⟩
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hd' : (d:ℝ) ≤ ((d-1:ℕ):ℝ) + 1 := by exact_mod_cast (by omega : d ≤ d-1+1)
  have hexp : Real.exp (-((d-1:ℕ):ℝ)/(32*W)) ≤ Real.exp 1 * Real.exp (-(d:ℝ)/(32*W)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    field_simp
    linarith
  exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C * Real.sqrt W)).trans_eq (by
    unfold d
    ring)

end NHBandPoisson

