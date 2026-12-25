module

public import NHBandPoisson.PoissonRatioSharp
public import NHBandPoisson.PoissonColumnSharpSource
public import NHBandPoisson.PoissonColumnWindow

/-! Section 4.1. The first moment of the inverse column on a
single block and its three-block window decays at every rate below
one eighth in the dimensionless distance d/(W α). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The single-block estimate keeps the exact target block through
the Gaussian integration over the deleted row. -/
theorem poisson_open_block_mean_sharp {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
    let G := fun X : BandMatrix W n ↦ (shiftedBandMatrix X w)⁻¹.col i
    let μ := openMatrixLaw W n
    Integrable (fun X ↦ Real.sqrt (blockMass (G X) k)) μ ∧
    (∫ X, Real.sqrt (blockMass (G X) k) ∂μ) ≤
      C * Real.sqrt W * Real.exp (-(1/8-ε)*poissonColumnTime i k w) :=
  poisson_open_block_mean_of_sharp_mgf (poisson_ratio_sharp_mgf hδ hδ') hε

/-- Changing the target by one block changes the scaled distance by
at most one, as soon as the scale W α is at least one. -/
theorem poissonColumnTime_neighbor (i : Site W n) (k a : Fin n) (w : ℂ)
    (hs : 1 ≤ probeRatioScale W (‖w‖^2)) (ha : a ∈ revisedCoreBlocks k) :
    |poissonColumnTime i k w - poissonColumnTime i a w| ≤ 1 := by
  have ha' := (Finset.mem_filter.mp ha).2
  unfold OpenAdjacent at ha'
  have hd : openBlockDistance i.1 k ≤ openBlockDistance i.1 a + 1 ∧
      openBlockDistance i.1 a ≤ openBlockDistance i.1 k + 1 := by
    unfold openBlockDistance
    omega
  have h₁ : (openBlockDistance i.1 k:ℝ) ≤ openBlockDistance i.1 a + 1 := by exact_mod_cast hd.1
  have h₂ : (openBlockDistance i.1 a:ℝ) ≤ openBlockDistance i.1 k + 1 := by exact_mod_cast hd.2
  have hp := zero_lt_one.trans_le hs
  rw [poissonColumnTime,poissonColumnTime,← sub_div,abs_div,abs_of_pos hp,div_le_one hp]
  exact (abs_le.mpr (by constructor <;> linarith)).trans hs

theorem poisson_column_window_bounds (i : Site W n) (k : Fin n) (v : BandVector W n) :
    Real.sqrt (blockMass v k) ≤ ‖revisedCoreWindow k v‖ ∧
    ‖revisedCoreWindow k v‖ ≤ ∑ a ∈ revisedCoreBlocks k, Real.sqrt (blockMass v a) := by
  have hp (a : Fin n) : 0 ≤ blockMass v a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : ‖revisedCoreWindow k v‖ = Real.sqrt (∑ a ∈ revisedCoreBlocks k, blockMass v a) := by
    rw [← revisedCore_blocks_sq (k,i.2),Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  refine ⟨Real.sqrt_le_sqrt (Finset.single_le_sum (f:=blockMass v) (fun a _ ↦ hp a)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)),?_⟩
  simp only [Real.sqrt_eq_rpow]
  exact real_finset_sum_rpow_le _ _ (fun a _ ↦ hp a) (by norm_num) (by norm_num)

/-- The actual inverse column, with the same center distance for the
block and for the neighboring window, including physical endpoints. -/
theorem poisson_section_4_1_column_sharp {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
    let G := fun X : BandMatrix W n ↦ (shiftedBandMatrix X w)⁻¹.col i
    let μ := openMatrixLaw W n
    Integrable (fun X ↦ Real.sqrt (blockMass (G X) k)) μ ∧
    Integrable (fun X ↦ ‖revisedCoreWindow k (G X)‖) μ ∧
    (∫ X, Real.sqrt (blockMass (G X) k) ∂μ) ≤ (∫ X, ‖revisedCoreWindow k (G X)‖ ∂μ) ∧
    (∫ X, ‖revisedCoreWindow k (G X)‖ ∂μ) ≤
      C * Real.sqrt W * Real.exp (-(1/8-ε)*poissonColumnTime i k w) := by
  obtain ⟨C,hC,h⟩ := poisson_open_block_mean_sharp hδ hδ' hε
  let β := 1/8-ε
  refine ⟨3 * C * Real.exp |β|,by positivity,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [h,hcast.eventually_ge_atTop (1/(2*δ/3)),eventually_gt_atTop 0]
    with W hW hlarge hw n hn hn' w hz i k G μ
  have hs : 1 ≤ probeRatioScale W (‖w‖^2) :=
    ((div_le_iff₀ (by positivity)).mp hlarge).trans
      (probeRatioScale_bounds (by positivity : (0:ℝ)<W) hδ ⟨sq_nonneg _,hz⟩).2.1
  have hF (a : Fin n) := hW n hn hn' w hz i a
  have hS : Integrable (fun X ↦ ∑ a ∈ revisedCoreBlocks k, Real.sqrt (blockMass (G X) a)) μ :=
    integrable_finsetSum _ fun a _ ↦ (hF a).1
  have hm : Measurable (fun X ↦ ‖revisedCoreWindow k (G X)‖) :=
    ((measurable_revisedCoreInverseWindow i k).comp (continuous_shiftedBandMatrix w).measurable).norm
  have hI : Integrable (fun X ↦ ‖revisedCoreWindow k (G X)‖) μ := by
    refine hS.mono' hm.aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (poisson_column_window_bounds i k (G X)).2
  refine ⟨(hF k).1,hI,integral_mono (hF k).1 hI
    (fun X ↦ (poisson_column_window_bounds i k (G X)).1),?_⟩
  let B := C * Real.sqrt W * (Real.exp |β| * Real.exp (-β*poissonColumnTime i k w))
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∫ X, ∑ a ∈ revisedCoreBlocks k, Real.sqrt (blockMass (G X) a) ∂μ :=
      integral_mono hI hS fun X ↦ (poisson_column_window_bounds i k (G X)).2
    _ = ∑ a ∈ revisedCoreBlocks k, ∫ X, Real.sqrt (blockMass (G X) a) ∂μ :=
      integral_finsetSum _ fun a _ ↦ (hF a).1
    _ ≤ ∑ _a ∈ revisedCoreBlocks k, B := by
      apply Finset.sum_le_sum
      intro a ha
      refine (hF a).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ C*Real.sqrt W))
      rw [← Real.exp_add,Real.exp_le_exp]
      have hd := mul_le_mul_of_nonneg_left (poissonColumnTime_neighbor i k a w hs ha)
        (abs_nonneg β)
      rw [← abs_mul,mul_one] at hd
      change -β*poissonColumnTime i a w ≤ _
      linarith only [(le_abs_self _).trans hd]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
      refine (mul_le_mul_of_nonneg_right hcard hB).trans_eq ?_
      unfold B β
      ring

end NHBandPoisson
