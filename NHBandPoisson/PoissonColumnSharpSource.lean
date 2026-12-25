module

public import NHBandPoisson.PoissonRatioSharpStatement
public import NHBandPoisson.PoissonColumnSource
public import NHBandPoisson.RevisedCoreBlockMeanPinned

/-! Section 4.1. Combine the Gaussian integral over the source row
with the sharp exponential moment of its pinned line. At p = 1/2
the quadratic exponent is −1/8 times the column time. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- Forward moments of the deleted-row ratio, including the whole
range of powers from zero (excluded) to two. -/
theorem poisson_column_pinned_power_of_sharp_mgf {δ ε : ℝ}
    (h : PoissonRatioSharpMGF δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ p ∈ Ioc (0:ℝ) 1,
      (∫⁻ X, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate X w i) ^ (2*p))
        ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C * Real.exp (((p^2-p)/2 + ε) * poissonColumnTime i k w)) := by
  obtain ⟨D,hD,h⟩ := h ε hε
  refine ⟨2 * Real.exp D,by positivity,?_⟩
  filter_upwards [h] with W hW n hn hn' w hw i k p hp
  obtain ⟨hI,_,hE⟩ := hW n hn hn' w hw i k p (by rw [abs_of_pos hp.1]; exact hp.2)
  have hb := ENNReal.ofReal_le_ofReal hE
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hb
  refine le_trans (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal
    (revisedCore_block_pinned_power_le X w i k hp.1)) (hb.trans_eq ?_)
  rw [Real.exp_add]
  congr 1
  ring_nf

/-- The tilted ratio controls the mean of the actual inverse column
with the exact block distance and the factor √W from the deleted row. -/
theorem poisson_open_block_mean_of_sharp_mgf {δ ε : ℝ}
    (h : PoissonRatioSharpMGF δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n,
    let G := fun X : BandMatrix W n ↦ (shiftedBandMatrix X w)⁻¹.col i
    let μ := openMatrixLaw W n
    Integrable (fun X ↦ Real.sqrt (blockMass (G X) k)) μ ∧
    (∫ X, Real.sqrt (blockMass (G X) k) ∂μ) ≤
      C * Real.sqrt W * Real.exp (-(1/8-ε)*poissonColumnTime i k w) := by
  obtain ⟨C,hC,h⟩ := poisson_column_pinned_power_of_sharp_mgf h hε
  refine ⟨3 * Real.sqrt 3 * C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k G μ
  have hb := hW n hn hn' w hz i k (1/2) (by constructor <;> norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,
    show ((1/2:ℝ)^2-1/2)/2 + ε = -(1/8-ε) by ring] at hb
  simp only [Real.rpow_one] at hb
  have hg : Measurable G := measurable_pi_iff.mpr fun j ↦
    (measurable_complexMatrixInverse.eval_matrix (i:=j) (j:=i)).comp
      (continuous_shiftedBandMatrix w).measurable
  let F (X : BandMatrix W n) := Real.sqrt (blockMass (G X) k)
  have hm : Measurable F := ((continuous_blockMass k).measurable.comp hg).sqrt
  have hp : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ Real.sqrt_nonneg _
  have hi : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤
      ENNReal.ofReal (3 * Real.sqrt 3 * C * Real.sqrt W *
        Real.exp (-(1/8-ε)*poissonColumnTime i k w)) := by
    refine (poisson_column_source_le_ratio hw w i k).trans
      ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact congrArg ENNReal.ofReal (by ring)
  have hI : Integrable F μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hI hp).trans_le hi)⟩

end NHBandPoisson
