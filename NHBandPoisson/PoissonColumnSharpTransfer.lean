module

public import NHBandPoisson.PoissonColumnSharpTransferBlock

/-! Transfer to the three-block quotient. Subadditivity applies to
both powers of the squared mass, so passing to the window costs only
its number of blocks. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem poisson_sharp_window_power_le (i : Site W n) (k : Fin n) (T : BandMatrix W n)
    (h : 0 < Real.sqrt (blockMass (T⁻¹.col i) i.1)) {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    revisedCoreWindowQuot i k T ^ (2*p) ≤
      ∑ a ∈ revisedCoreBlocks k, revisedCoreBlockQuot i a T ^ (2*p) := by
  let v := T⁻¹.col i
  have hv (a : Fin n) : 0 ≤ blockMass v a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr := (poisson_column_window_bounds i i.1 v).1
  have he (a : Fin n) : revisedCoreBlockQuot i a T ^ (2*p) =
      (blockMass v a / blockMass v i.1) ^ p := by
    rw [Real.rpow_mul (revisedCoreBlockQuot_nonneg _ _ _),Real.rpow_two,
      revisedCoreBlockQuot,div_pow,Real.sq_sqrt (hv a),Real.sq_sqrt (hv i.1)]
  simp_rw [he]
  rw [Real.rpow_mul (revisedCoreWindowQuot_nonneg _ _ _),Real.rpow_two]
  change ((‖revisedCoreWindow k v‖ / ‖revisedCoreWindow i.1 v‖)^2) ^ p ≤ _
  rw [div_pow,revisedCore_blocks_sq (k,i.2)]
  have hs : blockMass v i.1 ≤ ‖revisedCoreWindow i.1 v‖^2 := (Real.sqrt_le_iff.mp hr).2
  refine (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun a _ ↦ hv a) (sq_nonneg _))
    (div_le_div_of_nonneg_left (Finset.sum_nonneg fun a _ ↦ hv a)
      (Real.sqrt_pos.mp h) hs) hp.le).trans ?_
  rw [Finset.sum_div]
  exact real_finset_sum_rpow_le _ _ (fun a _ ↦ div_nonneg (hv a) (hv i.1)) hp hp'

theorem poisson_sharp_window_le (i : Site W n) (k : Fin n) (T : BandMatrix W n)
    (h : 0 < Real.sqrt (blockMass (T⁻¹.col i) i.1)) :
    revisedCoreWindowQuot i k T + revisedCoreWindowQuot i k T ^ (3/2:ℝ) ≤
      ∑ a ∈ revisedCoreBlocks k, (revisedCoreBlockQuot i a T +
        revisedCoreBlockQuot i a T ^ (3/2:ℝ)) := by
  have h₁ := poisson_sharp_window_power_le i k T h (p:=1/2) (by norm_num) (by norm_num)
  have h₂ := poisson_sharp_window_power_le i k T h (p:=3/4) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h₁
  simp only [Real.rpow_one] at h₁
  rw [show (2:ℝ)*(3/4) = 3/2 by norm_num] at h₂
  rw [Finset.sum_add_distrib]
  exact add_le_add h₁ h₂

/-- The common rate of (6.8) for any lower bound l on the distances
from the source to the blocks in the observation window. -/
theorem poisson_sharp_transfer_window {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w) +
        (revisedCoreWindowQuot i k (shiftedBandMatrix X w))^(3/2:ℝ)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal (C * Real.exp (-(3/32-ε)*((l:ℝ)/probeRatioScale W (‖w‖^2)))) := by
  obtain ⟨C,hC,h⟩ := poisson_sharp_transfer_block hδ hδ' hε hε'
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k l hl
  have hs := (probeRatioScale_bounds (by positivity : (0:ℝ)<W) hδ
    (show ‖w‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hz⟩)).1
  let B := C * Real.exp (-(3/32-ε)*((l:ℝ)/probeRatioScale W (‖w‖^2)))
  let F (a : Fin n) (X : BandMatrix W n) :=
    ENNReal.ofReal (revisedCoreBlockQuot i a (shiftedBandMatrix X w) +
      (revisedCoreBlockQuot i a (shiftedBandMatrix X w))^(3/2:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hF (a : Fin n) : Measurable (F a) := by
    have hm := (measurable_revisedCoreBlockQuot i a).comp (continuous_shiftedBandMatrix w).measurable
    exact (hm.add (hm.pow_const (3/2:ℝ))).ennreal_ofReal
  have hbound (a : Fin n) (ha : a ∈ revisedCoreBlocks k) :
      (∫⁻ X, F a X ∂openMatrixLaw W n) ≤ ENNReal.ofReal B := by
    refine (hW n hn hn' w hz i a).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le))
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hl a ha)) hs.le) (neg_nonpos.mpr (sub_nonneg.mpr hε'.le))
  refine le_trans (b:=∫⁻ X, ∑ a ∈ revisedCoreBlocks k, F a X ∂openMatrixLaw W n) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [(ae_revisedCore_block_source_pos hw i k w).2] with X hX
    refine (ENNReal.ofReal_le_ofReal (poisson_sharp_window_le i k _ hX)).trans_eq ?_
    exact ENNReal.ofReal_sum_of_nonneg fun a _ ↦ add_nonneg (revisedCoreBlockQuot_nonneg _ _ _)
      (Real.rpow_nonneg (revisedCoreBlockQuot_nonneg _ _ _) _)
  rw [lintegral_finsetSum _ (fun a _ ↦ hF a)]
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hB),Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hB)

end NHBandPoisson
