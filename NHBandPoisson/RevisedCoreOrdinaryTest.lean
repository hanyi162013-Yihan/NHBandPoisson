module

public import NHBandPoisson.RevisedCoreTwoEnds

/-! Testing the ratio in the ordinary path. The pinned and actual
columns differ by a common scalar, which cancels from this test. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {w : ℂ} {c t : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_blocks_sq (i : Site W n) (v : BandVector W n) :
    ‖revisedCoreWindow i.1 v‖^2 = ∑ a ∈ revisedCoreBlocks i.1, blockMass v a := by
  rw [← restrictedMass_revisedCoreSites_open i v,EuclideanSpace.norm_sq_eq,
    restrictedMass,revisedCoreSites,Finset.sum_map]
  rfl

theorem revisedCore_window_ratio (i : Site W n) (k : Fin n) (v : BandVector W n)
    (hp : 0 < blockMass v i.1) (ht : 0 < t)
    (h : t * ‖revisedCoreWindow i.1 v‖^2 < ‖revisedCoreWindow k v‖^2) :
    Real.sqrt t ≤ ∑ a ∈ revisedCoreBlocks k, probeMassRatio i a v := by
  have hv (a : Fin n) : 0 ≤ blockMass v a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : blockMass v i.1 ≤ ‖revisedCoreWindow i.1 v‖^2 := by
    rw [revisedCore_blocks_sq]
    exact Finset.single_le_sum (f:=blockMass v) (fun a _ ↦ hv a)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
  have hh : t ≤ ‖revisedCoreWindow k v‖^2 / blockMass v i.1 :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hs ht.le).trans h.le)
  apply (Real.sqrt_le_sqrt hh).trans
  rw [revisedCore_blocks_sq (k,i.2),Finset.sum_div]
  unfold probeMassRatio
  simp only [Real.sqrt_eq_rpow]
  exact real_finset_sum_rpow_le _ _ (fun a _ ↦ div_nonneg (hv a) hp.le)
    (by norm_num) (by norm_num)

theorem ae_revisedCore_ordinary_test (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    (ht : 0 < t) :
    ∀ᵐ X ∂μ, shiftedBandMatrix X w ∈ revisedCoreEndEvent i k t →
      Real.sqrt t ≤ ∑ a ∈ revisedCoreBlocks k,
        probeMassRatio i a (pinnedRowCandidate X w i) := by
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW w i,
    ae_open_shiftedBandMatrix_det_ne_zero hW w,ae_openResolventEntry_ne_zero hW w i i]
      with X hm hd hx
  let z := ((shiftedBandMatrix X w)⁻¹ i i)⁻¹
  have he (a : Fin n) : revisedCoreWindow a (pinnedRowCandidate X w i) =
      z • revisedCoreInverseWindow i a (shiftedBandMatrix X w) := by
    ext j
    change pinnedRowCandidate X w i j.val = z * (shiftedBandMatrix X w)⁻¹ j.val i
    rw [← resolvent_entry_div_diagonal_eq_pinnedRowCandidate X w i j.val hm hd,div_eq_mul_inv,mul_comm]
  intro h
  refine revisedCore_window_ratio i k _ (blockMass_pinnedRowCandidate_pos _ w i) ht ?_
  rw [he,he,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm]
  exact mul_lt_mul_of_pos_left h (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hx)))

theorem revisedCore_ordinary_test (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ revisedCoreBlocks k, (∫⁻ X, ENNReal.ofReal
      (probeMassRatio i a (pinnedRowCandidate X w i)) ∂μ) ≤ ENNReal.ofReal C) :
    μ {X | shiftedBandMatrix X w ∈ revisedCoreEndEvent i k t} ≤
      ENNReal.ofReal (3*C/Real.sqrt t) := by
  let H (a : Fin n) (X : BandMatrix W n) :=
    ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate X w i))
  let F (X : BandMatrix W n) := ∑ a ∈ revisedCoreBlocks k, H a X
  have hm (a : Fin n) : Measurable (H a) :=
    ((continuous_blockMass a).measurable.div
      (continuous_blockMass i.1).measurable).sqrt.ennreal_ofReal.comp
      (measurable_pinnedRowCandidate_fixedParameter w i)
  have hF : Measurable F := Finset.measurable_fun_sum _ (fun a _ ↦ hm a)
  have hE : (∫⁻ X, F X ∂μ) ≤ ENNReal.ofReal (3*C) := by
    unfold F
    rw [lintegral_finsetSum _ (fun a _ ↦ hm a)]
    refine (Finset.sum_le_sum h).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hC),Finset.sum_const,nsmul_eq_mul]
    have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hC)
  refine le_trans (measure_mono_ae ?_)
    (revisedCore_markov μ F hF.aemeasurable (Real.sqrt_pos_of_pos ht) hE)
  filter_upwards [ae_revisedCore_ordinary_test hW w i k ht] with X hX
  intro hx
  exact (ENNReal.ofReal_le_ofReal (hX hx)).trans_eq
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

end NHBandPoisson
