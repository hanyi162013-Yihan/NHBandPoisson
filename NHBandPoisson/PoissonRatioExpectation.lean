module

public import NHBandPoisson.PoissonPrefactorBound

/-! Section 4.1, (4.4). Express the translated density bound as an
ordinary expectation for the original deleted-row problem. The forward
estimate is uniform for p between 1/4 and 3/4. The inverse estimate
retains the full dependence on the distance. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- S = log(tᵣ/tⱼ) for the pinned line of the matrix with row i deleted. -/
def openColumnLogRatio (i : Site W n) (j : Fin n) (z : ℂ) (X : BandMatrix W n) :=
  let v := pinnedRowCandidate X z i
  Real.log (blockMass v i.1 / blockMass v j)

theorem measurable_openColumnLogRatio (i : Site W n) (j : Fin n) (z : ℂ) :
    Measurable (openColumnLogRatio i j z) := by
  have h := (measurable_pinnedRowCandidate_joint i).comp
    (show Measurable (fun A : BandMatrix W n ↦ (A,z)) from measurable_id.prodMk measurable_const)
  exact (((continuous_blockMass i.1).measurable.comp h).div
    ((continuous_blockMass j).measurable.comp h)).log

theorem openColumnLogRatio_integral (hW : 0<W) (i : Site W (n+1)) (j : Fin (n+1)) (z : ℂ)
    (p : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : (∫⁻ X,probeTiltTest i.1 j p (openKernelLogMassIncrements (pinnedRowCandidate X z i))
      ∂openMatrixLaw W (n+1)) ≤ ENNReal.ofReal b) :
    Integrable (fun X ↦ Real.exp (-p*openColumnLogRatio i j z X)) (openMatrixLaw W (n+1)) ∧
      (∫ X, Real.exp (-p*openColumnLogRatio i j z X) ∂openMatrixLaw W (n+1)) ≤ b := by
  let μ := openMatrixLaw W (n+1)
  let F (X : BandMatrix W (n+1)) := Real.exp (-p*openColumnLogRatio i j z X)
  have hF : Measurable F := ((measurable_openColumnLogRatio i j z).const_mul (-p)).exp
  have h0 : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ Real.exp_nonneg _
  have hI : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with X hX
    have hm := blockMass_pos_of_coords_ne_zero hW _ hX
    unfold F openColumnLogRatio probeTiltTest
    dsimp only
    rw [probeLogRatio_kernel hm,Real.log_div (hm _).ne' (hm _).ne']
  have hInt : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hInt,(ENNReal.ofReal_le_ofReal_iff hb).mp
    ((ofReal_integral_eq_lintegral_ofReal hInt h0).trans_le hI)⟩

theorem probeRatioGain_interval {W q p C d δ : ℝ} (hw : 0<W) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hd : 0≤d) (hp : p ∈ Icc (1/4:ℝ) (3/4))
    (hε : C * probeRatioRemainder W ≤ 1/32) :
    2 * Real.exp (-probeRatioGain W q p C d) ≤
      2 * Real.exp (2*C) * Real.exp (-((1/32)/W) * d) := by
  have hb : 1/16 ≤ probeTiltBracket p := by
    unfold probeTiltBracket
    rw [abs_of_nonneg (le_trans (by norm_num) hp.1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2),hp.2]
  obtain ⟨ha,_,ha'⟩ := probeRatioScale_bounds hw hδ hq
  have h := mul_le_mul (div_le_div_of_nonneg_left hd ha ha') hb
    (by norm_num : (0:ℝ)≤1/16) (div_nonneg hd ha.le)
  have he := mul_le_mul_of_nonneg_right hε (div_nonneg hd hw.le)
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [show -((1/32)/W)*d = -(1/32)*(d/W) by ring,probeRatioGain]
  linarith only [h,he]

theorem probeRatioGain_inverse_all {W q C d δ : ℝ} (hw : 0<W) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hd : 0≤d) (hε : C * probeRatioRemainder W ≤ 1/32) :
    2 * Real.exp (-probeRatioGain W q (-1/2) C d) ≤
      2 * Real.exp (2*C) * Real.exp ((1+1/δ)*(d/W)) := by
  obtain ⟨_,ha,_⟩ := probeRatioScale_bounds hw hδ hq
  have h : d / probeRatioScale W q ≤ (3/2)*(1/δ)*(d/W) := by
    refine (div_le_div_of_nonneg_left hd (by positivity) ha).trans_eq ?_
    field_simp
  have he := mul_le_mul_of_nonneg_right hε (div_nonneg hd hw.le)
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,probeRatioGain,probeTiltBracket_values.2.2]
  linarith only [h,he,show 0 ≤ 1/δ*(d/W) by positivity,show 0 ≤ d/W by positivity]


end NHBandPoisson

