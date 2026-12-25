module

public import NHBandPoisson.GinibreFramePrefixRankAdvance
public import NHBandPoisson.GinibreFrameShiftFrobeniusSplit

/-! The constant closing shear has all fixed moments at inverse-width scale. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ}

def ginibreFrameScaledConstantShiftSq {k : ℕ}
    (p : GinibreFrameBulkParameters δ) (x : TangentSamples k p) : ℝ :=
  p.width^2*ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (ginibreFrameConstantClosureShift x))

theorem ginibreFrameScaledConstantShiftSq_succ {k : ℕ}
    (p : GinibreFrameBulkParameters δ) (x : TangentSamples (k+1) p) :
    ginibreFrameScaledConstantShiftSq p x =
      ginibreFrameScaledConstantShiftSq p (ginibreTangentFrozenLeadingComponents
        (ginibreTangentRowSplit k p.sitesMinusOne x).1)+
        2*∑ j, (p.width*‖ginibreFrameTangentRowShift x j‖)^2 := by
  unfold ginibreFrameScaledConstantShiftSq
  rw [ginibreFrameConstantClosureShift_frobeniusSq]
  simp only [mul_pow,← Finset.mul_sum]
  ring

theorem uniformPowerIntegralBounds_ginibreFrameScaledConstantShiftSq (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameScaledConstantShiftSq (δ:=δ) (k:=k)) := by
  induction k with
  | zero =>
    have h (p : GinibreFrameBulkParameters δ) (x : TangentSamples 0 p) :
        ginibreFrameScaledConstantShiftSq p x = 0 := by
      unfold ginibreFrameScaledConstantShiftSq
      rw [ginibreHermitianFrobeniusSq_eq_component]
      have : IsEmpty (GinibreHermitianComponent 0) := ⟨fun j ↦ by
        rcases j with a|a
        · exact Fin.elim0 a
        · rcases a with a|a <;> exact Fin.elim0 a.1⟩
      simp
    have he : ginibreFrameScaledConstantShiftSq (δ:=δ) (k:=0) = fun _ _ ↦ 0 := funext fun p ↦ funext (h p)
    rw [he]
    exact UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) 0) 0
  | succ k ih =>
    have hF := ih.comp (fun p f ↦ ginibreTangentFrozenLeadingComponents f)
      (fun p ↦ p.measurePreserving_leading k)
    have hT := hF.comp (fun p x ↦ (ginibreTangentRowSplit k p.sitesMinusOne x).1)
      (fun p ↦ p.measurePreserving_frozen k)
    have hR := UniformPowerIntegralBounds.finset_sum (μ:=tangentLaw (δ:=δ) (k+1))
      (Finset.univ : Finset (Fin k))
      (fun j p x ↦ (p.width*‖ginibreFrameTangentRowShift x j‖)^2)
      (fun j _ ↦ (uniformPowerIntegralBounds_ginibreFrameScaledRowShift_allRanks hδ hδ' k j).pow 2)
    have hC := UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) (k+1)) 2
    have he : ginibreFrameScaledConstantShiftSq (δ:=δ) (k:=k+1) =
        fun p x ↦ ginibreFrameScaledConstantShiftSq p (ginibreTangentFrozenLeadingComponents
          (ginibreTangentRowSplit k p.sitesMinusOne x).1)+
          2*∑ j, (p.width*‖ginibreFrameTangentRowShift x j‖)^2 :=
      funext fun p ↦ funext (ginibreFrameScaledConstantShiftSq_succ p)
    rw [he]
    exact hT.add (hC.mul hR)

set_option maxHeartbeats 4600000 in
theorem exists_ginibreFrameClosedTangentShiftSize_even_le
    (hδ : 0<δ) (hδ' : δ≤1) (k m : ℕ) :
    ∃ A > (0:ℝ), ∀ (p : GinibreFrameBulkParameters δ),
      let c := ginibreFrameClosedTangentShiftSize (k:=k) (n:=p.sitesMinusOne)
      Integrable (fun x ↦ (c x)^(2*m)) (p.tangentLaw (k+1)) ∧
        (∫ x, (c x)^(2*m) ∂p.tangentLaw (k+1))≤A/p.width^(2*m) := by
  obtain ⟨C,hC,h⟩ := (uniformPowerIntegralBounds_ginibreFrameScaledConstantShiftSq hδ hδ' (k+1)).bound m
  refine ⟨1+C.toReal,by positivity,?_⟩
  intro p c
  let μ := p.tangentLaw (k+1)
  let a := p.width^(2*m)
  let G (x : TangentSamples (k+1) p) := (c x)^(2*m)
  have ha : 0<a := pow_pos p.width_pos _
  have hG : Measurable G := measurable_ginibreFrameClosedTangentShiftSize.pow_const _
  have hPt (x : TangentSamples (k+1) p) :
      ENNReal.ofReal (G x) =
        ENNReal.ofReal a⁻¹*ENNReal.ofReal (|ginibreFrameScaledConstantShiftSq p x|^m) := by
    have hc : ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (ginibreFrameConstantClosureShift x)) =
        (c x)^2 := (ginibreFrameClosedTangentShiftSize_sq x).symm
    unfold ginibreFrameScaledConstantShiftSq
    rw [hc,abs_of_nonneg (by positivity),← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    congr 1
    simp only [mul_pow,← pow_mul]
    change G x=a⁻¹*(a*G x)
    rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  have hInt : (∫⁻ x, ENNReal.ofReal (G x) ∂μ)≤ENNReal.ofReal (C.toReal/a) := by
    simp_rw [hPt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h p) _).trans_eq ?_
    calc
      _ = ENNReal.ofReal a⁻¹*ENNReal.ofReal C.toReal :=
        congrArg _ (ENNReal.ofReal_toReal hC).symm
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
        congr 1
        exact inv_mul_eq_div _ _
  have h₀ : 0≤ᵐ[μ] G := ae_of_all _ (fun _ ↦ by
    unfold G
    exact pow_nonneg (ginibreFrameClosedTangentShiftSize_nonneg _) _)
  have hI : Integrable G μ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable h₀).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt)
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI h₀] at hInt
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hInt).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le)

theorem exists_ginibreFrameClosedTangentShiftSize_fourth_le
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ A > (0:ℝ), ∀ (p : GinibreFrameBulkParameters δ),
      let c := ginibreFrameClosedTangentShiftSize (k:=k) (n:=p.sitesMinusOne)
      Integrable (fun x ↦ (c x)^4) (p.tangentLaw (k+1)) ∧
        (∫ x, (c x)^4 ∂p.tangentLaw (k+1))≤A/p.width^4 :=
  exists_ginibreFrameClosedTangentShiftSize_even_le hδ hδ' k 2

end NHBandPoisson
