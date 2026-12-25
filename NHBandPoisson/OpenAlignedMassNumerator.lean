module

public import NHBandPoisson.OpenAlignedGramRows
public import NHBandPoisson.OpenAlignedJacobian

/-! Clearing the block denominators gives the log-convex numerator
of the actual open-chain profile law. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openAlignedMassNumerator (a : Fin W) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  (∏ k, openAlignedMass (pinnedProfileMass x) k ^ (5*W)) *
    (determinantMoment (openScaledAlignedMoments 0 a z (pinnedProfileMass x))).re

noncomputable def openBlockDenominatorDegree (s : Finset (Site W (n+1))) (k : Fin (n+1)) : ℕ :=
  amplitudeDrawSize s k * (survivingBlockRows s k).card

private theorem prod_openGram_rowScales (s : Finset (Site W (n+1))) (S : Fin (n+1) → ℝ) :
    (∏ r : OpenSurvivingSite s, S r.val.1 ^ amplitudeDrawSize s r.val.1) =
      ∏ k, S k ^ openBlockDenominatorDegree s k := by
  let block (r : OpenSurvivingSite s) := r.val.1
  let d := amplitudeDrawSize s
  change (∏ r, S (block r) ^ d (block r)) = _
  rw [← Fintype.prod_fiberwise block (fun r ↦ S (block r) ^ d (block r))]
  apply Finset.prod_congr rfl
  intro k _
  have h (r : {r : OpenSurvivingSite s // block r=k}) : S (block r.val) ^ d (block r.val)=S k ^ d k := by
    rw [r.property]
  simp only [h,Finset.prod_const,Finset.card_univ,← pow_mul,Fintype.card_subtype (fun r ↦ block r = k)]
  rfl

private theorem re_determinantMoment_of_real_scales {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (M : I → Matrix I I ℂ) :
    (determinantMoment (fun i ↦ d i • M i)).re=(∏ i,d i)*(determinantMoment M).re := by
  simp only [← Complex.coe_smul,determinantMoment_scaleRows,← Complex.ofReal_prod,Complex.re_ofReal_mul]

private theorem cleared_openSpread_determinant (a : Fin W) {s : Finset (Site W (n+1))}
    (hs : s∈transverseDiagonalSubsets a) (z : ℂ) (x : Fin n → ℝ) :
    let μ := pinnedProfileMass x
    let S := openAlignedMass μ
    (∏ k, S k ^ (5*W))*(determinantMoment (openSpreadAlignedMoments 0 a z μ s)).re =
      (determinantMoment (openGramRow a s z x)).re * ∏ k, S k ^ (5*W-openBlockDenominatorDegree s k) := by
  intro μ S
  have hRows : openGramRow a s z x = fun r ↦ S r.val.1 ^ amplitudeDrawSize s r.val.1 •
      openSpreadAlignedMoments 0 a z μ s r :=
    funext (openGramRow_eq_smul_spread a s hs z x)
  rw [hRows,re_determinantMoment_of_real_scales,prod_openGram_rowScales]
  have hProd : (∏ k, S k ^ (5*W)) = (∏ k, S k ^ openBlockDenominatorDegree s k) *
      ∏ k, S k ^ (5*W-openBlockDenominatorDegree s k) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [← pow_add,Nat.add_sub_of_le]
    exact (amplitudeDrawSize_mul_survivingBlockRows_le a hs k).trans (by omega)
  rw [hProd]
  ring

theorem openAlignedMassNumerator_eq_sum (a : Fin W) (z : ℂ) (x : Fin n → ℝ) :
    openAlignedMassNumerator a z x =
      ∑ s ∈ transverseDiagonalSubsets a, (‖z‖^2)^s.card *
        ((determinantMoment (openGramRow a s z x)).re *
          ∏ k, openAlignedMass (pinnedProfileMass x) k ^ (5*W-openBlockDenominatorDegree s k)) := by
  unfold openAlignedMassNumerator
  rw [determinantMoment_openAligned_transverseDiagonal_expansion,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul,
    determinantMoment_openSpreadAlignedMoments 0 a z _ (pinnedProfileMass_pos x) s hs]
  rw [mul_left_comm,cleared_openSpread_determinant a hs z x]

theorem openAlignedMassNumerator_logConvex (a : Fin W) (z : ℂ) (hz : ‖z‖≤1) :
    NonnegativeMidpointLogConvex (openAlignedMassNumerator (n := n) a z) := by
  simp_rw [show openAlignedMassNumerator (n := n) a z = _ from funext (openAlignedMassNumerator_eq_sum a z)]
  apply NonnegativeMidpointLogConvex.sum
  intro s hs
  exact (NonnegativeMidpointLogConvex.const (pow_nonneg (sq_nonneg ‖z‖) s.card)).mul
    ((openGramRow_determinant_logConvex a s hs z hz).mul
      (NonnegativeMidpointLogConvex.prod _ _ fun k _ ↦
        (openAlignedMass_logConvex k).pow (5*W-openBlockDenominatorDegree s k)))

end NHBandPoisson
