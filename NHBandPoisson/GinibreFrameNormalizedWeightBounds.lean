module

public import NHBandPoisson.GinibreFrameFrozenDiagonalBounds
public import NHBandPoisson.GinibreFramePrefixDeviation

/-! Normalized centered weights and inverse mean weights have uniform
moments once the preceding normalized triangular prefixes do. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k : ℕ}

def ginibreFrameNormalizedPrefixDeviation (p : GinibreFrameBulkParameters δ)
    (x : TangentSamples k p) : ℝ :=
  ginibreFrameActualPrefixDeviation x/p.scale

theorem ginibreFrameNormalizedPrefixDeviation_nonneg (p : GinibreFrameBulkParameters δ)
    (x : TangentSamples k p) : 0≤ginibreFrameNormalizedPrefixDeviation p x :=
  div_nonneg (ginibreFrameActualPrefixDeviation_nonneg x) p.scale_pos.le

theorem measurable_ginibreFrameNormalizedPrefixDeviation (p : GinibreFrameBulkParameters δ) :
    Measurable (ginibreFrameNormalizedPrefixDeviation (k:=k) p) :=
  measurable_ginibreFrameActualPrefixDeviation.div_const _

def ginibreFrameFrozenCenteredWeightBound (p : GinibreFrameBulkParameters δ) (f : FrozenSamples k p) : ℝ :=
  let d := ginibreFrameFrozenDiagonalPathSize p f
  1+Real.exp d*(ginibreFrameNormalizedPrefixDeviation p (ginibreTangentFrozenLeadingComponents f)+d)

def ginibreFrameFrozenInverseMeanBound (p : GinibreFrameBulkParameters δ) (f : FrozenSamples k p) : ℝ :=
  (k.factorial:ℝ)*(1+ginibreFrameFrozenCenteredWeightBound p f)^k*
    Real.exp ((k:ℝ)*ginibreFrameFrozenDiagonalPathSize p f)

theorem ginibreFrameFrozenCenteredWeightBound_pos (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) : 0<ginibreFrameFrozenCenteredWeightBound p f := by
  have h₁ := ginibreFrameFrozenDiagonalPathSize_nonneg p f
  have h₂ := ginibreFrameNormalizedPrefixDeviation_nonneg p (ginibreTangentFrozenLeadingComponents f)
  unfold ginibreFrameFrozenCenteredWeightBound
  positivity

theorem ginibreFrameFrozenInverseMeanBound_pos (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) : 0<ginibreFrameFrozenInverseMeanBound p f := by
  unfold ginibreFrameFrozenInverseMeanBound
  have h := ginibreFrameFrozenCenteredWeightBound_pos p f
  have hF : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

set_option maxHeartbeats 4000000 in
theorem norm_ginibreTangentFrozenClosingWeight_sub_one_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (i : Fin (p.sitesMinusOne+1)) (a b : Fin k) :
    ‖(ginibreTangentFrozenClosingWeight f i-1) a b‖ ≤
      p.scale*ginibreFrameFrozenCenteredWeightBound p f := by
  let x := ginibreTangentFrozenLeadingComponents f
  let d := ginibreFrameFrozenDiagonalPathSize p f
  let A := ginibreFrameNormalizedPrefixDeviation p x
  let v (j : Fin p.sitesMinusOne) := ginibreTangentFrozenDiagonal f j.castSucc
  let e := ∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal v) i j
  let H := (ginibreFrameActualTangentPrefix x i)⁻¹
  have hd : 0≤d := ginibreFrameFrozenDiagonalPathSize_nonneg p f
  have hA : 0≤A := ginibreFrameNormalizedPrefixDeviation_nonneg p x
  have he : |e|≤p.scale*d := (abs_ginibreFrameFrozenLastLogPrefix_le p f i).trans (by
    have h := mul_nonneg p.scale_pos.le hd
    unfold d at *
    nlinarith only [h])
  have hH (u v : Fin k) : ‖(H.val-1) u v‖≤p.scale*A := by
    have h := norm_ginibreFrameActualPrefix_inv_sub_one_le x i u v
    unfold A ginibreFrameNormalizedPrefixDeviation
    rwa [show p.scale*(ginibreFrameActualPrefixDeviation x/p.scale)=ginibreFrameActualPrefixDeviation x by
      field_simp [p.scale_pos.ne']]
  have hEqual : ginibreTangentFrozenClosingWeight f i=(Real.exp e:ℂ) • H.val := rfl
  rw [hEqual]
  refine (norm_exp_smul_matrix_sub_one_apply_le H.val (mul_nonneg p.scale_pos.le hd) he hH a b).trans ?_
  have hB : Real.exp (p.scale*d)≤Real.exp d :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right p.scale_le_one hd).trans_eq (one_mul _))
  refine (mul_le_mul_of_nonneg_right hB
    (add_nonneg (mul_nonneg p.scale_pos.le hA) (mul_nonneg p.scale_pos.le hd))).trans ?_
  change Real.exp d*(p.scale*A+p.scale*d)≤p.scale*(1+Real.exp d*(A+d))
  nlinarith only [p.scale_pos.le]

theorem norm_ginibreTangentFrozenClosingWeight_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (i : Fin (p.sitesMinusOne+1)) (a b : Fin k) :
    ‖ginibreTangentFrozenClosingWeight f i a b‖≤1+ginibreFrameFrozenCenteredWeightBound p f := by
  let E := ginibreTangentFrozenClosingWeight f i
  have h := norm_add_le ((E-1) a b) ((1:Matrix (Fin k) (Fin k) ℂ) a b)
  rw [Matrix.sub_apply,sub_add_cancel] at h
  have hBound := (norm_ginibreTangentFrozenClosingWeight_sub_one_le p f i a b).trans
    ((mul_le_mul_of_nonneg_right p.scale_le_one (ginibreFrameFrozenCenteredWeightBound_pos p f).le).trans_eq
      (one_mul _))
  exact h.trans ((add_le_add hBound (norm_ginibreFrameOne_entry_le a b)).trans_eq (add_comm _ _))

theorem norm_ginibreTangentFrozenInverseMean_le (p : GinibreFrameBulkParameters δ)
    (f : FrozenSamples k p) (a b : Fin k) :
    ‖(ginibreFrameMeanWeight (ginibreTangentFrozenClosingWeight f))⁻¹ a b‖≤
      ginibreFrameFrozenInverseMeanBound p f := by
  let d := ginibreFrameFrozenDiagonalPathSize p f
  let A := ginibreFrameFrozenCenteredWeightBound p f
  let x := ginibreTangentFrozenLeadingComponents f
  let X := (ginibreFrameSuccessiveClosure p.sitesMinusOne k (ginibreFrameTangentFreeCoordinates x)).1
  let v (j : Fin p.sitesMinusOne) := ginibreTangentFrozenDiagonal f j.castSucc
  have hDiff (i : Fin (p.sitesMinusOne+1)) (u w : Fin k) :
      ‖(ginibreFrameClosingRowWeight v X i-1) u w‖≤A :=
    (norm_ginibreTangentFrozenClosingWeight_sub_one_le p f i u w).trans
      ((mul_le_mul_of_nonneg_right p.scale_le_one (ginibreFrameFrozenCenteredWeightBound_pos p f).le).trans_eq
        (one_mul _))
  have hD (i : Fin (p.sitesMinusOne+1)) (b : Fin k) : -d≤ginibreFrameClosingRowWeightExponent v X i b := by
    have h := (abs_ginibreFrameFrozenRowWeightExponent_le p f i b).trans
      ((mul_le_mul_of_nonneg_right p.scale_le_one (ginibreFrameFrozenDiagonalPathSize_nonneg p f)).trans_eq
        (one_mul _))
    exact (abs_le.mp h).1
  have h := norm_ginibreFrameClosingMeanWeight_inverse_le v X
    (ginibreFrameFrozenCenteredWeightBound_pos p f).le hDiff hD a b
  refine h.trans_eq ?_
  unfold ginibreFrameFrozenInverseMeanBound
  rw [mul_comm (ginibreFrameFrozenDiagonalPathSize p f) (k:ℝ)]

theorem uniformPowerIntegralBounds_ginibreFrameFrozenCenteredWeightBound
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (frozenLaw k) (ginibreFrameFrozenCenteredWeightBound (δ:=δ) (k:=k)) := by
  have hd := uniformPowerIntegralBounds_ginibreFrameFrozenDiagonalPathSize hδ hδ' k
  have hE := uniformPowerIntegralBounds_exp_ginibreFrameFrozenDiagonalPathSize hδ hδ' k (t:=1) (by norm_num)
  have hX := h.comp (fun p f ↦ ginibreTangentFrozenLeadingComponents f) (fun p ↦ p.measurePreserving_leading k)
  have hOne := UniformPowerIntegralBounds.const (μ:=frozenLaw (δ:=δ) k) 1
  have hExp := hE.mono (fun p ↦ Real.continuous_exp.measurable.comp
    (measurable_ginibreFrameFrozenDiagonalPathSize p)) (by intro p f; rw [one_mul]; exact le_rfl)
  exact hOne.add (hExp.mul (hX.add hd))

theorem uniformPowerIntegralBounds_ginibreFrameFrozenInverseMeanBound
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (frozenLaw k) (ginibreFrameFrozenInverseMeanBound (δ:=δ) (k:=k)) := by
  have hA := uniformPowerIntegralBounds_ginibreFrameFrozenCenteredWeightBound hδ hδ' k h
  have hE := uniformPowerIntegralBounds_exp_ginibreFrameFrozenDiagonalPathSize hδ hδ' k
    (t:=(k:ℝ)) (by positivity)
  have hOne := UniformPowerIntegralBounds.const (μ:=frozenLaw (δ:=δ) k) 1
  have hFact := UniformPowerIntegralBounds.const (μ:=frozenLaw (δ:=δ) k) (k.factorial:ℝ)
  exact (hFact.mul ((hOne.add hA).pow k)).mul hE

end NHBandPoisson
