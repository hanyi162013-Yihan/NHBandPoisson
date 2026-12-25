module

public import NHBandPoisson.GinibreFrameNormalizedPrefixMoments

/-! The corrected shear and the diagonal path propagate the uniform
moments of the normalized triangular prefix to the next rank. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k : ℕ}

def ginibreFrameSplitCorrectedPrefixBound (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) : ℝ :=
  (∑ j : Fin k, ginibreFrameSplitNormalizedWeightedPrefix j p z) +
    (k:ℝ)*(1+ginibreFrameFrozenCenteredWeightBound p z.1)*
      ∑ j : Fin k, ginibreFrameSplitScaledRowShift j p z

theorem ginibreFrameSplitCorrectedPrefixBound_nonneg
    (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) :
    0≤ginibreFrameSplitCorrectedPrefixBound p z := by
  have h₁ (j : Fin k) : 0≤ginibreFrameSplitNormalizedWeightedPrefix j p z :=
    div_nonneg (ginibreWeightedShearPrefixMax_nonneg _ _ _) p.scale_pos.le
  have h₂ (j : Fin k) : 0≤ginibreFrameSplitScaledRowShift j p z :=
    mul_nonneg p.width_pos.le (norm_nonneg _)
  have hA := (ginibreFrameFrozenCenteredWeightBound_pos p z.1).le
  unfold ginibreFrameSplitCorrectedPrefixBound
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ h₁ j)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ h₂ j))

set_option maxHeartbeats 4800000 in
theorem norm_ginibreFrameCorrectedSplitPrefix_le
    (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) (i : Fin (p.sitesMinusOne+1)) (j : Fin k) :
    let E := ginibreTangentFrozenClosingWeight z.1
    let η := ginibreTangentConjugateShearRow z.2
    let c := ginibreFrameRowMeanShift E η
    ‖∑ t, ginibreFramePrefix (fun u ↦ ((η u+c) ᵥ* E u) j) i t‖≤
      p.scale*ginibreFrameSplitCorrectedPrefixBound p z := by
  intro E η c
  let a := 1+ginibreFrameFrozenCenteredWeightBound p z.1
  let w := ∑ b : Fin k, ginibreFrameSplitScaledRowShift b p z
  let v := ∑ b : Fin k, ginibreFrameSplitNormalizedWeightedPrefix b p z
  have ha : 0≤a := by
    unfold a
    exact add_nonneg zero_le_one (ginibreFrameFrozenCenteredWeightBound_pos p z.1).le
  have hw₀ (b : Fin k) : 0≤ginibreFrameSplitScaledRowShift b p z :=
    mul_nonneg p.width_pos.le (norm_nonneg _)
  have hv₀ (b : Fin k) : 0≤ginibreFrameSplitNormalizedWeightedPrefix b p z :=
    div_nonneg (ginibreWeightedShearPrefixMax_nonneg _ _ _) p.scale_pos.le
  have hw : 0≤w := Finset.sum_nonneg fun b _ ↦ hw₀ b
  have hc (b : Fin k) : ‖c b‖≤w/p.width := by
    apply (le_div_iff₀ p.width_pos).mpr
    have h : p.width*‖c b‖≤w :=
      Finset.single_le_sum (f:=fun b ↦ ginibreFrameSplitScaledRowShift b p z)
        (fun b _ ↦ hw₀ b) (Finset.mem_univ b)
    simpa only [mul_comm] using h
  have hE (t : Fin (p.sitesMinusOne+1)) (a' b : Fin k) : ‖E t a' b‖≤a :=
    norm_ginibreTangentFrozenClosingWeight_le p z.1 t a' b
  have h := norm_ginibreShiftedWeightedShear_prefix_le_add E z.2 c
    (div_nonneg hw p.width_pos.le) ha hc hE i j
  have hPrefix : ‖∑ t ∈ prefixBonds i, (η t ᵥ* E t) j‖≤p.scale*v := by
    refine (norm_ginibreWeightedShear_prefix_le_max E j z.2 i).trans ?_
    have hSum : ginibreFrameSplitNormalizedWeightedPrefix j p z≤v :=
      Finset.single_le_sum (fun b _ ↦ hv₀ b) (Finset.mem_univ j)
    change ginibreWeightedShearPrefixMax E j z.2/p.scale≤v at hSum
    simpa only [mul_comm] using (div_le_iff₀ p.scale_pos).mp hSum
  have he : (p.sitesMinusOne+1:ℝ)*(k:ℝ)*(w/p.width)*a = p.scale^2*((k:ℝ)*a*w) := by
    rw [p.scale_sq]
    ring
  refine h.trans ?_
  rw [he]
  have hs : p.scale^2≤p.scale := by
    have h' := mul_le_mul_of_nonneg_right p.scale_le_one p.scale_pos.le
    simpa only [one_mul,pow_two] using h'
  have hW := mul_le_mul_of_nonneg_right hs (by positivity : 0≤(k:ℝ)*a*w)
  calc
    _ ≤ p.scale*v+p.scale*((k:ℝ)*a*w) := add_le_add hPrefix hW
    _ = _ := by unfold v w a ginibreFrameSplitCorrectedPrefixBound; ring

theorem uniformPowerIntegralBounds_ginibreFrameSplitCorrectedPrefixBound
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (ginibreFrameSplitLaw k) (ginibreFrameSplitCorrectedPrefixBound (δ:=δ) (k:=k)) := by
  have hA := (UniformPowerIntegralBounds.const (μ:=frozenLaw (δ:=δ) k) 1).add
    (uniformPowerIntegralBounds_ginibreFrameFrozenCenteredWeightBound hδ hδ' k h)
  have hAP := hA.comp (fun _ ↦ Prod.fst) (fun p ↦ measurePreserving_fst (μ:=p.frozenLaw k) (ν:=p.shearLaw k))
  have hW := UniformPowerIntegralBounds.finset_sum (μ:=ginibreFrameSplitLaw (δ:=δ) k)
    (Finset.univ : Finset (Fin k)) (ginibreFrameSplitScaledRowShift (δ:=δ))
    (fun j _ ↦ uniformPowerIntegralBounds_ginibreFrameSplitScaledRowShift hδ hδ' k j h)
  have hP := UniformPowerIntegralBounds.finset_sum (μ:=ginibreFrameSplitLaw (δ:=δ) k)
    (Finset.univ : Finset (Fin k)) (ginibreFrameSplitNormalizedWeightedPrefix (δ:=δ))
    (fun j _ ↦ uniformPowerIntegralBounds_ginibreFrameSplitNormalizedWeightedPrefix hδ hδ' k j h)
  exact hP.add (((UniformPowerIntegralBounds.const (μ:=ginibreFrameSplitLaw (δ:=δ) k) (k:ℝ)).mul hAP).mul hW)

def ginibreFrameSplitPrefixAdvanceBound (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) : ℝ :=
  let a := ginibreFrameNormalizedPrefixDeviation p (ginibreTangentFrozenLeadingComponents z.1)
  let d := ginibreFrameFrozenDiagonalPathSize p z.1
  let b := ginibreFrameSplitCorrectedPrefixBound p z
  a+d*Real.exp d+((k:ℝ)*(1+a)+Real.exp d)*b

theorem uniformPowerIntegralBounds_ginibreFrameSplitPrefixAdvanceBound
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (ginibreFrameSplitLaw k) (ginibreFrameSplitPrefixAdvanceBound (δ:=δ) (k:=k)) := by
  have hA := h.comp (fun p f ↦ ginibreTangentFrozenLeadingComponents f) (fun p ↦ p.measurePreserving_leading k)
  have hD := uniformPowerIntegralBounds_ginibreFrameFrozenDiagonalPathSize hδ hδ' k
  have hExp0 := uniformPowerIntegralBounds_exp_ginibreFrameFrozenDiagonalPathSize hδ hδ' k (t:=1) (by norm_num)
  have hExp := hExp0.mono (fun p ↦ Real.continuous_exp.measurable.comp
    (measurable_ginibreFrameFrozenDiagonalPathSize p)) (by intro p z; rw [one_mul]; exact le_rfl)
  have hA' := hA.comp (fun _ ↦ Prod.fst) (fun p ↦ measurePreserving_fst (μ:=p.frozenLaw k) (ν:=p.shearLaw k))
  have hD' := hD.comp (fun _ ↦ Prod.fst) (fun p ↦ measurePreserving_fst (μ:=p.frozenLaw k) (ν:=p.shearLaw k))
  have hExp' := hExp.comp (fun _ ↦ Prod.fst) (fun p ↦ measurePreserving_fst (μ:=p.frozenLaw k) (ν:=p.shearLaw k))
  have hB := uniformPowerIntegralBounds_ginibreFrameSplitCorrectedPrefixBound hδ hδ' k h
  let μ := ginibreFrameSplitLaw (δ:=δ) k
  have hK := UniformPowerIntegralBounds.const (μ:=μ) (k:ℝ)
  have hOne := UniformPowerIntegralBounds.const (μ:=μ) 1
  exact (hA'.add (hD'.mul hExp')).add (((hK.mul (hOne.add hA')).add hExp').mul hB)

set_option maxHeartbeats 5200000 in
theorem ginibreFrameNormalizedPrefixDeviation_le_splitAdvance
    (p : GinibreFrameBulkParameters δ) (x : TangentSamples (k+1) p) :
    ginibreFrameNormalizedPrefixDeviation p x≤
      ginibreFrameSplitPrefixAdvanceBound p (ginibreTangentRowSplit k p.sitesMinusOne x) := by
  let z := ginibreTangentRowSplit k p.sitesMinusOne x
  let y := ginibreTangentFrozenLeadingComponents z.1
  let a := ginibreFrameNormalizedPrefixDeviation p y
  let d := ginibreFrameFrozenDiagonalPathSize p z.1
  let b := ginibreFrameSplitCorrectedPrefixBound p z
  have ha : 0≤a := ginibreFrameNormalizedPrefixDeviation_nonneg p y
  have hd : 0≤d := ginibreFrameFrozenDiagonalPathSize_nonneg p z.1
  have hb : 0≤b := ginibreFrameSplitCorrectedPrefixBound_nonneg p z
  have hDiag (i : Fin (p.sitesMinusOne+1)) :
      |∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal
        (fun l : Fin p.sitesMinusOne ↦ ginibreTangentFrozenDiagonal z.1 l.castSucc)) i j| ≤ p.scale*d :=
    (abs_ginibreFrameFrozenLastLogPrefix_le p z.1 i).trans
      (by nlinarith only [mul_nonneg p.scale_pos.le hd])
  have hOne := ginibreFrameActualPrefixDeviation_succ_le x
    (mul_nonneg p.scale_pos.le hd) (mul_nonneg p.scale_pos.le hb)
    hDiag (norm_ginibreFrameCorrectedSplitPrefix_le p z)
  have hEq : ginibreFrameActualPrefixDeviation y=p.scale*a := by
    unfold a ginibreFrameNormalizedPrefixDeviation
    field_simp [p.scale_pos.ne']
  change ginibreFrameActualPrefixDeviation x≤ginibreFrameActualPrefixDeviation y+
    (p.scale*d)*Real.exp (p.scale*d)+
      ((k:ℝ)*(1+ginibreFrameActualPrefixDeviation y)+Real.exp (p.scale*d))*(p.scale*b) at hOne
  rw [hEq] at hOne
  have hScaleA : p.scale*a≤a :=
    (mul_le_mul_of_nonneg_right p.scale_le_one ha).trans_eq (one_mul _)
  have hExp : Real.exp (p.scale*d)≤Real.exp d :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right p.scale_le_one hd).trans_eq (one_mul _))
  unfold ginibreFrameNormalizedPrefixDeviation
  apply (div_le_iff₀ p.scale_pos).mpr
  refine hOne.trans ?_
  calc
    _ ≤ p.scale*a+(p.scale*d)*Real.exp d+((k:ℝ)*(1+a)+Real.exp d)*(p.scale*b) := by
      have hMain := mul_le_mul_of_nonneg_left hExp (mul_nonneg p.scale_pos.le hd)
      have hCoeff : (k:ℝ)*(1+p.scale*a)+Real.exp (p.scale*d) ≤ (k:ℝ)*(1+a)+Real.exp d :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hScaleA) (by positivity)) hExp
      exact add_le_add (add_le_add le_rfl hMain)
        (mul_le_mul_of_nonneg_right hCoeff (mul_nonneg p.scale_pos.le hb))
    _ = _ := by unfold ginibreFrameSplitPrefixAdvanceBound a d b z y; ring

theorem uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation_succ
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (tangentLaw (k+1)) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k+1)) := by
  have hB := uniformPowerIntegralBounds_ginibreFrameSplitPrefixAdvanceBound hδ hδ' k h
  have hT := hB.comp (fun p ↦ ginibreTangentRowSplit k p.sitesMinusOne) (fun p ↦ p.measurePreserving_rowSplit k)
  apply hT.mono measurable_ginibreFrameNormalizedPrefixDeviation
  intro p x
  rw [abs_of_nonneg (ginibreFrameNormalizedPrefixDeviation_nonneg p x)]
  exact (ginibreFrameNormalizedPrefixDeviation_le_splitAdvance p x).trans (le_abs_self _)

theorem uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k)) := by
  induction k with
  | zero =>
    apply (UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) 0) 0).mono
      measurable_ginibreFrameNormalizedPrefixDeviation
    intro p x
    let I := Fin (p.sitesMinusOne+1) × Fin 0 × Fin 0
    have : IsEmpty I := ⟨fun j ↦ Fin.elim0 j.2.1⟩
    simp [ginibreFrameNormalizedPrefixDeviation,ginibreFrameActualPrefixDeviation]
  | succ k ih =>
    exact uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation_succ hδ hδ' k ih

theorem uniformPowerIntegralBounds_ginibreFrameScaledRowShift_allRanks
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (j : Fin k) :
    UniformPowerIntegralBounds (tangentLaw (k+1))
      (fun (p : GinibreFrameBulkParameters δ) x ↦ p.width*‖ginibreFrameTangentRowShift x j‖) :=
  uniformPowerIntegralBounds_ginibreFrameScaledRowShift hδ hδ' k j
    (uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation hδ hδ' k)

end NHBandPoisson
