module

public import NHBandPoisson.PinnedRingGibbsLinearFunctionalRectangle
public import NHBandPoisson.RingWeightedNeighborSquare

/-! A weighted second-moment cutoff yields a factorization estimate
whose error depends on the size of the direction in the sum norm. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

private theorem linearFunctionalShift_abs_coord_le {L : ℕ}
    (F : RingIncrements L →L[ℝ] ℝ) (v : RingIncrements L) (hV : 0 < F v)
    {a s D : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hPoint : ∀ i, |v.val i| ≤ D*F v)
    {x : ℝ} (hx : |x| ≤ s) (i : Fin L) :
    |(x/(a*F v))*v.val i| ≤ D*s/a := by
  rw [abs_mul,abs_div,abs_of_pos (mul_pos ha hV)]
  have h := mul_le_mul (div_le_div_of_nonneg_right hx (mul_nonneg ha.le hV.le))
    (hPoint i) (abs_nonneg _) (div_nonneg hs (mul_nonneg ha.le hV.le))
  exact h.trans_eq (by field_simp [ha.ne',hV.ne'])

set_option maxHeartbeats 7500000 in
theorem exists_tvDist_pinnedRingGibbsWeightedLinearFunctionalProduct_le :
    ∃ C > (0:ℝ), ∀ {q δ W M r K D s R : ℝ},
    0 ≤ q → 0 < δ → δ ≤ 1 → q ≤ 1-δ → (hW : 0 < W) → 0 ≤ M → M < W/2 →
    0 ≤ r → 0 ≤ K → 0 ≤ D → 0 ≤ s → 0 ≤ R → s ≤ Real.sqrt W*r → (1+2*D)*r ≤ 1 →
    ∀ (k : ℕ) (F : RingIncrements (k+1) →L[ℝ] ℝ) (v : RingIncrements (k+1)) (hV : 0 < F v),
    (∀ y : RingIncrements (k+1), (∑ i, v.val i*flatScoreLinear q (k+1) y.val i) = F y) →
    (∑ i, |v.val i|) ≤ K*F v →
    (∀ i, |v.val i| ≤ D*F v) →
    ∀ (H : RingIncrements (k+1) → ℝ), Measurable H →
    (∀ y z, H y-H z ≤ M*(∑ i, |y.val i-z.val i|)) →
    ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
    let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
    let T := linearFunctionalSplit F v hV.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    let γ := gaussianReal 0 (F v).toNNReal
    let A : Set ℝ := {x | |x| ≤ s}
    let Good := (incrementCube (k+1) r ∩ {y | |Real.sqrt W*F y| ≤ s}) ∩
      {y | W*ringWeightedNeighborSquare v.val y.val ≤ R*(K*F v)}
    let ε := (C*(6*R+24*D^2*s^2)+M)*(K*s/Real.sqrt W)
    P Good ≠ 0 → 0 < γ.real A →
    ∃ Q : ProbabilityMeasure (↥F.ker),
      tvDist (P.map T) (γ.prod (Q : Measure (↥F.ker))) ≤
        2*((Real.exp ε)^2/γ.real A-1)+2*(P.real Goodᶜ+γ.real Aᶜ) := by
  obtain ⟨C,hC,hCmp⟩ := exists_ringGibbsLogRatio_cube_abs_sub_le_weighted
  refine ⟨C,hC,?_⟩
  intro q δ W M r K D s R hq hδ hδ' hBulk hW hM hGap hr hK hD hs hR hScale hSmall
    k F v hV hv hVnorm hPoint H hH hLip hFin P T γ A Good ε hGood hApos
  let L := k+1
  let a := Real.sqrt W
  have ha : 0 < a := Real.sqrt_pos.mpr hW
  let d := D*s/a
  have hd : 0 ≤ d := by unfold d; positivity
  have hdR : d ≤ D*r := by
    apply (div_le_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_left hScale hD).trans_eq (by ring)
  have hdEq : W*d^2 = D^2*s^2 := by
    unfold d a
    rw [div_pow,Real.sq_sqrt hW.le,mul_pow]
    field_simp [hW.ne']
  let B : Set ↥F.ker := {b | b.val ∈ incrementCube L ((1+D)*r) ∧
    W*ringWeightedNeighborSquare v.val b.val.val ≤ (2*R+6*D^2*s^2)*(K*F v)}
  have hB : MeasurableSet B := by
    apply MeasurableSet.inter ((measurableSet_incrementCube _ _).preimage measurable_subtype_coe)
    exact measurableSet_le (((continuous_ringWeightedNeighborSquare v.val).comp
      (continuous_subtype_val.comp continuous_subtype_val)).const_mul W).measurable measurable_const
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  let μ := P.map T
  let S := A ×ˢ B
  have hS : MeasurableSet S := hA.prod hB
  have hT := T.continuous.measurable
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hWeighted {x y : Fin L → ℝ} (hClose : ∀ i, |x i-y i| ≤ d) :
      W*ringWeightedNeighborSquare v.val x ≤ 2*(W*ringWeightedNeighborSquare v.val y) +
        (6*D^2*s^2)*(K*F v) := by
    have h := mul_le_mul_of_nonneg_left
      (ringWeightedNeighborSquare_le_of_coordinate_dist_le v.val x y hd hClose) hW.le
    have he : (6:ℝ)*W*d^2 = 6*D^2*s^2 := by rw [mul_assoc,hdEq]; ring
    calc
      _ ≤ 2*(W*ringWeightedNeighborSquare v.val y) + (6*D^2*s^2)*(∑ i, |v.val i|) := by
        linear_combination h + he*(∑ i, |v.val i|)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hVnorm
        (show 0 ≤ (6*D^2*s^2) by positivity))
  have hIn : Good ⊆ T ⁻¹' S := by
    intro y hy
    have hObs : |a*F y| ≤ s := hy.1.2
    have hClose (i : Fin L) : |(T y).2.val.val i-y.val i| ≤ d := by
      change |y.val i-(F y/F v)*v.val i-y.val i| ≤ d
      rw [show y.val i-(F y/F v)*v.val i-y.val i = -((F y/F v)*v.val i) by ring,abs_neg]
      have he : a*F y/(a*F v) = F y/F v := by field_simp [ha.ne',hV.ne']
      rw [← he]
      exact linearFunctionalShift_abs_coord_le F v hV ha hs hPoint hObs i
    refine ⟨hObs,⟨?_,?_⟩⟩
    · intro i
      calc
        _ ≤ |(T y).2.val.val i-y.val i|+|y.val i| := by
          linarith only [abs_sub_abs_le_abs_sub ((T y).2.val.val i) (y.val i)]
        _ ≤ (1+D)*r := (add_le_add ((hClose i).trans hdR) (hy.1.1 i)).trans_eq (by ring)
    · exact (hWeighted hClose).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hy.2 (by norm_num)) le_rfl).trans_eq (by ring))
  have hSpos : μ S ≠ 0 := by
    rw [show μ S = P (T ⁻¹' S) from Measure.map_apply hT hS]
    exact ne_of_gt ((pos_iff_ne_zero.mpr hGood).trans_le (measure_mono hIn))
  have hOut : μ.real Sᶜ ≤ P.real Goodᶜ := by
    change (P.map T).real Sᶜ ≤ _
    rw [map_measureReal_apply hT hS.compl,preimage_compl]
    exact measureReal_mono (compl_subset_compl.mpr hIn)
  have hErr (p : ℝ × ↥F.ker) (hp : p ∈ S) :
      |ringGibbsLogRatio q W H (T.symm p)-ringGibbsLogRatio q W H p.2.val| ≤ ε := by
    let t := p.1/(a*F v)
    have ht : |t| ≤ s/(a*F v) := by
      unfold t
      rw [abs_div,abs_of_pos (mul_pos ha hV)]
      exact div_le_div_of_nonneg_right hp.1 (mul_nonneg ha.le hV.le)
    have he (i : Fin L) : (T.symm p).val i-p.2.val.val i = t*v.val i := by
      rw [linearFunctionalSplit_symm_apply]
      change p.2.val.val i+t*v.val i-p.2.val.val i = _
      ring
    have hClose (i : Fin L) : |(T.symm p).val i-p.2.val.val i| ≤ d := by
      rw [he]
      exact linearFunctionalShift_abs_coord_le F v hV ha hs hPoint hp.1 i
    have hCube₁ (i : Fin L) : |p.2.val.val i| ≤ 1 := (hp.2.1 i).trans (by
      nlinarith only [hSmall,mul_nonneg hr hD])
    have hCube₂ (i : Fin L) : |(T.symm p).val i| ≤ 1 := by
      have h := abs_sub_abs_le_abs_sub ((T.symm p).val i) (p.2.val.val i)
      linarith only [h,(hClose i).trans hdR,hp.2.1 i,hSmall]
    have hSum := (hWeighted hClose).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hp.2.2 (by norm_num)) le_rfl).trans_eq
        (by ring : 2*((2*R+6*D^2*s^2)*(K*F v))+(6*D^2*s^2)*(K*F v) =
          (4*R+18*D^2*s^2)*(K*F v)))
    have hSum' : W*(ringWeightedNeighborSquare v.val p.2.val.val+
        ringWeightedNeighborSquare v.val (T.symm p).val) ≤ (6*R+24*D^2*s^2)*(K*F v) := by
      rw [mul_add]
      exact (add_le_add hp.2.2 hSum).trans_eq (by ring)
    have hχ : |t| *(K*F v) ≤ K*s/a :=
      (mul_le_mul_of_nonneg_right ht (mul_nonneg hK hV.le)).trans_eq (by field_simp [ha.ne',hV.ne'])
    have hE := hCmp q W M hq (by linarith only [hBulk,hδ]) hW.le H hLip p.2.val (T.symm p) hCube₁ hCube₂
    simp_rw [he,abs_mul] at hE
    have hRewrite : (∑ i, |t| *|v.val i| *(ringNeighborSquare p.2.val.val i+
        ringNeighborSquare (T.symm p).val i)) = |t| *(ringWeightedNeighborSquare v.val p.2.val.val+
          ringWeightedNeighborSquare v.val (T.symm p).val) := by
      unfold ringWeightedNeighborSquare
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hRewrite,← Finset.mul_sum] at hE
    have hTerm₁ := mul_le_mul_of_nonneg_left hSum' (mul_nonneg hC.le (abs_nonneg t))
    have hTerm₂ := mul_le_mul_of_nonneg_left hVnorm (mul_nonneg hM (abs_nonneg t))
    have hTerm₃ := mul_le_mul_of_nonneg_left hχ
      (show 0 ≤ C*(6*R+24*D^2*s^2)+M by positivity)
    dsimp [ε]
    nlinarith only [hE,hTerm₁,hTerm₂,hTerm₃]
  obtain ⟨Q,hQ⟩ := exists_tvDist_pinnedRingGibbsLinearFunctionalProduct_le_of_rectangle
    hq hδ hδ' hBulk hW hGap (show 0 ≤ ε by unfold ε; positivity)
    k F v hV hv H hH hLip hFin A B hA hB hSpos hApos hErr
  exact ⟨Q,hQ.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hOut le_rfl) (by norm_num)))⟩

end NHBandPoisson
