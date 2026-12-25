module

public import NHBandPoisson.PoissonRatioSegment

/-! Restriction to a segment only changes the two endpoint scores.
The total error is bounded by sixteen even when the endpoints agree. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

variable {m : ℕ}

theorem probeSegment_score_interior (r j : Fin (n+1)) (hd : m+1 = openBlockDistance r j)
    (i : Fin (m+1)) (hi : i ≠ 0) (hi' : i ≠ Fin.last m) (q : ℝ) (y : Fin n → ℝ) :
    openPathEdgeScore (fun _ ↦ q) y (probeSegment r j hd i) =
      openPathEdgeScore (fun _ ↦ q) (y ∘ probeSegment r j hd) i := by
  simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last] at hi hi'
  have h0 : 0 < i.val := by omega
  have h1 : i.val+1 < m+1 := by omega
  have hL : 0 < (probeSegment r j hd i).val := by simp only [probeSegment]; omega
  have hR : (probeSegment r j hd i).val+1 < n := by
    simp only [probeSegment]
    unfold openBlockDistance at hd
    omega
  have hl : openPathLeftNeighborRatio y (probeSegment r j hd i) =
      openPathLeftNeighborRatio (y ∘ probeSegment r j hd) i := by
    simp only [openPathLeftNeighborRatio,h0,hL,dite_eq_left,Function.comp_apply]
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply congrArg y
    apply Fin.ext
    simp only [probeSegment]
    omega
  have hr : openPathRightNeighborRatio y (probeSegment r j hd i) =
      openPathRightNeighborRatio (y ∘ probeSegment r j hd) i := by
    simp only [openPathRightNeighborRatio,h1,hR,dite_eq_left,Function.comp_apply]
    apply congrArg Real.exp
    apply congrArg y
    apply Fin.ext
    simp only [probeSegment]
    omega
  rw [openPathEdgeScore,openPathEdgeScore,hl,hr]
  rfl

private theorem probeEdge_abs (i : Fin n) {q : ℝ} (hq : q ∈ Icc 0 1) (y : Fin n → ℝ) :
    |openPathEdgeScore (fun _ ↦ q) y i| ≤ 4 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact abs_growingDensity_openPathEdgeScore_le (fun _ ↦ hq) i y

theorem probeSegment_score_error (r j : Fin (n+1)) (hd : m+1 = openBlockDistance r j)
    {q : ℝ} (hq : q ∈ Icc 0 1) (y : Fin n → ℝ) :
    |(∑ i,openPathEdgeScore (fun _ ↦ q) y (probeSegment r j hd i)) -
      ∑ i,openPathEdgeScore (fun _ ↦ q) (y ∘ probeSegment r j hd) i| ≤ 16 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let e (i : Fin (m+1)) := (if i=0 then (8:ℝ) else 0) + if i=Fin.last m then 8 else 0
  have he : (∑ i,e i) = 16 := by
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    norm_num
  refine le_trans ?_ he.le
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ≠ 0 ∧ i ≠ Fin.last m
  · rw [probeSegment_score_interior r j hd i hi.1 hi.2,sub_self,abs_zero]
    unfold e
    split_ifs <;> norm_num
  refine (abs_sub _ _).trans ((add_le_add (probeEdge_abs _ hq _) (probeEdge_abs _ hq _)).trans ?_)
  unfold e
  split_ifs <;> first | norm_num; done | tauto

end NHBandPoisson

