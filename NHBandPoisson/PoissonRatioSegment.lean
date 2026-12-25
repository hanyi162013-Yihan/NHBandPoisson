module

public import NHBandPoisson.PoissonRatioDirectional
public import NHBandPoisson.PathUniformShift
public import NHBandPoisson.GrowingDensityOpenPathIBP

/-! Restrict the oriented bond direction to the interval between
the deleted and observed blocks. Both orientations have the same
quadratic variation. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

variable {d : ℕ}

def probeSegmentSign (r j : Fin (n+1)) : ℝ := if j.val ≤ r.val then 1 else -1

def probeSegment (r j : Fin (n+1)) (hd : d = openBlockDistance r j) (i : Fin d) : Fin n :=
  ⟨min r.val j.val + i.val,by unfold openBlockDistance at hd; omega⟩

theorem probeSegment_depth (r j : Fin (n+1)) (hd : d = openBlockDistance r j)
    (i : Fin d) : pathBondDepth i ≤ growingDensityPinBondDepth r (probeSegment r j hd i) := by
  unfold openBlockDistance at hd
  simp only [growingDensityPinBondDepth,pathBondDepth,probeSegment]
  omega

theorem probeSegment_direction (r j : Fin (n+1)) (hd : d = openBlockDistance r j)
    (i : Fin d) : probeRatioDirection r j (probeSegment r j hd i) = probeSegmentSign r j := by
  unfold openBlockDistance at hd
  simp only [probeRatioDirection,probeSegment,probeSegmentSign]
  by_cases h : j.val ≤ r.val
  · have hr : min r.val j.val + i.val < r.val := by omega
    have hj : ¬ min r.val j.val + i.val < j.val := by omega
    simp only [hr,hj,h,ite_true,ite_false,sub_zero]
  · have hr : ¬ min r.val j.val + i.val < r.val := by omega
    have hj : min r.val j.val + i.val < j.val := by omega
    simp only [hr,hj,h,ite_true,ite_false,zero_sub]

theorem probeSegment_sum (r j : Fin (n+1)) (hd : d = openBlockDistance r j)
    (f : Fin n → ℝ) :
    (∑ i,probeRatioDirection r j i * f i) =
      probeSegmentSign r j * ∑ i,f (probeSegment r j hd i) := by
  let S := Finset.univ.filter (fun i : Fin n ↦ min r.val j.val ≤ i.val ∧ i.val < max r.val j.val)
  have he : (∑ i,f (probeSegment r j hd i)) = ∑ i ∈ S,f i := by
    refine Finset.sum_bij (fun i _ ↦ probeSegment r j hd i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,probeSegment]
      unfold openBlockDistance at hd
      omega
    · intro i _ l _ h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    · intro b hb
      have h := (Finset.mem_filter.mp hb).2
      unfold openBlockDistance at hd
      refine ⟨⟨b.val - min r.val j.val,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      simp only [probeSegment]
      omega
  rw [he,Finset.mul_sum]
  unfold S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold probeRatioDirection probeSegmentSign
  split_ifs <;> first | ring1 | omega

theorem probeRatioDirection_sum (r j : Fin (n+1)) (y : Fin n → ℝ) :
    (∑ i,probeRatioDirection r j i * y i) = probeLogRatio r j y := by
  simp only [probeLogRatio,openPathPrefixLog,probeRatioDirection,sub_mul,ite_mul,
    one_mul,zero_mul,Finset.sum_sub_distrib]

theorem probeRatioDirection_abs (r j : Fin (n+1)) (i : Fin n) :
    |probeRatioDirection r j i| ≤ 1 := by
  unfold probeRatioDirection
  split_ifs <;> norm_num

theorem probeRatioDirection_energy (r j : Fin (n+1)) :
    (∑ i,probeRatioDirection r j i * probeRatioDirection r j i) = (openBlockDistance r j:ℝ) := by
  rw [probeSegment_sum r j rfl]
  simp_rw [probeSegment_direction]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold probeSegmentSign
  split <;> ring

theorem probeLogRatio_shift (r j : Fin (n+1)) (y : Fin n → ℝ) (W q p t : ℝ) :
    probeLogRatio r j (y + t • probeRatioShift r j W q p) =
      probeLogRatio r j y + p * ((openBlockDistance r j:ℝ) / probeRatioScale W q) * t := by
  rw [← probeRatioDirection_sum,← probeRatioDirection_sum]
  simp only [Pi.add_apply,probeRatioShift,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  have he (i : Fin n) : probeRatioDirection r j i * (t * (p / probeRatioScale W q *
      probeRatioDirection r j i)) =
      (p / probeRatioScale W q * t) * (probeRatioDirection r j i * probeRatioDirection r j i) := by ring
  simp_rw [he,← Finset.mul_sum,probeRatioDirection_energy]
  ring

end NHBandPoisson

