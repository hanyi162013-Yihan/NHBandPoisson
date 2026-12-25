module

public import NHBandPoisson.CrossoverCompactBridgeSchedulePathLaw

/-! Every strictly ordered list of interior times is the list of
cumulative times of a positive schedule with positive remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

theorem exists_crossoverCompactScheduleTime_eq {m : ℕ} (t : Fin (m+1)→unitInterval)
    (hMono : StrictMono t) (h₀ : 0<(t 0:ℝ)) (h₁ : (t (Fin.last m):ℝ)<1) :
    ∃ (s : Fin (m+1)→ℝ) (hs : ∀ i,0<s i) (hsum : (∑ i,s i)<1),
      crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hsum.le=t := by
  let v : ℕ→ℝ := fun n ↦ match n with
    | 0 => 0
    | j+1 => if h : j<m+1 then (t ⟨j,h⟩:ℝ) else 0
  let s (i : Fin (m+1)) := v (i.val+1)-v i.val
  have hv (i : Fin (m+1)) : v (i.val+1)=(t i:ℝ) := by
    simp only [v,dite_eq_left i.isLt]
  have hs (i : Fin (m+1)) : 0<s i := by
    unfold s
    rw [hv]
    refine sub_pos.mpr ?_
    refine Fin.cases (motive:=fun i : Fin (m+1) ↦ v i.val<(t i:ℝ)) ?_ (fun j ↦ ?_) i
    · exact h₀
    · have hj : v j.succ.val=(t j.castSucc:ℝ) := hv j.castSucc
      rw [hj]
      exact hMono (by exact Nat.lt_succ_self _ : j.castSucc<j.succ)
  have hPrefix (i : Fin (m+1)) : (∑ j,if j ≤ i then s j else 0)=(t i:ℝ) := by
    let g (j : ℕ) := v (j+1)-v j
    have hFilter : ((Finset.range (m+1)).filter fun j ↦ j ≤ i.val)=Finset.range (i.val+1) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    calc
      _ = ∑ j ∈ Finset.range (m+1),if j ≤ i.val then g j else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        rfl
      _ = ∑ j ∈ Finset.range (i.val+1),g j := by rw [← Finset.sum_filter,hFilter]
      _ = _ := by
        unfold g
        rw [Finset.sum_range_sub,hv]
        exact sub_zero _
  have hSum : (∑ i,s i)<1 := by
    have hLast := hPrefix (Fin.last m)
    simp only [Fin.le_last,if_true] at hLast
    exact hLast.trans_lt h₁
  refine ⟨s,hs,hSum,?_⟩
  funext i
  exact Subtype.ext (hPrefix i)

end NHBandPoisson
