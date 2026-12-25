module

public import NHBandPoisson.CrossoverSourceCompactTraceWinding
public import NHBandPoisson.CharacteristicFunctionL2Comparison

/-! For uniformly convergent compact paths with small step traces, the
finite winding is eventually the determinant winding of the limit. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

private theorem crossoverSourceCompactDecodedTraceGrid_increment {k l : ℕ}
    (X : V[k,l]) (i : Fin (l+1)) :
    let T (j : Fin (l+2)) := ∑ v : Fin (l+1),
      if v.val < j.val then (ginibreCyclicCoordinateMatrix X v).trace.re else 0
    T i.succ-T i.castSucc=(ginibreCyclicCoordinateMatrix X i).trace.re := by
  intro T
  dsimp only [T]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : j.val≠i.val := fun h ↦ hji (Fin.ext h)
    simp only [Fin.val_succ,Fin.val_castSucc]
    by_cases hlt : j.val < i.val
    · rw [ite_eq_left (by omega : j.val < i.val+1),ite_eq_left hlt,sub_self]
    · rw [ite_eq_right (by omega : ¬j.val < i.val+1),ite_eq_right hlt,sub_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ _)).elim

private theorem crossoverSourceCompactDecodedTraceAngle_eq_lattice {k l : ℕ} (X : V[k,l]) :
    let T (j : Fin (l+2)) := ∑ i : Fin (l+1),
      if i.val < j.val then (ginibreCyclicCoordinateMatrix X i).trace.re else 0
    crossoverSourceCompactDecodedTraceAngle X=crossoverLatticeInterpolatedPath l T := by
  intro T
  have hZero : T 0=0 := by simp [T]
  have hDiff (i : Fin (l+1)) : T i.succ-T i.castSucc=(ginibreCyclicCoordinateMatrix X i).trace.re :=
    crossoverSourceCompactDecodedTraceGrid_increment X i
  ext t
  change (∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (t:ℝ) i*
      (ginibreCyclicCoordinateMatrix X i).trace.re)=T 0+
        ∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (t:ℝ) i • (T i.succ-T i.castSucc)
  rw [hZero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [hDiff,smul_eq_mul]

theorem dist_crossoverSourceCompactDecodedTraceLoop_cell_le {k l : ℕ} (X : V[k,l])
    (hc : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) (t : unitInterval) :
    let j := crossoverLatticeCell l t
    let s := crossoverGridEndpoint l j.castSucc
    dist ((crossoverSourceCompactDecodedTraceLoop X hc).val t) ((crossoverSourceCompactDecodedTraceLoop X hc).val s)
      ≤ 2*|(ginibreCyclicCoordinateMatrix X j).trace.re| := by
  intro j s
  let T (i : Fin (l+2)) := ∑ v : Fin (l+1),
    if v.val < i.val then (ginibreCyclicCoordinateMatrix X v).trace.re else 0
  have hDiff : T j.succ-T j.castSucc=(ginibreCyclicCoordinateMatrix X j).trace.re :=
    crossoverSourceCompactDecodedTraceGrid_increment X j
  let θ := crossoverSourceCompactDecodedTraceAngle X
  change dist (Complex.exp ((θ t:ℂ)*Complex.I)) (Complex.exp ((θ s:ℂ)*Complex.I))≤_
  rw [dist_eq_norm]
  apply (norm_exp_mul_I_sub_le (θ t) (θ s)).trans
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show θ=crossoverLatticeInterpolatedPath l T from crossoverSourceCompactDecodedTraceAngle_eq_lattice X,
    show s=crossoverGridEndpoint l j.castSucc from rfl,crossoverLatticeInterpolatedPath_at_grid]
  have h := dist_crossoverLatticeInterpolatedPath_left_le l T t
  simpa only [j,Real.dist_eq,hDiff] using h

set_option maxHeartbeats 8400000 in
theorem eventually_crossoverSourceCompactDecodedTraceLoop_winding_eq_of_path_limit {k : ℕ}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (X : ∀ n,V[k,l n]) (hClosed : ∀ n,ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n))=1)
    (p : CrossoverSourceCompactBasedLoop k)
    (hPath : Tendsto (fun n ↦ crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (X n))) atTop (𝓝 p.val))
    (hTrace : ∀ ε>0,∀ᶠ n in atTop,∀ i, |(ginibreCyclicCoordinateMatrix (X n) i).trace.re|≤ε) :
    ∀ᶠ n in atTop,crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop (X n) (hClosed n))=
      crossoverSourceCompactDeterminantWinding p := by
  let P n := crossoverSourceCompactDeterminantPath (crossoverCompactBridgeInterpolatedPath (l n)
    (crossoverCompactDecodedChartIncrements (X n)))
  let F n := crossoverSourceCompactDecodedTraceLoop (X n) (hClosed n)
  let G := crossoverSourceCompactDeterminantLoop p
  have hP : Tendsto P atTop (𝓝 G.val) :=
    ((continuous_crossoverSourceCompactDeterminantPath k).tendsto _).comp hPath
  have hGrid : Tendsto (fun n ↦ ((l n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hl))
  obtain ⟨r,hr,hMod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous G.val.continuous) (1/4) (by norm_num)
  filter_upwards [hTrace (1/8) (by norm_num),hGrid.eventually_lt_const hr,
    (Metric.tendsto_nhds.mp hP) (1/4) (by norm_num)] with n hn hMesh hDet
  apply crossoverSourceCircleLoopWinding_eq_of_dist_lt_one
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by norm_num : 0≤(3/4:ℝ))).mpr ?_ |>.trans_lt (by norm_num)
  intro t
  let j := crossoverLatticeCell (l n) t
  let s := crossoverGridEndpoint (l n) j.castSucc
  have hCell := (crossoverLatticeCell_bounds (l n) t).2
  have hL : 0<(l n:ℝ)+1 := by positivity
  have hs : dist s t≤((l n:ℝ)+1)⁻¹ := by
    have hlo : (j.val:ℝ)/((l n:ℝ)+1)≤(t:ℝ) := (div_le_iff₀ hL).mpr (by linarith only [hCell.1])
    change |(j.val:ℝ)/((l n:ℝ)+1)-(t:ℝ)|≤_
    rw [abs_of_nonpos (sub_nonpos.mpr hlo),neg_sub,← one_div ((l n:ℝ)+1)]
    apply (le_div_iff₀ hL).mpr
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
    linarith only [hCell.2]
  have hA : dist ((F n).val t) ((F n).val s)≤1/4 := by
    refine (dist_crossoverSourceCompactDecodedTraceLoop_cell_le (X n) (hClosed n) t).trans ?_
    exact (mul_le_mul_of_nonneg_left (hn j) (by norm_num : 0≤(2:ℝ))).trans_eq (by norm_num)
  have hSame : (F n).val s=P n s := by
    change Complex.exp ((crossoverSourceCompactDecodedTraceAngle (X n) s:ℂ)*Complex.I)=_
    unfold P crossoverSourceCompactDeterminantPath crossoverSourceCompactPathDecode
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,s]
    rw [crossoverCompactBridgeInterpolatedPath_at_grid,crossoverSourceCompactDecodedTraceAngle_at_grid_det]
    rfl
  have hB : dist ((F n).val s) (G.val s)≤1/4 := by
    rw [hSame,dist_eq_norm]
    exact ((P n-G.val).norm_coe_le_norm s).trans (by simpa only [dist_eq_norm] using hDet.le)
  have hC := (hMod (hs.trans_lt hMesh)).le
  change ‖(F n).val t-G.val t‖≤3/4
  rw [← dist_eq_norm]
  have h := (dist_triangle ((F n).val t) ((F n).val s) (G.val t)).trans
    (add_le_add hA ((dist_triangle ((F n).val s) (G.val s) (G.val t)).trans (add_le_add hB hC)))
  exact h.trans (by norm_num)

end NHBandPoisson
