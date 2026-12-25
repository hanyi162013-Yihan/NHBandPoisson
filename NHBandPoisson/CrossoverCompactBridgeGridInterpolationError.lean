module

public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath
public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.CrossoverGaussianUnitaryBlockGridReadout

/-! Under the compact bridge, the rounded lattice path and the
interpolated path agree asymptotically on a fixed observation grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

theorem ginibreGroupIntervalProduct_single {G : Type*} [Group G] {L : ℕ} (x : Fin L→G) (j : Fin L) :
    ginibreGroupIntervalProduct x j.val (j.val+1)=x j := by
  unfold ginibreGroupIntervalProduct
  rw [dite_eq_left (Nat.succ_le_of_lt j.isLt)]
  have h : j.val+1-j.val=1 := Nat.add_sub_cancel_left _ _
  rw [← ginibreOrderedFinProduct_cast h.symm (ginibreIntervalSlice x _ _ _),
    ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
  congr 1

theorem dist_crossoverCompactBridgeInterpolatedPath_grid_le {k l r : ℕ}
    (v : Fin (r+1)→unitInterval) (x : Fin (l+1)→G[k]) (i : Fin (r+1)) :
    dist (crossoverCompactBridgeInterpolatedPath l x (v i))
      (crossoverCompactUnitaryEmbedding (crossoverCompactFreeHeatGrid v x i))≤
      Real.sqrt (ginibreAngularStepEnergy (x (crossoverLatticeCell l (v i)))) := by
  let t := v i
  let j := crossoverLatticeCell l t
  let z := crossoverCompactBridgeGrid l x
  have hFloor : crossoverBlockGridIndex (l+1) 1 t=⌊(l+1:ℝ)*(t:ℝ)⌋₊ := by
    simp only [crossoverBlockGridIndex,Nat.cast_one,div_one,Nat.cast_add,Nat.cast_one]
  have hRead (p : Fin (l+2)) (hp : p.val=crossoverBlockGridIndex (l+1) 1 t) :
      crossoverCompactUnitaryEmbedding (crossoverCompactFreeHeatGrid v x i)=z p := by
    change crossoverCompactUnitaryEmbedding (ginibreGroupIntervalProduct x 0
      (crossoverBlockGridIndex (l+1) 1 t*1))=
        crossoverCompactUnitaryEmbedding (ginibreGroupIntervalProduct x 0 p.val)
    rw [Nat.mul_one,hp]
  by_cases h : (t:ℝ)<1
  · have hj : j.val=crossoverBlockGridIndex (l+1) 1 t := by
      rw [hFloor]
      change min ⌊(l+1:ℝ)*(t:ℝ)⌋₊ l=_
      apply min_eq_left
      have hh : (⌊(l+1:ℝ)*(t:ℝ)⌋₊:ℝ)<l+1 :=
        (Nat.floor_le (mul_nonneg (by positivity) t.2.1)).trans_lt (by
          simpa only [mul_one] using mul_lt_mul_of_pos_left h (show 0<(l+1:ℝ) by positivity))
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
    rw [hRead j.castSucc hj]
    change dist (crossoverLatticeInterpolatedPath l z t) (z j.castSucc)≤_
    refine (dist_crossoverLatticeInterpolatedPath_left_le l z t).trans_eq ?_
    have hle : j.castSucc≤j.succ := by change j.val≤j.val+1; omega
    rw [dist_crossoverCompactBridgeGrid x hle]
    change ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x j.val (j.val+1))=_
    rw [ginibreGroupIntervalProduct_single]
    rfl
  · have ht : t=1 := Subtype.ext (t.2.2.antisymm (le_of_not_gt h))
    have hp : (Fin.last (l+1)).val=crossoverBlockGridIndex (l+1) 1 t := by
      rw [ht,crossoverBlockGridIndex_one,Nat.div_one,Fin.val_last]
    rw [hRead (Fin.last (l+1)) hp]
    have hEnd : crossoverGridEndpoint l (Fin.last (l+1))=1 := by
      apply Subtype.ext
      change ((l+1:ℕ):ℝ)/(l+1:ℝ)=1
      rw [Nat.cast_succ,div_self (by positivity)]
    change dist (crossoverCompactBridgeInterpolatedPath l x t) (z (Fin.last (l+1)))≤_
    rw [← hEnd] at ht
    rw [ht,crossoverCompactBridgeInterpolatedPath_at_grid,dist_self]
    exact Real.sqrt_nonneg _

theorem tendsto_measure_crossoverCompactBridgeInterpolatedGrid_diff (k : ℕ)
    {r : ℕ} (v : Fin (r+1)→unitInterval) (l : ℕ→ℕ) (t : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) {T : ℝ} (hT : 0<T)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hl : ∀ᶠ n in atTop,1≤l n) {e : ℝ} (he : 0<e) :
    let μ n := ginibreSpectralHeatBridge k (t n) (l n)
    let Y n (x : Fin (l n+1)→G[k]) (i : Fin (r+1)) :=
      crossoverCompactBridgeInterpolatedPath (l n) x (v i)
    let Z n (x : Fin (l n+1)→G[k]) (i : Fin (r+1)) :=
      crossoverCompactUnitaryEmbedding (crossoverCompactFreeHeatGrid v x i)
    Tendsto (fun n ↦ μ n {x | e<dist (Y n x) (Z n x)}) atTop (𝓝 0) := by
  intro μ Y Z
  have hMax : T<2*T := by linarith only [hT]
  have hCrit : ∀ᶠ n in atTop,0<t n ∧ 1≤l n ∧ T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤2*T := by
    filter_upwards [hl,hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime.eventually_lt_const hMax]
      with n h₀ h₁ h₂
    exact ⟨ht n,h₀,h₁.le,h₂.le⟩
  have hExit := tendsto_crossoverCompactBridge_exit_zero k (half_pos hT)
    ((half_lt_self hT).le.trans hMax.le) (sq_pos_of_pos he) l t ht₀ hCrit
  have hSub (n : ℕ) : {x : Fin (l n+1)→G[k] | e<dist (Y n x) (Z n x)} ⊆
      {x | ∃ i,e^2≤ginibreAngularStepEnergy (x i)} := by
    intro x hx
    change e<dist (Y n x) (Z n x) at hx
    change ∃ i,e^2≤ginibreAngularStepEnergy (x i)
    by_contra! h
    apply (not_lt_of_ge ?_) hx
    apply (dist_pi_le_iff he.le).mpr
    intro i
    refine (dist_crossoverCompactBridgeInterpolatedPath_grid_le v x i).trans ?_
    exact ((Real.sqrt_le_sqrt (h (crossoverLatticeCell (l n) (v i))).le).trans_eq (Real.sqrt_sq he.le))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExit
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono (hSub n))

end NHBandPoisson
