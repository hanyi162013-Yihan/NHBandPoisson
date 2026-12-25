module

public import NHBandPoisson.CrossoverShearWeightMesh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Left-endpoint averages on the crossover mesh converge to the
integral of a continuous weight. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace NHBandPoisson

set_option maxHeartbeats 8700000 in
theorem tendsto_crossoverGrid_leftAverage_integral (f : C(unitInterval,ℝ)) :
    Tendsto (fun m : ℕ ↦ (∑ j : Fin (m+1),f (crossoverGridEndpoint m j.castSucc))/(m+1:ℝ)) atTop
      (𝓝 (∫ x : ℝ in (0:ℝ)..1,f (projIcc 0 1 zero_le_one x))) := by
  let p : ℝ→unitInterval := projIcc 0 1 zero_le_one
  let F : ℝ→ℝ := f ∘ p
  have hF : Continuous F := f.continuous.comp continuous_projIcc
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨M,fun m hm ↦ ?_⟩
  let d := (m+1:ℝ)
  let u (j : ℕ) := (j:ℝ)/d
  let A (j : ℕ) := (1/d)*F (u j)
  let B (j : ℕ) := ∫ x in u j..u (j+1),F x
  have hd : 0<d := by unfold d; positivity
  have hStart : u 0=0 := by simp [u]
  have hEnd : u (m+1)=1 := by simp [u,d,hd.ne']
  have hSwap (j : ℕ) : u (j+1)-u j=1/d := by
    simp only [u,Nat.cast_succ]
    rw [← sub_div]
    ring
  have hu (j : ℕ) : u j≤u (j+1) := sub_nonneg.mp (by rw [hSwap]; positivity)
  have hI (j : ℕ) : IntervalIntegrable F volume (u j) (u (j+1)) := hF.intervalIntegrable _ _
  have hA (j : Fin (m+1)) : F (u j)=f (crossoverGridEndpoint m j.castSucc) := by
    have h : u j∈Icc (0:ℝ) 1 := (crossoverGridEndpoint m j.castSucc).2
    change f (projIcc 0 1 zero_le_one (u j))=_
    rw [projIcc_of_mem zero_le_one h]
    rfl
  have hSumA : (∑ j : Fin (m+1),f (crossoverGridEndpoint m j.castSucc))/d =
      ∑ j ∈ Finset.range (m+1),A j := by
    rw [← Fin.sum_univ_eq_sum_range A,div_eq_inv_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [A,one_div,hA]
  have hSumB : (∫ x : ℝ in (0:ℝ)..1,F x)=∑ j ∈ Finset.range (m+1),B j := by
    unfold B
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hI j),hStart,hEnd]
  have hError (j : ℕ) (hj : j∈Finset.range (m+1)) : ‖A j-B j‖≤(ε/2)*(1/d) := by
    have hBounds : u j∈Icc (0:ℝ) 1 ∧ u (j+1)∈Icc (0:ℝ) 1 := by
      have hj' : j+1≤m+1 := Finset.mem_range.mp hj
      constructor <;> constructor
      · unfold u
        positivity
      · exact (hu j).trans ((div_le_one hd).mpr (by unfold d; exact_mod_cast hj'))
      · unfold u
        positivity
      · exact (div_le_one hd).mpr (by unfold d; exact_mod_cast hj')
    have hNear (x : ℝ) (hx : x∈Ι (u j) (u (j+1))) : ‖F (u j)-F x‖≤ε/2 := by
      rw [uIoc_of_le (hu j)] at hx
      have hx' : x∈Icc (0:ℝ) 1 := ⟨hBounds.1.1.trans hx.1.le,hx.2.trans hBounds.2.2⟩
      have hDist : dist (p (u j)) (p x)<δ := by
        change dist (projIcc 0 1 zero_le_one (u j)) (projIcc 0 1 zero_le_one x)<δ
        rw [projIcc_of_mem zero_le_one hBounds.1,projIcc_of_mem zero_le_one hx']
        change dist (u j) x<δ
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        exact (sub_le_sub_right hx.2 _).trans_lt ((hSwap j).symm ▸ hM m hm)
      change dist (f (p (u j))) (f (p x))≤ε/2
      exact (hU hDist).le
    have hConst : (∫ _ : ℝ in u j..u (j+1),F (u j))=A j := by
      rw [intervalIntegral.integral_const,hSwap]
      rfl
    rw [← hConst,← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hI j)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hNear
    rwa [abs_of_nonneg (sub_nonneg.mpr (hu j)),hSwap] at h
  change dist ((∑ j : Fin (m+1),f (crossoverGridEndpoint m j.castSucc))/d)
    (∫ x : ℝ in (0:ℝ)..1,F x)<ε
  rw [hSumA,hSumB,dist_eq_norm,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1),‖A j-B j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (m+1),(ε/2)*(1/d) := Finset.sum_le_sum hError
    _ = ε/2 := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
      change d*((ε/2)*(1/d))=ε/2
      field_simp [hd.ne']
    _ < ε := by linarith

end NHBandPoisson
