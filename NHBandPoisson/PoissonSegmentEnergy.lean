module

public import NHBandPoisson.PoissonSegmentEnvelope

/-! The linear part and the summable error of the energy derivative
on any translated interval. The same estimate works when r = j. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeEnergyBase (δ : ℝ) :=
  16 + pathEnergyBoundaryCost (1 + Real.log 20) (Real.log 20) (probeLayerDecay δ)

def probeEnergyCube (δ : ℝ) :=
  32 * pathTaylorConstant (1 + Real.log 20) * (24002/δ)^3

theorem probeEnergyBase_nonneg {δ : ℝ} (hδ : 0<δ) : 0 ≤ probeEnergyBase δ := by
  have hl : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  exact add_nonneg (by norm_num) (pathEnergyBoundaryCost_nonneg (by positivity) hl
    (probeLayerDecay_bounds hδ).2)

theorem probeEnergyCube_nonneg {δ : ℝ} (hδ : 0<δ) : 0 ≤ probeEnergyCube δ :=
  mul_nonneg (mul_nonneg (by norm_num) (pathTaylorConstant_nonneg _)) (by positivity)

theorem probeSegment_energy (r j : Fin (n+1)) {δ q g : ℝ}
    (hδ : 0<δ) (hq : q ∈ Icc 0 1) (hg : 0≤g) (hg' : g≤1)
    (Y : Fin n → ℝ)
    (hy : ∀ {d : ℕ} (hd : d = openBlockDistance r j) (i : Fin d),
      |Y (probeSegment r j hd i)| ≤ g + Real.log 20 * probeLayerDecay δ ^ pathBondDepth i) :
    |(∑ i,probeRatioDirection r j i * openPathEdgeScore (fun _ ↦ q) Y i) -
        (2*(1-q)/3) * probeLogRatio r j Y| ≤
      probeEnergyBase δ + 32*pathTaylorConstant (1+Real.log 20) * (openBlockDistance r j:ℝ)*g^3 := by
  have hL : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have ht := probeLayerDecay_bounds hδ
  have hsign : |probeSegmentSign r j| = 1 := by unfold probeSegmentSign; split <;> norm_num
  rw [← probeRatioDirection_sum]
  cases hd : openBlockDistance r j with
  | zero =>
    rw [probeSegment_sum r j hd.symm,probeSegment_sum r j hd.symm]
    simpa using probeEnergyBase_nonneg hδ
  | succ m =>
    let v := Y ∘ probeSegment r j hd.symm
    let D := 1+Real.log 20
    let α := 2*(1-q)/3
    have hv (i : Fin (m+1)) : |v i| ≤ g + Real.log 20 * probeLayerDecay δ ^ pathBondDepth i :=
      hy hd.symm i
    have hD (i) : |v i| ≤ D :=
      (abs_le_of_pathBoundaryEnvelope v hL ht.1 ht.2.le hv i).trans (add_le_add hg' le_rfl)
    have hE := abs_sum_openPathEdgeScore_sub_linear_le (fun _ ↦ q) q D v (fun _ ↦ hq.1)
      (fun _ ↦ hq.2) hq.1 hq.2 (fun _ _ ↦ rfl) hD
    have hc := sum_cube_abs_le_pathBoundary hg hL ht.1 ht.2 v hv
    have hP := probeSegment_score_error r j hd.symm hq Y
    rw [probeSegment_sum r j hd.symm,probeSegment_sum r j hd.symm,
      mul_left_comm (2*(1-q)/3),← mul_sub,abs_mul,hsign,one_mul]
    let S := ∑ i,openPathEdgeScore (fun _ ↦ q) Y (probeSegment r j hd.symm i)
    let T := ∑ i,openPathEdgeScore (fun _ ↦ q) v i
    change |S - α * ∑ i,v i| ≤ _
    rw [show S - α * ∑ i,v i = (S-T) + (T - α * ∑ i,v i) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hP hE).trans ?_)
    have hC := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 8 * pathTaylorConstant D from mul_nonneg (by norm_num) (pathTaylorConstant_nonneg D))
    unfold probeEnergyBase pathEnergyBoundaryCost
    unfold D at *
    linarith only [hC]

end NHBandPoisson

