module

public import NHBandPoisson.GrowingDensityPinnedBranchTail

/-! A small conditioned missing-direction coordinate gives the physical
boundary-layer bound for all path increments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem growingDensityPinnedBranch_increment_tail_le {W n : ℕ} (hW : 2 ≤ W)
    (r : Fin (n+1)) (transverse : Bool) {δ q u U k : ℝ} (hδ : 0 < δ)
    (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ)) (hu : u ∈ Icc 0 1)
    (huMax : u ≤ U) (hk : 0 ≤ k)
    (hSmall : 20/(W:ℝ)+Real.sqrt (44*k/W)+6*q*U ≤ 1/4) :
    let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r transverse q y)
    let Q := growingDensityPinEnergyCoefficient r q u
    let g := 20/(W:ℝ)+Real.sqrt (44*k/W)
    (∫⁻ y in {y | ∃ i, max ((1000/δ)*(g+6*q*U))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|}, openPathGibbsWeight Q W H y) ≤
        n*ENNReal.ofReal (2*Real.exp (-k))*(∫⁻ y, openPathGibbsWeight Q W H y) := by
  intro H Q g
  have hWp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hSix : 0 ≤ 6*q := mul_nonneg (by norm_num) hq.1
  have hU : g+6*q*u ≤ g+6*q*U := by
    linarith only [mul_le_mul_of_nonneg_left huMax hSix]
  have hQ (i : Fin (n+1)) := growingDensityPinEnergyCoefficient_mem_Icc r i hq hu
  have hh := continuous_log_growingDensityPinnedBranchPrefactor hW r transverse hq.1 hδ hq.2 hWide
  have hLip : ∀ i y a, H y-H (openPathCoordinateShift y i a) ≤ 20*|a| :=
    fun i y a ↦ log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hW r transverse
      hq.1 hδ hq.2 hWide y i a
  refine (lintegral_mono_set ?_).trans (openPathGibbs_anyTail_le
    (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2.trans (by linarith)) hWp volume hh.measurable hLip hk)
  intro y hy
  obtain ⟨i, hi⟩ := hy
  change ∃ j, g < |openPathEdgeScore Q y j|
  by_contra hScore
  have hs (j : Fin n) : |openPathEdgeScore Q y j| ≤ g :=
    le_of_not_gt (fun hj ↦ hScore ⟨j,hj⟩)
  have h := growingDensityPin_ordinary_increment_le r hδ hq hu.1 hg (hU.trans hSmall) y hs i
  exact (not_lt_of_ge (h.trans (max_le_max (mul_le_mul_of_nonneg_left hU (by positivity)) le_rfl))) hi

end NHBandPoisson
