module

public import NHBandPoisson.CrossoverPositiveDefectRelativeMass
public import NHBandPoisson.CrossoverPositiveFrameWidthTilt

/-! A fixed decrease in width absorbs fixed exponential powers of the
positive defect site costs. The comparison preserves tangent units. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem sum_crossoverPositiveDefectSiteCost_le_pair_action
    {k : ℕ} {J : Type*} [Fintype J] (e : Equiv.Perm J)
    (x : J → HermitianMatrixCoordinates (k+1)) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hBulk : q ≤ 1-δ) :
    (δ/2)*(∑ i, crossoverPositiveDefectSiteCost (x i)) ≤
      ∑ i, crossoverPositivePairAction q (x i) (x (e.symm i)) := by
  have h := Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) => crossoverPositivePairAction_lower_siteGaps (x i) (x (e.symm i)) hq hδ hBulk)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp e.symm (fun i => frameMassPairJensenGap (crossoverFrameLeftGram (x i)))] at h
  exact (le_of_eq (by unfold crossoverPositiveDefectSiteCost; ring)).trans h

theorem crossoverPositiveClosedHaarWeight_mul_siteCost_le_shift
    {k n : ℕ} (y : Fin n → HermitianMatrixCoordinates (k+1))
    (D : Finset (Fin (n+1))) {q δ W p C : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hBulk : q ≤ 1-δ)
    (hC : 0 ≤ C) (hp : C ≤ p*(δ/2)) (hp₀ : 0 ≤ p) :
    ENNReal.ofReal (Real.exp (C*∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i))) *
      crossoverPositiveClosedHaarWeight (W+p) q y ≤ crossoverPositiveClosedHaarWeight W q y := by
  let x := ginibreFrameCloseCoordinates y
  let e := finRotate (n+1)
  have hSum : (∑ i ∈ D, crossoverPositiveDefectSiteCost (x i)) ≤ ∑ i, crossoverPositiveDefectSiteCost (x i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun i _ _ => crossoverPositiveDefectSiteCost_nonneg (x i))
  have hGap := sum_crossoverPositiveDefectSiteCost_le_pair_action e x hq hδ hBulk
  have hBound : C*(∑ i ∈ D, crossoverPositiveDefectSiteCost (x i)) ≤
      p*(∑ i, crossoverPositivePairAction q (x i) (x (e.symm i))) := by
    have hNonneg : 0 ≤ ∑ i, crossoverPositiveDefectSiteCost (x i) :=
      Finset.sum_nonneg (fun i _ => crossoverPositiveDefectSiteCost_nonneg (x i))
    refine (mul_le_mul_of_nonneg_left hSum hC).trans ?_
    exact (mul_le_mul_of_nonneg_right hp hNonneg).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGap hp₀)
  unfold crossoverPositiveClosedHaarWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  dsimp only [x,e] at hBound
  linarith only [hBound]

theorem ginibreFrameTangentFreePartition_le_add_width (k l W p : ℕ)
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) :
    ginibreFrameTangentFreePartition k l q W ≤
      ENNReal.ofReal (Real.exp ((p:ℝ)*((k:ℝ)^2/2*((l:ℝ)/W)))) *
        ginibreFrameTangentFreePartition k l q ((W+p:ℕ):ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
      let C := (k:ℝ)^2/2*((l:ℝ)/W)
      have hp : 0 < W+p := hW.trans_le (Nat.le_add_right _ _)
      have hRatio : (l:ℝ)/((W+p:ℕ):ℝ) ≤ (l:ℝ)/W :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hW)
          (Nat.cast_le.mpr (Nat.le_add_right _ _))
      have hStep := ginibreFrameTangentFreePartition_le_succ_width k l (W+p) hq hδ hδ' hBulk hp
      have hStep' : ginibreFrameTangentFreePartition k l q ((W+p:ℕ):ℝ) ≤
          ENNReal.ofReal (Real.exp C)*ginibreFrameTangentFreePartition k l q ((W+(p+1):ℕ):ℝ) :=
        hStep.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hRatio (by positivity)))) le_rfl)
      refine ih.trans ((mul_le_mul' le_rfl hStep').trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Nat.cast_succ]
      congr 3
      ring

end NHBandPoisson
