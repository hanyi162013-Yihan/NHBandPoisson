module

public import NHBandPoisson.GinibreSchurFrameGaugeCost
public import NHBandPoisson.GinibreFrameClosedCoordinates
public import NHBandPoisson.GinibrePositiveFrameSmoothAction
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The scalar-source estimate applies to the closed Cholesky frame
used in the positive saddle calculation, with size measured in its
actual increment coordinates. -/

@[expose] public noncomputable section

open Matrix Set Filter
open scoped Matrix.Norms.L2Operator BigOperators Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem norm_frameUnit_inverse_sub_one_le (U : Mˣ) (hU : ‖(U:M)-1‖ ≤ 1/2) :
    ‖(U⁻¹:Mˣ).val-1‖ ≤ 2*‖(U:M)-1‖ := by
  let A : M := U
  have hU' : ‖(1:M)-A‖ ≤ 1/2 := by rwa [norm_sub_rev]
  have hInv := norm_ginibreNeumannInverse_le (1-A) (by norm_num) hU'
  rw [sub_sub_cancel] at hInv
  have hInv₂ : ‖A⁻¹‖ ≤ 2 := hInv.trans_eq (by norm_num)
  have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (by simp)
  rw [Matrix.coe_units_inv,← hOne,Matrix.inv_sub_inv (iff_of_true U.isUnit isUnit_one),hOne,
    Matrix.mul_one]
  exact (norm_mul_le A⁻¹ (1-A)).trans (by
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hInv₂ (norm_nonneg _))

theorem exists_ginibreFrameTriangular_norm_bounds :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ C*δ ≤ 1/20 ∧
      ∀ x : X, ‖x‖ ≤ δ →
        ‖ginibreFrameTriangular x-1‖ ≤ C*‖x‖ ∧
        ‖((ginibreFrameTriangularUnit x)⁻¹ : Mˣ).val-1‖ ≤ C*‖x‖ := by
  obtain ⟨K,s,hs,hLip⟩ := ((contDiff_ginibreFrameTriangular (k:=k) 1).contDiffAt
    (x:=(0:X))).exists_lipschitzOnWith
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hs
  let C : ℝ := 2*((K:ℝ)+1)
  have hC : 0 < C := by positivity
  let δ : ℝ := min (r/2) ((1/20)/C)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hCδ : C*δ ≤ 1/20 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨C,δ,hC,hδ,hCδ,?_⟩
  intro x hx
  have hx' : x ∈ s := hBall (Metric.mem_ball.mpr (by
    rw [dist_zero_right]
    exact hx.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hr]))))
  have hBase : ‖ginibreFrameTriangular x-1‖ ≤ (K:ℝ)*‖x‖ := by
    have h := hLip.dist_le_mul x hx' 0 (mem_of_mem_nhds hs)
    rwa [dist_eq_norm,dist_zero_right,ginibreFrameTriangular_zero] at h
  have hTwo : 2*(K:ℝ) ≤ C := by dsimp [C]; linarith
  have hSize : C*‖x‖ ≤ 1/20 := (mul_le_mul_of_nonneg_left hx hC.le).trans hCδ
  have hOut : ‖ginibreFrameTriangular x-1‖ ≤ C*‖x‖ := hBase.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hTwo,K.coe_nonneg]) (norm_nonneg _))
  refine ⟨hOut,?_⟩
  have hI := norm_frameUnit_inverse_sub_one_le (ginibreFrameTriangularUnit x)
    (by rw [ginibreFrameTriangularUnit_val]; exact hOut.trans (hSize.trans (by norm_num)))
  exact hI.trans (by
    rw [ginibreFrameTriangularUnit_val]
    calc
      _ ≤ 2*((K:ℝ)*‖x‖) := mul_le_mul_of_nonneg_left hBase (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hTwo (norm_nonneg _))

theorem exists_abs_ginibreSchurFrameCost_scalar_error_le_on_closed_chart :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (n : ℕ) (x : Fin n → X) (T : M) (a : ℂ),
      (∀ i, ‖ginibreFrameCloseCoordinates x i‖ ≤ δ) →
      let e := finRotate (n+1)
      let H := ginibreFrameUnitPath n 1 x
      let F := frameMassGram ∘ H
      let A := frameMassThreePointAverage e F
      let E := ginibreSchurFrameCost F A T
      |ginibreSchurFrameCost F A (a • (1:M)+T)-
        (‖a‖^2*ginibreSchurFrameCost F A 1+2*((n+1:ℕ)*a*star T.trace).re+E)| ≤
        C*‖a‖*Real.sqrt (E/(1/2)) *
          Real.sqrt (∑ i, ‖ginibreFrameCloseCoordinates x i‖^4) := by
  obtain ⟨C,δ,hC,hδ,hδC,hNorm⟩ := exists_ginibreFrameTriangular_norm_bounds (k:=k)
  refine ⟨6*(16*(k+1:ℝ))^2*C^2,δ,by positivity,hδ,?_⟩
  intro n x T a hx e H F A E
  let ε (i : Fin (n+1)) := C*‖ginibreFrameCloseCoordinates x i‖
  have hε (i : Fin (n+1)) : 0 ≤ ε i := by dsimp [ε]; positivity
  have hSmall (i : Fin (n+1)) : ε i ≤ 1/20 := (mul_le_mul_of_nonneg_left (hx i) hC.le).trans hδC
  have hE (i : Fin (n+1)) : frameMassIncrement e H i =
      ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i) := by
    apply Units.ext
    rw [ginibreFrameTriangularUnit_val]
    exact ginibreFrameCloseCoordinates_increment x i
  have h₁ (i : Fin (n+1)) : ‖(frameMassIncrement e H i:M)-1‖ ≤ ε i := by
    rw [hE,ginibreFrameTriangularUnit_val]
    exact (hNorm _ (hx i)).1
  have h₂ (i : Fin (n+1)) : ‖((frameMassIncrement e H i)⁻¹:Mˣ).val-1‖ ≤ ε i := by
    rw [hE]
    exact (hNorm _ (hx i)).2
  have h := abs_ginibreSchurFrameCost_scalar_error_le_of_small_increments e H ε T a hε hSmall h₁ h₂
  dsimp only at h
  have hFourth : Real.sqrt (∑ i, (ε i)^4) =
      C^2*Real.sqrt (∑ i, ‖ginibreFrameCloseCoordinates x i‖^4) := by
    simp_rw [ε,mul_pow]
    rw [← Finset.mul_sum,Real.sqrt_mul (by positivity),show C^4=(C^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg C)]
  rw [hFourth,Fintype.card_fin,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  simp only [Nat.cast_succ] at h
  simp only [Nat.cast_add,Nat.cast_one]
  refine h.trans_eq ?_
  dsimp [E,F,A]
  ring

end NHBandPoisson
