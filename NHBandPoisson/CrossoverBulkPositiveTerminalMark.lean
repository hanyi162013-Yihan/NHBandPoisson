module

public import NHBandPoisson.CrossoverPositivePhysicalFrameMarkedBound

/-! The positive determinant factor can use the same terminal collar as
the translated Haar action. Its terminal cost is charged to the local
action reserve even on a sector with no positive defects. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => Fin (k+1) × Fin (k+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 4700000 in
theorem exists_crossoverBulkPositiveRetainedFactor_mul_jacobian_le (k : ℕ)
    {K C H₀ H : ℝ} (hK : 0≤K) (hC : 0≤C) (hH₀ : 1≤H₀) (hH : 0<H) :
    let p := Fintype.card (P[k] ⊕ P[k])
    ∃ J₀ P₀ C₀ s : ℝ, 0<J₀ ∧ 0<P₀ ∧ 0≤C₀ ∧ 0≤s ∧
      ∀ {l : ℕ} {W : ℝ}, 1≤W → (l+1:ℝ)≤H*W →
      ∀ (x : X[k,l]) (D : Finset J[l]) (τ : ℝ),
      let T := insert (Fin.last l) D
      let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
      ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        crossoverSpatialPositiveRetainedFactor x T τ K C H₀) ≤
        ENNReal.ofReal (J₀*(P₀*W^(6*p))^T.card) *
          ENNReal.ofReal (Real.exp (C₀*∑ i∈T,
            crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i))) *
          crossoverPositiveRetainedTransferMark T.card τ K s C y := by
  let a := 4*(k+1)*(k+1)
  let s : ℝ := a
  let b := K+7*C+s/2+2*s*Real.log (k+1:ℝ)
  let C₀ := (C+s/2)/schurScalarCoercivityConstant
  let p := Fintype.card (P[k] ⊕ P[k])
  let J₁ := ((k+1).factorial:ℝ)^(k+1)*(k+1:ℝ)^a
  let J₀ := J₁*Real.exp (K+C)
  let P₀ := Real.exp b*(H₀*H)^(6*p)
  have hs : 0≤s := by unfold s; positivity
  have hC₀ : 0≤C₀ := div_nonneg (by positivity) schurScalarCoercivityConstant_pos.le
  have hJ₁ : 0<J₁ := by unfold J₁; positivity [Nat.factorial_pos (k+1)]
  have hJ₀ : 0<J₀ := by unfold J₀; positivity
  have hP₀ : 0<P₀ := by unfold P₀; positivity [zero_lt_one.trans_le hH₀]
  dsimp only
  refine ⟨J₀,P₀,C₀,s,hJ₀,hP₀,hC₀,hs,?_⟩
  intro l W hW hAspect x D τ
  let T := insert (Fin.last l) D
  let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
  let f := crossoverOpenFrameDisjointTransferLog (T.card+1) y
  let j := crossoverOpenFrameGreedyIntervalCount τ y
  let d := ginibreFrameFieldEnergy y
  let v := H₀*(l+1:ℝ)
  let c (i : J[l]) := crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)
  have hv : 1≤v := one_le_mul_of_one_le_of_one_le hH₀
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hv₁ : v≤H₀*H*W := by
    unfold v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hAspect (zero_le_one.trans hH₀)
  have hCost : crossoverSpatialPositiveDeletedCost x T =
      (T.card:ℝ)+(∑ i∈T,c i)/schurScalarCoercivityConstant := by
    unfold crossoverSpatialPositiveDeletedCost
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_div]
  have hJac := norm_pow_ginibreFramePhysicalJacobian_le_defect_exp x T
  change ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ ≤ J₁*Real.exp
    (s*(2*T.card*Real.log (k+1:ℝ)+crossoverSpatialPositiveDeletedCost x T/2+f)) at hJac
  let M := K*j+s*f+C*d
  have hExp :
      s*(2*T.card*Real.log (k+1:ℝ)+crossoverSpatialPositiveDeletedCost x T/2+f)+
        (K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+d+crossoverSpatialPositiveDeletedCost x T)) =
      K+C+b*T.card+C₀*(∑ i∈T,c i)+M := by
    rw [hCost]
    unfold M b C₀
    ring
  have hPow : v^(p*(6*T.card))≤((H₀*H)^(6*p)*W^(6*p))^T.card := by
    rw [← mul_pow,← pow_mul,show 6*p*T.card=p*(6*T.card) by ring]
    exact pow_le_pow_left₀ (zero_le_one.trans hv) hv₁ _
  change ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      (Real.exp (K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+d+crossoverSpatialPositiveDeletedCost x T))*
        v^(p*(6*T.card)))) ≤ _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJac (by positivity))).trans ?_
  rw [mul_assoc J₁,← mul_assoc (Real.exp _),← Real.exp_add,hExp,← mul_assoc J₁]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPow (by positivity))).trans_eq ?_
  change _ = ENNReal.ofReal (J₀*(P₀*W^(6*p))^T.card) *
    ENNReal.ofReal (Real.exp (C₀*(∑ i∈T,c i)))*ENNReal.ofReal (Real.exp M)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.exp_add,Real.exp_add,Real.exp_add,mul_comm b (T.card:ℝ),Real.exp_nat_mul]
  unfold J₀ P₀
  rw [mul_assoc (Real.exp b),mul_pow]
  ring

end NHBandPoisson
