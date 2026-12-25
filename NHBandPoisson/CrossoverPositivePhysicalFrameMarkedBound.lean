module

public import NHBandPoisson.CrossoverPhysicalSpatialFullDefectMass
public import NHBandPoisson.CrossoverPhysicalDefectJacobian
public import NHBandPoisson.CrossoverPositiveDefectClosingSite

/-! The physical Jacobian and positive prefactor on a nonempty
defect sector reduce to the retained transfer mark, fixed powers
of the width, and the failed-site action. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => Fin (k+1) × Fin (k+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem norm_pow_ginibreFramePhysicalJacobian_le_defect_exp {l k : ℕ}
    (x : X[k,l]) (T : Finset J[l]) :
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
    let c := crossoverSpatialPositiveDeletedCost x T
    let H := crossoverOpenFrameDisjointTransferLog (T.card+1) y
    let n := 4*(k+1)*(k+1)
    ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ ≤
      (((k+1).factorial:ℝ)^(k+1)*(k+1:ℝ)^n)*
        Real.exp ((n:ℝ)*(2*T.card*Real.log (k+1:ℝ)+c/2+H)) := by
  intro y c H n
  let z := 2*(T.card:ℝ)*Real.log (k+1:ℝ)+c/2+H
  rw [norm_pow]
  have h := norm_ginibreFramePhysicalJacobian_le_positive_defect_transfer x T
  change ‖ginibreFramePhysicalJacobian x‖ ≤ ((k+1).factorial:ℝ)*
    ((((k+1:ℝ)*Real.exp z)^4)^(k+1)) at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_pow,← Real.exp_nat_mul]
  rw [show 4*((k+1)*(k+1))=n from (Nat.mul_assoc 4 (k+1) (k+1)).symm,
    ← mul_assoc]

set_option maxHeartbeats 4500000 in
theorem exists_crossoverSpatialPositiveRetainedFactor_mul_jacobian_le (k : ℕ)
    {K C H₀ H : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hH₀ : 1 ≤ H₀) (hH : 0 < H) :
    let t := 12*Fintype.card (P[k] ⊕ P[k])
    ∃ K₀ C₀ s : ℝ, 0 < K₀ ∧ 0 ≤ C₀ ∧ 0 ≤ s ∧
    ∀ {j₀ : ℝ}, 0 ≤ j₀ → ∃ C₁ > 0,
    ∀ {l : ℕ} {W : ℝ}, 1 ≤ W → (l+1:ℝ) ≤ H*W →
    ∀ (x : X[k,l]) (D : Finset J[l]), D.Nonempty →
      (Fin.last l ∉ D → crossoverPositiveDefectSiteCost
        (ginibreFrameClosedTangentField x (Fin.last l)) ≤ j₀) →
    ∀ (τ : ℝ),
    let T := insert (Fin.last l) D
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
    ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      crossoverSpatialPositiveRetainedFactor x T τ K C H₀) ≤
        ENNReal.ofReal (C₁*(K₀*W^t)^D.card) *
        ENNReal.ofReal (Real.exp (C₀*∑ i∈D,
          crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i))) *
        crossoverPositiveRetainedTransferMark T.card τ K s C y := by
  let a := 4*(k+1)*(k+1)
  let s : ℝ := a
  let b := K+7*C+s/2+2*s*Real.log (k+1:ℝ)
  let C₀ := (C+s/2)/schurScalarCoercivityConstant
  let p := Fintype.card (P[k] ⊕ P[k])
  let t := 12*p
  let K₀ := Real.exp (2*b)*(H₀*H)^t
  have hs : 0 ≤ s := by unfold s; positivity
  have hb : 0 ≤ b := by
    unfold b
    have hl : 0 ≤ Real.log (k+1:ℝ) := Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg k))
    positivity
  have hC₀ : 0 ≤ C₀ := div_nonneg (by positivity) schurScalarCoercivityConstant_pos.le
  refine ⟨K₀,C₀,s,by unfold K₀; positivity [zero_lt_one.trans_le hH₀],hC₀,hs,?_⟩
  intro j₀ hj₀
  let J₀ := ((k+1).factorial:ℝ)^(k+1)*(k+1:ℝ)^a
  let C₁ := J₀*Real.exp (K+C+C₀*j₀)
  have hJ₀ : 0 < J₀ := by unfold J₀; positivity [Nat.factorial_pos (k+1)]
  refine ⟨C₁,by unfold C₁; positivity,?_⟩
  intro l W hW hL x D hD hLast τ T y
  let c (i : J[l]) := crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)
  let f := crossoverOpenFrameDisjointTransferLog (T.card+1) y
  let j := crossoverOpenFrameGreedyIntervalCount τ y
  let d := ginibreFrameFieldEnergy y
  let v := H₀*(l+1:ℝ)
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hH₀
    (le_add_of_nonneg_left (Nat.cast_nonneg l))
  have hv₁ : v ≤ H₀*H*W := by
    unfold v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (zero_le_one.trans hH₀)
  have hT : T.card ≤ 2*D.card := by
    have hIns : T.card ≤ D.card+1 := Finset.card_insert_le _ _
    have hPos := Finset.card_pos.mpr hD
    omega
  have hsum : (∑ i∈T,c i) ≤ (∑ i∈D,c i)+j₀ := by
    by_cases h : Fin.last l ∈ D
    · simpa only [T,Finset.insert_eq_of_mem h] using le_add_of_nonneg_right hj₀
    · unfold T
      rw [Finset.sum_insert h,add_comm]
      exact add_le_add le_rfl (hLast h)
  have hCost : crossoverSpatialPositiveDeletedCost x T = (T.card:ℝ)+
      (∑ i∈T,c i)/schurScalarCoercivityConstant := by
    unfold crossoverSpatialPositiveDeletedCost
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_div]
  have hJac := norm_pow_ginibreFramePhysicalJacobian_le_defect_exp x T
  change ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ ≤ J₀*Real.exp
    (s*(2*T.card*Real.log (k+1:ℝ)+crossoverSpatialPositiveDeletedCost x T/2+f)) at hJac
  have hExp : s*(2*T.card*Real.log (k+1:ℝ)+crossoverSpatialPositiveDeletedCost x T/2+f)+
      (K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+d+crossoverSpatialPositiveDeletedCost x T)) =
      K+C+b*T.card+C₀*(∑ i∈T,c i)+(K*j+s*f+C*d) := by
    rw [hCost]
    unfold b C₀
    ring
  have hPow : v^(p*(6*T.card)) ≤ ((H₀*H)^t*W^t)^D.card := by
    have hExp : p*(6*T.card) ≤ t*D.card := by
      unfold t
      calc
        _ ≤ p*(6*(2*D.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT)
        _ = _ := by ring
    refine (pow_le_pow_right₀ hv hExp).trans ?_
    rw [← mul_pow,← pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hv) hv₁ _
  have hCard : b*(T.card:ℝ) ≤ (2*b)*D.card := by
    have h := mul_le_mul_of_nonneg_left (show (T.card:ℝ) ≤ 2*D.card by exact_mod_cast hT) hb
    linarith only [h,show b*(2*(D.card:ℝ))=(2*b)*D.card by ring]
  let Mark := K*(j:ℝ)+s*f+C*d
  have hE : K+C+b*T.card+C₀*(∑ i∈T,c i)+Mark ≤
      (K+C+C₀*j₀)+(2*b)*D.card+C₀*(∑ i∈D,c i)+Mark := by
    have h := mul_le_mul_of_nonneg_left hsum hC₀
    linarith only [hCard,h,show C₀*((∑ i∈D,c i)+j₀)=C₀*(∑ i∈D,c i)+C₀*j₀ by ring]
  change ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
    (Real.exp (K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+d+crossoverSpatialPositiveDeletedCost x T))*
      v^(p*(6*T.card)))) ≤ _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJac (by positivity))).trans ?_
  rw [mul_assoc J₀,← mul_assoc (Real.exp _),← Real.exp_add,hExp,← mul_assoc J₀]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hJ₀.le) hPow
    (pow_nonneg (zero_le_one.trans hv) _) (by positivity))).trans_eq ?_
  change _ = ENNReal.ofReal (C₁*(K₀*W^t)^D.card) *
    ENNReal.ofReal (Real.exp (C₀*(∑ i∈D,c i)))*ENNReal.ofReal (Real.exp Mark)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.exp_add,Real.exp_add,Real.exp_add,mul_comm (2*b) (D.card:ℝ),Real.exp_nat_mul]
  unfold C₁ K₀
  rw [mul_assoc (Real.exp (2*b)),mul_pow]
  ring

end NHBandPoisson
