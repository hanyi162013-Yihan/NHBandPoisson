module

public import NHBandPoisson.CrossoverCompactCyclicWickVariance
public import NHBandPoisson.CrossoverCompactPeriodizedCubic

/-! The explicit periodic AR lag formula reads out the finite-ring
compact Wick covariance in geometric coordinates. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem crossoverScalarFilterLagCovariance_mod (L : ℕ) (w : ℕ→ℝ) (h : ℕ) :
    crossoverScalarFilterLagCovariance L w (h%L)=crossoverScalarFilterLagCovariance L w h := by
  simp only [crossoverScalarFilterLagCovariance,Nat.add_mod_mod]

private theorem crossoverCompactCubicCrossing_mul (c u v w z : ℝ) :
    crossoverCompactCubicCrossing (c*u) (c*v) (c*w) (c*z)=c^3*crossoverCompactCubicCrossing u v w z := by
  unfold crossoverCompactCubicCrossing
  ring

theorem sum_crossoverCompactCyclicWickCrossing_AR (q : ℝ) (n : ℕ) (hn : 0<n)
    (hr : |crossoverScalarARParameter q|<1) :
    let r := crossoverScalarARParameter q
    let w := crossoverScalarARWeight q (n+1)
    let v := crossoverScalarFilterVariance (n+1) w/(1+r^(n+1))
    (∑ h : Fin (n+1),crossoverCompactCyclicWickCrossing w h)=
      v^3*crossoverCompactPeriodizedCubicCrossing r n := by
  intro r w v
  let x := crossoverCompactPeriodizedAR r (n+1)
  let C (j : ℕ) := crossoverScalarFilterLagCovariance (n+1) w j
  have hC (j : ℕ) (hj : j≤n+1) : C j=v*x j := by
    unfold C
    rw [crossoverScalarFilterLagCovariance_AR_eq_variance q n j hj hr]
    change crossoverScalarFilterVariance (n+1) w*(x j/(1+r^(n+1)))=v*x j
    unfold v
    ring
  have hOne : (1:Fin (n+1)).val=1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+1)]
  have hMod (h : ℕ) : C (h%(n+1))=C h := crossoverScalarFilterLagCovariance_mod _ _ _
  have h₀ : crossoverCompactCyclicWickCrossing w (0:Fin (n+1))=
      v^3*crossoverCompactCubicCrossing (x 0) (x 1) (x 1) (x 0) := by
    change crossoverCompactCubicCrossing (C (0:Fin (n+1)).val)
      (C ((0:Fin (n+1))+1).val) (C ((0:Fin (n+1))-1).val) (C (0:Fin (n+1)).val)=_
    simp only [Fin.val_zero,zero_add,zero_sub,Fin.coe_neg_one,hOne]
    rw [hC 0 (by omega),hC 1 (by omega),hC n (by omega)]
    have h : x n=x 1 := by
      dsimp only [x,crossoverCompactPeriodizedAR]
      rw [show n+1-n=1 by omega,show n+1-1=n by omega]
      ring
    rw [h,crossoverCompactCubicCrossing_mul]
  have hF (j : Fin n) : crossoverCompactCyclicWickCrossing w j.succ=
      v^3*crossoverCompactCubicCrossing (x (j.val+1)) (x (j.val+2)) (x j.val) (x (j.val+1)) := by
    change crossoverCompactCubicCrossing (C j.succ.val) (C (j.succ+1).val)
      (C (j.succ-1).val) (C j.succ.val)=_
    rw [Fin.val_add,Fin.val_sub_one_of_ne_zero j.succ_ne_zero,hOne,Fin.val_succ,
      show j.val+1+1=j.val+2 by omega,hMod,Nat.add_sub_cancel]
    have hj := j.isLt
    rw [hC (j.val+1) (by omega),hC (j.val+2) (by omega),hC j.val (by omega),
      crossoverCompactCubicCrossing_mul]
  rw [Fin.sum_univ_succ,h₀]
  simp_rw [hF,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun h ↦ crossoverCompactCubicCrossing
    (x (h+1)) (x (h+2)) (x h) (x (h+1))) n]
  simp only [crossoverCompactPeriodizedCubicCrossing]
  change v^3*crossoverCompactCubicCrossing (x 0) (x 1) (x 1) (x 0)+
    v^3*(∑ h∈Finset.range n,crossoverCompactCubicCrossing (x (h+1)) (x (h+2)) (x h) (x (h+1)))=_
  ring

end NHBandPoisson
