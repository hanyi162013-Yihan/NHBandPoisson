module

public import NHBandPoisson.CrossoverCyclicLagTripleLimit
public import NHBandPoisson.CrossoverScalarLagCovariance

/-! A three-fold product of adjacent covariances on the cyclic AR
field is the product of its variance factors and a geometric lag sum. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverAdjacentLagOffset (a b : Fin 2) : Fin 3 :=
  ⟨a.val+1-b.val,by have ha := a.isLt; omega⟩

private theorem crossoverScalarFilterLagCovariance_mod (L : ℕ) (w : ℕ→ℝ) (h : ℕ) :
    crossoverScalarFilterLagCovariance L w (h%L)=crossoverScalarFilterLagCovariance L w h := by
  simp only [crossoverScalarFilterLagCovariance,Nat.add_mod_mod]

set_option maxHeartbeats 6500000 in
theorem sum_prod_crossoverAdjacentWickAR_lag (q : ℝ) (n : ℕ) (hn : 0<n)
    (hr : |crossoverScalarARParameter q|<1) (a b : Fin 3→Fin 2) :
    let r := crossoverScalarARParameter q
    let w := crossoverScalarARWeight q (n+1)
    let v := crossoverScalarFilterVariance (n+1) w/(1+r^(n+1))
    (∑ h : Fin (n+1),∏ i,
      crossoverScalarFilterLagCovariance (n+1) w (h+Fin.ofNat (n+1) (a i).val-
        Fin.ofNat (n+1) (b i).val).val)=
      v^3*crossoverCyclicLagTriple r n (fun i ↦ crossoverAdjacentLagOffset (a i) (b i)) := by
  intro r w v
  let L := n+1
  let x := crossoverCompactPeriodizedAR r L
  let C := crossoverScalarFilterLagCovariance L w
  let d (i : Fin 3) := crossoverAdjacentLagOffset (a i) (b i)
  have hC (j : ℕ) (hj : j≤L) : C j=v*x j := by
    unfold C L
    rw [crossoverScalarFilterLagCovariance_AR_eq_variance q n j hj hr]
    change crossoverScalarFilterVariance (n+1) w*(x j/(1+r^(n+1)))=v*x j
    unfold v
    ring
  have hOne : (1:Fin L).val=1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n+1)]
  have hSym : x n=x 1 := by
    dsimp only [x,L,crossoverCompactPeriodizedAR]
    rw [show n+1-n=1 by omega,show n+1-1=n by omega]
    ring
  have h₀' (A B : Fin 2) :
      C ((0:Fin L)+Fin.ofNat L A.val-Fin.ofNat L B.val).val=
        v*x (if crossoverAdjacentLagOffset A B=1 then 0 else 1) := by
    fin_cases A <;> fin_cases B
    · change C (((0:Fin L)+0-0).val)=v*x 0
      simpa only [add_zero,sub_zero,Fin.val_zero] using hC 0 (by omega)
    · change C (((0:Fin L)+0-1).val)=v*x 1
      simpa only [add_zero,zero_sub,Fin.coe_neg_one,hSym] using hC n (by omega)
    · change C (((0:Fin L)+1-0).val)=v*x 1
      simpa only [zero_add,sub_zero,hOne] using hC 1 (by omega)
    · change C (((0:Fin L)+1-1).val)=v*x 0
      simpa only [zero_add,sub_self,Fin.val_zero] using hC 0 (by omega)
  have hS (j : Fin n) (A B : Fin 2) :
      C (j.succ+Fin.ofNat L A.val-Fin.ofNat L B.val).val=
        v*x (j.val+(crossoverAdjacentLagOffset A B).val) := by
    have hj := j.isLt
    fin_cases A <;> fin_cases B
    · change C ((j.succ+0-0).val)=v*x (j.val+1)
      simpa only [add_zero,sub_zero,Fin.val_succ] using hC (j.val+1) (by omega)
    · change C ((j.succ+0-1).val)=v*x j.val
      simpa only [add_zero,Fin.val_sub_one_of_ne_zero j.succ_ne_zero,Fin.val_succ,Nat.add_sub_cancel]
        using hC j.val (by omega)
    · change C ((j.succ+1-0).val)=v*x (j.val+2)
      simpa only [sub_zero,Fin.val_add,Fin.val_succ,hOne,
        show j.val+1+1=j.val+2 by omega,crossoverScalarFilterLagCovariance_mod,L,C]
        using hC (j.val+2) (by omega)
    · change C ((j.succ+1-1).val)=v*x (j.val+1)
      simpa only [add_sub_cancel_right,Fin.val_succ] using hC (j.val+1) (by omega)
  change (∑ h : Fin L,∏ i,C (h+Fin.ofNat L (a i).val-Fin.ofNat L (b i).val).val)=_
  rw [Fin.sum_univ_succ]
  simp_rw [h₀',hS,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∏ i,x (j+(d i).val)) n]
  unfold crossoverCyclicLagTriple
  change v^3*(∏ i,x (if d i=1 then 0 else 1))+
    v^3*(∑ j∈Finset.range n,∏ i,x (j+(d i).val))=_
  ring

end NHBandPoisson
