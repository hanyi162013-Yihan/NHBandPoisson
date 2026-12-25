module

public import NHBandPoisson.CrossoverCompactWickCyclicReadout
public import NHBandPoisson.CrossoverScalarLagCovariance

/-! With the full cyclic inverse filter, the row dot products in
the Wick covariance are exactly the scalar filter lag covariances. -/

@[expose] public noncomputable section

open Equiv
open scoped BigOperators

namespace NHBandPoisson

private theorem fin_ofNat_val_eq_self {L : ℕ} [NeZero L] (i : Fin L) :
    Fin.ofNat L i.val=i := by
  apply Fin.ext
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt i.isLt]

theorem crossoverCompactCyclicWickRows_full {L : ℕ} [NeZero L] (w : ℕ→ℝ)
    (i j : Fin L) (a : Fin 2) :
    crossoverCompactCyclicWickRows w L i a j=
      w ((((finRotate L).symm^(1-a.val)) i-j).val) := by
  classical
  let p := ((finRotate L).symm^(1-a.val)) i
  have h (d : Fin L) :
      (((finRotate L).symm^(d.val+(1-a.val))) i)=j ↔ d=p-j := by
    rw [pow_add,Equiv.Perm.mul_apply,finRotate_symm_pow_apply_sub_cast,fin_ofNat_val_eq_self]
    constructor
    · intro h
      calc
        d = p-(p-d) := by abel
        _ = p-j := by rw [h]
    · intro h
      rw [h]
      abel
  simp [crossoverCompactCyclicWickRows,h,p]

theorem sum_crossoverCompactCyclicWickRows_mul {L : ℕ} [NeZero L] (w : ℕ→ℝ)
    (i j : Fin L) (a b : Fin 2) :
    let u := ((finRotate L).symm^(1-a.val)) i
    let v := ((finRotate L).symm^(1-b.val)) j
    (∑ t,crossoverCompactCyclicWickRows w L i a t*crossoverCompactCyclicWickRows w L j b t)=
      crossoverScalarFilterLagCovariance L w (v-u).val := by
  intro u v
  let e : Equiv.Perm (Fin L) := (Equiv.neg (Fin L)).trans (Equiv.addLeft u)
  have he (t : Fin L) : e t=u-t := by simp [e,sub_eq_add_neg]
  have hDiff (t : Fin L) : v-t=e t+(v-u) := by rw [he]; abel
  simp_rw [crossoverCompactCyclicWickRows_full]
  change (∑ t,w (u-t).val*w (v-t).val)=_
  let G (t : Fin L) := w t.val*w (t+(v-u)).val
  have hEq (t : Fin L) : w (u-t).val*w (v-t).val=G (e t) := by
    unfold G
    rw [hDiff t,he t]
  rw [Finset.sum_congr rfl (fun t _ ↦ hEq t),Equiv.sum_comp e G]
  unfold G
  rw [crossoverScalarFilterLagCovariance]
  simp only [Fin.val_add]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ w t*w ((t+(v-u).val)%L)) L

end NHBandPoisson
