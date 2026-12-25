module

public import NHBandPoisson.GinibreCausalAngularReadout
public import NHBandPoisson.GinibreCyclicFilterLp
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! A truncated cyclic cubic is an ordinary causal cubic once the
window includes its preceding site and the inputs at all retained lags. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {L m : ℕ} [NeZero L]

def ginibreCyclicWindowIndex (hm : m ≤ L) (start : Fin L) (i : Fin m) : Fin L :=
  finCycle start (Fin.castLE hm i)

theorem ginibreCyclicWindowIndex_prev (hm : m ≤ L) (start : Fin L) (i : Fin m)
    (hi : 0 < i.val) :
    (finRotate L).symm (ginibreCyclicWindowIndex hm start i) =
      ginibreCyclicWindowIndex hm start (ginibreLinePrevious i) := by
  have hval : Fin.castLE hm i ≠ 0 := by
    intro h
    have h0 := congrArg Fin.val h
    simpa using (Nat.ne_of_gt hi) h0
  have hp : Fin.castLE hm (ginibreLinePrevious i) = Fin.castLE hm i - 1 := by
    apply Fin.ext
    rw [Fin.val_sub_one_of_ne_zero hval]
    rfl
  rw [finRotate_symm_apply,ginibreCyclicWindowIndex,ginibreCyclicWindowIndex]
  simp only [finCycle_apply,hp]
  abel

theorem iterate_ginibreCyclicWindowIndex (hm : m ≤ L) (start : Fin L) (i : Fin m)
    (d : ℕ) (hd : d ≤ i.val) :
    ((finRotate L).symm^[d]) (ginibreCyclicWindowIndex hm start i) =
      ginibreCyclicWindowIndex hm start ⟨i.val-d,(Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hpos : 0 < i.val-d := by omega
    rw [ginibreCyclicWindowIndex_prev hm start _ hpos]
    congr 1

theorem ginibreCyclicGeometricSum_eq_causalWindow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : m ≤ L) (start : Fin L) (a : ℝ) (N : ℕ) (z : Fin L → E) (i : Fin m)
    (hi : N ≤ i.val+1) :
    ginibreCyclicGeometricSum (finRotate L).symm a N z (ginibreCyclicWindowIndex hm start i) =
      ginibreCausalFilterWindow a 0 N (z ∘ ginibreCyclicWindowIndex hm start) i := by
  simp only [ginibreCyclicGeometricSum,ginibreCausalFilterWindow,Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro d hd
  have hD : d ≤ i.val := by have := Finset.mem_range.mp hd; omega
  rw [iterate_ginibreCyclicWindowIndex hm start i d hD,ginibreCausalLag,ite_eq_left hD]
  rfl

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreCyclicAngularCubic (a : ℝ) (N : ℕ) (z : Fin L → M) (i : Fin L) : ℝ :=
  let F := ginibreCyclicGeometricSum (finRotate L).symm a N z
  (ginibreAngularMixedCubic (F ((finRotate L).symm i)) (F i)).re

theorem ginibreCyclicAngularCubic_eq_causalWindow
    (hm : m ≤ L) (start : Fin L) (a : ℝ) (N : ℕ) (z : Fin L → M) (i : Fin m)
    (hi : N ≤ i.val) :
    ginibreCyclicAngularCubic a N z (ginibreCyclicWindowIndex hm start i) =
      ginibreCausalAngularCubic a N (z ∘ ginibreCyclicWindowIndex hm start) i := by
  by_cases hN : N = 0
  · subst N
    simp [ginibreCyclicAngularCubic,ginibreCyclicGeometricSum,
      ginibreCausalAngularCubic,ginibreCausalFilterWindow]
  have hi₀ : 0 < i.val := by omega
  have hp : N ≤ (ginibreLinePrevious i).val+1 := by
    change N ≤ (i.val-1)+1
    omega
  unfold ginibreCyclicAngularCubic ginibreCausalAngularCubic
  dsimp only
  rw [ginibreCyclicWindowIndex_prev hm start i hi₀,
    ginibreCyclicGeometricSum_eq_causalWindow hm start a N z _ hp,
    ginibreCyclicGeometricSum_eq_causalWindow hm start a N z i (by omega)]

end NHBandPoisson
