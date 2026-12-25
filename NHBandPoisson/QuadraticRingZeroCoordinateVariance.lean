module

public import NHBandPoisson.RingCoordinateEnergySplit
public import Mathlib.Analysis.SpecificLimits.Basic

/-! At zero spectral energy, the diagonal Green function of the cyclic
Hessian can be summed explicitly. The removed constant mode contributes
a correction of (3/(2L)). -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

def quadraticRingZeroGreenRoot : ℝ := Real.sqrt 3-2

theorem abs_quadraticRingZeroGreenRoot_lt_one : |quadraticRingZeroGreenRoot| < 1 := by
  have h₁ : (1:ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num : 0 ≤ (3:ℝ)) (by norm_num : 0 ≤ (2:ℝ))).mpr (by norm_num)
  exact abs_lt.mpr ⟨by unfold quadraticRingZeroGreenRoot; linarith,
    by unfold quadraticRingZeroGreenRoot; linarith⟩

theorem quadraticRingZeroGreenRoot_recurrence :
    quadraticRingZeroGreenRoot^2+4*quadraticRingZeroGreenRoot+1 = 0 := by
  unfold quadraticRingZeroGreenRoot
  nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

def quadraticRingZeroGreenSum (L i : ℕ) : ℝ :=
  quadraticRingZeroGreenRoot^i+quadraticRingZeroGreenRoot^(L-i)

private theorem quadraticRingZeroGreenSum_interior {L i : ℕ} (hi : 0 < i) (hiL : i < L) :
    4*quadraticRingZeroGreenSum L i+quadraticRingZeroGreenSum L (i-1)+
      quadraticRingZeroGreenSum L (i+1) = 0 := by
  let r := quadraticRingZeroGreenRoot
  let a := L-(i+1)
  have he₁ : L-(i-1) = a+2 := by dsimp [a]; omega
  have he₂ : L-i = a+1 := by dsimp [a]; omega
  have hA : L-(i+1) = a := rfl
  have he₃ : i+1 = (i-1)+2 := by omega
  change 4*(r^i+r^(L-i))+(r^(i-1)+r^(L-(i-1)))+(r^(i+1)+r^(L-(i+1))) = 0
  rw [he₁,he₂,hA,he₃,show r^i = r^(i-1)*r by rw [← pow_succ]; congr 1; omega]
  simp only [pow_add,pow_one]
  linear_combination (r^(i-1)+r^a)*quadraticRingZeroGreenRoot_recurrence

private theorem quadraticRingZeroGreenSum_boundary {L : ℕ} (hL : 2 ≤ L) :
    4*quadraticRingZeroGreenSum L 0+quadraticRingZeroGreenSum L (L-1)+quadraticRingZeroGreenSum L 1 =
      2*Real.sqrt 3*(1-quadraticRingZeroGreenRoot^L) := by
  let r := quadraticRingZeroGreenRoot
  have h : L-(L-1) = 1 := by omega
  have hEq : 2*Real.sqrt 3 = 4+2*r := by unfold r quadraticRingZeroGreenRoot; ring
  change 4*(r^0+r^(L-0))+(r^(L-1)+r^(L-(L-1)))+(r^1+r^(L-1)) = 2*Real.sqrt 3*(1-r^L)
  rw [h,hEq,Nat.sub_zero,pow_zero,pow_one,show r^L = r^(L-1)*r by rw [← pow_succ]; congr 1; omega]
  linear_combination (2*r^(L-1))*quadraticRingZeroGreenRoot_recurrence

def quadraticRingZeroGreen (L : ℕ) (i : Fin L) : ℝ :=
  (9/(2*Real.sqrt 3*(1-quadraticRingZeroGreenRoot^L)))*quadraticRingZeroGreenSum L i.val

theorem quadraticRingZeroGreen_denominator_pos {L : ℕ} (hL : 0 < L) :
    0 < 2*Real.sqrt 3*(1-quadraticRingZeroGreenRoot^L) := by
  have h := pow_lt_one₀ (abs_nonneg _) abs_quadraticRingZeroGreenRoot_lt_one hL.ne'
  rw [← abs_pow] at h
  exact mul_pos (by positivity) (sub_pos.mpr ((le_abs_self _).trans_lt h))

theorem flatScoreLinear_quadraticRingZeroGreen (n : ℕ) (hn : 1 ≤ n) (i : Fin (n+1)) :
    flatScoreLinear 0 (n+1) (quadraticRingZeroGreen (n+1)) i = if i=0 then 1 else 0 := by
  let L := n+1
  let r := quadraticRingZeroGreenRoot
  let G := quadraticRingZeroGreenSum L
  let d := 2*Real.sqrt 3*(1-r^L)
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hd : 0 < d := quadraticRingZeroGreen_denominator_pos (by omega)
  let _ : NeZero L := ⟨Nat.succ_ne_zero n⟩
  have hEq : flatScoreLinear 0 L (quadraticRingZeroGreen L) i =
      (4*G i.val+G ((finRotate L).symm i).val+G (finRotate L i).val)/d := by
    rw [flatScoreLinear_apply]
    change 2*(1-0)/3*(9/d*G i.val)+(2*0-1)/9*
      ((9/d*G i.val-9/d*G ((finRotate L).symm i).val)+
        (9/d*G i.val-9/d*G (finRotate L i).val)) = _
    ring
  rw [hEq]
  by_cases hi : i=0
  · subst i
    rw [ite_eq_left rfl]
    have hprev : (finRotate L).symm 0 = Fin.last n := (Equiv.symm_apply_eq _).mpr (finRotate_last (n := n)).symm
    have hnext : (finRotate L (0:Fin L)).val = 1 := by
      dsimp [L]
      rw [finRotate_apply_zero]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n+1)]
    rw [hprev,hnext,Fin.val_last,Fin.val_zero,show n = L-1 by simp [L]]
    change (4*quadraticRingZeroGreenSum L 0+quadraticRingZeroGreenSum L (L-1)+
      quadraticRingZeroGreenSum L 1)/d = 1
    exact div_eq_one_iff_eq hd.ne' |>.mpr (quadraticRingZeroGreenSum_boundary hL)
  · rw [ite_eq_right hi,coe_finRotate_symm_of_ne_zero hi]
    have hprev : 0 < i.val := by exact Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
    have hNext : G (finRotate L i).val = G (i.val+1) := by
      by_cases hLast : i=Fin.last n
      · subst i
        rw [show finRotate L (Fin.last n) = 0 from finRotate_last (n := n),Fin.val_last,Fin.val_zero]
        change G 0 = G L
        simp [G,quadraticRingZeroGreenSum,add_comm]
      · rw [coe_finRotate_of_ne_last hLast]
    rw [hNext]
    have hInterior : 4*G i.val+G (i.val-1)+G (i.val+1) = 0 :=
      quadraticRingZeroGreenSum_interior hprev i.isLt
    rw [hInterior,zero_div]

def quadraticRingZeroCoordinateDirection (n : ℕ) (hn : 1 ≤ n) : RingIncrements (n+1) :=
  ⟨fun i ↦ quadraticRingZeroGreen (n+1) i-3/(2*((n+1:ℕ):ℝ)),by
    have h := sum_flatScoreLinear 0 (quadraticRingZeroGreen (n+1))
    simp_rw [flatScoreLinear_quadraticRingZeroGreen n hn] at h
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    change (∑ i : Fin (n+1), (quadraticRingZeroGreen (n+1) i-3/(2*((n+1:ℕ):ℝ)))) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    have he : ((n+1:ℕ):ℝ)*(3/(2*((n+1:ℕ):ℝ))) = 3/2 := by field_simp [hN]
    rw [he]
    linarith only [h]⟩

theorem flatScoreOnRing_quadraticRingZeroCoordinateDirection (n : ℕ) (hn : 1 ≤ n) :
    flatScoreOnRing 0 (n+1) (quadraticRingZeroCoordinateDirection n hn) =
      centeredCoordinateDirection (0:Fin (n+1)) := by
  apply Subtype.ext
  funext i
  let g := quadraticRingZeroGreen (n+1)
  let c : ℝ := 3/(2*((n+1:ℕ):ℝ))
  change flatScoreLinear 0 (n+1) (g-(fun _ ↦ c)) i = (if i=0 then 1 else 0)-((n+1:ℕ):ℝ)⁻¹
  rw [map_sub,Pi.sub_apply,show flatScoreLinear 0 (n+1) g i = (if i=0 then 1 else 0) from
    flatScoreLinear_quadraticRingZeroGreen n hn i,flatScoreLinear_apply]
  simp only [sub_self,add_zero,mul_zero]
  have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  unfold c
  field_simp [hN]
  ring

theorem quadraticRingZeroCoordinateDirection_represents (n : ℕ) (hn : 1 ≤ n)
    (y : RingIncrements (n+1)) :
    (∑ i, (quadraticRingZeroCoordinateDirection n hn).val i*flatScoreLinear 0 (n+1) y.val i) = y.val 0 := by
  rw [flatScoreLinear_symmetric]
  have hA (i : Fin (n+1)) :
      flatScoreLinear 0 (n+1) (quadraticRingZeroCoordinateDirection n hn).val i =
        (if i=0 then 1 else 0)-((n+1:ℕ):ℝ)⁻¹ :=
    congrArg (fun z : RingIncrements (n+1) ↦ z.val i)
      (flatScoreOnRing_quadraticRingZeroCoordinateDirection n hn)
  simp_rw [hA,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul]
  change y.val 0-(∑ i,y.val i)*((n+1:ℕ):ℝ)⁻¹ = _
  rw [y.property,zero_mul,sub_zero]

theorem quadraticRingZeroCoordinateDirection_zero (n : ℕ) (hn : 1 ≤ n) :
    (quadraticRingZeroCoordinateDirection n hn).val 0 =
      (9/(2*Real.sqrt 3))*(1+quadraticRingZeroGreenRoot^(n+1))/
        (1-quadraticRingZeroGreenRoot^(n+1))-3/(2*((n+1:ℕ):ℝ)) := by
  unfold quadraticRingZeroCoordinateDirection quadraticRingZeroGreen quadraticRingZeroGreenSum
  simp only [Fin.val_zero,pow_zero,Nat.sub_zero]
  rw [mul_div_assoc,div_mul_eq_div_div,div_mul_eq_mul_div]
  ring

end NHBandPoisson
