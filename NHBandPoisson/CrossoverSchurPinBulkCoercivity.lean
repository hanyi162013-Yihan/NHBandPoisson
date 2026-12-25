module

public import NHBandPoisson.CrossoverSchurPinPhysicalOrbitalBound
public import NHBandPoisson.CrossoverSourcePositiveDefectSectorAction
public import NHBandPoisson.CrossoverSourcePositiveTranslatedHaar

/-! Determinant coercivity of the full translated frame action after a
common change of basis. One unit of width absorbs the inverse-precision
factor in the Haar-averaged pin mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "U" => ComplexUnitary (Fin 2)

def crossoverPositiveTranslatedAction {k l : ℕ} (x : X[k,l]) (a : ℂ) (C : M[k+1]) : ℝ :=
  let f := ginibreFrameClosedTangentField x
  (∑ i, ginibreFramePairAction (‖a‖^2) (f i,f ((finRotate (l+1)).symm i))) +
    (ginibreRingPhysicalSchurCost x (a • (1:M[k+1])+C)-‖a‖^2*ginibreRingPhysicalSchurCost x 1)

theorem sum_crossoverSourcePositiveLocalGap (k l : ℕ) (x : X[k,l]) :
    (∑ i, crossoverSourcePositiveLocalGap (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits x) i) =
      crossoverPositivePhysicalFrameAction x := by
  let H := crossoverSourcePositivePhysicalUnits x
  let e := finRotate (l+1)
  have he := frameMassMarkedAction_eq_increments e H 0
  simp only [frameMassMarkedAction,zero_mul,add_zero] at he
  rw [crossoverPositivePhysicalFrameAction_eq_site_action]
  have hF : ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) = frameMassGram ∘ H := by
    funext i
    simp only [Function.comp_apply,frameMassGram,H,crossoverSourcePositivePhysicalUnits_val,ginibreFrameSiteMass]
  rw [hF]
  simp only [crossoverSourcePositiveLocalGap,Finset.sum_sub_distrib,sum_crossoverSourcePositiveLocalVolume_zero,sub_zero]
  exact he.symm

theorem crossoverPositiveTranslatedAction_lower_of_det {k l : ℕ} (x : X[k,l]) (a : ℂ) (C : M[k+1])
    {r : ℝ} (hr : 0 ≤ r) (hDet : ‖(a • (1:M[k+1])+C).det‖^2=r^Fintype.card (Fin (k+1))) :
    (1-r)*crossoverPositivePhysicalFrameAction x+(r-‖a‖^2)*((l+1:ℝ)*(k+1:ℝ)) ≤
      crossoverPositiveTranslatedAction x a C := by
  let e := finRotate (l+1)
  let H := crossoverSourcePositivePhysicalUnits x
  let A := a • (1:M[k+1])+C
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ crossoverSourcePositiveLocalAction_lower_gap e H A hr hDet i)
  rw [← Finset.mul_sum,sum_crossoverSourcePositiveLocalGap,
    sum_crossoverSourcePositiveLocalAction_eq_closed x A r (‖a‖^2)] at h
  change _ ≤ crossoverPositiveTranslatedAction x a C+(‖a‖^2-r)*_ at h
  linarith only [h]

theorem crossoverPositiveTranslatedAction_absorbs_orbital {k l : ℕ} (x : X[k,l]) (a : ℂ) (C : M[k+1])
    {δ B : ℝ} (hBulk : ‖a‖^2≤1-δ) (hSmall : 16*B^2≤δ/2) (hLong : (l+1:ℝ)⁻¹≤δ)
    (hS : ∃ r : ℝ, 0≤r ∧ ‖(a • (1:M[k+1])+C).det‖^2=r^Fintype.card (Fin (k+1)) ∧ |r-‖a‖^2|≤16*B^2) :
    crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ))-16*B^2*((l+1:ℝ)*(k+1:ℝ)) ≤
      crossoverPositiveTranslatedAction x a C := by
  obtain ⟨r,hr,hDet,h⟩ := hS
  have hG := crossoverPositivePhysicalFrameAction_nonneg x
  have hN : 0≤(l+1:ℝ)*(k+1:ℝ) := by positivity
  obtain ⟨ha,hb⟩ := abs_le.mp h
  have hcoef : (l+1:ℝ)⁻¹/2 ≤ 1-r := by linarith only [hBulk,hSmall,hLong,hb]
  have h₁ := mul_le_mul_of_nonneg_right hcoef hG
  have h₂ := mul_le_mul_of_nonneg_right ha hN
  have h₃ := crossoverPositiveTranslatedAction_lower_of_det x a C hr hDet
  rw [show crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ)) =
    ((l+1:ℝ)⁻¹/2)*crossoverPositivePhysicalFrameAction x by rw [div_eq_mul_inv,_root_.mul_inv_rev]; ring]
  linarith only [h₁,h₂,h₃]

theorem crossoverSchurPinRotated_center (u : U) (a z v : ℂ) (ε : ℝ) :
    let C := (ε:ℂ) • crossoverSchurPinRotatedSource u z (-z) v
    C.trace=0 ∧ ∃ r : ℝ, 0≤r ∧ ‖(a • (1:M[2])+C).det‖^2=r^Fintype.card (Fin 2) ∧
      |r-‖a‖^2|≤16*(|ε| *‖z‖)^2 := by
  intro C
  let T : M[2] := (ε:ℂ) • !![z,v;0,-z]
  have hU := complexUnitary_mul_conjTranspose u
  have he : C = u.valᴴ*T*u.val := by simp only [C,T,crossoverSchurPinRotatedSource,Matrix.mul_smul,Matrix.smul_mul]
  have ht : T.trace=0 := by simp [T,Matrix.trace,Fin.sum_univ_two]
  have htri : (a • (1:M[2])+T).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [T,Matrix.add_apply,Matrix.smul_apply]
  obtain ⟨r,hr,hd,h⟩ := exists_crossoverSourcePositiveDeterminantalCenter_of_triangular a T ht htri
    (mul_nonneg (abs_nonneg ε) (norm_nonneg z)) (fun i ↦ by
      fin_cases i <;> simp [T,smul_eq_mul,Real.norm_eq_abs])
  have hA : a • (1:M[2])+C = u.valᴴ*(a • (1:M[2])+T)*u.val := by
    simp only [he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,complexUnitary_conjTranspose_mul]
  have hdet (D : M[2]) : (u.valᴴ*D*u.val).det = D.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,complexUnitary_conjTranspose_mul,Matrix.det_one,one_mul]
  refine ⟨?_,r,hr,?_,h⟩
  · rw [he,Matrix.trace_mul_cycle,hU,Matrix.one_mul,ht]
  · rw [hA,hdet,hd]

end NHBandPoisson
