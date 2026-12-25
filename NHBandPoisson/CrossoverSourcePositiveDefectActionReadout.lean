module

public import NHBandPoisson.CrossoverSourcePositiveDefectPhysical
public import NHBandPoisson.GinibrePhysicalSchurMixedCost
public import NHBandPoisson.GinibrePositiveFrameCyclicExpansion
public import NHBandPoisson.CrossoverPositivePairCoercivity

/-! Summing the local action on the physical ring recovers the exact
positive likelihood and Schur cost, with the determinant scalar shift. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "S" => frameMassThreePointAverage
local notation "g" => frameMassIncrement
local notation "G" => frameMassGram

private theorem log_det_re_frameGram_inv {k : ℕ} (U : M[k]ˣ) :
    Real.log (G U⁻¹).det.re = -Real.log (G U).det.re := by
  have hU : IsUnit (U:M[k]).det := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  have hD : (G U⁻¹).det*(G U).det=1 := by
    unfold frameMassGram
    simp only [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.coe_units_inv]
    have h := (U:M[k]).det_nonsing_inv_mul_det hU
    calc
      _ = (((U:M[k])⁻¹).det*(U:M[k]).det)*star (((U:M[k])⁻¹).det*(U:M[k]).det) := by rw [star_mul]; ring
      _ = _ := by rw [h,star_one,mul_one]
  have hL := Complex.pos_iff.mp (frameMassGram_posDef U⁻¹).det_pos
  have hR := Complex.pos_iff.mp (frameMassGram_posDef U).det_pos
  have h := congrArg Complex.re hD
  rw [Complex.mul_re,← hL.2,zero_mul,sub_zero,Complex.one_re] at h
  have h' := congrArg Real.log h
  rw [Real.log_mul hL.1.ne' hR.1.ne',Real.log_one] at h'
  linarith only [h']

theorem sum_crossoverSourcePositiveLocalVolume_zero {k : ℕ} {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (H : J → M[k]ˣ) : ∑ i, crossoverSourcePositiveLocalVolume e H i = 0 := by
  simp_rw [crossoverSourcePositiveLocalVolume,log_det_re_frameGram_inv]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Equiv.sum_comp e.symm (fun i ↦ Real.log (G (g e H i)).det.re),neg_add_cancel,zero_div]

theorem crossoverSourcePositiveLocalVolume_eq_pairLogDet {k l : ℕ} (u : U[k+1,l])
    (i : Fin (l+1)) :
    let e := finRotate (l+1)
    let H := crossoverSourcePositivePhysicalUnits u
    let f := ginibreFrameClosedTangentField u
    crossoverSourcePositiveLocalVolume e H i =
      (Real.log (crossoverFrameLeftGram (f i)).det.re-Real.log (crossoverFrameLeftGram (f (e.symm i))).det.re)/3 := by
  intro e H f
  have hGram (j : Fin (l+1)) : G (g e H j)=crossoverFrameLeftGram (f j) := by
    unfold frameMassGram crossoverFrameLeftGram
    exact congrArg (fun A : M[k+1] ↦ A*Aᴴ) (crossoverSourcePositivePhysicalUnits_increment u j)
  unfold crossoverSourcePositiveLocalVolume
  rw [log_det_re_frameGram_inv,hGram,hGram]
  ring

theorem crossoverSourcePositiveScalarLocalAction_eq_pairAction {k l : ℕ} (u : U[k+1,l])
    (q : ℝ) (i : Fin (l+1)) :
    let e := finRotate (l+1)
    let H := crossoverSourcePositivePhysicalUnits u
    let f := ginibreFrameClosedTangentField u
    crossoverSourcePositiveScalarLocalAction e H q i = crossoverPositivePairAction q (f i) (f (e.symm i)) := by
  intro e H f
  have hVol : crossoverSourcePositiveLocalVolume e H i =
      (Real.log (crossoverFrameLeftGram (f i)).det.re-Real.log (crossoverFrameLeftGram (f (e.symm i))).det.re)/3 :=
    crossoverSourcePositiveLocalVolume_eq_pairLogDet u i
  have hEq := ginibrePositiveLocalAction_eq_frameMassTerm e H i q
  have hInc (j : Fin (l+1)) : (g e H j:M[k+1])=ginibreFrameTriangular (f j) :=
    crossoverSourcePositivePhysicalUnits_increment u j
  rw [ginibrePositiveLeftGramDeviation,ginibrePositiveRightGramDeviation,frameMassGram,hInc,hInc] at hEq
  change ginibreFramePairAction q (f i,f (e.symm i)) = _ at hEq
  have hC (j : Fin (l+1)) : IsUnit (H j:M[k+1]).det := (Matrix.isUnit_iff_isUnit_det _).mp (H j).isUnit
  have hGauge := trace_ginibreSchurFrame_gauge_quadratic (H i:M[k+1]) (1:M[k+1])
    (S e (G ∘ H) i)⁻¹ (hC i)
  have hI : (H i:M[k+1])ᴴ*(H i:M[k+1])⁻¹ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ (hC i),Matrix.conjTranspose_one]
  simp only [hI,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hGauge
  rw [ginibreSchurFrameGauge_inverse] at hGauge
  have hCost : (frameMassIncrementAverage e H i)⁻¹.trace.re =
      crossoverSourcePositiveSiteCost e H (1:M[k+1]) i := by
    simp only [crossoverSourcePositiveSiteCost,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact congrArg Complex.re hGauge
  unfold crossoverSourcePositiveScalarLocalAction crossoverPositivePairAction
  rw [hEq,hVol,hCost]
  ring

theorem sum_crossoverSourcePositivePhysicalSiteCost {k l : ℕ} (u : U[k+1,l]) (C : M[k+1]) :
    ∑ i, crossoverSourcePositiveSiteCost (finRotate (l+1)) (crossoverSourcePositivePhysicalUnits u) C i =
      ginibreRingPhysicalSchurCost u C := by
  rw [sum_crossoverSourcePositiveSiteCost,ginibreRingPhysicalSchurCost]
  apply congrArg (fun F : Fin (l+1) → M[k+1] ↦ ginibreSchurFrameCost F (S (finRotate (l+1)) F) C)
  funext i
  rw [Function.comp_apply,frameMassGram,crossoverSourcePositivePhysicalUnits_val,ginibreFrameSiteMass]

theorem sum_crossoverSourcePositiveLocalAction_eq_closed {k l : ℕ} (u : U[k+1,l]) (A : M[k+1]) (q s : ℝ) :
    let e := finRotate (l+1)
    let H := crossoverSourcePositivePhysicalUnits u
    let f := ginibreFrameClosedTangentField u
    (∑ i, crossoverSourcePositiveLocalAction e H A q i) =
      (∑ i, ginibreFramePairAction s (f i,f (e.symm i)))+
        (ginibreRingPhysicalSchurCost u A-s*ginibreRingPhysicalSchurCost u 1)+(s-q)*((l+1:ℝ)*(k+1:ℝ)) := by
  intro e H f
  rw [← sum_crossoverPositivePairAction e s f]
  have hLS (i : Fin (l+1)) : crossoverPositivePairAction s (f i) (f (e.symm i)) =
      crossoverSourcePositiveScalarLocalAction e H s i := (crossoverSourcePositiveScalarLocalAction_eq_pairAction u s i).symm
  simp_rw [hLS]
  have hVol := sum_crossoverSourcePositiveLocalVolume_zero e H
  have hCost (T : M[k+1]) : (∑ i, crossoverSourcePositiveSiteCost e H T i) = ginibreRingPhysicalSchurCost u T :=
    sum_crossoverSourcePositivePhysicalSiteCost u T
  unfold crossoverSourcePositiveLocalAction crossoverSourcePositiveScalarLocalAction
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hVol,mul_zero,sub_zero,hCost,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

end NHBandPoisson
