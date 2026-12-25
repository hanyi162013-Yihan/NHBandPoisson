module

public import NHBandPoisson.GinibreFrameTriangularCoordinates
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion
public import NHBandPoisson.GinibreExponentialHaarDensity

/-! Smoothness of the true positive-frame action near a pair of identity increments. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem contDiffAt_ginibreMatrix_of_entries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → M} {x : E} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun y ↦ f y i j) x) : ContDiffAt ℝ n f x := by
  let L : (I → I → ℂ) ≃L[ℝ] M := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hh : ContDiffAt ℝ n (fun y i j ↦ f y i j) x := contDiffAt_pi.mpr fun i ↦
    contDiffAt_pi.mpr (h i)
  exact L.toContinuousLinearMap.contDiff.contDiffAt.comp x hh

theorem contDiffAt_ginibreMatrix_entry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → M} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f x) (i j : I) :
    ContDiffAt ℝ n (fun y ↦ f y i j) x :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x h

theorem contDiffAt_ginibreMatrix_conjTranspose {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → M} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y ↦ (f y)ᴴ) x := by
  apply contDiffAt_ginibreMatrix_of_entries
  intro i j
  change ContDiffAt ℝ n (fun y ↦ conj (f y j i)) x
  exact Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (contDiffAt_ginibreMatrix_entry h j i)

private theorem contDiffAt_ginibreMatrix_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → M} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f x)
    (hU : IsUnit (f x)) : ContDiffAt ℝ n (fun y ↦ (f y)⁻¹) x := by
  obtain ⟨u,hu⟩ := hU
  have hInv : ContDiffAt ℝ n (Ring.inverse : M → M) (f x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  simpa only [Matrix.nonsing_inv_eq_ringInverse,Function.comp_def] using hInv.comp x h

theorem contDiff_ginibreFrameTriangular (n : WithTop ℕ∞) :
    ContDiff ℝ n (ginibreFrameTriangular (k:=k+1)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hN : ContDiffAt ℝ n ginibreFrameShear x := by
    apply contDiffAt_ginibreMatrix_of_entries
    intro i j
    by_cases h : j < i
    · simp only [ginibreFrameShear,Matrix.of_apply,dite_eq_left h]
      let p : FlagLowerEntry (k+1) := ⟨j,i,h⟩
      let P : (FlagLowerEntry (k+1) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj p
      have hGet : ContDiffAt ℝ n (fun y : X ↦ y.2 p) x := by
        simpa only [Function.comp_def,P,ContinuousLinearMap.proj_apply] using P.contDiff.contDiffAt.comp x contDiffAt_snd
      exact Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hGet
    · simpa only [ginibreFrameShear,Matrix.of_apply,dite_eq_right h] using (contDiffAt_const (c:=(0:ℂ)))
  have hD : ContDiffAt ℝ n ginibreFrameDiagonal x := by
    apply contDiffAt_ginibreMatrix_of_entries
    intro i j
    by_cases h : i=j
    · subst j
      simp only [ginibreFrameDiagonal,Matrix.diagonal_apply_eq]
      let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hGet : ContDiffAt ℝ n (fun y : X ↦ y.1 i) x := by
        simpa only [Function.comp_def,P,ContinuousLinearMap.proj_apply] using P.contDiff.contDiffAt.comp x contDiffAt_fst
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hGet.div_const 2).exp)
    · simpa only [ginibreFrameDiagonal,Matrix.diagonal_apply_ne _ h] using (contDiffAt_const (c:=(0:ℂ)))
  have hU : IsUnit ((1:M)-ginibreFrameShear x) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_one_sub_ginibreFrameShear]
    exact isUnit_one
  exact (contDiffAt_ginibreMatrix_inv (contDiffAt_const.sub hN) hU).mul hD

@[simp] theorem ginibreFrameTriangular_zero : ginibreFrameTriangular (0:X)=(1:M) := by
  have hS : ginibreFrameShear (0:X)=0 := by
    ext i j
    simp [ginibreFrameShear]
  have hD : ginibreFrameDiagonal (0:X)=1 := by simp [ginibreFrameDiagonal]
  rw [ginibreFrameTriangular,hS,hD,sub_zero,Matrix.mul_one]
  exact Matrix.inv_eq_right_inv (one_mul _)

def ginibreFramePairDeviation (p : X × X) : M :=
  let g := ginibreFrameTriangular p.1
  let h := ginibreFrameTriangular p.2
  ginibrePositiveGramDeviation (g*gᴴ-1) (hᴴ*h-1)

theorem contDiffAt_ginibreFramePairDeviation (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (ginibreFramePairDeviation (k:=k)) 0 := by
  let g (p : X × X) := ginibreFrameTriangular p.1
  let h (p : X × X) := ginibreFrameTriangular p.2
  have hg : ContDiffAt ℝ n g 0 :=
    (contDiff_ginibreFrameTriangular n).contDiffAt.comp 0 contDiffAt_fst
  have hh : ContDiffAt ℝ n h 0 :=
    (contDiff_ginibreFrameTriangular n).contDiffAt.comp 0 contDiffAt_snd
  have hA : ContDiffAt ℝ n (fun p ↦ g p*(g p)ᴴ-1) 0 :=
    (hg.mul (contDiffAt_ginibreMatrix_conjTranspose hg)).sub contDiffAt_const
  let B (p : X × X) := (1:M)+((h p)ᴴ*h p-1)
  have hB : ContDiffAt ℝ n B 0 := contDiffAt_const.add
    (((contDiffAt_ginibreMatrix_conjTranspose hh).mul hh).sub contDiffAt_const)
  have hU : IsUnit (B 0) := by simp [B,h]
  have hInv := contDiffAt_ginibreMatrix_inv hB hU
  exact (((hInv.sub contDiffAt_const).add hA).const_smul (1/3:ℂ))

def ginibreFramePairAction (q : ℝ) (p : X × X) : ℝ :=
  ginibrePositiveLocalAction q (ginibreFramePairDeviation p)

theorem contDiffAt_ginibreFramePairAction (q : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (ginibreFramePairAction (k:=k) q) 0 := by
  let A (p : X × X) := (1:M)+ginibreFramePairDeviation p
  have hA : ContDiffAt ℝ n A 0 := contDiffAt_const.add (contDiffAt_ginibreFramePairDeviation n)
  have h0 : A 0=1 := by
    have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
    simp [A,ginibreFramePairDeviation,ginibrePositiveGramDeviation,hOne]
  have hd : ContDiffAt ℝ n (fun p ↦ (A p).det.re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0
      (contDiffAt_det_of_entries (contDiffAt_ginibreMatrix_entry hA))
  have hd₀ : (A 0).det.re ≠ 0 := by simp [h0]
  have hLog := (Real.contDiffAt_log.mpr hd₀).comp 0 hd
  have hInv := contDiffAt_ginibreMatrix_inv hA (show IsUnit (A 0) by rw [h0]; exact isUnit_one)
  let Tr := (Matrix.traceLinearMap (n:=I) (α:=ℝ) (R:=ℂ)).toContinuousLinearMap
  have hTr : ContDiffAt ℝ n (fun p ↦ ((A p)⁻¹-1).trace.re) 0 :=
    (Complex.reCLM.comp Tr).contDiff.contDiffAt.comp 0 (hInv.sub contDiffAt_const)
  exact hLog.add (contDiffAt_const.mul hTr)

def ginibreFramePairLeftDeviation (x : X) : M :=
  let g := ginibreFrameTriangular x
  g*gᴴ-1

def ginibreFramePairRightDeviation (x : X) : M :=
  let g := ginibreFrameTriangular x
  gᴴ*g-1

def ginibreFramePairTangentModel (q : ℝ) (p : X × X) : ℝ :=
  let A := ginibreFramePairLeftDeviation p.1
  let B := ginibreFramePairRightDeviation p.2
  let Y := hermitianMatrixOfCoordinates p.2
  let E := hermitianMatrixOfCoordinates p.1-Y
  ((1-q)/3)*(A.trace.re-B.trace.re+(Y*Y).trace.re)+((2*q-1)/18)*(E*E).trace.re

def ginibreFramePairRemainder (q : ℝ) (p : X × X) : ℝ :=
  ginibreFramePairAction q p-ginibreFramePairTangentModel q p

theorem contDiffAt_ginibreFramePairRemainder (q : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (ginibreFramePairRemainder (k:=k) q) 0 := by
  let g (p : X × X) := ginibreFrameTriangular p.1
  let h (p : X × X) := ginibreFrameTriangular p.2
  let A (p : X × X) := ginibreFramePairLeftDeviation p.1
  let B (p : X × X) := ginibreFramePairRightDeviation p.2
  let Y (p : X × X) := hermitianMatrixOfCoordinates p.2
  let Z (p : X × X) := hermitianMatrixOfCoordinates p.1
  let Tr := Complex.reCLM.comp (Matrix.traceLinearMap (n:=I) (α:=ℝ) (R:=ℂ)).toContinuousLinearMap
  let Ylin := (hermitianMatrixOfCoordinatesLinear (k+1)).toContinuousLinearMap
  have hg : ContDiffAt ℝ n g 0 :=
    (contDiff_ginibreFrameTriangular n).contDiffAt.comp 0 contDiffAt_fst
  have hh : ContDiffAt ℝ n h 0 :=
    (contDiff_ginibreFrameTriangular n).contDiffAt.comp 0 contDiffAt_snd
  have hA : ContDiffAt ℝ n A 0 :=
    (hg.mul (contDiffAt_ginibreMatrix_conjTranspose hg)).sub contDiffAt_const
  have hB : ContDiffAt ℝ n B 0 :=
    ((contDiffAt_ginibreMatrix_conjTranspose hh).mul hh).sub contDiffAt_const
  have hY : ContDiffAt ℝ n Y 0 := Ylin.contDiff.contDiffAt.comp 0 contDiffAt_snd
  have hZ : ContDiffAt ℝ n Z 0 := Ylin.contDiff.contDiffAt.comp 0 contDiffAt_fst
  have hE := hZ.sub hY
  have hTA := Tr.contDiff.contDiffAt.comp 0 hA
  have hTB := Tr.contDiff.contDiffAt.comp 0 hB
  have hTY := Tr.contDiff.contDiffAt.comp 0 (hY.mul hY)
  have hTE := Tr.contDiff.contDiffAt.comp 0 (hE.mul hE)
  have hModel : ContDiffAt ℝ n (ginibreFramePairTangentModel (k:=k) q) 0 :=
    (contDiffAt_const.mul ((hTA.sub hTB).add hTY)).add (contDiffAt_const.mul hTE)
  exact (contDiffAt_ginibreFramePairAction q n).sub hModel

end NHBandPoisson
