module

public import NHBandPoisson.CrossoverPositiveTraceWalkReadout
public import NHBandPoisson.CrossoverAdjacentOrientedCovariance
public import NHBandPoisson.GinibreFramePairComponents

/-! Each letter of the positive chart reads the diagonal or one
orientation of a shear at one of the two adjacent sites. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "X[" k "]" => HermitianMatrixCoordinates k

def crossoverPositiveWordSite (l : Fin 6) : Fin 2 :=
  (![1,1,1,0,0,0] : Fin 6→Fin 2) l

def crossoverPositiveWordShape (l : Fin 6) : Fin 3 :=
  (![0,1,2,0,1,2] : Fin 6→Fin 3) l

def crossoverPositiveTraceEntry {k : ℕ} (d : Fin 3) (i j : Fin k) : ℂ×K[k] :=
  ![(if i=j then (1/2:ℂ) else 0,.inl i),
    (if h : j < i then (1,.inr (.inr ⟨j,i,h⟩)) else (0,.inl i)),
    (if h : i < j then (1,.inr (.inl ⟨i,j,h⟩)) else (0,.inl i))] d

private theorem crossoverPositiveTraceEntry_value {k : ℕ} (d : Fin 3) (i j : Fin k) (x : X[k]) :
    (![Matrix.diagonal (fun i ↦ ((x.1 i/2:ℝ):ℂ)),ginibreFrameShear x,(ginibreFrameShear x)ᴴ] d) i j=
      (crossoverPositiveTraceEntry d i j).1*
        crossoverFrameComplexComponent x (crossoverPositiveTraceEntry d i j).2 := by
  fin_cases d
  · change (Matrix.diagonal fun a ↦ ((x.1 a/2:ℝ):ℂ)) i j=
      (if i=j then (1/2:ℂ) else 0)*(x.1 i:ℂ)
    by_cases h : i=j
    · subst j
      simp [div_eq_mul_inv,mul_comm]
    · simp [h]
  · by_cases h : j < i
    · simp [crossoverPositiveTraceEntry,ginibreFrameShear,crossoverFrameComplexComponent,h]
    · simp [crossoverPositiveTraceEntry,ginibreFrameShear,h]
  · by_cases h : i < j
    · simp [crossoverPositiveTraceEntry,ginibreFrameShear,crossoverFrameComplexComponent,h,
        Matrix.conjTranspose_apply]
    · simp [crossoverPositiveTraceEntry,ginibreFrameShear,Matrix.conjTranspose_apply,h]

def crossoverPositiveWordEntryIndex {k : ℕ} (l : Fin 6) (i j : Fin k) (b : Fin 2) : Fin 2×K[k] :=
  (crossoverPositiveWordSite l,
    crossoverOrientedComponentRealLabel (crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j).2 b)

def crossoverPositiveWordEntryWeight {k : ℕ} (l : Fin 6) (i j : Fin k) (b : Fin 2) : ℂ :=
  let p := crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j
  p.1*crossoverOrientedComponentRealWeight p.2 b

theorem crossoverPositiveFrameWordLetters_eq_real_readout {k : ℕ}
    (z : EuclideanSpace ℝ (Fin 2×K[k+1])) (l : Fin 6) (i j : Fin (k+1)) :
    let A := ginibreFramePairComponentMap k z
    crossoverPositiveFrameWordLetters A.2 A.1 l i j=
      ∑ b : Fin 2,crossoverPositiveWordEntryWeight l i j b*(z (crossoverPositiveWordEntryIndex l i j b):ℂ) := by
  intro A
  let t := crossoverPositiveWordSite l
  let d := crossoverPositiveWordShape l
  let x := ginibreHermitianTangentOfComponents (fun p ↦ z (t,p))
  let W : EuclideanSpace ℝ (K[k+1]×Fin 2) := WithLp.toLp 2 (fun p ↦ z (p.2,p.1))
  let p := crossoverPositiveTraceEntry d i j
  have hT : crossoverPositiveFrameWordLetters A.2 A.1 l i j=
      (![Matrix.diagonal (fun a ↦ ((x.1 a/2:ℝ):ℂ)),ginibreFrameShear x,(ginibreFrameShear x)ᴴ] d) i j := by
    fin_cases l <;> rfl
  have hRead : crossoverFrameComplexComponent x p.2=crossoverAdjacentOrientedReadout (t,p.2) W := rfl
  rw [hT,crossoverPositiveTraceEntry_value,hRead,crossoverAdjacentOrientedReadout_eq_real_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change p.1*(crossoverOrientedComponentRealWeight p.2 b*
    (z (t,crossoverOrientedComponentRealLabel p.2 b):ℂ))=_
  unfold crossoverPositiveWordEntryIndex crossoverPositiveWordEntryWeight
  rw [mul_assoc]

end NHBandPoisson
