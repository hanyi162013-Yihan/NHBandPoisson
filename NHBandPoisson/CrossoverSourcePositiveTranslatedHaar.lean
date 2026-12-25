module

public import NHBandPoisson.CrossoverSourcePositiveHaarShiftReadout
public import NHBandPoisson.CrossoverPositiveDefectUnion
public import NHBandPoisson.CrossoverSourcePositiveDefectTaper
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable

/-! The actual translated Schur source on Haar coordinates has the
closed tangent likelihood as its exact pullback, on every collar sector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "X[" k "," l "]" => (Fin l→HermitianMatrixCoordinates k)

def crossoverSourcePositiveTranslatedWeight {k l : ℕ} (W : ℝ) (a : ℂ) (C : M[k+1]) (u : U[k+1,l]) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W*(ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-‖a‖^2*ginibreRingPhysicalSchurCost u 1)))

set_option maxHeartbeats 7500000 in
theorem measurable_crossoverSourcePositiveTranslatedWeight {k l : ℕ} (W : ℝ) (a : ℂ) (C : M[k+1]) :
    Measurable (crossoverSourcePositiveTranslatedWeight (l := l) W a C) := by
  let F (p : U[k+1,l] × M[k+1]) := ginibreRingPhysicalSchurCost p.1 p.2
  have hF : Measurable F := measurable_ginibreRingPhysicalSchurCost (k := k) (l := l)
  have h (A : M[k+1]) : Measurable (fun u : U[k+1,l] ↦ ginibreRingPhysicalSchurCost u A) := by
    let P (u : U[k+1,l]) : U[k+1,l] × M[k+1] := (u,A)
    have hP : Measurable P := measurable_id.prodMk measurable_const
    have hCompose : Measurable (F ∘ P) := hF.comp hP
    exact hCompose
  let A := a • (1:M[k+1])+C
  have hGap : Measurable (fun u : U[k+1,l] ↦ ginibreRingPhysicalSchurCost u A-‖a‖^2*ginibreRingPhysicalSchurCost u 1) :=
    (h A).sub ((h 1).const_mul (‖a‖^2))
  exact (hGap.const_mul (-W)).exp.ennreal_ofReal

def crossoverSourcePositiveTranslatedHaarWeight {k l : ℕ} (W : ℝ) (a : ℂ) (C : M[k+1]) (y : X[k+1,l]) : ℝ≥0∞ :=
  crossoverPositiveClosedHaarWeight W (‖a‖^2) y*
    crossoverSourcePositiveTranslatedWeight W a C (crossoverSourcePositiveHaarChartBack y)

theorem measurable_crossoverSourcePositiveTranslatedHaarWeight {k l W : ℕ} (a : ℂ) (C : M[k+1]) :
    Measurable (crossoverSourcePositiveTranslatedHaarWeight (l := l) (W:ℝ) a C) :=
  (measurable_crossoverPositiveClosedHaarWeight W (‖a‖^2)).mul
    ((measurable_crossoverSourcePositiveTranslatedWeight W a C).comp measurable_crossoverSourcePositiveHaarChartBack)

theorem crossoverSourcePositiveTranslatedHaarWeight_eq_exp {k l : ℕ} (W : ℝ) (a : ℂ) (C : M[k+1]) (y : X[k+1,l]) :
    let u := crossoverSourcePositiveHaarChartBack y
    let f := ginibreFrameClosedTangentField u
    let e := finRotate (l+1)
    let q := ‖a‖^2
    crossoverSourcePositiveTranslatedHaarWeight W a C y = ENNReal.ofReal (Real.exp
      ((∑ i, ginibreFrameHaarLogDensity (y i))-W*((∑ i, ginibreFramePairAction q (f i,f (e.symm i)))+
        (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1)))) := by
  intro u f e q
  unfold crossoverSourcePositiveTranslatedHaarWeight crossoverSourcePositiveTranslatedWeight crossoverPositiveClosedHaarWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  have hf : ginibreFrameCloseCoordinates y=f := (crossoverSourcePositiveHaarChartBack_closedTangentField y).symm
  rw [hf,sum_crossoverPositivePairAction]
  congr 2
  ring

theorem lintegral_crossoverSourcePositiveTranslatedHaar_on_eq {k l : ℕ} (W : ℕ)
    (a : ℂ) (C : M[k+1]) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 0<W) {S : Set X[k+1,l]} (hS : MeasurableSet S) :
    let q := ‖a‖^2
    let T := crossoverSourcePositiveHaarChart (k := k+1) (l := l)
    (∫⁻ y in S, crossoverSourcePositiveTranslatedHaarWeight (W:ℝ) a C y) =
      ginibreFrameTangentFreePartition (k+1) l q W*
      (∫⁻ u in T ⁻¹' S, ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))*
        crossoverSourcePositiveTranslatedWeight (W:ℝ) a C u ∂ginibreFrameQuadraticTangentMeasure k l q W) := by
  intro q T
  let E (y : X[k+1,l]) := crossoverSourcePositiveTranslatedWeight (W:ℝ) a C (crossoverSourcePositiveHaarChartBack y)
  have hE : Measurable E := (measurable_crossoverSourcePositiveTranslatedWeight W a C).comp
    measurable_crossoverSourcePositiveHaarChartBack
  have h := lintegral_crossoverSourcePositiveHaarChart_mark_eq W (sq_nonneg ‖a‖) hδ hδ' hBulk hW
    (S.indicator E) (hE.indicator hS)
  let H := crossoverPositiveClosedHaarWeight (k := k) (n := l) (W:ℝ) q
  let R (u : U[k+1,l]) := ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
  let Y (u : U[k+1,l]) := crossoverSourcePositiveTranslatedWeight (W:ℝ) a C u
  have hL (y : X[k+1,l]) : H y*(S.indicator E) y = S.indicator (fun y ↦ H y*E y) y := by
    by_cases hy : y∈S <;> simp [hy]
  have hR (u : U[k+1,l]) : R u*(S.indicator E) (T u) = (T ⁻¹' S).indicator (fun u ↦ R u*Y u) u := by
    have hY : E (T u)=Y u := by unfold E T Y; rw [crossoverSourcePositiveHaarChartBack_leftInverse]
    by_cases hh : u∈T ⁻¹' S
    · have hh' : T u∈S := hh
      simp only [indicator_of_mem hh,indicator_of_mem hh',hY]
    · have hh' : T u∉S := hh
      simp only [indicator_of_notMem hh,indicator_of_notMem hh',mul_zero]
  change (∫⁻ y,H y*S.indicator E y) = _*(∫⁻ u,R u*S.indicator E (T u) ∂_) at h
  have hT : MeasurableSet (T ⁻¹' S) := measurable_crossoverSourcePositiveHaarChart hS
  rw [← lintegral_indicator hS,← lintegral_indicator hT]
  simp only [hL,hR] at h
  change (∫⁻ y,S.indicator (fun y ↦ H y*E y) y) = ginibreFrameTangentFreePartition (k+1) l q W*
    (∫⁻ u,(T ⁻¹' S).indicator (fun u ↦ R u*Y u) u ∂ginibreFrameQuadraticTangentMeasure k l q W)
  exact h

def crossoverSourcePositiveDefectCollarSet {k l : ℕ} (ρ : ℝ) (m : ℕ) (y : X[k+1,l]) : Finset (Fin (l+1)) :=
  Finset.univ.filter fun i ↦ crossoverSourcePositiveDefectTaper (finRotate (l+1)) (crossoverPositiveDefectSet ρ y) m i<1

theorem measurableSet_crossoverSourcePositiveDefectCollarSector {k l : ℕ} (ρ : ℝ) (m : ℕ) (D : Finset (Fin (l+1))) :
    MeasurableSet {y : X[k+1,l] | crossoverSourcePositiveDefectCollarSet ρ m y=D} := by
  let f (E : Finset (Fin (l+1))) := Finset.univ.filter
    fun i ↦ crossoverSourcePositiveDefectTaper (finRotate (l+1)) E m i<1
  have he : {y : X[k+1,l] | crossoverSourcePositiveDefectCollarSet ρ m y=D} =
      ⋃ E : Finset (Fin (l+1)), if f E=D then {y | crossoverPositiveDefectSet ρ y=E} else ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,crossoverSourcePositiveDefectCollarSet]
    constructor
    · intro h
      exact ⟨crossoverPositiveDefectSet ρ y,by rw [ite_eq_left h]; rfl⟩
    · rintro ⟨E,h⟩
      by_cases hE : f E=D
      · rw [ite_eq_left hE] at h
        change crossoverPositiveDefectSet ρ y=E at h
        exact (congrArg f h).trans hE
      · rw [ite_eq_right hE] at h
        exact False.elim h
  rw [he]
  apply MeasurableSet.iUnion
  intro E
  by_cases hE : f E=D
  · rw [ite_eq_left hE]
    exact measurableSet_crossoverPositiveDefectSector ρ E
  · rw [ite_eq_right hE]
    exact MeasurableSet.empty

end NHBandPoisson
