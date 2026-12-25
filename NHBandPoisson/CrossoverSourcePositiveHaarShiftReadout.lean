module

public import NHBandPoisson.CrossoverPositiveDefectHaarReadout
public import NHBandPoisson.GinibreFrameSuccessiveClosureEquiv

/-! Source-marked positive integrals transport between the closed Haar
and tangent charts with the same normalization as the scalar likelihood. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "X[" k "," l "]" => (Fin l→HermitianMatrixCoordinates k)

def crossoverSourcePositiveTangentOfFree {k l : ℕ} (y : X[k,l]) : U[k,l] := fun p ↦
  ⟨Fin.snoc (fun i ↦ ginibreHermitianTangentComponent (y i) p)
    (-∑ i, ginibreHermitianTangentComponent (y i) p),by
      change (∑ i, Fin.snoc (fun j ↦ ginibreHermitianTangentComponent (y j) p)
        (-∑ j, ginibreHermitianTangentComponent (y j) p) i)=0
      rw [Fin.sum_univ_castSucc]
      simp⟩

theorem measurable_crossoverSourcePositiveTangentOfFree {k l : ℕ} :
    Measurable (crossoverSourcePositiveTangentOfFree (k := k) (l := l)) := by
  apply measurable_pi_iff.mpr
  intro p
  unfold crossoverSourcePositiveTangentOfFree
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Measurable (fun y : X[k,l] ↦ Fin.snoc (α := fun _ : Fin (l+1) ↦ ℝ) (fun j ↦ ginibreHermitianTangentComponent (y j) p)
      (-∑ j, ginibreHermitianTangentComponent (y j) p) (Fin.last l))
    simp only [Fin.snoc_last]
    exact (Finset.measurable_fun_sum _ fun j _ ↦
      (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable.comp
        (measurable_pi_apply j)).neg
  · change Measurable (fun y : X[k,l] ↦ Fin.snoc (α := fun _ : Fin (l+1) ↦ ℝ) (fun j ↦ ginibreHermitianTangentComponent (y j) p)
      (-∑ j, ginibreHermitianTangentComponent (y j) p) j.castSucc)
    simp only [Fin.snoc_castSucc]
    exact (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable.comp
      (measurable_pi_apply j)

theorem crossoverSourcePositiveTangentOfFree_leftInverse {k l : ℕ} (u : U[k,l]) :
    crossoverSourcePositiveTangentOfFree (ginibreFrameTangentFreeCoordinates u) = u := by
  funext p
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ : Fin (l+1) ↦ ℝ) (fun j ↦ ginibreHermitianTangentComponent (ginibreFrameTangentFreeCoordinates u j) p)
      (-∑ j, ginibreHermitianTangentComponent (ginibreFrameTangentFreeCoordinates u j) p) (Fin.last l) = (u p).val _
    simp only [Fin.snoc_last,ginibreFrameTangentFreeCoordinates,ginibreHermitianTangentComponent_tangentField]
    have h := (u p).property
    change (∑ i, (u p).val i)=0 at h
    rw [Fin.sum_univ_castSucc] at h
    exact (eq_neg_of_add_eq_zero_right h).symm
  · simp only [crossoverSourcePositiveTangentOfFree,Fin.snoc_castSucc,ginibreFrameTangentFreeCoordinates,
      ginibreHermitianTangentComponent_tangentField]

theorem crossoverSourcePositiveTangentOfFree_rightInverse {k l : ℕ} (y : X[k,l]) :
    ginibreFrameTangentFreeCoordinates (crossoverSourcePositiveTangentOfFree y)=y := by
  funext j
  change ginibreHermitianTangentOfComponents (fun p ↦ (crossoverSourcePositiveTangentOfFree y p).val j.castSucc)=y j
  simp only [crossoverSourcePositiveTangentOfFree,Fin.snoc_castSucc,ginibreHermitianTangentOfComponents_component]

def crossoverSourcePositiveHaarChart {k l : ℕ} (u : U[k,l]) : X[k,l] :=
  (ginibreFrameSuccessiveClosure l k (ginibreFrameTangentFreeCoordinates u)).1

def crossoverSourcePositiveHaarChartBack {k l : ℕ} (y : X[k,l]) : U[k,l] :=
  crossoverSourcePositiveTangentOfFree ((ginibreFrameSuccessiveClosureEquiv l k).symm y)

theorem measurable_crossoverSourcePositiveHaarChart {k l : ℕ} :
    Measurable (crossoverSourcePositiveHaarChart (k := k) (l := l)) :=
  (measurable_ginibreFrameSuccessiveClosure _ _).fst.comp measurable_ginibreFrameTangentFreeCoordinates

theorem measurable_crossoverSourcePositiveHaarChartBack {k l : ℕ} :
    Measurable (crossoverSourcePositiveHaarChartBack (k := k) (l := l)) :=
  measurable_crossoverSourcePositiveTangentOfFree.comp (ginibreFrameSuccessiveClosureEquiv _ _).symm.measurable

theorem crossoverSourcePositiveHaarChartBack_leftInverse {k l : ℕ} (u : U[k,l]) :
    crossoverSourcePositiveHaarChartBack (crossoverSourcePositiveHaarChart u)=u := by
  change crossoverSourcePositiveTangentOfFree ((ginibreFrameSuccessiveClosureEquiv l k).symm
    ((ginibreFrameSuccessiveClosureEquiv l k) (ginibreFrameTangentFreeCoordinates u)))=u
  rw [MeasurableEquiv.symm_apply_apply,crossoverSourcePositiveTangentOfFree_leftInverse]

theorem crossoverSourcePositiveHaarChartBack_rightInverse {k l : ℕ} (y : X[k,l]) :
    crossoverSourcePositiveHaarChart (crossoverSourcePositiveHaarChartBack y)=y := by
  change (ginibreFrameSuccessiveClosureEquiv l k) (ginibreFrameTangentFreeCoordinates
    (crossoverSourcePositiveTangentOfFree ((ginibreFrameSuccessiveClosureEquiv l k).symm y)))=y
  rw [crossoverSourcePositiveTangentOfFree_rightInverse,MeasurableEquiv.apply_symm_apply]

theorem crossoverSourcePositiveHaarChartBack_closedTangentField {k l : ℕ} (y : X[k+1,l]) :
    ginibreFrameClosedTangentField (crossoverSourcePositiveHaarChartBack y)=ginibreFrameCloseCoordinates y :=
  congrArg ginibreFrameCloseCoordinates (crossoverSourcePositiveHaarChartBack_rightInverse y)

set_option maxHeartbeats 8500000 in
theorem lintegral_crossoverSourcePositiveHaarChart_mark_eq {k l : ℕ} (W : ℕ) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (F : X[k+1,l]→ℝ≥0∞) (hF : Measurable F) :
    let T := crossoverSourcePositiveHaarChart (k := k+1) (l := l)
    let H := crossoverPositiveClosedHaarWeight (k := k) (n := l) (W:ℝ) q
    let R (u : U[k+1,l]) := ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
    (∫⁻ y, H y*F y) = ginibreFrameTangentFreePartition (k+1) l q W*
      (∫⁻ u, R u*F (T u) ∂ginibreFrameQuadraticTangentMeasure k l q W) := by
  intro T H R
  let ν := ginibreFrameQuadraticTangentMeasure k l q W
  let Z := ginibreFrameTangentFreePartition (k+1) l q W
  have hT : Measurable T := measurable_crossoverSourcePositiveHaarChart
  have hH : Measurable H := measurable_crossoverPositiveClosedHaarWeight W q
  have hR : Measurable R := ((measurable_ginibreFrameExactClosedRemainder q).const_mul _).exp.ennreal_ofReal
  have hLaw : volume.withDensity H = Z • (ν.withDensity R).map T := by
    ext S hS
    rw [withDensity_apply _ hS,Measure.smul_apply,smul_eq_mul,Measure.map_apply hT hS,
      withDensity_apply _ (hT hS)]
    exact lintegral_crossoverPositiveClosedHaarWeight_on_eq_quadratic W hq hδ hδ' hBulk hW hS
  calc
    _ = ∫⁻ y, F y ∂volume.withDensity H := by
      simpa only [Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul volume hH hF).symm
    _ = _ := by
      rw [hLaw,lintegral_smul_measure,smul_eq_mul,lintegral_map hF hT]
      change Z*(∫⁻ u,(F ∘ T) u ∂ν.withDensity R) = Z*(∫⁻ u,(R*(F ∘ T)) u ∂ν)
      rw [lintegral_withDensity_eq_lintegral_mul ν hR (hF.comp hT)]

end NHBandPoisson
