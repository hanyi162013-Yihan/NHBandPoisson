module

public import NHBandPoisson.CrossoverPositiveDefectCombinedMoment
public import NHBandPoisson.CrossoverPositiveDefectChart
public import Mathlib.Topology.Order.Compact

/-! The closing site is erased in the open Gaussian comparison.
If it was retained in the physical sector, its site cost is uniformly
bounded on the retained chart. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem continuous_crossoverPositiveDefectSiteCost (k : ℕ) :
    Continuous (crossoverPositiveDefectSiteCost (k:=k)) := by
  let X := HermitianMatrixCoordinates (k+1)
  let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  let A := crossoverFrameLeftGram (k:=k)
  let B (x : X) : M := (1/3:ℂ) • (1+(2:ℂ) • A x)
  have hT : Continuous (ginibreFrameTriangular (k:=k+1)) := continuous_ginibreFrameTriangular_allRanks
  have hA : Continuous A := hT.matrix_mul hT.matrix_conjTranspose
  have hB : Continuous B := ((continuous_const : Continuous (fun _ : X => (1:M))).add
    (hA.const_smul (2:ℂ))).const_smul (1/3:ℂ)
  have hPos (x : X) : (B x).PosDef := by
    have h₂ : (0:ℂ) < 2 := Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩
    have h₃ : (0:ℂ) < 1/3 := Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (Matrix.PosDef.one.add ((posDef_crossoverFrameLeftGram x).smul h₂)).smul h₃
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha : (A x).det.re ≠ 0 := (Complex.pos_iff.mp (posDef_crossoverFrameLeftGram x).det_pos).1.ne'
  have hb : (B x).det.re ≠ 0 := (Complex.pos_iff.mp (hPos x).det_pos).1.ne'
  have h₁ : ContinuousAt (fun y : X => Real.log (A y).det.re) x :=
    ContinuousAt.comp (f := fun y : X => (A y).det.re) (g := Real.log)
      (Real.continuousAt_log ha) (Complex.continuous_re.comp hA.matrix_det).continuousAt
  have h₂ : ContinuousAt (fun y : X => Real.log (B y).det.re) x :=
    ContinuousAt.comp (f := fun y : X => (B y).det.re) (g := Real.log)
      (Real.continuousAt_log hb) (Complex.continuous_re.comp hB.matrix_det).continuousAt
  exact h₂.sub (h₁.const_mul (2/3))

theorem exists_crossoverPositiveDefectSiteCost_upper_on_ball (k : ℕ) (r : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
      crossoverPositiveDefectSiteCost x ≤ c := by
  let X := HermitianMatrixCoordinates (k+1)
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:X) r).bddAbove_image
    (continuous_crossoverPositiveDefectSiteCost k).continuousOn
  refine ⟨max 0 c,le_max_left _ _,?_⟩
  intro x hx
  exact (hc (mem_image_of_mem _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx))).trans
    (le_max_right _ _)

theorem ginibreFrameCoordinateSize_le_components {k : ℕ} (x : HermitianMatrixCoordinates (k+1))
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ p, |ginibreHermitianTangentComponent x p| ≤ r) :
    ginibreFrameCoordinateSize x ≤ Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*r := by
  apply (sq_le_sq₀ (ginibreFrameCoordinateSize_nonneg _) (by positivity)).mp
  rw [ginibreFrameCoordinateSize_sq,ginibreHermitianFrobeniusSq_eq_component,mul_pow,
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : GinibreHermitianComponent (k+1), r^2 := Finset.sum_le_sum fun p _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h p) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
