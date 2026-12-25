module

public import NHBandPoisson.GinibreFrameFullConditionedRow
public import NHBandPoisson.GinibreDisjointIntervalExponential

/-! The interval mean and exponential estimates hold uniformly for
each frozen shear row under the exact hierarchical kernel. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "D" => Fin n → ℝ
local notation "X" => Fin n → HermitianMatrixCoordinates k
local notation "H" => EuclideanSpace ℝ (I × Fin 2)
local notation "E" => EuclideanSpace ℝ (J × (I × Fin 2))

def ginibreFrameFrozenIntervalWeight (a : D) (x : X) (i : J) : H →L[ℝ] H :=
  gaussianMatrixReadout (gaussianComplexMatrixRealification (ginibreFrameClosingRowWeight a x i))

def ginibreFrameFrozenIntervalSupport (a : D) (x : X) (j : ℕ) : E → ℝ :=
  ginibreLinearSupport (ginibreDisjointIntervalVectors
    (ginibreFrameFrozenIntervalWeight a x) (ginibreCutIntervals (n+1)) j)

theorem exists_integral_exp_ginibreFrameFrozenIntervalSupport_le (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {n : ℕ} {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
      (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) (j : ℕ),
      let b := 3/(2*min (2/3:ℝ) (2*δ)*W)
      let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
      let μ := ginibreFrameConditionedRowKernel (ginibreCyclicComplexRowCovariance n q W) hK (a,x)
      let F := ginibreFrameFrozenIntervalSupport a x j ∘ ginibreFrameFullConditionedRowSiteReadout a x
      Integrable F μ ∧ ∀ {t : ℝ}, 0≤t →
        Integrable (fun w ↦ Real.exp (t*F w)) μ ∧
          (∫ w, Real.exp (t*F w) ∂μ)≤
            Real.exp (C*t*j*Real.sqrt ((n+1:ℝ)*b)+(Real.pi^2/8)*t^2*((n+1:ℝ)*b)) := by
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_ginibreDisjointCutIntervalSupport_le
    (U:=Fin k × Fin 2) (V:=EuclideanSpace ℝ (Fin k × Fin 2))
  refine ⟨C,hC,?_⟩
  intro n q δ W hq hδ hBulk hW a x j b hK μ F
  let Space := EuclideanSpace ℝ (Fin (n+1) × (Fin k × Fin 2))
  let f := ginibreFrameFrozenIntervalSupport a x j
  let R := ginibreFrameFullConditionedRowSiteReadout a x
  let v := b.toNNReal
  have hb : 0<b := by unfold b; positivity
  have hv : 0<v := Real.toNNReal_pos.mpr hb
  have hV : (v:ℝ)=b := Real.coe_toNNReal _ hb.le
  obtain ⟨S,hS,hCov,hMap⟩ :=
    exists_map_ginibreFrameFullConditionedRowSiteReadout_covariance hq hδ hBulk hW a x
  have hMin : 0<min (2/3:ℝ) (2*δ) := by positivity
  have hEq : 3/(min (2/3:ℝ) (2*δ)*W)/2=b := by
    unfold b
    field_simp [hW.ne',hMin.ne']
  rw [hEq,← hV] at hCov
  change μ.map R=multivariateGaussian (0:Space) S at hMap
  have hR : Measurable R := (euclideanCoordinateReadout _).continuous.measurable.comp
    (measurable_ginibreFrameFullConditionedRowReadout a x)
  have h := hExp (Nat.succ_pos n) hv hS hCov (ginibreFrameFrozenIntervalWeight a x) j
  have hI : Integrable f (μ.map R) := by rw [hMap]; exact h.1
  refine ⟨hI.comp_measurable hR,?_⟩
  intro t ht
  let g (z : Space) := Real.exp (t*f z)
  have hG : Integrable g (μ.map R) := by rw [hMap]; exact (h.2 ht).1
  refine ⟨hG.comp_measurable hR,?_⟩
  change (∫ w, g (R w) ∂μ)≤_
  rw [← integral_map hR.aemeasurable hG.aestronglyMeasurable,hMap]
  have hM := (h.2 ht).2
  rw [hV] at hM
  change (∫ z, g z ∂multivariateGaussian (0:Space) S) ≤
    Real.exp (C*t*j*Real.sqrt (((n+1:ℕ):ℝ)*b)+(Real.pi^2/8)*t^2*(((n+1:ℕ):ℝ)*b)) at hM
  rw [Nat.cast_succ] at hM
  exact hM

end NHBandPoisson
