module

public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.GinibreFrameTransferDensityMoments

/-! The exact quadratic positive frame has a finite, strictly positive
normalizer throughout each bounded crossover window. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ginibreFrameQuadraticTangentMeasure_univ_pos {k l : ℕ} (q W : ℝ) :
    0<ginibreFrameQuadraticTangentMeasure k l q W univ := by
  let μ := ginibrePositiveFrameTangentGaussian (k+1) l q W
  let Q := ginibreFrameQuadraticLikelihood (k:=k) (n:=l) q W
  have hQ (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1)) : 0<Q x :=
    mul_pos (ginibreFrameDiagonalJacobian_pos _) (Real.exp_pos _)
  have hMeas : Measurable (fun x ↦ ENNReal.ofReal (Q x)) :=
    (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal
  have hSupport : Function.support (fun x ↦ ENNReal.ofReal (Q x))=univ := by
    ext x
    simp [Function.mem_support,ENNReal.ofReal_ne_zero_iff,hQ x]
  unfold ginibreFrameQuadraticTangentMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_pos_iff_support hMeas,hSupport]
  simp [μ]

theorem exists_ginibreFrameQuadraticTangentMeasure_univ_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ {l : ℕ} {q W : ℝ},0≤q → q≤1-δ → 0<W → (l+1:ℝ)/W≤H →
      ginibreFrameQuadraticTangentMeasure k l q W univ≤C := by
  obtain ⟨C,hC,HC⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le (H:=H) hδ hδ' (k+1) 1
  refine ⟨C,hC,?_⟩
  intro l q W hq hBulk hW hRatio
  let μ := ginibreFrameQuadraticTangentMeasure k l q W
  let F := ginibreFrameQuadraticReadout (k:=k) (n:=l)
  have hF : Measurable F := measurable_ginibreFrameQuadraticReadout
  have hMap := map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical (k:=k) (n:=l) hq hδ hδ' hBulk hW
  have hMass : (μ.map F) univ=μ univ := by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ]
  change μ univ≤C
  rw [← hMass,show μ.map F=_ from hMap,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [pow_one] using HC hq hBulk hW hRatio

end NHBandPoisson
