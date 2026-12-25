module

public import NHBandPoisson.GinibreFrameAdditiveClosure
public import NHBandPoisson.PeriodicCenteredEigenlineLaw

/-! The normalized tangent Gaussian has the exact quadratic density in free coordinates. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "Y" => (Fin (n+1) → HermitianMatrixCoordinates k)
local notation "K" => GinibreHermitianComponent k
local notation "R" => (K → RingIncrements (n+1))

theorem continuous_ginibrePositiveFrameQuadratic (q : ℝ) :
    Continuous (ginibrePositiveFrameQuadratic (k:=k) (L:=n+1) q) := by
  have he : ginibrePositiveFrameQuadratic (k:=k) (L:=n+1) q =
      fun y : Y ↦ ∑ p : K, quadraticRingEnergy q (fun i ↦ ginibreHermitianTangentComponent (y i) p) :=
    funext (ginibrePositiveFrameQuadratic_eq_scalar q)
  rw [he]
  apply continuous_finsetSum
  intro p _
  let L := (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap
  have h (i : Fin (n+1)) : Continuous (fun y : Y ↦ ginibreHermitianTangentComponent (y i) p) :=
    L.continuous.comp (continuous_apply i)
  simp only [quadraticRingEnergy_eq]
  fun_prop (disch := assumption)

def ginibreFrameTangentFreeWeight (q W : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibreFrameAdditiveCloseCoordinates x)))

theorem measurable_ginibreFrameTangentFreeWeight (q W : ℝ) :
    Measurable (ginibreFrameTangentFreeWeight (k:=k) (n:=n) q W) :=
  (Real.continuous_exp.comp (((continuous_ginibrePositiveFrameQuadratic q).comp
    continuous_ginibreFrameAdditiveCloseCoordinates).const_mul (-W))).measurable.ennreal_ofReal

def ginibreFrameTangentFreePartition (k n : ℕ) (q W : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → HermitianMatrixCoordinates k, ginibreFrameTangentFreeWeight q W x

theorem ginibreFrameTangentFreeDensity {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let Z := ginibreFrameTangentFreePartition k n q W
    Z≠0 ∧ Z≠⊤ ∧ (ginibrePositiveFrameTangentGaussian k n q W).map ginibreFrameTangentFreeCoordinates =
      Z⁻¹ • (volume : Measure X).withDensity (ginibreFrameTangentFreeWeight q W) := by
  intro Z
  let μ := Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)
  let F := ginibreFrameTangentFreeCoordinates (k:=k) (n:=n)
  let c := (ginibreFrobeniusCoordinateVolumeFactor k)^n
  let g := ginibreFrameTangentFreeWeight (k:=k) (n:=n) q W
  have hF : MeasurePreserving F μ (c • (volume : Measure X)) :=
    ⟨measurable_ginibreFrameTangentFreeCoordinates,map_ginibreFrameTangentFreeCoordinates_pinned⟩
  have hg : Measurable g := measurable_ginibreFrameTangentFreeWeight q W
  obtain ⟨b,hb₀,hb₁,hLaw⟩ := exists_ginibrePositiveFrameTangentGaussian_eq_density
    (k:=k) (n:=n) hq hδ hδ' hBulk hW
  have hEq (x : R) : g (F x)=ENNReal.ofReal
      (Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x))) := by
    unfold g ginibreFrameTangentFreeWeight F
    rw [ginibreFrameAdditiveCloseCoordinates_tangent]
  have hMap : (ginibrePositiveFrameTangentGaussian k n q W).map F =
      (b*c) • (volume : Measure X).withDensity g := by
    rw [hLaw]
    simp_rw [← hEq]
    change (b • μ.withDensity (g ∘ F)).map F=_
    rw [Measure.map_smul _ hF.measurable.aemeasurable,
      map_withDensity_comp_of_measurePreserving hF hg,withDensity_smul_measure,smul_smul]
  have hZ : 1=(b*c)*Z := by
    have h := congrArg (fun m : Measure X ↦ m Set.univ) hMap
    rw [Measure.map_apply hF.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ,
      Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hc₀ : c≠0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have hc₁ : c≠⊤ := ENNReal.pow_ne_top (ginibreFrobeniusCoordinateVolumeFactor_ne_top k)
  have hbc₀ : b*c≠0 := mul_ne_zero hb₀ hc₀
  have hbc₁ : b*c≠⊤ := ENNReal.mul_ne_top hb₁ hc₁
  have h := congrArg (fun a : ℝ≥0∞ ↦ (b*c)⁻¹*a) hZ
  rw [mul_one,← mul_assoc,ENNReal.inv_mul_cancel hbc₀ hbc₁,one_mul] at h
  have hZ₀ : Z≠0 := h ▸ (ENNReal.inv_ne_zero.mpr hbc₁)
  have hZ₁ : Z≠⊤ := h ▸ (ENNReal.inv_ne_top.mpr hbc₀)
  refine ⟨hZ₀,hZ₁,?_⟩
  rw [hMap,← h,inv_inv]

end NHBandPoisson
