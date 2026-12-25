module

public import NHBandPoisson.GinibreFrameNormalizedRankIntegral

/-! Integrating a full rank against coordinate volume replaces its
diagonal by the additive bridge and its shear by the conditioned row. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n k : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "V" => (Fin n → Fin k → ℂ)
local notation "D" => (Fin n → ℝ)

def ginibreScalarTangentFreeLaw (n : ℕ) (q W : ℝ) : Measure (Fin n → ℝ) :=
  (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))).map ringFreeIncrements

instance isProbabilityMeasure_ginibreScalarTangentFreeLaw (n : ℕ) (q W : ℝ) :
    IsProbabilityMeasure (ginibreScalarTangentFreeLaw n q W) := by
  unfold ginibreScalarTangentFreeLaw
  exact (Measure.isProbabilityMeasure_map_iff continuous_ringFreeIncrements.measurable.aemeasurable).2 inferInstance

theorem lintegral_ginibreFrameQuadraticHaarWeight_rank_step_diagonal
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (x : X) {f : D × V → ℝ≥0∞} (hf : Measurable f) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let κ := ginibreFrameConditionedRowKernel (k:=k) K hK
    (∫⁻ a, ∫⁻ w, ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w)*f (a,w)) =
      ginibreFrameQuadraticHaarWeight q W x * ginibreScalarTangentPartition n q W *
        ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W) *
        ∫⁻ a, ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight a x)) *
          (∫⁻ w, f (a,w) ∂κ (a,x)) ∂ginibreScalarTangentFreeLaw n q W := by
  intro K hK κ
  let Z := ginibreScalarTangentPartition n q W
  let c := ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W)
  let g (a : D) := ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight a x)) *
    ∫⁻ w, f (a,w) ∂κ (a,x)
  have hParam : Measurable (fun a : D ↦ (a,x)) := measurable_id.prodMk measurable_const
  have hg : Measurable g :=
    ((measurable_ginibreFrameConstraintDensityRatio K).comp hParam).ennreal_ofReal.mul
      (hf.lintegral_kernel_prod_right' (κ:=κ.comap _ hParam))
  obtain ⟨hZ,hZ',hμ⟩ := ginibreScalarTangentFreeLaw_density hq hδ hδ' hBulk hW n
  have hIntegral : (∫⁻ a, ginibreScalarTangentFreeWeight q W a * g a) =
      Z*(∫⁻ a, g a ∂ginibreScalarTangentFreeLaw n q W) := by
    change (ginibreScalarTangentFreeLaw n q W : Measure D)=
      Z⁻¹ • volume.withDensity (ginibreScalarTangentFreeWeight q W) at hμ
    rw [hμ,lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hZ hZ',one_mul,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreScalarTangentFreeWeight q W) hg]
    rfl
  change _ = ginibreFrameQuadraticHaarWeight q W x * Z * c *
    (∫⁻ a, g a ∂ginibreScalarTangentFreeLaw n q W)
  calc
    _ = ∫⁻ a, (ginibreFrameQuadraticHaarWeight q W x*c) *
        (ginibreScalarTangentFreeWeight q W a*g a) := by
      apply lintegral_congr
      intro a
      have hF : Measurable (fun w : V ↦ f (a,w)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_ginibreFrameQuadraticHaarWeight_rank_step_kernel hq hδ hδ' hBulk hW a x hF]
      dsimp only [g,c,κ]
      ac_rfl
    _ = _ := by
      have hG : Measurable (fun a ↦ ginibreScalarTangentFreeWeight q W a*g a) :=
        (measurable_ginibreScalarTangentFreeWeight q W).mul hg
      rw [lintegral_const_mul _ hG,hIntegral]
      ac_rfl

end NHBandPoisson
