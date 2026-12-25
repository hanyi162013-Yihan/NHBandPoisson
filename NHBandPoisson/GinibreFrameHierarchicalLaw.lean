module

public import NHBandPoisson.GinibreFrameDiagonalRowIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The rank-by-rank reference law samples an independent additive
diagonal bridge followed by the row conditioned on triangular closure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "Y" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "V" => (Fin n → Fin k → ℂ)
local notation "D" => (Fin n → ℝ)

private theorem isProbabilityMeasure_rankZero (n : ℕ) :
    IsProbabilityMeasure (volume : Measure (Fin n → HermitianMatrixCoordinates 0)) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨by rw [show (volume : Measure (Fin 0 → ℝ))=Measure.pi (fun _ : Fin 0 ↦ volume) from rfl,
      Measure.pi_univ]; simp⟩
  have : IsEmpty (FlagLowerEntry 0) := ⟨fun i ↦ Fin.elim0 i.1⟩
  have : IsProbabilityMeasure (volume : Measure (FlagLowerEntry 0 → ℂ)) :=
    ⟨by rw [show (volume : Measure (FlagLowerEntry 0 → ℂ))=
      Measure.pi (fun _ : FlagLowerEntry 0 ↦ volume) from rfl,Measure.pi_univ]; simp⟩
  have : IsProbabilityMeasure (volume : Measure (HermitianMatrixCoordinates 0)) := by
    change IsProbabilityMeasure ((volume : Measure (Fin 0 → ℝ)).prod
      (volume : Measure (FlagLowerEntry 0 → ℂ)))
    infer_instance
  infer_instance

theorem measurable_ginibreFrameHierarchicalAssemble :
    Measurable (fun t : (X × D) × V ↦ ginibreFrameRankAssemble t.1.1 t.1.2 t.2) :=
  measurePreserving_ginibreFrameRankAssemble.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

def ginibreFrameHierarchicalRowKernel (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    Kernel (X × D) V :=
  (ginibreFrameConditionedRowKernel (ginibreCyclicComplexRowCovariance n q W) hK).comap
    Prod.swap measurable_swap

instance isMarkovKernel_ginibreFrameHierarchicalRowKernel (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    IsMarkovKernel (ginibreFrameHierarchicalRowKernel (k:=k) q W hK) := by
  unfold ginibreFrameHierarchicalRowKernel
  infer_instance

def ginibreFrameHierarchicalLaw (n : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    (k : ℕ) → Measure (Fin n → HermitianMatrixCoordinates k)
  | 0 => volume
  | k+1 => (((ginibreFrameHierarchicalLaw n q W hK k).prod (ginibreScalarTangentFreeLaw n q W)).compProd
      (ginibreFrameHierarchicalRowKernel q W hK)).map
        (fun t ↦ ginibreFrameRankAssemble t.1.1 t.1.2 t.2)

instance isProbabilityMeasure_ginibreFrameHierarchicalLaw (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) (k : ℕ) :
    IsProbabilityMeasure (ginibreFrameHierarchicalLaw n q W hK k) := by
  induction k with
  | zero => exact isProbabilityMeasure_rankZero n
  | succ k ih =>
    rw [ginibreFrameHierarchicalLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_ginibreFrameHierarchicalAssemble (n:=n) (k:=k)).aemeasurable).2 inferInstance

theorem lintegral_ginibreFrameHierarchicalLaw_succ (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    let μ := ginibreFrameHierarchicalLaw n q W hK
    let κ := ginibreFrameConditionedRowKernel (k:=k) (ginibreCyclicComplexRowCovariance n q W) hK
    (∫⁻ y, f y ∂μ (k+1)) = ∫⁻ x, ∫⁻ a,
      (∫⁻ w, f (ginibreFrameRankAssemble x a w) ∂κ (a,x))
        ∂ginibreScalarTangentFreeLaw n q W ∂μ k := by
  intro μ κ
  let g (t : (X × D) × V) := f (ginibreFrameRankAssemble t.1.1 t.1.2 t.2)
  have hg : Measurable g := hf.comp measurable_ginibreFrameHierarchicalAssemble
  let ν := ginibreScalarTangentFreeLaw n q W
  let η := ginibreFrameHierarchicalRowKernel (k:=k) q W hK
  change (∫⁻ y, f y ∂((μ k).prod ν |>.compProd η |>.map
    (fun t ↦ ginibreFrameRankAssemble t.1.1 t.1.2 t.2))) = _
  rw [lintegral_map hf measurable_ginibreFrameHierarchicalAssemble]
  change (∫⁻ t, g t ∂((μ k).prod ν |>.compProd η)) = _
  rw [Measure.lintegral_compProd hg]
  have hG : Measurable (fun s : X × D ↦ ∫⁻ w, g (s,w) ∂η s) :=
    hg.lintegral_kernel_prod_right'
  rw [lintegral_prod _ hG.aemeasurable]
  rfl

def ginibreFrameHierarchicalDensity (n : ℕ) (q W : ℝ) :
    (k : ℕ) → (Fin n → HermitianMatrixCoordinates k) → ℝ≥0∞
  | 0, _ => 1
  | k+1, y =>
      let s := ginibreFrameRankReadout y
      ginibreFrameHierarchicalDensity n q W k s.1 *
        ENNReal.ofReal (ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance n q W)
          (ginibreFrameClosingRowWeight s.2.1 s.1))

theorem measurable_ginibreFrameHierarchicalDensity (q W : ℝ) (k : ℕ) :
    Measurable (ginibreFrameHierarchicalDensity n q W k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let R := ginibreFrameRankReadout (k:=k) (n:=n)
    have hR : Measurable R := measurable_ginibreFrameRankReadout
    exact (ih.comp hR.fst).mul
      (((measurable_ginibreFrameConstraintDensityRatio (ginibreCyclicComplexRowCovariance n q W)).comp
        (hR.snd.fst.prodMk hR.fst)).ennreal_ofReal)

theorem ginibreFrameHierarchicalDensity_assemble (q W : ℝ) (x : X) (a : D) (w : V) :
    ginibreFrameHierarchicalDensity n q W (k+1) (ginibreFrameRankAssemble x a w) =
      ginibreFrameHierarchicalDensity n q W k x *
        ENNReal.ofReal (ginibreRowConstraintDensityRatio (ginibreCyclicComplexRowCovariance n q W)
          (ginibreFrameClosingRowWeight a x)) := by
  simp only [ginibreFrameHierarchicalDensity,ginibreFrameRankReadout_assemble]

theorem ginibreFrameHierarchicalDensity_ne_top (q W : ℝ) (k : ℕ)
    (y : Fin n → HermitianMatrixCoordinates k) :
    ginibreFrameHierarchicalDensity n q W k y≠⊤ := by
  induction k with
  | zero => simp [ginibreFrameHierarchicalDensity]
  | succ k ih =>
    have h := ginibreFrameRankAssemble_readout y
    rw [← h,ginibreFrameHierarchicalDensity_assemble]
    exact ENNReal.mul_ne_top (ih (ginibreFrameRankReadout y).1) ENNReal.ofReal_ne_top

end NHBandPoisson
