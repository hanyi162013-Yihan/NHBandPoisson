module

public import NHBandPoisson.CrossoverFrameCouplingError
public import NHBandPoisson.CrossoverRowCouplingLintegral

/-! The summed squared coupling cost stays bounded at each fixed rank,
uniformly in cycle length and the bulk parameter. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates k
local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "B[" k "," n "]" => ((Fin n × Fin k) ⊕ Fin k) × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ B[k,n]
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

set_option maxHeartbeats 6000000 in
theorem exists_lintegral_crossoverHierarchicalFrameCouplingError_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n : ℕ) {q W : ℝ},
      0 ≤ q → q ≤ 1 - δ → 0 < W →
      (∫⁻ x, ENNReal.ofReal (crossoverFrameCouplingError (Real.sqrt W) x)
        ∂crossoverHierarchicalFrameCoupling n q W k) ≤ C := by
  induction k with
  | zero =>
    refine ⟨0, by simp, fun n q W hq hBulk hW ↦ ?_⟩
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun a ↦ Fin.elim0 a.1⟩
    simp [crossoverFrameCouplingError, crossoverFrameCouplingSiteError, crossoverFrameSitePowerSum]
  | succ k ih =>
    obtain ⟨C, hC, hOld⟩ := ih
    let C₀ := ENNReal.ofReal (3 / (2 * δ))
    let C₁ := ENNReal.ofReal ((3 / min (2 / 3 : ℝ) (2 * δ)) * k)
    refine ⟨C₀ + C₁ + C, ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hC⟩, ?_⟩
    intro n q W hq hBulk hW
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let ν := quadraticRingReferenceGaussian q W (n + 1)
    let η := gaussianProperComplex S
    let ρ := crossoverHierarchicalFrameCoupling n q W k
    let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
    let _ : IsProbabilityMeasure η := by unfold η gaussianProperComplex; infer_instance
    let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameCoupling n q W hK k
    let s := Real.sqrt W
    let f (y : U[k+1,n]) := ENNReal.ofReal (crossoverFrameCouplingError s y)
    let g (x : U[k,n]) := ENNReal.ofReal (crossoverFrameCouplingError s x)
    let a := crossoverCoupledFreeDiagonal (n := n)
    let d (v : E[n]) := ENNReal.ofReal
      (W * ∑ i, (v i - crossoverScalarFullIncrements (a v) i) ^ 2)
    let R (x : U[k,n]) (v : E[n]) :=
      gaussianMatrixReadout (gaussianComplexMatrixRealification
        (gaussianConstraintResidual S (ginibreFrameClosingGaussianConstraint (a v) x.1)))
    let r (x : U[k,n]) (v : E[n]) (z : Z[k,n]) :=
      ENNReal.ofReal (W * ∑ j, (z j - R x v z j) ^ 2)
    let step := crossoverHierarchicalFrameCoupledStep (k := k) K
    have hf : Measurable f := (measurable_crossoverFrameCouplingError s).ennreal_ofReal
    have hg : Measurable g := (measurable_crossoverFrameCouplingError s).ennreal_ofReal
    have hs : Measurable step := measurable_crossoverHierarchicalFrameCoupledStep K
    have hr (x : U[k,n]) (v : E[n]) : Measurable (r x v) := by
      have h (j : B[k,n]) : Continuous (fun z : Z[k,n] ↦ (z j - R x v z j) ^ 2) := by
        let e : Z[k,n] →L[ℝ] ℝ := PiLp.proj 2 _ j
        exact ((e - e.comp (R x v)).continuous).pow 2
      exact ((continuous_finsetSum _ (fun j _ ↦ h j)).const_mul W).measurable.ennreal_ofReal
    have hD : (∫⁻ v, d v ∂ν) ≤ C₀ := by
      change (∫⁻ v, ENNReal.ofReal
        (W * ∑ i, (v i - crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal v) i) ^ 2) ∂ν) ≤ _
      rw [lintegral_ofReal_crossoverCoupledFreeDiagonal_sq hq hδ hδ' hBulk hW]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
    have hR (x : U[k,n]) (v : E[n]) : (∫⁻ z, r x v z ∂η) ≤ C₁ :=
      lintegral_ofReal_ginibreFrameFullConditionedRow_coupling_sq_le hq hδ hBulk hW (a v) x.1
    have hInner (x : U[k,n]) (v : E[n]) :
        (∫⁻ z, f (step (x, (v, z))) ∂η) ≤ d v + C₁ + g x := by
      have he (z : Z[k,n]) : f (step (x, (v, z))) = d v + r x v z + g x := by
        unfold f step
        rw [crossoverFrameCouplingError_coupledStep hK, show s ^ 2 = W from Real.sq_sqrt hW.le]
        rw [ENNReal.ofReal_add (by positivity) (crossoverFrameCouplingError_nonneg _ _),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      simp_rw [he]
      rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
      exact add_le_add (add_le_add le_rfl (hR x v)) le_rfl
    rw [crossoverHierarchicalFrameCoupling]
    change (∫⁻ y, f y ∂(ρ.prod (ν.prod η)).map step) ≤ _
    have hFs : Measurable (fun p : U[k,n] × (E[n] × Z[k,n]) ↦ f (step p)) := hf.comp hs
    rw [lintegral_map hf hs, lintegral_prod _ hFs.aemeasurable]
    calc
      _ ≤ ∫⁻ x, ∫⁻ v, d v + C₁ + g x ∂ν ∂ρ := by
        apply lintegral_mono
        intro x
        have hfx : Measurable (fun p : E[n] × Z[k,n] ↦ f (step (x, p))) :=
          (hf.comp hs).comp (measurable_const.prodMk measurable_id)
        change (∫⁻ y, f (step (x, y)) ∂ν.prod η) ≤ ∫⁻ v, d v + C₁ + g x ∂ν
        rw [lintegral_prod _ hfx.aemeasurable]
        exact lintegral_mono fun v ↦ hInner x v
      _ ≤ ∫⁻ x, (C₀ + C₁) + g x ∂ρ := by
        apply lintegral_mono
        intro x
        change (∫⁻ v, d v + C₁ + g x ∂ν) ≤ (C₀ + C₁) + g x
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        exact add_le_add (add_le_add hD le_rfl) le_rfl
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (hOld n hq hBulk hW)

end NHBandPoisson
