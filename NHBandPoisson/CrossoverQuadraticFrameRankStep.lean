module

public import NHBandPoisson.GinibreFrameHierarchicalCoarea

/-! A rank extension of the exact quadratic frame starts with the
preceding tilted frame, adds an independent log diagonal, and then
integrates a Gaussian shear with its return-density factor. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => Fin l→HermitianMatrixCoordinates k
local notation "Y" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "A" => Fin l→ℝ
local notation "S" => Fin l→Fin k→ℂ

set_option maxHeartbeats 4800000 in
theorem lintegral_ginibreFrameHierarchicalTilt_succ (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance l q W).PosDef) {f : Y→ℝ≥0∞} (hf : Measurable f) :
    let μ (j : ℕ) := (ginibreFrameHierarchicalLaw l q W hK j).withDensity (ginibreFrameHierarchicalDensity l q W j)
    let ρ := ginibreScalarTangentFreeLaw l q W
    let K := ginibreCyclicComplexRowCovariance l q W
    let κ := ginibreFrameConditionedRowKernel (k:=k) K hK
    (∫⁻ y,f y ∂μ (k+1))=∫⁻ x,∫⁻ a,ENNReal.ofReal (ginibreRowConstraintDensityRatio K
      (ginibreFrameClosingRowWeight a x))*(∫⁻ w,f (ginibreFrameRankAssemble x a w) ∂κ (a,x)) ∂ρ ∂μ k := by
  intro μ ρ K κ
  let D (j : ℕ) := ginibreFrameHierarchicalDensity l q W j
  let R (x : X) (a : A) := ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight a x))
  let F (x : X) (a : A) (w : S) := f (ginibreFrameRankAssemble x a w)
  let g (x : X) := ∫⁻ a,R x a*(∫⁻ w,F x a w ∂κ (a,x)) ∂ρ
  let η := ginibreFrameHierarchicalRowKernel (k:=k) q W hK
  have hF : Measurable (fun t : (X×A)×S ↦ F t.1.1 t.1.2 t.2) := hf.comp measurable_ginibreFrameHierarchicalAssemble
  have hR : Measurable (fun t : X×A ↦ R t.1 t.2) :=
    ((measurable_ginibreFrameConstraintDensityRatio K).comp measurable_swap).ennreal_ofReal
  have hG : Measurable (fun t : X×A ↦ R t.1 t.2*∫⁻ w,F t.1 t.2 w ∂κ (t.2,t.1)) :=
    hR.mul (hF.lintegral_kernel_prod_right' (κ:=η))
  have hg : Measurable g := hG.lintegral_prod_right'
  have hD (j : ℕ) : Measurable (D j) := measurable_ginibreFrameHierarchicalDensity q W j
  change (∫⁻ y,f y ∂μ (k+1))=∫⁻ x,g x ∂μ k
  unfold μ
  rw [lintegral_withDensity_eq_lintegral_mul _ (hD (k+1)) hf,
    lintegral_withDensity_eq_lintegral_mul _ (hD k) hg,
    lintegral_ginibreFrameHierarchicalLaw_succ q W hK ((hD (k+1)).mul hf)]
  apply lintegral_congr
  intro x
  have hFin := ginibreFrameHierarchicalDensity_ne_top q W k x
  change (∫⁻ a,∫⁻ w,D (k+1) (ginibreFrameRankAssemble x a w)*F x a w ∂κ (a,x) ∂ρ)=
    D k x*(∫⁻ a,R x a*(∫⁻ w,F x a w ∂κ (a,x)) ∂ρ)
  rw [← lintegral_const_mul' _ _ hFin]
  apply lintegral_congr
  intro a
  rw [← mul_assoc,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hFin ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro w
  rw [show D (k+1) (ginibreFrameRankAssemble x a w)=D k x*R x a from ginibreFrameHierarchicalDensity_assemble q W x a w]

end NHBandPoisson
