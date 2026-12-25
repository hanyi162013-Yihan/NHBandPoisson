module

public import NHBandPoisson.GinibreFrameHierarchicalLaw
public import NHBandPoisson.GinibreFrameRankTangentPartition

/-! The quadratic triangular Haar measure is the hierarchical Gaussian
law tilted by the product of closing-density ratios. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates k)
local notation "D" => (Fin n → ℝ)

theorem measurable_ginibreFrameQuadraticHaarWeight (q W : ℝ) :
    Measurable (ginibreFrameQuadraticHaarWeight (k:=k) (n:=n) q W) := by
  have hH : Measurable (fun x : X ↦ ∑ i, ginibreFrameHaarLogDensity (x i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ continuous_ginibreFrameHaarLogDensity.measurable.comp
      (measurable_pi_apply i)
  have hQ : Measurable (fun x : X ↦ -W*ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates x)) :=
    ((continuous_ginibrePositiveFrameQuadratic q).measurable.comp
      measurable_ginibreFrameCloseCoordinates).const_mul (-W)
  exact ((Real.continuous_exp.measurable.comp hH).mul
    (Real.continuous_exp.measurable.comp hQ)).ennreal_ofReal

theorem lintegral_ginibreFrameQuadraticHaarWeight_eq_hierarchical
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (k : ℕ) {f : (Fin n → HermitianMatrixCoordinates k) → ℝ≥0∞} (hf : Measurable f) :
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    (∫⁻ y, ginibreFrameQuadraticHaarWeight q W y*f y) =
      ginibreFrameTangentFreePartition k n q W *
        ∫⁻ y, ginibreFrameHierarchicalDensity n q W k y*f y ∂ginibreFrameHierarchicalLaw n q W hK k := by
  intro hK
  induction k with
  | zero =>
    have hZ := ginibreFrameTangentFreePartition_mul_coordinateFactor 0 n q W
    rw [card_ginibreHermitianComponent] at hZ
    simp [ginibreFrobeniusCoordinateVolumeFactor] at hZ
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun i ↦ Fin.elim0 i.1⟩
    have hH (y : Fin n → HermitianMatrixCoordinates 0) :
        ginibreFrameQuadraticHaarWeight q W y = 1 := by
      rw [ginibreFrameQuadraticHaarWeight,ginibrePositiveFrameQuadratic_eq_scalar]
      simp [ginibreFrameHaarLogDensity]
    simp only [ginibreFrameHierarchicalDensity,ginibreFrameHierarchicalLaw,hZ,hH,one_mul]
  | succ k ih =>
    let U := Fin n → HermitianMatrixCoordinates k
    let U' := Fin n → HermitianMatrixCoordinates (k+1)
    let T := Fin n → Fin k → ℂ
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := ginibreScalarTangentFreeLaw n q W
    let κ := ginibreFrameConditionedRowKernel (k:=k) K hK
    let η := ginibreFrameHierarchicalRowKernel (k:=k) q W hK
    let c := ginibreScalarTangentPartition n q W *
      ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W)
    let R (x : U) (a : D) := ENNReal.ofReal (ginibreRowConstraintDensityRatio K
      (ginibreFrameClosingRowWeight a x))
    let F (x : U) (a : D) (w : T) := f (ginibreFrameRankAssemble x a w)
    let g (x : U) := ∫⁻ a, R x a * (∫⁻ w, F x a w ∂κ (a,x)) ∂μ
    have hF : Measurable (fun t : (U × D) × T ↦ F t.1.1 t.1.2 t.2) :=
      hf.comp measurable_ginibreFrameHierarchicalAssemble
    have hR : Measurable (fun t : U × D ↦ R t.1 t.2) :=
      ((measurable_ginibreFrameConstraintDensityRatio K).comp measurable_swap).ennreal_ofReal
    have hG : Measurable (fun t : U × D ↦ R t.1 t.2 * ∫⁻ w, F t.1 t.2 w ∂κ (t.2,t.1)) :=
      hR.mul (hF.lintegral_kernel_prod_right' (κ:=η))
    have hg : Measurable g := hG.lintegral_prod_right'
    have hStep (x : U) :
        (∫⁻ a, ∫⁻ w, ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w)*F x a w) =
          c*(ginibreFrameQuadraticHaarWeight q W x*g x) := by
      have hFx : Measurable (fun t : D × T ↦ F x t.1 t.2) :=
        hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [lintegral_ginibreFrameQuadraticHaarWeight_rank_step_diagonal hq hδ hδ' hBulk hW x hFx]
      change ginibreFrameQuadraticHaarWeight q W x *
        ginibreScalarTangentPartition n q W * ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W) *
          g x = _
      unfold c
      ac_rfl
    have hWg : Measurable (fun x : U ↦ ginibreFrameQuadraticHaarWeight q W x*g x) :=
      (measurable_ginibreFrameQuadraticHaarWeight q W).mul hg
    have hT : Measurable (fun y : U' ↦ ginibreFrameHierarchicalDensity n q W (k+1) y*f y) :=
      (measurable_ginibreFrameHierarchicalDensity q W (k+1)).mul hf
    have hTail :
        (∫⁻ y, ginibreFrameHierarchicalDensity n q W (k+1) y*f y
          ∂ginibreFrameHierarchicalLaw n q W hK (k+1)) =
        ∫⁻ x, ginibreFrameHierarchicalDensity n q W k x*g x ∂ginibreFrameHierarchicalLaw n q W hK k := by
      rw [lintegral_ginibreFrameHierarchicalLaw_succ q W hK hT]
      apply lintegral_congr
      intro x
      have hD := ginibreFrameHierarchicalDensity_ne_top q W k x
      change (∫⁻ a, ∫⁻ w, ginibreFrameHierarchicalDensity n q W (k+1)
        (ginibreFrameRankAssemble x a w)*F x a w ∂κ (a,x) ∂μ) =
        ginibreFrameHierarchicalDensity n q W k x*(∫⁻ a, R x a*(∫⁻ w, F x a w ∂κ (a,x)) ∂μ)
      rw [← lintegral_const_mul' _ _ hD]
      apply lintegral_congr
      intro a
      rw [← mul_assoc,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top)]
      apply lintegral_congr
      intro w
      rw [ginibreFrameHierarchicalDensity_assemble]
    have hI : Measurable (fun y : U' ↦ ginibreFrameQuadraticHaarWeight q W y * f y) :=
      (measurable_ginibreFrameQuadraticHaarWeight q W).mul hf
    rw [lintegral_ginibreFrameRankAssemble hI]
    simp_rw [show ∀ (x : U) (a : D) (w : T), f (ginibreFrameRankAssemble x a w)=F x a w from fun _ _ _ ↦ rfl,
      hStep]
    rw [lintegral_const_mul c hWg,ih hg,hTail,
      ginibreFrameTangentFreePartition_rank_step hq hδ hδ' hBulk hW]
    unfold c
    ac_rfl

end NHBandPoisson
