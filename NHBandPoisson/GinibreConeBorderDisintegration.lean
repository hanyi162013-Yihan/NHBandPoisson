module

public import NHBandPoisson.GinibreConeBorderFibre

/-! Integration on the positive cone can proceed by its final logarithmic pivot and row. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)
local notation "V" => (Fin k → ℂ)

theorem measurable_ginibreHermitianBorderCoordinates :
    Measurable (fun p : X × (V × ℝ) ↦ ginibreHermitianBorderCoordinates p.1 p.2.1 p.2.2) := by
  unfold ginibreHermitianBorderCoordinates
  apply (hermitianLastCoordinateSplitEquiv k).symm.measurable.comp
  have hC : Measurable (fun p : X × (V × ℝ) ↦ hermitianMatrixOfCoordinates p.1) :=
    (continuous_hermitianMatrixOfCoordinates k).measurable.comp measurable_fst
  have hz : Measurable (fun p : X × (V × ℝ) ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hW : Measurable (fun p : X × (V × ℝ) ↦ hermitianMatrixOfCoordinates p.1 *ᵥ p.2.1) := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.measurable_fun_sum _ (fun j _ ↦
      (hC.eval_matrix (i:=i) (j:=j)).mul ((measurable_pi_apply j).comp hz))
  have hQ : Measurable (fun p : X × (V × ℝ) ↦
      (star p.2.1 ⬝ᵥ hermitianMatrixOfCoordinates p.1 *ᵥ p.2.1).re) := by
    apply Complex.continuous_re.measurable.comp
    unfold dotProduct
    apply Finset.measurable_fun_sum
    intro i _
    have hzi := (measurable_pi_apply i).comp hz
    have hwi := (measurable_pi_apply i).comp hW
    exact (Complex.continuous_conj.measurable.comp hzi).mul hwi
  exact ((measurable_snd.comp measurable_snd).add hQ).prodMk (hW.prodMk measurable_fst)

theorem lintegral_ginibreConeBorder_disintegration {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Y, f y ∂hermitianConeMeasure (k+1)) =
      ∫⁻ x : X, (∫⁻ z : V, ∫⁻ a : ℝ,
        ENNReal.ofReal ((hermitianMatrixOfCoordinates x).det.re*Real.exp (-(k:ℝ)*a)) *
          f (ginibreHermitianBorderCoordinates x z (Real.exp a))) ∂hermitianConeMeasure k := by
  let e := hermitianLastCoordinateSplitEquiv k
  let G (y : Y) := hermitianConeWeight y*f y
  have hG : Measurable G := (measurable_hermitianConeWeight _).mul hf
  let F (p : ℝ × (V × X)) := G (e.symm p)
  have hF : Measurable F := hG.comp e.symm.measurable
  have hP : MeasurePreserving e.symm volume volume :=
    (volume_preserving_hermitianLastCoordinateSplitEquiv k).symm e
  have hSwap₁ : (∫⁻ p : ℝ × (V × X), F p) =
      ∫⁻ p : V × X, ∫⁻ u : ℝ, F (u,p) :=
    lintegral_prod_symm' F hF
  have hSwap₂ : (∫⁻ p : V × X, ∫⁻ u : ℝ, F (u,p)) =
      ∫⁻ x : X, ∫⁻ w : V, ∫⁻ u : ℝ, F (u,(w,x)) := by
    have hM : Measurable (fun p : V × X ↦ ∫⁻ u : ℝ, F (u,p)) := hF.lintegral_prod_left'
    exact lintegral_prod_symm' _ hM
  rw [hermitianConeMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight _) hf]
  change (∫⁻ y, G y)=_
  rw [← hP.lintegral_comp hG]
  change (∫⁻ p : ℝ × (V × X), F p)=_
  rw [hSwap₁,hSwap₂]
  simp_rw [show ∀ x : X, (∫⁻ w : V, ∫⁻ u : ℝ, F (u,(w,x))) =
      hermitianConeWeight x * ∫⁻ z : V, ∫⁻ a : ℝ,
          ENNReal.ofReal ((hermitianMatrixOfCoordinates x).det.re*Real.exp (-(k:ℝ)*a)) *
            f (ginibreHermitianBorderCoordinates x z (Real.exp a)) from
    fun x ↦ lintegral_ginibreConeBorder_fibre x hf]
  let H (p : X × (V × ℝ)) := ENNReal.ofReal
      ((hermitianMatrixOfCoordinates p.1).det.re*Real.exp (-(k:ℝ)*p.2.2)) *
    f (ginibreHermitianBorderCoordinates p.1 p.2.1 (Real.exp p.2.2))
  have hDet : Measurable (fun p : X × (V × ℝ) ↦ (hermitianMatrixOfCoordinates p.1).det.re) :=
    (Complex.continuous_re.comp (continuous_hermitianMatrixOfCoordinates k).matrix_det).measurable.comp
      measurable_fst
  have ha : Measurable (fun p : X × (V × ℝ) ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hH : Measurable H := (hDet.mul (Real.continuous_exp.measurable.comp (ha.const_mul _))).ennreal_ofReal.mul
    (hf.comp (measurable_ginibreHermitianBorderCoordinates.comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (Real.continuous_exp.measurable.comp ha)))))
  have hM : Measurable (fun x : X ↦ ∫⁻ z : V, ∫⁻ a : ℝ, H (x,(z,a))) := by
    have hE : Measurable (fun p : (X × V) × ℝ ↦ H (p.1.1,(p.1.2,p.2))) :=
      hH.comp (MeasurableEquiv.prodAssoc.measurable)
    exact (hE.lintegral_prod_right').lintegral_prod_right'
  rw [hermitianConeMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight _) hM]
  rfl

end NHBandPoisson
