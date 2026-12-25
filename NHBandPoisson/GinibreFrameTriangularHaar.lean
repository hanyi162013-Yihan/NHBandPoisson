module

public import NHBandPoisson.GinibreConeBorderDisintegration
public import NHBandPoisson.GinibreFrameGramLastRow

/-! In logarithmic diagonal and shear coordinates the positive cone has its triangular Haar density. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

def ginibreFrameHaarLogDensity {k : ℕ} (x : HermitianMatrixCoordinates k) : ℝ :=
  ∑ i : Fin k, ((k:ℝ)-1-2*(i.val:ℝ))*x.1 i

theorem continuous_ginibreFrameHaarLogDensity {k : ℕ} :
    Continuous (ginibreFrameHaarLogDensity (k:=k)) :=
  continuous_finsetSum _ (fun i _ ↦ ((continuous_apply i).comp continuous_fst).const_mul _)

theorem ginibreFrameHaarLogDensity_splitLast {k : ℕ} (a : ℝ) (z : Fin k → ℂ)
    (x : HermitianMatrixCoordinates k) :
    ginibreFrameHaarLogDensity ((hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))) =
      ginibreFrameHaarLogDensity x+(∑ i, x.1 i)-(k:ℝ)*a := by
  let y := (hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))
  have h := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply (a,(z,x))
  change hermitianLastCoordinateSplitEquiv k y=(a,(z,x)) at h
  rw [hermitianLastCoordinateSplitEquiv_apply] at h
  have ha : y.1 (Fin.last k)=a := congrArg Prod.fst h
  have hx (i : Fin k) : y.1 i.castSucc=x.1 i :=
    congrArg (fun p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ p.2.2.1 i) h
  change ginibreFrameHaarLogDensity y=_
  unfold ginibreFrameHaarLogDensity
  rw [Fin.sum_univ_castSucc,ha,Fin.val_last,Nat.cast_add,Nat.cast_one]
  simp only [Fin.val_castSucc,hx]
  have hSum (i : Fin k) : ((k:ℝ)+1-1-2*(i.val:ℝ))*x.1 i =
      ((k:ℝ)-1-2*(i.val:ℝ))*x.1 i+x.1 i := by ring
  simp_rw [hSum]
  rw [Finset.sum_add_distrib]
  ring

private theorem lintegral_hermitian_last_coordinates_swap {k : ℕ}
    {f : HermitianMatrixCoordinates (k+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y)=∫⁻ x : HermitianMatrixCoordinates k, ∫⁻ z : Fin k → ℂ, ∫⁻ a : ℝ,
      f ((hermitianLastCoordinateSplitEquiv k).symm (a,(z,x))) := by
  let X := HermitianMatrixCoordinates k
  let Z := Fin k → ℂ
  let e := hermitianLastCoordinateSplitEquiv k
  let F (p : ℝ × (Z × X)) := f (e.symm p)
  have hF : Measurable F := hf.comp e.symm.measurable
  have hP : MeasurePreserving e.symm volume volume :=
    (volume_preserving_hermitianLastCoordinateSplitEquiv k).symm e
  rw [← hP.lintegral_comp hf]
  change (∫⁻ p : ℝ × (Z × X), F p)=_
  have hSwap : (∫⁻ p : ℝ × (Z × X), F p)=∫⁻ p : Z × X, ∫⁻ a : ℝ, F (a,p) :=
    lintegral_prod_symm' F hF
  rw [hSwap]
  exact lintegral_prod_symm' _ hF.lintegral_prod_left' 

theorem lintegral_hermitianConeMeasure_eq_ginibreFrameHaar
    (k : ℕ) {f : HermitianMatrixCoordinates k → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂hermitianConeMeasure k) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity y))*
        f (ginibreFrameGramCoordinates y) := by
  induction k with
  | zero =>
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun p ↦ Fin.elim0 p.1⟩
    have hW (x : HermitianMatrixCoordinates 0) : hermitianConeWeight x=1 := by
      have hx : (hermitianMatrixOfCoordinates x).PosDef := by
        have he : hermitianMatrixOfCoordinates x=1 := Subsingleton.elim _ _
        exact he ▸ Matrix.PosDef.one
      simp [hermitianConeWeight,hx]
    simp only [hermitianConeMeasure,lintegral_withDensity_eq_lintegral_mul _
        (measurable_hermitianConeWeight _) hf]
    apply lintegral_congr
    intro y
    have he : ginibreFrameGramCoordinates y=y := Subsingleton.elim _ _
    simp [ginibreFrameHaarLogDensity,he,hW y]
  | succ k ih =>
    let X := HermitianMatrixCoordinates k
    let Y := HermitianMatrixCoordinates (k+1)
    let Z := Fin k → ℂ
    let A (p : X × (Z × ℝ)) := ENNReal.ofReal ((hermitianMatrixOfCoordinates p.1).det.re*
        Real.exp (-(k:ℝ)*p.2.2))*f (ginibreHermitianBorderCoordinates p.1 p.2.1 (Real.exp p.2.2))
    have hA : Measurable A := by
      have hDet : Measurable (fun p : X × (Z × ℝ) ↦ (hermitianMatrixOfCoordinates p.1).det.re) :=
        (Complex.continuous_re.comp (continuous_hermitianMatrixOfCoordinates k).matrix_det).measurable.comp
          measurable_fst
      have ha : Measurable (fun p : X × (Z × ℝ) ↦ p.2.2) := measurable_snd.comp measurable_snd
      exact (hDet.mul (Real.continuous_exp.measurable.comp (ha.const_mul _))).ennreal_ofReal.mul
        (hf.comp (measurable_ginibreHermitianBorderCoordinates.comp
          (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            (Real.continuous_exp.measurable.comp ha)))))
    let G (x : X) := ∫⁻ z : Z, ∫⁻ a : ℝ, A (x,(z,a))
    have hG : Measurable G := by
      have hE : Measurable (fun p : (X × Z) × ℝ ↦ A (p.1.1,(p.1.2,p.2))) :=
        hA.comp MeasurableEquiv.prodAssoc.measurable
      exact (hE.lintegral_prod_right').lintegral_prod_right'
    let F (y : Y) := ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity y))*
      f (ginibreFrameGramCoordinates y)
    have hR := (Real.continuous_exp.comp (continuous_ginibreFrameHaarLogDensity (k:=k+1))).measurable
    have hF : Measurable F := hR.ennreal_ofReal.mul (hf.comp measurable_ginibreFrameGramCoordinates)
    change (∫⁻ x, f x ∂hermitianConeMeasure (k+1))=∫⁻ y, F y
    rw [lintegral_ginibreConeBorder_disintegration hf]
    change (∫⁻ x, G x ∂hermitianConeMeasure k)=∫⁻ y, F y
    rw [ih hG,lintegral_hermitian_last_coordinates_swap hF]
    apply lintegral_congr
    intro x
    unfold G
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro a
    unfold A F
    simp only [ginibreFrameHaarLogDensity_splitLast,ginibreFrameGramCoordinates_splitLast,
      det_re_ginibreFrameGramCoordinates]
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← Real.exp_add]
    ring_nf

end NHBandPoisson
