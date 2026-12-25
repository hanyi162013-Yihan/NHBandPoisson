module

public import NHBandPoisson.GinibreGaussianPolar
public import NHBandPoisson.GinibreScaledWishart
public import NHBandPoisson.GaussianRowArrayTranspose

/-! The positive matrix in the Gaussian polar law has the width-scaled Wishart distribution. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

private theorem circularGaussian_map_complexConjugate (σ : ℝ≥0) :
    (circularGaussian σ).map Complex.conjCLE = circularGaussian σ := by
  let g := gaussianReal 0 σ
  let e : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have he : Measurable e := Complex.equivRealProdCLM.symm.continuous.measurable
  have hf : Measurable f := measurable_id.prodMap measurable_neg
  have heq : (⇑Complex.conjCLE ∘ e) = e ∘ f := by
    funext p
    apply Complex.ext <;> rfl
  change ((g.prod g).map e).map Complex.conjCLE = (g.prod g).map e
  rw [Measure.map_map Complex.conjCLE.continuous.measurable he,heq,← Measure.map_map he hf]
  congr 1
  change (g.prod g).map (Prod.map id Neg.neg) = g.prod g
  rw [← Measure.map_prod_map g g measurable_id measurable_neg,Measure.map_id,
    show g.map Neg.neg = g by simp [g,gaussianReal_map_neg]]

private theorem measurePreserving_circularGaussianRows_conj {k r : ℕ} (σ : ℝ≥0) :
    MeasurePreserving (fun X : Matrix (Fin k) (Fin r) ℂ ↦ X.map (⇑Complex.conjCLE))
      (circularGaussianRowArrayLaw (Fin k) (Fin r) σ)
      (circularGaussianRowArrayLaw (Fin k) (Fin r) σ) := by
  have h : MeasurePreserving (⇑Complex.conjCLE) (circularGaussian σ) (circularGaussian σ) :=
    ⟨Complex.conjCLE.continuous.measurable,circularGaussian_map_complexConjugate σ⟩
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦ h

theorem ginibreScaledWishartLaw_eq_rowGram (w : ℝ≥0) (hw : 0 < w) (r k : ℕ) :
    ginibreScaledWishartLaw w r k =
      (circularGaussianRowArrayLaw (Fin k) (Fin r) (2*w)⁻¹).map complexRowGram := by
  rw [ginibreScaledWishartLaw_eq_gaussianGram w hw]
  let ν := circularGaussianRowArrayLaw (Fin k) (Fin r) (2*w)⁻¹
  let C (X : Matrix (Fin k) (Fin r) ℂ) := X.map (⇑Complex.conjCLE)
  have hC : MeasurePreserving C ν ν := measurePreserving_circularGaussianRows_conj (2*w)⁻¹
  calc
    ν.map complexWishartColumnGram = (ν.map C).map complexWishartColumnGram := by rw [hC.map_eq]
    _ = _ := by
      rw [Measure.map_map continuous_complexWishartColumnGram.measurable hC.measurable]
      congr 1
      funext X
      ext i j
      simp only [Function.comp_apply,C,complexWishartColumnGram,complexRowGram,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,Complex.conjCLE_apply,
        Complex.star_def,Complex.conj_conj]

theorem map_ginibrePolarAssembly_scaledWishart (w : ℝ≥0) (hw : 0 < w) (k : ℕ) :
    ((ginibreScaledWishartLaw w k k).prod (complexUnitaryHaar (Fin k))).map
      ginibrePolarAssembly = circularGaussianRowArrayLaw (Fin k) (Fin k) (2*w)⁻¹ := by
  rw [ginibreScaledWishartLaw_eq_rowGram w hw]
  exact map_ginibrePolarAssembly_eq_gaussianRows _ (inv_ne_zero (mul_ne_zero (by norm_num) hw.ne'))

theorem measurePreserving_ginibrePolarArray {L k : ℕ} (w : ℝ≥0) (hw : 0 < w) :
    MeasurePreserving (fun x : Fin L → Matrix (Fin k) (Fin k) ℂ × ComplexUnitary (Fin k) ↦
      fun i ↦ ginibrePolarAssembly (x i))
      (Measure.pi (fun _ : Fin L ↦
        (ginibreScaledWishartLaw w k k).prod (complexUnitaryHaar (Fin k))))
      (Measure.pi (fun _ : Fin L ↦ circularGaussianRowArrayLaw (Fin k) (Fin k) (2*w)⁻¹)) := by
  exact measurePreserving_pi _ _ fun _ ↦
    ⟨measurable_ginibrePolarAssembly,map_ginibrePolarAssembly_scaledWishart w hw k⟩

def ginibrePolarFlatArray {L k : ℕ}
    (x : Fin L → Matrix (Fin k) (Fin k) ℂ × ComplexUnitary (Fin k)) :
    Fin L × (Fin k × Fin k) → ℂ :=
  fun p ↦ ginibrePolarAssembly (x p.1) p.2.1 p.2.2

theorem measurePreserving_ginibrePolarFlatArray {L k : ℕ} (w : ℝ≥0) (hw : 0 < w) :
    MeasurePreserving (ginibrePolarFlatArray (L := L) (k := k))
      (Measure.pi (fun _ : Fin L ↦
        (ginibreScaledWishartLaw w k k).prod (complexUnitaryHaar (Fin k))))
      (Measure.pi (fun _ : Fin L × (Fin k × Fin k) ↦ circularGaussian (2*w)⁻¹)) := by
  let μ := circularGaussian (2*w)⁻¹
  let e := (Equiv.sigmaEquivProd (Fin k) (Fin k)).symm
  let f := (Equiv.sigmaEquivProd (Fin L) (Fin k × Fin k)).symm
  let E := entryGroupsMeasurableEquiv (X := ℂ) e
  let F := entryGroupsMeasurableEquiv (X := ℂ) f
  have hE := (measurePreserving_entryGroups e μ).symm E
  have hF := (measurePreserving_entryGroups f μ).symm F
  have hSite : MeasurePreserving (fun x : Fin L → Matrix (Fin k) (Fin k) ℂ ↦ fun i ↦ E.symm (x i))
      (Measure.pi (fun _ : Fin L ↦ circularGaussianRowArrayLaw (Fin k) (Fin k) (2*w)⁻¹))
      (Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin k × Fin k ↦ μ))) :=
    measurePreserving_pi _ _ (fun _ ↦ hE)
  exact hF.comp (hSite.comp (measurePreserving_ginibrePolarArray w hw))

end NHBandPoisson
