module

public import NHBandPoisson.CrossoverConeGaussianAlternant
public import NHBandPoisson.GinibreGaussianDensityConvolution

/-! The alternating Gaussian kernel composes in the time parameter.
Integrating over every permutation sector contributes a factorial. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

private theorem gaussianPDFReal_crossover_composition (s t : ℝ≥0) (hs : 0<s) (ht : 0<t)
    (a b : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal a s y*gaussianPDFReal y t b) volume ∧
    (∫ y,gaussianPDFReal a s y*gaussianPDFReal y t b)=gaussianPDFReal a (s+t) b := by
  let F (y : ℝ) := gaussianPDFReal a s y*gaussianPDFReal y t b
  let G (y : ℝ) := gaussianPDF a s y*gaussianPDF y t b
  have hF (y : ℝ) : G y=ENNReal.ofReal (F y) := by
    change ENNReal.ofReal (gaussianPDFReal a s y)*ENNReal.ofReal (gaussianPDFReal y t b)=_
    exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm
  have hG (y : ℝ) : G (y+a)=gaussianPDF 0 s y*gaussianPDF 0 t (b-a-y) := by
    unfold G gaussianPDF
    congr 2
    · rw [gaussianPDFReal_add,sub_self]
    · rw [gaussianPDFReal_sub,show (0:ℝ)+y=y by simp,gaussianPDFReal_sub]
  have h := lintegral_ginibreGaussianPDF_convolution s t hs ht (b-a)
  have hL : (∫⁻ y,G y)=gaussianPDF a (s+t) b := by
    rw [← lintegral_add_right_eq_self (μ:=(volume:Measure ℝ)) (f:=G) a]
    simp_rw [hG]
    rw [h]
    unfold gaussianPDF
    rw [gaussianPDFReal_sub,zero_add]
  have hm : Measurable F := by
    have h1 : Measurable (fun y : ℝ ↦ gaussianPDFReal a s y) := measurable_gaussianPDFReal _ _
    have h2 : Measurable (fun y : ℝ ↦ gaussianPDFReal y t b) :=
      measurable_uncurry_gaussianPDFReal.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    exact h1.mul h2
  have hp : ∀ᵐ y ∂(volume:Measure ℝ),0≤F y := ae_of_all _ fun y ↦
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  simp_rw [hF] at hL
  have hI : Integrable F volume := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp
    (hL.trans_ne gaussianPDF_lt_top.ne)
  refine ⟨hI,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,hL,toReal_gaussianPDF]

set_option maxHeartbeats 10500000 in
theorem integral_crossoverConeGaussianAlternant_comp {k : ℕ} {S T : ℝ}
    (hS : 0<S) (hT : 0<T) (x z : Fin k→ℝ) :
    (∫ y : Fin k→ℝ,crossoverConeGaussianAlternant S x y*crossoverConeGaussianAlternant T y z
      ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))) =
        (k.factorial:ℝ)*crossoverConeGaussianAlternant (S+T) x z := by
  let f (j : Fin k) (y : ℝ) : ℂ := gaussianPDFReal (x j) S.toNNReal y
  let g (j : Fin k) (y : ℝ) : ℂ := gaussianPDFReal y T.toNNReal (z j)
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ gaussianPDFReal (x i) (S+T).toNNReal (z j)
  have hComp (i j : Fin k) :
      Integrable (fun y ↦ gaussianPDFReal (x i) S.toNNReal y*gaussianPDFReal y T.toNNReal (z j)) volume ∧
      (∫ y,gaussianPDFReal (x i) S.toNNReal y*gaussianPDFReal y T.toNNReal (z j))=D i j := by
    rw [show D i j=gaussianPDFReal (x i) (S.toNNReal+T.toNNReal) (z j) by
      simp only [D,Matrix.of_apply,Real.toNNReal_add hS.le hT.le]]
    exact gaussianPDFReal_crossover_composition S.toNNReal T.toNNReal
      (Real.toNNReal_pos.mpr hS) (Real.toNNReal_pos.mpr hT) (x i) (z j)
  have hI (i j : Fin k) : Integrable (fun y ↦ f i y*g j y) volume := by
    have h : Integrable (fun y : ℝ ↦ ((gaussianPDFReal (x i) S.toNNReal y*
        gaussianPDFReal y T.toNNReal (z j):ℝ):ℂ)) volume := (hComp i j).1.ofReal
    simpa only [f,g,Complex.ofReal_mul] using h
  have hEntry (i j : Fin k) : (∫ y,f i y*g j y)=(D i j:ℂ) := by
    simp only [f,g,← Complex.ofReal_mul,integral_complex_ofReal]
    exact congrArg Complex.ofReal (hComp i j).2
  have hMat : (Matrix.of fun i j ↦ ∫ y,f i y*g j y)=D.map Complex.ofReal := by
    ext i j
    exact hEntry i j
  have hD : D.det=crossoverConeGaussianAlternant (S+T) x z := by
    unfold crossoverConeGaussianAlternant
    rw [← Matrix.det_transpose D]
    rfl
  have hF (y : Fin k→ℝ) : (Matrix.of fun i j ↦ f j (y i)).det=(crossoverConeGaussianAlternant S x y:ℂ) := by
    unfold crossoverConeGaussianAlternant
    exact (Complex.ofRealHom.map_det (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) S.toNNReal (y i))).symm
  have hG (y : Fin k→ℝ) : (Matrix.of fun i j ↦ g j (y i)).det=(crossoverConeGaussianAlternant T y z:ℂ) := by
    unfold crossoverConeGaussianAlternant
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (y j) T.toNNReal (z i))]
    exact (Complex.ofRealHom.map_det ((Matrix.of fun i j : Fin k ↦
      gaussianPDFReal (y j) T.toNNReal (z i))ᵀ)).symm
  have h := integral_ginibreAlternatingKernel_comp (volume:Measure ℝ) f g hI
  simp_rw [hF,hG,← Complex.ofReal_mul,integral_complex_ofReal] at h
  rw [hMat,show (D.map Complex.ofReal).det=(D.det:ℂ) from (Complex.ofRealHom.map_det D).symm,hD] at h
  exact_mod_cast h

end NHBandPoisson
