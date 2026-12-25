module

public import NHBandPoisson.CrossoverConeWeylDenominator
public import NHBandPoisson.GinibreAlternatingKernelComposition

/-! Gaussian integration of the alternating heat kernel against the
exponential Weyl denominator produces exactly the Weyl drift factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

def crossoverConeGaussianAlternant {k : ℕ} (T : ℝ) (x y : Fin k→ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i)).det

private theorem crossoverGaussianPDF_exp_integral {T : ℝ} (hT : 0<T) (x r : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal x T.toNNReal y*Real.exp (r*y)) volume ∧
    (∫ y,gaussianPDFReal x T.toNNReal y*Real.exp (r*y))=Real.exp (x*r+T*r^2/2) := by
  let v := T.toNNReal
  have hv : v≠0 := ne_of_gt (Real.toNNReal_pos.mpr hT)
  have hI : Integrable (fun y ↦ Real.exp (r*y)) (gaussianReal x v) := integrable_exp_mul_gaussianReal _
  refine ⟨?_,?_⟩
  · rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hI
    simpa only [toReal_gaussianPDF,smul_eq_mul] using hI
  · have h := congrFun (mgf_fun_id_gaussianReal (μ:=x) (v:=v)) r
    rw [show mgf (fun y : ℝ ↦ y) (gaussianReal x v) r =
      (∫ y,Real.exp (r*y) ∂gaussianReal x v) from rfl,integral_gaussianReal_eq_integral_smul hv] at h
    simpa only [v,smul_eq_mul,Real.coe_toNNReal _ hT.le] using h

set_option maxHeartbeats 10500000 in
theorem integral_crossoverConeGaussianAlternant_mul_Weyl {k : ℕ} {T : ℝ} (hT : 0<T)
    (x : Fin k→ℝ) :
    (∫ y : Fin k→ℝ,crossoverConeGaussianAlternant T x y*crossoverConeWeylDenominator y
      ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))) =
        (k.factorial:ℝ)*Real.exp (T*ginibreWeylZeroEnergy k/2)*crossoverConeWeylDenominator x := by
  let ρ (j : Fin k) := (j.val:ℝ)-ginibreWeylFrequencyCenter k
  let f (j : Fin k) (y : ℝ) : ℂ := gaussianPDFReal (x j) T.toNNReal y
  let g (j : Fin k) (y : ℝ) : ℂ := Real.exp (ρ j*y)
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ Real.exp (x i*ρ j+T*(ρ j)^2/2)
  have hI (i j : Fin k) : Integrable (fun y ↦ f i y*g j y) volume := by
    have h := (crossoverGaussianPDF_exp_integral hT (x i) (ρ j)).1
    have hC : Integrable (fun y : ℝ ↦ ((gaussianPDFReal (x i) T.toNNReal y*Real.exp (ρ j*y):ℝ):ℂ))
        volume := h.ofReal
    simpa only [f,g,Complex.ofReal_mul] using hC
  have hEntry (i j : Fin k) : (∫ y,f i y*g j y)=(D i j:ℂ) := by
    simp only [f,g,← Complex.ofReal_mul,integral_complex_ofReal,D,Matrix.of_apply]
    exact congrArg Complex.ofReal (crossoverGaussianPDF_exp_integral hT (x i) (ρ j)).2
  have hMat : (Matrix.of fun i j ↦ ∫ y,f i y*g j y)=D.map Complex.ofReal := by
    ext i j
    exact hEntry i j
  have hD : D.det=Real.exp (T*ginibreWeylZeroEnergy k/2)*crossoverConeWeylDenominator x := by
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ Real.exp (ρ j*x i)
    have he : D=Matrix.of fun i j ↦ Real.exp (T*(ρ j)^2/2)*A i j := by
      ext i j
      simp only [D,A,Matrix.of_apply,← Real.exp_add]
      congr 1
      ring
    have hA : A.det=crossoverConeWeylDenominator x := by
      unfold crossoverConeWeylDenominator
      rw [← Matrix.det_transpose (Matrix.of fun i j : Fin k ↦ Real.exp (ρ i*x j))]
      rfl
    rw [he,Matrix.det_mul_row,hA,← Real.exp_sum]
    congr 2
    rw [ginibreWeylZeroEnergy,Finset.mul_sum,Finset.sum_div]
  have hF (y : Fin k→ℝ) : (Matrix.of fun i j ↦ f j (y i)).det=(crossoverConeGaussianAlternant T x y:ℂ) := by
    unfold crossoverConeGaussianAlternant
    exact (Complex.ofRealHom.map_det (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i))).symm
  have hG (y : Fin k→ℝ) : (Matrix.of fun i j ↦ g j (y i)).det=(crossoverConeWeylDenominator y:ℂ) := by
    unfold crossoverConeWeylDenominator
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin k ↦ Real.exp (ρ i*y j))]
    exact (Complex.ofRealHom.map_det ((Matrix.of fun i j : Fin k ↦ Real.exp (ρ i*y j))ᵀ)).symm
  have h := integral_ginibreAlternatingKernel_comp (volume:Measure ℝ) f g hI
  simp_rw [hF,hG,← Complex.ofReal_mul,integral_complex_ofReal] at h
  rw [hMat,show (D.map Complex.ofReal).det=(D.det:ℂ) from (Complex.ofRealHom.map_det D).symm,hD] at h
  rw [mul_assoc]
  exact_mod_cast h

end NHBandPoisson
