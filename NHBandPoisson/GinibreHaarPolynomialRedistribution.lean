module

public import NHBandPoisson.GinibreFiniteExponentialIntegral
public import NHBandPoisson.GinibreHaarSpectralPath

/-! Haar invariance continues to the positive part of the spectral path for polynomial insertions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {L k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "Site" => Fin L

abbrev GinibrePolarVariable (L k : ℕ) := Bool × (Fin L × (Fin k × Fin k))

def ginibrePolarPolynomialValues (A B : Site → M) : GinibrePolarVariable L k → ℂ :=
  fun p ↦ if p.1 then A p.2.1 p.2.2.1 p.2.2.2 else B p.2.1 p.2.2.1 p.2.2.2

private theorem ginibreHaarSpectralPath_neg_parameter (V : U) (h : Fin k → ℝ) (s : ℂ) :
    ginibreHaarSpectralPath V h (-s) = ginibreHaarSpectralPath V (fun i ↦ -h i) s := by
  simp [ginibreHaarSpectralPath,neg_mul,mul_neg]

private theorem ginibreFiniteExponentialSum_matrixEntry
    {Ω : Type*} [TopologicalSpace Ω] (A B : Ω → M)
    (hA : Continuous A) (hB : Continuous B) (V : U) (h : Fin k → ℝ) (i j : Fin k) :
    GinibreFiniteExponentialSum (fun s ω ↦ (A ω * ginibreHaarSpectralPath V h s * B ω) i j) := by
  have hEq : (fun s ω ↦ (A ω * ginibreHaarSpectralPath V h s * B ω) i j) =
      fun s ω ↦ ∑ p : Fin k, Complex.exp (s*(h p:ℂ))*
        ((A ω*V.val) i p * (V.valᴴ*B ω) p j) := by
    funext s ω
    rw [ginibreHaarSpectralPath_eq_mul]
    have hAssoc : A ω * (V.val * Matrix.diagonal (fun p ↦ Complex.exp (s*(h p:ℂ))) * V.valᴴ) * B ω =
        ((A ω*V.val) * Matrix.diagonal (fun p ↦ Complex.exp (s*(h p:ℂ)))) * (V.valᴴ*B ω) := by
      simp only [Matrix.mul_assoc]
    rw [hAssoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.mul_diagonal]
    ring
  rw [hEq]
  exact GinibreFiniteExponentialSum.of_fintype h
    (fun p ω ↦ (A ω*V.val) i p * (V.valᴴ*B ω) p j)
    (fun p ↦ ((hA.matrix_mul continuous_const).matrix_elem i p).mul
      ((continuous_const.matrix_mul hB).matrix_elem p j))

set_option maxHeartbeats 3200000 in
/-- The two formal polar arguments can be translated together through a complex exponential path. -/
theorem integral_ginibrePolarPolynomial_spectralPath
    (T : Site → M) (V : Site → U) (h : Site → Fin k → ℝ)
    (P : MvPolynomial (GinibrePolarVariable L k) ℂ) (s : ℂ) :
    let μ := Measure.pi (fun _ : Site ↦ complexUnitaryHaar (Fin k))
    (∫ X : Site → U, MvPolynomial.eval
      (ginibrePolarPolynomialValues
        (fun i ↦ T i*ginibreHaarSpectralPath (V i) (h i) s*(X i).val)
        (fun i ↦ (X i).valᴴ*ginibreHaarSpectralPath (V i) (h i) (-s)*T i)) P ∂μ) =
    ∫ X : Site → U, MvPolynomial.eval
      (ginibrePolarPolynomialValues (fun i ↦ T i*(X i).val) (fun i ↦ (X i).valᴴ*T i)) P ∂μ := by
  intro μ
  let Ω := Site → U
  let F (s : ℂ) (X : Ω) : GinibrePolarVariable L k → ℂ :=
    ginibrePolarPolynomialValues
      (fun i ↦ T i*ginibreHaarSpectralPath (V i) (h i) s*(X i).val)
      (fun i ↦ (X i).valᴴ*ginibreHaarSpectralPath (V i) (h i) (-s)*T i)
  let f (s : ℂ) := ∫ X : Ω, MvPolynomial.eval (F s X) P ∂μ
  have hCont (i : Site) : Continuous (fun X : Ω ↦ (X i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hExp (v : GinibrePolarVariable L k) : GinibreFiniteExponentialSum (fun s X ↦ F s X v) := by
    rcases v with ⟨b,i,a,c⟩
    cases b
    · simp only [F,ginibrePolarPolynomialValues,Bool.false_eq_true,ite_false,
        ginibreHaarSpectralPath_neg_parameter]
      exact ginibreFiniteExponentialSum_matrixEntry (fun X : Ω ↦ (X i).valᴴ) (fun _ ↦ T i)
        (hCont i).matrix_conjTranspose continuous_const (V i) (fun j ↦ -h i j) a c
    · simp only [F,ginibrePolarPolynomialValues,ite_true]
      exact ginibreFiniteExponentialSum_matrixEntry (fun _ : Ω ↦ T i) (fun X ↦ (X i).val)
        continuous_const (hCont i) (V i) (h i) a c
  have hExpP := GinibreFiniteExponentialSum.eval_mvPolynomial (fun v s X ↦ F s X v) hExp P
  have hAnalytic : AnalyticOnNhd ℂ f univ := hExpP.analytic_integral μ
  let G (X : Ω) : ℂ := MvPolynomial.eval
    (ginibrePolarPolynomialValues (fun i ↦ T i*(X i).val) (fun i ↦ (X i).valᴴ*T i)) P
  have hZero (X : Ω) : MvPolynomial.eval (F 0 X) P = G X := by
    simp only [F,G,neg_zero,ginibreHaarSpectralPath_zero,Matrix.mul_one]
  have hG : Measurable G := by
    obtain ⟨n,a,c,hc,he⟩ := hExpP
    have hEq (X : Ω) : G X = ∑ j, c j X := by
      have hh := he 0 X
      simp only [zero_mul,Complex.exp_zero,one_mul] at hh
      exact (hZero X).symm.trans hh
    rw [show G = fun X ↦ ∑ j, c j X from funext hEq]
    exact Finset.measurable_fun_sum _ (fun j _ ↦ (hc j).measurable)
  have hImag (t : ℝ) : f ((t:ℂ)*Complex.I) = ∫ X : Ω, G X ∂μ := by
    let C (i : Site) := ginibreHaarSpectralPath_unitary (V i) (h i) t
    let R (X : Ω) (i : Site) := C i * X i
    have hR : MeasurePreserving R μ μ :=
      measurePreserving_pi _ _ (fun i ↦ measurePreserving_mul_left (complexUnitaryHaar (Fin k)) (C i))
    have hEq (X : Ω) : MvPolynomial.eval (F ((t:ℂ)*Complex.I) X) P = G (R X) := by
      have hL (i : Site) : T i*ginibreHaarSpectralPath (V i) (h i) ((t:ℂ)*Complex.I)*(X i).val =
          T i*(R X i).val := by
        change T i*(C i).val*(X i).val = T i*((C i).val*(X i).val)
        rw [Matrix.mul_assoc]
      have hB (i : Site) : (X i).valᴴ*ginibreHaarSpectralPath (V i) (h i) (-((t:ℂ)*Complex.I))*T i =
          (R X i).valᴴ*T i := by
        change _ = ((C i).val*(X i).val)ᴴ*T i
        rw [Matrix.conjTranspose_mul]
        exact congrArg (fun A : M ↦ (X i).valᴴ*A*T i)
          (ginibreHaarSpectralPath_conjTranspose_imaginary (V i) (h i) t).symm
      simp only [F,G,hL,hB]
    unfold f
    simp_rw [hEq]
    calc
      _ = ∫ X : Ω, G X ∂μ.map R :=
        (integral_map hR.measurable.aemeasurable hG.aestronglyMeasurable).symm
      _ = _ := by rw [hR.map_eq]
  exact eq_const_of_analyticOnNhd_imaginaryAxis f hAnalytic (∫ X : Ω, G X ∂μ) hImag s

/-- The exact polynomial polar redistribution used before the angular cutoff. -/
theorem integral_ginibrePolarPolynomial_redistribution
    (B : Site → M) (hB : ∀ i, (B i).PosDef) (P : MvPolynomial (GinibrePolarVariable L k) ℂ) :
    let μ := Measure.pi (fun _ : Site ↦ complexUnitaryHaar (Fin k))
    (∫ X : Site → U, MvPolynomial.eval
      (ginibrePolarPolynomialValues (fun i ↦ B i*(X i).val) (fun i ↦ (X i).valᴴ*B i)) P ∂μ) =
    ∫ X : Site → U, MvPolynomial.eval
      (ginibrePolarPolynomialValues (fun i ↦ B i*B i*(X i).val) (fun i ↦ (X i).valᴴ)) P ∂μ := by
  choose V h hOne using fun i ↦ exists_ginibreHaarSpectralPath_one (B i) (hB i)
  have hNeg (i : Site) : ginibreHaarSpectralPath (V i) (h i) (-1)*B i = 1 := by
    have hh := ginibreHaarSpectralPath_mul_neg (V i) (h i) (-1)
    rwa [neg_neg,hOne] at hh
  have hPath := integral_ginibrePolarPolynomial_spectralPath B V h P 1
  have hLower (X : Site → U) (i : Site) :
      (X i).valᴴ*ginibreHaarSpectralPath (V i) (h i) (-1)*B i = (X i).valᴴ := by
    rw [Matrix.mul_assoc,hNeg,Matrix.mul_one]
  simp_rw [hOne,hLower] at hPath
  exact hPath.symm

end NHBandPoisson
