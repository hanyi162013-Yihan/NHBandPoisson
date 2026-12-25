module

public import NHBandPoisson.GinibreFrameClosedCoordinates
public import NHBandPoisson.GinibreConeSimplexDisintegration
public import NHBandPoisson.DependentDensityProduct

/-! The fixed-sum positive-frame integral is an exact integral over free triangular increments. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem pi_ginibreFrameHaarCoordinateMeasure_eq_density (k n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ ginibreFrameHaarCoordinateMeasure k)) =
      (volume : Measure (Fin n → HermitianMatrixCoordinates k)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))) := by
  let f (x : HermitianMatrixCoordinates k) := ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))
  have hf : Measurable f := (Real.continuous_exp.comp continuous_ginibreFrameHaarLogDensity)
    |>.measurable.ennreal_ofReal
  have hFin : SigmaFinite ((volume : Measure (HermitianMatrixCoordinates k)).withDensity f) :=
    inferInstanceAs (SigmaFinite (ginibreFrameHaarCoordinateMeasure k))
  let D := HermitianMatrixCoordinates k
  have hP := @pi_eq_withDensity_dependent_prod (Fin n) _ (fun _ ↦ D)
    (fun _ ↦ inferInstanceAs (MeasureSpace D)) (fun _ ↦ inferInstanceAs (SigmaFinite (volume : Measure D)))
    (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ hFin)
  unfold ginibreFrameHaarCoordinateMeasure
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure (HermitianMatrixCoordinates k)).withDensity f))=_
  rw [hP]
  congr 1
  funext x
  simp only [f,← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum]

theorem ginibreConeSimplexPartition_eq_triangularHaar {G : (Fin (n+1) → M) → ℝ≥0∞}
    (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : Fin (n+1) → M), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A) :
    ginibreConeSimplexPartition G =
      ∫⁻ x : Fin n → X, ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i))) *
        G (frameMassGram ∘ ginibreFrameUnitPath n 1 x) := by
  rw [ginibreConeSimplexPartition_eq_anchor hG hCong]
  let F (x : Fin n → X) := G (anchoredConeField x)
  have hF : Measurable F := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases measurable_const (fun j ↦ ?_) i
    exact (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply j)
  let P := ginibreFrameHaarPath (k:=k) n 1
  have hP : MeasurePreserving P
      (Measure.pi (fun _ : Fin n ↦ ginibreFrameHaarCoordinateMeasure k))
      (Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) :=
    measurePreserving_ginibreFrameHaarPath n isUnit_one
  rw [← hP.lintegral_comp hF,pi_ginibreFrameHaarCoordinateMeasure_eq_density]
  have hW : Measurable (fun x : Fin n → X ↦
      ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))) :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      continuous_ginibreFrameHaarLogDensity.measurable.comp (measurable_pi_apply i))).ennreal_ofReal
  have hM : Measurable (fun x ↦ F (P x)) := hF.comp hP.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hM]
  simp only [F,P,anchoredConeField_ginibreFrameHaarPath,Pi.mul_apply]

theorem ginibreFrameHaar_weight_eq_terminal {n : ℕ} (x : Fin n → X) :
    (∑ i, ginibreFrameHaarLogDensity (x i)) =
      -ginibreFrameHaarLogDensity (ginibreFrameCloseCoordinates x (Fin.last n)) := by
  have h := sum_ginibreFrameHaarLogDensity_closed x
  rw [Fin.sum_univ_castSucc] at h
  simp only [show ∀ i : Fin n, ginibreFrameCloseCoordinates x i.castSucc=x i by
    intro i; rw [ginibreFrameCloseCoordinates,Fin.snoc_castSucc]] at h
  linarith only [h]

end NHBandPoisson
