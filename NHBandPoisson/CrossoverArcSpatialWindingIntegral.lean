module

public import NHBandPoisson.CrossoverArcSpatialPhase
public import NHBandPoisson.CrossoverRankOneSchurIntegral

/-! Haar angular integration of the inhomogeneous rank-one dual
determinant is a sum over principal winding charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => ComplexUnitary F
local notation "Ω" => (J→ℝ) × (J→U)

def crossoverArcSpatialPolarFactor (D : A) (z : F→ℂ) (a : J→F→ℂ)
    (E B : J→A) (h : J→J→ℂ) (k : ℕ) (R : J→M) (Y : J→U) : ℂ :=
  ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B h k
    (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)

private theorem continuous_crossoverArcSpatialPolarFactor (D : A) (z : F→ℂ) (a : J→F→ℂ)
    (E B : J→A) (h : J→J→ℂ) (k : ℕ) :
    Continuous (fun x : (J→M)×(J→U) ↦ crossoverArcSpatialPolarFactor D z a E B h k x.1 x.2) := by
  have hEq (x : (J→M)×(J→U)) := eval_ginibreSpatialFactoredDeterminantPolynomial D z a E B h k
    (fun i ↦ x.1 i*(x.2 i).val) (fun i ↦ (x.2 i).valᴴ)
  unfold crossoverArcSpatialPolarFactor
  simp_rw [← hEq]
  apply (MvPolynomial.continuous_eval _).comp
  refine continuous_pi fun ⟨s,i,j,k⟩ ↦ ?_
  have hY : Continuous (fun p : (J→M)×(J→U) ↦ (p.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hX : Continuous (fun p : (J→M)×(J→U) ↦ p.1 i) := (continuous_apply i).comp continuous_fst
  cases s
  · exact (continuous_apply k).comp ((continuous_apply j).comp hY.matrix_conjTranspose)
  · exact (continuous_apply k).comp ((continuous_apply j).comp (hX.matrix_mul hY))

set_option maxHeartbeats 4100000 in
theorem integral_crossoverArcSpatialPolarFactor_eq_windings
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (h : J→J→ℂ) (k : ℕ)
    {W : ℝ≥0} (hW : 0<W) :
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
    let Q := crossoverArcSpatialPolarFactor D z a E B h k
    (∫ r : J→M,∫ Y : J→U,Q r Y ∂μ ∂ν)=
      ((2*Real.pi)⁻¹)^l*∑ m∈crossoverRankOneAdmissibleWindings (l+1),
        ∫ y in crossoverRankOneOpenWindingChart m,
          ∫ r : J→M,Q r (crossoverRankOneAngularFrame (crossoverRankOneRealWindingArray m y)) ∂ν := by
  intro μ ν Q
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  let ν₀ := Measure.pi (fun _ : J ↦ expMeasure (W:ℝ))
  let f (r : J→ℝ) (i : J) := crossoverRankOneScalarMatrix (r i:ℂ)
  let G (x : Ω) := Q (f x.1) x.2
  let : IsProbabilityMeasure (expMeasure (W:ℝ)) := isProbabilityMeasure_expMeasure hW'
  have hν : MeasurePreserving f ν₀ ν := by
    unfold ν
    rw [ginibreScaledWishartLaw_rankOne_eq_expMap hW']
    exact measurePreserving_pi _ _ fun _ ↦
      ⟨((Complex.continuous_ofReal).smul (continuous_const (y := (1:M)))).measurable,rfl⟩
  let : OpensMeasurableSpace (J→M) := inferInstanceAs (OpensMeasurableSpace (J→F→F→ℂ))
  have hCont : Continuous (Function.uncurry Q) := continuous_crossoverArcSpatialPolarFactor D z a E B h k
  have hMeas : Measurable (fun R : J→M ↦ ∫ Y,Q R Y ∂μ) :=
    (hCont.measurable.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  rw [← hν.map_eq,integral_map hν.measurable.aemeasurable hMeas.aestronglyMeasurable]
  let P := ginibreSpatialFactoredDeterminantPolynomial D z a E B h k
  have hEq (x : Ω) : MvPolynomial.eval (crossoverRankOneSchurRadialAngularVariables x) P=G x :=
    eval_ginibreSpatialFactoredDeterminantPolynomial D z a E B h k _ _
  have hG : Integrable G (ν₀.prod μ) := by
    simpa only [funext hEq] using integrable_crossoverRankOneSchurRadialAngularPolynomialEval P hW'
  have hGC : Continuous G := by
    simpa only [funext hEq] using continuous_crossoverRankOneSchurRadialAngularPolynomialEval P
  let q (Y : J→U) := ∫ r : J→ℝ, G (r,Y) ∂ν₀
  have hInv (u : U) (Y : J→U) : q (fun i ↦ u*Y i)=q Y := by
    exact integral_congr_ae (ae_of_all _ fun r ↦
      ginibreFormalSpatialFactoredDeterminant_rankOne_phaseInvariant D z a E B h k (f r) Y u)
  have hI : Integrable q μ := hG.integral_prod_right
  have hM : Measurable q := (hGC.measurable.stronglyMeasurable.integral_prod_left' (μ:=ν₀)).measurable
  change (∫ r,∫ Y,G (r,Y) ∂μ ∂ν₀)=_
  rw [integral_integral (f:=fun r Y ↦ G (r,Y)) hG,integral_prod_symm G hG]
  change (∫ Y,q Y ∂μ)=_
  rw [integral_crossoverRankOneHaarFrame_eq_windings q hInv hI hM]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  let Y := crossoverRankOneAngularFrame (crossoverRankOneRealWindingArray m y)
  change (∫ r,G (r,Y) ∂ν₀)=∫ r,Q r Y ∂Measure.map f ν₀
  rw [integral_map hν.measurable.aemeasurable]
  exact (hCont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

end NHBandPoisson
