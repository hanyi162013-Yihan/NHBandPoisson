module

public import NHBandPoisson.GinibreSimplexLogJacobian
public import NHBandPoisson.PinnedGammaProfile
public import NHBandPoisson.SphericalShareParticipationConcentration
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Normalized independent unit exponentials project to Lebesgue measure on the open simplex. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "I" => Fin (n+1)

theorem lintegral_ginibreSimplexExpChart (F : V → ℝ≥0∞) :
    (∫⁻ p in ginibreOpenSimplex n, F p) =
      ∫⁻ x : V, ENNReal.ofReal (Real.exp (∑ i, x i)*(ginibreSimplexExpTotal x)⁻¹^(n+1)) *
        F (ginibreSimplexExpChart x) := by
  rw [← image_ginibreSimplexExpChart]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure V) MeasurableSet.univ
    (fun x _ ↦ (hasFDerivAt_ginibreSimplexExpChart x).hasFDerivWithinAt)
    injective_ginibreSimplexExpChart.injOn,Measure.restrict_univ]
  apply lintegral_congr
  intro x
  rw [det_ginibreSimplexExpDifferential,abs_of_pos]
  positivity [ginibreSimplexExpTotal_pos x]

theorem lintegral_unitExpSimplex_succ {F : V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : I → ℝ, F (fun i ↦ normalizeCoordinateWeights x i.succ) ∂unitExpSample (n+1)) =
      (n.factorial:ℝ≥0∞) * ∫⁻ p in ginibreOpenSimplex n, F p := by
  let G (x : I → ℝ) := F (fun i ↦ normalizeCoordinateWeights x i.succ)
  have hG : Measurable G := hF.comp (measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply i.succ).comp (measurable_normalizeCoordinateWeights _))
  have hScale (s : ℝ) (hs : 0<s) (x : I → ℝ) (hx : ∀ i, 0<x i) : G (s • x)=G x := by
    apply congrArg F
    funext i
    simp only [normalizeCoordinateWeights,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_div_mul_left _ _ hs.ne'
  have hPin (x : V) : ∑ i, pinnedProfileMass x i = ginibreSimplexExpTotal x := by
    rw [Fin.sum_univ_succ]
    simp [pinnedProfileMass,ginibreSimplexExpTotal]
  have hArg (x : V) : G (pinnedProfileMass x)=F (ginibreSimplexExpChart x) := by
    apply congrArg F
    funext i
    rw [normalizeCoordinateWeights,hPin]
    rfl
  have hDensity (x : V) : pinnedGammaProfileDensity 0 n x =
      (n.factorial:ℝ≥0∞)*ENNReal.ofReal (Real.exp (∑ i, x i)*(ginibreSimplexExpTotal x)⁻¹^(n+1)) := by
    simp [pinnedGammaProfileDensity,hPin]
  have h := lintegral_pinnedGammaProfile 0 n hG hScale
  norm_num at h
  change (∫⁻ x, G x ∂unitExpSample (n+1)) = _
  rw [unitExpSample,expMeasure,h,lintegral_ginibreSimplexExpChart]
  simp_rw [hArg,hDensity,mul_assoc]
  exact lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)

theorem lintegral_unitExpSimplex_castSucc {F : V → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : I → ℝ, F (fun i ↦ normalizeCoordinateWeights x i.castSucc) ∂unitExpSample (n+1)) =
      (n.factorial:ℝ≥0∞) * ∫⁻ p in ginibreOpenSimplex n, F p := by
  let e := finRotate (n+1)
  let R := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e.symm
  let G (x : I → ℝ) := F (fun i ↦ normalizeCoordinateWeights x i.castSucc)
  have hG : Measurable G := hF.comp (measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply i.castSucc).comp (measurable_normalizeCoordinateWeights _))
  have hR : MeasurePreserving R (unitExpSample (n+1)) (unitExpSample (n+1)) :=
    measurePreserving_piCongrLeft (fun _ : I ↦ expMeasure 1) e.symm
  have hApply (x : I → ℝ) (i : I) : R x i=x (e i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : I ↦ ℝ) e.symm x (e i)
    simpa [R] using h
  have hEq (x : I → ℝ) : G (R x)=F (fun i ↦ normalizeCoordinateWeights x i.succ) := by
    apply congrArg F
    funext i
    simp only [normalizeCoordinateWeights,hApply,e]
    have hi : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
    have hSum : (∑ j, x (finRotate (n+1) j))=∑ j, x j :=
      Fintype.sum_equiv (finRotate (n+1)) _ _ (fun _ ↦ rfl)
    rw [hi,hSum]
  change (∫⁻ x, G x ∂unitExpSample (n+1))=_
  rw [← hR.lintegral_comp hG]
  simp_rw [hEq]
  exact lintegral_unitExpSimplex_succ hF

theorem map_sphericalCoordinateShareLaw_openSimplex (n : ℕ) :
    (sphericalCoordinateShareLaw (n+1)).map (fun x i ↦ x i.castSucc) =
      (n.factorial:ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).restrict (ginibreOpenSimplex n) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hM : Measurable (fun x : Fin (n+1) → ℝ ↦ fun i : Fin n ↦ x i.castSucc) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hN := measurable_normalizeCoordinateWeights (n+1)
  rw [sphericalCoordinateShareLaw_eq_map_unitExpSample,Measure.map_map hM hN,
    lintegral_map hF (hM.comp hN),lintegral_smul_measure]
  exact lintegral_unitExpSimplex_castSucc hF

end NHBandPoisson
