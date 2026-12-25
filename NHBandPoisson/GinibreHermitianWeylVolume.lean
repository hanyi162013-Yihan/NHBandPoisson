module

public import NHBandPoisson.GinibreGaussianWeylMeasure
public import NHBandPoisson.GinibreStandardGaussianVolume
public import NHBandPoisson.GinibreTangentFrobeniusVolume

/-! Removing the Gaussian factor from the orbital identity gives
Weyl integration for Hermitian Lebesgue measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "K" => GinibreHermitianComponent k
local notation "U" => ComplexUnitary F
local notation "X" => HermitianMatrixCoordinates k
local notation "E" => EuclideanSpace ℝ K
local notation "H" => complexUnitaryHaar F
local notation "D" => ENNReal.ofReal (ginibreWeylGaussianMass k)
local notation "c" => ginibreStandardGaussianFactor

private theorem lintegral_ginibreWeylGaussianLaw_unweight
    (f : (F → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : F → ℝ, ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))*f x
      ∂ginibreWeylGaussianLaw k) =
      D⁻¹*c^k*(∫⁻ x : F → ℝ, ENNReal.ofReal (ginibreWeylGaussianWeight x)*f x) := by
  let b (x : F → ℝ) := ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))
  let w (x : F → ℝ) := ENNReal.ofReal (ginibreWeylGaussianWeight x)
  have hb : Measurable b := by unfold b; fun_prop
  have hw : Measurable w := continuous_ginibreWeylGaussianWeight.measurable.ennreal_ofReal
  have hd (x : F → ℝ) : ginibreWeylGaussianDensity x = D⁻¹*w x := by
    unfold ginibreWeylGaussianDensity w
    rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr (ginibreWeylGaussianMass_pos k).le),
      ENNReal.ofReal_inv_of_pos (ginibreWeylGaussianMass_pos k)]
  change (∫⁻ x : F → ℝ, b x*f x ∂ginibreWeylGaussianLaw k)=_
  unfold ginibreWeylGaussianLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (g := fun x ↦ b x*f x)
    measurable_ginibreWeylGaussianDensity (hb.mul hf)]
  simp only [Pi.mul_apply,hd]
  have he (x : F → ℝ) : (D⁻¹*w x)*(b x*f x)=D⁻¹*(b x*(w x*f x)) := by ac_rfl
  simp only [he]
  rw [lintegral_const_mul (f := fun x ↦ b x*(w x*f x)) _ (hb.mul (hw.mul hf))]
  change D⁻¹*(∫⁻ x : F → ℝ, b x*(w x*f x) ∂(Measure.pi fun _ : F ↦ gaussianReal 0 1))=_
  rw [lintegral_ginibreStandardGaussianPi_unweight (fun x ↦ w x*f x) (hw.mul hf),
    Fintype.card_fin,mul_assoc]

theorem lintegral_ginibreHermitianWeylVolume (f : X → ℝ≥0∞) (hf : Measurable f) :
    c^(Fintype.card K)*ginibreFrobeniusCoordinateVolumeFactor k*(∫⁻ x : X, f x) =
      D⁻¹*c^k*(∫⁻ x : F → ℝ, ENNReal.ofReal (ginibreWeylGaussianWeight x)*
        ∫⁻ u : U, f (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)) ∂H) := by
  let g (v : E) := ENNReal.ofReal (Real.exp (‖v‖^2/2))*
    f (ginibreHermitianTangentOfComponents v.ofLp)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
    (hf.comp (measurable_ginibreHermitianTangentOfComponents.comp
      (PiLp.continuous_ofLp 2 _).measurable))
  have hLeft : (∫⁻ v : E, g v ∂stdGaussian E) =
      c^(Fintype.card K)*ginibreFrobeniusCoordinateVolumeFactor k*(∫⁻ x : X, f x) := by
    rw [← map_pi_eq_stdGaussian,lintegral_map hg (PiLp.continuous_toLp 2 _).measurable]
    have hNorm (x : K → ℝ) : ‖(WithLp.toLp 2 x:E)‖^2=∑ i, (x i)^2 :=
      EuclideanSpace.real_norm_sq_eq _
    simp only [g,hNorm]
    rw [lintegral_ginibreStandardGaussianPi_unweight
      (fun x ↦ f (ginibreHermitianTangentOfComponents x))
      (hf.comp measurable_ginibreHermitianTangentOfComponents),
      ← lintegral_map hf measurable_ginibreHermitianTangentOfComponents,
      volume_map_ginibreHermitianTangentOfComponents,lintegral_smul_measure,smul_eq_mul,mul_assoc]
  rw [← hLeft,← ginibreGaussianWeylOrbitalLaw_eq_stdGaussian]
  unfold ginibreGaussianWeylOrbitalLaw
  rw [lintegral_map hg continuous_ginibreHermitianOrbitalReadout.measurable]
  let h (p : (F → ℝ) × U) := f (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix p.1 p.2))
  have hM : Measurable h := hf.comp ((continuous_hermitianMatrixReadout k).comp
    continuous_ginibreHermitianOrbitalMatrix).measurable
  have he (x : F → ℝ) (u : U) : g (ginibreHermitianOrbitalReadout (x,u)) =
      ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))*h (x,u) := by
    have hNorm : ‖ginibreHermitianOrbitalReadout (x,u)‖^2=∑ i, (x i)^2 :=
      norm_sq_ginibreHermitianOrbital_frequency _ (isHermitian_ginibreHermitianOrbitalMatrix x u) u x rfl
    change ENNReal.ofReal (Real.exp (‖ginibreHermitianOrbitalReadout (x,u)‖^2/2))*
      f (ginibreHermitianTangentOfComponents
        (ginibreHermitianFrobeniusReadout (ginibreHermitianOrbitalMatrix x u)))=_
    rw [hNorm]
    unfold ginibreHermitianFrobeniusReadout
    rw [ginibreHermitianTangentOfComponents_component]
  rw [lintegral_prod (fun p ↦ g (ginibreHermitianOrbitalReadout p))
    (hg.comp continuous_ginibreHermitianOrbitalReadout.measurable).aemeasurable]
  simp_rw [he]
  have hI (x : F → ℝ) : Measurable (fun u : U ↦ h (x,u)) :=
    hM.comp (measurable_const.prodMk measurable_id)
  have hInner (x : F → ℝ) : (∫⁻ u : U, ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))*h (x,u) ∂H) =
      ENNReal.ofReal (Real.exp ((∑ i, (x i)^2)/2))*(∫⁻ u : U, h (x,u) ∂H) :=
    lintegral_const_mul _ (hI x)
  simp_rw [hInner]
  exact lintegral_ginibreWeylGaussianLaw_unweight
    (fun x ↦ ∫⁻ u : U, h (x,u) ∂H) hM.lintegral_prod_right'

end NHBandPoisson
