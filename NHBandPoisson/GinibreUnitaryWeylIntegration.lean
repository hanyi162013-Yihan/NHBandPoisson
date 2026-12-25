module

public import NHBandPoisson.GinibreCayleyWeylWeights
public import NHBandPoisson.ProductGaussianSlices

/-! The unitary Haar measure is the orbital mixture of the circular
Vandermonde density and an independent Haar eigenbasis. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "A" => AddCircle (2*Real.pi)
local notation "H" => complexUnitaryHaar F
local notation "X" => HermitianMatrixCoordinates k
local notation "K" => GinibreHermitianComponent k
local notation "ν" => (AddCircle.haarAddCircle : Measure A)
local notation "ω" => Measure.pi (fun _ : F ↦ ν)
local notation "c" => ginibreStandardGaussianFactor
local notation "m" => ginibreCayleyUnitaryMeasure 1 univ

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

private theorem ginibreCayleyUnitaryMeasure_mass_ne_top (n : ℕ) :
    ginibreCayleyUnitaryMeasure n univ≠⊤ := by
  let : IsFiniteMeasure (ginibreCayleyUnitaryMeasure n) := ginibreCayleyUnitaryMeasure_finite n
  exact measure_ne_top _ _

private theorem isFiniteMeasure_ginibreScalarCayleyMeasure : IsFiniteMeasure ginibreScalarCayleyMeasure := by
  constructor
  have h := congrArg (fun μ : Measure A ↦ μ univ) map_ginibreScalarCayleyMeasure_angle
  have hOne : ν univ=1 := measure_univ
  rw [Measure.map_apply measurable_ginibreScalarCayleyAngle MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,smul_eq_mul,hOne,mul_one] at h
  rw [h]
  exact (lt_top_iff_ne_top).mpr (ginibreCayleyUnitaryMeasure_mass_ne_top 1)

private theorem lintegral_ginibreScalarCayleyAngle_product (f : (F → A) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : F → ℝ, (∏ i, ginibreScalarCayleyWeight (x i))*f (ginibreScalarCayleyAngle ∘ x)) =
      m^k*(∫⁻ y : F → A, f y ∂ω) := by
  let w (x : F → ℝ) := ∏ i, ginibreScalarCayleyWeight (x i)
  let b (x : F → ℝ) := ginibreScalarCayleyAngle ∘ x
  have hw : Measurable w := Finset.measurable_fun_prod _ (fun i _ ↦
    measurable_ginibreScalarCayleyWeight.comp (measurable_pi_apply i))
  have hb : Measurable b := measurable_pi_iff.mpr fun i ↦
    measurable_ginibreScalarCayleyAngle.comp (measurable_pi_apply i)
  let : IsFiniteMeasure ginibreScalarCayleyMeasure := isFiniteMeasure_ginibreScalarCayleyMeasure
  let q := Measure.pi fun _ : F ↦ ginibreScalarCayleyMeasure
  have hQ : q=volume.withDensity w := pi_eq_withDensity_dependent_prod
    (fun _ : F ↦ ginibreScalarCayleyWeight) (fun _ ↦ measurable_ginibreScalarCayleyWeight)
    (fun _ ↦ inferInstanceAs (SigmaFinite ginibreScalarCayleyMeasure))
  have hMap : q.map b=m^k • ω := by
    change (Measure.pi fun _ : F ↦ ginibreScalarCayleyMeasure).map
      (fun x : F → ℝ ↦ fun i : F ↦ ginibreScalarCayleyAngle (x i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ measurable_ginibreScalarCayleyAngle.aemeasurable)]
    simp_rw [map_ginibreScalarCayleyMeasure_angle]
    rw [pi_smul_finite_measures _ _ (fun _ ↦ ginibreCayleyUnitaryMeasure_mass_ne_top 1),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    _ = ∫⁻ x : F → ℝ, f (b x) ∂q := by
      rw [hQ]
      exact (lintegral_withDensity_eq_lintegral_mul volume (g := fun x ↦ f (b x)) hw
        (hf.comp hb)).symm
    _ = ∫⁻ y, f y ∂q.map b := (lintegral_map hf hb).symm
    _ = _ := by rw [hMap,lintegral_smul_measure,smul_eq_mul]

private theorem lintegral_ginibreUnitaryWeylOrbitalLaw_normalized (f : U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : F → A, ENNReal.ofReal (ginibreCircularWeylWeight x)*
      ∫⁻ u : U, f (ginibreUnitaryAngleOrbit x u) ∂H ∂ω) =
      (k.factorial:ℝ≥0∞)*(∫⁻ u, f u ∂ginibreUnitaryWeylOrbitalLaw k) := by
  let g (p : (F → A) × U) := f (ginibreUnitaryAngleOrbit p.1 p.2)
  have hg : Measurable g := hf.comp continuous_ginibreUnitaryAngleOrbit.measurable
  have hG : Measurable (fun x ↦ ∫⁻ u : U, g (x,u) ∂H) := hg.lintegral_prod_right'
  have hW : Measurable (fun x : F → A ↦ ENNReal.ofReal (ginibreCircularWeylWeight x)) :=
    continuous_ginibreCircularWeylWeight.measurable.ennreal_ofReal
  unfold ginibreUnitaryWeylOrbitalLaw
  rw [lintegral_map hf continuous_ginibreUnitaryAngleOrbit.measurable,
    lintegral_prod g hg.aemeasurable,ginibreCircularWeylLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul ω (g := fun x ↦ ∫⁻ u : U, g (x,u) ∂H) hW hG,
    ← mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_pos k).ne') (ENNReal.natCast_ne_top _),
    one_mul]
  rfl

set_option maxHeartbeats 1000000 in
private theorem lintegral_ginibreCayleyWeyl_radial (f : U → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : F → ℝ, ENNReal.ofReal (ginibreWeylGaussianWeight x)*
      ∫⁻ u : U, ginibreHermitianCayleyWeight (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u))*
        f (ginibreCayleyHermitianChart (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u))) ∂H) =
      ginibreCayleyWeylFactor k*m^k*(k.factorial:ℝ≥0∞)*(∫⁻ u, f u ∂ginibreUnitaryWeylOrbitalLaw k) := by
  let g (p : (F → A) × U) := f (ginibreUnitaryAngleOrbit p.1 p.2)
  have hg : Measurable g := hf.comp continuous_ginibreUnitaryAngleOrbit.measurable
  let G (x : F → A) := ENNReal.ofReal (ginibreCircularWeylWeight x)*(∫⁻ u : U, g (x,u) ∂H)
  have hG : Measurable G := continuous_ginibreCircularWeylWeight.measurable.ennreal_ofReal.mul
    hg.lintegral_prod_right'
  have hInner (x : F → ℝ) :
      ENNReal.ofReal (ginibreWeylGaussianWeight x)*
        (∫⁻ u : U, ginibreHermitianCayleyWeight (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u))*
          f (ginibreCayleyHermitianChart (hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u))) ∂H) =
      ginibreCayleyWeylFactor k*((∏ i, ginibreScalarCayleyWeight (x i))*G (ginibreScalarCayleyAngle ∘ x)) := by
    let t (u : U) := hermitianMatrixReadout (ginibreHermitianOrbitalMatrix x u)
    let h (u : U) := ginibreHermitianCayleyWeight (t u)*f (ginibreCayleyHermitianChart (t u))
    let a := ENNReal.ofReal (ginibreWeylGaussianWeight x)
    let b := ginibreScalarCayleyAngle ∘ x
    let d := ginibreCayleyWeylFactor k*ENNReal.ofReal (ginibreCircularWeylWeight b)*
      (∏ i, ginibreScalarCayleyWeight (x i))
    have hp : Measurable t :=
      (((continuous_hermitianMatrixReadout k).comp continuous_ginibreHermitianOrbitalMatrix).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hF : Measurable h :=
      ((measurable_ginibreHermitianCayleyWeight k).comp hp).mul
        ((hf.comp measurable_ginibreCayleyHermitianChart).comp hp)
    have hM : Measurable (fun u : U ↦ g (b,u)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    have hW (u : U) : a*h u=d*g (b,u) := by
      dsimp only [a,h,t]
      rw [← mul_assoc,ginibreCayleyWeylWeight_factorization,ginibreCayleyHermitianChart_orbital]
    calc
      a*(∫⁻ u : U, h u ∂H) = ∫⁻ u : U, a*h u ∂H := (lintegral_const_mul a hF).symm
      _ = ∫⁻ u : U, d*g (b,u) ∂H := lintegral_congr hW
      _ = d*(∫⁻ u : U, g (b,u) ∂H) := lintegral_const_mul d hM
      _ = _ := by unfold d G b; ac_rfl
  simp_rw [hInner]
  have hM : Measurable (fun x : F → ℝ ↦ (∏ i, ginibreScalarCayleyWeight (x i))*G (ginibreScalarCayleyAngle ∘ x)) :=
    (Finset.measurable_fun_prod _ (fun i _ ↦ measurable_ginibreScalarCayleyWeight.comp (measurable_pi_apply i))).mul
      (hG.comp (measurable_pi_iff.mpr fun i ↦ measurable_ginibreScalarCayleyAngle.comp (measurable_pi_apply i)))
  rw [lintegral_const_mul _ hM,lintegral_ginibreScalarCayleyAngle_product G hG]
  change ginibreCayleyWeylFactor k*(m^k*(∫⁻ x : F → A, ENNReal.ofReal (ginibreCircularWeylWeight x)*
    ∫⁻ u : U, f (ginibreUnitaryAngleOrbit x u) ∂H ∂ω))=_
  rw [lintegral_ginibreUnitaryWeylOrbitalLaw_normalized f hf]
  ac_rfl

theorem ginibreUnitaryWeylOrbitalLaw_eq_haar :
    ginibreUnitaryWeylOrbitalLaw k = complexUnitaryHaar (Fin k) := by
  let scaleH := c^(Fintype.card K)*ginibreFrobeniusCoordinateVolumeFactor k*(ginibreCayleyUnitaryMeasure k univ)
  let scaleW := (ENNReal.ofReal (ginibreWeylGaussianMass k))⁻¹*c^k*
    ginibreCayleyWeylFactor k*m^k*(k.factorial:ℝ≥0∞)
  have hEq (f : U → ℝ≥0∞) (hf : Measurable f) :
      scaleH*(∫⁻ u, f u ∂H)=scaleW*(∫⁻ u, f u ∂ginibreUnitaryWeylOrbitalLaw k) := by
    have h := lintegral_ginibreHermitianWeylVolume
      (fun x : X ↦ ginibreHermitianCayleyWeight x*f (ginibreCayleyHermitianChart x))
      ((measurable_ginibreHermitianCayleyWeight k).mul (hf.comp measurable_ginibreCayleyHermitianChart))
    rw [lintegral_ginibreCayleyHermitianChart f hf,lintegral_ginibreCayleyWeyl_radial f hf] at h
    unfold scaleH scaleW
    simpa only [mul_assoc] using h
  have hAB : scaleH=scaleW := by simpa using hEq (fun _ ↦ 1) measurable_const
  have hA₀ : scaleH≠0 := by
    unfold scaleH ginibreFrobeniusCoordinateVolumeFactor
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ginibreStandardGaussianFactor_ne_zero)
      (pow_ne_zero _ (by norm_num))) (ginibreCayleyUnitaryMeasure_univ_ne_zero k)
  have hA₁ : scaleH≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ginibreStandardGaussianFactor_ne_top)
      (ginibreFrobeniusCoordinateVolumeFactor_ne_top k)) (ginibreCayleyUnitaryMeasure_mass_ne_top k)
  apply Measure.ext_of_lintegral
  intro f hf
  have h := hEq f hf
  rw [← hAB] at h
  have h' := congrArg (fun y ↦ scaleH⁻¹*y) h
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hA₀ hA₁,one_mul] using h'.symm

end NHBandPoisson
