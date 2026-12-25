module

public import NHBandPoisson.CrossoverSchurPinOrbitalIntegral
public import NHBandPoisson.CrossoverSchurPinSampler
public import NHBandPoisson.HermitianConeUnitaryInvariance
public import Mathlib.Analysis.Convex.Integral

/-! Haar integration of the unnormalized positive upper-pin mass. For
one positive Gram the orbital integral is independent of its spectrum.
For a positive path the same value is a sharp upper bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal

namespace NHBandPoisson

local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I
local notation "X" => C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ)

def crossoverSchurPinRotatedSource (u : U) (z w v : ℂ) : M :=
  u.valᴴ*!![z,v;0,w]*u.val

private theorem rotatedSource_mass (S F : M) (u : U) :
    crossoverSourcePositiveMassTrace (u.valᴴ*S*u.val) (F,F) =
      crossoverSourcePositiveMassTrace S (u.val*F*u.valᴴ,u.val*F*u.valᴴ) := by
  have hU : u.val*u.valᴴ=1 := complexUnitary_mul_conjTranspose u
  have hU' : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  unfold crossoverSourcePositiveMassTrace
  simp only [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hU,Matrix.inv_eq_left_inv hU',Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [show (u.valᴴ*(Sᴴ*u.val)*F*(u.valᴴ*S*u.val)*F⁻¹).trace =
    (u.valᴴ*(Sᴴ*u.val*F*(u.valᴴ*S*u.val)*F⁻¹)).trace by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm u.valᴴ]
  simp only [Matrix.mul_assoc]

theorem lintegral_pin_rotatedSource_one_site {F : M} (hF : F.PosDef) (u : U) (z w : ℂ) :
    (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(crossoverSourcePositiveMassTrace
      (crossoverSchurPinRotatedSource u z w v) (F,F)).re))) =
      ENNReal.ofReal (Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w))) *
        ENNReal.ofReal (crossoverSchurPinOrbitalPrecision F u)⁻¹ := by
  let G := u.val*F*u.valᴴ
  have hV : IsUnit u.val := Unitary.isUnit_coe
  have hG : G.PosDef := hV.posDef_star_right_conjugate_iff.mpr hF
  let c := Complex.normSq z+Complex.normSq w
  let p := crossoverSchurPinOrbitalPrecision F u
  let d := (G 0 0)⁻¹*G 0 1*(w-z)
  let E (v : ℂ) := (crossoverSourcePositiveMassTrace (crossoverSchurPinRotatedSource u z w v) (F,F)).re
  have hp : 0<p := crossoverSchurPinOrbitalPrecision_pos hF u
  have he (v : ℂ) : E v = c+p*Complex.normSq (v+d) := by
    unfold E crossoverSchurPinRotatedSource
    rw [rotatedSource_mass]
    change (crossoverSourcePositiveMassTrace _ (G,G)).re = _
    rw [crossoverSourcePositiveMassTrace_rankTwo G hG z w v,Complex.ofReal_re]
    have heq : G 0 0*v+G 0 1*(w-z)=G 0 0*(v+d) := by
      rw [mul_add,show G 0 0*d=G 0 1*(w-z) by dsimp [d]; field_simp [(hG.diag_pos (i:=0)).ne']]
    have hr : (G 0 0).im=0 := (Complex.pos_iff.mp (hG.diag_pos (i:=0))).2.symm
    have hsq : Complex.normSq (G 0 0) = (G 0 0).re^2 := by simp [Complex.normSq_apply,hr,pow_two]
    have hDet : G.det=F.det := det_unitary_congruence u F
    rw [heq,map_mul,hsq,hDet]
    change c+_ = c+((G 0 0).re^2/F.det.re)*_
    ring
  have hI := (crossoverSchurPinHasSquare.regular (E:=E) ⟨p,hp,c,d,he⟩).2
  change (∫⁻ v, ENNReal.ofReal (Real.exp (-E v))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_neg_schurPin_of_square hp c d E he,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change Real.exp (-c)*(Real.pi/p) = Real.pi*Real.exp (-c)*p⁻¹
  ring

theorem lintegral_haar_pin_rotatedSource_one_site {F : M} (hF : F.PosDef) (z w : ℂ) :
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(crossoverSourcePositiveMassTrace
      (crossoverSchurPinRotatedSource u z w v) (F,F)).re))) ∂complexUnitaryHaar I) =
      ENNReal.ofReal (Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w))) := by
  simp_rw [fun u ↦ lintegral_pin_rotatedSource_one_site hF u z w]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_inv_crossoverSchurPinOrbitalPrecision hF,mul_one]

end NHBandPoisson
