module

public import NHBandPoisson.CrossoverSchurPinFiniteOrbitalMass
public import NHBandPoisson.CrossoverPositiveFrameWidthTilt
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound

/-! The finite orbital estimate applies to the actual microscopic source.
A bound on the physical height gives a deterministic Gaussian envelope
in the upper coordinate, uniform over all unitary rotations and marks. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X[" k "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Fin (l+1)
local notation "I" => Fin 2
local notation "U" => ComplexUnitary I

theorem crossoverSourcePositiveFiniteCost_eq_physical_mean {W : ℝ} (hW : 0<W) (x : X[k+1]) (T : M[k+1]) :
    crossoverSourcePositiveFiniteCost W T x = ginibreRingPhysicalSchurCost x T/(l+1:ℝ) := by
  rw [crossoverSourcePositiveFiniteCost_eq_gridAverage hW]
  rw [show (l+1:ℂ) = ((l+1:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re,Complex.re_sum]
  simp only [crossoverSourcePositiveMassTrace,ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing,
    Complex.re_sum,ginibreFrameSmoothedMass,frameMassThreePointAverage]

theorem crossoverPositivePhysicalFrameAction_eq_site_action (x : X[k+1]) :
    crossoverPositivePhysicalFrameAction x = ginibreCyclicFrameAction (ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)) := by
  let A := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  let P := ginibreFrameAnchoredPrefix x
  let R := ginibreFrameMassRoot l P
  have hR : R.PosDef := ginibreFrameMassRoot_posDef l P (fun i ↦ (ginibreFrameActualTangentPrefix x i).isUnit)
  have hAi (i : J) : A i = P i*(P i)ᴴ := ginibreFrameClosedAnchoredReadout_gram x i
  have hA (i : J) : (A i).PosDef := by
    rw [hAi]
    exact Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit)
  have he : ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) = fun i ↦ R⁻¹*A i*(R⁻¹)ᴴ := by
    funext i
    rw [hAi]
    change R⁻¹*P i*(R⁻¹*P i)ᴴ = _
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,ginibreCyclicFrameAction_congruence hR.inv A hA]
  rfl

theorem lintegral_haar_pin_crossoverSourcePositiveFiniteCost_scaled {W : ℝ} (hW : 0<W)
    (x : X[2]) (z w : ℂ) {θ : ℝ} (hθ : 0 < θ) :
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-(θ*crossoverSourcePositiveFiniteCost W
      (crossoverSchurPinRotatedSource u z w v) x)))) ∂complexUnitaryHaar I) ≤
        ENNReal.ofReal ((Real.pi/θ) * Real.exp (crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ)))) := by
  let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
  have hp (i : J) : (F i).PosDef := Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det x i)))
  have hc (T : M[2]) : ginibreRingPhysicalSchurCost x T = ginibreSchurMassCost F T := by
    simp only [ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing,ginibreSchurMassCost,
      Complex.re_sum,frameMassThreePointAverage,ginibreFrameSmoothedMass,F]
  simp_rw [fun T ↦ crossoverSourcePositiveFiniteCost_eq_physical_mean hW x T, hc]
  rw [crossoverPositivePhysicalFrameAction_eq_site_action]
  simpa only [Nat.cast_add,Nat.cast_one,ginibreCyclicFrameAction,F] using
    lintegral_haar_pin_crossoverSchurMassCost_finite_scaled F hp z w hθ

theorem lintegral_haar_pin_crossoverSourcePositiveFiniteCost {W : ℝ} (hW : 0<W)
    (x : X[2]) (z w : ℂ) :
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W
      (crossoverSchurPinRotatedSource u z w v) x))) ∂complexUnitaryHaar I) ≤
        ENNReal.ofReal (Real.pi * Real.exp (crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ)))) := by
  simpa only [one_mul,div_one] using lintegral_haar_pin_crossoverSourcePositiveFiniteCost_scaled hW x z w (θ:=1) zero_lt_one

private theorem frobenius_rotated {d : ℕ} (u : ComplexUnitary (Fin d)) (T : M[d]) :
    ginibreComplexFrobeniusSq (u.valᴴ*T*u.val) = ginibreComplexFrobeniusSq T := by
  rw [ginibreComplexFrobeniusSq_eq_trace_re,ginibreComplexFrobeniusSq_eq_trace_re]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [show u.valᴴ*(Tᴴ*u.val)*(u.valᴴ*T*u.val) = u.valᴴ*(Tᴴ*(u.val*u.valᴴ)*T)*u.val by
    simp only [Matrix.mul_assoc],complexUnitary_mul_conjTranspose,Matrix.mul_one,Matrix.trace_mul_cycle,
    complexUnitary_mul_conjTranspose,Matrix.one_mul]

theorem crossoverSourcePositiveFiniteCost_rotatedSource_lower_height {W b : ℝ} (hW : 0<W) (hb : 0<b)
    (x : X[2]) (hB : ∀ i, ‖ginibreFramePhysicalPrefix x i‖ ≤ b) (u : U) (z w v : ℂ) :
    (b^2)⁻¹*‖v‖^2 ≤ crossoverSourcePositiveFiniteCost W (crossoverSchurPinRotatedSource u z w v) x := by
  let T : M[2] := !![z,v;0,w]
  have h := ginibreRingPhysicalSchurCost_lower_height x (u.valᴴ*T*u.val) hb hB
  rw [frobenius_rotated] at h
  have hv : ‖v‖^2 ≤ ginibreComplexFrobeniusSq T := by
    change ‖T 0 1‖^2 ≤ ∑ j, ∑ i, ‖T i j‖^2
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖T i 1‖) (Finset.mem_univ 0)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖T i j‖) (Finset.mem_univ 1))
  rw [crossoverSourcePositiveFiniteCost_eq_physical_mean hW]
  apply (le_div_iff₀ (by positivity : 0 < (l+1:ℝ))).mpr
  calc
    _ = ((l+1:ℝ)*(b^2)⁻¹)*‖v‖^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity)).trans h

end NHBandPoisson
