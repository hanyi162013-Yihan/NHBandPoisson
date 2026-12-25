module

public import NHBandPoisson.CrossoverSpatialPhysicalPinReferenceBound
public import NHBandPoisson.CrossoverSpatialOrdinaryRegularMass

/-! The regular radial-angular integral of the exact spatial reference
is bounded by the intact ordinary moment and the positive frame energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def crossoverSpatialPhysicalPinReferenceMass (k l W : ℕ) (x : X[k,l]) (r q : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re)) *
      ((∫⁻ Y in A, ENNReal.ofReal (crossoverSpatialPhysicalPinReference W x (R y) Y) ∂μ) /
        crossoverCompactAngularTangentVolume k l w)

set_option maxHeartbeats 4800000 in
theorem exists_crossoverSpatialPhysicalPinReferenceMass_le (k : ℕ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → ∀ (x : X[k,l]) {r ρ q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ ρ → ρ + Real.pi/(l+1:ℝ) ≤ d →
      q ≤ min (ρ^2) ((3/4:ℝ)^2) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
      crossoverSpatialPhysicalPinReferenceMass k l W x r q ≤
        ENNReal.ofReal (Real.exp (C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))) *
          crossoverSpatialOrdinaryRegularWeightedMass k l W 0 r q C
            (crossoverShiftedWishartRadialEnergyWeight r A C) := by
  obtain ⟨d,C,A,hd,hC,hA,H⟩ := exists_crossoverSpatialPhysicalPinReference_le k
  refine ⟨d,C,A,hd,hC,hA,?_⟩
  intro l W hL x r ρ q hr hr' hρ hρ' hq hx
  let w := W-(k+1)
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let T := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let Z := crossoverCompactAngularTangentVolume k l w
  let D := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let θ := Real.exp (C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))
  let g := crossoverShiftedWishartRadialEnergyWeight (k:=k+1) (l:=l) r A C
  let f (y : J[l] → H[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (0 : F[k] → ℂ) (R y) Y i ^ w‖) *
      ENNReal.ofReal (Real.exp (C*∑ i, ginibreRingAngularGap Y i))
  have hS : MeasurableSet S := by
    apply (measurableSet_crossoverSpatialRadialProductCone _ _).inter
    rw [show {y : J[l] → H[k] | ∀ i, ‖R y i-1‖ ≤ r} =
      ⋂ i, {y | ‖R y i-1‖ ≤ r} by ext y; simp]
    apply MeasurableSet.iInter
    intro i
    have hR : Continuous (fun y : J[l] → H[k] ↦ R y i) :=
      (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
    exact measurableSet_le ((hR.sub continuous_const).norm.measurable) measurable_const
  have hT : MeasurableSet T := by
    rw [show T = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
      by ext Y; simp [T]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  have hPoint (y : J[l] → H[k]) (hy : y ∈ S) (Y : J[l] → U[k]) (hY : Y ∈ T) :
      ENNReal.ofReal (crossoverSpatialPhysicalPinReference W x (R y) Y) ≤
        (ENNReal.ofReal θ*g (R y))*f y Y := by
    refine (ENNReal.ofReal_le_ofReal (H hL x (R y) Y hr hr' hρ hρ' hq
      (fun i ↦ isHermitian_hermitianMatrixOfCoordinates (y i)) hy.2 hY hx)).trans_eq ?_
    let E := A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R y))|+
      C*ginibreWishartFieldClippedOperatorEnergy (R y)
    let P := ‖∏ i, ginibreRingOrdinaryRedistributedFactor (0 : F[k] → ℂ) (R y) Y i ^ w‖
    let Q := C*∑ i, ginibreRingAngularGap Y i
    have he : C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) +
          A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R y))| +
          C*ginibreWishartFieldClippedOperatorEnergy (R y) + Q =
        C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) + E + Q := by unfold E; ring
    rw [he, Real.exp_add,Real.exp_add]
    change ENNReal.ofReal (P*((θ*Real.exp E)*Real.exp Q)) =
      (ENNReal.ofReal θ*ENNReal.ofReal (Real.exp E))*(ENNReal.ofReal P*ENNReal.ofReal (Real.exp Q))
    have hθ : 0 ≤ θ := Real.exp_nonneg _
    have hP : 0 ≤ P := norm_nonneg _
    rw [ENNReal.ofReal_mul hP,ENNReal.ofReal_mul (mul_nonneg hθ (Real.exp_nonneg E)),ENNReal.ofReal_mul hθ]
    ac_rfl
  have hInner (y : J[l] → H[k]) (hy : y ∈ S) :
      ((∫⁻ Y in T, ENNReal.ofReal (crossoverSpatialPhysicalPinReference W x (R y) Y) ∂μ)/Z) ≤
      ENNReal.ofReal θ * (g (R y)*((∫⁻ Y in T, f y Y ∂μ)/Z)) := by
    have h := setLIntegral_mono' (μ:=μ) hT (hPoint y hy)
    have hFin : ENNReal.ofReal θ*g (R y) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hFin] at h
    simp only [div_eq_mul_inv]
    exact (mul_le_mul' h le_rfl).trans_eq (by ac_rfl)
  unfold crossoverSpatialPhysicalPinReferenceMass crossoverSpatialOrdinaryRegularWeightedMass
  rw [mul_left_comm (ENNReal.ofReal θ),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  refine setLIntegral_mono' hS fun y hy ↦ ?_
  change _ ≤ ENNReal.ofReal θ*(ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re))*
    (g (R y)*((∫⁻ Y in T, f y Y ∂μ)/Z)))
  exact (mul_le_mul' le_rfl (hInner y hy)).trans_eq (by ac_rfl)

end NHBandPoisson
