module

public import NHBandPoisson.CrossoverSpatialPhysicalPinReferenceMass

/-! The uniform pointwise spatial comparison integrates over the exact
regular radial-angular coordinates with the same source-free reference. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPhysicalPinDifferenceMass (k l W : ℕ) (x : X[k,l]) (V : N[k,l])
    (ξ : F[k] → ℂ) (B : M[k]) (a : J[l] → ℂ) (r q : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re)) *
      ((∫⁻ Y in A, ENNReal.ofReal
        ‖crossoverSpatialPhysicalPinWeight W x V ξ B a (R y) Y -
          crossoverSpatialPhysicalPinWeight W x V ξ B 0 (R y) Y‖ ∂μ) /
        crossoverCompactAngularTangentVolume k l w)

set_option maxHeartbeats 6300000 in
theorem exists_crossoverSpatialPhysicalPinDifferenceMass_le (k : ℕ)
    {H K B A : ℝ} (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ s₀ C W₀ : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < W₀ ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → k+1 ≤ W → W₀ ≤ W → (l+1:ℝ)/W ≤ A →
      ∀ (x : X[k,l]) (ξ : F[k] → ℂ) (T : M[k]) (a : J[l] → ℂ) (V : N[k,l]) {s r q : ℝ},
      0 ≤ s → s ≤ s₀ → r ≤ s → q ≤ s^2 →
      (∀ i, ‖ginibreFrameAnchoredPrefix x i‖ ≤ H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s) →
      (∀ i, ‖a i‖ ≤ K) → ‖Matrix.diagonal ξ‖ ≤ B → ‖T‖ ≤ B →
      T.trace = (Matrix.diagonal ξ).trace → Vᴴ*V = 1 →
      V*Vᴴ+(ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))*
        (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))ᴴ = 1 →
      crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ T a r q ≤
        ENNReal.ofReal (C*((Real.sqrt (W:ℝ))⁻¹+s+(W:ℝ)⁻¹)) *
          crossoverSpatialPhysicalPinReferenceMass k l W x r q := by
  obtain ⟨s₀,C,W₀,hs₀,hC,hW₀,HCompare⟩ := exists_norm_crossoverSpatialPhysicalPinWeight_sub_le
    k hH hK hB hA
  refine ⟨s₀,C,W₀,hs₀,hC,hW₀,?_⟩
  intro l W hL hRank hWide hRatio x ξ T a V s r q hs hs' hr hq hHeight hStep ha hD hT hTrace hV hProj
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let E := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let Z := crossoverCompactAngularTangentVolume k l (W-(k+1))
  let c := ENNReal.ofReal (C*((Real.sqrt (W:ℝ))⁻¹+s+(W:ℝ)⁻¹))
  let f (y : J[l] → H[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (crossoverSpatialPhysicalPinReference W x (R y) Y)
  have hS : MeasurableSet S := by
    apply (measurableSet_crossoverSpatialRadialProductCone _ _).inter
    rw [show {y : J[l] → H[k] | ∀ i, ‖R y i-1‖ ≤ r} =
      ⋂ i, {y | ‖R y i-1‖ ≤ r} by ext y; simp]
    apply MeasurableSet.iInter
    intro i
    have hR : Continuous (fun y : J[l] → H[k] ↦ R y i) :=
      (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
    exact measurableSet_le ((hR.sub continuous_const).norm.measurable) measurable_const
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
      by ext Y; simp [E]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  have hPoint (y : J[l] → H[k]) (hy : y ∈ S) (Y : J[l] → U[k]) (hY : Y ∈ E) :
      ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T a (R y) Y -
        crossoverSpatialPhysicalPinWeight W x V ξ T 0 (R y) Y‖ ≤ c*f y Y := by
    have hA (i : J[l]) : ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ s :=
      (sq_le_sq₀ (norm_nonneg _) hs).mp ((norm_sq_unitary_sub_le_angularStepEnergy _ _).trans ((hY i).le.trans hq))
    have h := HCompare hL hRank hWide hRatio x (R y) Y ξ T a V hs hs' hHeight hStep
      (fun i ↦ (hy.2 i).trans hr) hA ha hD hT hTrace hV hProj
    let b := C*((Real.sqrt (W:ℝ))⁻¹+s+(W:ℝ)⁻¹)
    have hb : 0 ≤ b := by unfold b; positivity
    change _ ≤ ENNReal.ofReal b*ENNReal.ofReal (crossoverSpatialPhysicalPinReference W x (R y) Y)
    rw [← ENNReal.ofReal_mul hb,mul_comm b]
    exact ENNReal.ofReal_le_ofReal h
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hInner (y : J[l] → H[k]) (hy : y ∈ S) :
      ((∫⁻ Y in E, ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T a (R y) Y -
        crossoverSpatialPhysicalPinWeight W x V ξ T 0 (R y) Y‖ ∂μ)/Z) ≤
      c*((∫⁻ Y in E, f y Y ∂μ)/Z) := by
    have h := setLIntegral_mono' (μ:=μ) hE (hPoint y hy)
    rw [lintegral_const_mul' _ _ hc] at h
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul' h (le_refl Z⁻¹)
  unfold crossoverSpatialPhysicalPinDifferenceMass crossoverSpatialPhysicalPinReferenceMass
  change _ ≤ c*_
  rw [mul_left_comm c,← lintegral_const_mul' _ _ hc]
  apply mul_le_mul' le_rfl
  refine setLIntegral_mono' hS fun y hy ↦ ?_
  change _ ≤ c*(ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re))*
    ((∫⁻ Y in E, f y Y ∂μ)/Z))
  exact (mul_le_mul' le_rfl (hInner y hy)).trans_eq (by ac_rfl)

end NHBandPoisson
