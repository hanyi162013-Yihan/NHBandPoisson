module

public import NHBandPoisson.CrossoverPhysicalSpatialEnergyDefectBound
public import NHBandPoisson.CrossoverSpatialOrdinaryRadialEnergyLimit

/-! At a fixed frame and strict Schur matrix, the exact absolute
spatial determinant on the mixed defect event is bounded by the
weighted ordinary defect integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "P[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "V[" k "," l "]" => Matrix (J[l] × F[k]) F[k] ℂ
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

noncomputable def crossoverSpatialPhysicalJointDefectMass (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (f : (J[l] → M[k]) → (J[l] → U[k]) → ℂ) (r q : ℝ) : ℝ≥0∞ := by
  classical
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
  let F (x : J[l] → H[k]) (Y : J[l] → U[k]) :=
    let S := crossoverWishartRadiusDefectSites r (R x)
    let A := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
    if S.Nonempty ∨ A.Nonempty then
      ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖ *
        ‖f (R x) Y‖)
    else 0
  exact (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) *
        ((∫⁻ Y : J[l] → U[k], F x Y ∂η)/crossoverCompactAngularTangentVolume k l w)

def crossoverSpatialDefectFrameFactor {k l : ℕ} (x : X[k,l]) (B D : M[k]) (a : J[l] → ℂ)
    (ε τ θ K C : ℝ) : ℝ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
  let M₁ := ginibreRingSpatialResidualBySite V B D a ε
  ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ * Real.exp
    (K*(1+(j:ℝ)) + θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁) +
      C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))

set_option maxHeartbeats 9000000 in
theorem exists_crossoverSpatialPhysicalJointDefectMass_le (k : ℕ) {β τ θ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K B₀ C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 1 ≤ B₀ ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (B D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d →
    (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card P[k]
    let p := Fintype.card (P[k] ⊕ P[k])
    let H := B₀*(1+(l+1:ℝ))^2
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let det (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
      ginibreRingSpatialSpecialRadialFactor z (fun i => (ε:ℂ) • (B-a i • 1)) a ε V U R Y / Δ
    crossoverSpatialPhysicalJointDefectMass k l W z' det r q ≤
      ENNReal.ofReal (crossoverSpatialDefectFrameFactor x B D a ε τ θ K C) *
        crossoverSpatialOrdinaryDefectWeightedMass k l W p z' r ρ q H C
          (crossoverShiftedWishartRadialEnergyWeight r A C) := by
  obtain ⟨b,hb,d,K,B₀,C,A,hd,hK,hB₀,hC,hA,HSpecial⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_energy_with_defects_at_zero k hβ hτ hθ
  refine ⟨b,hb,d,K,B₀,C,A,hd,hK,hB₀,hC,hA,?_⟩
  intro l W hL hbL x hx z B D a ε r ρ q hz hr hrd hρ hρd hxSize U hU V hV Δ p H z' det
  classical
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let Θ := crossoverCompactAngularTangentVolume k l w
  let c := ENNReal.ofReal (crossoverSpatialDefectFrameFactor x B D a ε τ θ K C)
  let g := crossoverShiftedWishartRadialEnergyWeight (k := k+1) (l := l) r A C
  let R (u : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (u i)
  let f (u : J[l] → H[k]) (Y : J[l] → U[k]) :=
    let S := crossoverWishartRadiusDefectSites r (R u)
    let I := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
    if S.Nonempty ∨ I.Nonempty then
      ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖ *
        ‖det (R u) Y‖)
    else 0
  let h (u : J[l] → H[k]) := crossoverSpatialOrdinaryDefectKernel w p z' r ρ q H C (R u)
  have hNorm (u : J[l] → H[k]) (Y : J[l] → U[k]) :
      f u Y ≤ (c*g (R u))*h u Y := by
    let S := crossoverWishartRadiusDefectSites r (R u)
    let I := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
    by_cases hSI : S.Nonempty ∨ I.Nonempty
    · have hR (i : J[l]) : (R u i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates (u i)
      have he := HSpecial hL hbL x hx z (R u) Y B D a ε r ρ hz hr hrd hρ hρd hR hxSize U hU hV
      let F := crossoverSpatialDefectFrameFactor x B D a ε τ θ K C
      let Z := Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
        C*ginibreWishartFieldClippedOperatorEnergy (R u))
      let Q := Real.exp (C*∑ i, ginibreRingAngularGap Y i)
      let P₁ := ∏ i ∈ S, (H*(1+‖R u i‖))^p
      let P₂ := ((H*(2+r))^p)^(crossoverAngularRadiusDefectSites ρ Y).card
      let J₀ := ‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖
      have hReal : ‖det (R u) Y‖ ≤ F*Z*Q*P₁*P₂ := by
        refine he.trans_eq ?_
        dsimp only [F,Z,Q,P₁,P₂,crossoverSpatialDefectFrameFactor]
        have hE : K * (1 + (ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ : ℝ)) +
            θ * ((l+1:ℝ)*ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite V B D a ε)) +
            A * |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))| +
            C * (1 + (ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) +
              ginibreWishartFieldClippedOperatorEnergy (R u) + ∑ i, ginibreRingAngularGap Y i)) =
            (K*(1+(ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ : ℝ)) +
              θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite V B D a ε)) +
              C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) +
            (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
              C*ginibreWishartFieldClippedOperatorEnergy (R u)) +
            C*(∑ i, ginibreRingAngularGap Y i) := by ring
        rw [hE, Real.exp_add, Real.exp_add]
        dsimp only [S,H,p,V]
        ac_rfl
      have hF : 0 ≤ F := by unfold F crossoverSpatialDefectFrameFactor; positivity
      change (if S.Nonempty ∨ I.Nonempty then ENNReal.ofReal (J₀*‖det (R u) Y‖) else 0) ≤ _
      rw [ite_eq_left hSI]
      have hh : h u Y = ENNReal.ofReal (J₀*P₁*P₂*Q) := by
        change (if S.Nonempty ∨ I.Nonempty then _ else _) = _
        rw [ite_eq_left hSI]
      rw [hh]
      dsimp only [c,g,crossoverShiftedWishartRadialEnergyWeight]
      change ENNReal.ofReal (J₀*‖det (R u) Y‖) ≤
        (ENNReal.ofReal F*ENNReal.ofReal Z)*ENNReal.ofReal (J₀*P₁*P₂*Q)
      rw [← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (mul_nonneg hF (Real.exp_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hReal (norm_nonneg _)).trans_eq (by ring)
    · change (if S.Nonempty ∨ I.Nonempty then _ else _) ≤ _
      rw [ite_eq_right hSI]
      exact bot_le
  have hInner (u : J[l] → H[k]) :
      (∫⁻ Y, f u Y ∂η)/Θ ≤ c * (((∫⁻ Y, h u Y ∂η)/Θ)*g (R u)) := by
    have hI := lintegral_mono (μ := η) (hNorm u)
    have hTop : c*g (R u) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hTop] at hI
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (mul_le_mul' hI le_rfl).trans_eq (by ac_rfl)
  let B₁ := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  change B₁*(∫⁻ u in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R u i).trace.re)) * ((∫⁻ Y, f u Y ∂η)/Θ)) ≤
    c*(B₁*(∫⁻ u in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R u i).trace.re)) * (((∫⁻ Y, h u Y ∂η)/Θ)*g (R u))))
  rw [mul_left_comm c B₁, ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  refine setLIntegral_mono' (measurableSet_crossoverSpatialRadialProductCone _ _) fun u _ => ?_
  exact (mul_le_mul' le_rfl (hInner u)).trans_eq (by ac_rfl)

end NHBandPoisson
