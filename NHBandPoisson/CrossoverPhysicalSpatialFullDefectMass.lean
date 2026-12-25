module

public import NHBandPoisson.CrossoverSpatialAllDefectPrefactors
public import NHBandPoisson.CrossoverSpatialOrdinaryFullMoment
public import NHBandPoisson.CrossoverPositiveDefectRetainedField
public import NHBandPoisson.CrossoverOpenFrameGaussianMoments

/-! The simultaneous-defect determinant estimate compares the full
physical ordinary integral to the radial-angular envelope. The
retained frame transfer and the strict residual reserve stay explicit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "P[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPhysicalJointFullMass (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (f : (J[l] → M[k]) → (J[l] → U[k]) → ℂ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
  let F (x : J[l] → H[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖ *
      ‖f (R x) Y‖)
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) *
        ((∫⁻ Y : J[l] → U[k], F x Y ∂η)/crossoverCompactAngularTangentVolume k l w)

def crossoverSpatialPositiveDeletedCost {k l : ℕ} (x : X[k,l]) (T : Finset J[l]) : ℝ :=
  ∑ i∈T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
    schurScalarCoercivityConstant)

def crossoverSpatialPositiveRetainedFactor {k l : ℕ} (x : X[k,l])
    (T : Finset J[l]) (τ K C H₀ : ℝ) : ℝ :=
  let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
  let j := crossoverOpenFrameGreedyIntervalCount τ y
  let p := Fintype.card (P[k] ⊕ P[k])
  Real.exp (K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+ginibreFrameFieldEnergy y+
    crossoverSpatialPositiveDeletedCost x T)) * (H₀*(l+1:ℝ))^(p*(6*T.card))

set_option maxHeartbeats 7200000 in
theorem exists_crossoverSpatialPhysicalJointFullMass_le (k : ℕ) {τ θ : ℝ}
    (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A H₀ : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧ 1 ≤ H₀ ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
    ∀ (z : F[k] → ℂ) (B D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d/2 →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card P[k]
    let p := Fintype.card (P[k] ⊕ P[k])
    let H := (Real.exp C*H₀)*(1+(l+1:ℝ))^2
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let det (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
      ginibreRingSpatialSpecialRadialFactor z (fun i => (ε:ℂ) • (B-a i • 1)) a ε V U R Y / Δ
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    let E := crossoverSpatialPositiveRetainedFactor x T τ K C H₀
    crossoverSpatialPhysicalJointFullMass k l W z' det ≤
      ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))) *
      (ENNReal.ofReal E *
        crossoverSpatialOrdinaryFullWeightedMass k l W p z' r ρ q H C
          (crossoverShiftedWishartRadialEnergyWeight r A C)) := by
  obtain ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,HS⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_all_defects_at_zero k hτ hθ
  refine ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,?_⟩
  intro l W hL hbL x T hx z B D a ε r ρ q hz hr hrd hρ hρd U hU V hV Δ p H z' det M₁ E
  classical
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let Θ := crossoverCompactAngularTangentVolume k l w
  let F₀ := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
    Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))
  let c := ENNReal.ofReal F₀*ENNReal.ofReal E
  let g := crossoverShiftedWishartRadialEnergyWeight (k:=k+1) (l:=l) r A C
  let R (u : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (u i)
  let f (u : J[l] → H[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖ *
      ‖det (R u) Y‖)
  let h (u : J[l] → H[k]) := crossoverSpatialOrdinaryFullKernel w p z' r ρ q H C (R u)
  let v := H₀*(l+1:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity [zero_lt_one.trans_le hH₀]
  have hp : 1 ≤ p := by
    apply Nat.succ_le_of_lt
    unfold p
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    positivity
  have hH : v*Real.exp C ≤ H := by
    unfold v H
    rw [mul_comm (Real.exp C),mul_assoc]
    have hv' : (l+1:ℝ) ≤ (1+(l+1:ℝ))^2 := by
      nlinarith [sq_nonneg (l+1:ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hv' (show 0 ≤ H₀*Real.exp C by positivity [zero_lt_one.trans_le hH₀])]
  have hE₀ : 0 ≤ E := by unfold E crossoverSpatialPositiveRetainedFactor; positivity [hv]
  have hF₀ : 0 ≤ F₀ := by unfold F₀; positivity
  have hNorm (u : J[l] → H[k]) (Y : J[l] → U[k]) : f u Y ≤ (c*g (R u))*h u Y := by
    let S := crossoverWishartRadiusDefectSites r (R u)
    let I := crossoverAngularRadiusDefectSites ρ Y
    let m := 6*T.card+S.card+I.card
    let Q := Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
      C*ginibreWishartFieldClippedOperatorEnergy (R u))
    let A₀ := Real.exp (C*∑ i, ginibreRingAngularGap Y i)
    let P₁ := ∏ i∈S, (H*(1+‖R u i‖))^p
    let P₂ := ((H*(2+r))^p)^I.card
    let J₀ := ‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
    let j := crossoverOpenFrameGreedyIntervalCount τ y
    let c₀ := crossoverSpatialPositiveDeletedCost x T
    let L := K*(1+(j:ℝ)+T.card)+C*(1+6*(T.card:ℝ)+ginibreFrameFieldEnergy y+c₀)
    have hR (i : J[l]) : (R u i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates (u i)
    have hPoint := HS hL hbL x T hx z (R u) Y B D a ε r ρ hz hR hr hrd hρ hρd U hU hV
    have hj : ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog
        (crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T)) τ = j := by
      rw [crossoverPositiveClippedTransfer_eq_triangularUnit]
      rfl
    dsimp only at hPoint
    rw [hj] at hPoint
    have hExpr :
        K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+
          A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
          C*(1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy (R u)+
            (∑ i, ginibreRingAngularGap Y i)+c₀) =
        θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+L+
          (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
            C*ginibreWishartFieldClippedOperatorEnergy (R u))+
          C*(∑ i, ginibreRingAngularGap Y i)+C*((S.card:ℝ)+I.card) := by
      unfold m L
      push_cast
      ring
    change ‖det (R u) Y‖ ≤ ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*Real.exp
      (K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+
        A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
        C*(1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy (R u)+
          (∑ i, ginibreRingAngularGap Y i)+c₀)) *
      (v^(p*m)*∏ i∈S, (1+‖R u i‖)^p) at hPoint
    rw [hExpr,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add] at hPoint
    have hFact := crossoverAllDefectPrefactors_le hv hC.le hr hH hp (6*T.card) S I
      (fun i => ‖R u i‖) (fun _ => norm_nonneg _)
    have hReal : ‖det (R u) Y‖ ≤ F₀*E*Q*P₁*P₂*A₀ := by
      refine hPoint.trans ?_
      have hDom := mul_le_mul_of_nonneg_left hFact
        (show 0 ≤ F₀*Real.exp L*Q*A₀ by unfold Q A₀; positivity)
      have hEs : E = Real.exp L*v^(p*(6*T.card)) := rfl
      rw [hEs]
      convert hDom using 1 <;> dsimp only [Q,A₀,F₀,P₁,P₂,m] <;> ring
    change ENNReal.ofReal (J₀*‖det (R u) Y‖) ≤
      ((ENNReal.ofReal F₀*ENNReal.ofReal E)*ENNReal.ofReal Q)*ENNReal.ofReal (J₀*P₁*P₂*A₀)
    rw [← ENNReal.ofReal_mul hF₀,← ENNReal.ofReal_mul (mul_nonneg hF₀ hE₀),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hF₀ hE₀) (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hReal (norm_nonneg _)).trans_eq (by ring))
  have hInner (u : J[l] → H[k]) :
      (∫⁻ Y, f u Y ∂η)/Θ ≤ c * (((∫⁻ Y, h u Y ∂η)/Θ)*g (R u)) := by
    have hI := lintegral_mono (μ:=η) (hNorm u)
    have hTop : c*g (R u) ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hTop] at hI
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (mul_le_mul' hI le_rfl).trans_eq (by ac_rfl)
  let B₁ := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  change B₁*(∫⁻ u in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R u i).trace.re))*((∫⁻ Y, f u Y ∂η)/Θ)) ≤ _
  have hTop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let ρ₀ := (volume : Measure (J[l] → H[k])).restrict (crossoverSpatialRadialProductCone (k+1) (l+1))
  let w₀ (u : J[l] → H[k]) := ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R u i).trace.re))
  have hI := mul_le_mul' (a:=B₁) le_rfl
    (lintegral_mono (μ:=ρ₀) (fun u => mul_le_mul' (a:=w₀ u) le_rfl (hInner u)))
  refine hI.trans_eq ?_
  simp_rw [show ∀ u : J[l] → H[k], w₀ u*(c*(((∫⁻ Y, h u Y ∂η)/Θ)*g (R u))) =
    c*(w₀ u*(((∫⁻ Y, h u Y ∂η)/Θ)*g (R u))) by intro u; ac_rfl]
  rw [lintegral_const_mul' _ _ hTop]
  let L := ∫⁻ u, w₀ u*(((∫⁻ Y, h u Y ∂η)/Θ)*g (R u)) ∂ρ₀
  change B₁*(c*L) = ENNReal.ofReal F₀*(ENNReal.ofReal E*(B₁*L))
  unfold c
  ac_rfl

end NHBandPoisson
