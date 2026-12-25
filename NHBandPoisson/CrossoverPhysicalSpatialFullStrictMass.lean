module

public import NHBandPoisson.CrossoverPhysicalSpatialFullDefectMass
public import NHBandPoisson.CrossoverPhysicalDefectStrictReserve

/-! The strict Schur integral on a positive defect sector leaves
only bounded-source constants, the polynomial radial-angular mass,
and the retained positive frame factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ
local notation "I[" k "]" => F[k] × F[k]

noncomputable def crossoverSpatialPhysicalFullStrictMass (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) : ℝ≥0∞ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let B (t : P[k] → ℂ) (i : J[l]) := T t-((ε:ℂ)*a i) • (1:M[k])
  let X₁ (t : P[k] → ℂ) := (W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t)
  let det (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y/Δ
  (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
    ∫⁻ t, ENNReal.ofReal (Real.exp (-X₁ t)) *
      crossoverSpatialPhysicalJointFullMass k l W z' (det t)


set_option maxHeartbeats 9800000 in
theorem exists_crossoverSpatialPhysicalFullStrictMass_le (k : ℕ) {τ H : ℝ}
    (hτ : 0 ≤ τ) (hH : 0 < H) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A H₀ : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧ 1 ≤ H₀ ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 → 0 < W → (l+1:ℝ)/W ≤ H →
    ∀ (x : X[k,l]) (E : Finset J[l]),
    ∀ (z : F[k] → ℂ) (D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → (W:ℝ)*(l+1:ℝ)*ε^2 = 1 →
    0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d/2 →
    (∀ i ∉ E, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
    ∀ {D₀ A₀ : ℝ}, 0 ≤ D₀ →
    (∀ i, ‖a i‖ ≤ A₀) → (∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ D₀) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let p := Fintype.card (I[k] ⊕ I[k])
    let H₁ := (Real.exp C*H₀)*(1+(l+1:ℝ))^2
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let m := crossoverSpatialOrdinaryFullWeightedMass k l W p z' r ρ q H₁ C
      (crossoverShiftedWishartRadialEnergyWeight r A C)
    m ≠ ⊤ →
      crossoverSpatialPhysicalFullStrictMass k l W x U z a ε ≤
        (ENNReal.ofReal
          (‖(ginibreFramePhysicalJacobian x)^(k+1)‖*crossoverSpatialPositiveRetainedFactor x E τ K C H₀)) *
        (m * ENNReal.ofReal (Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2) *
          (2*((l+1:ℝ)*(k+1:ℝ)))^Fintype.card P[k])) := by
  let θ := (8*(2*(k+1:ℝ)*H))⁻¹
  have hθ : 0 < θ := by unfold θ; positivity
  have hθH : θ*(2*(k+1:ℝ)*H) ≤ 1/8 := by
    unfold θ
    have h : 2*(k+1:ℝ)*H ≠ 0 := by positivity
    field_simp
    linarith
  obtain ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,HJoint⟩ :=
    exists_crossoverSpatialPhysicalJointFullMass_le k hτ hθ
  refine ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,?_⟩
  intro l W hL hbL hW hAspect x E z D a ε r ρ q hz hScale hr hrd hρ hρd hxSize
    D₀ A₀ hD₀ ha hD U hU V hV p H₁ z' m hm
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let B (t : P[k] → ℂ) := (ε:ℂ)⁻¹ • T t
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let det (t : P[k] → ℂ) R Y :=
    ginibreRingSpatialSpecialRadialFactor z (fun i => T t-((ε:ℂ)*a i) • (1:M[k])) a ε V U R Y/Δ
  let f (t : P[k] → ℂ) := crossoverSpatialPhysicalJointFullMass k l W z' (det t)
  have hε : (ε:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    simp [he] at hScale
  let Q := ENNReal.ofReal (crossoverSpatialPositiveRetainedFactor x E τ K C H₀)
  have hQ : Q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF (t : P[k] → ℂ) : f t ≤ ENNReal.ofReal
      (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *Real.exp
        (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite V (B t) D a ε))))*(Q*m) := by
    have h := HJoint hL (W:=W) hbL x E hxSize z (B t) D a ε r ρ q hz hr hrd hρ hρd U hU hV
    dsimp only at h
    have hT (i : J[l]) : (ε:ℂ) • (B t-a i • (1:M[k])) = T t-((ε:ℂ)*a i) • (1:M[k]) := by
      unfold B
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hε,one_smul]
    simp_rw [hT] at h
    exact h
  have hStrict := lintegral_crossoverPhysicalDefectStrictReserve_le hL x
    (Nat.cast_pos.mpr hW) hθ.le hAspect hθH hD₀ z D a ha hD ε hScale f (Q*m)
    (ENNReal.mul_ne_top hQ hm) hF
  change crossoverSpatialPhysicalFullStrictMass k l W x U z a ε ≤ _ at hStrict
  refine hStrict.trans_eq ?_
  unfold Q
  rw [mul_assoc ‖(ginibreFramePhysicalJacobian x)^(k+1)‖]
  rw [ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_mul (norm_nonneg _)]
  ac_rfl

end NHBandPoisson
