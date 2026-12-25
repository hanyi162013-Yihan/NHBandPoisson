module

public import NHBandPoisson.CrossoverPhysicalSpatialRegularMass
public import NHBandPoisson.CrossoverPhysicalSpatialDefectStrictMass

/-! The intact centered physical strict integral obeys the same
exponential Schur energy tail as the defective integral. -/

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

noncomputable def crossoverSpatialPhysicalRegularStrictMass (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q s : ℝ) : ℝ≥0∞ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let X₀ (t : P[k] → ℂ) := (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)
  let B (t : P[k] → ℂ) (i : J[l]) := T t-((ε:ℂ)*a i) • (1:M[k])
  let X₁ (t : P[k] → ℂ) := (W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t)
  let det (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y/Δ
  (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
    ∫⁻ t in {t : P[k] → ℂ | s ≤ X₀ t}, ENNReal.ofReal (Real.exp (-X₁ t)) *
      crossoverSpatialPhysicalJointRegularMass k l W z' (det t) r q

noncomputable def crossoverSpatialPhysicalRegularStrictMass_with_angularReserve (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q s η : ℝ) : ℝ≥0∞ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let X₀ (t : P[k] → ℂ) := (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)
  let B (t : P[k] → ℂ) (i : J[l]) := T t-((ε:ℂ)*a i) • (1:M[k])
  let X₁ (t : P[k] → ℂ) := (W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t)
  let det (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y/Δ
  (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
    ∫⁻ t in {t : P[k] → ℂ | s ≤ X₀ t}, ENNReal.ofReal (Real.exp (-X₁ t)) *
      crossoverSpatialPhysicalJointRegularMass k l W z'
        (fun R Y ↦ (Real.exp (η*∑ i, ginibreRingAngularGap Y i):ℂ) * det t R Y) r q

theorem crossoverSpatialPhysicalRegularStrictMass_with_zeroReserve
    (k l W : ℕ) (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q s : ℝ) :
    crossoverSpatialPhysicalRegularStrictMass_with_angularReserve k l W x U z a ε r q s 0 =
      crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r q s := by
  simp only [crossoverSpatialPhysicalRegularStrictMass_with_angularReserve,crossoverSpatialPhysicalRegularStrictMass,
    zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul]

noncomputable def crossoverSpatialPhysicalRegularStrictMass_on_energyTail (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q s eA eP b : ℝ) : ℝ≥0∞ :=
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let X₀ (t : P[k] → ℂ) := (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)
  let B (t : P[k] → ℂ) (i : J[l]) := T t-((ε:ℂ)*a i) • (1:M[k])
  let X₁ (t : P[k] → ℂ) := (W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t)
  let det (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y/Δ
  (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
    ∫⁻ t in {t : P[k] → ℂ | s ≤ X₀ t}, ENNReal.ofReal (Real.exp (-X₁ t)) *
      crossoverSpatialPhysicalJointRegularMass k l W z'
        (fun R Y ↦ if b ≤ eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) +
          eA*∑ i, ginibreRingAngularGap Y i then det t R Y else 0) r q

theorem crossoverSpatialPhysicalRegularStrictMass_on_energyTail_le
    (k l W : ℕ) (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ)
    (ε r q s eA eP b : ℝ) :
    crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x U z a ε r q s eA eP b ≤
      ENNReal.ofReal (Real.exp (-b)) *
        (ENNReal.ofReal (Real.exp (eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) *
          crossoverSpatialPhysicalRegularStrictMass_with_angularReserve k l W x U z a ε r q s eA) := by
  let P := eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  unfold crossoverSpatialPhysicalRegularStrictMass_on_energyTail
    crossoverSpatialPhysicalRegularStrictMass_with_angularReserve
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    mul_left_comm (ENNReal.ofReal (Real.exp _)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (lintegral_mono fun t ↦ ?_)
  rw [mul_left_comm (ENNReal.ofReal (Real.exp _))]
  refine mul_le_mul' le_rfl
    (crossoverSpatialPhysicalJointRegularMass_le_of_norm_le _ _ _ (Real.exp_nonneg _) ?_)
  intro R Y
  split_ifs with h
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),← mul_assoc,
      ← Real.exp_add]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith))
  · simp only [norm_zero]
    positivity

set_option maxHeartbeats 9800000 in
theorem exists_crossoverSpatialPhysicalRegularStrictMass_le_with_angularReserve
    (k : ℕ) {β τ H₀ η : ℝ} (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hH₀ : 0 < H₀) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 → 0 < W → (l+1:ℝ)/W ≤ H₀ →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → (W:ℝ)*(l+1:ℝ)*ε^2 = 1 →
    0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d →
    q ≤ ρ^2 → (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ {D₀ A₀ : ℝ}, 0 ≤ D₀ →
    (∀ i, ‖a i‖ ≤ A₀) → (∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ D₀) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let m := crossoverSpatialOrdinaryRegularWeightedMass k l W z' r q (C+η)
      (crossoverShiftedWishartRadialEnergyWeight r A C)
    m ≠ ⊤ → ∀ s : ℝ,
      crossoverSpatialPhysicalRegularStrictMass_with_angularReserve k l W x U z a ε r q s η ≤
      m * ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K C *
        Real.exp (D₀/8 + (21/2)*(k+1:ℝ)*A₀^2 - s/5)) := by
  let θ := (8*(2*(k+1:ℝ)*H₀))⁻¹
  have hθ : 0 < θ := by unfold θ; positivity
  have hθH : θ*(2*(k+1:ℝ)*H₀) ≤ 1/8 := by
    unfold θ
    have h : 2*(k+1:ℝ)*H₀ ≠ 0 := by positivity
    field_simp
    linarith
  obtain ⟨b,hb,d,K,C,A,hd,hK,hC,hA,HJoint⟩ :=
    exists_crossoverSpatialPhysicalJointRegularMass_le_with_angularReserve k hη hβ hτ hθ
  refine ⟨b,hb,d,K,C,A,hd,hK,hC,hA,?_⟩
  intro l W hL hbL hW hAspect x hx z D a ε r ρ q hz hScale hr hrd hρ hρd hq hxSize
    D₀ A₀ hD₀ ha hD U hU V hV z' m hm s
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let B (t : P[k] → ℂ) := (ε:ℂ)⁻¹ • T t
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
  let det (t : P[k] → ℂ) R Y :=
    ginibreRingSpatialSpecialRadialFactor z (fun i => T t-((ε:ℂ)*a i) • (1:M[k])) a ε V U R Y/Δ
  let f (t : P[k] → ℂ) := crossoverSpatialPhysicalJointRegularMass k l W z'
    (fun R Y ↦ (Real.exp (η*∑ i,ginibreRingAngularGap Y i):ℂ)*det t R Y) r q
  have hε : (ε:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    simp [he] at hScale
  have hF (t : P[k] → ℂ) : f t ≤ ENNReal.ofReal (crossoverSpatialDefectFrameFactor x (B t) D a ε τ θ K C)*m := by
    have h := HJoint hL (W := W) hbL x hx z (B t) D a ε r ρ q hz hr hrd hρ hρd hq hxSize U hU hV
    dsimp only at h
    have hT (i : J[l]) : (ε:ℂ) • (B t-a i • (1:M[k])) = T t-((ε:ℂ)*a i) • (1:M[k]) := by
      unfold B
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hε,one_smul]
    simp_rw [hT] at h
    exact h
  have hB := norm_ginibreFramePhysicalPrefix_le_polynomial x
  have hStrict := lintegral_crossoverSpatialDefectWeightedStrict_le hL x (ginibrePhysicalSchurHeight_pos x)
    hB (Nat.cast_pos.mpr hW) hθ.le hAspect hθH hD₀ z D a ha hD ε hScale f m hm hF s
  change crossoverSpatialPhysicalRegularStrictMass_with_angularReserve k l W x U z a ε r q s η ≤ _ at hStrict
  refine hStrict.trans_eq ?_
  unfold crossoverSpatialDefectSchurFrameEnvelope ginibrePhysicalSchurFrameEnvelope
  congr 2
  have he :
      K*(1+(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)) +
        C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) + D₀/8 +
        (21/2)*(k+1:ℝ)*A₀^2-s/5 =
      K*(1+(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)) +
        C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) +
        (D₀/8+(21/2)*(k+1:ℝ)*A₀^2-s/5) := by ring
  rw [he, Real.exp_add]
  ac_rfl

set_option maxHeartbeats 9800000 in
theorem exists_crossoverSpatialPhysicalRegularStrictMass_le (k : ℕ) {β τ H₀ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hH₀ : 0 < H₀) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 → 0 < W → (l+1:ℝ)/W ≤ H₀ →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → (W:ℝ)*(l+1:ℝ)*ε^2 = 1 →
    0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d →
    q ≤ ρ^2 → (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ {D₀ A₀ : ℝ}, 0 ≤ D₀ →
    (∀ i, ‖a i‖ ≤ A₀) → (∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ D₀) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let m := crossoverSpatialOrdinaryRegularWeightedMass k l W z' r q C
      (crossoverShiftedWishartRadialEnergyWeight r A C)
    m ≠ ⊤ → ∀ s : ℝ,
      crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r q s ≤
      m * ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K C *
        Real.exp (D₀/8 + (21/2)*(k+1:ℝ)*A₀^2 - s/5)) := by
  obtain ⟨b,hb,d,K,C,A,hd,hK,hC,hA,H⟩ :=
    exists_crossoverSpatialPhysicalRegularStrictMass_le_with_angularReserve k (η:=0) le_rfl hβ hτ hH₀
  refine ⟨b,hb,d,K,C,A,hd,hK,hC,hA,?_⟩
  intro l W
  simpa only [add_zero,crossoverSpatialPhysicalRegularStrictMass_with_zeroReserve] using H (l:=l) (W:=W)

end NHBandPoisson
