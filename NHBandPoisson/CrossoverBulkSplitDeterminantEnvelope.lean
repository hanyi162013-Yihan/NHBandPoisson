module

public import NHBandPoisson.CrossoverBulkMixedSectorEnvelope
public import NHBandPoisson.CrossoverBulkSpecialAllDefectBound
public import NHBandPoisson.CrossoverSpatialAllDefectPrefactors

/-! The special determinant estimate has separate positive and radial
weights before it is integrated in the mixed polar law. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => F[k]×F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 7500000 in
theorem exists_crossoverBulkSplitDeterminantEnvelope_le (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ d C A H₀ : ℝ, 0<d ∧ 0<C ∧ 0≤A ∧ 1≤H₀ ∧
    ∀ {τ θ : ℝ}, 0≤τ → 0<θ → ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0≤K ∧
    ∀ {l : ℕ}, 3≤l+1 → b≤l+1 → ∀ (x : X[k,l]) (T : Finset J[l]),
      (∀ i∉T,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d/8) →
    ∀ (s : ℂ),δ≤1-‖s‖^2 → ∀ (z : F[k]→ℂ) (R : J[l]→M[k])
      (Y : J[l]→ComplexUnitary F[k]) (B D : M[k]) (a : J[l]→ℂ) (ε r q : ℝ),
      Matrix.diagonal z=s • (1:M[k])+(ε:ℂ) • D →
      0≤r → r≤d → 0≤q → q+Real.pi/(l+1:ℝ)≤d/2 →
    ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
      let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V*Vᴴ=1 →
      let R' (i : J[l]) := R i-(‖s‖^2:ℝ) • (1:M[k])
      let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2) : ℂ)^Fintype.card P[k]
      let p := Fintype.card (P[k]⊕P[k])
      let g := (Real.exp C)*(H₀*(l+1:ℝ))
      let F₀ := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*crossoverSpatialPositiveRetainedFactor x T τ K C H₀
      let M₁ := ginibreRingSpatialResidualBySite V B D a ε
      ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1:M[k])+(ε:ℂ) • (B-a i • 1))
          a ε V U R' Y / Δ‖ₑ ≤
      ENNReal.ofReal (F₀*Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))*
        Real.exp (C*∑ i,ginibreRingAngularGap Y i)*((g*(2+r))^p)^(crossoverAngularRadiusDefectSites q Y).card) *
          crossoverBulkRadialDeterminantWeight r A C g p R := by
  obtain ⟨d,C,A,H₀,hd,hC,hA,hH₀,HSpec⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_all_defects_in_bulk_fixed_radius k hδ
  refine ⟨d,C,A,H₀,hd,hC,hA,hH₀,?_⟩
  intro τ θ hτ hθ
  obtain ⟨b,hb,K,hK,HS⟩ := HSpec hτ hθ
  refine ⟨b,hb,K,hK,?_⟩
  intro l hL hbL x T hx s hs z R Y B D a ε r q hz hr hrd hq hqd U hU V hV R' Δ p g F₀ M₁
  classical
  let S := crossoverWishartRadiusDefectSites r R
  let A₀ := crossoverAngularRadiusDefectSites q Y
  let n := 6*T.card
  let v := H₀*(l+1:ℝ)
  let f := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
  let j := crossoverOpenFrameGreedyIntervalCount τ f
  let c₀ := crossoverSpatialPositiveDeletedCost x T
  let E₀ := K*(1+(j:ℝ)+T.card)+C*(1+(n:ℝ)+ginibreFrameFieldEnergy f+c₀)
  let E₁ := θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)
  let E₂ := A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
    C*ginibreWishartFieldClippedOperatorEnergy R
  let E₃ := C*∑ i,ginibreRingAngularGap Y i
  let P := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖
  let det := ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1:M[k])+(ε:ℂ) • (B-a i • 1))
    a ε V U R' Y / Δ
  have hP : 0≤P := norm_nonneg _
  have hv : 0≤v := by unfold v; positivity [zero_le_one.trans hH₀]
  have hg : 0≤g := mul_nonneg (Real.exp_nonneg _) hv
  have hp : 1≤p := Fintype.card_pos (α:=P[k] ⊕ P[k])
  have hPoint := HS hL hbL x T hx s hs z R Y B D a ε r q hz hr hrd hq hqd U hU hV
  have hj : ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog
      (crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T)) τ = j := by
    rw [crossoverPositiveClippedTransfer_eq_triangularUnit]
    rfl
  dsimp only at hPoint
  rw [hj] at hPoint
  change ‖det‖ ≤ P*Real.exp (K*(1+(j:ℝ)+T.card)+E₁+
      A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
      C*(1+((n+S.card+A₀.card:ℕ):ℝ)+ginibreFrameFieldEnergy f+
        ginibreWishartFieldClippedOperatorEnergy R+(∑ i,ginibreRingAngularGap Y i)+c₀))*
    (v^(p*(n+S.card+A₀.card))*∏ i∈S,(1+‖R i‖)^p) at hPoint
  have hEx :
      K*(1+(j:ℝ)+T.card)+E₁+A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
      C*(1+((n+S.card+A₀.card:ℕ):ℝ)+ginibreFrameFieldEnergy f+
        ginibreWishartFieldClippedOperatorEnergy R+(∑ i,ginibreRingAngularGap Y i)+c₀) =
    (E₀+E₁+E₂+E₃)+C*((S.card:ℝ)+A₀.card) := by
    unfold E₀ E₂ E₃
    push_cast
    ring
  rw [hEx,Real.exp_add] at hPoint
  have hFact := crossoverAllDefectPrefactors_le hv hC.le hr
    (show v*Real.exp C≤g by unfold v; rw [mul_comm])
    hp n S A₀ (fun i ↦ ‖R i‖) (fun _ ↦ norm_nonneg _)
  have hF : F₀=P*Real.exp E₀*v^(p*n) := by
    unfold F₀ crossoverSpatialPositiveRetainedFactor E₀ P n v
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [← mul_assoc]
  have hReal : ‖det‖ ≤ F₀*Real.exp E₁*Real.exp E₃*((g*(2+r))^p)^A₀.card *
      (Real.exp E₂*(g^(p*S.card)*∏ i∈S,(1+‖R i‖)^p)) := by
    refine hPoint.trans ?_
    have h := mul_le_mul_of_nonneg_left hFact (mul_nonneg hP (Real.exp_nonneg (E₀+E₁+E₂+E₃)))
    refine (le_of_eq (by ac_rfl)).trans (h.trans_eq ?_)
    rw [hF,Real.exp_add,Real.exp_add,Real.exp_add]
    simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_const,← pow_mul]
    ring
  change ‖det‖ₑ≤ENNReal.ofReal (F₀*Real.exp E₁*Real.exp E₃*((g*(2+r))^p)^A₀.card) *
    crossoverBulkRadialDeterminantWeight r A C g p R
  rw [← ofReal_norm,crossoverBulkRadialDeterminantWeight_eq _ _ _ _ hg]
  change _ ≤ _ * (ENNReal.ofReal (Real.exp E₂) *
    (ENNReal.ofReal (g^(p*S.card))*ENNReal.ofReal (∏ i∈S,(1+‖R i‖)^p)))
  rw [← ENNReal.ofReal_mul (pow_nonneg hg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by rw [hF]; positivity)]
  exact ENNReal.ofReal_le_ofReal hReal

end NHBandPoisson
