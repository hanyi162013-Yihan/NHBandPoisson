module

public import NHBandPoisson.CrossoverSpatialPhysicalRegularChart
public import NHBandPoisson.CrossoverPhysicalSpatialWeightedComparison

/-! The comparison on a bounded physical chart is uniform in the scalar
source array and is linear in its three local chart errors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

/-- The complex integrand with the normalized special determinant and
the exact spatial Gaussian pin. -/
def crossoverSpatialPhysicalPinWeight {k l : ℕ} (W : ℕ) (x : X[k,l]) (V : N[k,l])
    (ξ : F[k] → ℂ) (B : M[k]) (a : J[l] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k]) : ℂ :=
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let z (j : F[k]) := (ε:ℂ)*ξ j
  let T (i : J[l]) := (ε:ℂ) • (B-a i • (1:M[k]))
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  ((∏ i, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε:ℂ)*(ξ j-a i)) R Y i)^(W-(k+1))) *
    (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T):ℂ)) *
    (ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y / Δ)

/-- The ordinary reference and the absolute extensive determinant ratio. -/
def crossoverSpatialPhysicalPinReference {k l : ℕ} (W : ℕ) (x : X[k,l])
    (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k]) : ℝ :=
  let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y 0
  let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) 0
  ‖∏ i, ((ginibreRingRadialAngularFactor Y i).det*(R i).det)^(W-(k+1))‖ *
    ‖(2/3:ℂ)^Fintype.card (F[k] × F[k]) * (G.det/G₀.det)‖

set_option maxHeartbeats 7800000 in
theorem exists_norm_crossoverSpatialPhysicalPinWeight_sub_le (k : ℕ)
    {H K B A : ℝ} (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ r C W₀ : ℝ, 0 < r ∧ 0 < C ∧ 0 < W₀ ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → k+1 ≤ W → W₀ ≤ W → (l+1:ℝ)/W ≤ A →
      ∀ (x : X[k,l]) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k])
        (ξ : F[k] → ℂ) (T : M[k]) (a : J[l] → ℂ) (V : N[k,l]) {s : ℝ},
      0 ≤ s → s ≤ r →
      (∀ i, ‖ginibreFrameAnchoredPrefix x i‖ ≤ H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s) →
      (∀ i, ‖R i-1‖ ≤ s) → (∀ i, ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ s) →
      (∀ i, ‖a i‖ ≤ K) → ‖Matrix.diagonal ξ‖ ≤ B → ‖T‖ ≤ B →
      T.trace = (Matrix.diagonal ξ).trace → Vᴴ*V = 1 →
      V*Vᴴ+(ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))*
        (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))ᴴ = 1 →
      ‖crossoverSpatialPhysicalPinWeight W x V ξ T a R Y -
        crossoverSpatialPhysicalPinWeight W x V ξ T 0 R Y‖ ≤
        crossoverSpatialPhysicalPinReference W x R Y * (C*((Real.sqrt (W:ℝ))⁻¹+s+(W:ℝ)⁻¹)) := by
  obtain ⟨b,u,c,d,hb,hu,hc,hd,Hchart⟩ := exists_crossoverSpatialPhysicalRegularChart k hH
  let U := max u (B+K)
  have hU : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 2).trans (hu.trans (le_max_left _ _))
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  let j := (k+1:ℝ)
  let p := F[k] × F[k]
  let L := (Fintype.card (p ⊕ p):ℝ) +
    (1+c^2)*(2*((Fintype.card p:ℝ)*U)^2)*(Fintype.card p:ℝ) +
    2*c^2*(A*(j^6*U^2*(U+U^3))^2)
  let M := 2*j*U^4+1
  let P := 2*j*(U^4)^2+j^2*U^4
  let D := 2*j*U^3*d
  let E := Real.exp (4*L+1)*Real.sqrt (c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2)))
  let F := 2*Real.exp (L/2)
  have hP : 0 < P := by unfold P j; positivity
  have hD : 0 < D := by unfold D j; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  let r := min b (1/(2*D))
  let W₀ := max (2*U^4) (4*P)
  let C := Real.exp M*(E+F*D+F*(2*P))
  refine ⟨r,C,W₀,lt_min hb (by positivity),by unfold C; positivity,by unfold W₀; positivity,?_⟩
  intro l W hL hkw hWidth hAsp x R Y ξ T a V s hs hrs hFrame hStep hRad hAngle ha hξ hT hTrace hV hProj
  have hW : 0 < W := (Nat.succ_pos k).trans_le hkw
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hWP : 4*P ≤ (W:ℝ) := (le_max_right _ _).trans hWidth
  have hWU : 2*U^4 ≤ (W:ℝ) := (le_max_left _ _).trans hWidth
  obtain ⟨hG,hGi,hSite⟩ := Hchart hL x R Y hs (hrs.trans (min_le_left _ _)) hFrame hStep hRad hAngle
  have hUp (v : M[k]) (hv : ‖v‖ ≤ B) (i : J[l]) : ‖v-a i • (1:M[k])‖ ≤ U := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one]
    exact (add_le_add hv (ha i)).trans (le_max_right _ _)
  have hBUp : B ≤ U := (le_add_of_nonneg_right hK).trans (le_max_right _ _)
  have huUp : u ≤ U := le_max_left _ _
  have hSmall : (Real.sqrt ((l+1:ℝ)*W))⁻¹ ^ 2 * U^4 ≤ 1/2 := by
    have hLr : (1:ℝ) ≤ l+1 := le_add_of_nonneg_left (Nat.cast_nonneg l)
    have hDen : 0 < (l+1:ℝ)*W := by positivity
    rw [inv_pow, Real.sq_sqrt hDen.le, inv_mul_eq_div]
    rw [div_le_iff₀ hDen]
    have h := mul_le_mul_of_nonneg_right hLr hWr.le
    linarith only [hWU, h]
  have hPWidth : P/(W:ℝ) ≤ 1/4 := (div_le_iff₀ hWr).mpr (by linarith)
  have hDs : D*s ≤ 1/2 := by
    have he := hrs.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left he hD.le).trans_eq (by field_simp [hD.ne'])
  have hErr : 2*(P/(W:ℝ))+2*(k+1:ℝ)*U^3*(d*s) ≤ 1 := by
    change 2*(P/(W:ℝ))+2*j*U^3*(d*s) ≤ 1
    rw [show 2*j*U^3*(d*s)=D*s by unfold D; ring]
    linarith only [hPWidth,hDs]
  have hCast : (W:ℝ)-((W-(k+1):ℕ):ℝ) = j := by
    rw [Nat.cast_sub hkw, Nat.cast_succ, sub_sub_cancel]
  have hRem : (2 * (k + 1 : ℝ) * (U ^ 4) ^ 2 + ((W : ℝ) - ((W-(k+1):ℕ) : ℝ)) *
      (k + 1 : ℝ) * U ^ 4) / W = P/W := by rw [hCast]; unfold P j; ring
  have hCompare := norm_ginibreRingSpatialPinWeightedDeterminant_sub_le_at_zero hL
    (W-(k+1)) W hW (Nat.sub_le ..) x R Y ξ T a V hV (U:=U) (C:=c) (δ:=d*s) hU ha hAsp
    (fun i => (hSite i).1) (fun i => (hSite i).2.1)
    (fun i => (hSite i).2.2.2.2.1.trans huUp) (fun i => (hSite i).2.2.2.2.2.1.trans huUp)
    hTrace (hξ.trans hBUp) (hT.trans hBUp) (hUp _ hξ) (hUp _ hT) hProj hG hGi
    (fun i => (hSite i).2.2.1) (fun i => (hSite i).2.2.2.1)
    (fun i => (hSite i).2.2.2.2.2.2.1.trans huUp) (fun i => (hSite i).2.2.2.2.2.2.2.1.trans huUp)
    (fun i => (hSite i).2.2.2.2.2.2.2.2.1.trans huUp) (fun i => (hSite i).2.2.2.2.2.2.2.2.2.1.trans huUp)
    (fun i => (hSite i).2.2.2.2.2.2.2.2.2.2) hSmall (by simpa only [hRem] using hErr)
  dsimp only at hCompare
  rw [hRem] at hCompare
  change ‖crossoverSpatialPhysicalPinWeight W x V ξ T a R Y -
    crossoverSpatialPhysicalPinWeight W x V ξ T 0 R Y‖ ≤ _ at hCompare
  have hSq : c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2/(W:ℝ))) =
      (c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2)))/(W:ℝ) := by ring
  have hCoeff : Real.exp (2*j*U^4+P/W) * (Real.exp (4*L+1)*
      Real.sqrt (c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2/(W:ℝ)))) + F*(2*(P/W)+2*j*U^3*(d*s))) ≤
      C*((Real.sqrt (W:ℝ))⁻¹+s+(W:ℝ)⁻¹) := by
    rw [hSq, Real.sqrt_div (by positivity), show 2*j*U^3*(d*s) = D*s by unfold D; ring]
    have hPos : 0 ≤ Real.exp (4*L+1)*(Real.sqrt (c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2)))/Real.sqrt (W:ℝ))
        + F*(2*(P/W)+D*s) := by positivity
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show 2*j*U^4+P/W ≤ M by
      unfold M; linarith only [hPWidth])) hPos).trans ?_
    rw [show Real.exp (4*L+1)*(Real.sqrt (c^2*(2*(4*j^4*(U^2*K*(1+U^2))^2)))/Real.sqrt (W:ℝ)) +
      F*(2*(P/W)+D*s) = E*(Real.sqrt (W:ℝ))⁻¹+(F*D)*s+(F*(2*P))*(W:ℝ)⁻¹ by unfold E; ring]
    unfold C
    rw [mul_assoc (Real.exp M)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rw [mul_add (E+F*D+F*(2*P)),mul_add (E+F*D+F*(2*P))]
    have hFD : 0 ≤ F*D := by positivity
    have hFP : 0 ≤ F*(2*P) := by positivity
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith only [hFD,hFP]) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hE,hFP]) hs
    · exact mul_le_mul_of_nonneg_right (by linarith only [hE,hFD]) (by positivity)
  refine hCompare.trans ?_
  have hRef : 0 ≤ crossoverSpatialPhysicalPinReference W x R Y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h := mul_le_mul_of_nonneg_left hCoeff hRef
  simpa only [crossoverSpatialPhysicalPinReference,F,L,j,p,mul_assoc] using h

end NHBandPoisson
