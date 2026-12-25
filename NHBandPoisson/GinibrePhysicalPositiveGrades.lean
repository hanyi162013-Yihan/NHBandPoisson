module

public import NHBandPoisson.GinibreNormalizedPhysicalGrade
public import NHBandPoisson.GinibrePhysicalSchurMixedCost
public import NHBandPoisson.GinibreGradeGaussianAbsorption

/-! The nonconstant grades of the normalized physical determinant have
a pointwise bound with half the quadratic Schur cost left in the
Gaussian. The coefficients are uniform in the ring length and width. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "X₀[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 5000000 in
theorem exists_ginibrePhysicalPositiveGrades_bound (k : ℕ) {δ β τ R₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hβ : 0≤β) (hτ : 0≤τ) (hR₀ : 0≤R₀) :
    ∃ d c C C₀ : ℝ, 0<d ∧ 0<c ∧ 0≤C ∧ 0<C₀ ∧ ∀ {l : ℕ}, 3≤l+1 →
      ∀ (x : X₀[k,l]), x∈ginibreFrameClippingBox β →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])),
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (T Z : M[k]) (ε W : ℝ), 0<W → (l+1:ℝ)/W≤c^2 → ε^2=((l+1:ℝ)*W)⁻¹ →
      ginibreHilbertSchmidtSq Z≤R₀ → Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
      ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
      let H := ginibreFramePhysicalPrefix x
      let V : V[k,l] := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
      U*Uᴴ+V*Vᴴ=1 →
      let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let G := ginibreRingGaugedAugmented g h R Y a
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      let X := W*ginibreRingPhysicalSchurCost x T
      let E := W*ginibreRingPhysicalSchurMixedError a x T
      let Q := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
      Real.exp (-(X+E))*
          ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T) V U R Y/Δ-
            ginibreRingClosedScalarNormalized a z x S Y‖ ≤
        (2*(‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖)*
          (Real.sqrt ((l+1:ℝ)/W)/c)*Real.exp (C*(1+(j:ℝ)^2)+1/4+C₀*W*Q))*
          Real.exp (-X/2) := by
  obtain ⟨d,C,hd,hC,Hdet⟩ := exists_ginibreNormalizedPhysicalGradePolynomial k hδ hδ' hβ hτ
  obtain ⟨C₁,hC₁,Hmix⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  let M₀ := 2*(k+1:ℝ)*(1+R₀)
  have hM₀ : 0<M₀ := by unfold M₀; positivity
  let c := (2*(1+C*M₀))⁻¹
  have hc : 0<c := by unfold c; positivity
  have hSmall : C*M₀*c^2≤1/4 := by
    have hCM : 0≤C*M₀ := mul_nonneg hC hM₀.le
    unfold c
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hCM,sq_nonneg (C*M₀)]
  refine ⟨d,c,C,C₁^2,hd,hc,hC,sq_pos_of_pos hC₁,?_⟩
  intro l hL x hx hxSmall a ha z hz S Y g h hField hY T Z ε W hW hh hε hZ hDiag U hU H V hP
    R Δ G G₀ j X E Q
  obtain ⟨p,hOne,hZero,hCircle⟩ := Hdet hL x hx a ha z hz S Y hField hY T Z ε hDiag U hU hP
  have hA : 0≤ginibreRingPhysicalSchurCost x T := ginibreRingPhysicalSchurCost_nonneg x T
  have hX : 0≤X := mul_nonneg hW.le hA
  have hQ : 0≤Q := ginibreFrameFieldQuartic_nonneg _
  have ha₁ : ‖a‖≤1 := by
    have h := norm_nonneg a
    nlinarith only [h,hδ,ha]
  let u := C₁*Real.sqrt (W*Q)
  have hu : 0≤u := mul_nonneg hC₁.le (Real.sqrt_nonneg _)
  have hE : |E|≤u*Real.sqrt X := by
    dsimp only [E,X,u]
    rw [abs_mul,abs_of_pos hW,Real.sqrt_mul hW.le,Real.sqrt_mul hW.le]
    calc
      _ ≤ W*(C₁*Real.sqrt (ginibreRingPhysicalSchurCost x T)*Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left (Hmix x a T ha₁ hxSmall) hW.le
      _ = _ := by nth_rw 1 [← Real.sq_sqrt hW.le]; ring
  have hU₂ : u^2=C₁^2*W*Q := by
    unfold u
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hW.le hQ)]
    ring
  have hCost := ginibreSchurMixedCost_absorb hX hu hE
  rw [hU₂] at hCost
  let κ := Real.sqrt (ginibreRingResidualScaleSq V T Z ε)
  have hκ₂ : κ^2=ginibreRingResidualScaleSq V T Z ε :=
    Real.sq_sqrt (ginibreRingResidualScaleSq_nonneg V T Z ε)
  have hGm (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL H
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have hAspect : 0<(l+1:ℝ)/W := by positivity
  have hκ : κ^2≤M₀*((l+1:ℝ)/W)*(1+X) := by
    rw [hκ₂]
    have hb := ginibreRingResidualScaleSq_le V T Z hW hε hGm
    dsimp only at hb
    have he : ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T=
        ginibreRingPhysicalSchurCost x T :=
      (ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x T).symm
    rw [he] at hb
    refine hb.trans ?_
    change 2*(k+1:ℝ)*((l+1:ℝ)/W)*(ginibreHilbertSchmidtSq Z+X/3)≤_
    have hK : ginibreHilbertSchmidtSq Z+X/3≤(1+R₀)*(1+X) := by
      nlinarith only [hZ,hX,hR₀,mul_nonneg hR₀ hX]
    calc
      _ ≤ 2*(k+1:ℝ)*((l+1:ℝ)/W)*((1+R₀)*(1+X)) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by unfold M₀; ring
  let B := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖
  have hB : 0≤B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP₀ : ∀ ω : ℂ, ‖p.eval ω‖≤B*Real.exp (C*(1+(j:ℝ)^2+‖ω‖^2*κ^2)) := by
    intro ω
    rw [hκ₂]
    exact hCircle ω
  have hBound := ginibre_weighted_positive_grades_le p hAspect hc hh hC hB hX hSmall hκ hCost hP₀
  rw [hOne,hZero] at hBound
  exact hBound

end NHBandPoisson
