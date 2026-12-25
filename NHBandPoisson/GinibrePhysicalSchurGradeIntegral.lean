module

public import NHBandPoisson.GinibrePhysicalPositiveGrades
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound
public import NHBandPoisson.GinibreRingAmplitudeGauge

/-! The actual conditional determinant, in any aligned amplitude frame,
has an integrated positive-grade bound in microscopic Schur units. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "X₀[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "B[" k "]" => FlagLowerEntry (k+1)

set_option maxHeartbeats 3800000 in
theorem exists_lintegral_ginibrePhysicalPositiveGrades_le (k : ℕ) {δ β τ R₀ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hβ : 0≤β) (hτ : 0≤τ) (hR₀ : 0≤R₀) :
    ∃ d c C C₀ : ℝ, 0<d ∧ 0<c ∧ 0≤C ∧ 0<C₀ ∧ ∀ {l : ℕ}, 3≤l+1 →
      ∀ (x : X₀[k,l]), x∈ginibreFrameClippingBox β →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      ∀ {b : ℝ}, 0<b → (∀ i, ‖ginibreFramePhysicalPrefix x i‖≤b) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])),
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (Z : M[k]) (ε W : ℝ), 0<W → (l+1:ℝ)/W≤c^2 → ε^2=((l+1:ℝ)*W)⁻¹ →
      ginibreHilbertSchmidtSq Z≤R₀ → Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
      ∀ (Q : V[k,l]) (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ),
      Uᴴ*U=1 → U*Uᴴ+Q*Qᴴ=1 →
      (∀ i, IsUnit (ginibreRingBlockRows Q i).det) →
      let H := ginibreFramePhysicalPrefix x
      let V : V[k,l] := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
      (∀ i, (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i=
        (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i) →
      let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let G := ginibreRingGaugedAugmented g h R Y a
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      let X₄ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
      let T (t : B[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
      let N := (l+1:ℝ)*W
      (ENNReal.ofReal (N/Real.pi))^(Fintype.card B[k])*
        (∫⁻ t : B[k] → ℂ, ENNReal.ofReal
          (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+W*ginibreRingPhysicalSchurMixedError a x (T t)))*
            ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) Q U R Y/Δ-
              ginibreRingClosedScalarNormalized a z x S Y‖))≤
        ENNReal.ofReal (2*Real.sqrt ((l+1:ℝ)/W)/c)*
          ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖*
            Real.exp (C*(1+(j:ℝ)^2)+1/4+C₀*W*X₄)*(2*b^2)^(Fintype.card B[k])) := by
  obtain ⟨d,c,C,C₀,hd,hc,hC,hC₀,Hbound⟩ := exists_ginibrePhysicalPositiveGrades_bound k hδ hδ' hβ hτ hR₀
  refine ⟨d,c,C,C₀,hd,hc,hC,hC₀,?_⟩
  intro l hL x hx hxSmall b hb hB a ha z hz S Y g h hField hY Z ε W hW hh hε hZ hDiag Q U hU hP
    hInv H V hGram R Δ G G₀ j X₄ T N
  obtain ⟨Ω,hΩ,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hInv hGram
  let U₁ := Ω.val*U
  have hΩ₁ : Ω.valᴴ*Ω.val=1 := Unitary.star_mul_self_of_mem Ω.property
  have hΩ₂ : Ω.val*Ω.valᴴ=1 := Unitary.mul_star_self_of_mem Ω.property
  have hU₁ : U₁ᴴ*U₁=1 := by
    simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_assoc Uᴴ Ω.valᴴ,← Matrix.mul_assoc Ω.valᴴ,
      hΩ₁,Matrix.one_mul,hU]
  have hP₁ : U₁*U₁ᴴ+V*Vᴴ=1 := by
    calc
      _ = Ω.val*(U*Uᴴ+Q*Qᴴ)*Ω.valᴴ := by
        rw [← hΩ]
        simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hP,Matrix.mul_one,hΩ₂]
  let K := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖*
    Real.exp (C*(1+(j:ℝ)^2)+1/4+C₀*W*X₄)
  let s := 2*Real.sqrt ((l+1:ℝ)/W)/c
  have hs : 0≤s := by unfold s; positivity
  have hK : 0≤K := by unfold K; positivity
  have hI :
      (∫⁻ t : B[k] → ℂ, ENNReal.ofReal
          (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+W*ginibreRingPhysicalSchurMixedError a x (T t)))*
            ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) Q U R Y/Δ-
              ginibreRingClosedScalarNormalized a z x S Y‖))≤
        ∫⁻ t : B[k] → ℂ, ENNReal.ofReal (s*K)*ENNReal.ofReal (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t))/2)) := by
    apply lintegral_mono
    intro t
    dsimp only
    rw [← ginibreRingSpecialRadialFactor_amplitude_gauge Ω hE hΛ,hΩ]
    rw [← ENNReal.ofReal_mul (mul_nonneg hs hK)]
    apply ENNReal.ofReal_le_ofReal
    exact (Hbound hL x hx hxSmall a ha z hz S Y hField hY (T t) Z ε W hW hh hε hZ hDiag U₁ hU₁ hP₁).trans_eq (by
      unfold s K
      ring)
  refine (mul_le_mul' le_rfl hI).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal (N/Real.pi)^_),
    mul_assoc, ENNReal.ofReal_mul hs]
  have hN : 0<N := by unfold N; positivity
  have hScale : N/(l+1:ℝ)=W := by
    unfold N
    field_simp
  have hG := lintegral_ginibreRingPhysicalSchurGaussian_le x (fun i ↦ z i-a) hN hb hB
  rw [hScale] at hG
  simp only [neg_mul] at hG ⊢
  rw [mul_assoc, ENNReal.ofReal_mul hK]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (by simpa only [mul_comm] using hG))

end NHBandPoisson
