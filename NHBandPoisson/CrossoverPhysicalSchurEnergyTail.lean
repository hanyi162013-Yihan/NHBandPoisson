module

public import NHBandPoisson.CrossoverNormalizedPhysicalGrade
public import NHBandPoisson.GinibrePhysicalSchurGaussianBound
public import NHBandPoisson.GinibrePhysicalSchurWeight
public import NHBandPoisson.GinibreRingAmplitudeGauge

/-! The Gaussian Schur action absorbs the growth of the physically
normalized special determinant at any bounded aspect ratio. The same
estimate bounds its total mass and its high-energy tail. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "X₀[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "B[" k "]" => FlagLowerEntry (k+1)

set_option maxHeartbeats 4300000 in
theorem exists_lintegral_ginibrePhysicalSchurEnergyTail_le_of_envelope (k : ℕ) :
    ∃ K₄≥(0:ℝ), ∀ {l : ℕ} (x : X₀[k,l]),
    (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
    ∀ {b : ℝ}, 0<b → (∀ i,‖ginibreFramePhysicalPrefix x i‖≤b) →
    ∀ a : ℂ, ‖a‖≤1 → ∀ (z : F[k]→ℂ) {W : ℝ}, 0<W →
    ∀ (f : (B[k]→ℂ)→ℂ) {B J₀ : ℝ}, 0≤B →
    let T (t : B[k]→ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
    (∀ t,‖f t‖≤B*Real.exp (J₀+W*ginibreRingPhysicalSchurCost x (T t)/8)) →
    let N := (l+1:ℝ)*W
    let X₄ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
    ∀ r : ℝ,
      let E := {t : B[k]→ℂ | r≤W*ginibreRingPhysicalSchurCost x (T t)}
      (ENNReal.ofReal (N/Real.pi))^(Fintype.card B[k])*
        (∫⁻ t in E,ENNReal.ofReal (ginibreRingPhysicalSchurTriangularWeight x a z W t*‖f t‖))≤
        ENNReal.ofReal (B*Real.exp (J₀+K₄*W*X₄-r/4)*(2*b^2)^(Fintype.card B[k])) := by
  obtain ⟨C₁,hC₁,Hmix⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  refine ⟨2*C₁^2,by positivity,?_⟩
  intro l x hxSmall b hb hB a ha₁ z W hW f B J₀ hB₀ T hEnvelope N X₄ r E
  let B₁ := B*Real.exp (J₀+2*C₁^2*W*X₄-r/4)
  have hB₁ : 0≤B₁ := mul_nonneg hB₀ (Real.exp_nonneg _)
  have hX₄ : 0≤X₄ := ginibreFrameFieldQuartic_nonneg _
  have hDom (t : B[k]→ℂ) (ht : t∈E) :
      ginibreRingPhysicalSchurTriangularWeight x a z W t*‖f t‖≤
      B₁*Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t))/2) := by
    let X := W*ginibreRingPhysicalSchurCost x (T t)
    let e := W*ginibreRingPhysicalSchurMixedError a x (T t)
    have hX : 0≤X := mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg _ _)
    change r≤X at ht
    have he : |e|≤C₁*Real.sqrt X*Real.sqrt (W*X₄) := by
      dsimp only [e,X,X₄]
      rw [abs_mul,abs_of_pos hW,Real.sqrt_mul hW.le,Real.sqrt_mul hW.le]
      calc
        _ ≤ W*(C₁*Real.sqrt (ginibreRingPhysicalSchurCost x (T t))*
          Real.sqrt (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))) :=
            mul_le_mul_of_nonneg_left (Hmix x a (T t) ha₁ hxSmall) hW.le
        _ = _ := by nth_rw 1 [← Real.sq_sqrt hW.le]; ring
    have hYng : C₁*Real.sqrt X*Real.sqrt (W*X₄)≤X/8+2*C₁^2*W*X₄ := by
      have h := sq_nonneg (Real.sqrt X-4*C₁*Real.sqrt (W*X₄))
      rw [sub_sq,mul_pow,Real.sq_sqrt hX,Real.sq_sqrt (mul_nonneg hW.le hX₄)] at h
      nlinarith only [h]
    have hExp : -(X+e)+(J₀+X/8)≤J₀+2*C₁^2*W*X₄-r/4-X/2 := by
      linarith only [neg_le_abs e,he.trans hYng,ht]
    change Real.exp (-(X+e))*_≤_
    apply (mul_le_mul_of_nonneg_left (hEnvelope t) (Real.exp_nonneg _)).trans
    calc
      _ = B*Real.exp (-(X+e)+(J₀+X/8)) := by
        rw [Real.exp_add (-(X+e)) (J₀+X/8)]
        ring
      _ ≤ _ := by
        change B*Real.exp (-(X+e)+(J₀+X/8))≤
          (B*Real.exp (J₀+2*C₁^2*W*X₄-r/4))*Real.exp (-X/2)
        rw [mul_assoc B,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hExp]))
          hB₀
  have hCost : MeasurableSet E := by
    apply measurableSet_le measurable_const _
    have hT : Measurable T := continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk measurable_id)
    exact (measurable_ginibreRingPhysicalSchurCost.comp (measurable_const.prodMk hT)).const_mul _
  let N₀ := ENNReal.ofReal (N/Real.pi)^(Fintype.card B[k])
  let w (t : B[k] → ℂ) := Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t))/2)
  have hi : (∫⁻ t in E, ENNReal.ofReal (ginibreRingPhysicalSchurTriangularWeight x a z W t *
      ‖f t‖)) ≤
      ENNReal.ofReal B₁*(∫⁻ t, ENNReal.ofReal (w t)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ t in E, ENNReal.ofReal B₁*ENNReal.ofReal (w t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hCost] with t ht
        rw [← ENNReal.ofReal_mul hB₁]
        exact ENNReal.ofReal_le_ofReal (hDom t ht)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hNorm : N/(l+1:ℝ)=W := by dsimp only [N]; field_simp
  have hN : 0<N := by dsimp only [N]; positivity
  have hG := lintegral_ginibreRingPhysicalSchurGaussian_le x (fun i ↦ z i-a) hN hb hB
  rw [hNorm] at hG
  simp only [neg_mul] at hG
  apply (mul_le_mul' le_rfl hi).trans
  change N₀*(ENNReal.ofReal B₁*(∫⁻ t, ENNReal.ofReal (w t))) ≤ _
  rw [mul_left_comm]
  change ENNReal.ofReal B₁*(N₀*(∫⁻ t, ENNReal.ofReal (w t)))≤
    ENNReal.ofReal (B₁*(2*b^2)^(Fintype.card B[k]))
  rw [ENNReal.ofReal_mul hB₁]
  exact mul_le_mul' le_rfl hG

set_option maxHeartbeats 5300000 in
theorem exists_lintegral_ginibrePhysicalSchurEnergyTail_le (k : ℕ)
    {δ β τ R₀ D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hβ : 0≤β) (hτ : 0≤τ)
    (hR₀ : 0≤R₀) (hD : 0≤D) :
    ∃ b₀ : ℕ, 0<b₀ ∧ ∃ d K K₄ : ℝ, 0<d ∧ 0≤K ∧ 0≤K₄ ∧
      ∀ {l : ℕ}, 3≤l+1 → b₀≤l+1 →
      ∀ (x : X₀[k,l]), x∈ginibreFrameClippingBox β →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      ∀ {b : ℝ}, 0<b → (∀ i, ‖ginibreFramePhysicalPrefix x i‖≤b) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])),
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (Z : M[k]) (ε W : ℝ), 0<W → (l+1:ℝ)/W≤D → ε^2=((l+1:ℝ)*W)⁻¹ →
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
      ∀ r : ℝ,
      let E := {t : B[k] → ℂ | r≤W*ginibreRingPhysicalSchurCost x (T t)}
      (ENNReal.ofReal (N/Real.pi))^(Fintype.card B[k])*
        (∫⁻ t in E, ENNReal.ofReal
          (ginibreRingPhysicalSchurTriangularWeight x a z W t *
            ‖ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) Q U R Y/Δ‖)) ≤
        ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖*
            Real.exp (K*(1+(j:ℝ))+R₀/8+K₄*W*X₄-r/4)*
            (2*b^2)^(Fintype.card B[k])) := by
  let c := 2*(k+1:ℝ)*D
  let θ := (8*(1+c))⁻¹
  have hc : 0≤c := by dsimp only [c]; positivity
  have hden : 0<8*(1+c) := by positivity
  have hθ : 0<θ := inv_pos.mpr hden
  have hθc : θ*c≤1/8 := by
    dsimp only [θ]
    rw [inv_mul_eq_div,div_le_iff₀ hden]
    linarith
  obtain ⟨b₀,hb₀,d,K,hd,hK,Hdet⟩ :=
    exists_ginibreNormalizedPhysicalGradePolynomial_reserve k hδ hδ' hβ hτ hθ
  obtain ⟨K₄,hK₄,Htail⟩ := exists_lintegral_ginibrePhysicalSchurEnergyTail_le_of_envelope k
  refine ⟨b₀,hb₀,d,K,K₄,hd,hK,hK₄,?_⟩
  intro l hL hbL x hx hxSmall b hb hB a ha z hz S Y g h hField hY Z ε W hW hh hε hZ hDiag Q U hU hP
    hInv H V hGram R Δ G G₀ j X₄ T N r E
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
  have hCov (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL H
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  let J₀ := K*(1+(j:ℝ))+R₀/8
  let B := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖
  have ha₁ : ‖a‖≤1 := by nlinarith [norm_nonneg a]
  refine Htail x hxSmall hb hB a ha₁ z hW
    (fun t ↦ ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) Q U R Y/Δ)
    (B:=B) (J₀:=J₀) (by dsimp only [B]; positivity) ?_ r
  intro t
  let X := W*ginibreRingPhysicalSchurCost x (T t)
  have hX : 0≤X := mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg _ _)
  obtain ⟨p,hOne,_,hCircle⟩ :=
    Hdet hL hbL x hx a ha z hz S Y hField hY (T t) Z ε hDiag U₁ hU₁ hP₁
  have hκ := ginibreRingResidualScaleSq_le V (T t) Z hW hε hCov
  dsimp only at hκ
  rw [← ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x (T t)] at hκ
  have hκ' : ginibreRingResidualScaleSq V (T t) Z ε≤c*(R₀+X) := by
    apply hκ.trans
    change 2*(k+1:ℝ)*((l+1:ℝ)/W)*(ginibreHilbertSchmidtSq Z+X/3)≤_
    dsimp only [c]
    have hZ₀ := ginibreHilbertSchmidtSq_nonneg' Z
    gcongr <;> linarith
  have hGrowth : θ*ginibreRingResidualScaleSq V (T t) Z ε≤R₀/8+X/8 := by
    calc
      _ ≤ θ*(c*(R₀+X)) := mul_le_mul_of_nonneg_left hκ' hθ.le
      _ = (θ*c)*(R₀+X) := by ring
      _ ≤ (1/8)*(R₀+X) := mul_le_mul_of_nonneg_right hθc (add_nonneg hR₀ hX)
      _ = _ := by ring
  have hPoint := hCircle 1
  rw [hOne,norm_one,one_pow,mul_one] at hPoint
  rw [← ginibreRingSpecialRadialFactor_amplitude_gauge Ω hE hΛ,hΩ]
  apply hPoint.trans
  change B*Real.exp (K*(1+(j:ℝ))+θ*ginibreRingResidualScaleSq V (T t) Z ε)≤_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by dsimp only [J₀]; linarith only [hGrowth])) (by dsimp only [B]; positivity)

end NHBandPoisson
