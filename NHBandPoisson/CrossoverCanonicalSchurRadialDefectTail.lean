module

public import NHBandPoisson.CrossoverPhysicalRadialDefectBound
public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail

/-! The Schur tail at an arbitrary radial sample retains the Gaussian
reserve. The price of its exceptional sites is a radial factor that
is independent of the triangular integration variable. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "Y[" k "," l "]" => (J[l]→ComplexUnitary (F[k]))
local notation "T[" k "]" => (FlagLowerEntry (k+1)→ℂ)

set_option maxHeartbeats 7100000 in
theorem exists_ginibreCanonicalSchurEnergyTail_le_radialDefects (k : ℕ) {δ β τ R₀ D : ℝ}
    (hδ : 0<δ) (hβ : 0≤β) (hτ : 0≤τ) (hR₀ : 0≤R₀) (hD : 0≤D) :
    ∃ b : ℕ,0<b ∧ ∃ d K K₄ C : ℝ,0<d ∧ 0≤K ∧ 0≤K₄ ∧ 0<C ∧
    ∀ {l : ℕ},3≤l+1 → b≤l+1 →
    ∀ (x : X[k,l]), x∈ginibreFrameClippingBox β →
    (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
    ∀ a : ℂ, δ≤1-‖a‖^2 →
    ∀ z : F[k]→ℂ, (∀ j,‖z j‖≤1 ∧ ‖z j-a‖≤d) →
    ∀ (S : S[k,l]) (Y : Y[k,l]),
    ∀ rₛ : ℝ,0≤rₛ → rₛ≤d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i,‖g i-1‖≤d ∧ ‖h i-1‖≤d) →
    (∀ i,‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
    ∀ (Z : M[k]) (ε W : ℝ), 0<W → (l+1:ℝ)/W≤D → ε^2=((l+1:ℝ)*W)⁻¹ →
    ginibreHilbertSchmidtSq Z≤R₀ → Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
    let R' (i : J[l]) := crossoverWishartRadiusClip rₛ S i-ginibreRingRadialShift z Y i
    let G' := ginibreRingGaugedAugmented g h R' Y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let j := ginibreFrameTangentGreedyIntervalCount τ x
    let X₄ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
    let b₀ := (2+4*C*(k+1:ℝ)^4)*(1+(l+1:ℝ))^2
    let P := ∏ i∈crossoverWishartRadiusDefectSites rₛ S,(b₀*(1+‖S i‖))^((k+1)*(k+1))
    ∀ r : ℝ, ginibreCanonicalSchurEnergyTail a z W r x S Y≤
      ENNReal.ofReal (Real.exp (K+R₀/8-r/4))*
        ENNReal.ofReal (ginibrePhysicalSchurFrameEnvelope x*‖G'.det/G₀.det‖*
          Real.exp (K*(j:ℝ)+K₄*W*X₄)*P) := by
  let c := 2*(k+1:ℝ)*D
  let θ := (8*(1+c))⁻¹
  have hc : 0≤c := by unfold c; positivity
  have hden : 0<8*(1+c) := by positivity
  have hθ : 0<θ := inv_pos.mpr hden
  have hθc : θ*c≤1/8 := by
    dsimp only [θ]
    rw [inv_mul_eq_div,div_le_iff₀ hden]
    linarith
  obtain ⟨b,hb,d,K,C,hd,hK,hC,Hdet⟩ :=
    exists_norm_ginibrePhysicalSpecialRadialFactor_le_with_radialDefects k hδ hβ hτ hθ
  obtain ⟨K₄,hK₄,Htail⟩ := exists_lintegral_ginibrePhysicalSchurEnergyTail_le_of_envelope k
  refine ⟨b,hb,d,K,K₄,C,hd,hK,hK₄,hC,?_⟩
  intro l hL hbL x hx hSmall a ha z hz S Y rₛ hrₛ hrd g h hFields hY Z ε W hW hRatio hε hZ hDiag R' G' G₀ j X₄ b₀ P r
  let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let Q := ginibreGramBlockAmplitude B
  let U := ginibreGramBlockComplement B
  let H := ginibreFramePhysicalPrefix x
  let V : Matrix (J[l]×F[k]) (F[k]) ℂ :=
    ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
  obtain ⟨hU,hQU,hDet,hGram⟩ := ginibreCanonicalConeFrame_aligned (k:=k) (l:=l) x
  obtain ⟨Ω,hΩ,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hDet hGram
  let U₁ := Ω.val*U
  have hΩ₁ : Ω.valᴴ*Ω.val=1 := Unitary.star_mul_self_of_mem Ω.property
  have hΩ₂ : Ω.val*Ω.valᴴ=1 := Unitary.mul_star_self_of_mem Ω.property
  have hU₁ : U₁ᴴ*U₁=1 := by
    simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_assoc Uᴴ Ω.valᴴ,← Matrix.mul_assoc Ω.valᴴ,
      hΩ₁,Matrix.one_mul]
    exact hU
  have hP₁ : U₁*U₁ᴴ+V*Vᴴ=1 := by
    calc
      _ = Ω.val*(U*Uᴴ+Q*Qᴴ)*Ω.valᴴ := by
        rw [← hΩ]
        simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hQU,Matrix.mul_one,hΩ₂]
  have hCov (i : J[l]) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL H
      (ginibreFramePhysicalPrefix_isUnit_det x) (ginibreRingFrameNormalScale_ne_zero l) i
  have ha₁ : ‖a‖≤1 := by nlinarith only [hδ,ha,sq_nonneg (‖a‖-1)]
  let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
  let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
  let T (t : T[k]) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  let F (t : T[k]) := ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) Q U R Y/Δ
  let C₀ := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G'.det/G₀.det‖*P
  let J₀ := K*(1+(j:ℝ))+R₀/8
  have hP : 0≤P := Finset.prod_nonneg (fun _ _ ↦ by unfold b₀; positivity)
  have hC₀ : 0≤C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP
  have hPoint (t : T[k]) : ‖F t‖≤C₀*Real.exp (J₀+W*ginibreRingPhysicalSchurCost x (T t)/8) := by
    let E := W*ginibreRingPhysicalSchurCost x (T t)
    have hE₀ : 0≤E := mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg _ _)
    have hκ := ginibreRingResidualScaleSq_le V (T t) Z hW hε hCov
    dsimp only at hκ
    rw [← ginibreRingPhysicalSchurCost_eq_flagMeanCost hL x (T t)] at hκ
    have hκ' : ginibreRingResidualScaleSq V (T t) Z ε≤c*(R₀+E) := by
      apply hκ.trans
      change 2*(k+1:ℝ)*((l+1:ℝ)/W)*(ginibreHilbertSchmidtSq Z+E/3)≤_
      dsimp only [c]
      have hZ₀ := ginibreHilbertSchmidtSq_nonneg' Z
      gcongr
      linarith
    have hGrowth : θ*ginibreRingResidualScaleSq V (T t) Z ε≤R₀/8+E/8 := by
      calc
        _ ≤ θ*(c*(R₀+E)) := mul_le_mul_of_nonneg_left hκ' hθ.le
        _ = (θ*c)*(R₀+E) := by ring
        _ ≤ (1/8)*(R₀+E) := mul_le_mul_of_nonneg_right hθc (add_nonneg hR₀ hE₀)
        _ = _ := by ring
    have h := Hdet hL hbL x hx a ha z hz S Y rₛ hrₛ hrd hFields hY (T t) Z ε hDiag U₁ hU₁ hP₁
    unfold F
    rw [← ginibreRingSpecialRadialFactor_amplitude_gauge Ω hE hΛ,hΩ]
    refine h.trans ?_
    change _≤C₀*Real.exp (J₀+E/8)
    calc
      _ = C₀*Real.exp (K*(1+(j:ℝ))+θ*ginibreRingResidualScaleSq V (T t) Z ε) := by
        let A := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G'.det/G₀.det‖
        let M := Real.exp (K*(1+(j:ℝ))+θ*ginibreRingResidualScaleSq V (T t) Z ε)
        change A*M*P=(A*P)*M
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by unfold J₀; linarith only [hGrowth])) hC₀
  have h := Htail x hSmall (ginibrePhysicalSchurHeight_pos x)
    (norm_ginibreFramePhysicalPrefix_le_polynomial x) a ha₁ z hW F (B:=C₀) (J₀:=J₀) hC₀ hPoint r
  unfold ginibreCanonicalSchurEnergyTail
  simp only [ginibreCanonicalShiftedSchurIntegrand,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤ginibreRingPhysicalSchurTriangularWeight _ _ _ _ _ from Real.exp_nonneg _)]
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply congrArg ENNReal.ofReal
  unfold ginibrePhysicalSchurFrameEnvelope
  have hExp : J₀+K₄*W*X₄-r/4=(K+R₀/8-r/4)+(K*(j:ℝ)+K₄*W*X₄) := by unfold J₀; ring
  rw [hExp,Real.exp_add (K+R₀/8-r/4) (K*(j:ℝ)+K₄*W*X₄)]
  unfold C₀
  ring

end NHBandPoisson
