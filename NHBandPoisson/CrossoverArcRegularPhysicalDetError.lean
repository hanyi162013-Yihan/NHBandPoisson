module

public import NHBandPoisson.CrossoverArcPhysicalChartEnvelope

/-! Quantitative normalized determinant error in the centered physical
arc chart with a bounded microscopic base potential. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "HS" => ginibreComplexFrobeniusSq

set_option maxHeartbeats 7000000 in
theorem norm_crossoverArcCenteredCanonicalDet_sub_ideal_le
    (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (g a R : J→ℂ) (hG : ∀ i,‖g i‖≤1) (ε t : ℂ) {W B K ρ : ℝ}
    (hW : 0<W) (hB₀ : 0≤B) (hK₀ : 0≤K) (hB : ∀ i,‖a i‖≤B)
    (hK : ∀ i j,Real.sqrt (crossoverRankOnePhysicalMass b i)/Real.sqrt (crossoverRankOnePhysicalMass b j)≤K)
    (hε : ‖ε‖≤(Real.sqrt ((l+1:ℝ)*W))⁻¹) (hρ₀ : 0≤ρ) (hρ : ρ≤1)
    (hSize : ∀ i,|b i|+|y i|≤ρ) :
    let D := crossoverRankOneRegularSiteEdge b y R 0
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
    let Z := crossoverArcActualCanonicalSource b (fun i ↦ ε*a i) (fun i ↦ t*g i)
    let U := crossoverArcPhysicalCausalTop b (fun i ↦ t*g i)
    let V := crossoverArcGaugedSourceLower y U
    let C := (l+1:ℝ)^2*(‖t‖*K)^2
    let E₀ := 4*(B*K)^2/W
    let Δ := (9/4:ℝ)*(l+1:ℝ)*‖t‖^2
    let H := 4*‖D⁻¹‖^2*(C+E₀)+(13/2)*C+2*Δ+2*(‖D⁻¹‖^2+5)
    let E₁ := 4*(‖D⁻¹‖^2*(2*E₀)+‖D⁻¹-D₀⁻¹‖^2*(2*C)+
      HS ((ginibreFlatEdgeKernel (l+1))⁻¹*V-(3/2:ℝ) • V))
    let E₂ := ‖D⁻¹‖*(‖D-D₀‖+3*ρ)*(3/2)
    IsUnit D.det →
    ‖(crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det-
      (crossoverArcIdealForwardPhysicalBorder b y g t).det‖≤
      Real.exp (4*H-1)*(Real.sqrt (E₁+2*E₂^2)+Real.sqrt Δ) := by
  intro D D₀ Z U V C E₀ Δ H E₁ E₂ hD
  let S := crossoverArcGaugedSource y Z
  let F := crossoverArcIdealForwardPhysicalBorder b y g t
  let A := crossoverArcCanonicalWeightedBorder b y g D Z
  let P := A.toBlocks₁₂
  let Q := F.toBlocks₁₂
  let E := F.toBlocks₂₁
  let T := crossoverArcIdealBackwardPhysicalShift b y g t
  let T₀ := F.toBlocks₁₁-1
  let Δ₀ := crossoverArcIdealPhysicalCutCorrection g t
  let K₀ := ‖D⁻¹‖
  have hC₀ : 0≤C := by unfold C; positivity
  have hE₀₀ : 0≤E₀ := by unfold E₀; positivity
  have hΔ₀ : 0≤Δ := by unfold Δ; positivity
  have hZ : HS (Z-U)≤E₀ := ginibreComplexFrobeniusSq_crossoverArcActualCanonicalSource_sub_le
    b a (fun i ↦ t*g i) ε hW hB₀ hK₀ hB hK hε
  have hU : HS U≤C := ginibreComplexFrobeniusSq_crossoverArcPhysicalCausalTop_le b g t hK₀ hG hK
  have hS : HS (D⁻¹*S)≤4*K₀^2*(C+E₀) := by
    have hZZ : HS Z≤2*(C+E₀) := by
      conv_lhs => rw [← sub_add_cancel Z U]
      exact (ginibreComplexFrobeniusSq_add_le _ _).trans
        (mul_le_mul_of_nonneg_left ((add_le_add hZ hU).trans_eq (add_comm _ _)) (by norm_num))
    have h := ginibreComplexFrobeniusSq_mul_le D⁻¹ S
    rw [show S=crossoverArcGaugedSource y Z from rfl,ginibreComplexFrobeniusSq_crossoverArcGaugedSource] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZZ (by norm_num)) (sq_nonneg _))).trans_eq (by ring)
  obtain ⟨hP,hE⟩ : ‖P‖≤1 ∧ ‖E‖≤1 := norm_crossoverArcPhysicalInputOutputNormals_le b y g hG
  have hPD : ‖D⁻¹*P‖≤K₀ := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hP)
  have hQEq : Q=P*crossoverRankOneNormalReciprocal 0 := crossoverArcIdealForward_normalInput b y g t
  have hQ : ‖Q‖≤3/2 := by
    rw [hQEq]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hP l2_norm_crossoverRankOneNormalReciprocal_center_le
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  obtain ⟨hT,hT₀⟩ : HS T≤(13/4:ℝ)*C ∧ HS T₀≤(13/4:ℝ)*C := by
    have h := ginibreComplexFrobeniusSq_crossoverArcIdealPhysicalShifts_le b y g t hK₀ hG hK
    simpa only [C,mul_assoc] using h
  have hΔ : HS Δ₀≤Δ := ginibreComplexFrobeniusSq_crossoverArcIdealPhysicalCutCorrection_le g hG t
  have hT₁ : HS (T₀+Δ₀)≤(13/2:ℝ)*C+2*Δ := by
    exact (ginibreComplexFrobeniusSq_add_le _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hT₀ hΔ) (by norm_num)).trans_eq (by ring))
  have h0 : 0≤4*K₀^2*(C+E₀) := by positivity
  have h1 : HS (crossoverArcCanonicalNormalizedShift (D⁻¹*S) (D⁻¹*P) E)≤H := by
    have h := ginibreComplexFrobeniusSq_crossoverArcCanonicalNormalizedShift_le (D⁻¹*S) (D⁻¹*P) E
    have hP₂ := pow_le_pow_left₀ (norm_nonneg _) hPD 2
    have hE₂ := pow_le_pow_left₀ (norm_nonneg _) hE 2
    norm_num [Fintype.card_sum] at h
    unfold H
    change _≤4*K₀^2*(C+E₀)+(13/2)*C+2*Δ+2*(K₀^2+5)
    linarith only [h,hS,hP₂,hE₂,hC₀,hΔ₀]
  have hOther (Y : Matrix (J⊕J) (J⊕J) ℂ) (hY : HS Y≤(13/2:ℝ)*C+2*Δ) :
      HS (crossoverArcCanonicalNormalizedShift Y Q E)≤H := by
    have h := ginibreComplexFrobeniusSq_crossoverArcCanonicalNormalizedShift_le Y Q E
    have hQ₂ := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    have hE₂ := pow_le_pow_left₀ (norm_nonneg _) hE 2
    norm_num [Fintype.card_sum] at h
    change _≤4*K₀^2*(C+E₀)+(13/2)*C+2*Δ+2*(K₀^2+5)
    linarith only [h,hY,hQ₂,hE₂,h0,sq_nonneg K₀]
  have h2 := hOther T (hT.trans (by linarith only [hC₀,hΔ₀]))
  have h3 := hOther (T₀+Δ₀) hT₁
  have h4 := hOther T₀ (hT₀.trans (by linarith only [hC₀,hΔ₀]))
  have hMain := norm_crossoverArcCanonicalWeightedBorder_div_sub_ideal_le b y g hG t R Z H hD h1 h2 h3 h4
  have hErr := ginibreComplexFrobeniusSq_crossoverArcCenteredGaugedSourceResponse_le D y Z U
  change HS (D⁻¹*S-T)≤4*(K₀^2*(2*HS (Z-U))+‖D⁻¹-D₀⁻¹‖^2*(2*HS U)+
    HS ((ginibreFlatEdgeKernel (l+1))⁻¹*V-(3/2:ℝ) • V)) at hErr
  have hErr₁ : HS (D⁻¹*S-T)≤E₁ := by
    refine hErr.trans ?_
    dsimp only [E₁]
    gcongr
  have hErr₂ : ‖D⁻¹*P-Q‖≤E₂ := by
    rw [hQEq]
    have h := norm_crossoverArcCenteredWeightedNormalResponse_sub_le D hD b y hb m hy g hρ₀ hρ hSize
    change ‖D⁻¹*P-P*crossoverRankOneNormalReciprocal 0‖≤K₀*(‖D-D₀‖*‖P‖+3*ρ)*‖crossoverRankOneNormalReciprocal 0‖ at h
    refine h.trans ?_
    unfold E₂
    have hNP : ‖D-D₀‖*‖P‖≤‖D-D₀‖ := mul_le_of_le_one_right (norm_nonneg _) hP
    gcongr
    exact l2_norm_crossoverRankOneNormalReciprocal_center_le
  refine hMain.trans ?_
  gcongr

end NHBandPoisson
