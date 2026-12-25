module

public import NHBandPoisson.CrossoverPhysicalSpatialPinnedSource
public import NHBandPoisson.CrossoverArcCompactResidualBound
public import NHBandPoisson.CrossoverArcOrdinarySourceMultiplier

/-! The compact-chart comparison combines the spatial regression
source and the ordinary-coordinate exponent on the same finite frame. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J×F) F ℂ
local notation "N" => J×P

set_option maxHeartbeats 3300000 in
theorem norm_crossoverPhysicalSpatialWeightedDet₂_sub_le_on_compact
    (Q : V) (B D : M) (a : J→ℂ) (S R Z : J→M) (u : J→ComplexUnitary F)
    (G : Matrix N N ℂ) {W U K H M₀ : ℝ} (hW : 0<W) (hU : 1≤U) (hTrace : B.trace=D.trace)
    (hD : ‖D‖≤U) (hB : ‖B‖≤U) (hDa : ∀ i,‖D-a i • (1:M)‖≤U)
    (hBa : ∀ i,‖B-a i • (1:M)‖≤U) (hZ : ∀ i,‖Z i‖≤U) (hu : ∀ i,‖(u i).val‖≤1)
    (ha : ∀ i,‖a i‖≤K) :
    let F₀ (i : J) := (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i
    let L (i : J) := ginibreRingBlockRows Q i ⊗ₖ (1:M)
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*W))⁻¹
    let u₀ := (1/(l+1:ℝ):ℝ) •
      ∑ i,crossoverSpatialPrelimitExponent D B (F₀ i) (S i) (R i) (Z i) (u i)
    let u₁ := (1/(l+1:ℝ):ℝ) •
      ∑ i,crossoverSpatialPrelimitExponent (D-a i • 1) (B-a i • 1) (F₀ i) (S i) (R i) (Z i) (u i)
    let E := (1/(l+1:ℝ))*(2*(k+1:ℝ)*U^3*
      ∑ i,(‖R i-1‖+‖Z i-(u i).val‖+‖(S i)⁻¹-(F₀ i)⁻¹‖))
    let M₁ := G+ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCutAmplitudeTransfer Q
    let M₀' := G+ginibreRingSpatialResidualBySite Q B D 0 ε*ginibreRingCutAmplitudeTransfer Q
    (∀ i,‖F₀ i‖≤U) → (∀ i,IsUnit (F₀ i).det) →
    (∀ i,IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i,‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖≤U) →
    (∀ i,‖L i‖≤U) → (∀ i,‖(L i)⁻¹‖≤U) →
    u₀.re≤M₀ → u₁.re≤M₀ → E≤1 →
    ginibreComplexFrobeniusSq M₁≤H → ginibreComplexFrobeniusSq M₀'≤H →
    ‖Complex.exp u₁*crossoverFiniteDet₂ M₁-Complex.exp u₀*crossoverFiniteDet₂ M₀'‖≤
      Real.exp M₀*(Real.exp (4*H+1)*Real.sqrt (4*(k+1:ℝ)^4*(U^2*K*(1+U^2))^2/W) +
        2*Real.exp (H/2)*E) := by
  intro F₀ L ε u₀ u₁ E M₁ M₀' hF hFInv hMean hMeanInv hL hLI hu₀ hu₁ hE hM₁ hM₀
  have hExponent : ‖u₁-u₀‖≤E := by
    have h := norm_sum_crossoverSpatialPrelimitExponent_translate_le D B F₀ S R Z u a hTrace
      hFInv hU hD hB hDa hBa hF hu hZ
    unfold u₁ u₀ E
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    simpa only [Nat.cast_succ] using mul_le_mul_of_nonneg_left h (by positivity : 0≤1/(l+1:ℝ))
  have hOne : M₁=G+crossoverArcLiftedSourceResidual F₀ D B a L (fun i ↦ (L i)⁻¹) ε :=
    congrArg (G+·) (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource Q B D a ε)
  have hZero : M₀'=G+crossoverArcLiftedSourceResidual F₀ D B 0 L (fun i ↦ (L i)⁻¹) ε :=
    congrArg (G+·) (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource Q B D 0 ε)
  have h := norm_crossoverArcWeightedLiftedSource_sub_le_on_compact F₀ D B a L (fun i ↦ (L i)⁻¹)
    G u₀ u₁ hW (zero_le_one.trans hU) hF hMean hMeanInv ha hL hLI hu₀ hu₁ hE hExponent
    (hOne ▸ hM₁) (hZero ▸ hM₀)
  rw [hOne,hZero]
  simpa only [ε,Nat.cast_succ] using h

set_option maxHeartbeats 3900000 in
theorem norm_crossoverPhysicalSpatialOrdinaryWeightedDet₂_sub_le_on_compact
    (Q : V) (B D : M) (a : J→ℂ) (S R Z : J→M) (u : J→ComplexUnitary F)
    (G : Matrix N N ℂ) (n W : ℕ) (hW : 0<W) {U K H M₀ : ℝ}
    (hU : 1≤U) (hTrace : B.trace=D.trace)
    (hD : ‖D‖≤U) (hB : ‖B‖≤U) (hDa : ∀ i,‖D-a i • (1:M)‖≤U)
    (hBa : ∀ i,‖B-a i • (1:M)‖≤U) (hZ : ∀ i,‖Z i‖≤U)
    (hu : ∀ i,‖(u i).val‖≤1) (ha : ∀ i,‖a i‖≤K) :
    let F₀ (i : J) := (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i
    let L (i : J) := ginibreRingBlockRows Q i ⊗ₖ (1:M)
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*(W:ℝ)))⁻¹
    let t := ε^2
    let D' (i : J) := D-a i • 1
    let B' (i : J) := B-a i • 1
    let Q₀ i := R i*D*Z i*Dᴴ*(u i).valᴴ
    let Q₁ i := R i*D' i*Z i*(D' i)ᴴ*(u i).valᴴ
    let H₀ i := (Bᴴ*F₀ i*B*(S i)⁻¹).trace
    let H₁ i := ((B' i)ᴴ*F₀ i*B' i*(S i)⁻¹).trace
    let E := 2*(n:ℝ)*(∑ i, (ginibreComplexFrobeniusSq ((t:ℂ) • Q₀ i)+
        ginibreComplexFrobeniusSq ((t:ℂ) • Q₁ i)))+
      |(n:ℝ)-(W:ℝ)| * t*(∑ i, (‖(Q₀ i).trace‖+‖(Q₁ i).trace‖))+
      (W:ℝ)*t*(2*(k+1:ℝ)*U^3)*(∑ i, (‖R i-1‖+‖Z i-(u i).val‖+‖(S i)⁻¹-(F₀ i)⁻¹‖))
    let M₁ := G+ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCutAmplitudeTransfer Q
    let M₀' := G+ginibreRingSpatialResidualBySite Q B D 0 ε*ginibreRingCutAmplitudeTransfer Q
    let w (Q : J→M) (H : J→ℂ) :=
      (∏ i,((1:M)+(t:ℂ) • Q i).det^n)*Complex.exp (-(W:ℂ)*(t:ℂ)*(∑ i,H i))
    (∀ i,‖F₀ i‖≤U) → (∀ i,IsUnit (F₀ i).det) →
    (∀ i,IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i,‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖≤U) →
    (∀ i,‖L i‖≤U) → (∀ i,‖(L i)⁻¹‖≤U) →
    (∀ i,‖(t:ℂ) • Q₀ i‖≤1/2) → (∀ i,‖(t:ℂ) • Q₁ i‖≤1/2) →
    (crossoverArcOrdinarySourceLog n W t Q₀ H₀).re≤M₀ →
    (crossoverArcOrdinarySourceLog n W t Q₁ H₁).re≤M₀ → E≤1 →
    ginibreComplexFrobeniusSq M₁≤H → ginibreComplexFrobeniusSq M₀'≤H →
    ‖w Q₁ H₁*crossoverFiniteDet₂ M₁-w Q₀ H₀*crossoverFiniteDet₂ M₀'‖≤
      Real.exp M₀*(Real.exp (4*H+1)*Real.sqrt (4*(k+1:ℝ)^4*(U^2*K*(1+U^2))^2/(W:ℝ)) +
        2*Real.exp (H/2)*E) := by
  intro F₀ L ε t D' B' Q₀ Q₁ H₀ H₁ E M₁ M₀' w hF hFi hMean hMeanInv hL hLI hQ₀ hQ₁
    hRe₀ hRe₁ hE hM₁ hM₀
  have hExponent := norm_crossoverArcOrdinarySourceLog_translate_le n W (sq_nonneg ε)
    D B F₀ S R Z u a hTrace hFi hU hD hB hDa hBa hF hu hZ hQ₀ hQ₁
  have hOne : M₁=G+crossoverArcLiftedSourceResidual F₀ D B a L (fun i ↦ (L i)⁻¹) ε :=
    congrArg (G+·) (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource Q B D a ε)
  have hZero : M₀'=G+crossoverArcLiftedSourceResidual F₀ D B 0 L (fun i ↦ (L i)⁻¹) ε :=
    congrArg (G+·) (ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource Q B D 0 ε)
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have h := norm_crossoverArcWeightedLiftedSource_sub_le_on_compact F₀ D B a L (fun i ↦ (L i)⁻¹)
    G (crossoverArcOrdinarySourceLog n W t Q₀ H₀) (crossoverArcOrdinarySourceLog n W t Q₁ H₁)
    hWr (zero_le_one.trans hU) hF hMean hMeanInv ha hL hLI hRe₀ hRe₁ hE hExponent
    (hOne ▸ hM₁) (hZero ▸ hM₀)
  unfold w
  rw [← exp_crossoverArcOrdinarySourceLog n W t Q₁ H₁ hQ₁,
    ← exp_crossoverArcOrdinarySourceLog n W t Q₀ H₀ hQ₀,hOne,hZero]
  simpa only [ε,Nat.cast_succ] using h

end NHBandPoisson
