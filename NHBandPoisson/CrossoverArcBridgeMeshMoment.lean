module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderL1
public import NHBandPoisson.CrossoverArcRankOneCausalMoment
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! Integrating the ideal determinant limit over paths and over the
signed winding weights reproduces the short-arc moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal ComplexConjugate Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

private theorem crossoverArc_norm_integral_le_lpNorm_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X→ℂ} (hF : MemLp F 2 μ) :
    ‖∫ f,F f ∂μ‖≤lpNorm F 2 μ := by
  have h21 : (1:ℝ≥0∞)≤2 := by norm_num
  calc
    ‖∫ f,F f ∂μ‖ ≤ ∫ f,‖F f‖ ∂μ := norm_integral_le_integral_norm _
    _ = lpNorm F 1 μ := (lpNorm_one_eq_integral_norm hF.aestronglyMeasurable).symm
    _ ≤ lpNorm F 2 μ := ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (f:=F) (μ:=μ) h21)

theorem norm_integral_crossoverArcBridgeMeshBorder_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    ‖∫ f, (crossoverArcBridgeMeshBorder r s d m f n).det ∂μ‖≤
      ‖(r*s)⁻¹‖*(2*Real.exp (T/4)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1) := by
  intro μ
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have h := memLp_and_lpNorm_crossoverArcBridgeMeshBorder_le hT r s hrs d n m
  exact (crossoverArc_norm_integral_le_lpNorm_two h.1).trans h.2

theorem norm_integral_crossoverArcBridgeMeshBorder_zero_le {T : ℝ} (hT : 0≤T)
    (d : ℝ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    ‖∫ f, (crossoverArcBridgeMeshBorder 0 0 d m f n).det ∂μ‖≤Real.exp (T/4) := by
  intro μ
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have h := memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_le hT d n m
  exact (crossoverArc_norm_integral_le_lpNorm_two h.1).trans h.2

theorem crossoverArcGaussianWindingWeight_ofReal (T : ℝ) (m : ℤ) :
    (crossoverGaussianWindingWeight T m:ℂ)=
      Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)) := by
  unfold crossoverGaussianWindingWeight
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

def crossoverArcRankOneMeshSecondMoment (T : ℝ≥0) (d : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  let μ := (crossoverBrownianBridgePathLaw (T:ℝ) : Measure P).prod
    (crossoverBrownianBridgePathLaw (T:ℝ) : Measure P)
  let r := (Real.sqrt (T:ℝ):ℂ)*w
  let s := (Real.sqrt (T:ℝ):ℂ)*conj w
  Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
    (∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*
      ((-1:ℂ)^m*∫ f,(crossoverArcBridgeMeshBorder r s d m f n).det ∂μ))

set_option maxHeartbeats 2000000 in
theorem tendsto_crossoverArcRankOneMeshSecondMoment {T : ℝ≥0} (hT : 0<T)
    (d : ℝ) (w : ℂ) :
    Tendsto (crossoverArcRankOneMeshSecondMoment T d w) atTop
      (𝓝 (crossoverArcRankOneCausalSecondMoment T d w)) := by
  let μ := (crossoverBrownianBridgePathLaw (T:ℝ) : Measure P).prod
    (crossoverBrownianBridgePathLaw (T:ℝ) : Measure P)
  let r := (Real.sqrt (T:ℝ):ℂ)*w
  let s := (Real.sqrt (T:ℝ):ℂ)*conj w
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hRoot : (Real.sqrt (T:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hT').ne'
  have hCouple : r*s≠0 ∨ (r=0 ∧ s=0) := by
    by_cases hw : w=0
    · exact Or.inr (by simp [r,s,hw])
    · exact Or.inl (mul_ne_zero (mul_ne_zero hRoot hw)
        (mul_ne_zero hRoot ((map_ne_zero (starRingEnd ℂ)).mpr hw)))
  let B (n : ℕ) (m : ℤ) := ∫ f,(crossoverArcBridgeMeshBorder r s d m f n).det ∂μ
  let A (m : ℤ) := ∫ f,crossoverArcBridgeResponse r s d m f ∂μ
  let K := ‖(r*s)⁻¹‖*(2*Real.exp ((T:ℝ)/4)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1)
  let C := max K (Real.exp ((T:ℝ)/4))
  have hC : 0≤C := (Real.exp_nonneg _).trans (le_max_right _ _)
  have hB (m : ℤ) : Tendsto (fun n ↦ B n m) atTop (𝓝 (A m)) := by
    rcases hCouple with hrs | ⟨hr,hs⟩
    · exact tendsto_integral_crossoverArcBridgeMeshBorder hT'.le r s hrs d m
    · simpa only [B,A,hr,hs] using tendsto_integral_crossoverArcBridgeMeshBorder_zero hT'.le d m
  have hSigned (m : ℤ) :
      Tendsto (fun n ↦ (-1:ℂ)^m*B n m) atTop (𝓝 ((-1:ℂ)^m*A m)) :=
    (hB m).const_mul _
  have hUniform (n : ℕ) (m : ℤ) : ‖(-1:ℂ)^m*B n m‖≤C := by
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    rcases hCouple with hrs | ⟨hr,hs⟩
    · exact (norm_integral_crossoverArcBridgeMeshBorder_le hT'.le r s hrs d n m).trans
        (le_max_left _ _)
    · have hz : ‖B n m‖≤Real.exp ((T:ℝ)/4) := by
        simpa only [B,hr,hs] using norm_integral_crossoverArcBridgeMeshBorder_zero_le hT'.le d n m
      exact hz.trans (le_max_right _ _)
  have hSum := tendsto_crossoverGaussianWindingWeightedSum (fun _ ↦ (T:ℝ))
    hT' tendsto_const_nhds _ _ hSigned hC (Eventually.of_forall hUniform)
  have hTerm (m : ℤ) :
      (crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*A m)=
        ∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
          crossoverArcBridgeResponse r s d m f) ∂μ := by
    rw [integral_const_mul,integral_const_mul,crossoverArcGaussianWindingWeight_ofReal,
      mul_left_comm]
  have hLimit := hSum.const_mul (Complex.exp ((d*‖w‖^2:ℝ):ℂ))
  change Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
    (∑' m : ℤ, (crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*B n m))) atTop
    (𝓝 (crossoverArcRankOneCausalSecondMoment T d w))
  simpa only [hTerm,crossoverArcRankOneCausalSecondMoment,
    B,A,μ,r,s] using hLimit

theorem tendsto_crossoverArcRankOneMeshSecondMoment_shortArcSeries {T : ℝ≥0}
    (hT : 0<T) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (w : ℂ) :
    Tendsto (crossoverArcRankOneMeshSecondMoment T d w) atTop
      (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue T⁻¹) T d (‖w‖^2):ℂ)) := by
  rw [← crossoverArcRankOneCausalSecondMoment_eq_shortArcSeries hT hd hd₁ w]
  exact tendsto_crossoverArcRankOneMeshSecondMoment hT d w

end NHBandPoisson
