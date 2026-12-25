module

public import NHBandPoisson.CrossoverArcCenterPhysicalReference
public import NHBandPoisson.CrossoverArcScalarLogReferenceTests

/-! Under the scalar reference law at the origin, bounded tests of the
ideal forward physical determinant converge to the exact arc bridge tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 4200000 in
theorem tendsto_crossoverArcCenterIdealPhysicalReferenceTests
    (l : ℕ→ℕ) (hl : ∀ n,2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) (ψ : ℂ→ᵇℂ) :
    let T n := 3*((l n+1:ℝ)/W n)/2
    let T₀ := 3*τ/2
    let μ n := crossoverScalarFrameLaw (l n) (q:=0) (by norm_num) (by norm_num) (hW n)
    let ν n := crossoverRankOneInnovationLaw (l n)
    let μ₀ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    let r := (Real.sqrt T₀:ℂ)*w
    let s := (Real.sqrt T₀:ℂ)*conj w
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ x,ψ (crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2)
        ∂((μ n).prod (ν n) : Measure (RingIncrements (l n+1)×(Fin (l n+1)→ℝ))))) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,ψ (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀))) := by
  intro T T₀ μ ν μ₀ r s
  let c (a : ℝ) := crossoverArcCenterCoupling a w
  let cN (n : ℕ) := c ((l n+1:ℝ)/W n)
  have hc : Tendsto cN atTop (𝓝 (c τ)) :=
    ((continuous_crossoverArcCenterCoupling w).tendsto τ).comp hRatio
  have hcNZ : (c τ).1*(c τ).2≠0 := by
    dsimp only [c]
    rw [crossoverArcCenterCoupling_mul hτ.le]
    exact_mod_cast (mul_ne_zero (by positivity : 3*τ/2≠0)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))
  have hRef := tendsto_crossoverArcScalarLogReferenceMeshTests (fun _ ↦ 0) (q₀:=0) (δ:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    (by intro n; norm_num) tendsto_const_nhds l hl hL W hW hWidth hτ hRatio hcNZ
    ((continuous_fst.tendsto (c τ)).comp hc) ((continuous_snd.tendsto (c τ)).comp hc) d ψ
  let M (n : ℕ) := (μ n).map (ringIncrementPathReadout (l n+1) 1)
  let A (n : ℕ) (m : ℤ) := (quadraticRingInterpolatedPathLaw 0 (W n) (l n+1)).map
    (fun g : P ↦ Real.sqrt ((l n+1:ℝ)/W n) • g+crossoverWindingPath m)
  have hIntegrate (n : ℕ) (m : ℤ) :
      (∫ x,ψ (crossoverArcSampledPathBorder (cN n).1 (cN n).2 d
        (crossoverArcLogAngleFields x) (l n)) ∂((M n).prod (A n m) : Measure (P×P)))=
      (∫ x,ψ (crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2)
        ∂((μ n).prod (ν n) : Measure (RingIncrements (l n+1)×(Fin (l n+1)→ℝ)))) := by
    let B := ringIncrementPathReadout (l n+1) 1
    let U (z : Fin (l n+1)→ℝ) := crossoverRankOneScalarReferencePath 0 (W n) z+crossoverWindingPath m
    have hB : Continuous B := continuous_ringIncrementPathReadout _ _
    have hU : Continuous U :=
      (continuous_crossoverRankOneScalarReferencePath 0 (W n)).add_const _
    have hA : A n m=(ν n).map U := by
      symm
      simpa only [A,ν,U,Nat.cast_succ] using map_crossoverRankOneInnovationLaw_path (q:=0) (δ:=1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hW n) (hl n) m
    have hPair : (((M n).prod (A n m) : ProbabilityMeasure (P×P)) : Measure (P×P))=
        ((μ n).prod (ν n) : Measure (RingIncrements (l n+1)×(Fin (l n+1)→ℝ))).map (Prod.map B U) := by
      rw [hA]
      simp only [M,ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
      exact Measure.map_prod_map _ _ hB.measurable hU.measurable
    have hTest : Continuous (fun x : P×P ↦ ψ
        (crossoverArcSampledPathBorder (cN n).1 (cN n).2 d (crossoverArcLogAngleFields x) (l n))) :=
      ψ.continuous.comp ((continuous_crossoverArcSampledPathBorder (cN n).1 (cN n).2 d (l n)).comp
        continuous_crossoverArcLogAngleFields)
    rw [hPair,integral_map (hB.measurable.prodMap hU.measurable).aemeasurable hTest.aestronglyMeasurable]
    congr 1
    funext x
    exact congrArg (fun z ↦ ψ z)
      (crossoverArcCenterIdealReferenceValue_eq_sampled (hW n) w d m x.1 x.2).symm
  have hResponse (m : ℤ) (f : P×P) :
      crossoverArcBridgeResponse (c τ).1 (c τ).2 d m f=crossoverArcBridgeResponse r s d m f := by
    rw [← crossoverArcPathResponse_logBridge,← crossoverArcPathResponse_logBridge]
    exact crossoverArcPathResponse_centerCoupling_eq_balanced hτ hw d _
  simp only [sub_zero,mul_one] at hRef
  change Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
    ∫ x,ψ (crossoverArcSampledPathBorder (cN n).1 (cN n).2 d
      (crossoverArcLogAngleFields x) (l n)) ∂((M n).prod (A n m) : Measure (P×P)))) atTop
    (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
      ∫ f,ψ (crossoverArcBridgeResponse (c τ).1 (c τ).2 d m f) ∂μ₀.prod μ₀))) at hRef
  simpa only [hIntegrate,hResponse] using hRef

end NHBandPoisson
