module

public import NHBandPoisson.CrossoverCenterAngularStationary
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing
public import NHBandPoisson.CrossoverRankOneQuadraticReferenceTrace

/-! The angular quadratic trace-log converges in mean on the product
Gaussian Frobenius tangent reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ProbabilityTheory Kronecker Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F × F) (F × F) ℂ

theorem crossoverEdgeTraceLogCoefficient_center_angular_eq_lag (Y : J → M) :
    let K := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    crossoverEdgeTraceLogCoefficient K
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)) =
        ((k:ℂ)/2) * ∑ h : J, crossoverCenterAngularTraceLogLag h *
          ∑ i : J, (Y i * Y (i+h)).trace := by
  intro K
  rw [crossoverEdgeTraceLogCoefficient_center_angular]
  simp_rw [crossoverCenterAngularTraceLogLag, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero, ← pow_two]

theorem trace_crossoverCompactFrobeniusCoordinates_mul
    (x y : F × F → ℝ) :
    ((crossoverCompactFrobeniusCoordinates k x)*(crossoverCompactFrobeniusCoordinates k y)).trace =
      ((∑ p, x p*y p : ℝ):ℂ) := by
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using trace_re_crossoverCompactFrobeniusCoordinates_mul x y
  · let X := crossoverCompactFrobeniusCoordinates k x
    let Y := crossoverCompactFrobeniusCoordinates k y
    have hs := Matrix.trace_conjTranspose (X*Y)
    rw [Matrix.conjTranspose_mul, (isHermitian_crossoverCompactFrobeniusCoordinates x).eq,
      (isHermitian_crossoverCompactFrobeniusCoordinates y).eq, Matrix.trace_mul_comm Y X] at hs
    have h := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at h
    change (X*Y).trace.im=0
    linarith

def crossoverCenterAngularGaussianTangent (w : ℕ → ℝ) (W : ℝ)
    (x : F × F → (J → ℝ) × (J → ℝ)) (i : J) : M :=
  crossoverCompactFrobeniusCoordinates k (fun p ↦ crossoverRankOneReferenceIncrement w W true (x p) i)

theorem crossoverEdgeTraceLogCoefficient_center_angular_gaussian_eq
    (w : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W) (x : F × F → (J → ℝ) × (J → ℝ)) :
    let Y := crossoverCenterAngularGaussianTangent w W x
    let K := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)
    crossoverEdgeTraceLogCoefficient K
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)) =
      ((k:ℂ)/2)*∑ p : F × F, crossoverWeightedPairLagSum w W
        (crossoverCenterAngularTraceLogLag (l:=l)) 0 true true (x p) := by
  intro Y K
  rw [crossoverEdgeTraceLogCoefficient_center_angular_eq_lag]
  have hLag (h : J) : (∑ i, (Y i*Y (i+h)).trace) =
      ∑ p : F × F, (crossoverScalarPairLagAverage w W h true true (x p):ℂ) := by
    simp only [Y, crossoverCenterAngularGaussianTangent, trace_crossoverCompactFrobeniusCoordinates_mul,
      Complex.ofReal_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Complex.ofReal_sum]
    congr 1
    simp only [crossoverRankOneReferenceIncrement, crossoverScalarPairLagAverage, ite_true,
      div_mul_div_comm, ← pow_two, Real.sq_sqrt hW, Finset.sum_div]
  simp only [hLag, Finset.mul_sum, crossoverWeightedPairLagSum, Int.cast_zero, add_zero]
  rw [Finset.sum_comm]

theorem tendsto_integral_norm_crossoverCenterAngularWeightedPairLagSum (l : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, ‖crossoverWeightedPairLagSum (w n) (W n)
      (crossoverCenterAngularTraceLogLag (l:=l n)) 0 true true x-((-5*τ/8:ℝ):ℂ)‖
      ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_crossoverCenterAngularTraceLogLag_geometric
  have hBound : ∀ᶠ n in atTop, ∀ j : Fin (l n+1),
      ‖crossoverCenterAngularTraceLogLag j‖≤C*r^(cyclicBlockDistance j 0) := by
    filter_upwards [hl.eventually_ge_atTop 2] with n hn
    exact H (l n) (by omega)
  have h := tendsto_integral_norm_crossoverWeightedPairLagSum_sub
    (by norm_num : (0:ℝ)<1) le_rfl le_rfl (by norm_num : (0:ℝ)≤1-1)
    (fun _ ↦ 0) W tendsto_const_nhds (by simp) l hl hW hAspect
    (fun n ↦ crossoverCenterAngularTraceLogLag (l:=l n)) crossoverCenterAngularInfiniteTraceLogLag
    hC.le hr.le hr₁ hBound (tendsto_crossoverCenterAngularTraceLogLag l hl) 0 true true
  simpa only [add_zero, tsum_crossoverCenterAngularInfiniteTraceLogLag] using h

set_option maxHeartbeats 6500000 in
theorem tendsto_integral_norm_crossoverEdgeTraceLogCoefficient_center_angular_gaussian
    (k : ℕ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    let μ n := Measure.pi (fun _ : Fin k × Fin k ↦ (ν n).prod (ν n))
    Tendsto (fun n ↦ ∫ x, ‖
      let Y := crossoverCenterAngularGaussianTangent (w n) (W n) x
      let K := ginibreFlatAugmentedSiteEdge (l n+1) 0 ⊗ₖ (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ)
      crossoverEdgeTraceLogCoefficient K
        (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
        (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)) -
        ((-5 * τ * (k:ℝ)^3/16:ℝ):ℂ)‖ ∂μ n) atTop (𝓝 0) := by
  intro w ν μ
  let c : ℂ := ((-5*τ/8:ℝ):ℂ)
  let a : ℂ := (k:ℂ)/2
  let Q n := crossoverWeightedPairLagSum (w n) (W n) (crossoverCenterAngularTraceLogLag (l:=l n))
    0 true true
  have hc : a*(∑ _ : Fin k × Fin k, c) = ((-5*τ*(k:ℝ)^3/16:ℝ):ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    unfold a c
    push_cast
    ring
  have hT := tendsto_integral_norm_crossoverCenterAngularWeightedPairLagSum l hl W hW hAspect
  have hUpper : Tendsto (fun n ↦ ‖a‖*(k:ℝ)^2*
      ∫ x, ‖Q n x-c‖ ∂(ν n).prod (ν n)) atTop (𝓝 0) := by
    simpa only [c, Q, mul_zero] using hT.const_mul (‖a‖*(k:ℝ)^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hW.eventually_ge_atTop 0] with n hn
    let D x := ‖Q n x-c‖
    have hI : Integrable (fun x ↦ Q n x-c) ((ν n).prod (ν n)) :=
      (integrable_crossoverWeightedPairLagSum (w n) (W n) (crossoverCenterAngularTraceLogLag (l:=l n))
        0 true true).sub (integrable_const c)
    have hMP (p : Fin k × Fin k) : MeasurePreserving (Function.eval p) (μ n) ((ν n).prod (ν n)) :=
      measurePreserving_eval (fun _ : Fin k × Fin k ↦ (ν n).prod (ν n)) p
    have hDI (p : Fin k × Fin k) : Integrable (fun x ↦ D (x p)) (μ n) :=
      (hMP p).integrable_comp_of_integrable hI.norm
    have hEval (p : Fin k × Fin k) :
        (∫ x, D (x p) ∂μ n) = ∫ z, D z ∂(ν n).prod (ν n) := by
      have hA : AEStronglyMeasurable D (Measure.map (Function.eval p) (μ n)) := by
        rw [(hMP p).map_eq]
        exact hI.norm.aestronglyMeasurable
      rw [← integral_map (hMP p).measurable.aemeasurable hA, (hMP p).map_eq]
    simp only [crossoverEdgeTraceLogCoefficient_center_angular_gaussian_eq (w n) hn, ← hc]
    change (∫ x, ‖a*(∑ p : Fin k × Fin k,Q n (x p))-a*(∑ _ : Fin k × Fin k,c)‖ ∂μ n) ≤ _
    simp only [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hNorm : Integrable (fun x ↦ ‖a‖ * ‖∑ p : Fin k × Fin k, (Q n (x p)-c)‖) (μ n) :=
      ((integrable_finsetSum _ fun p _ ↦ (hMP p).integrable_comp_of_integrable hI).norm).const_mul _
    have hSum : Integrable (fun x ↦ ‖a‖ * ∑ p : Fin k × Fin k, D (x p)) (μ n) :=
      (integrable_finsetSum _ fun p _ ↦ hDI p).const_mul _
    refine (integral_mono hNorm hSum (fun x ↦ ?_)).trans_eq ?_
    · exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg a)
    · rw [integral_const_mul, integral_finsetSum _ (fun p _ ↦ hDI p)]
      simp only [hEval, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, D]
      ring

end NHBandPoisson
