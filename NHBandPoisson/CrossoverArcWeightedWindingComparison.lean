module

public import NHBandPoisson.CrossoverArcWeightedClipComparison
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! Sectorwise weighted clipping errors can be summed over all
winding sectors under a common second-moment bound for the likelihoods. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2400000 in
theorem tendsto_crossoverArcWeightedWindingClip_sub
    {X : ℕ→Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (hProb : ∀ n, IsProbabilityMeasure (μ n))
    (T : ℕ→ℝ) {T₀ : ℝ} (hT₀ : 0<T₀) (hT : Tendsto T atTop (𝓝 T₀))
    {R K : ℝ} (hR : 0<R)
    (F G Q : ∀ n,ℤ→X n→ℂ)
    (hF : ∀ n m,AEStronglyMeasurable (F n m) (μ n))
    (hG : ∀ n m,AEStronglyMeasurable (G n m) (μ n))
    (hQ : ∀ᶠ n in atTop, ∀ m,MemLp (Q n m) 2 (μ n) ∧ (∫ x,‖Q n m x‖^2 ∂μ n)≤K)
    (hLimit : ∀ m,Tendsto (fun n ↦ ∫ x,Q n m x*(crossoverArcDeterminantClip R (F n m x)-
      crossoverArcDeterminantClip R (G n m x)) ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
        ∫ x,Q n m x*crossoverArcDeterminantClip R (F n m x) ∂μ n))-
      (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
        ∫ x,Q n m x*crossoverArcDeterminantClip R (G n m x) ∂μ n))) atTop (𝓝 0) := by
  let A (U : ∀ n,ℤ→X n→ℂ) (n : ℕ) (m : ℤ) :=
    (-1:ℂ)^m*∫ x,Q n m x*crossoverArcDeterminantClip R (U n m x) ∂μ n
  let g (n : ℕ) (m : ℤ) := crossoverGaussianWindingWeight (T n) m
  have hA (n : ℕ) (m : ℤ) (U : ∀ n,ℤ→X n→ℂ)
      (hqn : MemLp (Q n m) 2 (μ n) ∧ (∫ x,‖Q n m x‖^2 ∂μ n)≤K) :
      ‖A U n m‖≤Real.sqrt K*R := by
    have hPn : IsProbabilityMeasure (μ n) := hProb n
    dsimp only [A]
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    exact norm_integral_crossoverArcWeightedClip_le hR hqn.1 hqn.2 (U n m)
  have hDiff : ∀ᶠ n in atTop, ∀ m,‖A F n m-A G n m‖≤2*(Real.sqrt K*R) := by
    filter_upwards [hQ] with n hn m
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hA n m F (hn m)) (hA n m G (hn m)))
  have hPoint (m : ℤ) : Tendsto (fun n ↦ A F n m-A G n m) atTop (𝓝 0) := by
    have h := (hLimit m).const_mul ((-1:ℂ)^m)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hQ] with n hn
    have hPn : IsProbabilityMeasure (μ n) := hProb n
    have hq := (hn m).1
    have hI := integrable_crossoverArcWeightedClip hR hq (F n m) (hF n m)
    have hJ := integrable_crossoverArcWeightedClip hR hq (G n m) (hG n m)
    simp only [A,mul_sub,integral_sub hI hJ]
  have hSum := tendsto_crossoverGaussianWindingWeightedSum T hT₀ hT
    (fun n m ↦ A F n m-A G n m) (fun _ ↦ 0) hPoint
    (by positivity : 0≤2*(Real.sqrt K*R)) hDiff
  simp only [mul_zero,tsum_zero] at hSum
  apply hSum.congr'
  have hTpos : ∀ᶠ n in atTop,0<T n := hT.eventually (Ioi_mem_nhds hT₀)
  filter_upwards [hQ,hTpos] with n hn hTn
  have hS (U : ∀ n,ℤ→X n→ℂ) : Summable (fun m ↦ (g n m:ℂ)*A U n m) := by
    apply ((summable_crossoverGaussianWindingWeight hTn).mul_right (Real.sqrt K*R)).of_norm_bounded
    intro m
    have hPos : 0≤g n m := Real.exp_nonneg _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hPos]
    exact mul_le_mul_of_nonneg_left (hA n m U (hn m)) hPos
  change (∑' m,(g n m:ℂ)*(A F n m-A G n m))=
    (∑' m,(g n m:ℂ)*A F n m)-(∑' m,(g n m:ℂ)*A G n m)
  simp_rw [mul_sub]
  exact (hS F).tsum_sub (hS G)

end NHBandPoisson
