module

public import NHBandPoisson.CriticalRingMicroscopicEmpiricalMoments
public import NHBandPoisson.CriticalRingMassReadout

/-! The microscopic log energy has a spatially uniform limiting
intensity. Every continuous spatial test converges in mean square. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_sq_of_movingCenter
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    {a : ℕ → ℝ} {b : ℝ} (hA : Tendsto a atTop (𝓝 b))
    (hI : ∀ᶠ n in atTop, Integrable (fun x ↦ (X n x-a n)^2) (P n))
    (hT : Tendsto (fun n ↦ ∫ x, (X n x-a n)^2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, (X n x-b)^2 ∂P n) atTop (𝓝 0) := by
  have hDiff := ((hA.sub_const b).pow 2).const_mul (2:ℝ)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hDiff
  have h := (hT.const_mul (2:ℝ)).add hDiff
  rw [mul_zero,add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ h
  filter_upwards [hI] with n hn
  let A (x : Ω n) := (X n x-a n)^2
  let C := (a n-b)^2
  have hB (x : Ω n) : (X n x-b)^2 ≤ 2*A x+2*C := by
    dsimp [A,C]
    nlinarith only [sq_nonneg ((X n x-a n)-(a n-b))]
  have hDom : Integrable (fun x ↦ 2*A x+2*C) (P n) := (hn.const_mul _).add (integrable_const _)
  have hYr : Integrable (fun x ↦ (X n x-b)^2) (P n) := by
    refine hDom.mono' (((hX n).sub_const b).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB x
  refine (integral_mono hYr hDom hB).trans_eq ?_
  rw [integral_add (hn.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]

set_option maxHeartbeats 7500000 in
theorem tendsto_integral_sq_ringWindowSpatialLogEdge_sub_product
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (φ : C(unitInterval, ℝ)) {g : ℝ → ℝ} (hg : Continuous g)
    (p : ℕ) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ x, |g x| ≤ B*(1+|x|^p)) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) L (left n) (U n) : Measure (Fin L → ℝ))
      ∫ x, (ringScaledLogEdgeWeightedAverage W (fun j ↦ φ (quadraticRingSiteTime j)) g x-
        a*unitIntervalPathMean φ)^2 ∂P) atTop (𝓝 0) := by
  intro γ a
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
    Measure (Fin (L n) → ℝ))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
      Measure (Fin (L n) → ℝ)))
  let w (n : ℕ) (j : Fin (L n)) := φ (quadraticRingSiteTime j)
  let X (n : ℕ) := ringScaledLogEdgeWeightedAverage ((m n+2:ℕ):ℝ) (w n) g
  have hw (n : ℕ) (j : Fin (L n)) : |w n j| ≤ ‖φ‖ := by
    simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (quadraticRingSiteTime j)
  have h := eventually_integrable_and_tendsto_sq_ringWindowWeightedLogEdge_polynomialGrowth
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    hg p hB hBound w (norm_nonneg _) hw
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hMean (n : ℕ) : (((L n:ℝ)⁻¹)*(∑ j, w n j)) = ringPathSiteMean (L n) φ := by
    rw [ringPathSiteMean_apply,div_eq_inv_mul]
  have hCenter : Tendsto (fun n ↦ a*(((L n:ℝ)⁻¹)*(∑ j, w n j))) atTop
      (𝓝 (a*unitIntervalPathMean φ)) := by
    simpa only [hMean] using (tendsto_ringPathSiteMean L (fun _ ↦ Nat.succ_pos _) hL φ).const_mul a
  exact tendsto_integral_sq_of_movingCenter P X
    (fun n ↦ measurable_ringScaledLogEdgeWeightedAverage _ _ hg.measurable) hCenter h.1 h.2

theorem ringScaledLogEdgeWeightedAverage_sq_eq_logQuadraticVariation {L : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (w : Fin L → ℝ) (x : Fin L → ℝ) :
    ringScaledLogEdgeWeightedAverage W w (fun z ↦ z^2) x =
      (W/(L:ℝ))*(∑ j : Fin L, w j*(Real.log (x (finRotate L j))-Real.log (x j))^2) := by
  unfold ringScaledLogEdgeWeightedAverage
  simp_rw [ringScaledLogMassEdge,mul_pow,Real.sq_sqrt hW,mul_left_comm (w _),← Finset.mul_sum]
  ring

theorem tendsto_integral_sq_ringWindowSpatialLogEnergy_sub_variance
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (φ : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) L (left n) (U n) : Measure (Fin L → ℝ))
      ∫ x, ((W/(L:ℝ))*(∑ j : Fin L, φ (quadraticRingSiteTime j)*
        (Real.log (x (finRotate L j))-Real.log (x j))^2)-
        nearOriginRingMicroscopicVariance*unitIntervalPathMean φ)^2 ∂P) atTop (𝓝 0) := by
  have hBound (x : ℝ) : |x^2| ≤ 1*(1+|x|^2) := by
    rw [abs_of_nonneg (sq_nonneg _),sq_abs,one_mul]
    linarith
  have h := tendsto_integral_sq_ringWindowSpatialLogEdge_sub_product
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left φ
    (continuous_id.fun_pow 2) 2 zero_le_one hBound
  have hMean : (∫ z, z^2 ∂(centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal :
      Measure ℝ)) = nearOriginRingMicroscopicVariance := by
    change (∫ z, z^2 ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) = _
    rw [integral_sq_gaussianReal_zero,Real.coe_toNNReal _ nearOriginRingMicroscopicVariance_pos.le]
  simp only [id_eq,hMean] at h
  refine h.congr fun n ↦ ?_
  simp_rw [ringScaledLogEdgeWeightedAverage_sq_eq_logQuadraticVariation (by positivity : (0:ℝ) ≤ ((m n+2:ℕ):ℝ))]

end NHBandPoisson
