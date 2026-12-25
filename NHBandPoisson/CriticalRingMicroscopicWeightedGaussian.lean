module

public import NHBandPoisson.RingMicroscopicWeightedReadout
public import NHBandPoisson.FiniteAverageSecondMoment

/-! Bounded deterministic spatial weights preserve the empirical
Gaussian limit of the microscopic log edges. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_integral_sq_ringWindowWeightedLogEdge_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (g : BoundedContinuousFunction ℝ ℝ)
    (w : ∀ n, Fin (k n+1) → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ n j, |w n j| ≤ D) :
    let γ := centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal
    let a := ∫ z, g z ∂(γ : Measure ℝ)
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) L (left n) (U n) : Measure (Fin L → ℝ))
      ∫ x, (ringScaledLogEdgeWeightedAverage W (w n) g x-a*(((L:ℝ)⁻¹)*(∑ j, w n j)))^2 ∂P)
      atTop (𝓝 0) := by
  intro γ a
  let f (z : ℝ) := g z-a
  let B := 2*‖g‖
  have hg (z : ℝ) : |g z| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm z
  have ha : |a| ≤ ‖g‖ := abs_integral_le_bound_of_forall_abs_le (γ : Measure ℝ) hg
  have hB : 0 ≤ B := by unfold B; positivity
  have hFB (z : ℝ) : |f z| ≤ B :=
    (abs_sub _ _).trans ((add_le_add (hg z) ha).trans_eq (by dsimp [B]; ring))
  have hf : Measurable f := g.continuous.measurable.sub_const _
  have hC := (tendsto_abs_pairAverage_ringWindowMicroscopicCenteredLogEdges m k hk hK hWidth
    hA₀ hLower hUpper r hr hRadius U hU hSub hCount left g).const_mul (D^2)
  rw [mul_zero] at hC
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hC
  let W := m n+2
  let L := k n+1
  let P := (ringWindowPhysicalBlockMassProbability W L (left n) (U n) : Measure (Fin L → ℝ))
  let F (j : Fin L) (x : Fin L → ℝ) := f (ringScaledLogMassEdge (W:ℝ) j x)
  have hF (j : Fin L) : Measurable (F j) := hf.comp (measurable_ringScaledLogMassEdge _ _)
  have hCov (i j : Fin L) :
      (∫ x, F i x*F (i+j) x ∂P) = ∫ x, F 0 x*F j x ∂P :=
    integral_ringWindowLogEdgePair_shift W L (left n) (hU n) hf i j
  have hEq (x : Fin L → ℝ) :
      ringScaledLogEdgeWeightedAverage (W:ℝ) (w n) g x-a*(((L:ℝ)⁻¹)*(∑ j, w n j)) =
      ((L:ℝ)⁻¹)*(∑ j, w n j*F j x) := by
    rw [← ringScaledLogEdgeWeightedAverage_const (W:ℝ) (w n) a x,ringScaledLogEdgeWeightedAverage_sub]
    rfl
  change (∫ x, (ringScaledLogEdgeWeightedAverage (W:ℝ) (w n) g x-a*(((L:ℝ)⁻¹)*(∑ j, w n j)))^2 ∂P) ≤
    D^2*(((L:ℝ)⁻¹)*(∑ j : Fin L, |∫ x, F 0 x*F j x ∂P|))
  simp_rw [hEq]
  have h := integral_weightedCyclicAverage_sq_le_abs_pairAverage P F hF hB (fun _ _ ↦ hFB _)
    hCov (w n) hD (hw n)
  rwa [mul_assoc] at h

end NHBandPoisson
