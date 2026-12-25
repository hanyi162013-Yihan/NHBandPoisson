module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw
public import NHBandPoisson.RingWindowMarkTotalVariation

/-! Under the normalized expected eigenpair counts, the adjacent
physical log-mass ratio converges to a Gaussian uniformly in the
choice of ring edge and orientation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem ringWindowPhysicalBlockMassProbability_map_scaledLogEdge_eq_base
    (W L : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (j : Fin L) :
    (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassEdge (W:ℝ) j) =
      (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassEdge (W:ℝ) 0) := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let T := cyclicBlockMassShift j
  let G := ringScaledLogMassEdge (W:ℝ) (0:Fin L)
  let F := ringScaledLogMassEdge (W:ℝ) j
  have hEq : G ∘ T = F := by
    funext x
    unfold F G T ringScaledLogMassEdge cyclicBlockMassShift
    simp only [Function.comp_apply,finRotate_apply,zero_add]
    rw [add_comm (1:Fin L) j]
  have hP := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_shift j left hU (W := W))
  have hMap : (P : Measure (Fin L → ℝ)).map T = P := hP
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure (Fin L → ℝ)).map F = (P : Measure (Fin L → ℝ)).map G
  rw [← hEq,← Measure.map_map (measurable_ringScaledLogMassEdge _ _) (measurable_cyclicBlockMassShift j),hMap]

theorem eventually_uniform_tvDist_ringWindowPhysicalScaledLogEdge_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (left : Bool) (j : Fin (k n+1)),
      tvDist (((ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n)).map
        (ringScaledLogMassEdge ((m n+2:ℕ):ℝ) j)) : Measure ℝ)
        (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) < ε := by
  have h := eventually_uniform_tvDist_rightPointwiseScaledLogEdge_near_origin
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius (half_pos hε)
  filter_upwards [h,hCount] with n hn hPos left j
  let W := m n+2
  let L := k n+1
  let F := scaledPhysicalBlockMass (W := W) (L := L)
  let G := ringScaledLogMassEdge (W:ℝ) (0:Fin L)
  let Q : ProbabilityMeasure ℝ := ⟨gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal,inferInstance⟩
  have hF : Measurable F := measurable_scaledPhysicalBlockMass W L
  have hG : Measurable G := measurable_ringScaledLogMassEdge _ _
  rw [ringWindowPhysicalBlockMassProbability_map_scaledLogEdge_eq_base W L left (hU n) j]
  change tvDist ((ringWindowMarkProbability 0 left (U n) F).map G : Measure ℝ) (Q : Measure ℝ) < ε
  rw [ringWindowMarkProbability_map _ _ _ hF hG]
  exact (tvDist_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n)
    (G 0) left (hU n) hPos (hSub n) (hG.comp hF) Q (div_nonneg hε.le (by norm_num))
    (fun z hz ↦ (hn z hz).le)).trans_lt (half_lt_self hε)

theorem tendsto_tvDist_ringWindowPhysicalScaledLogEdge_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦
      tvDist (((ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
        (ringScaledLogMassEdge ((m n+2:ℕ):ℝ) (j n))) : Measure ℝ)
        (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_tvDist_ringWindowPhysicalScaledLogEdge_near_origin
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg]
  exact hn (left n) (j n)

end NHBandPoisson
