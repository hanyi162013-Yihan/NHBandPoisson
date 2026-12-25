module

public import NHBandPoisson.CriticalRingWindowMesoscopicLogPathLimit
public import NHBandPoisson.CriticalRingWindowJointMesoscopicGridLaw
public import NHBandPoisson.MarkedPositiveDyadicIndependence

/-! The mesoscopic Brownian log path is independent of the entire
macroscopic mass profile in every joint weak subsequential limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

set_option maxHeartbeats 14500000 in
theorem tendsto_ringWindowMassMesoscopicLogPathProbability_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n) (b n))
      atTop (𝓝 (Q.prod criticalRingLocalBrownianLaw)) := by
  let B := criticalRingLocalBrownianLaw
  let P (n : ℕ) := ringWindowMassMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n) (b n)
  have hK : Tendsto k atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_of_lt_succ (b n).isLt) hBlock
  have hFirst : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 Q) :=
    hQ.congr fun n ↦ (ringWindowMassMesoscopicLogPathProbability_map_fst _ _ _ _).symm
  have hB : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 B) :=
    (tendsto_ringWindowMesoscopicLogPathProbability_near_origin
      m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate).congr
      fun n ↦ (ringWindowMassMesoscopicLogPathProbability_map_snd _ _ _ _).symm
  have hT := isTightMeasureSet_range_of_marginals_tendsto P hFirst hB
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) hT
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨R,_,φ,hφ,hR⟩ := hC.isSeqCompact (x := P ∘ ψ) (fun n ↦ subset_closure (mem_range_self _))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 R) at hR
  refine ⟨φ,?_⟩
  have hR₁ : R.map Prod.fst = Q := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hR) (hFirst.comp hθ)
  have hR₂ : R.map Prod.snd = B := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hR) (hB.comp hθ)
  have hZero : ∀ᵐ p ∂(R : Measure (Path × Path)), p.2 0 = 0 := by
    let A : Set Path := {f | f 0 = 0}
    have hA : MeasurableSet A := measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
    apply (ae_map_iff (f := Prod.snd) measurable_snd.aemeasurable hA).mp
    have h := congrArg ProbabilityMeasure.toMeasure hR₂
    change (R : Measure (Path × Path)).map Prod.snd = (B : Measure Path) at h
    rw [h]
    exact ae_criticalRingLocalBrownianLaw_at_zero
  suffices hEq : R = Q.prod B by rwa [← hEq]
  apply eq_prod_of_marked_positive_unitDyadicEuclideanEval R Q B hR₁ hR₂ hZero
  intro d
  let ι := Fin (2^d)
  let E := EuclideanSpace ℝ ι
  let t (i : ι) := unitDyadicGrid d i.succ
  let j (n : ℕ) (i : ι) := mesoscopicGridSite (b n) (hb n) (t i)
  let τ (n : ℕ) (i : ι) := mesoscopicGridTime (b n) (hb n) (j n i) (mesoscopicGridSite_le _ _ _)
  have ht (i : ι) : 0 < (t i:ℝ) := by
    unfold t
    rw [unitDyadicGrid_val]
    exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by positivity)
  have hτ (i : ι) : Tendsto (fun n ↦ τ n i) atTop (𝓝 (t i)) :=
    tendsto_mesoscopicGridTime b hb hBlock (t i)
  have hTime (i : ι) : Tendsto (fun n ↦ ((j n i).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 (t i:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hτ i)
  let F (n : ℕ) : Path × Path → Path × E := Prod.map id (ringPathEuclideanEval (τ n))
  let F₀ : Path × Path → Path × E := Prod.map id (ringPathEuclideanEval t)
  have hF (n : ℕ) : Continuous (F n) := continuous_fst.prodMk
    ((ringPathEuclideanEval (τ n)).continuous.comp continuous_snd)
  have hF₀ : Continuous F₀ := continuous_fst.prodMk ((ringPathEuclideanEval t).continuous.comp continuous_snd)
  have hRead := tendsto_probabilityMeasure_map_of_varying_readout hR
    (fun n ↦ F (θ n)) (fun n ↦ (hF (θ n)).measurable) F₀ hF₀ (by
      intro ξ hξ p p₀ hp
      have hp₁ := continuous_fst.continuousAt.tendsto.comp hp
      have hp₂ := continuous_snd.continuousAt.tendsto.comp hp
      have h : Tendsto (fun n i ↦ (p n).2 (τ (θ (ξ n)) i)) atTop (𝓝 (fun i ↦ p₀.2 (t i))) :=
        tendsto_pi_nhds.mpr fun i ↦ continuous_eval.continuousAt.tendsto.comp
          (hp₂.prodMk_nhds ((hτ i).comp (hθ.comp hξ)))
      exact hp₁.prodMk_nhds ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp h))
  have hVec := tendsto_ringWindowMassProfileLogMassChordVectorProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate j (fun n i ↦ mesoscopicGridSite_pos _ _ _)
    (fun n i ↦ mesoscopicGridSite_le _ _ _) (fun i ↦ (t i:ℝ)) ht hTime hQ
  have hS := (tendsto_ringWindowPhysicalScaledLogMassChordVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left
    (fun n ↦ (b n).val) hb hBlock hRate j (fun n i ↦ mesoscopicGridSite_pos _ _ _)
    (fun n i ↦ mesoscopicGridSite_le _ _ _) (fun i ↦ (t i:ℝ)) ht hTime).1
  let S := normalizedMesoscopicCovariance (fun i ↦ (t i:ℝ))
  let a (n : ℕ) (i : ι) := Real.sqrt (((j n i).val:ℝ)/((b n).val:ℝ))
  let a₀ (i : ι) := Real.sqrt (t i:ℝ)
  let D (n : ℕ) : Path × E → Path × E := Prod.map id (gaussianDiagonalMap (a n))
  let D₀ : Path × E → Path × E := Prod.map id (gaussianDiagonalMap a₀)
  have hD (n : ℕ) : Continuous (D n) :=
    continuous_fst.prodMk ((gaussianDiagonalMap (a n)).continuous.comp continuous_snd)
  have hD₀ : Continuous D₀ := continuous_fst.prodMk ((gaussianDiagonalMap a₀).continuous.comp continuous_snd)
  have hScaled := tendsto_probabilityMeasure_map_of_varying_readout hVec D
    (fun n ↦ (hD n).measurable) D₀ hD₀ (by
      intro ξ hξ p p₀ hp
      have hp₁ := continuous_fst.continuousAt.tendsto.comp hp
      have hp₂ := continuous_snd.continuousAt.tendsto.comp hp
      have h : Tendsto (fun n i ↦ a (ξ n) i*(p n).2 i) atTop (𝓝 (fun i ↦ a₀ i*p₀.2 i)) :=
        tendsto_pi_nhds.mpr fun i ↦
          ((Real.continuous_sqrt.continuousAt.tendsto.comp (hTime i)).comp hξ).mul
            ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hp₂)
      have hEq (n : ℕ) : (D (ξ n) (p n)).2 = WithLp.toLp 2 (fun i ↦ a (ξ n) i*(p n).2 i) := by
        ext i
        exact gaussianDiagonalMap_apply _ _ _
      have hEq₀ : (D₀ p₀).2 = WithLp.toLp 2 (fun i ↦ a₀ i*p₀.2 i) := by
        ext i
        exact gaussianDiagonalMap_apply _ _ _
      rw [show D₀ p₀ = (p₀.1,(D₀ p₀).2) from rfl,hEq₀]
      have h' := hp₁.prodMk_nhds ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp h)
      exact h'.congr fun n ↦ congrArg (fun x ↦ ((p n).1,x)) (hEq n).symm)
  have hDiag := gaussianDiagonalCovariance_normalizedMesoscopic (fun i ↦ (t i:ℝ)) ht
  have hSB : (mesoscopicBrownianCovariance (fun i ↦ (t i:ℝ))).PosSemidef :=
    hDiag ▸ gaussianDiagonalCovariance_posSemidef a₀ hS
  have hDmap : (Q.prod (centeredMultivariateGaussianProbability S)).map D₀ =
      Q.prod (B.map (ringPathEuclideanEval t)) := by
    change (Q.prod (centeredMultivariateGaussianProbability S)).map (Prod.map id (gaussianDiagonalMap a₀)) = _
    rw [← ProbabilityMeasure.map_prod_map Q (centeredMultivariateGaussianProbability S) measurable_id
      (gaussianDiagonalMap a₀).continuous.measurable,
      map_centeredMultivariateGaussianProbability_diagonal a₀ hS]
    change (Q.map id).prod (centeredMultivariateGaussianProbability
      (gaussianDiagonalCovariance (Real.sqrt ∘ fun i ↦ (t i:ℝ)) S)) = _
    rw [hDiag,show B.map (ringPathEuclideanEval t) = _ from criticalRingLocalBrownianLaw_map_euclideanEval t hSB]
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hScaled' := hScaled
  change Tendsto _ atTop (𝓝 ((Q.prod (centeredMultivariateGaussianProbability S)).map D₀)) at hScaled'
  rw [hDmap] at hScaled'
  have hRead' := (hScaled'.comp hθ).congr fun n ↦
    (ringWindowMassMesoscopicLogPathProbability_map_grid_eval_eq_rescale
      (show 0 < m (θ n)+2 by omega) (k (θ n)) (left (θ n)) (U (θ n)) (b (θ n)) (hb (θ n))
      (j (θ n)) (fun i ↦ mesoscopicGridSite_pos _ _ _) (fun i ↦ mesoscopicGridSite_le _ _ _)).symm
  exact tendsto_nhds_unique hRead hRead'

end NHBandPoisson
