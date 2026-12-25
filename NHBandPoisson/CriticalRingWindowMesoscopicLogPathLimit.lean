module

public import NHBandPoisson.CriticalRingMesoscopicPathGridLaw
public import NHBandPoisson.GroupedPowerCovarianceSupport
public import NHBandPoisson.UnitDyadicPathLaw

/-! In a growing near-origin ring arc, the entire rescaled log-mass
path converges weakly to Brownian motion of variance rate 3/2. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem probabilityMeasure_eq_of_positive_unitDyadicEuclideanEval
    {P Q : ProbabilityMeasure Path}
    (hP : ∀ᵐ f ∂(P : Measure Path), f 0 = 0) (hQ : ∀ᵐ f ∂(Q : Measure Path), f 0 = 0)
    (h : ∀ m : ℕ,
      let E := ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ)
      P.map E = Q.map E) : P = Q := by
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  let E := ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ)
  let J (x : EuclideanSpace ℝ (Fin (2^m))) (i : Fin (2^m+1)) : ℝ := Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j ↦ x j) i
  have hJ : Measurable J := Measurable.of_eval fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact (PiLp.continuous_apply 2 (fun _ : Fin (2^m) ↦ ℝ) j).measurable
  have hEq (f : Path) (hf : f 0 = 0) : unitDyadicPathEval m f = J (E f) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change f (unitDyadicGrid m 0) = 0
      have hZ : unitDyadicGrid m 0 = 0 := by
        apply Subtype.ext
        simp
      rwa [hZ]
    · rfl
  have hE := congrArg ProbabilityMeasure.toMeasure (h m)
  change (P : Measure Path).map E = (Q : Measure Path).map E at hE
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure Path).map (unitDyadicPathEval m) = (Q : Measure Path).map (unitDyadicPathEval m)
  rw [Measure.map_congr (hP.mono hEq),Measure.map_congr (hQ.mono hEq)]
  change (P : Measure Path).map (J ∘ E) = (Q : Measure Path).map (J ∘ E)
  rw [← Measure.map_map hJ E.continuous.measurable,← Measure.map_map hJ E.continuous.measurable,hE]

theorem ae_ringWindowMesoscopicLogPathProbability_at_zero {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) :
    ∀ᵐ f ∂(ringWindowMesoscopicLogPathProbability (W := W) k left U b : Measure Path), f 0 = 0 := by
  let S : Set Path := {f | f 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const (0:unitInterval)).measurable measurable_const
  let F := criticalRingMassZoomPath (quadraticRingSiteTime b)
  have hF : Measurable F := (continuous_criticalRingMassZoomPath _).measurable
  change ∀ᵐ f ∂(ringWindowLogMassProbability (W := W) k left U : Measure Path).map F, f ∈ S
  exact (ae_map_iff hF.aemeasurable hS).mpr (ae_of_all _ (criticalRingMassZoomPath_zero _))

set_option maxHeartbeats 12500000 in
theorem tendsto_ringWindowMesoscopicLogPathProbability_near_origin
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
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ringWindowMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n) (b n))
      atTop (𝓝 criticalRingLocalBrownianLaw) := by
  let P (n : ℕ) := ringWindowMesoscopicLogPathProbability (W := m n+2) (k n) (left n) (U n) (b n)
  have hT := isTightMeasureSet_ringWindowMesoscopicLogPathProbability_near_origin
    m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount left b hb
  have hSet : {((μ : ProbabilityMeasure Path) : Measure Path) | μ ∈ range P} =
      range (fun n ↦ (P n : Measure Path)) := by
    ext V
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) (hSet.symm ▸ hT)
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨Q,_,φ,hφ,hQ⟩ := hC.isSeqCompact (x := P ∘ ψ)
    (fun n ↦ subset_closure (mem_range_self (ψ n)))
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  change Tendsto (fun n ↦ P (θ n)) atTop (𝓝 Q) at hQ
  refine ⟨φ,?_⟩
  have hZ : ∀ᵐ f ∂(Q : Measure Path), f 0 = 0 :=
    ae_mem_closed_of_tendsto_probabilityMeasure
      (isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const) hQ
      (fun n ↦ ae_ringWindowMesoscopicLogPathProbability_at_zero _ _ _ _)
  suffices hEq : Q = criticalRingLocalBrownianLaw by rwa [← hEq]
  apply probabilityMeasure_eq_of_positive_unitDyadicEuclideanEval hZ ae_criticalRingLocalBrownianLaw_at_zero
  intro d
  let t (i : Fin (2^d)) := unitDyadicGrid d i.succ
  let j (n : ℕ) (i : Fin (2^d)) := mesoscopicGridSite (b n) (hb n) (t i)
  let τ (n : ℕ) (i : Fin (2^d)) := mesoscopicGridTime (b n) (hb n) (j n i) (mesoscopicGridSite_le _ _ _)
  have ht (i : Fin (2^d)) : 0 < (t i:ℝ) := by
    unfold t
    rw [unitDyadicGrid_val]
    exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (by positivity)
  have hτ (i : Fin (2^d)) : Tendsto (fun n ↦ τ n i) atTop (𝓝 (t i)) :=
    tendsto_mesoscopicGridTime b hb hBlock (t i)
  have hTime (i : Fin (2^d)) : Tendsto (fun n ↦ ((j n i).val:ℝ)/((b n).val:ℝ)) atTop (𝓝 (t i:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hτ i)
  obtain ⟨hS,hJ⟩ := tendsto_ringWindowPhysicalMesoscopicLogMassVector_near_origin
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left (fun _ ↦ 0)
    (fun n ↦ (b n).val) hb hBlock hRate j (fun n i ↦ mesoscopicGridSite_pos _ _ _)
    (fun n i ↦ mesoscopicGridSite_le _ _ _) (fun i ↦ (t i:ℝ)) ht hTime
  have hRead := tendsto_probabilityMeasure_map_euclideanEval_of_tendsto hQ
    (fun n ↦ τ (θ n)) t (fun i ↦ (hτ i).comp hθ)
  have hPhys := (hJ.comp hθ).congr' ((hθ.eventually hCount).mono fun n hn ↦
    (ringWindowMesoscopicLogPathProbability_map_grid_eval (m (θ n)) (k (θ n)) (hk (θ n)) (left (θ n))
      (hU (θ n)) (fun z hz ↦ (hSub (θ n) z hz).trans (hr' (θ n))) hn (b (θ n)) (hb (θ n))
      (j (θ n)) (fun i ↦ mesoscopicGridSite_le _ _ _)).symm)
  change Q.map (ringPathEuclideanEval t) = criticalRingLocalBrownianLaw.map (ringPathEuclideanEval t)
  rw [criticalRingLocalBrownianLaw_map_euclideanEval t hS]
  exact tendsto_nhds_unique hRead hPhys

end NHBandPoisson
