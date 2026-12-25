module

public import NHBandPoisson.RingProfileSpatialMesoscopicMassLaw
public import NHBandPoisson.CriticalRingWindowMicroscopicMassTangent
public import NHBandPoisson.CriticalRingWindowMassIncrements

/-! The spatial empirical law of physical mass chords is close in
probability to the Gaussian mixture formed from the same sampled profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × ℝ

set_option maxHeartbeats 10800000 in
theorem tendsto_measureReal_ringProfileSpatialMesoscopicMassLaw_dist_of_profileLimit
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
      atTop (𝓝 Q))     {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < levyProkhorovDist
        (ringProfileSpatialMesoscopicMassLaw (k n) ((m n+2:ℕ):ℝ) (b n) f : Measure Y)
        (spatialMesoscopicGaussianMassLaw f : Measure Y)}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let η (n : ℕ) := Real.sqrt (((b n).val:ℝ)/W n)
  let F (n : ℕ) := ringProfileSpatialMesoscopicMassLaw (k n) (W n) (b n)
  let G (n : ℕ) := ringProfileSpatialMesoscopicLogLaw (k n) (W n) (b n)
  let V (n : ℕ) (f : Path) (i : Fin (k n+1)) := f (quadraticRingSiteTime i)
  let D (n : ℕ) (a : ℝ) := {f | a < levyProkhorovDist
    (G n f : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y)}
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      hRate
    simpa only [Real.sqrt_zero,Function.comp_def,η] using h
  have hLog {a : ℝ} (ha : 0 < a) : Tendsto (fun n ↦ (P n).real (D n a)) atTop (𝓝 0) := by
    have h := tendsto_measureReal_ringSpatialLogChordEmpiricalLaw_dist
      m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount left b hb hBlock hRate ha
    refine h.congr' ?_
    filter_upwards [hCount] with n hn
    have hE := congrArg ProbabilityMeasure.toMeasure (ringWindowScaledMassProbability_map_siteEval_eq_physical
      (m n) (k n) (hk n) (left n) (hU n) (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn)
    let E := {x : Fin (k n+1) → ℝ | a < levyProkhorovDist
      (ringSpatialLogChordEmpiricalLaw (k n) (W n) (b n) x : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y)}
    have hM : Measurable (V n) := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime i)
    change (P n).map (V n) = _ at hE
    change ((ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n) :
      Measure (Fin (k n+1) → ℝ))).real E = (P n).real ((V n) ⁻¹' E)
    rw [← hE,map_measureReal_apply hM (measurableSet_ringSpatialLogChordEmpiricalLaw_dist_gt _ _ _ _)]
  have hPos (n : ℕ) : ∀ᵐ f ∂P n, ∀ j : Fin (k n+1), 0 < f (quadraticRingSiteTime j) :=
    ae_all_iff.mpr fun j ↦ ae_ringWindowScaledMassProbability_eval_pos _ _ _ _
  have hComp : IsCompact (closure (range μ)) := hQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hQ.isCompact_insert_range.isClosed)
  have hT := isTightMeasureSet_of_isCompact_closure hComp
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun _ ↦ hc.trans_le measureReal_nonneg
  · intro c hc
    obtain ⟨K,hK,hRest⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
      (ENNReal.ofReal (c/4)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨δ,hδ,O,hO,hClose⟩ := exists_uniform_spatialMesoscopicMassTransform_lt_on_compact hK hε
    filter_upwards [hη.eventually hO,(hLog (half_pos hδ)).eventually_le_const (show 0 < c/4 by positivity)]
      with n hEta hSmall
    have hKRest : (P n).real Kᶜ ≤ c/4 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRest _ ⟨μ n,mem_range_self n,rfl⟩)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hSub : {f | ε < levyProkhorovDist (F n f : Measure Y)
        (spatialMesoscopicGaussianMassLaw f : Measure Y)} ≤ᵐ[P n] Kᶜ ∪ D n (δ/2) := by
      filter_upwards [hPos n] with f hF
      intro hf
      by_contra hOut
      have hk' : f ∈ K := by
        by_contra h
        exact hOut (Or.inl h)
      have hg : levyProkhorovDist (G n f : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y) < δ := by
        have hn : ¬ δ/2 < levyProkhorovDist (G n f : Measure Y) (spatialMesoscopicGaussianLaw : Measure Y) :=
          fun h ↦ hOut (Or.inr h)
        exact (le_of_not_gt hn).trans_lt (half_lt_self hδ)
      have he := hClose f hk' (η n) hEta (G n f) hg
      have he' : F n f = spatialMesoscopicMassTransform f (η n) (G n f) :=
        ringProfileSpatialMesoscopicMassLaw_eq_transform (hW n) (k n) (b n) (hb n) f hF
      change ε < levyProkhorovDist (F n f : Measure Y) (spatialMesoscopicGaussianMassLaw f : Measure Y) at hf
      rw [he'] at hf
      exact (not_lt_of_ge he.le) hf
    have hBound := ENNReal.toReal_mono (measure_ne_top (P n) _) (measure_mono_ae hSub)
    change (P n).real {f | ε < levyProkhorovDist (F n f : Measure Y)
      (spatialMesoscopicGaussianMassLaw f : Measure Y)} ≤ (P n).real (Kᶜ ∪ D n (δ/2)) at hBound
    exact (hBound.trans ((measureReal_union_le _ _).trans (add_le_add hKRest hSmall))).trans_lt
      (by linarith only [hc])

set_option maxHeartbeats 11000000 in
theorem tendsto_measureReal_ringProfileSpatialMesoscopicMassLaw_dist_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      P.real {f | ε < levyProkhorovDist
        (ringProfileSpatialMesoscopicMassLaw (k n) ((m n+2:ℕ):ℝ) (b n) f : Measure Y)
        (spatialMesoscopicGaussianMassLaw f : Measure Y)}) atTop (𝓝 0) := by
  have hK : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_of_lt_succ (b n).isLt) hBlock
  have hLower : ∀ᶠ n in atTop, ρ/2 ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) :=
    (hRatio.eventually (Ioi_mem_nhds (by linarith only [hρ] : ρ/2 < ρ))).mono fun _ h ↦ h.le
  have hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ρ+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h ↦ h.le
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨_,_,hCompact⟩ := exists_comparison_ringWindowScaledMassProbability_subsequences
    (m ∘ ψ) (k ∘ ψ) (fun n ↦ hk (ψ n)) (hK.comp hψ) (hWidth.comp hψ) hρ.le (hRatio.comp hψ)
    (r ∘ ψ) (fun n ↦ hr (ψ n)) (fun n ↦ hr' (ψ n)) (hRadius.comp hψ)
    (U ∘ ψ) (fun n ↦ hU (ψ n)) (fun n ↦ hSub (ψ n)) (hψ.eventually hCount)
  obtain ⟨φ,hφ,Q,hQ,_,_,_⟩ := hCompact left id strictMono_id
  let θ := ψ ∘ φ
  have hθ : Tendsto θ atTop atTop := hψ.comp hφ.tendsto_atTop
  refine ⟨φ,?_⟩
  exact tendsto_measureReal_ringProfileSpatialMesoscopicMassLaw_dist_of_profileLimit
    (m ∘ θ) (k ∘ θ) (fun n ↦ hk (θ n)) (hWidth.comp hθ)
    (half_pos hρ) (add_pos hρ zero_lt_one) (hθ.eventually hLower) (hθ.eventually hUpper)
    (r ∘ θ) (fun n ↦ hr (θ n)) (fun n ↦ hr' (θ n)) (hRadius.comp hθ)
    (U ∘ θ) (fun n ↦ hU (θ n)) (fun n ↦ hSub (θ n)) (hθ.eventually hCount)
    (fun _ ↦ left) (fun n ↦ b (θ n)) (fun n ↦ hb (θ n)) (hBlock.comp hθ) (hRate.comp hθ) hQ hε


end NHBandPoisson
