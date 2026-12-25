module

public import NHBandPoisson.CriticalRingProfileMassIncrementEnergy
public import NHBandPoisson.ObservationDeviationFromConstant
public import NHBandPoisson.CriticalRingExpectedFourierSpectrum

/-! Normalizing the microscopic mass energy by the finite squared
mass mean removes the dependence on the limiting mass profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringProfileNormalizedIncrementEnergy (k : ℕ) (W : ℝ) (f : Path) : ℝ :=
  ringProfileSpatialMassIncrementEnergy k W 1 f/ringPathSiteMean (k+1) (f^2)

theorem measurable_ringProfileNormalizedIncrementEnergy (k : ℕ) (W : ℝ) :
    Measurable (ringProfileNormalizedIncrementEnergy k W) := by
  have h : Continuous (fun f : Path ↦ ringPathSiteMean (k+1) (f^2)) :=
    (ringPathSiteMean (k+1)).continuous.comp (continuous_id.pow 2)
  exact (continuous_ringProfileSpatialMassIncrementEnergy k W 1).measurable.div h.measurable

theorem one_le_ringPathSiteMean_sq_of_mean_one {L : ℕ} [NeZero L] (f : Path)
    (h : ringPathSiteMean L f = 1) : 1 ≤ ringPathSiteMean L (f^2) := by
  have hN : 0 ≤ ∑ j : Fin L, ‖ringGridMassFourierCoordinate L (j.val:ℤ) f‖^2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_ringGridMassFourierCoordinate f h] at hN
  exact sub_nonneg.mp hN

theorem tendsto_measureReal_ringGridMeanSq_sub_pathMeanSq
    (P : ℕ → ProbabilityMeasure Path) {Q : ProbabilityMeasure Path} (hQ : Tendsto P atTop (𝓝 Q))
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (hLen : Tendsto L atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n : Measure Path).real
      {f | ε < |ringPathSiteMean (L n) (f^2)-unitIntervalPathMean (f^2)|}) atTop (𝓝 0) := by
  let F (n : ℕ) (f : Path) := ringPathSiteMean (L n) (f^2)-unitIntervalPathMean (f^2)
  have hSq : Continuous (fun f : Path ↦ f^2) := continuous_id.pow 2
  have hF (n : ℕ) : Continuous (F n) :=
    ((ringPathSiteMean (L n)).continuous.comp hSq).sub (unitIntervalPathMean.continuous.comp hSq)
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) {f : ℕ → Path} {g : Path}
      (hf : Tendsto f atTop (𝓝 g)) : Tendsto (fun n ↦ F (ψ n) (f n)) atTop (𝓝 (0:ℝ)) := by
    have h2 := (hSq.tendsto _).comp hf
    have h1 := tendsto_ringPathSiteMean_of_tendsto (L ∘ ψ) (fun n ↦ hL (ψ n)) (hLen.comp hψ) h2
    have h := h1.sub ((unitIntervalPathMean.continuous.tendsto _).comp h2)
    rwa [sub_self] at h
  have h := tendsto_probabilityMeasure_map_of_varying_readout hQ F (fun n ↦ (hF n).measurable)
    (fun _ ↦ (0:ℝ)) continuous_const hSeq
  have ht := tendsto_measureReal_abs_sub_gt_of_map_const P F (fun n ↦ (hF n).measurable) Q 0 h hε
  simpa only [F,sub_zero] using ht

set_option maxHeartbeats 10500000 in
theorem tendsto_measureReal_ringProfileNormalizedIncrementEnergy_of_profileLimit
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
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileNormalizedIncrementEnergy (k n) ((m n+2:ℕ):ℝ) f-
        nearOriginRingMicroscopicVariance|}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let σ := nearOriginRingMicroscopicVariance
  let A₁ (n : ℕ) := ringProfileSpatialMassIncrementEnergy (k n) ((m n+2:ℕ):ℝ) 1
  let A₂ (n : ℕ) := ringProfileMassWeightedLogEnergy (k n) ((m n+2:ℕ):ℝ) 1
  let C (f : Path) := σ*unitIntervalPathMean (f^2)
  let D (n : ℕ) (f : Path) := ringPathSiteMean (k n+1) (f^2)
  have hσ : 0 < σ := nearOriginRingMicroscopicVariance_pos
  have h₁ (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ (P n).real {f | b < |A₁ n f-A₂ n f|}) atTop (𝓝 0) :=
    tendsto_measureReal_profileMassIncrementEnergy_sub_weightedLog
      m k hk hK hWidth hA hUpper r hr hr' hRadius U hU hSub hCount left 1 hb
  have h₂ (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ (P n).real {f | b < |A₂ n f-C f|}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_profileWeightedLogEnergy_sub_limit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ 1 hb
    simpa only [ringProfileMassEnergyLimit,ringProfileMassSquaredWeight,one_mul,A₂,C,σ] using h
  have h₁₂ (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ (P n).real {f | b < |A₁ n f-C f|}) atTop (𝓝 0) :=
    tendsto_measureReal_abs_sub_gt_of_trans P A₁ A₂ (fun _ ↦ C) h₁ h₂ hb
  have h₃ (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n ↦ (P n).real {f | b < |C f-σ*D n f|}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_ringGridMeanSq_sub_pathMeanSq μ hQ (fun n ↦ k n+1)
      (fun _ ↦ Nat.succ_pos _) (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK) (div_pos hb hσ)
    refine h.congr fun n ↦ congrArg (P n).real ?_
    ext f
    change b/σ < |D n f-unitIntervalPathMean (f^2)| ↔ b < |σ*unitIntervalPathMean (f^2)-σ*D n f|
    rw [← mul_sub,abs_mul,abs_of_pos hσ,abs_sub_comm (unitIntervalPathMean (f^2)),div_lt_iff₀ hσ,mul_comm]
  have h := tendsto_measureReal_abs_sub_gt_of_trans P A₁ (fun _ ↦ C) (fun n f ↦ σ*D n f) h₁₂ h₃ hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
  have hAE : ∀ᵐ f ∂P n, 1 ≤ D n f := by
    filter_upwards [ae_ringWindowScaledMassProbability_gridMean_eq_one (W := m n+2) (k n) (left n) (U n)]
      with f hf
    exact one_le_ringPathSiteMean_sq_of_mean_one f hf
  have hSub : {f | ε < |ringProfileNormalizedIncrementEnergy (k n) ((m n+2:ℕ):ℝ) f-σ|} ≤ᵐ[P n]
      {f | ε < |A₁ n f-σ*D n f|} := by
    filter_upwards [hAE] with f hd hf
    have hD : 0 < D n f := zero_lt_one.trans_le hd
    have hEq : A₁ n f/D n f-σ = (A₁ n f-σ*D n f)/D n f := by field_simp [hD.ne']
    change ε < |A₁ n f/D n f-σ| at hf
    rw [hEq,abs_div,abs_of_pos hD] at hf
    exact hf.trans_le (div_le_self (abs_nonneg _) hd)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)

set_option maxHeartbeats 10000000 in
theorem tendsto_measureReal_ringProfileNormalizedIncrementEnergy_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      P.real {f | ε < |ringProfileNormalizedIncrementEnergy (k n) ((m n+2:ℕ):ℝ) f-
        nearOriginRingMicroscopicVariance|}) atTop (𝓝 0) := by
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
  exact tendsto_measureReal_ringProfileNormalizedIncrementEnergy_of_profileLimit
    (m ∘ θ) (k ∘ θ) (fun n ↦ hk (θ n)) (hK.comp hθ) (hWidth.comp hθ)
    (half_pos hρ) (add_pos hρ zero_lt_one) (hθ.eventually hLower) (hθ.eventually hUpper)
    (r ∘ θ) (fun n ↦ hr (θ n)) (fun n ↦ hr' (θ n)) (hRadius.comp hθ)
    (U ∘ θ) (fun n ↦ hU (θ n)) (fun n ↦ hSub (θ n)) (hθ.eventually hCount)
    (fun _ ↦ left) hQ hε

def ringPhysicalNormalizedIncrementEnergy {L : ℕ} (W : ℝ) (x : Fin L → ℝ) : ℝ :=
  W*(∑ j, (x (finRotate L j)-x j)^2)/(∑ j, (x j)^2)

theorem measurable_ringPhysicalNormalizedIncrementEnergy (L : ℕ) (W : ℝ) :
    Measurable (ringPhysicalNormalizedIncrementEnergy (L := L) W) := by
  unfold ringPhysicalNormalizedIncrementEnergy
  fun_prop

theorem ringProfileNormalizedIncrementEnergy_eq_physical (k : ℕ) {W : ℝ} (hW : 0 ≤ W) (f : Path) :
    ringProfileNormalizedIncrementEnergy k W f =
      ringPhysicalNormalizedIncrementEnergy W (fun j : Fin (k+1) ↦ f (quadraticRingSiteTime j)) := by
  rw [ringProfileNormalizedIncrementEnergy,ringProfileSpatialMassIncrementEnergy_eq_sum k hW,
    ringPathSiteMean_apply]
  simp only [ContinuousMap.one_apply,ContinuousMap.pow_apply,one_mul,ringPhysicalNormalizedIncrementEnergy]
  have hL : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  by_cases hS : (∑ j : Fin (k+1), (f (quadraticRingSiteTime j))^2) = 0
  · simp [hS]
  · field_simp [hL,hS]

set_option maxHeartbeats 10000000 in
theorem tendsto_measureReal_ringWindowPhysicalNormalizedIncrementEnergy_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      P.real {x | ε < |ringPhysicalNormalizedIncrementEnergy ((m n+2:ℕ):ℝ) x-
        nearOriginRingMicroscopicVariance|}) atTop (𝓝 0) := by
  have h := tendsto_measureReal_ringProfileNormalizedIncrementEnergy_of_critical_ratio
    m k hk hK hWidth hρ hRatio r hr hr' hRadius U hU hSub hCount left hε
  refine h.congr' ?_
  filter_upwards [hCount] with n hn
  let W : ℝ := (m n+2:ℕ)
  let G (f : Path) (j : Fin (k n+1)) := f (quadraticRingSiteTime j)
  let V : Set (Fin (k n+1) → ℝ) :=
    {x | ε < |ringPhysicalNormalizedIncrementEnergy W x-nearOriginRingMicroscopicVariance|}
  let Q := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  let P := ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n)
  have hG : Measurable G := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
  have hV : MeasurableSet V := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_ringPhysicalNormalizedIncrementEnergy _ W).sub measurable_const))
  have hBulk (z : ℂ) (hz : z ∈ U n) := (hSub n z hz).trans (hr' n)
  have hMap : (Q : Measure Path).map G = (P : Measure (Fin (k n+1) → ℝ)) := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) left (hU n) hBulk hn)
    simpa only [ProbabilityMeasure.toMeasure_map] using h
  have hW : 0 ≤ W := Nat.cast_nonneg _
  change (Q : Measure Path).real
    {f | ε < |ringProfileNormalizedIncrementEnergy (k n) W f-nearOriginRingMicroscopicVariance|} =
    (P : Measure (Fin (k n+1) → ℝ)).real V
  rw [← hMap,map_measureReal_apply hG hV]
  congr 1
  ext f
  change (ε < |ringProfileNormalizedIncrementEnergy (k n) W f-nearOriginRingMicroscopicVariance|) ↔
    ε < |ringPhysicalNormalizedIncrementEnergy W (G f)-nearOriginRingMicroscopicVariance|
  rw [ringProfileNormalizedIncrementEnergy_eq_physical (k n) hW]

end NHBandPoisson
