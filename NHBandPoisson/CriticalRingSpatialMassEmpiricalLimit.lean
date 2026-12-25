module

public import NHBandPoisson.RingProfileSpatialMassEmpiricalLaw
public import NHBandPoisson.SpatialProbabilityMeasureSecondMomentCompactness
public import NHBandPoisson.CompactProbabilityMeasureTestComparison

/-! The spatial empirical measure of the actual microscopic mass
increments converges in probability to its profile-dependent Gaussian
mixture in the Lévy–Prokhorov metric. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × ℝ

set_option maxHeartbeats 13500000 in
theorem tendsto_measureReal_ringProfileSpatialMassEmpiricalLaw_dist_of_profileLimit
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
      P.real {f | ε < levyProkhorovDist
        (ringProfileSpatialMassIncrementEmpiricalLaw (k n) ((m n+2:ℕ):ℝ) f : Measure Y)
        (ringProfileSpatialGaussianMassLaw f : Measure Y)}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let F (n : ℕ) := ringProfileSpatialMassIncrementEmpiricalLaw (k n) (W n)
  let G := ringProfileSpatialGaussianMassLaw
  let E (n : ℕ) := ringProfileSpatialMassIncrementEnergy (k n) (W n) (1:Path)
  let R (n : ℕ) := (μ n).map (E n)
  have hE (n : ℕ) : Continuous (E n) := continuous_ringProfileSpatialMassIncrementEnergy _ _ _
  have hD : Tendsto R atTop (𝓝 (Q.map (ringProfileMassEnergyLimit (1:Path)))) := by
    have hJoint := tendsto_ringWindowProfileMassIncrementEnergyJointLaw_of_profileLimit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ (1:Path)
    have h := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hJoint
    have hMap (N : ProbabilityMeasure Path) (V : Path → ℝ) (hV : Measurable V) :
        (N.map (fun f ↦ (f,V f))).map Prod.snd = N.map V := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((N : Measure Path).map (fun f ↦ (f,V f))).map Prod.snd = (N : Measure Path).map V
      have h' : Measurable (fun f : Path ↦ (f,V f)) := measurable_id.prodMk hV
      rw [Measure.map_map measurable_snd h']
      rfl
    rw [hMap Q _ (continuous_ringProfileMassEnergyLimit 1).measurable] at h
    exact h.congr fun n ↦ hMap (μ n) (E n) (hE n).measurable
  have hComp : IsCompact (closure (range μ)) := hQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hQ.isCompact_insert_range.isClosed)
  have hCompR : IsCompact (closure (range R)) := hD.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hD.isCompact_insert_range.isClosed)
  have hT := isTightMeasureSet_of_isCompact_closure hComp
  have hT' := isTightMeasureSet_of_isCompact_closure hCompR
  have hTightG (η : ℝ) (hη : 0 < η) :
      ∃ K : Set (ProbabilityMeasure Y), IsCompact K ∧ ∀ᶠ n in atTop, (P n).real {f | G f ∉ K} ≤ η := by
    obtain ⟨K,hK',hRest⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    refine ⟨G '' K,hK'.image continuous_ringProfileSpatialGaussianMassLaw,Eventually.of_forall fun n ↦ ?_⟩
    have hSub : {f | G f ∉ G '' K} ⊆ Kᶜ := fun f hf hkf ↦ hf ⟨f,hkf,rfl⟩
    exact (measureReal_mono hSub).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRest _ ⟨μ n,mem_range_self n,rfl⟩)).trans_eq
        (ENNReal.toReal_ofReal hη.le))
  have hTightF (η : ℝ) (hη : 0 < η) :
      ∃ K : Set (ProbabilityMeasure Y), IsCompact K ∧ ∀ᶠ n in atTop, (P n).real {f | F n f ∉ K} ≤ η := by
    obtain ⟨K,hK',hRest⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT'
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    obtain ⟨C,hC⟩ := hK'.bddAbove
    let M := max C 0
    let D := spatialProbabilityMeasureSecondMomentBall (X := unitInterval) M
    have hM : 0 ≤ M := le_max_right _ _
    refine ⟨closure D,isCompact_closure_spatialProbabilityMeasureSecondMomentBall hM,
      Eventually.of_forall fun n ↦ ?_⟩
    have hSub : {f | F n f ∉ closure D} ⊆ (E n) ⁻¹' Kᶜ := by
      intro f hf hfK
      apply hf
      apply subset_closure
      refine ⟨integrable_sq_ringProfileSpatialMassIncrementEmpiricalLaw _ _ f,?_⟩
      rw [integral_sq_ringProfileSpatialMassIncrementEmpiricalLaw]
      exact (hC hfK).trans (le_max_left _ _)
    have hMass : (P n).real ((E n) ⁻¹' Kᶜ) ≤ η := by
      rw [← map_measureReal_apply (hE n).measurable hK'.measurableSet.compl]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRest _ ⟨R n,mem_range_self n,rfl⟩)).trans_eq
        (ENNReal.toReal_ofReal hη.le)
    exact (measureReal_mono hSub).trans hMass
  refine tendsto_measureReal_levyProkhorovDist_gt_of_tight_test_differences P F (fun _ ↦ G)
    hTightF hTightG ?_ hε
  intro H K hH a ha
  have hB (p : Y) : |H p| ≤ ‖H‖ := by simpa only [Real.norm_eq_abs] using H.norm_coe_le_norm p
  have h := tendsto_measureReal_profileSpatialMassIncrementTest_sub_gaussian
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ hH hB ha
  refine h.congr fun n ↦ congrArg (P n).real ?_
  ext f
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq]
  rw [show (∫ p, H p ∂(F n f : Measure Y)) = _ from integral_ringProfileSpatialMassIncrementEmpiricalLaw _ _ _ _,
    show (∫ p, H p ∂(G f : Measure Y)) = _ from integral_ringProfileSpatialGaussianMassLaw f H.continuous hB]

set_option maxHeartbeats 11000000 in
theorem tendsto_measureReal_ringProfileSpatialMassEmpiricalLaw_dist_of_critical_ratio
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
      P.real {f | ε < levyProkhorovDist
        (ringProfileSpatialMassIncrementEmpiricalLaw (k n) ((m n+2:ℕ):ℝ) f : Measure Y)
        (ringProfileSpatialGaussianMassLaw f : Measure Y)}) atTop (𝓝 0) := by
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
  exact tendsto_measureReal_ringProfileSpatialMassEmpiricalLaw_dist_of_profileLimit
    (m ∘ θ) (k ∘ θ) (fun n ↦ hk (θ n)) (hK.comp hθ) (hWidth.comp hθ)
    (half_pos hρ) (add_pos hρ zero_lt_one) (hθ.eventually hLower) (hθ.eventually hUpper)
    (r ∘ θ) (fun n ↦ hr (θ n)) (fun n ↦ hr' (θ n)) (hRadius.comp hθ)
    (U ∘ θ) (fun n ↦ hU (θ n)) (fun n ↦ hSub (θ n)) (hθ.eventually hCount)
    (fun _ ↦ left) hQ hε

end NHBandPoisson
