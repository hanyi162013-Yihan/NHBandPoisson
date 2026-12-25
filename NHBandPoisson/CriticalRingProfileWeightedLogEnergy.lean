module

public import NHBandPoisson.RingProfileMicroscopicLogEnergy

/-! The spatial microscopic energy can be weighted by the square of
the same sampled mass profile. The limit is a continuous functional
of any weak subsequential profile limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringProfileMassSquaredWeight (φ f : Path) : Path := φ*f^2

theorem continuous_ringProfileMassSquaredWeight (φ : Path) :
    Continuous (ringProfileMassSquaredWeight φ) :=
  continuous_const.mul (continuous_id.pow 2)

def ringProfileMassWeightedLogEnergy (k : ℕ) (W : ℝ) (φ f : Path) : ℝ :=
  ringProfileSpatialLogEnergy k W (ringProfileMassSquaredWeight φ f) f

theorem measurable_ringProfileMassWeightedLogEnergy (k : ℕ) (W : ℝ) (φ : Path) :
    Measurable (ringProfileMassWeightedLogEnergy k W φ) :=
  measurable_ringProfileSpatialLogEnergy k W (continuous_ringProfileMassSquaredWeight φ).measurable

def ringProfileMassEnergyLimit (φ f : Path) : ℝ :=
  nearOriginRingMicroscopicVariance*unitIntervalPathMean (ringProfileMassSquaredWeight φ f)

theorem continuous_ringProfileMassEnergyLimit (φ : Path) :
    Continuous (ringProfileMassEnergyLimit φ) :=
  (unitIntervalPathMean.continuous.comp (continuous_ringProfileMassSquaredWeight φ)).const_mul _

set_option maxHeartbeats 12500000 in
theorem tendsto_measureReal_profileWeightedLogEnergy_sub_limit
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
      atTop (𝓝 Q)) (φ : Path) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileMassWeightedLogEnergy (k n) ((m n+2:ℕ):ℝ) φ f-
        ringProfileMassEnergyLimit φ f|}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let σ := nearOriginRingMicroscopicVariance
  have hσ : 0 ≤ σ := nearOriginRingMicroscopicVariance_pos.le
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let E (n : ℕ) (w f : Path) := ringProfileSpatialLogEnergy (k n) (W n) w f
  let F (n : ℕ) (f w : Path) := E n w f-σ*unitIntervalPathMean w
  let G (n : ℕ) : Set Path := {f | E n 1 f ≤ σ+1}
  let C := 1+2*σ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hTest (w : Path) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n ↦ (P n).real {f | b < |F n f w|}) atTop (𝓝 0) :=
    tendsto_measureReal_spatialLogEnergy_profile_sub_limit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left w hb
  have hGood : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (hTest 1 1 zero_lt_one)
    intro f hf
    have h := lt_of_not_ge (show ¬ E n 1 f ≤ σ+1 from hf)
    have h₁ : 1 < E n 1 f-σ := by linarith only [h]
    change 1 < |F n f 1|
    unfold F
    rw [unitIntervalPathMean_one_eq_one,mul_one]
    exact h₁.trans_le (le_abs_self _)
  have hLip (n : ℕ) (f : Path) (hf : f ∈ G n) (w v : Path) :
      |F n f w-F n f v| ≤ C*dist w v := by
    have hE := abs_ringProfileSpatialLogEnergy_sub_le (k n) (W n) w v f
    have hL := abs_unitIntervalPathMean_sub_le w v
    have hEq : F n f w-F n f v = (E n w f-E n v f)-σ*(unitIntervalPathMean w-unitIntervalPathMean v) := by
      dsimp [F]
      ring
    rw [hEq,dist_eq_norm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hσ]
    change E n 1 f ≤ σ+1 at hf
    have h := add_le_add hE (mul_le_mul_of_nonneg_left hL hσ)
    change |E n w f-E n v f|+σ*|unitIntervalPathMean w-unitIntervalPathMean v| ≤
      ‖w-v‖*E n 1 f+σ*‖w-v‖ at h
    exact h.trans (by
      have h' := mul_le_mul_of_nonneg_left hf (norm_nonneg (w-v))
      dsimp [C]
      nlinarith only [h'])
  have hCompact : IsCompact (closure (range μ)) := by
    apply hQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
    exact closure_minimal (subset_insert _ _) hQ.isCompact_insert_range.isClosed
  have hTight := isTightMeasureSet_of_isCompact_closure hCompact
  have hWeightTight (η : ℝ) (hη : 0 < η) :
      ∃ K : Set Path, IsCompact K ∧ ∀ᶠ n in atTop, (P n).real {f | ringProfileMassSquaredWeight φ f ∉ K} ≤ η := by
    obtain ⟨K,hKc,hKb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    refine ⟨ringProfileMassSquaredWeight φ '' K,hKc.image (continuous_ringProfileMassSquaredWeight φ),?_⟩
    exact Eventually.of_forall fun n ↦ by
      have hMass : P n Kᶜ ≤ ENNReal.ofReal η := hKb _ ⟨μ n,mem_range_self n,rfl⟩
      have hSub : {f | ringProfileMassSquaredWeight φ f ∉ ringProfileMassSquaredWeight φ '' K} ⊆ Kᶜ :=
        fun f hf hKf ↦ hf ⟨f,hKf,rfl⟩
      exact (measureReal_mono hSub).trans
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass).trans_eq (ENNReal.toReal_ofReal hη.le))
  exact tendsto_measureReal_randomTest_abs_gt_of_compact P F
    (fun _ ↦ ringProfileMassSquaredWeight φ) G hC hLip hGood hWeightTight hTest hε

set_option maxHeartbeats 9000000 in
theorem tendsto_ringWindowProfileWeightedLogEnergyJointLaw_of_profileLimit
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
      atTop (𝓝 Q)) (φ : Path) :
    Tendsto (fun n ↦ (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map
      (fun f ↦ (f,ringProfileMassWeightedLogEnergy (k n) ((m n+2:ℕ):ℝ) φ f))) atTop
      (𝓝 (Q.map (fun f ↦ (f,ringProfileMassEnergyLimit φ f)))) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let F (f : Path) := (f,ringProfileMassEnergyLimit φ f)
  let G (n : ℕ) (f : Path) := (f,ringProfileMassWeightedLogEnergy (k n) ((m n+2:ℕ):ℝ) φ f)
  have hF : Continuous F := continuous_id.prodMk (continuous_ringProfileMassEnergyLimit φ)
  have hG (n : ℕ) : Measurable (G n) := measurable_id.prodMk (measurable_ringProfileMassWeightedLogEnergy _ _ _)
  have h := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hQ
  have hFObs : Tendsto (fun n ↦ observationLaw (P n) hF.measurable) atTop (𝓝 (Q.map F)) :=
    h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hC (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (P n).real {f | ε < dist (F f) (G n f)}) atTop (𝓝 0) := by
    have hT := tendsto_measureReal_profileWeightedLogEnergy_sub_limit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ φ hε
    refine hT.congr fun n ↦ congrArg (P n).real ?_
    ext f
    change (ε < |(G n f).2-(F f).2|) ↔ ε < dist (F f) (G n f)
    rw [Prod.dist_eq,show dist (F f).1 (G n f).1 = 0 from dist_self _,max_eq_right dist_nonneg,
      Real.dist_eq,abs_sub_comm]
  exact (tendsto_observationLaw_of_dist_tendsto_zero P (fun _ ↦ hF.measurable) hG hFObs hC).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective rfl

end NHBandPoisson
