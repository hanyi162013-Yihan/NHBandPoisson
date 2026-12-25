module

public import NHBandPoisson.CriticalRingProfileLogEdgeMaximum

/-! The quadratic energy of the physical mass increments has the
same profile-dependent limit as the mass-weighted log energy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

set_option maxHeartbeats 11000000 in
theorem tendsto_measureReal_profileMassIncrementEnergy_sub_weightedLog
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (φ : Path) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialMassIncrementEnergy (k n) W φ f-
        ringProfileMassWeightedLogEnergy (k n) W φ f|}) atTop (𝓝 0) := by
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let R (n : ℕ) := microscopicLogEdgeCutoff (W n)
  let β (n : ℕ) := ‖φ‖*(3*(R n)^3/Real.sqrt (W n))
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h := ((tendsto_microscopicLogEdgeCutoff_cube_div_sqrt hWidth).const_mul 3).const_mul ‖φ‖
    simpa only [β,R,mul_div_assoc,mul_zero] using h
  let B (n : ℕ) : Set Path := {f | ∃ j : Fin (k n+1), R n < |ringPathScaledLogEdge (k n) (W n) j f|}
  let D (n : ℕ) : Set Path := {f | ε < β n*‖f‖^2}
  have hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0) :=
    tendsto_measureReal_profileMicroscopicLogEdge_max_gt_cutoff
      m k hk hWidth hA hUpper r hr hr' hRadius U hU hSub hCount left
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hW (n : ℕ) : 1 ≤ W n := by dsimp [W]; exact_mod_cast (by omega : 1 ≤ m n+2)
  have hR₀ (n : ℕ) : 0 ≤ R n := Real.rpow_nonneg (zero_le_one.trans (hW n)) _
  have hβ₀ (n : ℕ) : 0 ≤ β n := mul_nonneg (norm_nonneg _)
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hR₀ n) _)) (Real.sqrt_nonneg _))
  have hLim := hB.add ((hβ.mul_const C).div_const ε)
  rw [zero_mul,zero_div,add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hMom] with n hn
  let E (f : Path) := ringProfileSpatialMassIncrementEnergy (k n) (W n) φ f-
    ringProfileMassWeightedLogEnergy (k n) (W n) φ f
  have hNorm : Integrable (fun f : Path ↦ ‖f‖^2) (P n) ∧ (∫ f, ‖f‖^2 ∂P n) ≤ C := by
    have he : ringBlockMassJointMomentReadout (k n+1) 2 0 0 = fun f : Path ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    simpa only [he] using hn (left n)
  have hD : (P n).real (D n) ≤ β n*C/ε := by
    have hI : Integrable (fun f ↦ β n*‖f‖^2) (P n) := hNorm.1.const_mul _
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P n)
      (ae_of_all _ fun f ↦ mul_nonneg (hβ₀ n) (sq_nonneg ‖f‖)) hI ε
    have hSub : D n ⊆ {f | ε ≤ β n*‖f‖^2} := fun f hf ↦
      show ε ≤ β n*‖f‖^2 from le_of_lt (show ε < β n*‖f‖^2 from hf)
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    refine ((mul_le_mul_of_nonneg_left (measureReal_mono hSub) hε.le).trans h).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hNorm.2 (hβ₀ n)
  have hAE : ∀ᵐ f ∂P n, ∀ j : Fin (k n+1), 0 < f (quadraticRingSiteTime j) :=
    ae_all_iff.mpr fun j ↦ ae_ringWindowScaledMassProbability_eval_pos (W := m n+2)
      (k n) (left n) (U n) (quadraticRingSiteTime j)
  have hSub : {f | ε < |E f|} ≤ᵐ[P n] B n ∪ D n := by
    filter_upwards [hAE] with f hf he
    by_cases hb : f ∈ B n
    · exact Or.inl hb
    · apply Or.inr
      have hz (j : Fin (k n+1)) : |ringPathScaledLogEdge (k n) (W n) j f| ≤ R n :=
        le_of_not_gt fun h ↦ hb ⟨j,h⟩
      have hApp := abs_ringProfileSpatialMassIncrementEnergy_sub_weightedLog_le (k n)
        (zero_lt_one.trans_le (hW n)) (hR₀ n) (microscopicLogEdgeCutoff_le_sqrt (hW n)) φ f hf hz
      exact (show ε < |E f| from he).trans_le hApp
  have hG : (P n).real {f | ε < |E f|} ≤ (P n).real (B n ∪ D n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
  exact hG.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hD))

set_option maxHeartbeats 9000000 in
theorem tendsto_ringWindowProfileMassIncrementEnergyJointLaw_of_profileLimit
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
      (fun f ↦ (f,ringProfileSpatialMassIncrementEnergy (k n) ((m n+2:ℕ):ℝ) φ f))) atTop
      (𝓝 (Q.map (fun f ↦ (f,ringProfileMassEnergyLimit φ f)))) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let F (n : ℕ) (f : Path) := (f,ringProfileMassWeightedLogEnergy (k n) ((m n+2:ℕ):ℝ) φ f)
  let G (n : ℕ) (f : Path) := (f,ringProfileSpatialMassIncrementEnergy (k n) ((m n+2:ℕ):ℝ) φ f)
  have hF (n : ℕ) : Measurable (F n) := measurable_id.prodMk (measurable_ringProfileMassWeightedLogEnergy _ _ _)
  have hG (n : ℕ) : Measurable (G n) := (continuous_id.prodMk (continuous_ringProfileSpatialMassIncrementEnergy _ _ _)).measurable
  have h := tendsto_ringWindowProfileWeightedLogEnergyJointLaw_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ φ
  have hFObs : Tendsto (fun n ↦ observationLaw (P n) (hF n)) atTop
      (𝓝 (Q.map (fun f ↦ (f,ringProfileMassEnergyLimit φ f)))) :=
    h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hC (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (P n).real {f | ε < dist (F n f) (G n f)}) atTop (𝓝 0) := by
    have hT := tendsto_measureReal_profileMassIncrementEnergy_sub_weightedLog
      m k hk hK hWidth hA hUpper r hr hr' hRadius U hU hSub hCount left φ hε
    refine hT.congr fun n ↦ congrArg (P n).real ?_
    ext f
    change (ε < |(G n f).2-(F n f).2|) ↔ ε < dist (F n f) (G n f)
    rw [Prod.dist_eq,show dist (F n f).1 (G n f).1 = 0 from dist_self _,max_eq_right dist_nonneg,
      Real.dist_eq,abs_sub_comm]
  exact (tendsto_observationLaw_of_dist_tendsto_zero P hF hG hFObs hC).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective rfl

end NHBandPoisson
