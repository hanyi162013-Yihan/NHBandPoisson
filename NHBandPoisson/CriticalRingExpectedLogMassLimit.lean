module

public import NHBandPoisson.CriticalRingMarkedLogMassComparison
public import NHBandPoisson.RingWindowMarkProbability
public import NHBandPoisson.WeakLimitFromUniformEventBounds

/-! Normalized expected log-mass intensities in calibrated windows
are tight and their subsequential limits are equivalent to the bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def ringWindowLogMassProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ringWindowMarkProbability 0 left U (markedRingLogMassPathReadout (W := W) k)

theorem exists_eventually_ringWindowLogMassProbability_comp
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ left : Bool, ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
        let P := (ringWindowLogMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
        let Q := (quadraticRingInterpolatedPathLaw 0 ((m n+2:ℕ):ℝ) (k n+1) : Measure C(unitInterval, ℝ))
        P.real S ≤ d n+C*Real.sqrt (Q.real S) ∧ Q.real S ≤ d n+C*Real.sqrt (P.real S) := by
  obtain ⟨C,hC,d,hd,hd₀,h⟩ := exists_eventually_uniform_rightKernel_logMassPath_comp
    m k hk hWidth hA hRatio r hr hr' hRadius
  refine ⟨C,hC,fun n ↦ C*d n,by simpa only [mul_zero] using hd.const_mul C,?_⟩
  filter_upwards [h,hCount] with n hn hPos left S hS
  let X := C(unitInterval, ℝ)
  let F := markedRingLogMassPathReadout (W := m n+2) (k n)
  let P := (ringWindowLogMassProbability (W := m n+2) (k n) left (U n) : Measure X)
  let Q := (quadraticRingInterpolatedPathLaw 0 ((m n+2:ℕ):ℝ) (k n+1) : Measure X)
  let K (z : ℂ) := (rightPointwiseEigenlineKernel (m n+1) (k n) z).map F
  let t := max 0 (Q.real S/C-d n)
  have ht : 0 ≤ t := le_max_left _ _
  have hF : Measurable F := measurable_markedRingLogMassPathReadout _ _
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n+1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  let (z : ℂ) : IsProbabilityMeasure (K z) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hApply {V : Set X} (hV : MeasurableSet V) {a : ℝ} (ha : 0 ≤ a)
      (hK : ∀ z : ℂ, ‖z‖ ≤ r n → (K z).real V ≤ a) : P.real V ≤ a :=
    real_ringWindowMarkProbability_le_of_rightKernel_le (hk n) 0 left (hU n) (hSub n) hPos hF hV ha hK
  change P.real S ≤ _ ∧ _ ≤ C*d n+C*Real.sqrt (P.real S)
  constructor
  · rw [← mul_add]
    exact hApply hS (by positivity [hd₀ n]) (fun z hz ↦ (hn z hz S hS).1)
  · have hLow (z : ℂ) (hz : ‖z‖ ≤ r n) : t^2 ≤ (K z).real S := by
      have hB : Q.real S ≤ C*(d n+Real.sqrt ((K z).real S)) := (hn z hz S hS).2
      have hT : t ≤ Real.sqrt ((K z).real S) := by
        apply max_le (Real.sqrt_nonneg _)
        have hDiv : Q.real S/C ≤ d n+Real.sqrt ((K z).real S) :=
          (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hB)
        linarith only [hDiv]
      exact (pow_le_pow_left₀ ht hT 2).trans_eq (Real.sq_sqrt measureReal_nonneg)
    have hT₁ : t^2 ≤ 1 := (hLow 0 (by simpa only [norm_zero] using hr n)).trans measureReal_le_one
    have hLp : P.real Sᶜ ≤ 1-t^2 := hApply hS.compl (sub_nonneg.mpr hT₁) (fun z hz ↦ by
      rw [probReal_compl_eq_one_sub hS]
      exact sub_le_sub_left (hLow z hz) _)
    rw [probReal_compl_eq_one_sub hS] at hLp
    have hSqrt : t ≤ Real.sqrt (P.real S) := Real.le_sqrt_of_sq_le (by linarith only [hLp])
    have hL : Q.real S/C-d n ≤ Real.sqrt (P.real S) := (le_max_right _ _).trans hSqrt
    calc
      Q.real S ≤ (d n+Real.sqrt (P.real S))*C :=
        (div_le_iff₀ hC).mp (by linarith only [hL])
      _ = _ := by ring

theorem exists_comparison_ringWindowLogMassProbability_subsequences
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    let Q := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
    ∃ C > (0:ℝ), ∀ left : Bool, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ProbabilityMeasure C(unitInterval, ℝ),
        Tendsto (fun n ↦ ringWindowLogMassProbability (W := m (ψ (φ n))+2)
          (k (ψ (φ n))) left (U (ψ (φ n)))) atTop (𝓝 R) ∧
        (R : Measure C(unitInterval, ℝ)) ≪ (Q : Measure C(unitInterval, ℝ)) ∧
        (Q : Measure C(unitInterval, ℝ)) ≪ (R : Measure C(unitInterval, ℝ)) ∧
        ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
          (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((Q : Measure C(unitInterval, ℝ)).real S) ∧
          (Q : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt ((R : Measure C(unitInterval, ℝ)).real S) := by
  intro Q
  obtain ⟨C,hC,d,hd,h⟩ := exists_eventually_ringWindowLogMassProbability_comp
    m k hk hWidth hA hRatio r hr hr' hRadius U hU hSub hCount
  refine ⟨C,hC,?_⟩
  intro left ψ hψ
  let X := C(unitInterval, ℝ)
  let P (n : ℕ) := ringWindowLogMassProbability (W := m n+2) (k n) left (U n)
  let Qn (n : ℕ) := quadraticRingInterpolatedPathLaw 0 ((m n+2:ℕ):ℝ) (k n+1)
  have hQ : Tendsto Qn atTop (𝓝 Q) :=
    tendsto_quadraticRingInterpolatedPathLaw_bridge le_rfl zero_lt_one (fun n ↦ k n+1)
      (fun _ ↦ Nat.succ_pos _) (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK) _ (fun _ ↦ by positivity)
  have hQT := isTightMeasureSet_quadraticRingInterpolatedPathLaw_varyingEnergy (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (by norm_num : (0:ℝ) < 1/2) (by norm_num) (fun _ ↦ by norm_num)
    (fun n ↦ k n+1) (fun _ ↦ Nat.succ_pos _) (fun n ↦ ((m n+2:ℕ):ℝ)) (fun _ ↦ by positivity)
  have hPT := isTightMeasureSet_range_of_eventually_measureReal_le_sqrt P Qn hQT hC d hd
    (h.mono fun _ hn S hS ↦ (hn left S hS).1)
  have hSet : {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range P} =
      range (fun n ↦ (P n : Measure X)) := by
    ext U
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  have hCompact := isCompact_closure_of_isTightMeasureSet (S := range P) (hSet.symm ▸ hPT)
  obtain ⟨R,_,φ,hφ,hRP⟩ := hCompact.isSeqCompact (x := P ∘ ψ)
    (fun n ↦ subset_closure (mem_range_self (ψ n)))
  have hσ := (hψ.comp hφ).tendsto_atTop
  have hBoth (S : Set X) (hS : MeasurableSet S) :
      (R : Measure X).real S ≤ C*Real.sqrt ((Q : Measure X).real S) ∧
        (Q : Measure X).real S ≤ C*Real.sqrt ((R : Measure X).real S) :=
    ⟨measureReal_le_sqrt_of_tendsto hRP (hQ.comp hσ) hC.le (hd.comp hσ)
      (hσ.eventually (h.mono fun _ hn U hU ↦ (hn left U hU).1)) hS,
    measureReal_le_sqrt_of_tendsto (hQ.comp hσ) hRP hC.le (hd.comp hσ)
      (hσ.eventually (h.mono fun _ hn U hU ↦ (hn left U hU).2)) hS⟩
  exact ⟨φ,hφ,R,hRP,absolutelyContinuous_of_measureReal_le_sqrt (fun S hS ↦ (hBoth S hS).1),
    absolutelyContinuous_of_measureReal_le_sqrt (fun S hS ↦ (hBoth S hS).2),hBoth⟩

end NHBandPoisson
