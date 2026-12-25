module

public import NHBandPoisson.CriticalRingWindowJointMomentBounds
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! Polynomial tail bounds for the largest scaled block mass seen by
any eigenline in a calibrated near-origin window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem measure_prod_superlevel_le_of_moment
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsFiniteMeasure μ] {U : Set α}
    {f : β → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    (p : ℕ) {t : ℝ} (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (hInt : IntegrableOn (fun v : α × β ↦ f v.2 ^ p) (U ×ˢ univ) μ)
    (hBound : (∫ v in U ×ˢ univ, f v.2 ^ p ∂μ) ≤ C * μ.real (U ×ˢ univ)) :
    μ (U ×ˢ {v | t < f v}) ≤ ENNReal.ofReal (C / t ^ p) * μ (U ×ˢ univ) := by
  let D : Set (α × β) := U ×ˢ univ
  let E : Set (α × β) := Prod.snd ⁻¹' {v | t < f v}
  have hE : MeasurableSet E := measurable_snd (measurableSet_lt measurable_const hf)
  have hED : E ∩ D = U ×ˢ {v | t < f v} := by
    ext v
    simp [E,D,and_comm]
  have hSub : E ⊆ {v : α × β | t ^ p ≤ f v.2 ^ p} :=
    fun v hv ↦ pow_le_pow_left₀ ht.le (show t < f v.2 from hv).le p
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict D)
    (Eventually.of_forall fun v ↦ pow_nonneg (hf₀ v.2) p) hInt (t ^ p)
  have hReal : μ.real (U ×ˢ {v | t < f v}) ≤ (C / t ^ p) * μ.real D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht p),mul_comm (μ.real _)]
    exact le_trans (mul_le_mul_of_nonneg_left (by
      have hEq : (μ.restrict D).real E = μ.real (U ×ˢ {v | t < f v}) := by
        rw [measureReal_def,Measure.restrict_apply hE,hED]
        rfl
      exact hEq ▸ measureReal_mono hSub) (pow_nonneg ht.le p)) (hMarkov.trans hBound)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg hC (pow_nonneg ht.le p))]
  exact hReal

def criticalBlockMaximumAtMost {W : ℕ} (k : ℕ) (t : ℝ) : Set (BandMatrix W (k+1)) :=
  {P | ‖markedRingScaledBlockMassReadout k P‖ ≤ t}

theorem measurableSet_criticalBlockMaximumAtMost (W k : ℕ) (t : ℝ) :
    MeasurableSet (criticalBlockMaximumAtMost (W := W) k t) :=
  measurableSet_le (measurable_markedRingScaledBlockMassReadout W k).norm measurable_const

theorem exists_calibratedOriginRingDisks_critical_blockMaximum_tail
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ p : ℕ, ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t > (0:ℝ),
        (matrixLaw (m n+2) (k n+1)).real
          (eigenlineWindowFailures (ball 0 (r n)) (criticalBlockMaximumAtMost (k n) t))
          ≤ 2*C*τ/t^p := by
  obtain ⟨r,hr,hCount,hMom⟩ :=
    exists_calibratedOriginRingDisks_critical_jointMoment_le m k hk hK hWidth hA hRatio hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  intro p
  obtain ⟨C,hC,h⟩ := hMom p 0 0
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hCount] with n hn hCn t ht
  let u := ball (0:ℂ) (r n)
  let S := criticalBlockMaximumAtMost (W := m n+2) (k n) t
  let M := matrixLaw (m n+2) (k n+1)
  let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
  let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
  let f (P : BandMatrix (m n+2) (k n+1)) := ‖markedRingScaledBlockMassReadout (k n) P‖
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let : IsFiniteMeasure ν := by
    unfold ν
    rw [leftEigenpairCountingMeasure_eq_map]
    change IsFiniteMeasure (μ.map conjugateSpectralMark)
    infer_instance
  have hS : MeasurableSet S := measurableSet_criticalBlockMaximumAtMost _ _ _
  have hComp : Sᶜ = {v | t < f v} := by ext v; simp [S,criticalBlockMaximumAtMost,f]
  have hF : Measurable f := (measurable_markedRingScaledBlockMassReadout _ _).norm
  have hRight : μ.real (u ×ˢ univ) = τ := by
    change (μ (u ×ˢ univ)).toReal = τ
    rw [rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
    exact hCn.2
  have hLeft : ν.real (u ×ˢ univ) = τ := by
    change (ν (u ×ˢ univ)).toReal = τ
    rw [leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
    exact hCn.2
  have hPair (ξ : Measure (EigenpairMark (m n+2) (k n+1))) [IsFiniteMeasure ξ]
      (hMass : ξ.real (u ×ˢ univ) = τ)
      (hξ : IntegrableOn ((markedRingBlockMassJointMomentReadout (k n) p 0 0) ∘ Prod.snd)
          (u ×ˢ univ) ξ ∧
        (∫ v in u ×ˢ univ, markedRingBlockMassJointMomentReadout (k n) p 0 0 v.2 ∂ξ) ≤ C*τ) :
      ξ (u ×ˢ Sᶜ) ≤ ENNReal.ofReal (C / t ^ p) * ξ (u ×ˢ univ) := by
    rw [hComp]
    apply measure_prod_superlevel_le_of_moment (U := u) ξ hF
      (fun _ ↦ norm_nonneg _) p ht hC.le
    · simpa [markedRingBlockMassJointMomentReadout,ringBlockMassJointMomentReadout,f,Function.comp_def]
        using hξ.1
    · simpa [hMass,markedRingBlockMassJointMomentReadout,ringBlockMassJointMomentReadout,f]
        using hξ.2
  have hWindow : (fun w : ℂ ↦ (↑(1 : ℝ) : ℂ) * (w - 0)) ⁻¹' u = u := by ext w; simp
  have hUpper := measureReal_eigenlineWindowFailures_le M 1 0 (B := u) measurableSet_ball hS
    (div_nonneg hC.le (pow_nonneg ht.le p))
    (by simpa only [hWindow,indexedEigenpairCountingMeasure,M,μ,rightEigenpairCountingMeasure]
      using hPair μ hRight hn.1)
    (by simpa only [hWindow,indexedEigenpairCountingMeasure,M,ν,leftEigenpairCountingMeasure]
      using hPair ν hLeft hn.2)
  rw [hWindow,← expectedSpectrum_real_eq_integral_scaledBandWindowCount _
    (show MeasurableSet u from measurableSet_ball)] at hUpper
  change _ ≤ 2*(C/t^p)*(expectedSpectrum M).real (ball 0 (r n)) at hUpper
  rw [hCn.2] at hUpper
  exact hUpper.trans_eq (by ring)

end NHBandPoisson
