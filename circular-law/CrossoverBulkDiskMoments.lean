module

public import CrossoverCenterDiskFactorialMoments
public import NHBandPoisson.CrossoverBulkFiniteFactorialDensity

/-! Fixed disks give the actual finite count moments at moving bulk
centers. A factorial-density shape limit passes to those moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverBulkDiskCountLaw (l k : ℕ) (a : ℂ) (R : ℝ) : Measure ℕ :=
  (matrixLaw (1+k) (l+1)).map
    (scaledBandWindowCount (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) a (closedBall 0 R))

instance isProbabilityMeasure_crossoverBulkDiskCountLaw (l k : ℕ) (a : ℂ) (R : ℝ) :
    IsProbabilityMeasure (crossoverBulkDiskCountLaw l k a R) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledBandWindowCount (W:=1+k) (L:=l+1) _ _ measurableSet_closedBall).aemeasurable).mpr inferInstance

theorem integrable_crossoverBulkDiskCountLaw_pow (l k : ℕ) (a : ℂ) (R : ℝ) (j : ℕ) :
    Integrable (fun m : ℕ ↦ (m:ℝ)^j) (crossoverBulkDiskCountLaw l k a R) :=
  (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_scaledBandWindowCount _ _ measurableSet_closedBall).aemeasurable).mpr
    (integrable_scaledBandWindowCount_pow _ _ _ measurableSet_closedBall j)

theorem tendsto_crossoverBulkDiskCountLaw_mean
    {τ R : ℝ} (hτ : 0<τ) (hR : 0<R)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ ∫ m : ℕ,(m:ℝ) ∂crossoverBulkDiskCountLaw (l n) (k n) (a n) R)
      atTop (𝓝 (R^2)) := by
  refine (tendsto_crossoverBulkExpectedDiskCount hτ hR l k hl hk hLen hA a a₀ ha₀ ha).congr fun n ↦ ?_
  unfold crossoverBulkDiskCountLaw
  rw [integral_map (measurable_scaledBandWindowCount _ _ measurableSet_closedBall).aemeasurable
    (measurable_of_countable (fun m : ℕ ↦ (m:ℝ))).aestronglyMeasurable,
    expectedSpectrum_real_eq_integral_eigenvalueCountIn _ (show MeasurableSet
      (crossoverBulkMicroscopicDisk (l n) (k n) (a n) R) from measurableSet_closedBall)]
  apply integral_congr_ae
  exact .of_forall fun A ↦ by
    rw [← crossoverBulkDisk_preimage]
    exact eigenvalueCountIn_unfolded_window_preimage _ _ _ A

set_option maxHeartbeats 5500000 in
theorem tendsto_crossoverBulkDiskCountLaw_factorial_of_shape
    {τ R : ℝ} (hτ : 0<τ) (hR : 0≤R)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) (a : ℕ→ℂ) (j : ℕ) (θ : ℝ) (hθ : 0≤θ)
    (hShape : TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ θ*crossoverCenterCanonicalFactorialDensity j hτ x) atTop) :
    Tendsto (fun n ↦ ∫ m : ℕ,(m.descFactorial (j+1):ℝ)
      ∂crossoverBulkDiskCountLaw (l n) (k n) (a n) R) atTop
      (𝓝 (θ*(∫ p : PlanarVagueMeasure,((planarVagueWindowCount (closedBall (0:ℂ) R) p).descFactorial (j+1):ℝ) ∂ν))) := by
  let W n := 1+k n
  let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℕ))
  let B := closedBall (0:ℂ) R
  let K := closedBall (0:Fin (j+1)→ℂ) R
  let g := K.indicator (1:(Fin (j+1)→ℂ)→ℝ)
  let μ n := matrixLaw (W n) (l n+1)
  let M n := bandSpectralFactorialIntensity (μ n) (j+1) (s n) (a n)
  let F n := crossoverBulkFiniteFactorialDensity (l n) (k n) (j+1) (a n)
  let G := crossoverCenterCanonicalFactorialDensity j hτ
  have hB : MeasurableSet B := measurableSet_closedBall
  have hK : MeasurableSet K := measurableSet_closedBall
  have hg : Measurable g := measurable_const.indicator hK
  have hgI : Integrable g := (integrableOn_const
    (μ:=volume) (C:=(1:ℝ)) (isCompact_closedBall (0:Fin (j+1)→ℂ) R).measure_lt_top.ne).integrable_indicator hK
  have hWidth : ∀ᶠ n in atTop,j+1≤1+k n :=
    (hk.eventually_ge_atTop (j+1)).mono fun n hn ↦ hn.trans (Nat.le_add_left _ _)
  have hTest := tendsto_lintegral_of_compact_test_of_density (μ:=volume) (isCompact_closedBall _ _) hg hgI
    (indicator_nonneg fun _ _ ↦ zero_le_one) (fun _ h ↦ indicator_of_notMem h _) M F _
    (.of_forall fun n ↦ crossoverBulkFiniteFactorialDensity_nonneg (l n) (k n) (j+1) (a n))
    (.of_forall fun n ↦ measurable_crossoverBulkFiniteFactorialDensity _ _ _ _)
    (continuous_const.mul (continuous_crossoverCenterCanonicalFactorialDensity j hτ))
    hShape (hWidth.mono fun n hn ↦ lintegral_crossoverBulkFiniteFactorialDensity
      (l n) (k n) (j+1) (a n) hn _ hg.ennreal_ofReal)
  have hOf (n : ℕ) : (∫⁻ x,ENNReal.ofReal (g x) ∂M n)=
      ENNReal.ofReal (∫ m : ℕ,(m.descFactorial (j+1):ℝ) ∂crossoverBulkDiskCountLaw (l n) (k n) (a n) R) := by
    have he (x : Fin (j+1)→ℂ) : ENNReal.ofReal (g x)=K.indicator (1:(Fin (j+1)→ℂ)→ℝ≥0∞) x := by
      by_cases hx : x∈K <;> simp [g,hx]
    simp_rw [he]
    rw [lintegral_indicator hK]
    change (∫⁻ _ in K,(1:ℝ≥0∞) ∂M n)=_
    rw [setLIntegral_one,show K=windowTupleSet B (j+1) from (windowTupleSet_closedBall_eq hR _).symm]
    change bandSpectralFactorialIntensity (μ n) (j+1) (s n) (a n) (windowTupleSet B (j+1))=_
    rw [bandSpectralFactorialIntensity_windowTupleSet_eq_count _ _ _ hB]
    unfold crossoverBulkDiskCountLaw
    rw [integral_map (measurable_scaledBandWindowCount _ _ hB).aemeasurable
      (measurable_of_countable (fun m : ℕ ↦ (m.descFactorial (j+1):ℝ))).aestronglyMeasurable]
  have hMult : (∫ x,g x*(θ*G x))=
      θ*(∫ p : PlanarVagueMeasure,((planarVagueWindowCount B p).descFactorial (j+1):ℝ) ∂ν) := by
    have he (x : Fin (j+1)→ℂ) : g x*(θ*G x)=K.indicator (fun y ↦ θ*G y) x := by
      by_cases hx : x∈K <;> simp [g,hx]
    simp_rw [he]
    rw [integral_indicator hK,integral_const_mul,hν.integral_diskCount_descFactorial hτ hR]
  change Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (g x) ∂M n) atTop (𝓝 (ENNReal.ofReal (∫ x,g x*(θ*G x)))) at hTest
  simp only [hOf,hMult] at hTest
  have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hTest
  have h₀ (n : ℕ) : 0≤∫ m : ℕ,(m.descFactorial (j+1):ℝ) ∂crossoverBulkDiskCountLaw (l n) (k n) (a n) R :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hN := ENNReal.toReal_ofReal (mul_nonneg hθ
    (integral_nonneg (μ:=(ν:Measure PlanarVagueMeasure))
      (fun p ↦ Nat.cast_nonneg (α:=ℝ) ((planarVagueWindowCount B p).descFactorial (j+1)))))
  rw [hN] at h
  refine h.congr fun n ↦ ?_
  change (ENNReal.ofReal (∫ m : ℕ,(m.descFactorial (j+1):ℝ)
    ∂crossoverBulkDiskCountLaw (l n) (k n) (a n) R)).toReal=_
  rw [ENNReal.toReal_ofReal (h₀ n)]

end NHBandPoisson
