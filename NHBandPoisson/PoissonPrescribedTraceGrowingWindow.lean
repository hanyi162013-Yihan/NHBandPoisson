module

public import NHBandPoisson.TraceConditionedMatrixKernel
public import NHBandPoisson.PoissonTraceCenteredLimit
public import NHBandPoisson.GrowingWindowDensityRatio
public import NHBandPoisson.ProportionalBandPoissonLaw

/-! Prescribing the normalized trace translates the center of the
trace-centered spectrum. The same Poisson limit holds in a growing
range of prescribed unfolded shifts. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Metric Set
open scoped Topology Matrix BigOperators

namespace NHBandPoisson

theorem scaledBandSpectralPointProcessLaw_traceConditioned {W L : ℕ}
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M] (t : ℂ) (s : ℝ) (z : ℂ) :
    scaledBandSpectralPointProcessLaw (traceConditionedMatrixKernel M t) s z =
      scaledBandSpectralPointProcessLaw M s (z-t) := by
  let A (B : BandMatrix W L) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues B j-z))
  have hA : Measurable A := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  have hS : Measurable (fun B : BandMatrix W L ↦ B+t • (1:BandMatrix W L)) :=
    (continuous_id.add continuous_const).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (traceConditionedMatrixKernel M t).map A = M.map _
  rw [traceConditionedMatrixKernel_apply,Measure.map_map hA hS]
  congr 1
  funext B
  apply PlanarVagueMeasure.ext_measure
  change (∑ j,Measure.dirac ((s:ℂ)*(orderedEigenvalues (B+t • 1) j-z))) =
    ∑ j,Measure.dirac ((s:ℂ)*(orderedEigenvalues B j-(z-t)))
  refine (sum_orderedEigenvalues_add_scalar B t (fun v ↦ Measure.dirac ((s:ℂ)*(v-z)))).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  ring

theorem dilatedPlanarLaw_one (P : ProbabilityMeasure PlanarVagueMeasure) :
    dilatedPlanarLaw (⟨1, zero_lt_one⟩ : Ioi (0:ℝ)) P = P := by
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure PlanarVagueMeasure).map
    (PlanarVagueMeasure.dilate (⟨1, zero_lt_one⟩ : Ioi (0:ℝ))) = _
  have h : PlanarVagueMeasure.dilate (⟨1, zero_lt_one⟩ : Ioi (0:ℝ)) = id := by
    funext p
    apply PlanarVagueMeasure.ext_measure
    change p.measure.map (fun z : ℂ ↦ (1:ℝ) • z) = p.measure
    rw [show (fun z : ℂ ↦ (1:ℝ) • z) = id from funext (one_smul ℝ),Measure.map_id]
  rw [h,Measure.map_id]

set_option maxHeartbeats 5200000 in
theorem tendsto_traceConditionedSpectrum_of_growingWindow
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (W L : ℕ → ℕ) (M : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (M n)]
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hLimit : ∀ v : ℕ → ℂ, (∀ n, v n ∈ bulk (δ/2)) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M n)
        (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n))) (v n))
        atTop (𝓝 unitPlanarPoissonLaw))
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n)) atTop (𝓝 0))
    (z t : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (ht : ∀ n, ‖(Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n)):ℂ)*t n‖ ≤ R n) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (traceConditionedMatrixKernel (M n) (t n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n))
        atTop (𝓝 unitPlanarPoissonLaw) := by
  classical
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let s (n : ℕ) := Real.sqrt (N n*bulkMeanDensityLimit (W n) (z n))
  let a (n : ℕ) := -((s n:ℂ)*t n)
  let v (n : ℕ) := z n+a n/(s n:ℂ)
  have hN₀ (n : ℕ) : 0 < N n := by
    change 0 < ((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos (hW n) (by have := hL n; omega : 0 < L n)
  obtain ⟨c,hc,hD⟩ := hLower δ hδ hδ'
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr
    (mul_pos (hN₀ n) (hc.trans_le (hD (W n) (hW n) (z n) (hz n))))
  have ha (n : ℕ) : ‖a n‖ ≤ R n := by simpa only [a,norm_neg] using ht n
  have hvEq (n : ℕ) : v n = z n-t n := by
    have hs' : (s n:ℂ) ≠ 0 := by exact_mod_cast (hs n).ne'
    dsimp only [v,a]
    field_simp [hs']
    ring
  have hMem : ∀ᶠ n in atTop, v n ∈ bulk (δ/2) := by
    filter_upwards [eventually_growingWindow_bulkDensityRatio hLower hδ hδ' W L hW hL hN R hR hGrowth zero_lt_one]
      with n hn
    exact (hn (z n) (hz n) (a n) (by simpa only [mem_closedBall,dist_zero_right] using ha n)).1
  let v' (n : ℕ) := if v n ∈ bulk (δ/2) then v n else 0
  have hv₀ : (0:ℂ) ∈ bulk (δ/2) := by
    change ‖(0:ℂ)‖^2 ≤ 1-δ/2
    simpa using show 0 ≤ 1-δ/2 by linarith
  have hv' (n : ℕ) : v' n ∈ bulk (δ/2) := by
    by_cases h : v n ∈ bulk (δ/2)
    · simpa only [v',ite_eq_left h] using h
    · simpa only [v',ite_eq_right h] using hv₀
  let s' (n : ℕ) := Real.sqrt (N n*bulkMeanDensityLimit (W n) (v' n))
  obtain ⟨d,hd,hD'⟩ := hLower (δ/2) (half_pos hδ) (by linarith)
  have hs' (n : ℕ) : 0 < s' n := Real.sqrt_pos.mpr
    (mul_pos (hN₀ n) (hd.trans_le (hD' (W n) (hW n) (v' n) (hv' n))))
  obtain ⟨hRat,hScaleEq⟩ :=
    tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN R hR hGrowth z a hz ha
  let b (n : ℕ) : Ioi (0:ℝ) := ⟨s n/s' n,div_pos (hs n) (hs' n)⟩
  have hb : Tendsto b atTop (𝓝 (⟨1, zero_lt_one⟩ : Ioi (0:ℝ))) := by
    apply tendsto_subtype_rng.mpr
    have hInv := hRat.inv₀ one_ne_zero
    rw [inv_one] at hInv
    refine hInv.congr' ?_
    filter_upwards [hMem] with n hn
    have he : s' n = Real.sqrt (bulkMeanDensityLimit (W n) (v n)/bulkMeanDensityLimit (W n) (z n))*s n := by
      rw [show s' n = Real.sqrt (N n*bulkMeanDensityLimit (W n) (v n)) by simp only [s',v',ite_eq_left hn]]
      exact (hScaleEq n).symm
    change (Real.sqrt (bulkMeanDensityLimit (W n) (v n)/bulkMeanDensityLimit (W n) (z n)))⁻¹ =
      s n/s' n
    rw [he,div_mul_cancel_right₀ (hs n).ne' _]
  have hWeak := tendsto_dilatedPlanarLaw hb (hLimit v' hv')
  rw [dilatedPlanarLaw_one] at hWeak
  refine hWeak.congr' ?_
  filter_upwards [hMem] with n hn
  rw [scaledBandSpectralPointProcessLaw_traceConditioned,dilatedPlanarLaw_scaledBandSpectralPointProcessLaw]
  have hV : v' n = z n-t n := by rw [show v' n = v n from ite_eq_left hn,hvEq]
  change scaledBandSpectralPointProcessLaw (M n) ((s n/s' n)*s' n) (v' n) =
    scaledBandSpectralPointProcessLaw (M n) (s n) (z n-t n)
  rw [div_mul_cancel₀ _ (hs' n).ne',hV]

end NHBandPoisson

