module

public import NHBandPoisson.CriticalRingFiniteMassIncrements
public import NHBandPoisson.CriticalRingExpectedGridMoments
public import NHBandPoisson.RingWindowMassGridReadout
public import NHBandPoisson.CriticalRingExpectedMassStationaryMean

/-! Both orientations of the finite physical eigenvector profiles
have uniform increment moments in the shrinking spectral windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_eventually_uniform_integral_normalizedRingGridMassIncrementPow_rightKernel_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n → ∀ i j : Fin (k n+1),
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      let G := normalizedRingGridMassIncrementPow i j p ∘ markedRingScaledBlockMassReadout (W := m n+2) (k n)
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ (∫ P, G P ∂κ) ≤ C := by
  let E (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let F (n : ℕ) (z : ℂ) := Finset.univ.sup' Finset.univ_nonempty
    (fun (ij : Fin (k n+1) × Fin (k n+1)) ↦
      ∫ y, normalizedRingGridMassIncrementPow ij.1 ij.2 p
        (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ) y)
        ∂(rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1))))
  have hE (n : ℕ) : (E n).Nonempty := ⟨0,by simpa only [E,mem_ofPred_eq,norm_zero] using hr n⟩
  have hSel (z : ℕ → ℂ) (hz : ∀ n, z n ∈ E n) : ∃ C : ℝ, ∀ᶠ n in atTop, F n (z n) ≤ C := by
    have hn (n : ℕ) : ‖z n‖ ≤ r n := hz n
    have hOne (n : ℕ) : ‖z n‖ ≤ 1 := (hn n).trans (hr' n)
    have hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B := by
      filter_upwards [hRadius] with n h
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn n) 2) (Nat.cast_nonneg _)).trans h
    obtain ⟨C,_,h⟩ := exists_eventually_integral_normalizedRingGridMassIncrementPow_rightEigenline_le
      m k z hk hK hOne hWidth hA hB hRatio hEnergy p hp
    refine ⟨C,h.mono fun n hn ↦ Finset.sup'_le _ _ fun ij _ ↦ ?_⟩
    exact hn ij.1 ij.2
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections E hE F hSel
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hC] with n hn z hz i j κ G
  let T (P : BandMatrix (m n+2) (k n+1)) := pinnedIncrementEquiv (k n) (markedLogMassProfile P)
  let S := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
  let H := normalizedRingGridMassIncrementPow i j p ∘ S
  let Q := (rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1)))
  have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
  have hH : Measurable H := (continuous_normalizedRingGridMassIncrementPow i j p).measurable.comp
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  have hQ : Q = κ.map T := rfl
  have hHI : Integrable H Q := by
    apply integrable_of_measurable_abs_le (M := (4*(((k n+1:ℕ):ℝ))^2)^p) hH
    intro y
    change |normalizedRingGridMassIncrementPow i j p (S y)| ≤ _
    rw [abs_of_nonneg (normalizedRingGridMassIncrementPow_nonneg i j p (S y))]
    exact normalizedRingGridMassIncrementPow_scaledReadout_le (k n) (by positivity) i j p y
  refine ⟨ae_of_all _ fun P ↦ normalizedRingGridMassIncrementPow_nonneg _ _ _ _,
    (integrable_map_measure hH.aestronglyMeasurable hT.aemeasurable).mp (hQ ▸ hHI),?_⟩
  have hGQ : (∫ P, G P ∂κ) = ∫ y, H y ∂Q := by
    rw [hQ,integral_map hT.aemeasurable hH.aestronglyMeasurable]
    rfl
  rw [hGQ]
  refine le_trans ?_ ((hn z hz).trans (le_max_left _ _))
  unfold F
  exact Finset.le_sup' (s := Finset.univ)
    (fun ij : Fin (k n+1) × Fin (k n+1) ↦
      ∫ y, normalizedRingGridMassIncrementPow ij.1 ij.2 p (S y) ∂Q)
    (Finset.mem_univ (i,j))

theorem exists_eventually_integral_normalizedRingGridMassIncrementPow_window_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (i j : Fin (k n+1)) (left : Bool),
      let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure C(unitInterval, ℝ))
      let G := normalizedRingGridMassIncrementPow i j p
      Integrable G μ ∧ (∫ f, G f ∂μ) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_eventually_uniform_integral_normalizedRingGridMassIncrementPow_rightKernel_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hCount] with n hn hPos i j left μ G
  let W := m n+2
  let L := k n+1
  let H := markedRingScaledBlockMassReadout (W := W) (k n)
  let ν := orientedRingEigenpairCountingMeasure W L left
  let D := U n ×ˢ (univ : Set (BandMatrix W L))
  let f₀ := ringScaledBlockMassPath L (Real.sqrt ((L:ℝ)/(W:ℝ))) 0
  have hH := measurable_markedRingScaledBlockMassReadout W (k n)
  have hG := (continuous_normalizedRingGridMassIncrementPow i j p).measurable
  have hWin := integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative (hk n)
    (hU n) (hSub n) (hG.comp hH) hC.le (fun z hz ↦ hn z hz i j)
  have hBnd : IntegrableOn (G ∘ H ∘ Prod.snd) D ν ∧ (∫ a in D, G (H a.2) ∂ν) ≤ C*ν.real D := by
    cases left
    · exact hWin.1
    · exact hWin.2
  have hMass : ν.real D = (expectedSpectrum (matrixLaw W L)).real (U n) := by
    rw [measureReal_def,measureReal_def]
    have hEq : ν D = expectedSpectrum (matrixLaw W L) (U n) := by
      cases left
      · exact rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
      · exact leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum (hU n)
    rw [hEq]
  exact integrable_and_integral_ringWindowMarkProbability_le f₀ left (hU n) hPos
    hH hG hBnd.1 (hMass ▸ hBnd.2)

theorem ringWindowScaledMassProbability_map_siteEval_eq_physical
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hMass : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    (ringWindowScaledMassProbability (W := m+2) k left U).map
      (fun f (b : Fin (k+1)) ↦ f (quadraticRingSiteTime b)) =
    ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U := by
  let P := ringWindowScaledMassProbability (W := m+2) k left U
  let E := ringPeriodicPathEvalFamily (fun b : Fin (k+1) ↦ (blockCoordinate b : UnitAddCircle))
  let S (f : C(unitInterval, ℝ)) (b : Fin (k+1)) := f (quadraticRingSiteTime b)
  have hE : E =ᵐ[(P : Measure C(unitInterval, ℝ))] S := by
    filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := m+2) k left U] with f hf
    funext b
    exact ringPeriodicPathEval_at_site hf b
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hMass
      (id : Fin (k+1) → Fin (k+1)))
  simp only [ProbabilityMeasure.toMeasure_map] at he
  change (P : Measure C(unitInterval, ℝ)).map E =
    (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ)).map id at he
  rw [Measure.map_id,Measure.map_congr hE] at he
  exact he

theorem exists_eventually_integral_abs_physicalRingMassIncrement_pow_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (i j : Fin (k n+1)) (left : Bool),
      let ν := (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) :
        Measure (Fin (k n+1) → ℝ))
      (∫ x, |x i-x j|^p ∂ν) ≤
        C*(Real.sqrt (dist (quadraticRingSiteTime i) (quadraticRingSiteTime j)))^p := by
  obtain ⟨C,hC,h⟩ := exists_eventually_integral_normalizedRingGridMassIncrementPow_window_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hCount] with n hn hPos i j left ν
  by_cases hij : i=j
  · subst j
    simp [hp.ne']
  let P := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  let μ := (P : Measure C(unitInterval, ℝ))
  let S (f : C(unitInterval, ℝ)) (b : Fin (k n+1)) := f (quadraticRingSiteTime b)
  let V (x : Fin (k n+1) → ℝ) := |x i-x j|^p
  let d := dist (quadraticRingSiteTime i) (quadraticRingSiteTime j)
  have hd : 0 < d := (inv_pos.mpr (by positivity : 0 < ((k n+1:ℕ):ℝ))).trans_le
    (inv_length_le_dist_quadraticRingSiteTime hij)
  have hS : Measurable S := (continuous_pi fun _ ↦ continuous_eval_const _).measurable
  have hV : Continuous V := (((continuous_apply i).sub (continuous_apply j)).abs).fun_pow _
  have hMap : μ.map S = ν := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) left (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hPos)
  have hEq (f : C(unitInterval, ℝ)) :
      V (S f) = (Real.sqrt d)^p * normalizedRingGridMassIncrementPow i j p f := by
    change |S f i-S f j|^p = (Real.sqrt d)^p*(|S f i-S f j|^p/(Real.sqrt d)^p)
    field_simp [(Real.sqrt_pos.mpr hd).ne']
  change (∫ x, V x ∂ν) ≤ C*(Real.sqrt d)^p
  rw [← hMap,integral_map hS.aemeasurable hV.aestronglyMeasurable]
  simp_rw [hEq]
  rw [integral_const_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hn i j left).2 (pow_nonneg (Real.sqrt_nonneg _) _)

end NHBandPoisson
