module

public import NHBandPoisson.WindowEigenlineFailureProbability
public import NHBandPoisson.GrowingWindowMeanUpper
public import NHBandPoisson.UnfoldedDiskGeometry

/-! Localization in a local spectral window controls all marked
left and right eigenlines seen in that window. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def periodicMassLocalizedMarks (W L : ℕ) (ε : ℝ) : Set (BandMatrix W L) :=
  if h : L*W≠0 then @localizedLineMarks W L ⟨h⟩ 800000009 ε else univ

theorem periodicMassLocalizedMarks_succ (m n : ℕ) (ε : ℝ) :
    periodicMassLocalizedMarks (m+1) (n+1) ε=
      localizedLineMarks (m+1) (n+1) 800000009 ε := by
  rw [periodicMassLocalizedMarks,dite_eq_left (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)).ne']

theorem measurableSet_periodicMassLocalizedMarks (W L : ℕ) (ε : ℝ) :
    MeasurableSet (periodicMassLocalizedMarks W L ε) := by
  unfold periodicMassLocalizedMarks
  split
  · rename_i h
    exact @measurableSet_localizedLineMarks W L ⟨h⟩ 800000009 ε
  · exact MeasurableSet.univ

def openMassLocalizedMarks (W L : ℕ) (ε : ℝ) : Set (BandMatrix W L) :=
  openLocalizedLineMarks W L 800000009 ε

theorem measurableSet_openMassLocalizedMarks (W L : ℕ) (ε : ℝ) :
    MeasurableSet (openMassLocalizedMarks W L ε) :=
  measurableSet_openLocalizedLineMarks W L 800000009 ε

def BandWindowLocalizationFailureBound
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)) : Prop :=
  ∀ W L : ℕ,1≤W → 4≤L → ∀ (s : ℝ) (z : ℂ) (B : Set ℂ),MeasurableSet B →
    (∀ w,(s:ℂ)*(w-z)∈B → ‖w‖≤1) →
    ∀ ε : ℝ,0<ε → ε<1/2 →
      (μ W L).real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) (M W L ε))≤
        2*ε*(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ W L)

theorem bandWindowLocalizationFailureBound_periodic :
    BandWindowLocalizationFailureBound matrixLaw periodicMassLocalizedMarks := by
  intro W L hW hL
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  intro s z B hB hU ε hε hε'
  rw [periodicMassLocalizedMarks_succ]
  have hMeas := (measurable_id.sub_const z |>.const_mul (s:ℂ)) hB
  exact measureReal_eigenlineWindowFailures_le _ s z hB (measurableSet_localizedLineMarks _ _ _ _)
    hε.le (rightCountingMeasure_localizationFailure_le m n hL hMeas hU hε hε')
    (leftCountingMeasure_localizationFailure_le m n hL hMeas hU hε hε')

theorem bandWindowLocalizationFailureBound_open :
    BandWindowLocalizationFailureBound openMatrixLaw openMassLocalizedMarks := by
  intro W L hW hL
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  intro s z B hB hU ε hε hε'
  have hMeas := (measurable_id.sub_const z |>.const_mul (s:ℂ)) hB
  exact measureReal_eigenlineWindowFailures_le _ s z hB
    (measurableSet_openLocalizedLineMarks _ _ _ _) hε.le
    (openRightCountingMeasure_localizationFailure_le m n hMeas hU hε hε')
    (openLeftCountingMeasure_localizationFailure_le m n hMeas hU hε hε')

def BulkWindowEigenlineLocalization
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∃ C≥0,∃ b>0,∀ᶠ n in atTop,∀ R>0,
      poissonObservationErrorScale (W n) (W n*L n) (R+1)≤b →
      ∀ z∈bulk δ,∀ B⊆closedBall (0:ℂ) R,MeasurableSet B →
        ∀ ε : ℝ,0<ε → ε<1/2 →
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
          (μ (W n) (L n)).real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B)
            (M (W n) (L n) ε))≤C*ε*volume.real B

set_option maxHeartbeats 1400000 in
theorem bulkWindowEigenlineLocalization_of_mean
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)}
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)}
    (hF : BandWindowLocalizationFailureBound μ M)
    (hMean : BulkGrowingWindowMeanUpper μ)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkWindowEigenlineLocalization μ M := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,b,hb,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  let B₀ := min b (min 1 (δ*Real.sqrt c/8))
  have hB₀ : 0<B₀ := lt_min hb (lt_min zero_lt_one (by positivity))
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨2*C,by positivity,B₀,hB₀,?_⟩
  filter_upwards [hMean,hLog.eventually_ge_atTop 1,hN.eventually_ge_atTop 1] with n hMeanN hLog₁ hnN
  intro R hR hSmall z hz B hBR hB ε hε hε' s
  let N := W n*L n
  let T := R+1
  let θ := poissonObservationErrorScale (W n) N T
  have hθb : θ≤b := hSmall.trans (min_le_left _ _)
  have hθ₁ : θ≤1 := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθδ : θ≤δ*Real.sqrt c/8 := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT₁ : 1≤T := by unfold T; linarith
  have hTsmall : T/s≤δ/8 := by
    have h := unfoldedRadius_div_scale_le_observationScale hc (hν _ (hW n) z hz) hT₁ (hW n)
      hnN hLog₁ hθ₁
    exact (h.trans (div_le_div_of_nonneg_right hθδ (Real.sqrt_nonneg _))).trans_eq (by
      field_simp [show Real.sqrt c≠0 by positivity])
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hν _ (hW n) z hz)))
  have hsC : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hNear : ∀ w,(s:ℂ)*(w-z)∈B → ‖w‖≤1 := by
    intro w hw
    let u := (s:ℂ)*(w-z)
    have hu : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hBR hw
    have hSmallU : (‖u‖+0)/s≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right (hu.trans (show R≤T by unfold T; linarith)) hs.le).trans hTsmall
    have hEq : z+u/(s:ℂ)=w := by unfold u; field_simp; ring
    have hBulk := unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hSmallU
      (mem_closedBall_self (by rw [zero_div]))
    rw [hEq] at hBulk
    exact (sq_le_sq₀ (norm_nonneg w) zero_le_one).mp (by
      change ‖w‖^2≤1-δ/2 at hBulk
      linarith only [hBulk,hδ])
  have h := hF (W n) (L n) (hW n) (hL n) s z B hB hNear ε hε hε'
  have hμ := hMeanN R hR hθb z hz B hB hBR
  exact (h.trans (mul_le_mul_of_nonneg_left hμ (by positivity))).trans_eq (by ring)

end NHBandPoisson
