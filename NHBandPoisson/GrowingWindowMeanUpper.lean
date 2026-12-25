module

public import NHBandPoisson.SingleCutGrowingWindowFamilyRate

/-! The mean count in an admissible growing observation region
is bounded by a constant times area in both ensembles. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def BulkGrowingWindowMeanUpper (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ C≥0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (R+1)≤a →
        ∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B → B⊆closedBall (0:ℂ) R →
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
          (∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ (W n) (L n))≤C*volume.real B

set_option maxHeartbeats 1700000 in
theorem exists_growing_window_mean_upper_for_cutPair
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ C≥0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
      poissonObservationErrorScale (W n) (W n*L n) (R+1)≤a →
      ∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B → B⊆closedBall (0:ℂ) R →
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
        (∫ A,(scaledBandWindowCount s z B A:ℝ) ∂matrixLaw (W n) (L n))≤C*volume.real B ∧
        (∫ A,(scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw (W n) (L n))≤C*volume.real B := by
  have hWeak := singleCutBandwidthScale_of_poisson hN hScale
  obtain ⟨C,hC,hDensity⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN hWeak
  let a := min 1 (δ*Real.sqrt c/8)
  have ha := lt_min zero_lt_one (show 0<δ*Real.sqrt c/8 by positivity)
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨2*C/c,by positivity,a,ha,?_⟩
  filter_upwards [hDensity,hLog.eventually_ge_atTop 1,hN.eventually_ge_atTop 1] with n hDen hLog₁ hnN
  intro R hR hSmall z hz B hB hBR s
  let N := W n*L n
  let T := R+1
  let θ := poissonObservationErrorScale (W n) N T
  have hT₁ : 1≤T := by unfold T; linarith
  have hθ₁ : θ≤1 := hSmall.trans (min_le_left _ _)
  have hθδ : θ≤δ*Real.sqrt c/8 := hSmall.trans (min_le_right _ _)
  have hTsmall : T/s≤δ/8 := by
    have h := unfoldedRadius_div_scale_le_observationScale hc (hν _ (hW n) z hz) hT₁ (hW n)
      hnN hLog₁ hθ₁
    exact (h.trans (div_le_div_of_nonneg_right hθδ (Real.sqrt_nonneg _))).trans_eq (by
      field_simp [show Real.sqrt c≠0 by positivity])
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hν₀ := hν _ (hW n) z hz
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le hν₀))
  have hsN : c*(N:ℝ)≤s^2 := by
    rw [show s^2=(N:ℝ)*bulkMeanDensityLimit (W n) z from Real.sq_sqrt (mul_nonneg hN₀.le (hc.le.trans hν₀)),
      mul_comm c]
    exact mul_le_mul_of_nonneg_left hν₀ hN₀.le
  have hShift (u : ℂ) (hu : u∈B) : z+u/(s:ℂ)∈bulk (δ/2) := by
    have hu' : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hBR hu
    have hShift' : (‖u‖+0)/s≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right (hu'.trans (show R≤T by unfold T; linarith)) hs.le).trans hTsmall
    exact unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hShift'
      (mem_closedBall_self (by rw [zero_div]))
  have hBoth := integral_cutPair_unfoldedWindowCount_le_density hW₀ hL₀ hc hC hs hsN z hB hBR
    (fun u hu ↦ (hDen _ (hShift u hu)).1) (fun u hu ↦ (hDen _ (hShift u hu)).2)
  let μ := matrixLaw (W n) (L n)
  let μ' := openMatrixLaw (W n) (L n)
  let Z := cutPeriodicWrap (W:=W n) (ℓ:=L n)
  let f (A : BandMatrix (W n) (L n)) := (scaledBandWindowCount s z B A:ℝ)
  have hZ : MeasurePreserving Z μ μ' := measurePreserving_cutPeriodicWrap _ _
  have hf : Integrable f μ := integrable_scaledBandWindowCount_real _ s z hB
  have hf' : Integrable f μ' := integrable_scaledBandWindowCount_real _ s z hB
  have hZf : Integrable (fun A ↦ f (Z A)) μ := hZ.integrable_comp_of_integrable hf'
  have he : (∫ A,f (Z A) ∂μ)=∫ A,f A ∂μ' := by
    rw [← hZ.map_eq,integral_map hZ.measurable.aemeasurable]
    exact hZ.map_eq ▸ hf'.aestronglyMeasurable
  change (∫ A,f A+f (Z A) ∂μ)≤_ at hBoth
  rw [integral_add hf hZf,he] at hBoth
  have hF (A : BandMatrix (W n) (L n)) : 0≤f A := Nat.cast_nonneg _
  exact ⟨(le_add_of_nonneg_right (integral_nonneg hF)).trans hBoth,
    (le_add_of_nonneg_left (integral_nonneg hF)).trans hBoth⟩

theorem bulkGrowingWindowMeanUpper_ring_and_open_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkGrowingWindowMeanUpper matrixLaw ∧ BulkGrowingWindowMeanUpper openMatrixLaw := by
  constructor
  · intro δ hδ hδ' W L hW hL hN hScale
    obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
    obtain ⟨C,hC,a,ha,hMean⟩ := exists_growing_window_mean_upper_for_cutPair
      hδ hδ' hc hν W L hW hL hN hScale
    refine ⟨C,hC,a,ha,hMean.mono ?_⟩
    exact fun n hn R hR hSmall z hz B hB hBR ↦ (hn R hR hSmall z hz B hB hBR).1
  · intro δ hδ hδ' W L hW hL hN hScale
    obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
    obtain ⟨C,hC,a,ha,hMean⟩ := exists_growing_window_mean_upper_for_cutPair
      hδ hδ' hc hν W L hW hL hN hScale
    refine ⟨C,hC,a,ha,hMean.mono ?_⟩
    exact fun n hn R hR hSmall z hz B hB hBR ↦ (hn R hR hSmall z hz B hB hBR).2

end NHBandPoisson
