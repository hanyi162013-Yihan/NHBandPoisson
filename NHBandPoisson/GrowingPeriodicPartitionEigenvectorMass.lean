module

public import NHBandPoisson.PeriodicPartitionWindowMassLimit

/-! The unique high-mass piece statement continues to hold in
admissible growing Poisson windows, with a uniform probability bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_periodicPartitionCollarFraction_le_localizationTolerance
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (P : ∀ n,OpenPathPartition (L n)) (M : ℕ) (hM : ∀ n,Fintype.card (P n).Leaf≤M) :
    let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    ∀ᶠ n in atTop,
      let ε := poissonLocalizationTolerance (W n) (W n*L n)
      let r := periodicLocalizationBlockRadius (W n) ε
      ((cyclicLabelCollar (P n).blockLeaf (2*r)).card:ℝ)/(L n:ℝ)≤
        (M:ℝ)*(4*800000009)*ε := by
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  have hN₁ n : 1<W n*L n :=
    (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
  have hWidth := eventually_poissonLocalizationIntervalFraction_le_bandwidthRatio W L
    hW hL hN hScale (C:=2*800000009) (by positivity)
  filter_upwards [hWidth,eventually_poissonLocalizationTolerance_pow_four W (fun n ↦ W n*L n) hW hN₁ hScale]
    with n hn hPow
  dsimp only
  let ε := poissonLocalizationTolerance (W n) (W n*L n)
  let r := periodicLocalizationBlockRadius (W n) ε
  have hε := poissonLocalizationTolerance_pos_lt_half (hW n) (hN₁ n)
  have hε₃ : ε^3≤1 := by
    have h : ε≤1 := hε.2.le.trans (by norm_num)
    simpa only [one_pow] using pow_le_pow_left₀ hε.1.le h 3
  have hβ : poissonBandwidthRatio (W n) (W n*L n)≤ε := by
    rw [← hPow]
    change ε^4≤ε
    calc
      _=ε*ε^3 := by ring
      _≤ε*1 := mul_le_mul_of_nonneg_left hε₃ hε.1.le
      _=_ := mul_one _
  have hx := periodicPartitionCollarFraction_le (P n) M (hM n) r
  have hq := (poissonLocalizationCollarWidthFraction_le_intervalBound (hW n) (hL n)).trans hn
  refine hx.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  rw [show (2:ℝ)*(2*800000009)=4*800000009 by ring] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left hβ (by norm_num))

def BulkGrowingPeriodicPartitionEigenvectorMass : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (P : ∀ n,OpenPathPartition (L n)) (M : ℕ),(∀ n,Fintype.card (P n).Leaf≤M) →
        ∀ (R : ℕ→ℝ),(∀ n,0<R n) →
          Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0) →
          ∃ C≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ B⊆closedBall (0:ℂ) (R n),MeasurableSet B →
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            let ε := poissonLocalizationTolerance (W n) (W n*L n)
            (matrixLaw (W n) (L n)).real
              (partitionUnitEigenvectorsHighMassEvent (P n) ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) ε)ᶜ≤
              C*poissonObservationErrorScale (W n) (W n*L n) (R n+1)

set_option maxHeartbeats 2200000 in
theorem bulkGrowingPeriodicPartitionEigenvectorMass_of_mean_and_densityLower
    (hMean : BulkGrowingWindowMeanUpper matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkGrowingPeriodicPartitionEigenvectorMass := by
  intro δ hδ hδ' W L hW hL hN hScale P M hM R hR hRad
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let μ n := matrixLaw (W n) (L n)
  let A : ℝ := (M:ℝ)*(4*800000009)
  have hA : 0≤A := by unfold A; positivity
  have hLocal := bulkWindowEigenlineLocalization_of_mean matrixLaw_blockBallWindowLocalizationFailureBound hMean hLower
  obtain ⟨D,hD,hGood⟩ := eventually_poissonWindowEigenlineGoodEvent_compl_le_of_growing
    hLocal (fun _ _ hw ↦ ae_charpoly_separable hw) matrixLaw_map_adjoint hδ hδ' W L hW hL hN hScale R hR hRad
  obtain ⟨C,hC,a,ha,hCbound⟩ := (bulkGrowingWindowPeriodicEigenlineBlockSetBound_of_mean hMean)
    δ hδ hδ' W L hW hL hN hScale
  let E := C*A*Real.pi/(1/4:ℝ)
  have hE : 0≤E := by unfold E; positivity
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  have hFr := eventually_periodicPartitionCollarFraction_le_localizationTolerance W L hW hL hN hScale P M hM
  filter_upwards [hGood,hCbound,hFr,(tendsto_order.mp hRad).2 a ha] with n hn hc hf hSmall
  intro z hz B hBR hB s ε
  let r := periodicLocalizationBlockRadius (W n) ε
  let S := cyclicLabelCollar (P n).blockLeaf (2*r)
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  let θ := poissonObservationErrorScale (W n) (W n*L n) (R n+1)
  have hN₁ : 1<W n*L n :=
    (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
  obtain ⟨hε,hε'⟩ := poissonLocalizationTolerance_pos_lt_half (hW n) hN₁
  have hS := compl_partitionUnitEigenvectorsHighMassEvent_subset (W:=W n) (P n) U hε'
  let T := (eigenlineWindowGoodEvent U (periodicBlockBallLocalizedMarks (W n) (L n) ε))ᶜ
  let V := {B₀ : BandMatrix (W n) (L n) | periodicEigenlineWindowBlockSetFailure U S (1/4) B₀}
  have h₁ : (μ n).real T≤D*θ := hn z hz B hBR hB
  have h₂ : (μ n).real V≤C*(S.card/(L n:ℝ))*volume.real B/(1/4:ℝ) :=
    hc (R n) (hR n) hSmall.le z hz B hB hBR S (1/4) (by norm_num)
  have hArea : volume.real (closedBall (0:ℂ) (R n))=Real.pi*(R n)^2 := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hR n).le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hBarea : volume.real B≤Real.pi*(R n)^2 :=
    (measureReal_mono hBR (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq hArea
  have hFrac : (S.card/(L n:ℝ))≤A*ε := hf
  have hFail : (μ n).real V≤E*θ := by
    calc
      _≤C*(S.card/(L n:ℝ))*volume.real B/(1/4:ℝ) := h₂
      _≤C*(A*ε)*(Real.pi*(R n)^2)/(1/4:ℝ) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hFrac hC) hBarea measureReal_nonneg (by positivity)
      _=E*((R n)^2*ε) := by unfold E; ring
      _≤E*θ := mul_le_mul_of_nonneg_left (radiusSq_mul_poissonLocalizationTolerance_le _ _ (hR n).le) hE
  refine ((measureReal_mono hS (measure_ne_top (μ n) _)).trans (measureReal_union_le T V)).trans ?_
  rw [add_mul]
  exact add_le_add h₁ hFail

end NHBandPoisson
