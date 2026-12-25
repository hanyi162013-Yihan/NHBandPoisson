module

public import NHBandPoisson.BandWindowConfiguration
public import NHBandPoisson.PoissonGridCountRate
public import NHBandPoisson.PoissonGridMeshScale

/-! Quantitative Poisson approximation for bounded observables that
are Lipschitz in the locations of the points in a fixed square. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem planarSquare_isBounded (R : ℝ) : Bornology.IsBounded (planarRectangle (-R) R (-R) R) :=
  (isCompact_closedBall (0:ℂ) (2*R)).isBounded.subset planarSquare_subset_closedBall

def BulkSquareObservableGridRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ m : ℕ,0<m → m≤W n*L n →
        ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
          ∀ K≥0,LocationLipschitz.{0} F K →
            let N := W n*L n
            let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
            let Q := planarRectangle (-R) R (-R) R
            |(∫ A,F (scaledBandWindowConfiguration s z Q A) ∂μ (W n) (L n))-
              (∫ p,F p ∂windowLaw Q (planarSquare_isBounded R))|≤
              H*((m:ℝ)/(N:ℝ)+poissonBandwidthRatio (W n) N^(1/4:ℝ)+K/(m:ℝ))

set_option maxHeartbeats 2000000 in
theorem bulkSquareObservableGridRate_of_gridCounts
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCount : BulkGridCountPoissonRate μ) (hMean : UnfoldedWindowMeanLimit μ bulkMeanDensityLimit)
    (hNull : ∀ W L : ℕ,0<W → 0<L → ∀ s>0,∀ z : ℂ,∀ B : Set ℂ,
      MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ W L,scaledBandWindowCount s z B A=0)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkSquareObservableGridRate μ := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hCount⟩ := hCount δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  let Q := planarRectangle (-R) R (-R) R
  let V := volume.real Q
  let D := 2*R*(2*V+1)
  let C := H+D
  have hV : 0≤V := measureReal_nonneg
  have hD : 0≤D := by unfold D; positivity
  have hQ : MeasurableSet Q := measurableSet_planarRectangle _ _ _ _
  have hQb : Bornology.IsBounded Q := planarSquare_isBounded R
  refine ⟨C,add_pos_of_pos_of_nonneg hH hD,?_⟩
  filter_upwards [hCount,hMean δ hδ hδ' W L hW hL hN hScale (2*R) 1
    (by positivity) zero_lt_one] with n hC hM
  intro z hz m hm hmN F hF hFBounds K hK hLip N s Q'
  let B := planarGridCell R m
  let U := ⋃ i,B i
  let ρ := μ (W n) (L n)
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let γ := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let ε := H*((m:ℝ)/(N:ℝ)+γ)
  let r := 2*R/(m:ℝ)
  have hB : ∀ i,MeasurableSet (B i) := measurableSet_planarGridCell R m
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hUQ : U⊆Q := iUnion_subset (planarGridCell_subset_square hR.le hm)
  have hUQae : U=ᵐ[(volume:Measure ℂ)] Q := iUnion_planarGridCell_ae_eq_square hR.le hm
  have hUb := hQb.subset hUQ
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hVar (S : Set ((Fin m×Fin m)→ℕ)) :
      |(ρ.map (fun A i ↦ finitePointWindowCount (X A) (B i))).real S-
        (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤ε := by
    rw [borelWindowCountVectorLaw_planarGridCell hR hm]
    exact hC z hz m hm hmN S
  have hObs := abs_integral_finiteWindowConfiguration_sub_poisson_le_of_counts ρ hX hU hUb hB
    (subset_iUnion B) (pairwise_disjoint_planarGridCell hR.le m) Subset.rfl
    (planarGridCenter R m) (fun _ _ hz ↦ norm_sub_planarGridCenter_le hz) hVar hF hFBounds hLip hK
  let M := ∫ A,(scaledBandWindowCount s z U A:ℝ) ∂ρ
  have hUV : volume.real U=V := congrArg ENNReal.toReal (measure_congr hUQae)
  have hMeanErr : |M-volume.real U|<1 :=
    hM z hz U hU (hUQ.trans planarSquare_subset_closedBall)
  have hMass : M+volume.real U≤2*V+1 := by
    have h := (abs_lt.mp hMeanErr).2
    rw [hUV] at h ⊢
    linarith only [h]
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N from Nat.mul_pos hW₀ hL₀)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  have hDiffNull : volume (Q\U)=0 := (ae_eq_set.mp hUQae).2
  have hA : ∀ᵐ A ∂ρ,scaledBandWindowCount s z (Q\U) A=0 :=
    hNull _ _ hW₀ hL₀ s hs z _ (hQ.diff hU) hDiffNull
  have hObsAE : (fun A ↦ F (scaledBandWindowConfiguration s z U A))=ᵐ[ρ]
      (fun A ↦ F (scaledBandWindowConfiguration s z Q A)) :=
    hA.mono fun A hA ↦ congrArg F (scaledBandWindowConfiguration_eq_of_diffCount_zero s z hU hQ hUQ A hA)
  change |(∫ A,F (scaledBandWindowConfiguration s z U A) ∂ρ)-(∫ p,F p ∂windowLaw U hUb)|≤
    ε+K*r*(M+volume.real U) at hObs
  rw [integral_congr_ae hObsAE,windowLaw_eq_of_ae_eq hUb hQb hUQae] at hObs
  refine hObs.trans ?_
  have hRr : 0≤r := by unfold r; positivity
  have hProduct : K*r*(M+volume.real U)≤D*(K/(m:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hMass (mul_nonneg hK hRr)).trans_eq ?_
    unfold D r
    ring
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ (by omega)) _
  have hSmall : 0≤(m:ℝ)/(N:ℝ)+γ := add_nonneg (by positivity) hγ
  have hKsmall : 0≤K/(m:ℝ) := by positivity
  change ε+K*r*(M+volume.real U)≤C*((m:ℝ)/(N:ℝ)+γ+K/(m:ℝ))
  calc
    _≤H*((m:ℝ)/(N:ℝ)+γ)+D*(K/(m:ℝ)) := add_le_add le_rfl hProduct
    _≤C*((m:ℝ)/(N:ℝ)+γ)+C*(K/(m:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hSmall)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH.le) hKsmall)
    _=_ := (mul_add _ _ _).symm

def BulkSquareObservableQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,
        ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
          ∀ K≥0,LocationLipschitz.{0} F K →
            let N := W n*L n
            let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
            let Q := planarRectangle (-R) R (-R) R
            |(∫ A,F (scaledBandWindowConfiguration s z Q A) ∂μ (W n) (L n))-
              (∫ p,F p ∂windowLaw Q (planarSquare_isBounded R))|≤
              H*(1+K)*poissonBandwidthRatio (W n) N^(1/4:ℝ)

set_option maxHeartbeats 1450000 in
theorem bulkSquareObservableQuarterRootRate_of_gridRate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hGrid : BulkSquareObservableGridRate μ) :
    BulkSquareObservableQuarterRootRate μ := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hGrid⟩ := hGrid δ R hδ hδ' hR W L hW hL hN hScale
  let N (n : ℕ) := W n*L n
  let β (n : ℕ) := poissonBandwidthRatio (W n) (N n)
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨3*H,by positivity,?_⟩
  filter_upwards [hGrid,hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1,
    (tendsto_order.mp hScale).2 1 zero_lt_one] with n hn hN₁ hLog₁ hβ₁
  intro z hz F hF hFBounds K hK hLip N' s Q
  let γ := β n^(1/4:ℝ)
  obtain ⟨m,hm,hmN,hSize,hRes⟩ := exists_poissonGridResolution_le_quarterRoot (hW n) hN₁ hLog₁ hβ₁.le
  have hMesh : K/(m:ℝ)≤K*γ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hRes hK
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hN₁) _
  have hBound : (m:ℝ)/(N n:ℝ)+γ+K/(m:ℝ)≤(3*(1+K))*γ := by
    nlinarith only [hSize,hMesh,mul_nonneg hK hγ]
  have hErr := hn z hz m hm hmN F hF hFBounds K hK hLip
  exact (hErr.trans (mul_le_mul_of_nonneg_left hBound hH.le)).trans_eq (by
    change H*((3*(1+K))*γ)=(3*H)*(1+K)*γ
    ring)

end NHBandPoisson
