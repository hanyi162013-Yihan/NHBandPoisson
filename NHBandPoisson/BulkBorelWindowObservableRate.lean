module

public import NHBandPoisson.BandWindowObservablePartitionBound
public import NHBandPoisson.BulkSquareObservablePoissonRate
public import NHBandPoisson.GridInsideBorelWindow
public import NHBandPoisson.PoissonGridMeshScale

/-! Quantitative approximation for location-sensitive observables
inside an arbitrary bounded Borel window. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

def BulkBorelWindowObservableGridRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ m : ℕ,0<m → m≤W n*L n →
        ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆planarRectangle (-R) R (-R) R →
          ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
            ∀ K≥0,LocationLipschitz.{0} F K →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ (W n) (L n))-
                (∫ p,F p ∂windowLaw B hBb)|≤
                H*(volume.real (thickening (N:ℝ)⁻¹ (frontier B))+
                  (m:ℝ)/(N:ℝ)+poissonBandwidthRatio (W n) N^(1/4:ℝ)+K/(m:ℝ))

set_option maxHeartbeats 2200000 in
theorem bulkBorelWindowObservableGridRate_of_uniformCounts
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCount : BulkUniformWindowFamilyPoissonRate.{0} μ)
    (hMean : UnfoldedWindowMeanLimit μ bulkMeanDensityLimit)
    (hNull : ∀ W L : ℕ,0<W → 0<L → ∀ s>0,∀ z : ℂ,∀ B : Set ℂ,
      MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ W L,scaledBandWindowCount s z B A=0)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkBorelWindowObservableGridRate μ := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hCount⟩ := hCount δ (2*R) hδ hδ' (by positivity) W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  let Q := planarRectangle (-R) R (-R) R
  let V := volume.real Q
  let G := 16*(R+1)
  let D := 2*R*(2*V+1)
  let C := H*(G+1)+D
  have hV : 0≤V := measureReal_nonneg
  have hG : 0≤G := by unfold G; positivity
  have hD : 0≤D := by unfold D; positivity
  have hHC : H≤C := by
    unfold C
    nlinarith only [mul_nonneg hH.le hG,hD]
  have hGC : H*G≤C := by
    unfold C
    nlinarith only [hH.le,hD]
  have hDC : D≤C := by
    unfold C
    exact le_add_of_nonneg_left (mul_nonneg hH.le (by positivity))
  refine ⟨C,hH.trans_le hHC,?_⟩
  filter_upwards [hCount,hMean δ hδ hδ' W L hW hL hN hScale (2*R) 1
    (by positivity) zero_lt_one] with n hCnt hMeanN
  intro z hz m hm hmN B hB hBb hBQ F hF hFBounds K hK hLip N s
  let P (i : Fin m×Fin m) := B∩planarGridCell R m i
  let U := ⋃ i,P i
  let ρ := μ (W n) (L n)
  let r := (N:ℝ)⁻¹
  let γ := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let A := volume.real (thickening r (frontier B))
  let x := (m:ℝ)/(N:ℝ)
  let ε := H*(A+G*x+γ)
  have hP (i : Fin m×Fin m) : MeasurableSet (P i) := hB.inter (measurableSet_planarGridCell R m i)
  have hPB (i : Fin m×Fin m) : P i⊆B := inter_subset_left
  have hPR (i : Fin m×Fin m) : P i⊆closedBall (0:ℂ) (2*R) :=
    inter_subset_right.trans (planarGridCell_subset_closedBall hR.le hm i)
  have hDis : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := fun _ _ hij ↦
    (pairwise_disjoint_planarGridCell hR.le m hij).mono inter_subset_right inter_subset_right
  have hCover : U=ᵐ[(volume:Measure ℂ)] B := iUnion_inter_planarGridCell_ae_eq hR.le hm hBQ
  have hNullDiff : volume (B\U)=0 := (ae_eq_set.mp hCover).2
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N from Nat.mul_pos hW₀ hL₀)
  have hr : 0≤r := inv_nonneg.mpr hN₀.le
  have hmr : (m:ℝ)*r≤1 := by
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hN₀).mpr (by exact_mod_cast hmN)
  have hArea := volumeReal_windowFrontierUnion_inter_grid_le hR.le hr hm hmr hBQ
  have hVar (S : Set ((Fin m×Fin m)→ℕ)) :
      |(scaledBandWindowCountVectorLaw ρ s z P).real S-
        (PlanarPoissonSample.borelWindowCountVectorLaw P).real S|≤ε := by
    refine (hCnt z hz (Fin m×Fin m) P hP hPR S).trans ?_
    apply mul_le_mul_of_nonneg_left _ hH.le
    change volume.real (windowFrontierUnion r P)+γ≤A+G*x+γ
    refine add_le_add ?_ le_rfl
    exact hArea.trans_eq (by unfold x r; rw [div_eq_mul_inv])
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  have hAvoid : ∀ᵐ M ∂ρ,scaledBandWindowCount s z (B\U) M=0 :=
    hNull _ _ hW₀ hL₀ s hs z _ (hB.diff (MeasurableSet.iUnion hP)) hNullDiff
  have hObs := abs_integral_scaledBandWindowConfiguration_sub_poisson_le_of_counts
    ρ s z hB hBb hP hPB hDis hCover hAvoid (planarGridCenter R m)
    (show 0≤2*R/(m:ℝ) by positivity) (fun _ _ hu ↦ norm_sub_planarGridCenter_le hu.2)
    hVar hF hFBounds hLip hK
  let M := ∫ M,(scaledBandWindowCount s z B M:ℝ) ∂ρ
  have hMeanErr : |M-volume.real B|<1 := hMeanN z hz B hB (hBQ.trans planarSquare_subset_closedBall)
  have hVB : volume.real B≤V := measureReal_mono hBQ
    (ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R)).measure_lt_top.ne
      (measure_mono planarSquare_subset_closedBall))
  have hMass : M+volume.real B≤2*V+1 := by linarith only [(abs_lt.mp hMeanErr).2,hVB]
  have hTerm : K*(2*R/(m:ℝ))*(M+volume.real B)≤D*(K/(m:ℝ)) :=
    (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by unfold D; ring)
  have hA : 0≤A := measureReal_nonneg
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ (by omega)) _
  have hX : 0≤x := by unfold x; positivity
  have hKx : 0≤K/(m:ℝ) := by positivity
  refine hObs.trans ?_
  change ε+K*(2*R/(m:ℝ))*(M+volume.real B)≤C*(A+x+γ+K/(m:ℝ))
  calc
    _≤ε+D*(K/(m:ℝ)) := add_le_add le_rfl hTerm
    _=H*(A+γ)+(H*G)*x+D*(K/(m:ℝ)) := by unfold ε; ring
    _≤C*(A+γ)+C*x+C*(K/(m:ℝ)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hHC (add_nonneg hA hγ))
        (mul_le_mul_of_nonneg_right hGC hX)) (mul_le_mul_of_nonneg_right hDC hKx)
    _=_ := by ring

def BulkBorelWindowObservableQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,
        ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆planarRectangle (-R) R (-R) R →
          ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
            ∀ K≥0,LocationLipschitz.{0} F K →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ (W n) (L n))-
                (∫ p,F p ∂windowLaw B hBb)|≤
                H*(volume.real (thickening (N:ℝ)⁻¹ (frontier B))+
                  (1+K)*poissonBandwidthRatio (W n) N^(1/4:ℝ))

theorem bulkBorelWindowObservableQuarterRootRate_of_gridRate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hGrid : BulkBorelWindowObservableGridRate μ) :
    BulkBorelWindowObservableQuarterRootRate μ := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨H,hH,hGrid⟩ := hGrid δ R hδ hδ' hR W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨3*H,by positivity,?_⟩
  filter_upwards [hGrid,hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1,
    (tendsto_order.mp hScale).2 1 zero_lt_one] with n hn hN₁ hLog₁ hβ₁
  intro z hz B hB hBb hBR F hF hBounds K hK hLip N s
  let γ := poissonBandwidthRatio (W n) N^(1/4:ℝ)
  let A := volume.real (thickening (N:ℝ)⁻¹ (frontier B))
  obtain ⟨m,hm,hmN,hSize,hRes⟩ := exists_poissonGridResolution_le_quarterRoot (hW n) hN₁ hLog₁ hβ₁.le
  have hKRes : K/(m:ℝ)≤K*γ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hRes hK
  have hγ : 0≤γ := Real.rpow_nonneg (poissonBandwidthRatio_nonneg _ hN₁) _
  have hA : 0≤A := measureReal_nonneg
  refine (hn z hz m hm hmN B hB hBb hBR F hF hBounds K hK hLip).trans ?_
  change H*(A+(m:ℝ)/(N:ℝ)+γ+K/(m:ℝ))≤(3*H)*(A+(1+K)*γ)
  have hNum : A+(m:ℝ)/(N:ℝ)+γ+K/(m:ℝ)≤3*(A+(1+K)*γ) := by
    nlinarith only [hSize,hKRes,hA,mul_nonneg hK hγ]
  exact (mul_le_mul_of_nonneg_left hNum hH.le).trans_eq (by ring)

def BulkRegularWindowObservableQuarterRootRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R P : ℝ,0<δ → δ<1 → 0<R → 0≤P →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,
        ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,B⊆planarRectangle (-R) R (-R) R →
          (∀ r∈Ioc (0:ℝ) 1,volume.real (thickening r (frontier B))≤P*r) →
          ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
            ∀ K≥0,LocationLipschitz.{0} F K →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ (W n) (L n))-
                (∫ p,F p ∂windowLaw B hBb)|≤
                H*(1+K)*poissonBandwidthRatio (W n) N^(1/4:ℝ)

theorem bulkRegularWindowObservableQuarterRootRate_of_boundaryRate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hRate : BulkBorelWindowObservableQuarterRootRate μ) :
    BulkRegularWindowObservableQuarterRootRate μ := by
  intro δ R P hδ hδ' hR hP W L hW hL hN hScale
  obtain ⟨H,hH,hRate⟩ := hRate δ R hδ hδ' hR W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨H*(1+P),by positivity,?_⟩
  filter_upwards [hRate,hN.eventually_ge_atTop 4,hLog.eventually_ge_atTop 1,
    (tendsto_order.mp hScale).2 1 zero_lt_one] with n hn hN₄ hLog₁ hβ₁
  intro z hz B hB hBb hBR hFrontier F hF hBounds K hK hLip N s
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N
  let γ := β^(1/4:ℝ)
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ (by omega)
  have hγ₀ : 0≤γ := Real.rpow_nonneg hβ₀ _
  have hr : r∈Ioc (0:ℝ) 1 := by
    have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le hN₁),inv_le_one_of_one_le₀ hN₁⟩
  have hInv : r≤β := (poissonPathErrors_le_bandwidthRatio (a:=1) (c:=1) (R:=0)
    zero_le_one zero_lt_one le_rfl (hW n) hN₄ hLog₁).2.2.2
  have hrγ : r≤γ := by
    unfold γ
    rw [← sqrt_sqrt_eq_rpow_quarter hβ₀]
    exact hInv.trans (roots_le_quarterRoot hβ₀ hβ₁.le).1
  have hFront := (hFrontier r hr).trans (mul_le_mul_of_nonneg_left hrγ hP)
  refine (hn z hz B hB hBb hBR F hF hBounds K hK hLip).trans ?_
  change H*(volume.real (thickening r (frontier B))+(1+K)*γ)≤H*(1+P)*(1+K)*γ
  have hNum : volume.real (thickening r (frontier B))+(1+K)*γ≤(1+P)*(1+K)*γ := by
    nlinarith only [hFront,mul_nonneg hP (mul_nonneg hK hγ₀)]
  exact (mul_le_mul_of_nonneg_left hNum hH.le).trans_eq (by ring)

end NHBandPoisson
