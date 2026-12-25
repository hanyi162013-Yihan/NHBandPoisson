module

public import NHBandPoisson.GrowingWindowMeanUpper
public import NHBandPoisson.GrowingWindowGridScale
public import NHBandPoisson.BulkBorelWindowObservableRate

/-! Location-sensitive Poisson approximation in observation regions
whose radii, boundaries, and test observables may vary. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

def BulkGrowingBorelWindowObservableRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (2*R+1)≤a →
        ∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,
          B⊆planarRectangle (-R) R (-R) R →
          ∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
            ∀ K≥0,LocationLipschitz.{0} F K →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ (W n) (L n))-
                (∫ p,F p ∂windowLaw B hBb)|≤
                H*(volume.real (thickening (N:ℝ)⁻¹ (frontier B))+
                  (1+K)*poissonObservationErrorScale (W n) N (2*R+1))

set_option maxHeartbeats 2350000 in
theorem bulkGrowingBorelWindowObservableRate_of_counts_and_mean
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hCount : BulkGrowingWindowFamilyPoissonRate.{0} μ) (hMean : BulkGrowingWindowMeanUpper μ)
    (hNull : ∀ W L : ℕ,0<W → 0<L → ∀ s>0,∀ z : ℂ,∀ B : Set ℂ,
      MeasurableSet B → volume B=0 → ∀ᵐ A ∂μ W L,scaledBandWindowCount s z B A=0)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkGrowingBorelWindowObservableRate μ := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hCount⟩ := hCount δ hδ hδ' W L hW hL hN hScale
  obtain ⟨C,hC,b,hb,hMean⟩ := hMean δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  let D := 8*(C+1)
  let A := 33*H+D
  let t := min 1 (min a b)
  have hD : 0<D := by unfold D; positivity
  have hA : 0<A := by unfold A; positivity
  have ht : 0<t := lt_min zero_lt_one (lt_min ha hb)
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨A,hA,t,ht,?_⟩
  filter_upwards [hCount,hMean,hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1] with n hCnt hMeanN hnN hLog₁
  intro R hR hSmall z hz B hB hBb hBR F hF hFBounds K hK hLip N s
  let r := (N:ℝ)⁻¹
  let θ := poissonObservationErrorScale (W n) N (2*R+1)
  let U := volume.real (thickening r (frontier B))
  let ρ := μ (W n) (L n)
  let ε := H*(U+33*θ)
  have hθ₁ : θ≤1 := hSmall.trans (min_le_left _ _)
  have hθa : θ≤a := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθb : θ≤b := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg _ _ (by positivity)
  have hU : 0≤U := measureReal_nonneg
  obtain ⟨m,hm,hmN,hMesh,hRadius⟩ := exists_growingWindowGridResolution_le_observationScale
    (hW n) hnN hLog₁ hR.le hθ₁
  let P (i : Fin m×Fin m) := B∩planarGridCell R m i
  let Q := ⋃ i,P i
  have hP (i : Fin m×Fin m) : MeasurableSet (P i) := hB.inter (measurableSet_planarGridCell R m i)
  have hPB (i : Fin m×Fin m) : P i⊆B := inter_subset_left
  have hBClosed : B⊆closedBall (0:ℂ) (2*R) := hBR.trans planarSquare_subset_closedBall
  have hDis : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := fun _ _ hij ↦
    (pairwise_disjoint_planarGridCell hR.le m hij).mono inter_subset_right inter_subset_right
  have hCover : Q=ᵐ[(volume:Measure ℂ)] B := iUnion_inter_planarGridCell_ae_eq hR.le hm hBR
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N from Nat.mul_pos hW₀ hL₀)
  have hr : 0≤r := inv_nonneg.mpr hN₀.le
  have hmr : (m:ℝ)*r≤1 := by
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hN₀).mpr (by exact_mod_cast hmN)
  have hFarea := volumeReal_windowFrontierUnion_inter_grid_le hR.le hr hm hmr hBR
  have hFront : volume.real (windowFrontierUnion r P)≤U+32*θ := by
    change volume.real (windowFrontierUnion r P)≤_
    have hMesh' : (1+R)*((m:ℝ)*r)≤2*θ := by simpa only [r,← div_eq_mul_inv] using hMesh
    calc
      _≤U+16*(R+1)*((m:ℝ)*r) := hFarea
      _=U+16*((1+R)*((m:ℝ)*r)) := by ring
      _≤U+16*(2*θ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hMesh' (by norm_num))
      _=_ := by ring
  have hVar (S : Set ((Fin m×Fin m)→ℕ)) :
      |(scaledBandWindowCountVectorLaw ρ s z P).real S-
        (PlanarPoissonSample.borelWindowCountVectorLaw P).real S|≤ε := by
    refine (hCnt (2*R) (by positivity) hθa z hz (Fin m×Fin m) P hP (fun i ↦ (hPB i).trans hBClosed) S).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add hFront le_rfl) hH.le).trans_eq (by unfold ε; ring)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hLower _ (hW n) z hz)))
  have hAvoid : ∀ᵐ X ∂ρ,scaledBandWindowCount s z (B\Q) X=0 :=
    hNull _ _ hW₀ hL₀ s hs z _ (hB.diff (MeasurableSet.iUnion hP)) (ae_eq_set.mp hCover).2
  have hObs := abs_integral_scaledBandWindowConfiguration_sub_poisson_le_of_counts
    ρ s z hB hBb hP hPB hDis hCover hAvoid (planarGridCenter R m)
    (show 0≤2*R/(m:ℝ) by positivity) (fun _ _ hu ↦ norm_sub_planarGridCenter_le hu.2)
    hVar hF hFBounds hLip hK
  let E := ∫ X,(scaledBandWindowCount s z B X:ℝ) ∂ρ
  have hMass : E≤C*volume.real B := hMeanN (2*R) (by positivity) hθb z hz B hB hBClosed
  have hVol : volume.real B≤4*R^2 := by
    have hQFin : volume (planarRectangle (-R) R (-R) R)≠∞ :=
      ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R)).measure_lt_top.ne
        (measure_mono planarSquare_subset_closedBall)
    refine (measureReal_mono hBR hQFin).trans_eq ?_
    have hSide : -R≤R := by linarith
    rw [measureReal_def,volume_planarRectangle hSide hSide,ENNReal.toReal_ofReal (by positivity)]
    ring
  have hVolMass : E+volume.real B≤(C+1)*(4*R^2) := by
    calc
      _≤C*volume.real B+volume.real B := add_le_add hMass le_rfl
      _=(C+1)*volume.real B := by ring
      _≤_ := mul_le_mul_of_nonneg_left hVol (by positivity)
  have hTerm : K*(2*R/(m:ℝ))*(E+volume.real B)≤D*K*θ := by
    calc
      _≤K*(2*R/(m:ℝ))*((C+1)*(4*R^2)) := mul_le_mul_of_nonneg_left hVolMass (by positivity)
      _=D*K*(R^3/(m:ℝ)) := by unfold D; ring
      _≤_ := mul_le_mul_of_nonneg_left hRadius (by positivity)
  refine hObs.trans ?_
  change ε+K*(2*R/(m:ℝ))*(E+volume.real B)≤A*(U+(1+K)*θ)
  have hHA : H≤A := by unfold A; linarith only [hH,hD]
  have hHA' : 33*H≤A := by unfold A; linarith only [hD]
  have hDA : D≤A := by unfold A; linarith only [hH]
  calc
    _≤ε+D*K*θ := add_le_add le_rfl hTerm
    _=H*U+(33*H)*θ+D*(K*θ) := by unfold ε; ring
    _≤A*U+A*θ+A*(K*θ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hHA hU) (mul_le_mul_of_nonneg_right hHA' hθ₀))
        (mul_le_mul_of_nonneg_right hDA (mul_nonneg hK hθ₀))
    _=_ := by ring

def BulkGrowingSquareObservableRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (2*R+1)≤a →
        ∀ z∈bulk δ,∀ (F : PlanarVagueMeasure→ℝ),Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) →
          ∀ K≥0,LocationLipschitz.{0} F K →
            let N := W n*L n
            let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
            let Q := planarRectangle (-R) R (-R) R
            |(∫ A,F (scaledBandWindowConfiguration s z Q A) ∂μ (W n) (L n))-
              (∫ p,F p ∂windowLaw Q (planarSquare_isBounded R))|≤
              H*(1+K)*poissonObservationErrorScale (W n) N (2*R+1)

theorem bulkGrowingSquareObservableRate_of_borelWindowRate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hRate : BulkGrowingBorelWindowObservableRate μ) :
    BulkGrowingSquareObservableRate μ := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨33*H,by positivity,min a 1,lt_min ha zero_lt_one,?_⟩
  filter_upwards [hRate,hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1]
    with n hn hnN hLog₁
  intro R hR hSmall z hz F hF hBounds K hK hLip N s Q
  let r := (N:ℝ)⁻¹
  let θ := poissonObservationErrorScale (W n) N (2*R+1)
  have hNr : (1:ℝ)≤N := by exact_mod_cast hnN
  have hr : 0≤r := inv_nonneg.mpr (zero_le_one.trans hNr)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hNr
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg _ _ (by positivity)
  have hSide : -R≤R := by linarith
  have hArea : volume.real (thickening r (frontier Q))≤4*r*((R-(-R))+(R-(-R))+4*r) := by
    simpa [Q,rotation_apply] using volumeReal_thickening_frontier_rotatedRectangle_le (1:Circle) hSide hSide hr
  obtain ⟨m,hm,_,hMesh,_⟩ := exists_growingWindowGridResolution_le_observationScale
    (hW n) hnN hLog₁ hR.le (hSmall.trans (min_le_right _ _))
  have hmr : r≤(m:ℝ)/(N:ℝ) := by
    rw [show r=1/(N:ℝ) from (one_div _).symm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (zero_le_one.trans hNr)
  have hLayer : volume.real (thickening r (frontier Q))≤32*θ := by
    calc
      _≤4*r*((R-(-R))+(R-(-R))+4*r) := hArea
      _≤4*r*((R-(-R))+(R-(-R))+4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hr₁]) (by positivity)
      _=16*((1+R)*r) := by ring
      _≤16*(2*θ) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hmr (by positivity)).trans hMesh) (by norm_num)
      _=_ := by ring
  refine (hn R hR (hSmall.trans (min_le_left _ _)) z hz Q
    (measurableSet_planarRectangle _ _ _ _) (planarSquare_isBounded R) Subset.rfl F hF hBounds K hK hLip).trans ?_
  change H*(volume.real (thickening r (frontier Q))+(1+K)*θ)≤(33*H)*(1+K)*θ
  have hNum : volume.real (thickening r (frontier Q))+(1+K)*θ≤33*(1+K)*θ := by
    nlinarith only [hLayer,mul_nonneg hK hθ₀]
  exact (mul_le_mul_of_nonneg_left hNum hH.le).trans_eq (by ring)

theorem tendsto_growingBorelWindowObservableError_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hRate : BulkGrowingBorelWindowObservableRate μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ→ℝ) (hR : ∀ n,0<R n)
    (B : ℕ→Set ℂ) (hB : ∀ n,MeasurableSet (B n)) (hBb : ∀ n,Bornology.IsBounded (B n))
    (hBR : ∀ n,B n⊆planarRectangle (-(R n)) (R n) (-(R n)) (R n))
    (hFrontier : Tendsto (fun n ↦ volume.real (thickening (((W n*L n:ℕ):ℝ)⁻¹) (frontier (B n))))
      atTop (𝓝 0))
    (F : ℕ→PlanarVagueMeasure→ℝ) (hF : ∀ n,Measurable (F n)) (hBounds : ∀ n p,F n p∈Icc (0:ℝ) 1)
    (K : ℕ→ℝ) (hK : ∀ n,0≤K n) (hLip : ∀ n,LocationLipschitz.{0} (F n) (K n))
    (hGrowth : Tendsto (fun n ↦ (1+K n)*poissonObservationErrorScale (W n) (W n*L n) (2*R n+1))
      atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      |(∫ A,F n (scaledBandWindowConfiguration s (z n) (B n) A) ∂μ (W n) (L n))-
        (∫ p,F n p ∂windowLaw (B n) (hBb n))|) atTop (𝓝 0) := by
  obtain ⟨H,_,a,ha,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  let θ (n : ℕ) := poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)
  have hθ₀ (n : ℕ) : 0≤θ n := poissonObservationErrorScale_nonneg _ _
    (by have hn := hR n; positivity)
  have hθ : Tendsto θ atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall hθ₀)
    (Eventually.of_forall fun n ↦ le_mul_of_one_le_left (hθ₀ n) (by linarith only [hK n])) hGrowth
  have hUpper : Tendsto (fun n ↦ H*(volume.real
    (thickening (((W n*L n:ℕ):ℝ)⁻¹) (frontier (B n)))+(1+K n)*θ n)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hFrontier.add hGrowth).const_mul H
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hUpper
  filter_upwards [hRate,(tendsto_order.mp hθ).2 a ha] with n hn hSmall
  exact hn (R n) (hR n) hSmall.le (z n) (hz n) (B n) (hB n) (hBb n) (hBR n)
    (F n) (hF n) (hBounds n) (K n) (hK n) (hLip n)

end NHBandPoisson
