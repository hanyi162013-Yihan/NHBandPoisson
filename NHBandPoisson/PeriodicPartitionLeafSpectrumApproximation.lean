module

public import NHBandPoisson.PeriodicPartitionLeafResidual
public import NHBandPoisson.PeriodicPartitionLeafApproximationScale
public import NHBandPoisson.PartitionLeafResolventAreaControl
public import NHBandPoisson.PeriodicMatrixEntryControl

/-! For the actual cut-path matrices, every piece carrying most of a
periodic eigenvector's mass has an eigenvalue close to its eigenvalue. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

def periodicLeafSpectrumNearEvent (P : OpenPathPartition L) (U : Set ℂ) (r : ℝ) :
    Set (BandMatrix W L) :=
  {A | ∀ w∈U,∀ v : BandVector W L,totalMass v=1 →
    (RightEigenpair A w v ∨ LeftEigenpair A w v) →
    ∀ i : P.Leaf,1/2≤(∑ b∈P.leafBlocks i,blockMass v b) →
      ∃ u∈closedBall w r,(P.leafMatrix (cutPeriodicWrap A) i).charpoly.IsRoot u}

def BulkPeriodicPartitionLeafSpectrumApproximation : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (P : ∀ n,OpenPathPartition (L n)) (M : ℕ),(∀ n,Fintype.card (P n).Leaf≤M) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
            ∀ η : ℝ,0<η →
              let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
              Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
                (periodicLeafSpectrumNearEvent (P n) (U n) (η/s n))ᶜ) atTop (𝓝 0)

set_option maxHeartbeats 2200000 in
theorem bulkPeriodicPartitionLeafSpectrumApproximation_of_cut_entries_and_densityLower
    (hEntry : BulkPeriodicCutEigenvectorEntryLimit)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicPartitionLeafSpectrumApproximation := by
  intro δ hδ hδ' W L hW hL hN hScale P M hM z hz B hB hBb η hη
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let W₀ n : 0<W n := hW n
  let L₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  obtain ⟨D,hD,hUpper⟩ := eventually_bulkMeanDensityLimit_le_const hδ hδ' W L hW hL hN hScale
  obtain ⟨p,hp,_,C,hC,hMoment⟩ := exists_openResolventSquareMassPower_poly
    (by positivity : 0<δ/2) (by linarith : δ/2≤1)
  let K := 6+11/p
  have hK : 0<K := by dsimp [K]; positivity
  let N n : ℝ := ((W n*L n:ℕ):ℝ)
  let μ n := matrixLaw (W n) (L n)
  let s n := Real.sqrt (N n*bulkMeanDensityLimit (W n) (z n))
  let unfoldMap n (w : ℂ) : ℂ := (s n:ℂ)*(w-z n)
  let U n := unfoldMap n ⁻¹' B
  let V n := unfoldMap n ⁻¹' closedBall (0:ℂ) (R+η)
  let r n := η/s n
  let t n := (N n)^(-K)
  let F n := (cutUnitEigenvectorEntryEvent (W:=W n) (P n).periodicCutEdges (U n) (t n))ᶜ
  let G n := {A : BandMatrix (W n) (L n) | ∃ x y : Site (W n) (L n),(N n)^2<‖A x y‖}
  let J n := {A : BandMatrix (W n) (L n) | ∃ i : (P n).Leaf,
    ENNReal.ofReal ((N n)^19)<openResolventArea p (V n) ((P n).leafMatrix (cutPeriodicWrap A) i)}
  have hF : Tendsto (fun n ↦ (μ n).real (F n)) atTop (𝓝 0) :=
    hEntry δ hδ hδ' W L hW hL hN hScale (fun n ↦ (P n).periodicCutEdges) (M+1)
      (fun n ↦ (P n).card_periodicCutEdges_le.trans (Nat.add_le_add_right (hM n) 1)) z hz B hB hBb K hK
  have hRN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hInv : Tendsto (fun n ↦ ((N n)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hRN)
  have hError : Tendsto (fun n ↦ (μ n).real (F n)+
      (2/(N n)^2+(M:ℝ)*(C*Real.pi/(N n)^2))) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa only [mul_zero,add_zero] using hF.add ((hInv.const_mul 2).add
      ((hInv.const_mul (C*Real.pi)).const_mul (M:ℝ)))
  have hBulk := unfolded_preimage_subset_bulk_eventually hδ hδ'.le hc W L hN z hz
    (fun n ↦ hν (W n) (hW n) _ (hz n)) (R+η)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hError
  filter_upwards [hUpper,hBulk,hRN.eventually_ge_atTop 2,hRN.eventually_ge_atTop D,
    hRN.eventually_ge_atTop (1/(3*Real.pi*η^2/8))] with n hnDen hnBulk hn₂ hnD hnη
  let T := (N n)^(11/p)
  have hN₀ : 0<N n := lt_of_lt_of_le (by norm_num) hn₂
  have hνn : 0<bulkMeanDensityLimit (W n) (z n) := hc.trans_le (hν _ (hW n) _ (hz n))
  have hs : 0<s n := Real.sqrt_pos.mpr (mul_pos hN₀ hνn)
  have hsN : s n≤N n := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((hnDen (z n) (hz n)).trans hnD) hN₀.le)).trans_eq ?_
    rw [← pow_two,Real.sqrt_sq hN₀.le]
  have hThreshold : (N n)^19≤(3*Real.pi*(r n)^2/8)*T^(2*p) :=
    threshold_le_fractionalDiskConstant hp hη hs hsN hnη
  have hr : 0<r n := div_pos hη hs
  have hT : 0≤T := Real.rpow_nonneg hN₀.le _
  let Bad := (periodicLeafSpectrumNearEvent (W:=W n) (P n) (U n) (r n))ᶜ
  have hA : ∀ᵐ A ∂μ n,A∈Bad → A∈F n∪(G n∪J n) := by
    filter_upwards [ae_matrixLaw_band_supported (W n) (L n)] with A hBand hBad
    by_contra hOut
    have hFgood : A∉F n := (not_or.mp hOut).1
    have hGgood : A∉G n := (not_or.mp (not_or.mp hOut).2).1
    have hJgood : A∉J n := (not_or.mp (not_or.mp hOut).2).2
    have hCut : A∈cutUnitEigenvectorEntryEvent (P n).periodicCutEdges (U n) (t n) := not_not.mp hFgood
    apply hBad
    intro w hw v hv hPair i hi
    let A' := (P n).leafMatrix (cutPeriodicWrap A) i
    let v' := (P n).leafRestriction i v
    let H : ℝ := ((W n*(P n).leafLength i:ℕ):ℝ)
    have hA' : openResolventArea p (V n) A'≤ENNReal.ofReal ((3*Real.pi*(r n)^2/8)*T^(2*p)) := by
      refine (le_of_not_gt (fun h ↦ hJgood ⟨i,h⟩)).trans (ENNReal.ofReal_le_ofReal hThreshold)
    have hEnt (x y : Site (W n) (L n)) : ‖A x y‖≤(N n)^2 := le_of_not_gt fun h ↦ hGgood ⟨x,y,h⟩
    have hV (y : Site (W n) (L n)) (hy : y.1∈cyclicEdgeCollar (P n).periodicCutEdges 1) :
        ‖v y‖≤t n := hCut w hw v hv hPair y hy
    have hSub : ball w (r n)⊆V n := ball_unfolded_subset_preimage_closedBall hs (hBR hw)
    have hSize : H≤N n := by
      change ((W n*(P n).leafLength i:ℕ):ℝ)≤((W n*L n:ℕ):ℝ)
      exact_mod_cast Nat.mul_le_mul_left (W n)
        ((Nat.le_add_left _ _).trans ((P n).leafStart_add_leafLength_le i))
    have hMass : H*(H*(T*(N n*((N n)^2*t n))))^2<totalMass v' := by
      refine (leafResidual_polynomial_scale hn₂ (by dsimp [H]; positivity) hSize).trans_le ?_
      simpa only [v',OpenPathPartition.totalMass_leafRestriction] using hi
    refine exists_root_in_closedBall_of_small_residual hp A' hr hT hSub hA' ?_ hMass
    rcases hPair with hR | hL
    · exact Or.inl ((P n).leafResidual_bound_of_rightEigenpair A w v i hBand hR
        (sq_nonneg _) (Real.rpow_nonneg hN₀.le _) hEnt hV)
    · exact Or.inr ((P n).leafResidual_bound_of_leftEigenpair A w v i hBand hL
        (sq_nonneg _) (Real.rpow_nonneg hN₀.le _) hEnt hV)
  have hVmeas : MeasurableSet (V n) := isClosed_closedBall.measurableSet.preimage
    (by show Measurable (fun w : ℂ ↦ (s n:ℂ)*(w-z n)); fun_prop)
  have hG : (μ n).real (G n)≤2/(N n)^2 := measureReal_matrixLaw_large_entry_le (W₀ n) (L₀ n)
  have hJ : (μ n).real (J n)≤(M:ℝ)*(C*Real.pi/(N n)^2) := by
    refine (measureReal_periodicLeafResolventArea_bad_le (P n) (by positivity) (zero_le_one.trans hC)
      (W₀ n) (L₀ n) hnBulk hVmeas (fun ℓ ↦ hMoment (W n) ℓ (W₀ n))).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM n) (by positivity)
  refine (ENNReal.toReal_mono (measure_ne_top (μ n) _) (measure_mono_ae hA)).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add hG hJ)))

end NHBandPoisson
