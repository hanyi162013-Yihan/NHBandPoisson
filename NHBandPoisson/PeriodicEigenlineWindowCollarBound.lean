module

public import NHBandPoisson.PeriodicEigenlineWindowBlockSet
public import NHBandPoisson.GrowingWindowMeanUpper
public import NHBandPoisson.PointwiseSpectralAdjoint
public import NHBandPoisson.SingleCutRectangleLimit

/-! A small set of blocks contains little mass from every left and
right eigenline in an admissible Poisson window, with an explicit
probability bound proportional to the fraction of blocks. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped BigOperators Matrix ENNReal Topology ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def leftWindowEigenvectorBlockSetMassGT (U : Set ℂ) (S : Finset (Fin L)) (ε : ℝ)
    (A : BandMatrix W L) : Prop :=
  ∃ z∈U,∃ v : BandVector W L,totalMass v=1 ∧ LeftEigenpair A z v ∧ ε<∑ b∈S,blockMass v b

theorem leftWindowEigenvectorBlockSetMassGT_iff_adjoint
    (U : Set ℂ) (S : Finset (Fin L)) (ε : ℝ) (A : BandMatrix W L) :
    leftWindowEigenvectorBlockSetMassGT U S ε A ↔
      rightWindowEigenvectorBlockSetMassGT (Complex.conjCLE ⁻¹' U) S ε Aᴴ := by
  constructor
  · rintro ⟨z,hz,v,hv,hPair,hMass⟩
    refine ⟨Complex.conjCLE z,?_,v,hv,hPair,hMass⟩
    simpa only [mem_preimage,Complex.conjCLE_apply,starRingEnd_apply,star_star] using hz
  · rintro ⟨z,hz,v,hv,hPair,hMass⟩
    refine ⟨Complex.conjCLE z,hz,v,hv,?_,hMass⟩
    change RightEigenpair Aᴴ (Complex.conjCLE (Complex.conjCLE z)) v
    simpa only [Complex.conjCLE_apply,starRingEnd_apply,star_star] using hPair

theorem integral_eigenvalueCountIn_conj_preimage_eq (U : Set ℂ) (hU : MeasurableSet U) :
    (∫ A : BandMatrix W L,(eigenvalueCountIn A (Complex.conjCLE ⁻¹' U):ℝ) ∂matrixLaw W L)=
      ∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂matrixLaw W L := by
  let μ := matrixLaw W L
  let D := Complex.conjCLE ⁻¹' U
  let f (A : BandMatrix W L) := (eigenvalueCountIn A D:ℝ)
  have hD : MeasurableSet D := Complex.conjCLE.continuous.measurable hU
  have hAdj := matrixLaw_map_adjoint W L
  have hInt := integrable_eigenvalueCountIn_real μ hD
  calc
    _=∫ A,f A ∂μ.map Matrix.conjTranspose := by rw [hAdj]
    _=∫ A,f Aᴴ ∂μ := integral_map (continuous_adjoint W L).measurable.aemeasurable
      (hAdj.symm ▸ hInt.aestronglyMeasurable)
    _=_ := by
      apply integral_congr_ae
      apply ae_of_all
      intro A
      change (eigenvalueCountIn Aᴴ D:ℝ)=(eigenvalueCountIn A U:ℝ)
      rw [eigenvalueCountIn_cast_eq_sum,eigenvalueCountIn_cast_eq_sum,sum_orderedEigenvalues_adjoint]
      apply Finset.sum_congr rfl
      intro j _
      let z := orderedEigenvalues A j
      have h : conj z ∈ D ↔ z∈U := by
        simp only [D,mem_preimage,Complex.conjCLE_apply,starRingEnd_apply,star_star]
      by_cases hz : z∈U
      · rw [indicator_of_mem (h.mpr hz),indicator_of_mem hz]
      · rw [indicator_of_notMem (fun he ↦ hz (h.mp he)),indicator_of_notMem hz]

theorem measureReal_leftWindowEigenvectorBlockSetMassGT_le (hW : 0<W) (hL : 0<L)
    {U : Set ℂ} (hU : MeasurableSet U) (S : Finset (Fin L)) {ε : ℝ} (hε : 0<ε) :
    (matrixLaw W L).real {A | leftWindowEigenvectorBlockSetMassGT U S ε A} ≤
      ((S.card/(L:ℝ))*(∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂matrixLaw W L))/ε := by
  let μ := matrixLaw W L
  let D := Complex.conjCLE ⁻¹' U
  let F := rightEigenlineWindowBlockSetMass (W:=W) D S
  have hD : MeasurableSet D := Complex.conjCLE.continuous.measurable hU
  have hAdj : MeasurePreserving (Matrix.conjTranspose : BandMatrix W L → BandMatrix W L) μ μ :=
    ⟨(continuous_adjoint W L).measurable,matrixLaw_map_adjoint W L⟩
  have hSimple : ∀ᵐ A ∂μ,(Aᴴ).charpoly.Separable :=
    hAdj.quasiMeasurePreserving.ae (ae_charpoly_separable hW)
  have hCover : ∀ᵐ A ∂μ,leftWindowEigenvectorBlockSetMassGT U S ε A → ε≤F Aᴴ := by
    filter_upwards [hSimple] with A hA
    intro h
    exact rightWindowEigenvectorBlockSetMassGT_le_sum hA ((leftWindowEigenvectorBlockSetMassGT_iff_adjoint U S ε A).mp h)
  have hI := integrable_rightEigenlineWindowBlockSetMass μ hD S
  have hBound : ε * μ.real {A | ε≤F Aᴴ} ≤ ∫ A,F Aᴴ ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun A ↦ rightEigenlineWindowBlockSetMass_nonneg D S Aᴴ)
      (hAdj.integrable_comp_of_integrable hI) ε
  have hInt : (∫ A,F Aᴴ ∂μ)=∫ A,F A ∂μ := by
    calc
      _=∫ A,F A ∂μ.map Matrix.conjTranspose :=
        (integral_map hAdj.measurable.aemeasurable (hAdj.map_eq.symm ▸ hI.aestronglyMeasurable)).symm
      _=_ := by rw [hAdj.map_eq]
  have hLe : μ.real {A | leftWindowEigenvectorBlockSetMassGT U S ε A}≤μ.real {A | ε≤F Aᴴ} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hCover)
  rw [hInt,integral_rightEigenlineWindowBlockSetMass hW hL hD S,integral_eigenvalueCountIn_conj_preimage_eq U hU] at hBound
  exact hLe.trans ((le_div_iff₀ hε).mpr ((mul_comm _ _).trans_le hBound))

def periodicEigenlineWindowBlockSetFailure (U : Set ℂ) (S : Finset (Fin L)) (ε : ℝ)
    (A : BandMatrix W L) : Prop :=
  rightWindowEigenvectorBlockSetMassGT U S ε A ∨ leftWindowEigenvectorBlockSetMassGT U S ε A

theorem measureReal_periodicEigenlineWindowBlockSetFailure_le (hW : 0<W) (hL : 0<L)
    {U : Set ℂ} (hU : MeasurableSet U) (S : Finset (Fin L)) {ε : ℝ} (hε : 0<ε) :
    (matrixLaw W L).real {A | periodicEigenlineWindowBlockSetFailure U S ε A}≤
      2*((S.card/(L:ℝ))*(∫ A : BandMatrix W L,(eigenvalueCountIn A U:ℝ) ∂matrixLaw W L))/ε := by
  change (matrixLaw W L).real ({A | rightWindowEigenvectorBlockSetMassGT U S ε A} ∪
    {A | leftWindowEigenvectorBlockSetMassGT U S ε A})≤_
  have h := (measureReal_union_le (μ:=matrixLaw W L) _ _).trans
    (add_le_add (measureReal_rightWindowEigenvectorBlockSetMassGT_le hW hL hU S hε)
      (measureReal_leftWindowEigenvectorBlockSetMassGT_le hW hL hU S hε))
  simpa only [← two_mul,← mul_div_assoc] using h

theorem eigenvalueCountIn_unfolded_window_preimage
    (s : ℝ) (z : ℂ) (U : Set ℂ) (A : BandMatrix W L) :
    (eigenvalueCountIn A ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' U):ℝ)=(scaledBandWindowCount s z U A:ℝ) := by
  rw [eigenvalueCountIn_cast_eq_sum,scaledBandWindowCount_cast_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (s:ℂ)*(orderedEigenvalues A j-z) ∈ U
  · rw [indicator_of_mem (show orderedEigenvalues A j∈(fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' U from h),
      indicator_of_mem h]
    rfl
  · rw [indicator_of_notMem (show orderedEigenvalues A j∉(fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' U from h),
      indicator_of_notMem h]

def BulkGrowingWindowPeriodicEigenlineBlockSetBound : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ C≥0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (R+1)≤a →
        ∀ z∈bulk δ,∀ B : Set ℂ,MeasurableSet B → B⊆closedBall (0:ℂ) R →
          ∀ (S : Finset (Fin (L n))) (ε : ℝ),0<ε →
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            (matrixLaw (W n) (L n)).real
              {A | periodicEigenlineWindowBlockSetFailure ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) S ε A}≤
                C*(S.card/(L n:ℝ))*volume.real B/ε

theorem bulkGrowingWindowPeriodicEigenlineBlockSetBound_of_mean
    (hMean : BulkGrowingWindowMeanUpper matrixLaw) : BulkGrowingWindowPeriodicEigenlineBlockSetBound := by
  intro δ hδ hδ' W L hW hL hN hs
  obtain ⟨C,hC,a,ha,hBound⟩ := hMean δ hδ hδ' W L hW hL hN hs
  refine ⟨2*C,by positivity,a,ha,?_⟩
  filter_upwards [hBound] with n hn R hR hSmall z hz B hB hSub S ε hε s
  let f (w : ℂ) := (s:ℂ)*(w-z)
  have hf : Measurable f := (continuous_const.mul (continuous_id.sub continuous_const)).measurable
  have h := measureReal_periodicEigenlineWindowBlockSetFailure_le
    (W:=W n) (L:=L n) (hW n) ((by decide : 0<4).trans_le (hL n)) (hf hB) S hε
  have he (A : BandMatrix (W n) (L n)) :
      (eigenvalueCountIn A (f ⁻¹' B):ℝ)=(scaledBandWindowCount s z B A:ℝ) :=
    eigenvalueCountIn_unfolded_window_preimage s z B A
  simp_rw [he] at h
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ hε.le
  have hM := hn R hR hSmall z hz B hB hSub
  calc
    _≤2*(S.card/(L n:ℝ))*(C*volume.real B) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
    _=_ := by ring

end NHBandPoisson
