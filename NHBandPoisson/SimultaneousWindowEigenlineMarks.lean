module

public import NHBandPoisson.PoissonLocalizationTolerance

/-! The eigenline event guarantees the mass statement for every unit
left and right eigenvector in the observation window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L : ℕ}

theorem lineProjector_mem_of_notMem_eigenlineWindowFailures
    {A : BandMatrix W L} {U : Set ℂ} {S : Set (BandMatrix W L)}
    (hA : A.charpoly.Separable) (hAdj : (Aᴴ).charpoly.Separable)
    (hGood : A∉eigenlineWindowFailures U S) :
    (∀ z∈U,∀ v : BandVector W L,totalMass v=1 → RightEigenpair A z v → lineProjector v∈S) ∧
    (∀ z∈U,∀ v : BandVector W L,totalMass v=1 → LeftEigenpair A z v → lineProjector v∈S) := by
  constructor
  · intro z hz v hv hEv
    have hRoot := (exists_unit_rightEigenpair_iff_isRoot A z).mp ⟨v,hv,hEv⟩
    obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)
    obtain ⟨w,hw,hEw,hPw⟩ := orderedRightLine_spec hA j
    rw [hj] at hEw
    rw [rightEigenpair_lineProjector_unique hA hv hw hEv hEw,← hPw]
    have hZ : (indexedRightEigenpair j A).1=z := hj
    by_contra h
    exact hGood (Or.inl ⟨j,⟨hZ.symm ▸ hz,h⟩⟩)
  · intro z hz v hv hEv
    have hRoot := (exists_unit_rightEigenpair_iff_isRoot Aᴴ (Complex.conjCLE z)).mp ⟨v,hv,hEv⟩
    obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues Aᴴ (Complex.conjCLE z)).mp
      ((Polynomial.mem_roots (Aᴴ).charpoly_monic.ne_zero).mpr hRoot)
    obtain ⟨w,hw,hEw,hPw⟩ := orderedRightLine_spec hAdj j
    rw [hj] at hEw
    rw [rightEigenpair_lineProjector_unique hAdj hv hw hEv hEw,← hPw]
    have hZ : (indexedLeftEigenpair j A).1=z := by
      change Complex.conjCLE (orderedEigenvalues Aᴴ j)=z
      rw [hj]
      simp
    by_contra h
    exact hGood (Or.inr ⟨j,⟨hZ.symm ▸ hz,h⟩⟩)

def eigenlineWindowGoodEvent (U : Set ℂ) (S : Set (BandMatrix W L)) : Set (BandMatrix W L) :=
  (eigenlineWindowFailures U S)ᶜ ∩ {A | A.charpoly.Separable ∧ (Aᴴ).charpoly.Separable}

theorem measurableSet_eigenlineWindowGoodEvent {U : Set ℂ} {S : Set (BandMatrix W L)}
    (hU : MeasurableSet U) (hS : MeasurableSet S) : MeasurableSet (eigenlineWindowGoodEvent U S) :=
  (measurableSet_eigenlineWindowFailures hU hS).compl.inter
    (measurableSet_charpoly_separable.inter
      ((continuous_adjoint W L).measurable measurableSet_charpoly_separable))

theorem measureReal_compl_eigenlineWindowGoodEvent
    (μ : Measure (BandMatrix W L)) {U : Set ℂ} {S : Set (BandMatrix W L)}
    (hA : ∀ᵐ A ∂μ,A.charpoly.Separable) (hMap : μ.map Matrix.conjTranspose=μ) :
    μ.real (eigenlineWindowGoodEvent U S)ᶜ=μ.real (eigenlineWindowFailures U S) := by
  have hAdj : ∀ᵐ A ∂μ,(Aᴴ).charpoly.Separable :=
    (ae_map_iff (continuous_adjoint W L).measurable.aemeasurable measurableSet_charpoly_separable).mp
      (hMap.symm ▸ hA)
  have hEq : (eigenlineWindowGoodEvent U S)ᶜ =ᵐ[μ] eigenlineWindowFailures U S := by
    filter_upwards [hA,hAdj] with A hA' hAdj'
    simp [eigenlineWindowGoodEvent,hA',hAdj']
  rw [measureReal_def,measureReal_def,measure_congr hEq]


theorem eventually_poissonWindowEigenlineGoodEvent_compl_le_of_growing
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)}
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)} (hF : BulkWindowEigenlineLocalization μ M)
    (hSimple : ∀ W L : ℕ,0<W → ∀ᵐ A ∂μ W L,A.charpoly.Separable)
    (hAdj : ∀ W L : ℕ,(μ W L).map Matrix.conjTranspose=μ W L)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : ∀ n,0<R n)
    (hRad : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0)) :
    ∃ D≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ B⊆Metric.closedBall (0:ℂ) (R n),MeasurableSet B →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      let ε := poissonLocalizationTolerance (W n) (W n*L n)
      (μ (W n) (L n)).real (eigenlineWindowGoodEvent ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B)
        (M (W n) (L n) ε))ᶜ≤D*poissonObservationErrorScale (W n) (W n*L n) (R n+1) := by
  obtain ⟨D,hD,hBound⟩ := eventually_poissonWindowEigenlineFailures_le_of_growing
    hF hδ hδ' W L hW hL hN hScale R hR hRad
  refine ⟨D,hD,?_⟩
  filter_upwards [hBound] with n hn z hz B hB hBm s e
  rw [measureReal_compl_eigenlineWindowGoodEvent _ (hSimple _ _ (hW n)) (hAdj _ _)]
  exact hn z hz B hB hBm

end NHBandPoisson
