module

public import NHBandPoisson.LocalizedPoissonPointProcessLimit
public import NHBandPoisson.PoissonBorelWindowCountLimit
public import NHBandPoisson.PlanarVagueBorelMass

/-! Removing failed eigenline marks preserves the joint Poisson count
law in all bounded Borel windows. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators symmDiff

namespace NHBandPoisson

variable {W L : ℕ}

def localizedScaledBandWindowCount (s : ℝ) (z : ℂ) (S : Set (BandMatrix W L)) (B : Set ℂ)
    (A : BandMatrix W L) : ℕ :=
  ⌊((localizedScaledBandSpectrum s z S A).measure B).toReal⌋₊

theorem measurable_localizedScaledBandWindowCount (s : ℝ) (z : ℂ)
    {S : Set (BandMatrix W L)} (hS : MeasurableSet S) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (localizedScaledBandWindowCount s z S B) :=
  ((PlanarVagueMeasure.measurable_borelMass hB).comp (measurable_localizedScaledBandSpectrum s z hS)).ennreal_toReal.nat_floor

theorem localizedScaledBandWindowCount_eq_of_notMem_failure (s : ℝ) (z : ℂ)
    {S : Set (BandMatrix W L)} {B : Set ℂ} (hB : MeasurableSet B) (A : BandMatrix W L)
    (hGood : A∉eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) S) :
    localizedScaledBandWindowCount s z S B A=scaledBandWindowCount s z B A := by
  classical
  unfold localizedScaledBandWindowCount localizedScaledBandSpectrum
  rw [measure_ofFinite_eq_windowCount _ hB,ENNReal.toReal_natCast,Nat.floor_natCast]
  unfold scaledBandWindowCount finitePointWindowCount
  simp only [Finset.card_filter]
  let g (j : Fin (Fintype.card (Site W L))) : ℕ :=
    if (s:ℂ)*(orderedEigenvalues A j-z)∈B then 1 else 0
  change (∑ j : lineMarkedEigenvalueIndices S A,g j.val)=∑ j,g j
  rw [Finset.sum_coe_sort _ g,lineMarkedEigenvalueIndices,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (s:ℂ)*(orderedEigenvalues A j-z)∈B
  · rw [ite_eq_left (eigenvalueHasLineMarks_of_notMem_eigenlineWindowFailures hGood h)]
  · simp [g,h]

theorem eigenlineWindowFailures_mono {U V : Set ℂ} (h : U⊆V) (S : Set (BandMatrix W L)) :
    eigenlineWindowFailures U S⊆eigenlineWindowFailures V S := by
  intro A hA
  rcases hA with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨j,⟨h hj.1,hj.2⟩⟩
  · exact Or.inr ⟨j,⟨h hj.1,hj.2⟩⟩

def localizedScaledBandWindowCountVectorLaw {I : Type*} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (S : Set (BandMatrix W L)) (B : I → Set ℂ) : Measure (I → ℕ) :=
  μ.map (fun A i ↦ localizedScaledBandWindowCount s z S (B i) A)

theorem abs_localizedScaledBandWindowCountVectorLaw_sub_le_failure {I : Type*} [Fintype I]
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {S : Set (BandMatrix W L)} (hS : MeasurableSet S)
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (Q : Set (I → ℕ)) :
    |(localizedScaledBandWindowCountVectorLaw μ s z S B).real Q-
      (scaledBandWindowCountVectorLaw μ s z B).real Q|≤
        μ.real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' ⋃ i,B i) S) := by
  let F (A : BandMatrix W L) i := localizedScaledBandWindowCount s z S (B i) A
  let G (A : BandMatrix W L) i := scaledBandWindowCount s z (B i) A
  let E := eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' ⋃ i,B i) S
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_localizedScaledBandWindowCount s z hS (hB i)
  have hG : Measurable G := measurable_scaledBandWindowCountVector s z hB
  have hQ : MeasurableSet Q := MeasurableSet.of_discrete
  have hEq (A : BandMatrix W L) (hA : A∉E) : F A=G A := by
    funext i
    exact localizedScaledBandWindowCount_eq_of_notMem_failure s z (hB i) A
      (fun hi ↦ hA (eigenlineWindowFailures_mono (preimage_mono (subset_iUnion B i)) S hi))
  change |(μ.map F).real Q-(μ.map G).real Q|≤μ.real E
  rw [measureReal_def,measureReal_def,Measure.map_apply hF hQ,Measure.map_apply hG hQ,
    ← measureReal_def,← measureReal_def]
  apply (abs_measureReal_sub_le_measureReal_symmDiff (hF hQ).nullMeasurableSet (hG hQ).nullMeasurableSet).trans
  refine measureReal_mono ?_ (measure_ne_top μ E)
  intro A hA
  by_contra hAE
  simp only [mem_symmDiff,mem_preimage,hEq A hAE,and_not_self,or_self] at hA

def BulkLocalizedBorelWindowCountVariationLimit
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L))
    (M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (m : ℕ) (B : Fin m → Set ℂ),(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
      TendstoUniformlyOn (fun n (p : ℂ × Set (Fin m → ℕ)) ↦
        (localizedScaledBandWindowCountVectorLaw (μ (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) p.1)) p.1
          (M (W n) (L n) (poissonLocalizationTolerance (W n) (W n*L n))) B).real p.2)
        (fun p ↦ (PlanarPoissonSample.borelWindowCountVectorLaw B).real p.2) atTop (bulk δ×ˢuniv)

theorem bulkLocalizedBorelWindowCountVariation_of_planar
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsFiniteMeasure (μ W L)]
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)} (hM : ∀ W L e,MeasurableSet (M W L e))
    (hF : BulkWindowEigenlineLocalization μ M)
    (hVar : BulkPoissonBorelWindowCountVariationLimit μ bulkMeanDensityLimit) :
    BulkLocalizedBorelWindowCountVariationLimit μ M := by
  intro δ hδ hδ' W L hW hL hN hScale m B hB hBb
  obtain ⟨R,hR,hRB⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  let U := ⋃ i,B i
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hUR : U⊆closedBall (0:ℂ) R := hRB.trans ball_subset_closedBall
  let θ n := poissonObservationErrorScale (W n) (W n*L n) (R+1)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    unfold θ poissonObservationErrorScale
    simpa only [Real.sqrt_zero,mul_zero] using
      (hScale.sqrt.sqrt.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1))))
  obtain ⟨D,hD,hFail⟩ := eventually_poissonWindowEigenlineFailures_le_of_growing
    hF hδ hδ' W L hW hL hN hScale (fun _ ↦ R) (fun _ ↦ hR) hθ
  have hErr : Tendsto (fun n ↦ D*θ n) atTop (𝓝 0) := by simpa only [mul_zero] using hθ.const_mul D
  have hUnmarked := hVar δ hδ hδ' W L hW hL hN hScale m B hB hBb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro a ha
  filter_upwards [hFail,(tendsto_order.mp hErr).2 (a/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hUnmarked (a/2) (by positivity)] with n hn hSmall hNear p hp
  let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) p.1)
  let ε := poissonLocalizationTolerance (W n) (W n*L n)
  let F := (localizedScaledBandWindowCountVectorLaw (μ (W n) (L n)) s p.1 (M (W n) (L n) ε) B).real p.2
  let G := (scaledBandWindowCountVectorLaw (μ (W n) (L n)) s p.1 B).real p.2
  let T := (PlanarPoissonSample.borelWindowCountVectorLaw B).real p.2
  change dist T F<a
  have hGap : |F-G|<a/2 := ((abs_localizedScaledBandWindowCountVectorLaw_sub_le_failure
    (μ (W n) (L n)) s p.1 (hM (W n) (L n) ε) hB p.2).trans
      (hn p.1 hp.1 U hUR hU)).trans_lt hSmall
  have hModel : |G-T|<a/2 := by
    have h := hNear p hp
    rw [dist_comm,Real.dist_eq] at h
    exact h
  rw [dist_comm,Real.dist_eq]
  have he := abs_sub_le F G T
  linarith only [he,hGap,hModel]

end NHBandPoisson
