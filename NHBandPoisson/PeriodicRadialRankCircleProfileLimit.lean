module

public import NHBandPoisson.PeriodicCenteredCircleProfileLimit
public import NHBandPoisson.PeriodicNearestBlockProfileLaw
public import NHBandPoisson.PeriodicCutEigenvectorEntryLimit

/-! For any fixed radial rank, the circular block profile seen from
a sampled maximizing block converges in probability to a point mass. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def periodicRadialRankEigenvalue (left : Bool) (s : ℝ) (z : ℂ) (r : Fin (Fintype.card (Site W L)))
    (A : BandMatrix W L) : ℂ :=
  orderedEigenvalues (if left then Aᴴ else A) (periodicRadialRankLineIndex left s z r A)

set_option maxHeartbeats 1000000 in
theorem measurable_periodicRadialRankEigenvalue (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) : Measurable (periodicRadialRankEigenvalue left s z r) := by
  let F (A : BandMatrix W L) := orderedEigenvalues (if left then Aᴴ else A)
  let select := periodicRadialRankLineIndex left s z r
  have hSelect : Measurable select := measurable_periodicRadialRankLineIndex left s z r
  have hF : Measurable F := by
    cases left
    · exact measurable_orderedEigenvalues
    · exact measurable_orderedEigenvalues.comp (continuous_adjoint W L).measurable
  intro U hU
  have he : (periodicRadialRankEigenvalue left s z r) ⁻¹' U =
      ⋃ j, (select ⁻¹' {j}) ∩ (fun A ↦ F A j) ⁻¹' U := by
    ext A
    constructor
    · intro h
      change F A (select A) ∈ U at h
      apply mem_iUnion.mpr
      refine ⟨select A, ?_, ?_⟩
      · exact mem_singleton _
      · exact h
    · intro h
      obtain ⟨j, hj, hx⟩ := mem_iUnion.mp h
      have hJ : select A = j := hj
      change F A (select A) ∈ U
      rwa [hJ]
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hSelect (measurableSet_singleton j)).inter ((hF.eval (a := j)) hU)

theorem periodicRadialRankEigenvalue_rotateRingBlocks [NeZero L] (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) (a : Fin L) (A : BandMatrix W L) :
    periodicRadialRankEigenvalue left s z r (rotateRingBlocks a A) = periodicRadialRankEigenvalue left s z r A := by
  unfold periodicRadialRankEigenvalue
  rw [periodicRadialRankLineIndex_rotateRingBlocks]
  cases left
  · change orderedEigenvalues (rotateRingBlocks a A) _ = orderedEigenvalues A _
    rw [orderedEigenvalues_rotateRingBlocks]
  · change orderedEigenvalues (rotateRingBlocks a A)ᴴ _ = orderedEigenvalues Aᴴ _
    have hAdj : (rotateRingBlocks a A)ᴴ = rotateRingBlocks a Aᴴ := by
      simp only [rotateRingBlocks, Matrix.conjTranspose_submatrix]
    rw [hAdj, orderedEigenvalues_rotateRingBlocks]

theorem periodicNearestBlockProfile_fst_eq_radialRankEigenvalue (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    (periodicNearestBlockProfile left s z A r.val).1 =
      (s : ℂ) * ((if left then conj (periodicRadialRankEigenvalue left s z r A)
        else periodicRadialRankEigenvalue left s z r A) - z) := by
  rw [periodicNearestBlockProfile_eq_radialRankLineIndex]
  cases left <;> rfl

theorem measurableSet_bulk (δ : ℝ) : MeasurableSet (bulk δ) :=
  measurableSet_le (continuous_norm.pow 2).measurable measurable_const

theorem tendsto_real_radialRankEigenvalue_outside_bulk_of_coupling
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (q : ℕ)
    (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))) (hr : ∀ᶠ n in atTop, (r n).val = q) (left : Bool) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      periodicRadialRankEigenvalue left (s n) (z n) (r n) A ∉ bulk (δ / 2)}) atTop (𝓝 0) := by
  intro s
  obtain ⟨P, hP, hMatrix, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hπ n : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hProj.aemeasurable).mp (hP.symm ▸ inferInstance)
  obtain ⟨c, hc, hC⟩ := hLower δ hδ hδ'
  have hBulk (R : ℕ) : ∀ᶠ n in atTop,
      ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' closedBall 0 R) ⊆ bulk (δ / 2) :=
    unfolded_preimage_subset_bulk_eventually hδ hδ'.le hc W L hN z hz (fun n ↦ hC _ (hW n) _ (hz n)) R
  let E n := {A : BandMatrix (W n) (L n) | periodicRadialRankEigenvalue left (s n) (z n) (r n) A ∉ bulk (δ / 2)}
  have hE n : MeasurableSet (E n) :=
    (measurable_periodicRadialRankEigenvalue left (s n) (z n) (r n)) (measurableSet_bulk (δ / 2)).compl
  have hAgree : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∉ (fun p ↦ p.2 n) ⁻¹' E n := by
    filter_upwards [hAS] with p hp
    let x := (MarkedPoissonSample.nearestMarkedPoint p.1.1 q).1
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    have hX : x ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using hR
    have hSub := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp.fst_nhds q) left
    have hConv : Tendsto (fun n ↦ (periodicNearestBlockProfile left (s n) (z n) (p.2 n) q).1) atTop (𝓝 x) :=
      hSub.fst_nhds
    filter_upwards [hConv.eventually (isOpen_ball.mem_nhds hX), hBulk R, hr] with n hn hBn hRn
    let value :=  periodicRadialRankEigenvalue left (s n) (z n) (r n) (p.2 n)
    let w := if left then conj value else value
    have hNe : (s n : ℂ) * (w - z n) ∈ closedBall (0 : ℂ) R := by
      apply ball_subset_closedBall
      rw [← periodicNearestBlockProfile_fst_eq_radialRankEigenvalue left (s n) (z n) (r n) (p.2 n), hRn]
      exact hn
    have hw : w ∈ bulk (δ / 2) := hBn hNe
    have hValue : value ∈ bulk (δ / 2) := by
      cases left
      · exact hw
      · change ‖conj value‖^2 ≤ 1 - δ / 2 at hw
        change ‖value‖^2 ≤ 1 - δ / 2
        simpa only [Complex.norm_conj] using hw
    exact fun h ↦ h hValue
  have hT := tendsto_measureReal_zero_of_ae_eventually_notMem P (fun n ↦ hπ n (hE n)) hAgree
  have hMap n : P.real ((fun p ↦ p.2 n) ⁻¹' E n) = (matrixLaw (W n) (L n)).real (E n) := by
    rw [measureReal_def, ← Measure.map_apply (hπ n) (hE n), hMatrix n]
    rfl
  simpa only [hMap] using hT

def BulkPeriodicRadialRankCenteredCircleProfileLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ q : ℕ,
      ∀ (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))), (∀ᶠ n in atTop, (r n).val = q) →
        ∀ (left : Bool) (η : ℝ), 0 < η →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ (periodicRadialRankCenteredLaw left (s n) (z n) (r n)).real {A |
            η < dist (periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left (s n) (z n) (r n)) A)
              circleZeroProfileMark}) atTop (𝓝 0)

theorem bulkPeriodicRadialRankCenteredCircleProfileLimit_of_coupling_and_densityLower
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicRadialRankCenteredCircleProfileLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q r hr left η hη
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let μ n := periodicRadialRankCenteredLaw left (s n) (z n) (r n)
  let select n := periodicRadialRankLineIndex left (s n) (z n) (r n)
  let F n := periodicRadialRankEigenvalue left (s n) (z n) (r n)
  let D := (bulk (δ / 2))ᶜ
  let E n := {A : BandMatrix (W n) (L n) | η <
    dist (periodicSelectedCircleProfileMark left (select n) A) circleZeroProfileMark}
  have hProb n : IsProbabilityMeasure (μ n) := isProbabilityMeasure_periodicRadialRankCenteredLaw left _ _ _
  let : ∀ n, IsProbabilityMeasure (μ n) := hProb
  have hSel (n : ℕ) : Measurable (select n) := measurable_periodicRadialRankLineIndex left _ _ _
  have hF (n : ℕ) : Measurable (F n) := measurable_periodicRadialRankEigenvalue left _ _ _
  have hCast (n : ℕ) : (μ n).real (F n ⁻¹' D) = (matrixLaw (W n) (L n)).real (F n ⁻¹' D) := by
    have hM : (μ n).map (F n) = (matrixLaw (W n) (L n)).map (F n) :=
      map_centeredSelectedEigenlineLaw_eq_of_invariant left (hSel n)
        (periodicRadialRankLineIndex_rotateRingBlocks left _ _ _) (F n) (hF n)
        (periodicRadialRankEigenvalue_rotateRingBlocks left _ _ _)
    rw [← map_measureReal_apply (hF n) (measurableSet_bulk (δ / 2)).compl, hM,
      map_measureReal_apply (hF n) (measurableSet_bulk (δ / 2)).compl]
  have hOut : Tendsto (fun n ↦ (μ n).real (F n ⁻¹' D)) atTop (𝓝 0) := by
    simp_rw [hCast]
    exact tendsto_real_radialRankEigenvalue_outside_bulk_of_coupling hCoupling hLower δ hδ hδ'
      W L hW hL hN hScale z hz q r hr left
  have hInside : Tendsto (fun n ↦ (μ n).real (F n ⁻¹' (bulk (δ / 2)) ∩ E n)) atTop (𝓝 0) :=
    tendsto_real_centeredSelectedCircleProfile_far_in_bulk (δ / 2) (by positivity) (by linarith)
      W L hW hL hN hScale left select hSel hη
  have hSum : Tendsto (fun n ↦ (μ n).real (F n ⁻¹' D) + (μ n).real (F n ⁻¹' (bulk (δ / 2)) ∩ E n)) atTop (𝓝 0) := by
    simpa only [zero_add] using hOut.add hInside
  change Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hSum
  apply (measureReal_mono (s₂ := (F n ⁻¹' D) ∪ (F n ⁻¹' (bulk (δ / 2)) ∩ E n)) ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  intro A hA
  by_cases h : F n A ∈ bulk (δ / 2)
  · exact Or.inr ⟨h, hA⟩
  · exact Or.inl h

end NHBandPoisson
