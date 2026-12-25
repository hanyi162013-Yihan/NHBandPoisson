module

public import NHBandPoisson.BulkGeometricSwitchTimeTests
public import NHBandPoisson.MeasurableNearestTieCount
public import NHBandPoisson.AlmostSureEventDiagonal
public import NHBandPoisson.PoissonSwitchStrongLaw

/-! The slow length can be selected to match counts on countably many
fixed fractions of that length, on the same ordered coupling. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_bulkMeanUnfoldingScale_atTop (W L : ℕ → ℕ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    Tendsto (fun n ↦ Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) atTop atTop := by
  obtain ⟨c,hc,hC⟩ := hDensity
  have hNatReal : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_mono (fun n ↦ mul_le_mul_of_nonneg_left (hC n) (by positivity))
    ((hNatReal.const_mul_atTop hc).congr fun _ ↦ mul_comm _ _)

set_option maxHeartbeats 24000000 in
theorem exists_bandGrowingSwitchCountGrid_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hS : Tendsto s atTop atTop) (hS₀ : ∀ n, 0 ≤ s n)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (t : ℕ → ℕ → ℝ) (ht : ∀ k j, 0 < t k j) :
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ j : Fin (r n), ∀ v : Bool,
        let t := t (r n-1) j.val
        let T := bandSegmentTieTimes (s n) (z n) t (cutPairView (p.2 n) v)
        T.Finite ∧ T.ncard = (segmentNearestTieTimes t p.1.1).ncard := by
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let Y (k j : ℕ) (p : Ω) := segmentNearestSwitchInteger 0 (t k j : ℂ) (τ p)
  let X (n : ℕ) (v : Bool) (p : Ω) :=
    bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)
  let T (k j n : ℕ) (v : Bool) (p : Ω) := nearestTieTimes (X n v p) ∩ Ioo 0 (t k j)
  let B (k j n : ℕ) (p : Ω) : Prop := ∃ v : Bool, ¬(T k j n v p).Finite ∨ (T k j n v p).ncard ≠ Y k j p
  let E (k n : ℕ) := {p : Ω | ∃ j : Fin (k+1), B k j.val n p}
  have hX (n : ℕ) (v : Bool) (i : Fin (Fintype.card (Site (W n) (L n)))) :
      Measurable (fun p ↦ X n v p i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues (s n) (z n)).comp
      ((measurable_cutPairView (W n) (L n) v).comp ((measurable_pi_apply n).comp measurable_snd)))
  have hY (k j : ℕ) : Measurable (Y k j) :=
    (measurable_segmentNearestSwitchInteger 0 (t k j : ℂ)).comp hτ.measurable
  have hE (k n : ℕ) : MeasurableSet (E k n) := by
    have he : E k n = ⋃ j : Fin (k+1), ⋃ v : Bool,
        {p : Ω | (T k j.val n v p).Finite}ᶜ ∪ {p | (T k j.val n v p).ncard = Y k j.val p}ᶜ := by
      ext p
      simp [E,B]
    rw [he]
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun v ↦
      (measurableSet_finite_nearestTieTimes_inter_Ioo (hX n v) (t k j.val)).compl.union
        ((measurableSet_eq_fun (measurable_ncard_nearestTieTimes_inter_Ioo (hX n v) (t k j.val))
          (hY k j.val)).compl)
  have hYA (k j : ℕ) : ∀ᵐ p ∂P, Y k j p = (segmentNearestTieTimes (t k j) (τ p)).ncard :=
    hτ.quasiMeasurePreserving.ae (ae_segmentNearestSwitchInteger_eq_ncard_segmentNearestTieTimes (ht k j))
  have hBAE (k j : ℕ) : ∀ᵐ p ∂P, ∀ᶠ n in atTop, ¬B k j n p := by
    filter_upwards [ae_bandGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS (ht k j),
      hYA k j] with p ⟨I,hI,F,G,hF,hInj,_,hTie⟩ hY
    filter_upwards [hTie] with n hT
    rintro ⟨v,hv⟩
    have hRange : T k j n v p = range (G n v) := (hT v).2
    have hNcard : (T k j n v p).ncard = Y k j p := by
      rw [hRange,hY,hF,ncard_range_of_injective (hT v).1,ncard_range_of_injective hInj]
    let : Fintype I := hI.fintype
    have hFin : (T k j n v p).Finite := hRange.symm ▸ finite_range _
    exact hv.elim (fun h ↦ h hFin) (fun h ↦ h hNcard)
  have hEAE (k : ℕ) : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∉ E k n := by
    filter_upwards [ae_all_iff.mpr (fun j : Fin (k+1) ↦ hBAE k j.val)] with p hp
    filter_upwards [eventually_all.mpr hp] with n hn
    rintro ⟨j,hj⟩
    exact hn j hj
  let Q (k n : ℕ) := ((k+1:ℕ):ℝ)/s n < 1/((k+1:ℕ):ℝ)
  have hQ (k : ℕ) : ∀ᶠ n in atTop, Q k n := by
    have h := (tendsto_inv_atTop_zero.comp hS).const_mul (((k+1:ℕ):ℝ))
    rw [mul_zero] at h
    refine (h.eventually (gt_mem_nhds (by positivity : 0 < 1/((k+1:ℕ):ℝ)))).mono fun n hn ↦ ?_
    change ((k+1:ℕ):ℝ)*(s n)⁻¹ < 1/((k+1:ℕ):ℝ) at hn
    change ((k+1:ℕ):ℝ)/s n < 1/((k+1:ℕ):ℝ)
    rwa [div_eq_mul_inv ((k+1:ℕ):ℝ) (s n)]
  obtain ⟨d,hD,hSlow,hExact⟩ :=
    exists_ae_eventually_event_diagonal_of_ae_eventually P E hE hEAE hQ
  let r (n : ℕ) := d n+1
  have hR : Tendsto r atTop atTop := (tendsto_add_atTop_nat 1).comp hD
  have hRReal : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hPhys : Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n ↦ 1/(r n:ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hRReal).congr fun n ↦ (one_div (r n:ℝ)).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hS₀ n))
      (hSlow.mono fun n h ↦ h.le)
  refine ⟨r,fun n ↦ Nat.succ_pos _,hR,hPhys,?_⟩
  have hYAall : ∀ᵐ p ∂P, ∀ k j, Y k j p = (segmentNearestTieTimes (t k j) (τ p)).ncard :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hYA k)
  filter_upwards [hExact,hYAall] with p hp hY
  filter_upwards [hp] with n hn
  intro j v
  simp only [r,Nat.add_sub_cancel]
  refine ⟨not_not.mp (fun h ↦ hn ⟨j,v,Or.inl h⟩),?_⟩
  change (T (d n) j.val n v p).ncard = (segmentNearestTieTimes (t (d n) j.val) (τ p)).ncard
  rw [← hY (d n) j.val]
  exact not_not.mp (fun h ↦ hn ⟨j,v,Or.inr h⟩)

set_option maxHeartbeats 24000000 in
theorem exists_bandGrowingSwitchCountFamily_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hS : Tendsto s atTop atTop) (hS₀ : ∀ n, 0 ≤ s n)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (u : ℕ → ℝ) (hu : ∀ j, 0 < u j) :
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∀ᵐ p ∂P, ∀ j, ∀ᶠ n in atTop, ∀ v : Bool,
        let t := u j*(r n:ℝ)
        let T := bandSegmentTieTimes (s n) (z n) t (cutPairView (p.2 n) v)
        T.Finite ∧ T.ncard = (segmentNearestTieTimes t p.1.1).ncard := by
  obtain ⟨r,hR₀,hR,hShrink,hGrid⟩ := exists_bandGrowingSwitchCountGrid_on_orderedCoupling
    W L s z hN hS hS₀ P hTarget hAS (fun k j ↦ u j*((k+1:ℕ):ℝ))
    (fun k j ↦ mul_pos (hu j) (by positivity))
  refine ⟨r,hR₀,hR,hShrink,?_⟩
  filter_upwards [hGrid] with p hp
  intro j
  filter_upwards [hp,hR.eventually (eventually_gt_atTop j)] with n hn hj
  intro v
  have h := hn ⟨j,hj⟩ v
  simpa only [Nat.sub_add_cancel (hR₀ n)] using h

end NHBandPoisson
