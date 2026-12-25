module

public import NHBandPoisson.FinitePoissonExclusionFormula
public import NHBandPoisson.PoissonRestrictionAtomLabels
public import NHBandPoisson.ExactObservationCoupling

/-! A local candidate readout can be evaluated in the finite Poisson
law of the restriction and then transferred to the full sample. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Classical Topology

namespace NHBandPoisson

theorem iidExclusionTerm_indicator_noCompetitor_eq {n : ℕ} (x : Fin (n + 1) → ℂ)
    (B : Set ℂ) (G : Set (ℂ × ℂ)) (hG : ∀ z, (z, z) ∉ G) (j : Fin (n + 1)) :
    iidExclusionTerm (B.indicator 1) (Gᶜ.indicator 1) j x =
      if x j ∈ B ∧ ∀ k, (x j, x k) ∉ G then (1 : ℝ) else 0 := by
  classical
  have hAll : (∀ k : Fin n, (x j, x (j.succAbove k)) ∉ G) ↔ ∀ k, (x j, x k) ∉ G := by
    rw [j.forall_iff_succAbove]
    exact ⟨fun h ↦ ⟨hG _, h⟩, And.right⟩
  unfold iidExclusionTerm
  by_cases hB : x j ∈ B
  · rw [indicator_of_mem hB, Pi.one_apply, one_mul]
    by_cases h : ∀ k : Fin n, (x j, x (j.succAbove k)) ∉ G
    · rw [ite_eq_left ⟨hB, hAll.mp h⟩]
      exact Finset.prod_eq_one fun k _ ↦ indicator_of_mem (h k) _
    · have hNo : ¬ (x j ∈ B ∧ ∀ k, (x j, x k) ∉ G) := fun hp ↦ h (hAll.mpr hp.2)
      rw [ite_eq_right hNo]
      push Not at h
      obtain ⟨k, hk⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem (not_not.mpr hk) _)
  · rw [indicator_of_notMem hB, zero_mul, ite_eq_right (fun hp ↦ hB hp.1)]

theorem real_inter_preimage_eq_integral_of_boundedBorel
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → ℂ) (Q : Set X) {g : ℂ → ℝ} (hg : Integrable g volume)
    (hLaw : ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
      μ.real (Q ∩ F ⁻¹' B) = ∫ z in B, g z)
    {B : Set ℂ} (hB : MeasurableSet B) :
    μ.real (Q ∩ F ⁻¹' B) = ∫ z in B, g z := by
  let V (n : ℕ) := B ∩ ball (0 : ℂ) (n + 1 : ℕ)
  let E (n : ℕ) := Q ∩ F ⁻¹' V n
  have hV : Monotone V := by
    intro n m hnm
    exact inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hnm))
  have hVU : (⋃ n, V n) = B := by
    ext z
    refine ⟨fun h ↦ (mem_iUnion.mp h).choose_spec.1, fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n, h, mem_ball_zero_iff.mpr (hn.trans_le (by exact_mod_cast Nat.le_succ n))⟩
  have hEU : (⋃ n, E n) = Q ∩ F ⁻¹' B := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact ⟨hn.1, hn.2.1⟩
    · intro hp
      have hIn : F p ∈ ⋃ n, V n := hVU.symm ▸ hp.2
      obtain ⟨n, hn⟩ := mem_iUnion.mp hIn
      exact mem_iUnion.mpr ⟨n, hp.1, hn⟩
  have hProb : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 (μ.real (Q ∩ F ⁻¹' B))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := E)
      (fun n m hnm p hp ↦ ⟨hp.1, hV hnm hp.2⟩)
    rw [hEU] at h
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h
  have hVM (n : ℕ) : MeasurableSet (V n) := hB.inter measurableSet_ball
  have hLim := tendsto_setIntegral_of_monotone (μ := volume) (f := g) hVM hV hg.integrableOn
  rw [hVU] at hLim
  apply tendsto_nhds_unique hProb
  refine hLim.congr fun n ↦ ?_
  exact (hLaw (V n) (hVM n) (isBounded_ball.subset inter_subset_right)).symm

namespace PlanarPoissonSample

def exclusionDensity (G : Set (ℂ × ℂ)) (z : ℂ) : ℝ :=
  Real.exp (-volume.real (Prod.mk z ⁻¹' G))

theorem measurable_exclusionDensity {G : Set (ℂ × ℂ)} (hG : MeasurableSet G) :
    Measurable (exclusionDensity G) :=
  Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hG)).neg)

set_option maxHeartbeats 6000000 in
theorem integral_windowReadout_eq_measureReal_of_ae_indicator {D : Set ℂ}
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    {Q : Set State} (hQ : MeasurableSet Q) {f : FinitePlanarPoisson.State → ℝ} (hf : Measurable f)
    (hRead : ∀ᵐ p ∂law, ∀ x : FinitePlanarPoisson.State,
      (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D →
        f x = Q.indicator (1 : State → ℝ) p) :
    (∫ p, f p ∂FinitePlanarPoisson.stateLaw ((volume : Measure ℂ).restrict D)) = law.real Q := by
  let σ := (volume : Measure ℂ).restrict D
  letI : IsFiniteMeasure σ := by
    constructor
    change (volume.restrict D) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hDb
  let μ := FinitePlanarPoisson.stateLaw σ
  let U := restrictedConfiguration D
  let V := FinitePlanarPoisson.configuration
  have hU : Measurable U := measurable_restrictedConfiguration hD hDb
  have hV : Measurable V := FinitePlanarPoisson.continuous_configuration.measurable
  have hMap : law.map U = μ.map V := map_law_restrictedConfiguration hD hDb
  obtain ⟨P, hFirst, hSecond, hConfig⟩ := exists_exactObservationCoupling law μ hU hV hMap
  have hSrc : MeasurePreserving Prod.fst P law := ⟨measurable_fst, hFirst⟩
  let g := Q.indicator (1 : State → ℝ)
  have hg : Measurable g := measurable_const.indicator hQ
  have hVal : ∀ᵐ x ∂P, f x.2 = g x.1 := by
    filter_upwards [hConfig, hSrc.quasiMeasurePreserving.ae hRead] with x hx hR
    exact hR x.2 (congrArg PlanarVagueMeasure.measure hx.symm)
  change (∫ p, f p ∂μ) = law.real Q
  calc
    _ = ∫ x, f x.2 ∂P := by rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, hSecond]
    _ = ∫ x, g x.1 ∂P := integral_congr_ae hVal
    _ = _ := by
        have hProjection : AEMeasurable (fun x : State × FinitePlanarPoisson.State ↦ x.1) P := measurable_fst.aemeasurable
        rw [← integral_map hProjection hg.aestronglyMeasurable, hFirst]
        exact integral_indicator_one hQ

set_option maxHeartbeats 7500000 in
theorem real_exclusionReadout_eq_integral_of_ae_indicator {B D : Set ℂ} {G : Set (ℂ × ℂ)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hDPos : volume D ≠ 0) (hBD : B ⊆ D) (hG : MeasurableSet G)
    (hGuard : ∀ z ∈ B, Prod.mk z ⁻¹' G ⊆ D)
    {Q : Set State} (hQ : MeasurableSet Q)
    (hRead : ∀ᵐ p ∂law, ∀ x : FinitePlanarPoisson.State,
      (FinitePlanarPoisson.configuration x).measure = (atoms p).restrict D →
        FinitePlanarPoisson.competitorFreeCandidateCount B G x = Q.indicator (1 : State → ℝ) p) :
    law.real Q = ∫ z in B, exclusionDensity G z := by
  let σ := (volume : Measure ℂ).restrict D
  letI : IsFiniteMeasure σ := by
    constructor
    change (volume.restrict D) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hDb
  have hPos : σ univ ≠ 0 := by
    change volume.restrict D univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact hDPos
  let μ := FinitePlanarPoisson.stateLaw σ
  let f := FinitePlanarPoisson.competitorFreeCandidateCount B G
  have hf : Measurable f := FinitePlanarPoisson.measurable_competitorFreeCandidateCount hB hG
  have hTransfer : (∫ p, f p ∂μ) = law.real Q :=
    integral_windowReadout_eq_measureReal_of_ae_indicator hD hDb hQ hf hRead
  rw [← hTransfer]
  have h := FinitePlanarPoisson.integral_competitorFreeCandidateCount σ hPos hB hG
  change (∫ p, f p ∂μ) = _ at h
  rw [h]
  change (∫ z in B, Real.exp (-σ.real (Prod.mk z ⁻¹' G)) ∂volume.restrict D) = _
  rw [Measure.restrict_restrict hB, inter_eq_left.mpr hBD]
  apply setIntegral_congr_fun hB
  intro z hz
  have hM : MeasurableSet (Prod.mk z ⁻¹' G) := hG.preimage measurable_prodMk_left
  change Real.exp (-((volume.restrict D) (Prod.mk z ⁻¹' G)).toReal) =
    Real.exp (-(volume (Prod.mk z ⁻¹' G)).toReal)
  rw [Measure.restrict_apply hM, inter_eq_left.mpr (hGuard z hz)]

end PlanarPoissonSample

end NHBandPoisson
