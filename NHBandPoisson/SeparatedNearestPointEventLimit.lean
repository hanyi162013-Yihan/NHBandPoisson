module

public import NHBandPoisson.SeparatedRingOpenBothScaleRankMembershipCoupling
public import NHBandPoisson.DiscreteObservationMismatch
public import NHBandPoisson.PoissonPlaneRankDensity

/-! A finite family of prescribed rank events at distinct centers has
an explicit independent product probability in the limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology BigOperators

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 12000000 in
theorem tendsto_ringOpenSeparatedRankWindowEvents_density
    (hCoupling : BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (E : Finset C) (ordinaryOpen native : C → Bool) (q : C → ℕ)
    (U : C → Set ℂ) (hU : ∀ c, MeasurableSet (U c)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let t n (native : Bool) c := if native then
      Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A | ∀ c : E,
      rankedUnfoldedBandSpectrum (t n (native c.val) c.val) (v n c.val) (cutPairView A (ordinaryOpen c.val))
        (q c.val) ∈ U c.val})
      atTop (𝓝 (∏ c : E, ((volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal
        (Real.exp (-radialArea z) * radialArea z ^ q c.val / ((q c.val).factorial : ℝ)))).real (U c.val))) := by
  intro s v t
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz
    (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty) (fun _ _ ↦ Bornology.isBounded_empty)
    (fun c _ ↦ U c) (fun c _ ↦ hU c)
  let A n := BandMatrix (W n) (L n)
  let Y := C → PlanarPoissonSample.State
  let S := (Y × ℝ) × (∀ n, A n)
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let V n (A : A n) (c : E) := rankedUnfoldedBandSpectrum (t n (native c.val) c.val) (v n c.val)
    (cutPairView A (ordinaryOpen c.val)) (q c.val)
  let T (c : E) (y : PlanarPoissonSample.State) := PlanarPoissonSample.radialSpectralPoint y (q c.val)
  let F n : Set (A n) := {A | ∀ c : E, V n A c ∈ U c.val}
  let G : Set Y := {y | ∀ c : E, T c (y c.val) ∈ U c.val}
  have hV n (c : E) : Measurable (fun A ↦ V n A c) :=
    (measurable_pi_apply (q c.val)).comp
      ((measurable_rankedUnfoldedBandSpectrum (t n (native c.val) c.val) (v n c.val)).comp
        (measurable_cutPairView _ _ (ordinaryOpen c.val)))
  have hT (c : E) : Measurable (T c) := PlanarPoissonSample.measurable_radialSpectralPoint _
  have hF n : MeasurableSet (F n) := by
    simp only [F, Set.ofPred_forall]
    exact MeasurableSet.iInter fun c ↦ hV n c (hU c.val)
  have hG : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter fun c ↦ ((hT c).comp (measurable_pi_apply c.val)) (hU c.val)
  have hMem : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∈ π n ⁻¹' F n ↔ p ∈ τ ⁻¹' G := by
    filter_upwards [hAS] with p hp
    have hAgreement : ∀ᶠ n in atTop, ∀ c : E, V n (π n p) c ∈ U c.val ↔ T c (τ p c.val) ∈ U c.val :=
      eventually_all.mpr fun c ↦ (hp (ordinaryOpen c.val) (native c.val)).2.2 c.val (q c.val) 0
    exact hAgreement.mono fun _ h ↦ forall_congr' h
  have hProb := tendsto_setIntegral_of_ae_eventually_mem_iff P (fun _ ↦ measurable_const (a := (1 : ℝ)))
    (fun n ↦ hπ n (hF n)) (hτ hG) zero_le_one (fun _ _ ↦ by simp)
    (hMem.mono fun _ h ↦ ⟨tendsto_const_nhds, h⟩)
  have hReal : Tendsto (fun n ↦ P.real (π n ⁻¹' F n)) atTop (𝓝 (P.real (τ ⁻¹' G))) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hProb
  have hTargetF : P.real (τ ⁻¹' G) = ∏ c : E, ((volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal
      (Real.exp (-radialArea z) * radialArea z ^ q c.val / ((q c.val).factorial : ℝ)))).real (U c.val) := by
    rw [← map_measureReal_apply hτ hG, hTarget]
    let Z := E.restrict (π := fun _ : C ↦ PlanarPoissonSample.State)
    let B (c : E) := T c ⁻¹' U c.val
    have hZ : Measurable Z := measurable_pi_iff.mpr fun c ↦ measurable_pi_apply c.val
    have hB c : MeasurableSet (B c) := hT c (hU c.val)
    have hBZ : MeasurableSet (univ.pi B) := MeasurableSet.univ_pi hB
    have hEq : G = Z ⁻¹' univ.pi B := by ext y; simp [G, B, Z, Set.mem_pi]
    rw [hEq, ← map_measureReal_apply hZ hBZ,
      show (independentPlanarPoissonSampleLaw C).map Z = Measure.pi (fun _ : E ↦ PlanarPoissonSample.law) from
        Measure.infinitePi_map_restrict _ (I := E)]
    simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro c _
    rw [show PlanarPoissonSample.law (B c) = (PlanarPoissonSample.law.map (T c)) (U c.val) from
      (Measure.map_apply (hT c) (hU c.val)).symm]
    rw [show PlanarPoissonSample.law.map (T c) = _ from PlanarPoissonSample.map_law_radialSpectralPoint_exp_density (q c.val)]
  rw [hTargetF] at hReal
  refine hReal.congr fun n ↦ ?_
  rw [← map_measureReal_apply (hπ n) (hF n), hSource n]

end NHBandPoisson
