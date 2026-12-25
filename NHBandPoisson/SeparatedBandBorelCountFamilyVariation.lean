module

public import NHBandPoisson.SeparatedPoissonBorelCountFamilies
public import NHBandPoisson.SeparatedPoissonGridCountVariation

/-! Any fixed Borel count families around separated centers converge in
total variation to count families from independent Poisson samples. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem map_independentPlanarPoissonSampleLaw_borelCountFamilies
    {C : Type u} {J : Type*} [Fintype J] (E : Finset C) {B : E → J → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) :
    (independentPlanarPoissonSampleLaw C).map
      (fun q (c : E) j ↦ PlanarPoissonSample.borelWindowCount (B c j) (q c.val)) =
      Measure.pi (fun c ↦ PlanarPoissonSample.borelWindowCountVectorLaw (B c)) := by
  let F (x : E → PlanarPoissonSample.State) c j := PlanarPoissonSample.borelWindowCount (B c j) (x c)
  let R := E.restrict (π := fun _ : C ↦ PlanarPoissonSample.State)
  have hR : Measurable R := measurable_pi_iff.mpr fun c ↦ measurable_pi_apply c.val
  have hBorel c : Measurable (fun x j ↦ PlanarPoissonSample.borelWindowCount (B c j) x) :=
    PlanarPoissonSample.measurable_borelWindowCountVector (hB c)
  have hF : Measurable F := measurable_pi_iff.mpr fun c ↦ (hBorel c).comp (measurable_pi_apply c)
  change (independentPlanarPoissonSampleLaw C).map (F ∘ R) = _
  rw [← Measure.map_map hF hR, show (independentPlanarPoissonSampleLaw C).map R =
      Measure.pi (fun _ : E ↦ PlanarPoissonSample.law) from Measure.infinitePi_map_restrict _ (I := E)]
  exact Measure.pi_map_pi (fun c ↦ (hBorel c).aemeasurable)

set_option maxHeartbeats 8100000 in
theorem eventually_recenteredBand_borelCountFamilies_variation
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} (hLimit : BulkTranslatedBorelWindowCountVariation.{u} μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (hν : ∀ n, 0 < bulkMeanDensityLimit (W n) (z n))
    (E : Finset C) {J : Type} [Fintype J] {B : E → J → Set ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ c j, MeasurableSet (B c j)) (hBK : ∀ c j, B c j ⊆ closedBall (0 : ℂ) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set (E → J → ℕ),
      let s := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n + a n c / (s : ℂ)
      |((μ (W n) (L n)).map (fun A (c : E) j ↦ scaledBandWindowCount s (v c.val) (B c j) A)).real S -
        ((independentPlanarPoissonSampleLaw C).map (fun p (c : E) j ↦
          PlanarPoissonSample.borelWindowCount (B c j) (p c.val))).real S| ≤ ε := by
  classical
  let V (p : E × J) := B p.1 p.2
  let a' (n : ℕ) (p : E × J) := a n p.1.val
  let R' n := 2 * R n + 1 + K
  have hR' n : 0 < R' n := by dsimp [R']; linarith [hR n]
  have hA' n p : K + ‖a' n p‖ ≤ R' n := by dsimp [a', R']; linarith [hR n, hA n p.1.val]
  have hRG : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (R' n + 1)) atTop (𝓝 0) := by
    have hEq n : R' n + 1 = (2 * R n + 1) + (K + 1) := by unfold R'; ring
    simp_rw [hEq]
    exact tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n * L n)
      (fun n ↦ 2 * R n + 1) (fun n ↦ by linarith [hR n]) hGrowth (by linarith)
  have hApart : ∀ᶠ n in atTop, ∀ c c' : E, c ≠ c' → 2 * K < dist (a n c.val) (a n c'.val) := by
    apply eventually_all.mpr
    intro c
    apply eventually_all.mpr
    intro c'
    by_cases h : c = c'
    · exact Eventually.of_forall fun n hn ↦ (hn h).elim
    · exact ((hSep c.val c'.val (fun he ↦ h (Subtype.ext he))).eventually_gt_atTop _).mono fun _ hn _ ↦ hn
  have hTV := hLimit δ hδ hδ' W L hW hL hN hScale (E × J) V K
    (fun p ↦ hB p.1 p.2) (fun p ↦ hBK p.1 p.2) a' R' hR' hA' hRG ε hε
  filter_upwards [hTV, hApart] with n hTVn hApartN
  intro S s v
  let U (p : E × J) := translatedWindow (a' n p) (V p)
  let e := MeasurableEquiv.curry E J ℕ
  let f (A : BandMatrix (W n) (L n)) (p : E × J) := scaledBandWindowCount s (z n) (U p) A
  have hU p : MeasurableSet (U p) := measurableSet_translatedWindow _ (hB p.1 p.2)
  have hf : Measurable f := measurable_scaledBandWindowCountVector s (z n) hU
  have hs : s ≠ 0 := (Real.sqrt_pos_of_pos (mul_pos (by
    exact_mod_cast Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega)) (hν n))).ne'
  have hRead : e ∘ f = fun A (c : E) j ↦ scaledBandWindowCount s (v c.val) (B c j) A := by
    funext A c j
    change scaledBandWindowCount s (z n) (translatedWindow (a n c.val) (B c j)) A = _
    exact scaledBandWindowCount_translatedWindow hs _ _ _ _
  have hSepN c c' (hne : c ≠ c') j j' :
      Disjoint (translatedWindow (a n c.val) (B c j)) (translatedWindow (a n c'.val) (B c' j')) :=
    disjoint_translatedWindow_of_separation (hBK c j) (hBK c' j') (hApartN _ _ hne)
  have hTarget : (PlanarPoissonSample.borelWindowCountVectorLaw U).map e =
      Measure.pi (fun c ↦ PlanarPoissonSample.borelWindowCountVectorLaw (B c)) := by
    unfold PlanarPoissonSample.borelWindowCountVectorLaw
    rw [Measure.map_map e.measurable (PlanarPoissonSample.measurable_borelWindowCountVector hU)]
    change PlanarPoissonSample.law.map (fun x c j ↦ PlanarPoissonSample.borelWindowCount
      (translatedWindow (a n c.val) (B c j)) x) =
      Measure.pi (fun c ↦ PlanarPoissonSample.borelWindowCountVectorLaw (B c))
    exact PlanarPoissonSample.map_law_separatedTranslatedBorelCountFamilies B
      (fun c ↦ a n c.val) hB (fun c j ↦ isBounded_closedBall.subset (hBK c j)) hSepN
  rw [← hRead, ← Measure.map_map e.measurable hf, map_independentPlanarPoissonSampleLaw_borelCountFamilies E hB,
    ← hTarget]
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [map_measureReal_apply e.measurable hS, map_measureReal_apply e.measurable hS]
  exact hTVn (z n) (hz n) (e ⁻¹' S)

end NHBandPoisson
