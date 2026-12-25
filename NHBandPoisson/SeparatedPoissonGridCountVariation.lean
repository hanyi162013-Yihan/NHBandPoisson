module

public import NHBandPoisson.PoissonDiskGridCells
public import NHBandPoisson.SeparatedWholeSpectrumLimit

/-! Joint grid counts in separated moving windows converge in total
variation to the corresponding grid counts of independent Poisson samples. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def independentPlanarPoissonSampleLaw (C : Type*) : Measure (C → PlanarPoissonSample.State) :=
  Measure.infinitePi (fun _ : C ↦ PlanarPoissonSample.law)

instance (C : Type*) : IsProbabilityMeasure (independentPlanarPoissonSampleLaw C) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : C ↦ PlanarPoissonSample.law)))

theorem map_independentPlanarPoissonSampleLaw_eval {C : Type*} (c : C) :
    (independentPlanarPoissonSampleLaw C).map (fun y ↦ y c)=PlanarPoissonSample.law :=
  Measure.infinitePi_map_eval _ c

theorem map_independentPlanarPoissonSampleLaw_diskGridCounts {C : Type*} (E : Finset C) (k m : ℕ) :
    (independentPlanarPoissonSampleLaw C).map
      (fun q (c : E) ↦ PlanarPoissonSample.diskGridCount k m (q c.val)) =
      (planarPoissonWindowCountVectorLaw (fun p : E × Fin (m*m) ↦ diskGridCell k m p.2)).map
        (MeasurableEquiv.curry E (Fin (m*m)) ℕ) := by
  classical
  let g (q : E → PlanarPoissonSample.State) (c : E) := PlanarPoissonSample.diskGridCount k m (q c)
  have hg : Measurable g := Measurable.of_eval fun c ↦
    (PlanarPoissonSample.measurable_diskGridCount k m).comp (measurable_pi_apply c)
  have hr : Measurable (E.restrict (π:=fun _ : C ↦ PlanarPoissonSample.State)) :=
    Measurable.of_eval fun c ↦ measurable_pi_apply c.val
  have he : (independentPlanarPoissonSampleLaw C).map E.restrict =
      Measure.pi (fun _ : E ↦ PlanarPoissonSample.law) := Measure.infinitePi_map_restrict _ (I:=E)
  let σ (j : Fin (m*m)) := ProbabilityTheory.poissonMeasure (volume (diskGridCell k m j)).toNNReal
  have hCurry := Measure.infinitePi_map_curry (ι:=E) (κ:=Fin (m*m)) (X:=ℕ) (μ:=fun _ j ↦ σ j)
  simp_rw [Measure.infinitePi_eq_pi] at hCurry
  have hDis (i j : Fin (m*m)) (hij : i≠j) : volume (diskGridCell k m i∩diskGridCell k m j)=0 := by
    rw [(pairwise_disjoint_diskGridCell k m hij).inter_eq,measure_empty]
  have hGrid := (PlanarPoissonSample.map_law_diskGridCount k m).trans
    (PlanarPoissonSample.borelWindowCountVectorLaw_eq_product (measurableSet_diskGridCell k m)
      (fun i ↦ isBounded_ball.subset (diskGridCell_subset_ball k m i)) hDis)
  change (independentPlanarPoissonSampleLaw C).map (g ∘ E.restrict) = _
  rw [← Measure.map_map hg hr,he,Measure.pi_map_pi (fun _ ↦ (PlanarPoissonSample.measurable_diskGridCount k m).aemeasurable)]
  simp_rw [hGrid]
  exact hCurry.symm

universe u

set_option maxHeartbeats 2250000 in
theorem eventually_recenteredBand_diskGridCounts_variation
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hLimit : BulkTranslatedBorelWindowCountVariation.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {C : Type u} (a : ℕ → C → ℂ) (R : ℕ → ℝ) (hR : ∀ n,0≤R n) (hA : ∀ n c,‖a n c‖≤R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hSep : ∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (hν : ∀ n,0<bulkMeanDensityLimit (W n) (z n))
    (E : Finset C) (k m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ S : Set ((c : E) → Fin (m*m) → ℕ),
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      let v (c : C) := z n+a n c/(s:ℂ)
      |((μ (W n) (L n)).map (fun A (c : E) i ↦
        scaledBandWindowCount s (v c.val) (diskGridCell k m i) A)).real S-
        ((independentPlanarPoissonSampleLaw C).map (fun q (c : E) ↦
          PlanarPoissonSample.diskGridCount k m (q c.val))).real S|≤ε := by
  classical
  let J := Fin (m*m)
  let B (p : E × J) := diskGridCell k m p.2
  let a' (n : ℕ) (p : E × J) := a n p.1.val
  let R' n := 2*R n+1+(k:ℝ)
  have hR' n : 0<R' n := by
    unfold R'
    linarith only [hR n,show (0:ℝ)≤k from Nat.cast_nonneg _]
  have hA' n p : (k:ℝ)+‖a' n p‖≤R' n := by unfold a' R'; linarith only [hA n p.1.val,hR n]
  have hB p : MeasurableSet (B p) := measurableSet_diskGridCell k m p.2
  have hBK (p : E × J) : B p⊆closedBall (0:ℂ) (k:ℝ) :=
    (diskGridCell_subset_ball k m p.2).trans ball_subset_closedBall
  have hRG : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R' n+1)) atTop (𝓝 0) := by
    have he n : R' n+1=(2*R n+1)+((k:ℝ)+1) := by unfold R'; ring
    simp_rw [he]
    exact tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n*L n) (fun n ↦ 2*R n+1)
      (fun n ↦ by linarith only [hR n]) hGrowth (by positivity)
  have hS : ∀ᶠ n in atTop,∀ c c' : E,c≠c' → 2*(k:ℝ)<dist (a n c.val) (a n c'.val) := by
    apply Filter.eventually_all.mpr
    intro c
    apply Filter.eventually_all.mpr
    intro c'
    by_cases h : c=c'
    · exact Eventually.of_forall fun n hn ↦ (hn h).elim
    · exact ((hSep c.val c'.val (fun he ↦ h (Subtype.ext he))).eventually_gt_atTop _).mono fun n hn _ ↦ hn
  have hDis : ∀ᶠ n in atTop,∀ p q : E×J,p≠q →
      volume (translatedWindow (a' n p) (B p)∩translatedWindow (a' n q) (B q))=0 := by
    filter_upwards [hS] with n hn p q hpq
    have hD : Disjoint (translatedWindow (a' n p) (B p)) (translatedWindow (a' n q) (B q)) := by
      by_cases h : p.1=q.1
      · have hq : p.2≠q.2 := fun h₂ ↦ hpq (Prod.ext h h₂)
        have he : a' n p=a' n q := congrArg (fun c : E ↦ a n c.val) h
        rw [he,translatedWindow_eq_preimage,translatedWindow_eq_preimage]
        exact (pairwise_disjoint_diskGridCell k m hq).preimage _
      · exact disjoint_translatedWindow_of_separation (hBK p) (hBK q) (hn _ _ h)
    rw [hD.inter_eq,measure_empty]
  have hTV := eventually_productPoissonTranslatedWindowCountApproximation hLimit
    hδ hδ' W L hW hL hN hScale hB hBK a' R' hR' hA' hRG hDis hε
  filter_upwards [hTV] with n hn S s v
  let e := MeasurableEquiv.curry E J ℕ
  let M := μ (W n) (L n)
  let U p := translatedWindow (a' n p) (B p)
  let f (A : BandMatrix (W n) (L n)) (p : E×J) := scaledBandWindowCount s (z n) (U p) A
  have hf : Measurable f := measurable_scaledBandWindowCountVector s (z n)
    (fun p ↦ measurableSet_translatedWindow (a' n p) (hB p))
  have hs : s≠0 := (Real.sqrt_pos_of_pos (mul_pos (by
    exact_mod_cast (Nat.mul_pos (Nat.succ_le_iff.mp (hW n)) ((by decide : 0<4).trans_le (hL n)))) (hν n))).ne'
  have he : e ∘ f = fun A (c : E) (j : J) ↦ scaledBandWindowCount s (v c.val) (diskGridCell k m j) A := by
    funext A c j
    change scaledBandWindowCount s (z n) (translatedWindow (a n c.val) (diskGridCell k m j)) A=_
    exact scaledBandWindowCount_translatedWindow hs _ _ _ _
  rw [← he, ← Measure.map_map e.measurable hf, map_independentPlanarPoissonSampleLaw_diskGridCounts]
  have hSMeas : MeasurableSet S := S.to_countable.measurableSet
  rw [measureReal_def,measureReal_def,Measure.map_apply e.measurable hSMeas,Measure.map_apply e.measurable hSMeas]
  exact hn (z n) (hz n) (e ⁻¹' S)

end NHBandPoisson
