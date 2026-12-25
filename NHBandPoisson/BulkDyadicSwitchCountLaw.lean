module

public import NHBandPoisson.BulkJointNearestPairGapAtSeparation
public import NHBandPoisson.PoissonSegmentSwitchInteger

/-! The actual ring and its open cut have the same limiting
nearest-change counts on a fixed unfolded segment grid. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open PlanarPoissonSample

def bandNearestPositionAtOffset {W L : ℕ} (s : ℝ) (z t : ℂ) (v : Bool) (A : BandMatrix W L) : ℂ :=
  rankedUnfoldedBandSpectrum s (z+t/(s : ℂ)) (cutPairView A v) 0 + t

theorem measurable_bandNearestPositionAtOffset {W L : ℕ} (s : ℝ) (z t : ℂ) (v : Bool) :
    Measurable (bandNearestPositionAtOffset (W := W) (L := L) s z t v) :=
  (((measurable_pi_apply 0).comp (measurable_rankedUnfoldedBandSpectrum s _)).comp
    (measurable_cutPairView W L v)).add_const t

def bandDyadicNearestSwitchCount {W L : ℕ} (s : ℝ) (z a b : ℂ) (k : ℕ) (v : Bool) (A : BandMatrix W L) : ℕ :=
  ∑ i ∈ Finset.range (2^k),
    if bandNearestPositionAtOffset s z (dyadicSegmentCenter a b k i) v A ≠
        bandNearestPositionAtOffset s z (dyadicSegmentCenter a b k (i+1)) v A then 1 else 0

theorem measurable_bandDyadicNearestSwitchCount {W L : ℕ} (s : ℝ) (z a b : ℂ) (k : ℕ) (v : Bool) :
    Measurable (bandDyadicNearestSwitchCount (W := W) (L := L) s z a b k v) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun
    (measurable_bandNearestPositionAtOffset s z _ v) (measurable_bandNearestPositionAtOffset s z _ v)).compl
    measurable_const measurable_const

theorem bandDyadicNearestSwitchCount_le {W L : ℕ} (s : ℝ) (z a b : ℂ) (k : ℕ) (v : Bool) (A : BandMatrix W L) :
    bandDyadicNearestSwitchCount s z a b k v A ≤ 2^k := by
  unfold bandDyadicNearestSwitchCount
  calc
    _ ≤ ∑ _ ∈ Finset.range (2^k), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> simp
    _ = _ := by simp

def bandJointDyadicNearestSwitchCount {W L : ℕ} (s : ℝ) (z a b : ℂ) (k : ℕ) (A : BandMatrix W L) : ℕ × ℕ :=
  (bandDyadicNearestSwitchCount s z a b k false A, bandDyadicNearestSwitchCount s z a b k true A)

theorem measurable_bandJointDyadicNearestSwitchCount {W L : ℕ} (s : ℝ) (z a b : ℂ) (k : ℕ) :
    Measurable (bandJointDyadicNearestSwitchCount (W := W) (L := L) s z a b k) :=
  (measurable_bandDyadicNearestSwitchCount _ _ _ _ _ _).prodMk
    (measurable_bandDyadicNearestSwitchCount _ _ _ _ _ _)

set_option maxHeartbeats 14500000 in
theorem tendsto_bandJointDyadicNearestSwitchCountLaw
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (a b : ℂ) (k : ℕ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    let μ n := matrixLaw (W n) (L n)
    let G := dyadicNearestSwitchCount a b k
    TendstoUniformly (fun n S ↦ ((μ n).map (bandJointDyadicNearestSwitchCount (s n) (z n) a b k)).real S)
      (fun S ↦ (law.map (fun p ↦ (G p,G p))).real S) atTop ∧
    ∀ v : Bool, Tendsto (fun n ↦ ∫ A, (bandDyadicNearestSwitchCount (s n) (z n) a b k v A : ℝ) ∂μ n)
      atTop (𝓝 (∫ p, (G p : ℝ) ∂law)) := by
  intro s μ G
  let o (_ : ℕ) (_ : Unit) := (0 : ℂ)
  let R (_ : ℕ) := (0 : ℝ)
  let d (_ : Unit) (j : ℕ) := dyadicSegmentCenter a b k j
  let e (_ : ℕ) := d
  have hR (n : ℕ) : 0 ≤ R n := le_rfl
  have hO (n : ℕ) (c : Unit) : ‖o n c‖ ≤ R n := by simp [o, R]
  have hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) := by
    simpa [poissonObservationErrorScale, R] using hScale.sqrt.sqrt.const_mul (((1+1 : ℝ)^2)*Real.sqrt (1+1))
  have hSep (c c' : Unit) (h : c ≠ c') : Tendsto (fun n ↦ dist (o n c) (o n c')) atTop atTop :=
    (h (Subsingleton.elim _ _)).elim
  have he (c : Unit) (i : ℕ) : Tendsto (fun n ↦ e n c i) atTop (𝓝 (d c i)) := tendsto_const_nhds
  obtain ⟨P,hTarget,hSource,_,hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    Unit o R hR hO hGrowth hSep z hz ℕ d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let Ω := ((Unit → State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1 ()
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd,hSource n⟩
  have hτ : MeasurePreserving τ P law :=
    (MeasurePreserving.mk (measurable_pi_apply ()) (map_independentPlanarPoissonSampleLaw_eval ())).comp
      ⟨measurable_fst.comp measurable_fst,hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let F n v := bandDyadicNearestSwitchCount (W := W n) (L := L n) (s n) (z n) a b k v
  have hF n v : Measurable (F n v) := measurable_bandDyadicNearestSwitchCount _ _ _ _ _ _
  have hG : Measurable G := measurable_dyadicNearestSwitchCount _ _ _
  have hEq : ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ v : Bool, F n v (π n p) = G (τ p) := by
    filter_upwards [hAS] with p hp
    apply eventually_all.mpr
    intro v
    have hEdge : ∀ᶠ n in atTop, ∀ i : Fin (2^k),
        bandNearestPositionAtOffset (s n) (z n) (d () i) v (π n p) =
          bandNearestPositionAtOffset (s n) (z n) (d () (i.val+1)) v (π n p) ↔
        nearestAtomAt (d () i) (τ p) = nearestAtomAt (d () (i.val+1)) (τ p) := by
      apply eventually_all.mpr
      intro i
      simpa [bandNearestPositionAtOffset, nearestAtomAt, π, τ, d, e, o, s]
        using (hp v false).2.2.2.2 () i.val (i.val+1) 0 0
    filter_upwards [hEdge] with n hn
    unfold F G bandDyadicNearestSwitchCount dyadicNearestSwitchCount
    apply Finset.sum_congr rfl
    intro i hi
    change (if bandNearestPositionAtOffset (s n) (z n) (d () i) v (π n p) ≠
        bandNearestPositionAtOffset (s n) (z n) (d () (i+1)) v (π n p) then 1 else 0) =
      nearestSwitchIndicator (d () i) (d () (i+1)) (τ p)
    have h := hn ⟨i,Finset.mem_range.mp hi⟩
    change bandNearestPositionAtOffset (s n) (z n) (d () i) v (π n p) =
      bandNearestPositionAtOffset (s n) (z n) (d () (i+1)) v (π n p) ↔
      nearestAtomAt (d () i) (τ p) = nearestAtomAt (d () (i+1)) (τ p) at h
    unfold nearestSwitchIndicator
    by_cases hz : nearestAtomAt (d () i) (τ p) = nearestAtomAt (d () (i+1)) (τ p)
    · exact (if_neg (not_not.mpr (h.mpr hz))).trans (if_neg (not_not.mpr hz)).symm
    · exact (if_pos (mt h.mp hz)).trans (if_pos hz).symm
  refine ⟨?_,?_⟩
  · exact tendstoUniformly_labelLaw_of_ae_eventually_eq P μ law hπ hτ
      (fun n ↦ (hF n false).prodMk (hF n true)) (hG.prodMk hG)
      (hEq.mono fun _ hp ↦ hp.mono fun _ hn ↦ Prod.ext (hn false) (hn true))
  · intro v
    let I n (A : BandMatrix (W n) (L n)) := (F n v A : ℝ)
    let J (p : State) := (G p : ℝ)
    have hCast : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
    have hI n : Measurable (I n) := hCast.comp (hF n v)
    have hJ : Measurable J := hCast.comp hG
    have hInt := tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ (2 : ℝ)^k)
      (fun n ↦ ((hI n).comp (hπ n).measurable).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun p ↦ by
        change ‖(F n v (π n p) : ℝ)‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
        exact_mod_cast bandDyadicNearestSwitchCount_le (s n) (z n) a b k v (π n p))
      (hEq.mono fun p hp ↦ tendsto_const_nhds.congr' (hp.mono fun n hn ↦
        congrArg (fun j : ℕ ↦ (j : ℝ)) (hn v).symm))
    have hIntegral n : (∫ p, I n (π n p) ∂P) = ∫ A, I n A ∂μ n := by
      rw [← (hπ n).map_eq, integral_map (hπ n).aemeasurable (hI n).aestronglyMeasurable]
    have hLimit : (∫ p, J (τ p) ∂P) = ∫ p, J p ∂law := by
      rw [← hτ.map_eq, integral_map hτ.aemeasurable hJ.aestronglyMeasurable]
    change Tendsto (fun n ↦ ∫ p, I n (π n p) ∂P) atTop (𝓝 (∫ p, J (τ p) ∂P)) at hInt
    simpa only [hIntegral,hLimit] using hInt

end NHBandPoisson
