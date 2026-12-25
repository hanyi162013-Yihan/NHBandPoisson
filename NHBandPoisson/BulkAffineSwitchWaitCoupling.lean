module

public import NHBandPoisson.BulkAffineGeometricSwitchTimes
public import NHBandPoisson.GeometricNearestTieWait
public import NHBandPoisson.PoissonAffineSwitchWait

/-! Whole-line backward and forward geometric switch distances converge
on the ordered spectral coupling in both matrix views. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandAffinePositiveSwitchWait {W L : ℕ} (s : ℝ) (z a u : ℂ) (A : BandMatrix W L) : ℝ≥0∞ :=
  geometricNearestTieWait (fun i ↦ u⁻¹*(bandSegmentUnfoldedPoints s z A i-a))

theorem measurable_bandAffinePositiveSwitchWait {W L : ℕ} (s : ℝ) (z a u : ℂ) :
    Measurable (bandAffinePositiveSwitchWait (W := W) (L := L) s z a u) :=
  measurable_geometricNearestTieWait
    (fun i ↦ (((measurable_pi_apply i).comp (measurable_unfoldedRingEigenvalues s z)).sub_const a).const_mul u⁻¹)

theorem bandAffinePositiveSwitchWait_lt_ofReal_iff {W L : ℕ}
    (s : ℝ) (z a u : ℂ) (hu : ‖u‖ = 1) (A : BandMatrix W L) (r : ℝ) :
    bandAffinePositiveSwitchWait s z a u A < ENNReal.ofReal r ↔
      (bandAffineSegmentTieTimes s z a u r A).Nonempty := by
  rw [bandAffinePositiveSwitchWait,bandAffineSegmentTieTimes,
    affineNearestTieTimes_eq_normalized _ _ _ hu,geometricNearestTieWait_lt_ofReal_iff]

def bandJointAffineSwitchWaitPair {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) (A : BandMatrix W L) (i : I) (v : Bool) : ℝ≥0∞ × ℝ≥0∞ :=
  (bandAffinePositiveSwitchWait s z (a i) (-u i) (cutPairView A v),
    bandAffinePositiveSwitchWait s z (a i) (u i) (cutPairView A v))

theorem measurable_bandJointAffineSwitchWaitPair {I : Type*} {W L : ℕ} (s : ℝ) (z : ℂ)
    (a u : I → ℂ) :
    Measurable (bandJointAffineSwitchWaitPair (W := W) (L := L) s z a u) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun v ↦
    ((measurable_bandAffinePositiveSwitchWait s z (a i) (-u i)).prodMk
      (measurable_bandAffinePositiveSwitchWait s z (a i) (u i))).comp (measurable_cutPairView W L v)

def poissonDiagonalAffineSwitchWaitPair {I : Type*} (a u : I → ℂ)
    (p : State) (i : I) (_ : Bool) : ℝ≥0∞ × ℝ≥0∞ :=
  affineSwitchWaitPair (a i) (u i) p

theorem measurable_poissonDiagonalAffineSwitchWaitPair {I : Type*} (a u : I → ℂ) :
    Measurable (poissonDiagonalAffineSwitchWaitPair a u) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦ measurable_affineSwitchWaitPair (a i) (u i)

theorem ae_bandMovingAffineSegmentTieTimes_nonempty_iff
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    (aₙ uₙ : ℕ → ℂ) (huₙ : ∀ n, ‖uₙ n‖ = 1)
    (a u : ℂ) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (hA : Tendsto aₙ atTop (𝓝 a)) (hU : Tendsto uₙ atTop (𝓝 u)) :
    ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ v : Bool,
      (bandAffineSegmentTieTimes (s n) (z n) (aₙ n) (uₙ n) r (cutPairView (p.2 n) v)).Nonempty ↔
        (affineNearestTieTimes (radialSpectralPoint p.1.1) a u ∩ Ioo 0 r).Nonempty := by
  filter_upwards [ae_bandMovingAffineGeometricSwitchTime_on_orderedCoupling W L s z hN P hTarget hAS
    aₙ uₙ (fun _ ↦ r) huₙ (fun _ ↦ hr) a u hu hr hA hU tendsto_const_nhds]
    with p ⟨E,_,T,F,hT,_,_,hTie⟩
  filter_upwards [hTie] with n hn
  intro v
  rw [(hn v).2,hT]
  constructor
  · rintro ⟨_,j,rfl⟩
    exact ⟨T j,j,rfl⟩
  · rintro ⟨_,j,rfl⟩
    exact ⟨F n v j,j,rfl⟩

set_option maxHeartbeats 6000000 in
theorem exists_bandMovingAffineSwitchWaitCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I : Type*} [Countable I]
    (aₙ uₙ : ℕ → I → ℂ) (huₙ : ∀ n i, ‖uₙ n i‖ = 1)
    (a u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hU : ∀ i, Tendsto (fun n ↦ uₙ n i) atTop (𝓝 (u i))) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, Tendsto (fun n ↦ bandJointAffineSwitchWaitPair (s n) (z n) (aₙ n) (uₙ n) (p.2 n))
        atTop (𝓝 (poissonDiagonalAffineSwitchWaitPair a u p.1.1)) := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  let X (n : ℕ) (p : Ω) := bandJointAffineSwitchWaitPair (s n) (z n) (aₙ n) (uₙ n) (p.2 n)
  let Y (p : Ω) := poissonDiagonalAffineSwitchWaitPair a u (τ p)
  have hAll (i : I) (q : ℚ) : ∀ᵐ p ∂P, 0 < (q:ℝ) → ∀ᶠ n in atTop, ∀ v : Bool,
      ((X n p i v).1 < ENNReal.ofReal q ↔ (Y p i v).1 < ENNReal.ofReal q) ∧
      ((X n p i v).2 < ENNReal.ofReal q ↔ (Y p i v).2 < ENNReal.ofReal q) := by
    by_cases hq : 0 < (q:ℝ)
    · have hForward := ae_bandMovingAffineSegmentTieTimes_nonempty_iff W L s z hN P hTarget hAS
        (fun n ↦ aₙ n i) (fun n ↦ uₙ n i) (fun n ↦ huₙ n i) (a i) (u i) (hu i) hq (hA i) (hU i)
      have hBackward := ae_bandMovingAffineSegmentTieTimes_nonempty_iff W L s z hN P hTarget hAS
        (fun n ↦ aₙ n i) (fun n ↦ -uₙ n i) (fun n ↦ by rw [norm_neg,huₙ])
        (a i) (-u i) (by rw [norm_neg,hu]) hq (hA i) (hU i).neg
      filter_upwards [hBackward,hForward,
        hτ.quasiMeasurePreserving.ae (ae_affineSwitchWaitPair_lt_ofReal_iff (a i) (u i) (hu i) q)]
        with p hb hf hp
      intro _
      filter_upwards [hb,hf] with n hbn hfn
      intro v
      change (bandAffinePositiveSwitchWait (s n) (z n) (aₙ n i) (-uₙ n i) (cutPairView (p.2 n) v) < _ ↔
          (affineSwitchWaitPair (a i) (u i) (τ p)).1 < _) ∧
        (bandAffinePositiveSwitchWait (s n) (z n) (aₙ n i) (uₙ n i) (cutPairView (p.2 n) v) < _ ↔
          (affineSwitchWaitPair (a i) (u i) (τ p)).2 < _)
      rw [bandAffinePositiveSwitchWait_lt_ofReal_iff _ _ _ _ (by rw [norm_neg,huₙ]),
        bandAffinePositiveSwitchWait_lt_ofReal_iff _ _ _ _ (huₙ n i),hp.1,hp.2]
      exact ⟨hbn v,hfn v⟩
    · exact ae_of_all _ fun _ h ↦ (hq h).elim
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hAll i)] with p hp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro v
  exact (tendsto_ennreal_of_eventually_lt_ofReal_rat
    (fun q hq ↦ (hp i q hq).mono fun _ hn ↦ (hn v).1)).prodMk_nhds
      (tendsto_ennreal_of_eventually_lt_ofReal_rat
        (fun q hq ↦ (hp i q hq).mono fun _ hn ↦ (hn v).2))

end NHBandPoisson
