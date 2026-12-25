module

public import NHBandPoisson.PoissonDirectionRingGamma
public import NHBandPoisson.PinnedPencilDerivative
public import NHBandPoisson.BoxResolventMoments

/-! Upgrade the spectral almost-everywhere estimate to every point in a
slightly smaller bulk. The event is open and the pinned vector is
continuous at a fixed point outside the minor's null set. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


open scoped Topology
variable {W : ℕ}

def event (i : Site W ℓ) (c : ℝ) (z : ℂ) : Set (BandMatrix W ℓ) :=
  {A | (z,pinnedRowCandidate A z i) ∈ violation c}

theorem measurableSet_event (i : Site W ℓ) (c : ℝ) (z : ℂ) : MeasurableSet (event i c z) := by
  have h : Measurable (fun A : BandMatrix W ℓ ↦ (z,A)) := measurable_const.prodMk measurable_id
  exact ((measurable_observation i).comp h) (isOpen_violation c).measurableSet

def risk (i : Site W ℓ) (c : ℝ) (z : ℂ) := matrixLaw W ℓ (event i c z)

theorem measurable_risk (i : Site W ℓ) (c : ℝ) : Measurable (risk i c) := by
  let T : Set (ℂ × BandMatrix W ℓ) := {p | (p.1,pinnedRowCandidate p.2 p.1 i) ∈ violation c}
  have hT : MeasurableSet T := measurable_observation i (isOpen_violation c).measurableSet
  let G : ℂ × BandMatrix W ℓ → ℝ≥0∞ := T.indicator (fun _ ↦ 1)
  have hG : Measurable G := measurable_const.indicator hT
  have he : risk i c = fun z ↦ ∫⁻ A,G (z,A) ∂matrixLaw W ℓ := by
    funext z
    exact (lintegral_indicator_one (measurableSet_event i c z)).symm
  rw [he]
  exact hG.lintegral_prod_right'

theorem risk_everywhere (hW : 0 < W) (i : Site W ℓ) (c : ℝ) {B : ℝ≥0∞} {δ : ℝ}
    (h : ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ → risk i c z ≤ B)
    (z : ℂ) (hz : ‖z‖^2 < 1-δ) : risk i c z ≤ B := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp ((Measure.dense_of_ae h) z)
  have ha : ∀ᶠ n in atTop, x n ∈ bulk δ :=
    (ht.norm.pow 2).eventually (ge_mem_nhds hz)
  let μ := matrixLaw W ℓ
  let g (w : ℂ) : BandMatrix W ℓ → ℝ≥0∞ := (event i c w).indicator (fun _ ↦ 1)
  have hg (w) : Measurable (g w) := measurable_const.indicator (measurableSet_event i c w)
  have hI (w) : (∫⁻ A,g w A ∂μ) = risk i c w := lintegral_indicator_one (measurableSet_event i c w)
  rw [← hI]
  refine le_trans ?_ ((lintegral_liminf_le (μ:=μ) (f:=fun n ↦ g (x n)) (fun n ↦ hg _)).trans
    (liminf_le_of_frequently_le' (ha.mono fun n hn ↦ (hI _).trans_le (hx n hn)).frequently))
  apply lintegral_mono_ae
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z i] with A hA
  by_cases hV : A ∈ event i c z
  · have hC : ContinuousAt (fun w ↦ pinnedRowCandidate A w i) z :=
      continuousAt_pi.mpr fun j ↦ (analyticAt_pinnedRowCandidate_coord A i j z hA).continuousAt
    have hN : ∀ᶠ n in atTop, A ∈ event i c (x n) :=
      (ht.prodMk_nhds (hC.tendsto.comp ht)).eventually ((isOpen_violation c).mem_nhds hV)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hN] with n hn
    exact le_of_eq (by simp [g,hV,hn])
  · simp [g,hV]

end NHBandPoisson.DirectionRing

