module

public import NHBandPoisson.CenteredLineSwitchMarks
public import NHBandPoisson.CountingMeasureInjectiveMap
public import NHBandPoisson.PoissonLineSwitchProcess
public import NHBandPoisson.PoissonAffineWitnessGrid

/-! The real-line switch process records the two adjacent atom
displacements as marks and is stationary under translations. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def centeredLineSwitchCountingMeasure {I : Type*} (x : I → ℂ) : Measure SegmentSwitchMark :=
  Measure.count.restrict (centeredLineSwitchMarks x)

theorem measurable_centeredLineSwitchCountingMeasure {Ω I : Type*} [MeasurableSpace Ω] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) :
    Measurable (fun p ↦ centeredLineSwitchCountingMeasure (X p)) := by
  simp_rw [centeredLineSwitchCountingMeasure,centeredLineSwitchMarks_eq_image]
  apply measurable_count_restrict_labelImage (measurableSet_mem_directedLineSwitchPairs hX)
  intro ij
  exact continuous_centeredSegmentSwitchMark.measurable.comp
    ((measurable_segmentPairTime hX ij).prodMk ((hX ij.1).prodMk (hX ij.2)))

theorem finite_centeredLineSwitchMarks_time_Icc {x : ℕ → ℂ}
    (hX : Tendsto (fun j ↦ ‖x j‖) atTop atTop) (n : ℕ) :
    (Prod.fst ⁻¹' Icc (-(n:ℝ)) n ∩ centeredLineSwitchMarks x).Finite := by
  let U : Set SegmentSwitchMark := Prod.fst ⁻¹' Icc (-(n:ℝ)) n
  have hm := (eventually_atTop.mp (hX.eventually (eventually_gt_atTop (‖x 0‖+2*(n:ℝ)))))
  obtain ⟨m,hm⟩ := hm
  let g := centeredSegmentSwitchMark ∘ segmentPairMark x x
  have hSub : U ∩ centeredLineSwitchMarks x ⊆ g '' (Iio m ×ˢ Iio m) := by
    intro q hq
    obtain ⟨i,j,hRe,hMin,hEq,hMark⟩ := hq.2
    have hNorm : ‖(q.1:ℂ)‖ ≤ (n:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr hq.1
    have hClose (k : ℕ) (hk : ∀ l, dist (x k) (q.1:ℂ) ≤ dist (x l) (q.1:ℂ)) : k < m := by
      by_contra! h
      exact (dist_lt_of_norm_gap_of_norm_le hNorm (hm k h)).not_ge (hk 0)
    have hT : segmentPairTime x (i,j) = q.1 := realBisectorTime_eq_of_dist_eq hRe.ne' hEq
    refine ⟨(i,j),⟨hClose i hMin,hClose j (fun k ↦ hEq ▸ hMin k)⟩,Prod.ext hT ?_⟩
    change (x i-((segmentPairTime x (i,j)):ℂ),x j-((segmentPairTime x (i,j)):ℂ)) = q.2
    rw [hT,hMark]
  exact (((finite_Iio m).prod (finite_Iio m)).image g).subset hSub

theorem locallyFinite_centeredLineSwitchCountingMeasure {x : ℕ → ℂ}
    (hX : Tendsto (fun j ↦ ‖x j‖) atTop atTop) :
    IsLocallyFiniteMeasure (centeredLineSwitchCountingMeasure x) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt |p.1|
  let U : Set SegmentSwitchMark := Prod.fst ⁻¹' Icc (-(n:ℝ)) n
  have hU : U ∈ 𝓝 p :=
    continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds (abs_lt.mp hn).1 (abs_lt.mp hn).2)
  have hFinite := finite_centeredLineSwitchMarks_time_Icc hX n
  refine ⟨U,hU,?_⟩
  rw [centeredLineSwitchCountingMeasure,Measure.restrict_apply (measurable_fst measurableSet_Icc),
    Measure.count_apply_finite _ hFinite]
  exact ENNReal.natCast_lt_top _

namespace PlanarPoissonSample

def poissonCenteredLineSwitchMeasure (p : State) : Measure SegmentSwitchMark :=
  centeredLineSwitchCountingMeasure (radialSpectralPoint p)

theorem measurable_poissonCenteredLineSwitchMeasure : Measurable poissonCenteredLineSwitchMeasure :=
  measurable_centeredLineSwitchCountingMeasure measurable_radialSpectralPoint

theorem ae_locallyFinite_poissonCenteredLineSwitchMeasure :
    ∀ᵐ p ∂law, IsLocallyFiniteMeasure (poissonCenteredLineSwitchMeasure p) := by
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
  exact locallyFinite_centeredLineSwitchCountingMeasure (by simpa only [dist_zero_right] using hp)

theorem ae_centeredLineSwitchMeasure_translatedRadialSpectralPoint (a : ℝ) :
    ∀ᵐ p ∂law,
      centeredLineSwitchCountingMeasure (translatedRadialSpectralPoint (a:ℂ) p) =
        (poissonCenteredLineSwitchMeasure p).map (translateCenteredSwitchMark a) := by
  filter_upwards [ae_exists_equiv_translatedRadialSpectralPoint (a:ℂ)] with p ⟨e,he⟩
  rw [centeredLineSwitchCountingMeasure,he,centeredLineSwitchMarks_comp_equiv,centeredLineSwitchMarks_translate]
  exact (map_count_restrict_of_injective (continuous_translateCenteredSwitchMark a).measurable
    (injective_translateCenteredSwitchMark a) _).symm

theorem map_law_translatePoissonCenteredLineSwitchMeasure (a : ℝ) :
    (law.map poissonCenteredLineSwitchMeasure).map (fun M ↦ M.map (translateCenteredSwitchMark a)) =
      law.map poissonCenteredLineSwitchMeasure := by
  let g (M : Measure SegmentSwitchMark) := M.map (translateCenteredSwitchMark a)
  let μ (x : ℕ → ℂ) := centeredLineSwitchCountingMeasure x
  have hg : Measurable g := Measure.measurable_map _ (continuous_translateCenteredSwitchMark a).measurable
  have hμ : Measurable μ := measurable_centeredLineSwitchCountingMeasure measurable_pi_apply
  have h₀ : Measurable radialSpectralPoint := measurable_pi_iff.mpr measurable_radialSpectralPoint
  have ha : Measurable (translatedRadialSpectralPoint (a:ℂ)) :=
    measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint (a:ℂ))
  rw [Measure.map_map hg measurable_poissonCenteredLineSwitchMeasure]
  calc
    _ = law.map (μ ∘ translatedRadialSpectralPoint (a:ℂ)) :=
      Measure.map_congr ((ae_centeredLineSwitchMeasure_translatedRadialSpectralPoint a).mono fun _ h ↦ h.symm)
    _ = law.map poissonCenteredLineSwitchMeasure := by
      rw [← Measure.map_map hμ ha,map_law_translatedRadialSpectralPoint,Measure.map_map hμ h₀]
      rfl

end PlanarPoissonSample

end NHBandPoisson
