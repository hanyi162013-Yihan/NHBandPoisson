module

public import NHBandPoisson.PoissonCenteredLineSwitchProcess
public import NHBandPoisson.PoissonLineSwitchIntensity

/-! Forgetting the two displacements recovers exactly the original
Poisson switch process, with mean intensity 4 / pi. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def NoTripleEqualDistanceOnLine {I : Type*} (x : I → ℂ) : Prop :=
  ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → ∀ t : ℝ,
    dist (x i) (t:ℂ) = dist (x j) (t:ℂ) → dist (x i) (t:ℂ) ≠ dist (x k) (t:ℂ)

theorem fst_image_centeredLineSwitchMarks {I : Type*} (x : I → ℂ)
    (h0 : Injective (fun i ↦ dist (x i) (0:ℂ))) :
    Prod.fst '' centeredLineSwitchMarks x = nearestTieTimes x := by
  ext t
  constructor
  · rintro ⟨p,⟨i,j,hRe,hMin,hEq,_⟩,rfl⟩
    exact ⟨i,j,fun h ↦ hRe.ne (congrArg (fun i ↦ (x i).re) h),hMin,hEq⟩
  · rintro ⟨i,j,hij,hMin,hEq⟩
    have hRe := re_ne_of_dist_eq_of_dist_zero_ne (fun h ↦ hij (h0 h)) hEq
    rcases lt_or_gt_of_ne hRe with h | h
    · exact ⟨(t,x j-(t:ℂ),x i-(t:ℂ)),⟨j,i,h,fun k ↦ hEq ▸ hMin k,hEq.symm,rfl⟩,rfl⟩
    · exact ⟨(t,x i-(t:ℂ),x j-(t:ℂ)),⟨i,j,h,hMin,hEq,rfl⟩,rfl⟩

theorem injOn_fst_centeredLineSwitchMarks {I : Type*} {x : I → ℂ}
    (hTriple : NoTripleEqualDistanceOnLine x) :
    InjOn Prod.fst (centeredLineSwitchMarks x) := by
  intro p hp q hq ht
  obtain ⟨i,j,hRe,hMin,hEq,hMark⟩ := hp
  obtain ⟨k,l,hRe',hMin',hEq',hMark'⟩ := hq
  have hK : dist (x i) (p.1:ℂ) = dist (x k) (p.1:ℂ) :=
    le_antisymm (hMin k) (ht.symm ▸ hMin' i)
  have hL : dist (x i) (p.1:ℂ) = dist (x l) (p.1:ℂ) := hK.trans (ht.symm ▸ hEq')
  have hij : i ≠ j := fun h ↦ hRe.ne (congrArg (fun i ↦ (x i).re) h)
  have hOnly (u : I) (he : dist (x i) (p.1:ℂ) = dist (x u) (p.1:ℂ)) : u = i ∨ u = j := by
    by_contra! h
    exact hTriple i j u hij h.1.symm h.2.symm p.1 hEq he
  have hKL : k = i ∧ l = j := by
    rcases hOnly k hK with hk | hk <;> rcases hOnly l hL with hl | hl
    · exact (lt_irrefl _ (by simpa only [hk,hl] using hRe')).elim
    · exact ⟨hk,hl⟩
    · exact (hRe.not_gt (by simpa only [hk,hl] using hRe')).elim
    · exact (lt_irrefl _ (by simpa only [hk,hl] using hRe')).elim
  exact Prod.ext ht (by rw [hMark,hMark',hKL.1,hKL.2,ht])

namespace PlanarPoissonSample

theorem ae_noTripleEqualDistanceOnLine :
    ∀ᵐ p ∂law, NoTripleEqualDistanceOnLine (radialSpectralPoint p) := by
  have hN (n : ℕ) : ∀ᵐ p ∂law,
      NoTripleEqualDistanceOnSegment (translatedRadialSpectralPoint (Complex.ofReal (-(n:ℝ))) p) (2*n) ∧
      ∃ e : ℕ ≃ ℕ, translatedRadialSpectralPoint (Complex.ofReal (-(n:ℝ))) p =
        (fun j ↦ radialSpectralPoint p j-(Complex.ofReal (-(n:ℝ)))) ∘ e :=
    (ae_translatedRadialSpectralPoint_of_ae (-(n:ℝ)) (measurableSet_noTripleEqualDistanceOnSegment (2*n))
      (ae_no_tripleEqualDistance_on_segment (2*n))).and
        (ae_exists_equiv_translatedRadialSpectralPoint (Complex.ofReal (-(n:ℝ))))
  filter_upwards [ae_all_iff.mpr hN] with p hp
  intro i j k hij hik hjk t hEq
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  obtain ⟨hT,e,he⟩ := hp n
  let s : ℝ := t+n
  have hs : s ∈ Icc 0 (2*(n:ℝ)) := by
    constructor <;> dsimp [s] <;> linarith [(abs_lt.mp hn).1,(abs_lt.mp hn).2]
  have hDist (l : ℕ) :
      dist (translatedRadialSpectralPoint (Complex.ofReal (-(n:ℝ))) p (e.symm l)) (s:ℂ) =
        dist (radialSpectralPoint p l) (t:ℂ) := by
    rw [he,comp_apply,e.apply_symm_apply,dist_shift_to_real_center]
    have he' : -(n:ℝ)+s = t := by dsimp [s]; ring
    rw [he']
  have hg := hT (e.symm i) (e.symm j) (e.symm k)
    (fun h ↦ hij (e.symm.injective h)) (fun h ↦ hik (e.symm.injective h)) (fun h ↦ hjk (e.symm.injective h)) s hs
  rw [hDist i,hDist j,hDist k] at hg
  exact hg hEq

theorem ae_map_fst_poissonCenteredLineSwitchMeasure :
    ∀ᵐ p ∂law, (poissonCenteredLineSwitchMeasure p).map Prod.fst = (poissonLineSwitchObservation p).measure := by
  filter_upwards [ae_noTripleEqualDistanceOnLine,ae_distinct_radialSpectralPoint_distances 0,
    ae_poissonLineSwitchObservation_measure_eq_count] with p hTriple h0 hOrig
  have hCount : (centeredLineSwitchMarks (radialSpectralPoint p)).Countable := by
    rw [centeredLineSwitchMarks_eq_image]
    exact (Set.to_countable _).image _
  rw [poissonCenteredLineSwitchMeasure,centeredLineSwitchCountingMeasure,hOrig,
    map_count_restrict_of_injOn measurable_fst hCount (injOn_fst_centeredLineSwitchMarks hTriple),
    fst_image_centeredLineSwitchMarks _ h0]

def expectedPoissonCenteredLineSwitchMeasure : Measure SegmentSwitchMark :=
  law.bind poissonCenteredLineSwitchMeasure

theorem expectedPoissonCenteredLineSwitchMeasure_apply {B : Set SegmentSwitchMark} (hB : MeasurableSet B) :
    expectedPoissonCenteredLineSwitchMeasure B = ∫⁻ p, poissonCenteredLineSwitchMeasure p B ∂law :=
  Measure.bind_apply hB measurable_poissonCenteredLineSwitchMeasure.aemeasurable

theorem map_fst_expectedPoissonCenteredLineSwitchMeasure :
    expectedPoissonCenteredLineSwitchMeasure.map Prod.fst = ENNReal.ofReal (4/Real.pi) • volume := by
  rw [← expectedPoissonLineSwitchMeasure_eq]
  ext B hB
  rw [Measure.map_apply measurable_fst hB,expectedPoissonCenteredLineSwitchMeasure_apply (measurable_fst hB),
    expectedPoissonLineSwitchMeasure_apply hB]
  apply lintegral_congr_ae
  filter_upwards [ae_map_fst_poissonCenteredLineSwitchMeasure] with p hp
  rw [← Measure.map_apply measurable_fst hB,hp]

end PlanarPoissonSample

end NHBandPoisson
