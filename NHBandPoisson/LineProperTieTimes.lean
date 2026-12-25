module

public import NHBandPoisson.FiniteProperSwitchTimes
public import NHBandPoisson.CountableLabelImageMeasure

/-! Proper tie pairs on the whole real line give a locally finite
counting measure when the point labels escape bounded disks. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

def lineProperTiePairs {I : Type*} [LT I] (x : I → ℂ) : Set (I × I) :=
  {p | p.1 < p.2 ∧ (x p.2).re ≠ (x p.1).re ∧
    ∀ i, dist (x p.1) ((segmentPairTime x p) : ℂ) ≤ dist (x i) ((segmentPairTime x p) : ℂ)}

theorem measurableSet_mem_lineProperTiePairs {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [LT I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (ij : I × I) :
    MeasurableSet {p | ij ∈ lineProperTiePairs (X p)} := by
  let f (p : Ω) := segmentPairTime (X p) ij
  let G (i : I) (p : Ω) := dist (X p i) (f p : ℂ)
  have hf : Measurable f := measurable_segmentPairTime hX ij
  have hG (i : I) : Measurable (G i) := (hX i).dist (Complex.continuous_ofReal.measurable.comp hf)
  have hMin : MeasurableSet {p | ∀ i : I, G ij.1 p ≤ G i p} := by
    have he : {p | ∀ i : I, G ij.1 p ≤ G i p} = ⋂ i : I, {p | G ij.1 p ≤ G i p} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hG ij.1) (hG i)
  have hOrder : MeasurableSet ({p : Ω | ij.1 < ij.2}) := by
    by_cases h : ij.1 < ij.2 <;> simp [h]
  exact hOrder.inter (((measurableSet_eq_fun
    (Complex.continuous_re.measurable.comp (hX ij.2)) (Complex.continuous_re.measurable.comp (hX ij.1))).compl).inter hMin)

theorem image_lineProperTiePairs_eq {I : Type*} [LinearOrder I] (x : I → ℂ)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ))) :
    segmentPairTime x '' lineProperTiePairs x = nearestTieTimes x := by
  ext t
  constructor
  · rintro ⟨⟨i,j⟩,⟨hij,hRe,hMin⟩,rfl⟩
    exact ⟨i,j,hij.ne,hMin,dist_eq_at_realBisectorTime hRe⟩
  · rintro ⟨i,j,hij,hMin,hEq⟩
    have hGive (u v : I) (huv : u < v) (he : dist (x u) (t : ℂ) = dist (x v) (t : ℂ))
        (hM : ∀ q, dist (x u) (t : ℂ) ≤ dist (x q) (t : ℂ)) :
        t ∈ segmentPairTime x '' lineProperTiePairs x := by
      have hRe := re_ne_of_dist_eq_of_dist_zero_ne (fun hz ↦ huv.ne (h0 hz)) he
      have hT : segmentPairTime x (u,v) = t := realBisectorTime_eq_of_dist_eq hRe he
      refine ⟨(u,v),⟨huv,hRe,?_⟩,hT⟩
      rw [hT]
      exact hM
    rcases lt_or_gt_of_ne hij with h | h
    · exact hGive i j h hEq hMin
    · exact hGive j i h hEq.symm fun q ↦ hEq ▸ hMin q

def lineSwitchCountingMeasure {I : Type*} [LinearOrder I] (x : I → ℂ) : Measure ℝ :=
  Measure.count.restrict (segmentPairTime x '' lineProperTiePairs x)

theorem measurable_lineSwitchCountingMeasure {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) :
    Measurable (fun p ↦ lineSwitchCountingMeasure (X p)) :=
  measurable_count_restrict_labelImage (measurableSet_mem_lineProperTiePairs hX) (measurable_segmentPairTime hX)

theorem finite_lineProperTieTimes_inter_Icc {x : ℕ → ℂ} (hX : Tendsto (fun j ↦ ‖x j‖) atTop atTop)
    (R : ℝ) : (Icc (-R) R ∩ segmentPairTime x '' lineProperTiePairs x).Finite := by
  obtain ⟨m,hFar⟩ := eventually_atTop.mp (hX.eventually (eventually_gt_atTop (‖x 0‖+2*R)))
  let k (i : Fin m × Fin m) := segmentPairTime x (i.1.val,i.2.val)
  apply (finite_range k).subset
  rintro t ⟨ht,⟨⟨i,j⟩,⟨hij,hRe,hMin⟩,rfl⟩⟩
  let t := segmentPairTime x (i,j)
  have hNorm : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; exact ht
  have hlt (l : ℕ) (hl : m ≤ l) : dist (x 0) (t : ℂ) < dist (x l) (t : ℂ) := by
    have hu := dist_triangle (x 0) 0 (t : ℂ)
    have hv := dist_triangle (x l) (t : ℂ) 0
    rw [dist_zero_right,dist_zero_left] at hu
    rw [dist_zero_right,dist_zero_right] at hv
    linarith only [hu,hv,hNorm,hFar l hl]
  have he : dist (x i) (t : ℂ) = dist (x j) (t : ℂ) := dist_eq_at_realBisectorTime hRe
  have hi : i < m := lt_of_not_ge fun h ↦ (hlt i h).not_ge (hMin 0)
  have hj : j < m := lt_of_not_ge fun h ↦ (hlt j h).not_ge (he ▸ hMin 0)
  exact ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩

theorem isLocallyFiniteMeasure_iff_Icc_nat (M : Measure ℝ) :
    IsLocallyFiniteMeasure M ↔ ∀ n : ℕ, M (Icc (-(n:ℝ)) n) < ∞ := by
  constructor
  · intro h n
    exact isCompact_Icc.measure_lt_top
  · intro h
    refine ⟨fun t ↦ ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨Icc (-(n:ℝ)) n,Icc_mem_nhds (abs_lt.mp hn).1 (abs_lt.mp hn).2,h n⟩

theorem isLocallyFiniteMeasure_lineSwitchCountingMeasure {x : ℕ → ℂ}
    (hX : Tendsto (fun j ↦ ‖x j‖) atTop atTop) :
    IsLocallyFiniteMeasure (lineSwitchCountingMeasure x) := by
  apply (isLocallyFiniteMeasure_iff_Icc_nat _).mpr
  intro n
  rw [lineSwitchCountingMeasure,Measure.restrict_apply measurableSet_Icc,
    Measure.count_apply_finite _ (finite_lineProperTieTimes_inter_Icc hX n)]
  exact ENNReal.natCast_lt_top _

end NHBandPoisson
