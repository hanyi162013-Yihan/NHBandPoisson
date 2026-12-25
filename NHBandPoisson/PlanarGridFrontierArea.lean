module

public import NHBandPoisson.UniformWindowFamilyPoissonRate
public import NHBandPoisson.RotatedRectangleFrontierArea

/-! Uniform square grids in a fixed planar observation square. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

noncomputable def planarGridCut (R : ℝ) (m j : ℕ) : ℝ :=
  -R+(2*R/(m:ℝ))*(j:ℝ)

noncomputable def planarGridCell (R : ℝ) (m : ℕ) (i : Fin m×Fin m) : Set ℂ :=
  planarRectangle (planarGridCut R m i.1.val) (planarGridCut R m (i.1.val+1))
    (planarGridCut R m i.2.val) (planarGridCut R m (i.2.val+1))

theorem measurableSet_planarGridCell (R : ℝ) (m : ℕ) (i : Fin m×Fin m) :
    MeasurableSet (planarGridCell R m i) :=
  measurableSet_planarRectangle _ _ _ _

private theorem planarGridCut_mono {R : ℝ} (hR : 0≤R) (m : ℕ) :
    Monotone (planarGridCut R m) := by
  intro i j hij
  unfold planarGridCut
  have hStep : 0≤2*R/(m:ℝ) := by positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hStep) _

private theorem planarGridCut_bounds {R : ℝ} (hR : 0≤R) {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    -R≤planarGridCut R m j ∧ planarGridCut R m j≤R := by
  have hMono := planarGridCut_mono hR m
  have h0 : planarGridCut R m 0= -R := by simp [planarGridCut]
  have hm' : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have hEnd : planarGridCut R m m=R := by
    unfold planarGridCut
    rw [div_mul_cancel₀ _ hm']
    ring
  exact ⟨h0.symm.le.trans (hMono (Nat.zero_le j)),(hMono hj).trans hEnd.le⟩

private theorem planarGridCut_succ_sub (R : ℝ) (m j : ℕ) :
    planarGridCut R m (j+1)-planarGridCut R m j=2*R/(m:ℝ) := by
  unfold planarGridCut
  push_cast
  ring

theorem planarGridCell_subset_closedBall {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m)
    (i : Fin m×Fin m) : planarGridCell R m i⊆closedBall (0:ℂ) (2*R) := by
  have h := rotatedRectangle_subset_closedBall (φ:=1)
    (planarGridCut_bounds hR hm i.1.isLt.le).1
    (planarGridCut_bounds hR hm (Nat.succ_le_iff.mpr i.1.isLt)).2
    (planarGridCut_bounds hR hm i.2.isLt.le).1
    (planarGridCut_bounds hR hm (Nat.succ_le_iff.mpr i.2.isLt)).2
  simpa [planarGridCell,rotation_apply] using h

theorem volume_planarGridCell {R : ℝ} (hR : 0≤R) {m : ℕ} (i : Fin m×Fin m) :
    volume (planarGridCell R m i)=ENNReal.ofReal ((2*R/(m:ℝ))^2) := by
  unfold planarGridCell
  rw [volume_planarRectangle (planarGridCut_mono hR m (Nat.le_succ _))
    (planarGridCut_mono hR m (Nat.le_succ _)),planarGridCut_succ_sub,planarGridCut_succ_sub,sq]

private theorem disjoint_gridCoordinate {R : ℝ} (hR : 0≤R) {m : ℕ} {a b : Fin m} (hab : a≠b) :
    Disjoint (Ioo (planarGridCut R m a.val) (planarGridCut R m (a.val+1)))
      (Ioo (planarGridCut R m b.val) (planarGridCut R m (b.val+1))) := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · have he := planarGridCut_mono hR m (Nat.succ_le_iff.mpr h)
    exact (not_lt_of_ge he) (hb.1.trans ha.2)
  · have he := planarGridCut_mono hR m (Nat.succ_le_iff.mpr h)
    exact (not_lt_of_ge he) (ha.1.trans hb.2)

theorem pairwise_disjoint_planarGridCell {R : ℝ} (hR : 0≤R) (m : ℕ) :
    Pairwise (fun i j ↦ Disjoint (planarGridCell R m i) (planarGridCell R m j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨hr,hi⟩ := mem_planarRectangle.mp hz
  obtain ⟨hr',hi'⟩ := mem_planarRectangle.mp hz'
  by_cases h : i.1=j.1
  · exact Set.disjoint_left.mp (disjoint_gridCoordinate hR (fun he ↦ hij (Prod.ext h he))) hi hi'
  · exact Set.disjoint_left.mp (disjoint_gridCoordinate hR h) hr hr'

theorem volumeReal_thickening_frontier_planarGridCell_le {R r : ℝ} (hR : 0≤R) (hr : 0≤r)
    {m : ℕ} (i : Fin m×Fin m) :
    volume.real (thickening r (frontier (planarGridCell R m i)))≤4*r*(4*R/(m:ℝ)+4*r) := by
  have he := volumeReal_thickening_frontier_rotatedRectangle_le (1:Circle)
    (planarGridCut_mono hR m (Nat.le_succ i.1.val)) (planarGridCut_mono hR m (Nat.le_succ i.2.val)) hr
  have h : volume.real (thickening r (frontier (planarGridCell R m i)))≤
      4*r*(2*R/(m:ℝ)+2*R/(m:ℝ)+4*r) := by
    simpa [planarGridCell,rotation_apply,planarGridCut_succ_sub] using he
  exact h.trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem volumeReal_gridFrontierUnion_le {R r : ℝ} (hR : 0≤R) (hr : 0≤r) {m : ℕ} (hm : 0<m)
    (hScale : (m:ℝ)*r≤1) :
    volume.real (windowFrontierUnion r (planarGridCell R m))≤16*(R+1)*((m:ℝ)*r) := by
  let T (i : Fin m×Fin m) := thickening r (frontier (planarGridCell R m i))
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hr₁ : r≤1 := (le_mul_of_one_le_left hr hm₁).trans hScale
  have hSub : (⋃ i,T i)⊆closedBall (0:ℂ) (2*R+1) :=
    windowFrontierUnion_subset_closedBall_add_one hr₁ (planarGridCell_subset_closedBall hR hm)
  have hFin (i : Fin m×Fin m) : volume (T i)≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R+1)).measure_lt_top.ne
      (measure_mono ((subset_iUnion T i).trans hSub))
  have hSum : volume.real (⋃ i,T i)≤∑ i,volume.real (T i) := by
    have h := measure_iUnion_le (μ:=volume) T
    rw [tsum_fintype] at h
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun i _ ↦ hFin i)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ ↦ hFin i)) h
  have hm₀ : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have hProd : 0≤(m:ℝ)*r := by positivity
  change volume.real (⋃ i,T i)≤_
  calc
    _≤∑ i,volume.real (T i) := hSum
    _≤∑ _i : Fin m×Fin m,4*r*(4*R/(m:ℝ)+4*r) :=
      Finset.sum_le_sum fun i _ ↦ volumeReal_thickening_frontier_planarGridCell_le hR hr i
    _=((m:ℝ)*(m:ℝ))*(4*r*(4*R/(m:ℝ)+4*r)) := by
      simp [nsmul_eq_mul]
    _=16*((m:ℝ)*r)*(R+(m:ℝ)*r) := by field_simp [hm₀]; ring
    _≤16*((m:ℝ)*r)*(R+1) := mul_le_mul_of_nonneg_left (add_le_add_right hScale _) (by positivity)
    _=_ := by ring

theorem planarGridCell_subset_square {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m)
    (i : Fin m×Fin m) : planarGridCell R m i⊆planarRectangle (-R) R (-R) R := by
  intro z hz
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := mem_planarRectangle.mp hz
  exact mem_planarRectangle.mpr ⟨
    ⟨((planarGridCut_bounds hR hm i.1.isLt.le).1).trans_lt ha,
      hb.trans_le (planarGridCut_bounds hR hm (Nat.succ_le_iff.mpr i.1.isLt)).2⟩,
    ⟨((planarGridCut_bounds hR hm i.2.isLt.le).1).trans_lt hc,
      hd.trans_le (planarGridCut_bounds hR hm (Nat.succ_le_iff.mpr i.2.isLt)).2⟩⟩

theorem planarSquare_subset_closedBall {R : ℝ} :
    planarRectangle (-R) R (-R) R⊆closedBall (0:ℂ) (2*R) := by
  simpa [rotation_apply] using
    (rotatedRectangle_subset_closedBall (φ:=1) (R:=R) le_rfl le_rfl le_rfl le_rfl)

theorem volume_iUnion_planarGridCell_eq_square {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m) :
    volume (⋃ i,planarGridCell R m i)=volume (planarRectangle (-R) R (-R) R) := by
  have hSide : -R≤R := by linarith
  rw [measure_iUnion (pairwise_disjoint_planarGridCell hR m) (measurableSet_planarGridCell R m),
    tsum_fintype,volume_planarRectangle hSide hSide]
  simp_rw [volume_planarGridCell hR]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp [show (m:ℝ)≠0 from Nat.cast_ne_zero.mpr hm.ne']
  ring

theorem iUnion_planarGridCell_ae_eq_square {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m) :
    (⋃ i,planarGridCell R m i)=ᵐ[(volume : Measure ℂ)] planarRectangle (-R) R (-R) R := by
  apply ae_eq_of_subset_of_measure_ge (iUnion_subset (planarGridCell_subset_square hR hm))
  · exact (volume_iUnion_planarGridCell_eq_square hR hm).symm.le
  · exact (MeasurableSet.iUnion (measurableSet_planarGridCell R m)).nullMeasurableSet
  · exact ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R)).measure_lt_top.ne
      (measure_mono planarSquare_subset_closedBall)

/-- Midpoint of an observation cell. -/
noncomputable def planarGridCenter (R : ℝ) (m : ℕ) (i : Fin m×Fin m) : ℂ :=
  ⟨planarGridCut R m i.1.val+R/(m:ℝ),planarGridCut R m i.2.val+R/(m:ℝ)⟩

theorem norm_sub_planarGridCenter_le {R : ℝ} {m : ℕ} {i : Fin m×Fin m} {z : ℂ}
    (hz : z∈planarGridCell R m i) : ‖z-planarGridCenter R m i‖≤2*R/(m:ℝ) := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := mem_planarRectangle.mp hz
  have hWidth (j : ℕ) : planarGridCut R m (j+1)-planarGridCut R m j=2*(R/(m:ℝ)) :=
    (planarGridCut_succ_sub R m j).trans (by ring)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have hRe : |z.re-(planarGridCenter R m i).re|≤R/(m:ℝ) := by
    change |z.re-(planarGridCut R m i.1.val+R/(m:ℝ))|≤_
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb,hWidth i.1.val]⟩
  have hIm : |z.im-(planarGridCenter R m i).im|≤R/(m:ℝ) := by
    change |z.im-(planarGridCut R m i.2.val+R/(m:ℝ))|≤_
    exact abs_le.mpr ⟨by linarith only [hc],by linarith only [hd,hWidth i.2.val]⟩
  exact (add_le_add hRe hIm).trans_eq (by ring)

end NHBandPoisson
