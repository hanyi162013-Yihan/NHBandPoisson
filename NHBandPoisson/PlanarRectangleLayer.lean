module

public import NHBandPoisson.UnfoldedDiskGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! A disk average of a rectangle indicator can change only in four
thin strips around its sides. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

def planarRectangle (a b c d : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d)

def planarClosedRectangle (a b c d : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc c d)

@[simp] theorem mem_planarRectangle {a b c d : ℝ} {z : ℂ} :
    z∈planarRectangle a b c d ↔ (a<z.re ∧ z.re<b) ∧ (c<z.im ∧ z.im<d) := Iff.rfl

@[simp] theorem mem_planarClosedRectangle {a b c d : ℝ} {z : ℂ} :
    z∈planarClosedRectangle a b c d ↔ (a≤z.re ∧ z.re≤b) ∧ (c≤z.im ∧ z.im≤d) := Iff.rfl

theorem measurableSet_planarRectangle (a b c d : ℝ) : MeasurableSet (planarRectangle a b c d) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)

theorem volume_planarRectangle {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    volume (planarRectangle a b c d)=ENNReal.ofReal ((b-a)*(d-c)) := by
  unfold planarRectangle
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

theorem volume_planarClosedRectangle {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    volume (planarClosedRectangle a b c d)=ENNReal.ofReal ((b-a)*(d-c)) := by
  unfold planarClosedRectangle
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

theorem closure_planarRectangle {a b c d : ℝ} (hab : a<b) (hcd : c<d) :
    closure (planarRectangle a b c d)=planarClosedRectangle a b c d := by
  change closure (Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo a b ×ˢ Ioo c d))=
    Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d)
  rw [← Homeomorph.preimage_closure,closure_prod_eq,closure_Ioo hab.ne,closure_Ioo hcd.ne]

def planarRectangleLayer (a b c d r : ℝ) : Set ℂ :=
  planarRectangle (a-r) (b+r) (c-r) (d+r) \
    planarRectangle (a+r) (b-r) (c+r) (d-r)

theorem measurableSet_planarRectangleLayer (a b c d r : ℝ) :
    MeasurableSet (planarRectangleLayer a b c d r) :=
  (measurableSet_planarRectangle _ _ _ _).diff (measurableSet_planarRectangle _ _ _ _)

theorem mem_planarRectangle_iff_of_ball_of_notMem_layer {a b c d r : ℝ} (hr : 0≤r)
    {w z : ℂ} (hw : w∉planarRectangleLayer a b c d r) (hz : z∈ball w r) :
    z∈planarRectangle a b c d ↔ w∈planarRectangle a b c d := by
  have hDist : ‖z-w‖<r := by simpa only [mem_ball,dist_eq_norm] using hz
  have hRe := abs_lt.mp ((Complex.abs_re_le_norm (z-w)).trans_lt hDist)
  have hIm := abs_lt.mp ((Complex.abs_im_le_norm (z-w)).trans_lt hDist)
  simp only [Complex.sub_re,Complex.sub_im] at hRe hIm
  by_cases hw' : w∈planarRectangle (a+r) (b-r) (c+r) (d-r)
  · have h := mem_planarRectangle.mp hw'
    exact iff_of_true (mem_planarRectangle.mpr ⟨⟨by linarith [h.1.1,hRe.1],by linarith [h.1.2,hRe.2]⟩,
      ⟨by linarith [h.2.1,hIm.1],by linarith [h.2.2,hIm.2]⟩⟩)
      (mem_planarRectangle.mpr ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩)
  · have hOut : w∉planarRectangle (a-r) (b+r) (c-r) (d+r) := fun h ↦ hw ⟨h,hw'⟩
    apply iff_of_false
    · intro hz'
      have h := mem_planarRectangle.mp hz'
      exact hOut (mem_planarRectangle.mpr ⟨⟨by linarith [h.1.1,hRe.2],by linarith [h.1.2,hRe.1]⟩,
        ⟨by linarith [h.2.1,hIm.2],by linarith [h.2.2,hIm.1]⟩⟩)
    · intro hw''
      have h := mem_planarRectangle.mp hw''
      exact hOut (mem_planarRectangle.mpr ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩)

theorem volume_planarRectangleLayer_le {a b c d r : ℝ}
    (hab : a≤b) (hcd : c≤d) (hr : 0≤r) :
    volume (planarRectangleLayer a b c d r)≤ENNReal.ofReal (4*r*((b-a)+(d-c)+4*r)) := by
  let A := planarClosedRectangle (a-r) (a+r) (c-r) (d+r)
  let B := planarClosedRectangle (b-r) (b+r) (c-r) (d+r)
  let C := planarClosedRectangle (a-r) (b+r) (c-r) (c+r)
  let D := planarClosedRectangle (a-r) (b+r) (d-r) (d+r)
  have hSet : planarRectangleLayer a b c d r⊆ A ∪ (B ∪ (C ∪ D)) := by
    intro z hz
    have h₁ := mem_planarRectangle.mp hz.1
    have h₂ : ¬ ((a+r<z.re ∧ z.re<b-r) ∧ (c+r<z.im ∧ z.im<d-r)) :=
      fun h ↦ hz.2 (mem_planarRectangle.mpr h)
    push Not at h₂
    by_cases ha : z.re≤a+r
    · exact Or.inl (mem_planarClosedRectangle.mpr ⟨⟨h₁.1.1.le,ha⟩,h₁.2.1.le,h₁.2.2.le⟩)
    by_cases hb : b-r≤z.re
    · exact Or.inr (Or.inl (mem_planarClosedRectangle.mpr ⟨⟨hb,h₁.1.2.le⟩,h₁.2.1.le,h₁.2.2.le⟩))
    by_cases hc : z.im≤c+r
    · exact Or.inr (Or.inr (Or.inl (mem_planarClosedRectangle.mpr ⟨⟨h₁.1.1.le,h₁.1.2.le⟩,
        h₁.2.1.le,hc⟩)))
    have hd : d-r≤z.im := h₂ ⟨lt_of_not_ge ha,lt_of_not_ge hb⟩ (lt_of_not_ge hc)
    exact Or.inr (Or.inr (Or.inr (mem_planarClosedRectangle.mpr ⟨⟨h₁.1.1.le,h₁.1.2.le⟩,
      hd,h₁.2.2.le⟩)))
  calc
    _≤volume (A ∪ (B ∪ (C ∪ D))) := measure_mono hSet
    _≤volume A+(volume B+(volume C+volume D)) :=
      (measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _=_ := by
      unfold A B C D
      have hA : 0≤(a+r-(a-r))*(d+r-(c-r)) := mul_nonneg (by linarith) (by linarith)
      have hB : 0≤(b+r-(b-r))*(d+r-(c-r)) := mul_nonneg (by linarith) (by linarith)
      have hC : 0≤(b+r-(a-r))*(c+r-(c-r)) := mul_nonneg (by linarith) (by linarith)
      have hD : 0≤(b+r-(a-r))*(d+r-(d-r)) := mul_nonneg (by linarith) (by linarith)
      rw [volume_planarClosedRectangle (by linarith : a-r≤a+r) (by linarith : c-r≤d+r),
        volume_planarClosedRectangle (by linarith : b-r≤b+r) (by linarith : c-r≤d+r),
        volume_planarClosedRectangle (by linarith : a-r≤b+r) (by linarith : c-r≤c+r),
        volume_planarClosedRectangle (by linarith : a-r≤b+r) (by linarith : d-r≤d+r),
        ← ENNReal.ofReal_add hC hD,← ENNReal.ofReal_add hB (add_nonneg hC hD),
        ← ENNReal.ofReal_add hA (add_nonneg hB (add_nonneg hC hD))]
      congr 1
      ring

theorem expanded_planarRectangle_subset_bulk {δ a b c d r : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hab : a<b) (hcd : c<d)
    (hr : 0≤r) (hr' : r≤δ/16)
    (hS : planarRectangle a b c d⊆bulk δ) :
    planarRectangle (a-r) (b+r) (c-r) (d+r)⊆bulk (δ/2) := by
  have hClosed : IsClosed (bulk δ) := isClosed_le (continuous_norm.pow 2) continuous_const
  have hQ : planarClosedRectangle a b c d⊆bulk δ := by
    rw [← closure_planarRectangle hab hcd]
    exact closure_minimal hS hClosed
  intro z hz
  let w : ℂ := ⟨min b (max a z.re),min d (max c z.im)⟩
  have hwin : w∈planarClosedRectangle a b c d := mem_planarClosedRectangle.mpr
    ⟨⟨le_min hab.le (le_max_left _ _),min_le_left _ _⟩,
      ⟨le_min hcd.le (le_max_left _ _),min_le_left _ _⟩⟩
  have h := mem_planarRectangle.mp hz
  have hRe : |z.re-w.re|≤r := by
    change |z.re-min b (max a z.re)|≤r
    rw [abs_le]
    constructor <;> (simp only [min_def,max_def]; split_ifs <;> linarith [h.1.1,h.1.2])
  have hIm : |z.im-w.im|≤r := by
    change |z.im-min d (max c z.im)|≤r
    rw [abs_le]
    constructor <;> (simp only [min_def,max_def]; split_ifs <;> linarith [h.2.1,h.2.2])
  have hDist : ‖z-w‖≤2*r :=
    (Complex.norm_le_abs_re_add_abs_im (z-w)).trans (by simpa [two_mul] using add_le_add hRe hIm)
  have hZ : z∈closedBall w (2*r) := by simpa only [mem_closedBall,dist_eq_norm] using hDist
  have hNear : (‖(0:ℂ)‖+2*r)/(1:ℝ)≤δ/8 := by simpa using (show 2*r≤δ/8 by linarith)
  exact (unfolded_closedBall_subset_bulk hδ hδ' zero_lt_one (hQ hwin) hNear)
    (by simpa using hZ)

end NHBandPoisson
