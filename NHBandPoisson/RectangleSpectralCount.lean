module

public import NHBandPoisson.RectangleCauchyKernel
public import NHBandPoisson.BoxFamilyDiskCount

/-! Counting eigenvalues in an axis-aligned rectangle by integrating
the trace over its four oriented sides. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

theorem measurableSet_planarRectangleBoundary (a b c d : ℝ) :
    MeasurableSet (planarRectangleBoundary a b c d) :=
  (Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)).diff
    (measurableSet_planarRectangle a b c d)

theorem volume_planarRectangleBoundary {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    (volume : Measure ℂ) (planarRectangleBoundary a b c d)=0 := by
  have hSub : planarRectangle a b c d⊆planarClosedRectangle a b c d := by
    intro z hz
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_planarRectangle.mp hz
    exact mem_planarClosedRectangle.mpr ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩⟩
  have hFin : (volume : Measure ℂ) (planarRectangle a b c d)≠⊤ := by
    rw [volume_planarRectangle hab hcd]
    exact ENNReal.ofReal_ne_top
  unfold planarRectangleBoundary
  rw [measure_sdiff hSub (measurableSet_planarRectangle a b c d).nullMeasurableSet hFin,
    volume_planarClosedRectangle hab hcd,volume_planarRectangle hab hcd,tsub_self]

theorem continuousOn_horizontalRectSide {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (planarRectangleBoundary a b c d)) (hcd : c≤d) (y : ℝ) (hy : y=c ∨ y=d) :
    ContinuousOn (fun x ↦ f (horizontalRectSide y x)) (Icc a b) :=
  hf.comp (continuous_horizontalRectSide y).continuousOn
    (fun _ hx ↦ horizontalRectSide_mem_boundary hcd hx y hy)

theorem continuousOn_verticalRectSide {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (planarRectangleBoundary a b c d)) (hab : a≤b) (x : ℝ) (hx : x=a ∨ x=b) :
    ContinuousOn (fun y ↦ f (verticalRectSide x y)) (Icc c d) :=
  hf.comp (continuous_verticalRectSide x).continuousOn
    (fun _ hy ↦ verticalRectSide_mem_boundary hab hy x hx)

theorem rectangularBoundaryIntegral_congr {a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d) {f g : ℂ → ℂ}
    (h : EqOn f g (planarRectangleBoundary a b c d)) :
    rectangularBoundaryIntegral f a b c d=rectangularBoundaryIntegral g a b c d := by
  have hH y (hy : y=c ∨ y=d) :
      (∫ x in a..b, f (horizontalRectSide y x))=∫ x in a..b, g (horizontalRectSide y x) :=
    intervalIntegral.integral_congr (fun x hx ↦ h (horizontalRectSide_mem_boundary hcd
      (by simpa only [uIcc_of_le hab] using hx) y hy))
  have hV x (hx : x=a ∨ x=b) :
      (∫ y in c..d, f (verticalRectSide x y))=∫ y in c..d, g (verticalRectSide x y) :=
    intervalIntegral.integral_congr (fun y hy ↦ h (verticalRectSide_mem_boundary hab
      (by simpa only [uIcc_of_le hcd] using hy) x hx))
  unfold rectangularBoundaryIntegral
  rw [hH c (Or.inl rfl),hH d (Or.inr rfl),hV b (Or.inr rfl),hV a (Or.inl rfl)]

theorem rectangularBoundaryIntegral_sum {a b c d : ℝ} {J : Type*} [Fintype J]
    (hab : a≤b) (hcd : c≤d) (f : J → ℂ → ℂ)
    (hf : ∀ j, ContinuousOn (f j) (planarRectangleBoundary a b c d)) :
    rectangularBoundaryIntegral (fun z ↦ ∑ j, f j z) a b c d=
      ∑ j, rectangularBoundaryIntegral (f j) a b c d := by
  have hH y (hy : y=c ∨ y=d) j : IntervalIntegrable (fun x ↦ f j (horizontalRectSide y x)) volume a b :=
    (continuousOn_horizontalRectSide (hf j) hcd y hy).intervalIntegrable_of_Icc hab
  have hV x (hx : x=a ∨ x=b) j : IntervalIntegrable (fun y ↦ f j (verticalRectSide x y)) volume c d :=
    (continuousOn_verticalRectSide (hf j) hab x hx).intervalIntegrable_of_Icc hcd
  unfold rectangularBoundaryIntegral
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hH c (Or.inl rfl) j),
    intervalIntegral.integral_finsetSum (fun j _ ↦ hH d (Or.inr rfl) j),
    intervalIntegral.integral_finsetSum (fun j _ ↦ hV b (Or.inr rfl) j),
    intervalIntegral.integral_finsetSum (fun j _ ↦ hV a (Or.inl rfl) j)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]

theorem rectangularBoundaryIntegral_sub {a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (planarRectangleBoundary a b c d))
    (hg : ContinuousOn g (planarRectangleBoundary a b c d)) :
    rectangularBoundaryIntegral (fun z ↦ f z-g z) a b c d=
      rectangularBoundaryIntegral f a b c d-rectangularBoundaryIntegral g a b c d := by
  have hH y (hy : y=c ∨ y=d) :
      (∫ x in a..b, f (horizontalRectSide y x)-g (horizontalRectSide y x))=
      (∫ x in a..b, f (horizontalRectSide y x))-(∫ x in a..b, g (horizontalRectSide y x)) :=
    intervalIntegral.integral_sub
      ((continuousOn_horizontalRectSide hf hcd y hy).intervalIntegrable_of_Icc hab)
      ((continuousOn_horizontalRectSide hg hcd y hy).intervalIntegrable_of_Icc hab)
  have hV x (hx : x=a ∨ x=b) :
      (∫ y in c..d, f (verticalRectSide x y)-g (verticalRectSide x y))=
      (∫ y in c..d, f (verticalRectSide x y))-(∫ y in c..d, g (verticalRectSide x y)) :=
    intervalIntegral.integral_sub
      ((continuousOn_verticalRectSide hf hab x hx).intervalIntegrable_of_Icc hcd)
      ((continuousOn_verticalRectSide hg hab x hx).intervalIntegrable_of_Icc hcd)
  unfold rectangularBoundaryIntegral
  rw [hH c (Or.inl rfl),hH d (Or.inr rfl),hV b (Or.inr rfl),hV a (Or.inl rfl)]
  ring

private theorem rectangularBoundaryIntegral_eigenvalueKernel {a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d) {w : ℂ} (hw : w∉planarRectangleBoundary a b c d) :
    rectangularBoundaryIntegral (fun z ↦ (w-z)⁻¹) a b c d=
      (planarRectangle a b c d).indicator (fun _ ↦ -(2*(Real.pi:ℂ)*Complex.I)) w := by
  have he : (fun z : ℂ ↦ (w-z)⁻¹)=(fun z ↦ -(z-w)⁻¹) := by
    funext z
    rw [show w-z=-(z-w) by ring,inv_neg]
  have hneg : rectangularBoundaryIntegral (fun z ↦ -(z-w)⁻¹) a b c d=
      -rectangularBoundaryIntegral (fun z ↦ (z-w)⁻¹) a b c d := by
    unfold rectangularBoundaryIntegral
    simp only [intervalIntegral.integral_neg]
    ring
  rw [he,hneg,rectangularBoundaryIntegral_cauchyKernel hab hcd hw]
  by_cases h : w∈planarRectangle a b c d <;> simp [h]

theorem rectangularBoundaryIntegral_shiftedBandMatrix_inverse_trace_eq_count
    {W ℓ : ℕ} (A : BandMatrix W ℓ) {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (h : ∀ j, orderedEigenvalues A j∉planarRectangleBoundary a b c d) :
    rectangularBoundaryIntegral (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) a b c d =
      -(2*(Real.pi:ℂ)*Complex.I)*(eigenvalueCountIn A (planarRectangle a b c d):ℂ) := by
  classical
  let f (j : Fin (Fintype.card (Site W ℓ))) (z : ℂ) := (orderedEigenvalues A j-z)⁻¹
  have hf j : ContinuousOn (f j) (planarRectangleBoundary a b c d) := continuousOn_eigenvalueKernel (h j)
  have he : EqOn (fun z ↦ (shiftedBandMatrix A z)⁻¹.trace) (fun z ↦ ∑ j, f j z)
      (planarRectangleBoundary a b c d) :=
    fun z hz ↦ trace_shiftedBandMatrix_inverse_eq_sum A z (shiftedBandMatrix_det_ne_zero_on_set A h z hz)
  rw [rectangularBoundaryIntegral_congr hab hcd he,rectangularBoundaryIntegral_sum hab hcd f hf]
  simp only [f, rectangularBoundaryIntegral_eigenvalueKernel hab hcd (h _),
    Set.indicator_apply,← Finset.sum_filter]
  unfold eigenvalueCountIn
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem rectangularBoundaryIntegral_boxFamilyResolventTrace_eq_count
    {I : Type*} [Fintype I] {W : ℕ} (sizes : I → ℕ) (A : ∀ i, BandMatrix W (sizes i))
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (h : ∀ i j, orderedEigenvalues (A i) j∉planarRectangleBoundary a b c d) :
    rectangularBoundaryIntegral (boxFamilyResolventTrace sizes A) a b c d =
      -(2*(Real.pi:ℂ)*Complex.I)*(boxFamilyEigenvalueCount sizes A (planarRectangle a b c d):ℂ) := by
  unfold boxFamilyResolventTrace boxFamilyEigenvalueCount
  rw [rectangularBoundaryIntegral_sum hab hcd _
    (fun j ↦ continuousOn_shiftedBandMatrix_inverse_trace (A j) (h j))]
  simp_rw [rectangularBoundaryIntegral_shiftedBandMatrix_inverse_trace_eq_count _ hab hcd (h _)]
  rw [← Finset.mul_sum,Nat.cast_sum]

end NHBandPoisson
