module

public import NHBandPoisson.GinibreCircleHeatDensity
public import NHBandPoisson.GinibreGaussianDensityConvolution

/-! The periodized Gaussian satisfies the pointwise heat-kernel
convolution law. Scaling its density gives probability Haar units. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {T : ℝ} [Fact (0<T)]

theorem lintegral_ginibreCircleHeatDensity_convolution
    (s t : ℝ≥0) (hs : 0<s) (ht : 0<t) (z : AddCircle T) :
    let D (u : ℝ≥0) := ginibreCircleProjectedDensity (T:=T) (gaussianPDF 0 u)
    (∫⁻ a : AddCircle T, D s a*D t (z-a))=D (s+t) z := by
  intro D
  let g (a : AddCircle T) := D t (z-a)
  have hDt : Measurable (D t) :=
    measurable_ginibreCircleProjectedDensity (measurable_gaussianPDF 0 t)
  have hg : Measurable g := hDt.comp (measurable_const.sub measurable_id)
  have hDs : Measurable (D s) := measurable_ginibreCircleProjectedDensity (measurable_gaussianPDF 0 s)
  have hM : (∫⁻ a : AddCircle T, D s a*g a) = ∫⁻ a, g a ∂ginibreCircleHeatLaw T s := by
    rw [ginibreCircleHeatLaw_eq_density s hs.ne',lintegral_withDensity_eq_lintegral_mul _ hDs hg]
    rfl
  have hQ : (∫⁻ a, g a ∂ginibreCircleHeatLaw T s) =
      ∫⁻ x : ℝ, gaussianPDF 0 s x*g (x : AddCircle T) := by
    change (∫⁻ a, g a ∂(gaussianReal 0 s).map ((↑):ℝ → AddCircle T))=_
    rw [lintegral_map hg AddCircle.measurable_mk',gaussianReal_of_var_ne_zero _ hs.ne']
    change (∫⁻ x, (g ∘ ((↑):ℝ → AddCircle T)) x ∂volume.withDensity (gaussianPDF 0 s))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 s)
      (hg.comp AddCircle.measurable_mk')]
    rfl
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples T) z
  change (x : AddCircle T)=z at hx
  subst z
  have hArg (y : ℝ) : D t ((x : AddCircle T)-(y : AddCircle T)) =
      ∑' n : ℤ, gaussianPDF 0 t ((x+n•T)-y) := by
    rw [← AddCircle.coe_sub]
    change ginibreCircleProjectedDensity (gaussianPDF 0 t) ((x-y:ℝ) : AddCircle T) = _
    rw [ginibreCircleProjectedDensity_coe,ginibreCirclePeriodization_eq_int_sum (Fact.out : 0<T).ne']
    apply tsum_congr
    intro n
    congr 1
    ring
  have hInt (n : ℤ) : Measurable (fun y : ℝ ↦ gaussianPDF 0 s y*gaussianPDF 0 t ((x+n•T)-y)) :=
    (measurable_gaussianPDF 0 s).mul
      ((measurable_gaussianPDF 0 t).comp (measurable_const.sub measurable_id))
  calc
    _ = ∫⁻ y : ℝ, gaussianPDF 0 s y*D t ((x : AddCircle T)-(y : AddCircle T)) := hM.trans hQ
    _ = ∫⁻ y : ℝ, ∑' n : ℤ, gaussianPDF 0 s y*gaussianPDF 0 t ((x+n•T)-y) := by
      apply lintegral_congr
      intro y
      rw [hArg,ENNReal.tsum_mul_left]
    _ = ∑' n : ℤ, ∫⁻ y : ℝ, gaussianPDF 0 s y*gaussianPDF 0 t ((x+n•T)-y) :=
      lintegral_tsum (fun n ↦ (hInt n).aemeasurable)
    _ = ∑' n : ℤ, gaussianPDF 0 (s+t) (x+n•T) :=
      tsum_congr fun n ↦ lintegral_ginibreGaussianPDF_convolution s t hs ht (x+n•T)
    _ = _ := by
      unfold D
      rw [ginibreCircleProjectedDensity_coe,ginibreCirclePeriodization_eq_int_sum (Fact.out : 0<T).ne']

def ginibreCircleHeatKernel (T : ℝ) [Fact (0<T)] (t : ℝ≥0) (z : AddCircle T) : ℝ≥0∞ :=
  ENNReal.ofReal T * ginibreCircleProjectedDensity (gaussianPDF 0 t) z

theorem measurable_ginibreCircleHeatKernel (t : ℝ≥0) : Measurable (ginibreCircleHeatKernel T t) :=
  (measurable_ginibreCircleProjectedDensity (measurable_gaussianPDF 0 t)).const_mul _

theorem lintegral_ginibreCircleHeatKernel_convolution
    (s t : ℝ≥0) (hs : 0<s) (ht : 0<t) (z : AddCircle T) :
    (∫⁻ a, ginibreCircleHeatKernel T s a*ginibreCircleHeatKernel T t (z-a) ∂AddCircle.haarAddCircle) =
      ginibreCircleHeatKernel T (s+t) z := by
  let R := ENNReal.ofReal T
  let D (v : ℝ≥0) := ginibreCircleProjectedDensity (T:=T) (gaussianPDF 0 v)
  let f (a : AddCircle T) := D s a*D t (z-a)
  have hD (v : ℝ≥0) : Measurable (D v) :=
    measurable_ginibreCircleProjectedDensity (measurable_gaussianPDF 0 v)
  have hf : Measurable f := (hD s).mul ((hD t).comp (measurable_const.sub measurable_id))
  have h := lintegral_ginibreCircleHeatDensity_convolution s t hs ht z
  change (∫⁻ a, f a ∂(volume : Measure (AddCircle T)))=D (s+t) z at h
  rw [AddCircle.volume_eq_smul_haarAddCircle,lintegral_smul_measure] at h
  change R*(∫⁻ a, f a ∂AddCircle.haarAddCircle)=D (s+t) z at h
  calc
    _ = ∫⁻ a, R*(R*f a) ∂AddCircle.haarAddCircle := by
      apply lintegral_congr
      intro a
      unfold ginibreCircleHeatKernel R f D
      ac_rfl
    _ = R*(R*∫⁻ a, f a ∂AddCircle.haarAddCircle) := by
      rw [lintegral_const_mul _ (hf.const_mul R),lintegral_const_mul _ hf]
    _ = _ := by rw [h]; rfl

theorem ginibreCircleHeatLaw_eq_kernel_withDensity (t : ℝ≥0) (ht : 0<t) :
    ginibreCircleHeatLaw T t = AddCircle.haarAddCircle.withDensity (ginibreCircleHeatKernel T t) := by
  rw [ginibreCircleHeatLaw_eq_density t ht.ne',AddCircle.volume_eq_smul_haarAddCircle,
    withDensity_smul_measure,← withDensity_smul _ (measurable_ginibreCircleProjectedDensity
      (measurable_gaussianPDF 0 t))]
  rfl

theorem lintegral_ginibreCircleHeatKernel (t : ℝ≥0) (ht : 0<t) :
    (∫⁻ a, ginibreCircleHeatKernel T t a ∂AddCircle.haarAddCircle)=1 := by
  rw [← Measure.restrict_univ (μ:=(AddCircle.haarAddCircle : Measure (AddCircle T))),
    ← withDensity_apply _ MeasurableSet.univ,
    ← ginibreCircleHeatLaw_eq_kernel_withDensity t ht,measure_univ]

end NHBandPoisson
