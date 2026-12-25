module

public import NHBandPoisson.GinibreCircleHeatBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! In Theorem 16.1 the winding sign yields a half-period shift of a
positive circle heat kernel. The resulting pair of marks has total
mass one and uniform marginals. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local notation "ν" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneWindingSeries (T u : ℝ) : ℂ :=
  ∑' m : ℤ, Complex.exp
    (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(u:ℂ))

theorem crossoverRankOneWindingSeries_eq_heat (T : ℝ≥0) (hT : 0<T) (u : ℝ) :
    crossoverRankOneWindingSeries T u=
      ((ginibreCircleHeatKernel 1 T⁻¹ (u:A)).toReal:ℂ) := by
  let a := 2*Real.pi/(T:ℝ)
  have hT₀ : 0<(T:ℝ) := hT
  have ha : 0<a := by unfold a; positivity
  have ha₀ : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hT₁ : ((T:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hT₀.ne'
  have hJ := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa only [Complex.ofReal_re] using ha)
    ((u:ℂ)*Complex.I)
  have hs (m : ℤ) :
      -(Real.pi:ℂ)*(a:ℂ)*(m:ℂ)^2+2*(Real.pi:ℂ)*((u:ℂ)*Complex.I)*(m:ℂ)=
      -2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(u:ℂ) := by
    unfold a
    push_cast
    ring
  simp_rw [hs] at hJ
  unfold crossoverRankOneWindingSeries
  rw [hJ,ginibreCircleHeatKernel,ginibreCircleProjectedDensity_coe,
    ginibreCirclePeriodization_eq_int_sum (by norm_num : (1:ℝ)≠0),ENNReal.ofReal_one,one_mul,
    ENNReal.tsum_toReal_eq (f:=fun n : ℤ ↦ gaussianPDF 0 T⁻¹ (u+n•(1:ℝ)))
      (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hPDF (n : ℤ) : (gaussianPDF 0 T⁻¹ (u+n•(1:ℝ))).toReal=
      gaussianPDFReal 0 T⁻¹ (u+n•(1:ℝ)) :=
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)
  simp_rw [hPDF]
  have hPow : (a:ℂ)^(1/2:ℂ)=(Real.sqrt a:ℂ) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num [Complex.ofReal_div],← Complex.ofReal_cpow ha.le,← Real.sqrt_eq_rpow]
  simp only [gaussianPDFReal_def,zsmul_one,sub_zero,NNReal.coe_inv]
  rw [show Real.sqrt (2*Real.pi*(T:ℝ)⁻¹)=Real.sqrt a by rfl,
    hPow,one_div,Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_exp]
  rw [tsum_mul_left]
  congr 1
  let f (m : ℤ) := Complex.exp (-(Real.pi:ℂ)/(a:ℂ)*((m:ℂ)+Complex.I*((u:ℂ)*Complex.I))^2)
  calc
    (∑' m, f m) = ∑' m, f (-m) := ((Equiv.neg ℤ).tsum_eq f).symm
    _ = _ := by
      apply tsum_congr
      intro m
      unfold f
      congr 1
      push_cast
      have hI : Complex.I*((u:ℂ)*Complex.I)=-(u:ℂ) := by
        rw [mul_comm (u:ℂ),← mul_assoc,Complex.I_mul_I,neg_one_mul]
      rw [hI]
      unfold a
      push_cast
      have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hπ,hT₁]
      ring

def crossoverRankOneMarkDensity (T : ℝ≥0) (s t : A) : ℝ≥0∞ :=
  ginibreCircleHeatKernel 1 T⁻¹ (t-s+((1/2:ℝ):A))

theorem crossoverRankOne_signedWindingSeries_eq_markDensity (T : ℝ≥0) (hT : 0<T)
    (s t : ℝ) :
    (∑' m : ℤ, (-1:ℂ)^m*Complex.exp
      (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*((t-s:ℝ):ℂ)))=
      ((crossoverRankOneMarkDensity T (s:A) (t:A)).toReal:ℂ) := by
  have h := crossoverRankOneWindingSeries_eq_heat T hT (t-s+1/2)
  unfold crossoverRankOneMarkDensity
  rw [← AddCircle.coe_sub,← AddCircle.coe_add,← h]
  unfold crossoverRankOneWindingSeries
  apply tsum_congr
  intro m
  have hExp : (-1:ℂ)^m=Complex.exp ((m:ℂ)*((Real.pi:ℂ)*Complex.I)) := by
    rw [Complex.exp_int_mul,Complex.exp_pi_mul_I]
  rw [hExp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem crossoverRankOneMarkDensity_pos {T : ℝ≥0} (hT : 0<T) (s t : A) :
    0<crossoverRankOneMarkDensity T s t :=
  ginibreCircleHeatKernel_pos _ (inv_pos.mpr hT) _

theorem lintegral_crossoverRankOneMarkDensity_right {T : ℝ≥0} (hT : 0<T) (s : A) :
    (∫⁻ t, crossoverRankOneMarkDensity T s t ∂ν)=1 := by
  let u : A := ((1/2:ℝ):A)-s
  let f := ginibreCircleHeatKernel 1 T⁻¹
  have he : crossoverRankOneMarkDensity T s=(fun t ↦ f (t+u)) := by
    funext t
    unfold crossoverRankOneMarkDensity f u
    congr 1
    abel
  rw [he,lintegral_add_right_eq_self]
  exact lintegral_ginibreCircleHeatKernel _ (inv_pos.mpr hT)

theorem lintegral_crossoverRankOneMarkDensity_left {T : ℝ≥0} (hT : 0<T) (t : A) :
    (∫⁻ s, crossoverRankOneMarkDensity T s t ∂ν)=1 := by
  let u : A := -t-((1/2:ℝ):A)
  let f := ginibreCircleHeatKernel 1 T⁻¹
  have he : (fun s ↦ crossoverRankOneMarkDensity T s t)=(fun s ↦ f (s+u)) := by
    funext s
    unfold crossoverRankOneMarkDensity f u
    rw [← ginibreCircleHeatKernel_neg T⁻¹ (t-s+((1/2:ℝ):A))]
    congr 1
    abel
  rw [he,lintegral_add_right_eq_self]
  exact lintegral_ginibreCircleHeatKernel _ (inv_pos.mpr hT)

def crossoverRankOneMarkLaw (T : ℝ≥0) : Measure (A×A) :=
  (Measure.prod ν ν).withDensity (fun p ↦ crossoverRankOneMarkDensity T p.1 p.2)

theorem isProbabilityMeasure_crossoverRankOneMarkLaw {T : ℝ≥0} (hT : 0<T) :
    IsProbabilityMeasure (crossoverRankOneMarkLaw T) := by
  constructor
  unfold crossoverRankOneMarkLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hM : Measurable (fun p : A×A ↦ crossoverRankOneMarkDensity T p.1 p.2) :=
    (measurable_ginibreCircleHeatKernel T⁻¹).comp ((measurable_snd.sub measurable_fst).add_const _)
  rw [lintegral_prod _ hM.aemeasurable]
  simp_rw [lintegral_crossoverRankOneMarkDensity_right hT,lintegral_const,measure_univ,mul_one]

end NHBandPoisson
