module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.Complex.Basic

/-! Uniform convergence of a multiplier to one preserves absolute
mean convergence of a bounded insertion under finite mass bounds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_norm_crossoverUniformInsertion_mul_sub_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) {M : ℝ≥0∞} (hM : M≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤M)
    (F G R : ∀ n,Ω n→ℂ) (hF : ∀ n,Measurable (F n))
    (hG : ∀ n,Measurable (G n)) (hR : ∀ n,Measurable (R n))
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hFb : ∀ n x,‖F n x‖≤C) (hGb : ∀ n x,‖G n x‖≤D)
    (hF₀ : Tendsto (fun n ↦ ∫ x,‖F n x-G n x‖ ∂μ n) atTop (𝓝 0))
    (hR₀ : ∀ e>0,∀ᶠ n in atTop,∀ x,‖R n x-1‖≤e) :
    Tendsto (fun n ↦ ∫ x,‖R n x*F n x-G n x‖ ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := C*M.toReal
  let e := (ε/2)/(a+1)
  have ha : 0≤a := mul_nonneg hC ENNReal.toReal_nonneg
  have he : 0<e := div_pos (half_pos hε) (by positivity)
  filter_upwards [hMass,hR₀ e he,hF₀.eventually_le_const (half_pos hε)] with n hn hRn hFn
  let : IsFiniteMeasure (μ n) := ⟨hn.trans_lt hM.lt_top⟩
  let E (x : Ω n) := ‖F n x-G n x‖
  let A (x : Ω n) := ‖R n x*F n x-G n x‖
  have hEmeas : Measurable E := ((hF n).sub (hG n)).norm
  have hAmeas : Measurable A := (((hR n).mul (hF n)).sub (hG n)).norm
  have hEbound x : E x≤C+D := (norm_sub_le _ _).trans (add_le_add (hFb n x) (hGb n x))
  have hE : Integrable E (μ n) :=
    (integrable_const (C+D)).mono' hEmeas.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hEbound x)
  have hPoint (x : Ω n) : A x≤e*C+E x := by
    unfold A E
    rw [show R n x*F n x-G n x=(R n x-1)*F n x+(F n x-G n x) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul (hRn x) (hFb n x) (norm_nonneg _) he.le) le_rfl
  have hConst : Integrable (fun _ : Ω n ↦ e*C) (μ n) := integrable_const _
  have hVal : (∫ x,A x ∂μ n)≤e*C*(μ n).real univ+(∫ x,E x ∂μ n) := by
    have hA : Integrable A (μ n) :=
      (hConst.add hE).mono' hAmeas.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint x)
    refine (integral_mono hA (hConst.add hE) hPoint).trans_eq ?_
    change (∫ x,e*C+E x ∂μ n)=_
    rw [integral_add hConst hE,integral_const,smul_eq_mul,mul_comm ((μ n).real univ)]
  have hBound : e*C*(μ n).real univ<ε/2 := by
    have hm : (μ n).real univ≤M.toReal := ENNReal.toReal_mono hM hn
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg he.le hC)).trans_lt ?_
    change e*C*M.toReal<ε/2
    rw [mul_assoc]
    change e*a<ε/2
    have h := mul_lt_mul_of_pos_left (lt_add_one a) he
    have hEq : e*(a+1)=ε/2 := div_mul_cancel₀ _ (by positivity)
    exact h.trans_eq hEq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hVal.trans_lt ((add_lt_add_of_lt_of_le hBound hFn).trans_eq (add_halves _))

end NHBandPoisson
