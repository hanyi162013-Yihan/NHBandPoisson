module

public import NHBandPoisson.GaussianTailMillsBounds
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Mills bounds give the exact leading tail term for a
nondegenerate centered Gaussian squared. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

def gaussianSquareTailRate (v : ℝ≥0) : ℝ :=
  (2*(v:ℝ))⁻¹

def gaussianSquareTailConstant (v : ℝ≥0) : ℝ :=
  Real.sqrt (2*(v:ℝ)/Real.pi)

theorem measureReal_gaussianReal_zero_map_sq_Ioi {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 v).map (fun x : ℝ ↦ x^2)).real (Ioi t) =
      (2*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹)*
        ∫ x in Ioi (Real.sqrt t), Real.exp (-gaussianSquareTailRate v*x^2) := by
  let G := gaussianReal 0 v
  let r := Real.sqrt t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hSq : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const 2
  have hPre : (fun x : ℝ ↦ x^2) ⁻¹' Ioi t = Iio (-r) ∪ Ioi r := by
    ext x
    change t < x^2 ↔ x < -r ∨ r < x
    have he : r < |x| ↔ t < x^2 := by
      rw [← sq_lt_sq₀ hr (abs_nonneg x),sq_abs,show r^2 = t from Real.sq_sqrt ht]
    rw [← he]
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx]
      constructor
      · exact fun h ↦ Or.inl (by linarith)
      · rintro (h | h) <;> linarith
    · rw [abs_of_nonneg hx]
      constructor
      · exact Or.inr
      · rintro (h | h) <;> linarith
  have hDis : Disjoint (Iio (-r)) (Ioi r) := disjoint_left.mpr fun x h₁ h₂ ↦
    (show ¬ (r < x) by linarith [show x < -r from h₁]) h₂
  have hMap : G.map (fun x : ℝ ↦ -x) = G := by
    unfold G
    rw [gaussianReal_map_neg,neg_zero]
  have hNeg : G.real (Iio (-r)) = G.real (Ioi r) := by
    have hPreNeg : (fun x : ℝ ↦ -x) ⁻¹' Ioi r = Iio (-r) := by
      ext x
      change r < -x ↔ x < -r
      constructor <;> intro h <;> linarith
    rw [measureReal_def,← hPreNeg,← Measure.map_apply measurable_neg measurableSet_Ioi,hMap]
    rfl
  have hTail : G.real (Ioi r) =
      (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*∫ x in Ioi r, Real.exp (-gaussianSquareTailRate v*x^2) := by
    have hI : 0 ≤ ∫ x in Ioi r, gaussianPDFReal 0 v x :=
      integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
    change (gaussianReal 0 v).real (Ioi r) = _
    rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,ENNReal.toReal_ofReal hI]
    simp only [gaussianPDFReal_def,sub_zero,gaussianSquareTailRate,← integral_const_mul]
    congr 1
    funext x
    congr 1
    ring
  change (G.map (fun x : ℝ ↦ x^2)).real (Ioi t) = _
  rw [measureReal_def,Measure.map_apply hSq measurableSet_Ioi,hPre]
  change G.real (Iio (-r) ∪ Ioi r) = _
  rw [measureReal_union hDis measurableSet_Ioi,hNeg,hTail]
  ring

theorem gaussianSquareTailConstant_eq {v : ℝ≥0} (hv : 0 < v) :
    2*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*(2*gaussianSquareTailRate v)⁻¹ = gaussianSquareTailConstant v := by
  have hv₀ : 0 < (v:ℝ) := by exact_mod_cast hv
  let A := Real.sqrt (2*Real.pi*(v:ℝ))
  have hA : 0 < A := Real.sqrt_pos_of_pos (by positivity)
  have hA₂ : A^2 = 2*Real.pi*(v:ℝ) := Real.sq_sqrt (by positivity)
  unfold gaussianSquareTailConstant gaussianSquareTailRate
  change 2*A⁻¹*(2*(2*(v:ℝ))⁻¹)⁻¹ = _
  rw [show 2*(2*(v:ℝ))⁻¹ = (v:ℝ)⁻¹ by field_simp [hv₀.ne'],inv_inv]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow,inv_pow,hA₂]
  field_simp [Real.pi_ne_zero,hv₀.ne']

theorem gaussianSquare_scaled_tail_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t*Real.exp (gaussianSquareTailRate v*t)*
        ((gaussianReal 0 v).map (fun x : ℝ ↦ x^2)).real (Ioi t) ≤ gaussianSquareTailConstant v := by
  let b := gaussianSquareTailRate v
  let r := Real.sqrt t
  let A := 2*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  have hb : 0 < b := by unfold b gaussianSquareTailRate; positivity
  have hr : 0 < r := Real.sqrt_pos_of_pos ht
  have hA : 0 ≤ A := by unfold A; positivity
  have hr₂ : r^2 = t := Real.sq_sqrt ht.le
  have he := measureReal_gaussianReal_zero_map_sq_Ioi hv.ne' ht.le
  have h := (gaussianTailIntegral_mills_bounds hb hr).2
  calc
    _ = A*(r*Real.exp (b*r^2)*(∫ x in Ioi r, Real.exp (-b*x^2))) := by
      rw [he,hr₂]
      change r*Real.exp (b*t)*(A*(∫ x in Ioi r, Real.exp (-b*x^2))) = _
      ring
    _ ≤ A*(2*b)⁻¹ := mul_le_mul_of_nonneg_left h hA
    _ = _ := gaussianSquareTailConstant_eq hv

theorem tendsto_gaussianSquare_scaled_tail {v : ℝ≥0} (hv : 0 < v) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t*Real.exp (gaussianSquareTailRate v*t)*
      ((gaussianReal 0 v).map (fun x : ℝ ↦ x^2)).real (Ioi t)) atTop (𝓝 (gaussianSquareTailConstant v)) := by
  let A := 2*(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  let b := gaussianSquareTailRate v
  have hb : 0 < b := by unfold b gaussianSquareTailRate; positivity
  have h := ((tendsto_gaussianTailIntegral_mills hb).comp Real.tendsto_sqrt_atTop).const_mul A
  have hA : A*(2*b)⁻¹ = gaussianSquareTailConstant v := gaussianSquareTailConstant_eq hv
  rw [hA] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hTail := measureReal_gaussianReal_zero_map_sq_Ioi hv.ne' ht.le
  simp only [Function.comp_apply,Real.sq_sqrt ht.le,hTail]
  change A*(Real.sqrt t*Real.exp (b*t)*(∫ x in Ioi (Real.sqrt t), Real.exp (-b*x^2))) =
    Real.sqrt t*Real.exp (b*t)*(A*(∫ x in Ioi (Real.sqrt t), Real.exp (-b*x^2)))
  ring

end NHBandPoisson
