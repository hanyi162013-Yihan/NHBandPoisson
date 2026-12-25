module

public import NHBandPoisson.GinibreQuarticConvexEnvelope
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! A one-dimensional quadratic-growth quartic envelope has a controlled exponential moment. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem exp_le_one_add_mul_exp (a : ℝ) : Real.exp a≤1+a*Real.exp a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem exists_integral_exp_ginibreQuarticEnvelope_le {v : ℝ≥0} (hv : 0<v) :
    ∃ C > (0:ℝ), ∀ (T : ℝ) {b : ℝ}, 0≤b → 2*b*T^2≤(4*(v:ℝ))⁻¹ →
      Integrable (fun x ↦ Real.exp (b*ginibreQuarticConvexEnvelope T x)) (gaussianReal 0 v) ∧
        (∫ x, Real.exp (b*ginibreQuarticConvexEnvelope T x) ∂gaussianReal 0 v) ≤ Real.exp (C*b) := by
  let μ := gaussianReal 0 v
  let a := (4*(v:ℝ))⁻¹
  let R (x : ℝ) := x^4*Real.exp (a*x^2)
  have hv₀ : 0<(v:ℝ) := by exact_mod_cast hv
  have ha : 0<a := by unfold a; positivity
  have hRI : Integrable R μ := by
    unfold μ
    rw [gaussianReal_of_var_ne_zero _ hv.ne',
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hEq (x : ℝ) : (gaussianPDF 0 v x).toReal • R x =
        (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*(x^4*Real.exp (-a*x^2)) := by
      rw [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      unfold gaussianPDFReal R
      rw [sub_zero,smul_eq_mul,mul_assoc,mul_left_comm (Real.exp _) (x^4),← Real.exp_add]
      congr 2
      unfold a
      field_simp
      ring
    simp_rw [hEq]
    have hI : Integrable (fun x : ℝ ↦ x^4*Real.exp (-a*x^2)) := by
      simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq ha (show (-1:ℝ)<4 by norm_num))
    exact hI.const_mul _
  let C := 1+∫ x, R x ∂μ
  have hR₀ (x : ℝ) : 0≤R x := by unfold R; positivity
  have hInt₀ : 0≤∫ x, R x ∂μ := integral_nonneg hR₀
  refine ⟨C,by unfold C; linarith,?_⟩
  intro T b hb hSmall
  let F (x : ℝ) := Real.exp (b*ginibreQuarticConvexEnvelope T x)
  have hF : Continuous F := Real.continuous_exp.comp
    ((continuous_ginibreQuarticConvexEnvelope T).const_mul b)
  have hDom (x : ℝ) : F x≤1+b*R x := by
    let d := ginibreQuarticConvexEnvelope T x
    have hD : 0≤d := ginibreQuarticConvexEnvelope_nonneg T x
    have hD4 : d≤x^4 := ginibreQuarticConvexEnvelope_le_quartic T x
    have hExp : Real.exp (b*d)≤Real.exp (a*x^2) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (ginibreQuarticConvexEnvelope_le_quadratic T x) hb).trans
        (calc
          _ = (2*b*T^2)*x^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (sq_nonneg x))
    have h := mul_le_mul hD4 hExp (Real.exp_nonneg _) (by positivity : 0≤x^4)
    refine (exp_le_one_add_mul_exp _).trans ?_
    simpa only [mul_assoc,R] using add_le_add_right (mul_le_mul_of_nonneg_left h hb) 1
  have hB : Integrable (fun x ↦ 1+b*R x) μ := (integrable_const _).add (hRI.const_mul b)
  have hFI : Integrable F μ := hB.mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
  refine ⟨hFI,(integral_mono hFI hB hDom).trans ?_⟩
  change (∫ x, 1+b*R x ∂μ)≤Real.exp (C*b)
  rw [integral_add (integrable_const _) (hRI.const_mul b),integral_const,integral_const_mul]
  simp only [probReal_univ,one_smul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold C
  nlinarith only [hb]


private theorem ginibreQuarticConvexEnvelope_sqrt_mul {v : ℝ} (hv : 0<v) (T x : ℝ) :
    ginibreQuarticConvexEnvelope T (Real.sqrt v*x) =
      v^2*ginibreQuarticConvexEnvelope (T/Real.sqrt v) x := by
  have hsq : (Real.sqrt v)^2=v := Real.sq_sqrt hv.le
  have hx : (Real.sqrt v*x)^2=x^2*v := by rw [mul_pow,hsq,mul_comm]
  have hT : T^2=(T/Real.sqrt v)^2*v := by
    rw [div_pow,hsq,div_mul_cancel₀ _ hv.ne']
  unfold ginibreQuarticConvexEnvelope
  dsimp only
  have hMin : min (x^2*v) (T^2)=min (x^2) ((T/Real.sqrt v)^2)*v := by
    rw [min_mul_of_nonneg _ _ hv.le,← hT]
  rw [hx,hMin]
  ring

theorem exists_integral_exp_ginibreQuarticEnvelope_le_uniform :
    ∃ C > (0:ℝ), ∀ {v : ℝ≥0}, 0<v → ∀ (T : ℝ) {b : ℝ}, 0≤b →
      2*b*T^2≤(4*(v:ℝ))⁻¹ →
      Integrable (fun x ↦ Real.exp (b*ginibreQuarticConvexEnvelope T x)) (gaussianReal 0 v) ∧
        (∫ x, Real.exp (b*ginibreQuarticConvexEnvelope T x) ∂gaussianReal 0 v) ≤
          Real.exp (C*(v:ℝ)^2*b) := by
  obtain ⟨C,hC,hUnit⟩ := exists_integral_exp_ginibreQuarticEnvelope_le (v:=1) one_pos
  refine ⟨C,hC,?_⟩
  intro v hv T b hb hSmall
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  let a := Real.sqrt (v:ℝ)
  let η := gaussianReal 0 1
  let F (x : ℝ) := Real.exp (b*ginibreQuarticConvexEnvelope T x)
  have hF : Continuous F := Real.continuous_exp.comp
    ((continuous_ginibreQuarticConvexEnvelope T).const_mul b)
  have hM : Measurable (fun x : ℝ ↦ a*x) := measurable_const.mul measurable_id
  have hLaw : η.map (fun x : ℝ ↦ a*x)=gaussianReal 0 v := by
    unfold η
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply Subtype.ext
    exact Real.sq_sqrt v.coe_nonneg
  have hA : (a)^2=(v:ℝ) := Real.sq_sqrt hv'.le
  have hS : 2*(b*(v:ℝ)^2)*(T/a)^2≤(4*((1:ℝ≥0):ℝ))⁻¹ := by
    rw [div_pow,hA,NNReal.coe_one,mul_one]
    calc
      _ = 2*b*T^2*(v:ℝ) := by field_simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hSmall hv'.le
        rwa [show (4*(v:ℝ))⁻¹*(v:ℝ)=(4:ℝ)⁻¹ by field_simp] at h
  have h := hUnit (T/a) (b:=b*(v:ℝ)^2) (by positivity) hS
  have hE (x : ℝ) : F (a*x)=Real.exp ((b*(v:ℝ)^2)*ginibreQuarticConvexEnvelope (T/a) x) := by
    unfold F a
    rw [ginibreQuarticConvexEnvelope_sqrt_mul hv',mul_assoc]
  change Integrable F _ ∧ (∫ x, F x ∂gaussianReal 0 v)≤_
  rw [← hLaw,integrable_map_measure hF.aestronglyMeasurable hM.aemeasurable,
    integral_map hM.aemeasurable hF.aestronglyMeasurable]
  have hCompose : F ∘ (fun x : ℝ ↦ a*x) =
      fun x ↦ Real.exp ((b*(v:ℝ)^2)*ginibreQuarticConvexEnvelope (T/a) x) := funext hE
  simp only [hCompose,hE]
  exact ⟨h.1,h.2.trans_eq (by congr 1; ring)⟩

end NHBandPoisson
