module

public import NHBandPoisson.GrowingDensityLocalTiltTaylor
public import NHBandPoisson.GrowingDensityClippedMean

/-! The radial Taylor polynomial integrates to a linear combination
of the two incident clipped means and three clipped second moments. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def growingDensityRadialMomentCorrection (q v ml mr Gll Glr Grr : ℝ) : ℝ :=
  q*v-q^2/(1-q)+q*(ml-mr)/3-(q/18)*(Gll+4*Glr+Grr)

def growingDensityRadialMomentPolynomial (q W v a b : ℝ) : ℝ :=
  q+growingDensityTiltLinear q a b+growingDensityTiltQuadratic q a b+(q*v-q^2/(1-q))/W

theorem growingDensityRadialMomentPolynomial_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : ℝ} (hW : W≠0)
    (q v : ℝ) (Y : ℤ→Ω→ℝ) (l r : ℤ)
    (hYm : ∀ j, Measurable (Y j)) (hY : ∀ j x, |Y j x|≤2) :
    (∫ x,growingDensityRadialMomentPolynomial q W v (Y l x) (Y r x) ∂μ) =
      q+growingDensityRadialMomentCorrection q v
        (growingDensityClippedMean μ W Y l) (growingDensityClippedMean μ W Y r)
        (growingDensityClippedSecondMoment μ W Y l l)
        (growingDensityClippedSecondMoment μ W Y l r)
        (growingDensityClippedSecondMoment μ W Y r r)/W := by
  have hI (j : ℤ) : Integrable (Y j) μ := growingDensity_integrable_of_abs_bound μ (hYm j) (hY j)
  have hM (j k : ℤ) : Integrable (fun x ↦ Y j x*Y k x) μ := by
    apply growingDensity_integrable_of_abs_bound μ ((hYm j).mul (hYm k)) (B:=4)
    intro x
    change |Y j x*Y k x|≤4
    rw [abs_mul]
    exact (mul_le_mul (hY j x) (hY k x) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hM' (j : ℤ) : Integrable (fun x ↦ (Y j x)^2) μ := by
    simpa only [pow_two] using hM j j
  have h4 : Integrable (fun x ↦ 4*(Y l x*Y r x)) μ := (hM l r).const_mul 4
  have hEq : (fun x ↦ growingDensityRadialMomentPolynomial q W v (Y l x) (Y r x)) =
      ((fun _ ↦ q)+(fun x ↦ (q/3)*(Y l-Y r) x)+
        (fun x ↦ -(q/18)*(((fun x ↦ (Y l x)^2)+(fun x ↦ 4*(Y l x*Y r x)))+
          (fun x ↦ (Y r x)^2)) x))+
        (fun _ ↦ (q*v-q^2/(1-q))/W) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,growingDensityRadialMomentPolynomial,growingDensityTiltLinear,
      growingDensityTiltQuadratic]
    ring
  rw [hEq]
  have hLin := ((hI l).sub (hI r)).const_mul (q/3)
  have hQuad := (((hM' l).add h4).add (hM' r)).const_mul (-(q/18))
  rw [integral_add' (((integrable_const q).add hLin).add hQuad) (integrable_const _),
    integral_add' ((integrable_const q).add hLin) hQuad,
    integral_add' (integrable_const q) hLin]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul]
  rw [integral_sub' (hI l) (hI r),integral_add' ((hM' l).add h4) (hM' r),
    integral_add' (hM' l) h4,integral_const_mul]
  simp only [growingDensityRadialMomentCorrection,growingDensityClippedMean,
    growingDensityClippedSecondMoment,pow_two]
  field_simp [hW]
  ring

theorem abs_growingDensityRadialMomentCorrection_sub_le {q v ml mr Gll Glr Grr
    ml' mr' Gll' Glr' Grr' εMean εCov : ℝ} (hq : 0≤q)
    (hm₁ : |ml-ml'|≤εMean) (hm₂ : |mr-mr'|≤εMean)
    (hG₁ : |Gll-Gll'|≤εCov) (hG₂ : |Glr-Glr'|≤εCov) (hG₃ : |Grr-Grr'|≤εCov) :
    |growingDensityRadialMomentCorrection q v ml mr Gll Glr Grr-
      growingDensityRadialMomentCorrection q v ml' mr' Gll' Glr' Grr'|≤
      q*((2/3)*εMean+(1/3)*εCov) := by
  have heq : growingDensityRadialMomentCorrection q v ml mr Gll Glr Grr-
      growingDensityRadialMomentCorrection q v ml' mr' Gll' Glr' Grr' =
        (q/3)*((ml-ml')-(mr-mr'))-(q/18)*((Gll-Gll')+4*(Glr-Glr')+(Grr-Grr')) := by
    unfold growingDensityRadialMomentCorrection
    ring
  rw [heq]
  have hm : |(ml-ml')-(mr-mr')|≤2*εMean := (abs_sub _ _).trans (by linarith)
  have hFour : |4*(Glr-Glr')|≤4*εCov := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    exact mul_le_mul_of_nonneg_left hG₂ (by norm_num)
  have hG : |(Gll-Gll')+4*(Glr-Glr')+(Grr-Grr')|≤6*εCov :=
    (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤q/3),abs_of_nonneg (by positivity : 0≤q/18)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left hG (by positivity))).trans_eq (by ring)

end NHBandPoisson
