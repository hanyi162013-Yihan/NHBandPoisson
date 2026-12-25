module

public import NHBandPoisson.PoissonDirectionDilation

/-! A dimension-free clipped first moment in a projective chart for every
nonnegative quadratic tilt and every diagonal insertion. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {J : Type*} [Fintype J]

def directionChartMass (x : J → ℂ) := (1+∑ j,‖x j‖^2)⁻¹

def directionChartForm (a : ℝ) (b : J → ℝ) (x : J → ℂ) := a+∑ j,b j*‖x j‖^2

def directionChartEnergy (a : ℝ) (b : J → ℝ) (x : J → ℂ) :=
  directionChartForm a b x * directionChartMass x

def directionChartWeight (W : ℕ) (a : ℝ) (b : J → ℝ) (x : J → ℂ) :=
  directionChartMass x^(Fintype.card J+2)*Real.exp (-(W:ℝ)*directionChartEnergy a b x)

theorem directionChartMass_mem (x : J → ℂ) : directionChartMass x ∈ Ioc (0:ℝ) 1 := by
  unfold directionChartMass
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp; positivity)⟩

theorem directionChartForm_scale (a : ℝ) (b : J → ℝ) (x : J → ℂ) (t : ℂ) :
    directionChartForm a b (t • x) = a+‖t‖^2*(∑ j,b j*‖x j‖^2) := by
  simp only [directionChartForm,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  exact congrArg (a+·) (Finset.sum_congr rfl fun j _ ↦ by ring)

theorem directionChartMass_scale {c : ℝ} (hc : 0<c) (hc' : c≤1) (x : J → ℂ)
    {t : ℂ} (ht : ‖t‖^2=directionDilate c) :
    directionChartMass (t • x) = (1-c/2)*directionChartMass x/(1-c/2*directionChartMass x) := by
  have h1 : 0<1-c/2 := by linarith
  have h2 : 0≤∑ j,‖x j‖^2 := by positivity
  have hu : 0<1-c/2*directionChartMass x := by nlinarith [(directionChartMass_mem x).2]
  apply (eq_div_iff hu.ne').mpr
  simp only [directionChartMass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,ht,
    directionDilate]
  let a := ∑ j, ‖x j‖^2
  have hp : 0<1+(1-c/2)⁻¹*a := by
    have hx : 0≤a := h2
    positivity
  change (1+(1-c/2)⁻¹*a)⁻¹*(1-c/2*(1+a)⁻¹)=(1-c/2)*(1+a)⁻¹
  rw [← div_eq_inv_mul,div_eq_iff hp.ne']
  have ha : 0≤a := h2
  have hcn : 2-c ≠ 0 := by linarith
  field_simp [hcn]
  ring

theorem directionChartEnergy_scale {a c : ℝ} (hc : 0<c) (hc' : c≤1)
    (ha : 0≤a) (b : J → ℝ) (x : J → ℂ) {t : ℂ} (ht : ‖t‖^2=directionDilate c) :
    (1-c/2*directionChartMass x)*directionChartEnergy a b (t • x) ≤ directionChartEnergy a b x := by
  have hq : 0<1-c/2 := by linarith
  have h := directionChartMass_mem x
  have hu : 0<1-c/2*directionChartMass x := by nlinarith [h.2]
  unfold directionChartEnergy
  rw [directionChartForm_scale,directionChartMass_scale hc hc' x ht,ht,directionDilate,
    ← mul_div_assoc,mul_div_cancel₀ _ hu.ne',← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.1.le
  rw [add_mul,mul_right_comm _ _ (1-c/2),inv_mul_cancel₀ hq.ne',one_mul]
  exact add_le_add (mul_le_of_le_one_right ha (by linarith)) le_rfl

@[fun_prop] theorem measurable_directionChartMass :
    Measurable (directionChartMass (J:=J)) := by unfold directionChartMass; fun_prop

@[fun_prop] theorem measurable_directionChartForm (a : ℝ) (b : J → ℝ) :
    Measurable (directionChartForm a b) := by unfold directionChartForm; fun_prop

@[fun_prop] theorem measurable_directionChartEnergy (a : ℝ) (b : J → ℝ) :
    Measurable (directionChartEnergy a b) := by unfold directionChartEnergy; fun_prop

@[fun_prop] theorem measurable_directionChartWeight (W : ℕ) (a : ℝ) (b : J → ℝ) :
    Measurable (directionChartWeight W a b) := by unfold directionChartWeight; fun_prop

theorem directionChart_moment {c a d : ℝ} (hc : 0<c) (hc' : c≤1)
    (ha : 0≤a) (b : J → ℝ) (hd : 0≤d) {g : J → ℝ} (hg : ∀ j,0≤g j)
    (hw : W ≤ Fintype.card J+2) :
    (∫⁻ x : J → ℂ, if directionChartEnergy a b x ≤ 1-c then
      ENNReal.ofReal ((W:ℝ)*directionChartMass x *
        (directionChartWeight W a b x * directionChartForm d g x)) else 0) ≤
    ENNReal.ofReal (directionBound c) * ∫⁻ x : J → ℂ,
      ENNReal.ofReal (directionChartWeight W a b x * directionChartForm d g x) := by
  let t : ℂ := Real.sqrt (directionDilate c)
  have hp : 0<directionDilate c := zero_lt_one.trans_le (directionDilate_one_le hc hc')
  have ht : ‖t‖^2=directionDilate c := by
    rw [show t=(Real.sqrt (directionDilate c):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt hp.le]
  have ht' : t≠0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at ht; linarith
  let F := fun x : J → ℂ ↦ ENNReal.ofReal (directionChartWeight W a b x * directionChartForm d g x)
  have hF : Measurable F := by unfold F; fun_prop
  have hFt : Measurable (fun x ↦ F (t • x)) := hF.comp (measurable_const_smul t)
  rw [lintegral_complexCoordinateScale t ht' hF,ht,← mul_assoc,← lintegral_const_mul _ hFt]
  apply lintegral_mono
  intro x
  dsimp only
  split
  · rename_i hE
    have h := directionChartMass_mem x
    have hW := direction_dilated_weight hc hc' h.1.le h.2 hE (directionChartEnergy_scale hc hc' ha b x ht) hw
    rw [← directionChartMass_scale hc hc' x ht] at hW
    have h0 : 0≤∑ j,g j*‖x j‖^2 := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hg j) (sq_nonneg _)
    have h1 : 0≤directionChartForm d g x := add_nonneg hd h0
    have h2 : directionChartForm d g x≤directionChartForm d g (t • x) := by
      rw [directionChartForm_scale,ht]
      exact add_le_add le_rfl (le_mul_of_one_le_left h0 (directionDilate_one_le hc hc'))
    have hC : 0≤directionBound c := by unfold directionBound; positivity
    unfold F
    rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hp.le _))]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc ((↑W:ℝ)*directionChartMass x),← mul_assoc (directionBound c * _)]
    refine mul_le_mul hW h2 h1 ?_
    have hs := (directionChartMass_mem (t • x)).1
    unfold directionChartWeight
    positivity
  · exact bot_le

end NHBandPoisson

