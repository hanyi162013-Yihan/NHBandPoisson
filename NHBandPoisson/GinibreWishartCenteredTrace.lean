module

public import NHBandPoisson.GinibreWishartTraceMoments
public import NHBandPoisson.IndependentEntryObservables

/-! Exact centering of the radial trace leaves variance of order the
number of sites divided by the width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k W : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreWishartCenteredTrace (R : M) : ℝ := R.trace.re-(k:ℝ)

theorem measurable_ginibreWishartCenteredTrace :
    Measurable (ginibreWishartCenteredTrace (k:=k)) :=
  (Complex.continuous_re.comp continuous_id.matrix_trace).measurable.sub_const _

private theorem neg_log_one_sub_centered_le {u : ℝ} (hu : |u|≤1/2) :
    -Real.log (1-u)-u≤2*u^2 := by
  have hu' : u≤1/2 := (le_abs_self u).trans hu
  have h₀ : 0<1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at h
  have hEq : (1-u)⁻¹-1-u=u^2/(1-u) := by
    field_simp
    ring
  calc
    _ ≤ u^2/(1-u) := (sub_le_sub_right h u).trans_eq hEq
    _ ≤ 2*u^2 := by
      apply (div_le_iff₀ h₀).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg u)]

theorem lintegral_exp_ginibreWishartCenteredTrace_le (hk : 0<k) (hW : 0<W)
    {a : ℝ} (ha : |a|≤(W:ℝ)/2) :
    (∫⁻ R : M, ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))
      ∂ginibreScaledWishartLaw W W k)≤
        ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2/W)) := by
  let μ := ginibreScaledWishartLaw W W k
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have ha' : a<(W:ℝ) := by linarith only [(le_abs_self a).trans ha,hW']
  have hEq (R : M) : ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))=
      ENNReal.ofReal (Real.exp (-a*(k:ℝ)))*ENNReal.ofReal (Real.exp (a*R.trace.re)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    unfold ginibreWishartCenteredTrace
    congr 2
    ring
  have hf : Measurable (fun R : M ↦ ENNReal.ofReal (Real.exp (a*R.trace.re))) :=
    (Real.measurable_exp.comp ((Complex.continuous_re.comp continuous_id.matrix_trace).measurable.const_mul a)).ennreal_ofReal
  simp only [hEq]
  rw [lintegral_const_mul _ hf,lintegral_exp_ginibreScaledWishartLaw_trace hk hW W hW' a ha',
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let u := a/(W:ℝ)
  have hu : |u|≤1/2 := by
    unfold u
    rw [abs_div,abs_of_pos hW']
    apply (div_le_iff₀ hW').mpr
    linarith only [ha]
  have h₀ : 0<1-u := sub_pos.mpr ((div_lt_one hW').mpr ha')
  change Real.exp (-a*(k:ℝ))*((1-u)⁻¹)^(k*W)≤_
  rw [← Real.exp_log (inv_pos.mpr h₀),← Real.exp_nat_mul,← Real.exp_add,Real.log_inv]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_centered_le hu)
    (Nat.cast_nonneg (α:=ℝ) (k*W))
  convert h using 1 <;> unfold u <;> push_cast <;> field_simp
  ring

def ginibreWishartFieldCenteredTrace {J : Type*} [Fintype J] (R : J → M) : ℝ :=
  ∑ j, ginibreWishartCenteredTrace (R j)

theorem measurable_ginibreWishartFieldCenteredTrace {J : Type*} [Fintype J] :
    Measurable (ginibreWishartFieldCenteredTrace (J:=J) (k:=k)) :=
  Finset.measurable_fun_sum _ (fun _ _ ↦ measurable_ginibreWishartCenteredTrace.comp (measurable_pi_apply _))

theorem lintegral_exp_sum_ginibreWishartField {J : Type*} [Fintype J]
    {g : M → ℝ} (hg : Measurable g) (a : ℝ) :
    (∫⁻ R : J → M, ENNReal.ofReal (Real.exp (a*∑ j, g (R j)))
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k)) =
        (∫⁻ R : M, ENNReal.ofReal (Real.exp (a*g R)) ∂ginibreScaledWishartLaw W W k)^Fintype.card J := by
  let μ := ginibreScaledWishartLaw W W k
  let P := Measure.pi (fun _ : J ↦ μ)
  let f (R : M) := ENNReal.ofReal (Real.exp (a*g R))
  let F (j : J) (R : J → M) := f (R j)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw W k)
      ((continuous_id.const_smul ((W:ℝ)⁻¹)).measurable.aemeasurable)).mpr inferInstance
  have hf : Measurable f := (Real.measurable_exp.comp (hg.const_mul a)).ennreal_ofReal
  have hF (j : J) : Measurable (F j) := hf.comp (measurable_pi_apply j)
  have hi : iIndepFun F P := iIndepFun_pi (fun _ ↦ hf.aemeasurable)
  have hEq (R : J → M) : ENNReal.ofReal (Real.exp (a*∑ j, g (R j)))=∏ j, F j R := by
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg]
    exact fun _ _ ↦ Real.exp_nonneg _
  change (∫⁻ R : J → M, ENNReal.ofReal (Real.exp (a*∑ j, g (R j))) ∂P)=_
  simp only [hEq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hi hF]
  calc
    _ = ∏ _ : J, ∫⁻ R : M, f R ∂μ := by
      apply Finset.prod_congr rfl
      intro j _
      let h := measurePreserving_eval (μ:=fun _ : J ↦ μ) j
      exact h.lintegral_comp hf
    _ = _ := by rw [Finset.prod_const,Finset.card_univ]

theorem lintegral_exp_ginibreWishartFieldCenteredTrace_le {J : Type*} [Fintype J]
    (hk : 0<k) (hW : 0<W) {a : ℝ} (ha : |a|≤(W:ℝ)/2) :
    (∫⁻ R : J → M, ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R))
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k))≤
        ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2*((Fintype.card J:ℝ)/W))) := by
  unfold ginibreWishartFieldCenteredTrace
  rw [lintegral_exp_sum_ginibreWishartField measurable_ginibreWishartCenteredTrace]
  refine (pow_le_pow_left' (lintegral_exp_ginibreWishartCenteredTrace_le hk hW ha) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  congr 2
  ring

end NHBandPoisson
