module

public import NHBandPoisson.BoundedCharacteristicFunction
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! Independent, centered rows with vanishing bounds on each summand
and converging total variance have a Gaussian characteristic limit. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace NHBandPoisson

private theorem norm_prod_sub_prod_le {I : Type*} (s : Finset I) (f g : I → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf' j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have hg' j (hj : j ∈ s) := hg j (Finset.mem_insert_of_mem hj)
    have hF : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hf'
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hEq : f i*(∏ j ∈ s, f j) - g i*(∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) := by ring
    rw [hEq]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_mul,Complex.norm_mul]
    calc
      _ ≤ ‖f i-g i‖*1+1*‖(∏ j ∈ s, f j)-(∏ j ∈ s, g j)‖ := by
        gcongr
        exact hg i (Finset.mem_insert_self i s)
      _ ≤ _ := by rw [mul_one,one_mul]; exact add_le_add_right (ih hf' hg') _

private theorem charFun_centeredGaussian (t v : ℝ) (hv : 0 ≤ v) :
    charFun (gaussianReal 0 v.toNNReal) t = exp (↑((-(t^2)/2)*v:ℝ):ℂ) := by
  rw [charFun_gaussianReal,Real.coe_toNNReal _ hv]
  congr 1
  push_cast
  ring

theorem tendsto_charFun_sum_bounded_independent_rows
    {I Ω : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Y : ∀ n, I n → Ω n → ℝ} (hY : ∀ n i, Measurable (Y n i))
    (hInd : ∀ n, iIndepFun (Y n) (μ n)) (hMean : ∀ n i, (∫ p, Y n i p ∂μ n) = 0)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hB : ∀ n i, ∀ᵐ p ∂μ n, |Y n i p| ≤ b n)
    (hb₀ : Tendsto b atTop (𝓝 0)) {v : ℝ} (hv : 0 ≤ v)
    (hV : Tendsto (fun n ↦ ∑ i, Var[Y n i;μ n]) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun n ↦ charFun ((μ n).map (fun p ↦ ∑ i, Y n i p)) t) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) t)) := by
  let V (n : ℕ) := ∑ i, Var[Y n i;μ n]
  let A (n : ℕ) := charFun ((μ n).map (fun p ↦ ∑ i, Y n i p)) t
  let C (n : ℕ) := exp (↑((-(t^2)/2)*V n:ℝ):ℂ)
  have hA (n : ℕ) : A n = ∏ i, charFun ((μ n).map (Y n i)) t := by
    simpa only [Finset.prod_apply] using
      congr_fun (iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (hY n i).aemeasurable) (hInd n)) t
  have hC (n : ℕ) : C n = ∏ i, charFun (gaussianReal 0 (Var[Y n i;μ n]).toNNReal) t := by
    simp_rw [charFun_centeredGaussian t _ (variance_nonneg _ _)]
    unfold C V
    rw [Finset.mul_sum,Complex.ofReal_sum,Complex.exp_sum]
  have hBsmall : Tendsto (fun n ↦ |t| * b n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb₀.const_mul |t|
  have hApprox : ∀ᶠ n in atTop, ‖A n-C n‖ ≤ 2*(|t| * b n)*t^2*V n := by
    filter_upwards [hBsmall.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    rw [hA n,hC n]
    calc
      _ ≤ ∑ i, ‖charFun ((μ n).map (Y n i)) t - charFun (gaussianReal 0 (Var[Y n i;μ n]).toNNReal) t‖ := by
        apply norm_prod_sub_prod_le
        · intro i _
          have : IsProbabilityMeasure ((μ n).map (Y n i)) :=
            (Measure.isProbabilityMeasure_map_iff (hY n i).aemeasurable).mpr inferInstance
          exact norm_charFun_le_one t
        · intro i _
          exact norm_charFun_le_one t
      _ ≤ ∑ i, 2*(|t| * b n)*t^2*Var[Y n i;μ n] := Finset.sum_le_sum fun i _ ↦
        norm_charFun_map_sub_gaussianReal_le_of_bounded_centered (hY n i) (hMean n i) (hb n) (hB n i)
          (le_of_lt (show |t| * b n < 1 from hn))
      _ = _ := by unfold V; rw [Finset.mul_sum]
  have hUpper : Tendsto (fun n ↦ 2*(|t| * b n)*t^2*V n) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((hBsmall.const_mul (2:ℝ)).mul_const (t^2)).mul hV
  have hDiff : Tendsto (fun n ↦ A n-C n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hApprox hUpper
  have hC₀ : Tendsto C atTop (𝓝 (charFun (gaussianReal 0 v.toNNReal) t)) := by
    rw [charFun_centeredGaussian t v hv]
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp (hV.const_mul (-(t^2)/2)))
  simpa only [zero_add,sub_add_cancel] using hDiff.add hC₀

end NHBandPoisson
