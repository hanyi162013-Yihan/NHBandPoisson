module

public import NHBandPoisson.GinibreBridgePrefix
public import NHBandPoisson.GinibreQuarticStepError

/-! Independent one-step bounds combine into two-window bridge error bounds. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem ginibre_ofReal_exp_sub_one_add_one {x : ℝ} (hx : 0≤x) :
    ENNReal.ofReal (Real.exp x-1)+1=ENNReal.ofReal (Real.exp x) := by
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (sub_nonneg.mpr (Real.one_le_exp hx)) zero_le_one,
    sub_add_cancel]

theorem lintegral_ginibreIndependentWindowError_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ) (hv : Measurable v)
    (hNonneg : ∀ x, 0≤v x) {a : ℝ} (ha : 0≤a)
    (hStep : (∫⁻ x, ENNReal.ofReal (Real.exp (v x)-1) ∂μ)≤ENNReal.ofReal a) (n : ℕ) :
    (∫⁻ x : Fin n → X, ENNReal.ofReal (Real.exp (∑ i, v (x i))-1)
      ∂Measure.pi (fun _ : Fin n ↦ μ))≤
        ENNReal.ofReal ((a*n)*Real.exp (a*n)) := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let T (x : Fin n → X) := ∑ i, v (x i)
  let P (x : X) := ENNReal.ofReal (Real.exp (v x))
  let Q (x : X) := ENNReal.ofReal (Real.exp (v x)-1)
  have hP : Measurable P := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hv)
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp hv).sub measurable_const)
  have h1 : (∫⁻ x, P x ∂μ)≤ENNReal.ofReal (Real.exp a) := by
    have he : P=fun x ↦ Q x+1 := (funext fun x ↦ ginibre_ofReal_exp_sub_one_add_one (hNonneg x)).symm
    rw [he,lintegral_add_left hQ,lintegral_const,measure_univ,mul_one]
    exact (add_le_add_left hStep _).trans
      (by rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add ha zero_le_one]
          exact ENNReal.ofReal_le_ofReal (Real.add_one_le_exp a))
  have hT : Measurable T := Finset.measurable_sum _ fun i _ ↦ hv.comp (measurable_pi_apply i)
  have hNonnegT (x : Fin n → X) : 0≤T x := Finset.sum_nonneg fun i _ ↦ hNonneg (x i)
  let R (x : Fin n → X) := ENNReal.ofReal (Real.exp (T x)-1)
  have hR : Measurable R := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp hT).sub measurable_const)
  have hI : (∫⁻ x, R x ∂ν)+1≤ENNReal.ofReal (Real.exp (a*n)) := by
    calc
      _ = ∫⁻ x, R x+1 ∂ν := by rw [lintegral_add_left hR,lintegral_const,measure_univ,mul_one]
      _ = ∫⁻ x : Fin n → X, ∏ i, P (x i) ∂ν := by
        apply lintegral_congr
        intro x
        rw [ginibre_ofReal_exp_sub_one_add_one (hNonnegT x)]
        dsimp only [T,P]
        rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
      _ = ∏ _i : Fin n, ∫⁻ x, P x ∂μ := lintegral_fin_product_eq_product (fun _ ↦ hP)
      _ ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.exp a) :=
        Finset.prod_le_prod (fun _ _ ↦ h1)
      _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum]
        simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have haₙ : 0≤a*n := by positivity
  change (∫⁻ x, R x ∂ν)≤_
  refine (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top ?_).trans
    (ENNReal.ofReal_le_ofReal (ginibre_exp_sub_one_le_mul_exp (a*n)))
  rw [ginibre_ofReal_exp_sub_one_add_one haₙ]
  exact hI

private theorem ginibre_exp_add_sub_one_le_average (a b : ℝ) :
    Real.exp (a+b)-1≤((Real.exp (2*a)-1)+(Real.exp (2*b)-1))/2 := by
  rw [Real.exp_add,two_mul,two_mul,Real.exp_add,Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp a-Real.exp b)]

theorem lintegral_ginibreTwoWindowError_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (A B : X → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ x, 0≤A x) (hB₀ : ∀ x, 0≤B x) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (A x+B x)-1) ∂ν) ≤
      ((∫⁻ x, ENNReal.ofReal (Real.exp (2*A x)-1) ∂ν)+
        (∫⁻ x, ENNReal.ofReal (Real.exp (2*B x)-1) ∂ν))/2 := by
  let U (x : X) := ENNReal.ofReal (Real.exp (2*A x)-1)
  let V (x : X) := ENNReal.ofReal (Real.exp (2*B x)-1)
  have hU : Measurable U := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (hA.const_mul 2)).sub measurable_const)
  have hV : Measurable V := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (hB.const_mul 2)).sub measurable_const)
  change _≤((∫⁻ x, U x ∂ν)+(∫⁻ x, V x ∂ν))/2
  calc
    _ ≤ ∫⁻ x, (U x+V x)*(2:ℝ≥0∞)⁻¹ ∂ν := by
      apply lintegral_mono
      intro x
      have hu := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num : (0:ℝ)≤2) (hA₀ x)))
      have hv := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num : (0:ℝ)≤2) (hB₀ x)))
      have h := ENNReal.ofReal_le_ofReal (ginibre_exp_add_sub_one_le_average (A x) (B x))
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_add hu hv,
        ENNReal.ofReal_ofNat,div_eq_mul_inv] at h
      exact h
    _ = _ := by
      have hUV : Measurable (fun x ↦ U x+V x) := hU.add hV
      rw [lintegral_mul_const _ hUV,lintegral_add_left hU,div_eq_mul_inv]

theorem lintegral_ginibreTwoDominatedWindows_le
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Ω)
    (v : X → ℝ) (hv : Measurable v) (hv₀ : ∀ x, 0≤v x)
    {a D : ℝ} (ha : 0≤a) (hD : 0≤D)
    (hOne : (∫⁻ u, ENNReal.ofReal (Real.exp (2*v u)-1) ∂μ)≤ENNReal.ofReal a)
    {m n : ℕ} (u : Ω → Fin m → X) (w : Ω → Fin n → X)
    (hu : Measurable u) (hw : Measurable w)
    (hU : ∀ f : (Fin m → X) → ℝ≥0∞, Measurable f →
      (∫⁻ x, f (u x) ∂ν) ≤ ENNReal.ofReal D*∫⁻ z, f z ∂Measure.pi (fun _ : Fin m ↦ μ))
    (hW : ∀ f : (Fin n → X) → ℝ≥0∞, Measurable f →
      (∫⁻ x, f (w x) ∂ν) ≤ ENNReal.ofReal D*∫⁻ z, f z ∂Measure.pi (fun _ : Fin n ↦ μ)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((∑ i, v (u x i))+(∑ i, v (w x i)))-1) ∂ν) ≤
      ENNReal.ofReal (D*a*((m:ℝ)+n)*Real.exp (a*((m:ℝ)+n))/2) := by
  let N := (m:ℝ)+n
  have hWindow (j : ℕ) (hj : (j:ℝ)≤N) (φ : Ω → Fin j → X)
      (hDom : ∀ f : (Fin j → X) → ℝ≥0∞, Measurable f →
        (∫⁻ x, f (φ x) ∂ν) ≤ ENNReal.ofReal D*∫⁻ z, f z ∂Measure.pi (fun _ : Fin j ↦ μ)) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (2*(∑ i, v (φ x i)))-1) ∂ν) ≤
        ENNReal.ofReal (D*a*j*Real.exp (a*N)) := by
    let F (z : Fin j → X) := ENNReal.ofReal (Real.exp (∑ i, 2*v (z i))-1)
    have hF : Measurable F := ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (hv.const_mul 2).comp (measurable_pi_apply i))).sub measurable_const)
    have hE : (∫⁻ x, ENNReal.ofReal (Real.exp (2*(∑ i, v (φ x i)))-1) ∂ν) =
        ∫⁻ x, F (φ x) ∂ν := by
      apply lintegral_congr
      intro x
      dsimp only [F]
      rw [Finset.mul_sum]
    rw [hE]
    refine (hDom F hF).trans ?_
    have hI := lintegral_ginibreIndependentWindowError_le μ (fun x ↦ 2*v x) (hv.const_mul 2)
      (fun x ↦ mul_nonneg (by norm_num) (hv₀ x)) ha hOne j
    calc
      _ ≤ ENNReal.ofReal D*ENNReal.ofReal ((a*j)*Real.exp (a*j)) := mul_le_mul_right hI _
      _ = ENNReal.ofReal (D*((a*j)*Real.exp (a*j))) := by rw [ENNReal.ofReal_mul hD]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj ha))
          (by positivity)
  let A (x : Ω) := ∑ i, v (u x i)
  let B (x : Ω) := ∑ i, v (w x i)
  have hA : Measurable A := Finset.measurable_sum _ fun i _ ↦
    hv.comp ((measurable_pi_apply i).comp hu)
  have hB : Measurable B := Finset.measurable_sum _ fun i _ ↦
    hv.comp ((measurable_pi_apply i).comp hw)
  have h₁ := hWindow m (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n)) u hU
  have h₂ := hWindow n (by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) m]) w hW
  refine (lintegral_ginibreTwoWindowError_le ν A B hA hB
    (fun x ↦ Finset.sum_nonneg (fun _ _ ↦ hv₀ _))
    (fun x ↦ Finset.sum_nonneg (fun _ _ ↦ hv₀ _))).trans ?_
  calc
    _ ≤ (ENNReal.ofReal (D*a*m*Real.exp (a*N))+ENNReal.ofReal (D*a*n*Real.exp (a*N)))/2 := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul_left (add_le_add h₁ h₂) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp only [N]
      ring

end NHBandPoisson
