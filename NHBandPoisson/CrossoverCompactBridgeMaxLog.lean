module

public import NHBandPoisson.CrossoverCompactBridgeAdditiveBounds
public import NHBandPoisson.CrossoverCompactHeatQuadraticMoment

/-! Every clipped increment logarithm on the compact bridge is small
at a common moving cutoff. At this cutoff the sum of fifth-order
errors multiplied by the width tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactMovingLogRadius (t : ℝ) : ℝ := t^(9/20:ℝ)

theorem crossoverCompactMovingLogRadius_pos {t : ℝ} (ht : 0<t) :
    0<crossoverCompactMovingLogRadius t := Real.rpow_pos_of_pos ht _

theorem tendsto_crossoverCompactMovingLogRadius_zero (t : ℕ→ℝ) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverCompactMovingLogRadius (t n)) atTop (𝓝 0) := by
  have h : Tendsto crossoverCompactMovingLogRadius (𝓝 0) (𝓝 (crossoverCompactMovingLogRadius 0)) :=
    (Real.continuous_rpow_const (show 0≤(9/20:ℝ) by norm_num)).continuousAt
  have hZero : crossoverCompactMovingLogRadius 0=0 := Real.zero_rpow (by norm_num : (9/20:ℝ)≠0)
  rw [hZero] at h
  exact h.comp ht₀

theorem tendsto_crossoverCompactMovingLogRadius_cube_zero
    (L : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {T : ℝ} (hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T)) :
    Tendsto (fun n ↦ (L n:ℝ)*(crossoverCompactMovingLogRadius (t n))^3) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n ↦ (t n)^(7/20:ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const (show 0≤(7/20:ℝ) by norm_num)).continuousAt.tendsto.comp ht₀
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (7/20:ℝ)≠0)] using h
  have hEq (n : ℕ) : (crossoverCompactMovingLogRadius (t n))^3=t n*(t n)^(7/20:ℝ) := by
    rw [crossoverCompactMovingLogRadius,← Real.rpow_natCast _ 3,← Real.rpow_mul (ht n).le,
      show (9/20:ℝ)*(↑(3:ℕ))=1+(7/20:ℝ) by norm_num,Real.rpow_add (ht n),Real.rpow_one]
  simpa only [hEq, mul_assoc, mul_zero] using hTime.mul hPow

theorem tendsto_crossoverCompactMovingLogRadius_fifth_zero
    (L : ℕ→ℕ) (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (hW : ∀ n,0≤W n)
    (ht₀ : Tendsto t atTop (𝓝 0)) {A B : ℝ} (hA : 0≤A)
    (hL : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A) (hWt : ∀ᶠ n in atTop,W n*t n≤B) :
    Tendsto (fun n ↦ (L n:ℝ)*W n*(crossoverCompactMovingLogRadius (t n))^5) atTop (𝓝 0) := by
  have hScale : Tendsto (fun n ↦ (A*B)*(t n)^(1/4:ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (show 0≤(1/4:ℝ) by norm_num)).continuousAt.tendsto.comp ht₀).const_mul
      (A*B)
    simpa only [Function.comp_apply,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0),mul_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW n)) (pow_nonneg (crossoverCompactMovingLogRadius_pos (ht n)).le _)) ?_
    hScale
  filter_upwards [hL,hWt] with n hn hm
  have he : (crossoverCompactMovingLogRadius (t n))^5=(t n)^2*(t n)^(1/4:ℝ) := by
    rw [crossoverCompactMovingLogRadius,← Real.rpow_natCast _ 5,← Real.rpow_mul (ht n).le,
      show (9/20:ℝ)*(↑(5:ℕ))=2+(1/4:ℝ) by norm_num,Real.rpow_add (ht n),
      show (2:ℝ)=↑(2:ℕ) by norm_num,Real.rpow_natCast]
  rw [he]
  calc
    _ = (((L n:ℝ)*t n)*(W n*t n))*(t n)^(1/4:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hn hm (mul_nonneg (hW n) (ht n).le) hA)
      (Real.rpow_nonneg (ht n).le _)

set_option maxHeartbeats 4800000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_maxLog
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T)) :
    let μ n := ginibreSpectralHeatBridge k (t n) (1+l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      Tendsto (fun n ↦ (μ n).real {x | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖})
        atTop (𝓝 0) := by
  intro μ
  obtain ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBd,hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ s hδ hs
  refine ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBd,?_⟩
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let f (n : ℕ) (u : G[k]) := ‖ζ u‖^40/(t n)^18
  have hNormMeas : Measurable (fun X : M[k] ↦ ‖X‖) :=
    (show Continuous (fun X : M[k] ↦ ‖X‖) from continuous_norm).measurable
  have hf (n : ℕ) : Measurable (f n) := ((hNormMeas.comp hζ).pow_const 40).div_const _
  have h₀ (n : ℕ) (u : G[k]) : 0≤f n u :=
    div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (ht n).le _)
  obtain ⟨C,hC,hForty⟩ := hMom 40 (by decide)
  have hLocal : ∀ᶠ n in atTop,Integrable (f n) (η n) ∧
      (∫ u,f n u ∂η n)≤C^40*(t n)^2 := by
    filter_upwards [ht₀.eventually_lt_const zero_lt_one] with n hn
    obtain ⟨_,hLp,hNorm⟩ := hForty (t n) (ht n) hn.le
    refine ⟨hLp.integrable_norm_pow'.div_const _,?_⟩
    change (∫ u,‖ζ u‖^40/(t n)^18 ∂η n)≤_
    rw [integral_div]
    apply (div_le_iff₀ (pow_pos (ht n) _)).mpr
    have hPow : (Real.sqrt (t n))^40=(t n)^20 := by
      rw [show (40:ℕ)=2*20 by decide,pow_mul,Real.sq_sqrt (ht n).le]
    have h := integral_norm_pow_le_of_eLpNorm_le_ofReal (η n) (by decide : 0<(40:ℕ))
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) hLp hNorm
    rw [mul_pow,hPow] at h
    exact h.trans_eq (by ring)
  obtain ⟨hInt,hMean⟩ := tendsto_integral_crossoverCompactBridge_sum_nonneg_zero k l t ht ht₀ hT hTime f hf h₀
    (pow_nonneg hC.le 40) hLocal
  let F n (x : Fin (1+l n+1)→G[k]) := ∑ i,f n (x i)
  have hF (n : ℕ) (x : Fin (1+l n+1)→G[k]) : 0≤F n x := Finset.sum_nonneg fun i _ ↦ h₀ n (x i)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hMean
  filter_upwards [hInt] with n hn
  have hsupp : {x : Fin (1+l n+1)→G[k] | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (x i)‖}⊆
      {x | 1≤F n x} := by
    rintro x ⟨i,hi⟩
    have he : (crossoverCompactMovingLogRadius (t n))^40=(t n)^18 := by
      rw [crossoverCompactMovingLogRadius,← Real.rpow_natCast _ 40,← Real.rpow_mul (ht n).le,
        show (9/20:ℝ)*↑(40:ℕ)=↑(18:ℕ) by norm_num,Real.rpow_natCast]
    have hPow := pow_le_pow_left₀ (crossoverCompactMovingLogRadius_pos (ht n)).le hi.le 40
    rw [he] at hPow
    have hOne : 1≤f n (x i) := (le_div_iff₀ (pow_pos (ht n) _)).mpr (by simpa only [one_mul] using hPow)
    exact hOne.trans (Finset.single_le_sum (fun j _ ↦ h₀ n (x j)) (Finset.mem_univ i))
  refine (measureReal_mono hsupp (measure_ne_top _ _)).trans ?_
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hF n)) hn (1:ℝ)
  simpa only [one_mul] using hM

end NHBandPoisson
