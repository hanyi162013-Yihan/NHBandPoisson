module

public import NHBandPoisson.CrossoverCompactHeatDensityFirstOrder
public import NHBandPoisson.CrossoverCompactHeatChartTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence applies to the first-order difference of
the compact heat density on the entire standardized coordinate space. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactHeatChartFirstOrder (t r : ℝ) (x : V) : ℝ :=
  (crossoverCompactHeatGaussianChart t r x-1)/t

theorem measurable_crossoverCompactHeatChartFirstOrder (t r : ℝ) :
    Measurable (crossoverCompactHeatChartFirstOrder (k:=k) t r) :=
  ((measurable_crossoverCompactHeatGaussianChart t r).sub_const _).div_const _

theorem tendsto_crossoverCompactHeatChartFirstOrder (x : V) (t : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) {r : ℝ} (hr : 0<r) :
    Tendsto (fun n ↦ crossoverCompactHeatChartFirstOrder (t n) r x) atTop
      (𝓝 (crossoverCompactHeatTimeCoefficient k+crossoverCompactStandardHeatQuadratic k x+
        crossoverCompactStandardHaarQuadratic k x)) := by
  obtain ⟨T,r₀,C,hT,hr₀,hC,hBound⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  let E := ∑ p,x p^2
  let H n := Real.log (crossoverCompactHeatGaussianDensity (t n) x)
  let F n := crossoverCompactHeatChartFirstOrder (t n) r x
  let B := C*(1+E)
  have hB : 0<B := mul_pos hC (by dsimp only [E]; positivity)
  have hBnd : Tendsto (fun n ↦ B*t n) atTop (𝓝 0) := by simpa only [mul_zero] using ht₀.const_mul B
  have hS : Tendsto (fun n ↦ t n*E) atTop (𝓝 0) := by simpa only [zero_mul] using ht₀.mul_const E
  have hDiff : Tendsto (fun n ↦ F n-H n/t n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n ↦ B^2*t n) atTop (𝓝 0) from by
      simpa only [mul_zero] using ht₀.const_mul (B^2))
    filter_upwards [ht₀.eventually_le_const hT,hS.eventually_lt_const hr,hS.eventually_lt_const hr₀,
      hBnd.eventually_le_const zero_lt_one] with n hn hnr hn₀ hn₁
    obtain ⟨hp,h⟩ := hBound (t n) (ht n) hn x hn₀
    have hLog : |H n|≤B*t n := h.trans_eq (by unfold B E; ring)
    have hFirst : F n=(Real.exp (H n)-1)/t n := by
      dsimp only [F,crossoverCompactHeatChartFirstOrder,crossoverCompactHeatGaussianChart]
      rw [ite_eq_left hnr]
      rw [show Real.exp (H n)=crossoverCompactHeatGaussianDensity (t n) x from Real.exp_log hp]
    rw [hFirst,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (ht n)]
    apply (div_le_iff₀ (ht n)).mpr
    refine (Real.abs_exp_sub_one_sub_id_le (hLog.trans hn₁)).trans ?_
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hLog 2
    rw [sq_abs,mul_pow] at hSq
    exact hSq.trans_eq (by ring)
  have hLimit := tendsto_crossoverCompactHeatGaussianDensity_log_div x t ht ht₀
  have hSum := hDiff.add hLimit
  simp only [zero_add] at hSum
  refine hSum.congr fun n ↦ ?_
  change (F n-H n/t n)+H n/t n=F n
  ring

theorem exists_ae_bound_crossoverCompactHeatChartFirstOrder (k₀ : ℕ) :
    ∃ T r₀ C : ℝ,0<T ∧ 0<r₀ ∧ 0<C ∧ ∀ {t r : ℝ},0<t → t≤T → 0<r → r≤r₀ →
      ∀ x : Fin k₀×Fin k₀→ℝ,‖crossoverCompactHeatChartFirstOrder t r x‖≤(2*C+r⁻¹)*(1+∑ p,x p^2) := by
  obtain ⟨T,R,C,hT,hR,hC,hLog⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k₀
  let s := (4*C)⁻¹
  have hs : 0<s := by unfold s; positivity
  refine ⟨min T s,min R s,C,lt_min hT hs,lt_min hR hs,hC,?_⟩
  intro t r ht ht' hr hr' x
  let E := ∑ p,x p^2
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₁ : 0≤1+E := by linarith
  by_cases h : t*E<r
  · obtain ⟨hp,hL⟩ := hLog t ht (ht'.trans (min_le_left _ _)) x (h.trans_le (hr'.trans (min_le_left _ _)))
    let L := Real.log (crossoverCompactHeatGaussianDensity t x)
    have hsC : C*s=1/4 := by dsimp only [s]; field_simp
    have hSmall : |L|≤1 := by
      have hb : C*(t+t*E)≤C*(s+s) := mul_le_mul_of_nonneg_left
        (add_le_add (ht'.trans (min_le_right _ _)) (h.le.trans (hr'.trans (min_le_right _ _)))) hC.le
      have hc : C*(s+s)=1/2 := by linarith only [hsC]
      exact hL.trans (by nlinarith only [hb,hc])
    have hC' : crossoverCompactHeatChartFirstOrder t r x=(Real.exp L-1)/t := by
      dsimp only [crossoverCompactHeatChartFirstOrder,crossoverCompactHeatGaussianChart]
      rw [ite_eq_left h,show Real.exp L=crossoverCompactHeatGaussianDensity t x from Real.exp_log hp]
    rw [hC',Real.norm_eq_abs,abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    have hUp := (Real.abs_exp_sub_one_le hSmall).trans (mul_le_mul_of_nonneg_left hL zero_le_two)
    exact hUp.trans (by nlinarith only [mul_nonneg (inv_nonneg.mpr hr.le) (mul_nonneg h₁ ht.le)])
  · dsimp only [crossoverCompactHeatChartFirstOrder,crossoverCompactHeatGaussianChart]
    rw [ite_eq_right h,Real.norm_eq_abs,zero_sub,neg_div,abs_neg,abs_div,abs_one,abs_of_pos ht,one_div]
    have h' : t⁻¹≤r⁻¹*E := by
      rw [← one_div t]
      apply (div_le_iff₀ ht).mpr
      have hUp : r⁻¹*r≤r⁻¹*(t*E) := mul_le_mul_of_nonneg_left (le_of_not_gt h) (inv_nonneg.mpr hr.le)
      rw [inv_mul_cancel₀ hr.ne'] at hUp
      exact hUp.trans_eq (by ring)
    exact h'.trans (by nlinarith only [inv_nonneg.mpr hr.le,mul_nonneg (show 0≤2*C by positivity) h₁])

end NHBandPoisson
