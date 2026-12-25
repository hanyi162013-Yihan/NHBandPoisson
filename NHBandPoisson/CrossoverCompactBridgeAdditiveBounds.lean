module

public import NHBandPoisson.CrossoverCompactBridgeStepDomination

/-! Bounds for additive nonnegative errors under the compact heat
bridge, using domination of each one-step marginal. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_integrable_and_integral_crossoverCompactBridge_sum_nonneg_le
    (k : ℕ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ l : ℕ,a≤(l+2:ℝ)*t → (l+2:ℝ)*t≤b →
      ∀ f : G[k]→ℝ,Measurable f → (∀ u,0≤f u) →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let μ := ginibreSpectralHeatBridge k t (1+l)
      let F (x : Fin (1+l+1)→G[k]) := ∑ i,f (x i)
      Integrable f η → Integrable F μ ∧ (∫ x,F x ∂μ)≤D*(l+2:ℝ)*(∫ u,f u ∂η) := by
  obtain ⟨D,hD,hStep⟩ := exists_crossoverCompactBridge_step_le k ha hab
  refine ⟨D,hD,?_⟩
  intro t ht l hl hu f hf h₀ η μ F hI
  have hIs : Integrable f (ENNReal.ofReal D • η) := hI.smul_measure ENNReal.ofReal_ne_top
  have hI' (i : Fin (1+l+1)) : Integrable (fun x : Fin (1+l+1)→G[k] ↦ f (x i)) μ := by
    have hEval : MeasurePreserving (Function.eval i) μ (μ.map (Function.eval i)) :=
      ⟨measurable_pi_apply i,rfl⟩
    exact hEval.integrable_comp_of_integrable (hIs.mono_measure (hStep ht l hl hu i))
  have hM (i : Fin (1+l+1)) : (∫ x : Fin (1+l+1)→G[k],f (x i) ∂μ)≤D*(∫ u,f u ∂η) := by
    let μi := μ.map (Function.eval i)
    have hEq : (∫ u,f u ∂μi)=∫ x : Fin (1+l+1)→G[k],f (x i) ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
    rw [← hEq]
    refine (integral_mono_measure (hStep ht l hl hu i) (ae_of_all _ h₀) hIs).trans_eq ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal hD.le,smul_eq_mul]
  refine ⟨?_,?_⟩
  · simpa only [F,Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hI' i
  · unfold F
    rw [integral_finsetSum _ fun i _ ↦ hI' i]
    calc
      _ ≤ ∑ _i : Fin (1+l+1),D*(∫ u,f u ∂η) := Finset.sum_le_sum fun i _ ↦ hM i
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring

theorem tendsto_integral_crossoverCompactBridge_sum_nonneg_zero
    (k : ℕ) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {T : ℝ} (hT : 0<T) (hTime : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T))
    (f : ℕ→G[k]→ℝ) (hf : ∀ n,Measurable (f n)) (h₀ : ∀ n u,0≤f n u)
    {A : ℝ} (hA : 0≤A) :
    let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
    let μ n := ginibreSpectralHeatBridge k (t n) (1+l n)
    let F n (x : Fin (1+l n+1)→G[k]) := ∑ i,f n (x i)
    (∀ᶠ n in atTop,Integrable (f n) (η n) ∧ (∫ u,f n u ∂η n)≤A*(t n)^2) →
    (∀ᶠ n in atTop,Integrable (F n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,F n x ∂μ n) atTop (𝓝 0) := by
  intro η μ F h
  have hMax : T<2*T := by linarith only [hT]
  obtain ⟨D,hD,hB⟩ := exists_integrable_and_integral_crossoverCompactBridge_sum_nonneg_le k
    (half_pos hT) ((half_lt_self hT).le.trans hMax.le)
  have hS : ∀ᶠ n in atTop,Integrable (F n) (μ n) ∧ (∫ x,F n x ∂μ n)≤D*A*(2*T)*t n := by
    filter_upwards [h,hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime.eventually_lt_const hMax]
      with n hn hL hU
    obtain ⟨hI,hM⟩ := hB (ht n) (l n) hL.le hU.le (f n) (hf n) (h₀ n) hn.1
    refine ⟨hI,hM.trans ?_⟩
    calc
      _ ≤ D*(l n+2:ℝ)*(A*(t n)^2) := mul_le_mul_of_nonneg_left hn.2 (by positivity)
      _ = (D*A*t n)*((l n+2:ℝ)*t n) := by ring
      _ ≤ (D*A*t n)*(2*T) := mul_le_mul_of_nonneg_left hU.le (mul_nonneg (mul_nonneg hD.le hA) (ht n).le)
      _ = _ := by ring
  refine ⟨hS.mono fun _ hn ↦ hn.1,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ ?_)
    (hS.mono fun _ hn ↦ hn.2) ?_
  · exact Finset.sum_nonneg fun i _ ↦ h₀ n (x i)
  · simpa only [mul_zero] using ht₀.const_mul (D*A*(2*T))

end NHBandPoisson
