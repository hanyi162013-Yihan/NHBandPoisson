module

public import NHBandPoisson.CrossoverCausalStepKernel
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The causal grid preserves limits of bounded kernels with jumps on
Lebesgue-null sets. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measurable_crossoverCausalCell (n : ℕ) : Measurable (crossoverCausalCell n) :=
  (measurable_const.mul measurable_id).nat_floor

theorem measurable_crossoverCausalNode (n : ℕ) : Measurable (crossoverCausalNode n) :=
  (measurable_of_countable (fun j : ℕ ↦ (j:ℝ)/(n+1))).comp (measurable_crossoverCausalCell n)

theorem tendsto_crossoverCausalNode {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ crossoverCausalNode n x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (crossoverCausalNode_bounds n hx).2
  rw [dist_comm,Real.dist_eq,abs_of_nonneg h.1]
  exact h.2.le

theorem crossoverCausalCell_lt_iff_node_lt (n : ℕ) (x y : ℝ) :
    crossoverCausalCell n x<crossoverCausalCell n y ↔
      crossoverCausalNode n x<crossoverCausalNode n y := by
  unfold crossoverCausalNode
  rw [div_lt_div_iff_of_pos_right (by positivity : 0<(n+1:ℝ))]
  norm_cast

theorem measurable_crossoverCausalStepKernel {E : Type*} [Zero E] [MeasurableSpace E]
    (n : ℕ) (f : ℝ×ℝ→E) (hf : Measurable f) : Measurable (crossoverCausalStepKernel n f) := by
  unfold crossoverCausalStepKernel
  exact Measurable.ite
    (measurableSet_lt ((measurable_crossoverCausalCell n).comp measurable_snd)
      ((measurable_crossoverCausalCell n).comp measurable_fst))
    (hf.comp (((measurable_crossoverCausalNode n).comp measurable_fst).prodMk
      ((measurable_crossoverCausalNode n).comp measurable_snd))) measurable_const

theorem tendsto_crossoverCausalStepKernel_pointwise {E : Type*} [TopologicalSpace E] [Zero E]
    (f : ℝ×ℝ→E) {p : ℝ×ℝ} (hp : p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (hf : ContinuousAt f p) :
    Tendsto (fun n ↦ crossoverCausalStepKernel n f p) atTop (𝓝 (if p.2<p.1 then f p else 0)) := by
  by_cases h : p.2<p.1
  · rw [ite_eq_left h]
    have hx := tendsto_crossoverCausalNode hp.1
    have hy := tendsto_crossoverCausalNode hp.2
    apply (hf.tendsto.comp (hx.prodMk_nhds hy)).congr'
    filter_upwards [hy.eventually_lt hx h] with n hn
    exact (ite_eq_left ((crossoverCausalCell_lt_iff_node_lt n p.2 p.1).mpr hn)).symm
  · rw [ite_eq_right h]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:E)) atTop (𝓝 0)).congr'
    exact .of_forall fun n ↦ by
      unfold crossoverCausalStepKernel
      have hc : crossoverCausalCell n p.1≤crossoverCausalCell n p.2 :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity))
      exact (ite_eq_right (not_lt.mpr hc)).symm

theorem tendsto_crossoverCausalStepKernel_squaredError_of_ae_continuous
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : ℝ×ℝ→E) (hf : Measurable f)
    (hCont : ∀ᵐ p ∂crossoverUnitSquareMeasure, ContinuousAt f p)
    {M : ℝ} (hM : 0≤M)
    (hB : ∀ p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, ‖f p‖≤M) :
    Tendsto (fun n ↦ ∫⁻ p, ENNReal.ofReal
      (‖(if p.2<p.1 then f p else 0)-crossoverCausalStepKernel n f p‖^2)
        ∂crossoverUnitSquareMeasure) atTop (𝓝 0) := by
  let A (p : ℝ×ℝ) := if p.2<p.1 then f p else 0
  let G (n : ℕ) (p : ℝ×ℝ) :=
    ENNReal.ofReal (‖A p-crossoverCausalStepKernel n f p‖^2)
  have hA : Measurable A := Measurable.ite
    (measurableSet_lt measurable_snd measurable_fst) hf measurable_const
  have hG (n : ℕ) : Measurable (G n) :=
    ENNReal.measurable_ofReal.comp ((hA.sub (measurable_crossoverCausalStepKernel n f hf)).norm.pow_const 2)
  have hUb (n : ℕ) : G n≤ᵐ[crossoverUnitSquareMeasure](fun _ ↦ ENNReal.ofReal ((2*M)^2)) := by
    filter_upwards [ae_crossoverUnitSquareMeasure] with p hp
    have hBoundA : ‖A p‖≤M := by
      by_cases hh : p.2<p.1 <;> simp only [A,hh,ite_true,ite_false,norm_zero]
      · exact hB p hp
      · exact hM
    have hBoundStep : ‖crossoverCausalStepKernel n f p‖≤M := by
      unfold crossoverCausalStepKernel
      split_ifs
      · exact hB _ ⟨(crossoverCausalNode_bounds n hp.1).1,(crossoverCausalNode_bounds n hp.2).1⟩
      · simpa only [norm_zero] using hM
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add hBoundA hBoundStep).trans_eq (by ring))
  have hFin : (∫⁻ _ : ℝ×ℝ, ENNReal.ofReal ((2*M)^2) ∂crossoverUnitSquareMeasure) ≠ ∞ := by
    rw [lintegral_const,crossoverUnitSquareMeasure_univ,mul_one]
    exact ENNReal.ofReal_ne_top
  have hLim : ∀ᵐ p ∂crossoverUnitSquareMeasure, Tendsto (fun n ↦ G n p) atTop (𝓝 0) := by
    filter_upwards [hCont,ae_crossoverUnitSquareMeasure] with p hcp hp
    have hStep : Tendsto (fun n ↦ crossoverCausalStepKernel n f p) atTop (𝓝 (A p)) :=
      tendsto_crossoverCausalStepKernel_pointwise f hp hcp
    have hConst : Tendsto (fun _ : ℕ ↦ A p) atTop (𝓝 (A p)) := tendsto_const_nhds
    have h := (hConst.sub hStep).norm.pow 2
    simpa only [G,Function.comp_def,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence _ hG hUb hFin hLim

end NHBandPoisson
