module

public import NHBandPoisson.FiniteProductMismatchCount
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A vanishing factor times the mismatch count tends to zero in
probability when the expected count is bounded. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_measure_finiteProductMismatchCount_scaled
    {X : Type*} [MeasurableSpace X] (μ : ℕ→Measure X)
    (hμ : ∀ n,IsProbabilityMeasure (μ n)) (A : ℕ→Set X)
    (hA : ∀ n,MeasurableSet (A n)) (L : ℕ→ℕ) {B : ℝ}
    (hBd : ∀ᶠ n in atTop,(L n:ℝ≥0∞)*μ n (A n)≤ENNReal.ofReal B)
    (s : ℕ→ℝ) (hs : ∀ n,0<s n) (hS : Tendsto s atTop (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (Measure.pi (fun _ : Fin (L n) ↦ μ n))
      {x | ε≤s n*(finiteProductMismatchCount (A n) x:ℝ)}) atTop (𝓝 0) := by
  have hLim : Tendsto (fun n ↦ ENNReal.ofReal (B*s n/ε)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hS.const_mul B).div_const ε)
    simpa only [Function.comp_def,mul_zero,zero_div,ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBd] with n hn
  let : IsProbabilityMeasure (μ n) := hμ n
  have hεs : 0<ε/s n := div_pos hε (hs n)
  have hSub : {x : Fin (L n)→X | ε≤s n*(finiteProductMismatchCount (A n) x:ℝ)}⊆
      {x | ENNReal.ofReal (ε/s n)≤(finiteProductMismatchCount (A n) x:ℝ≥0∞)} := by
    intro x hx
    change ε≤s n*(finiteProductMismatchCount (A n) x:ℝ) at hx
    have h : ε/s n≤(finiteProductMismatchCount (A n) x:ℝ) :=
      (div_le_iff₀ (hs n)).mpr (by rwa [mul_comm])
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_natCast _)
  have h := measure_finiteProductMismatchCount_ge_le (μ n) (hA n) (L n)
    (ENNReal.ofReal_pos.mpr hεs).ne' ENNReal.ofReal_ne_top
  refine (measure_mono hSub).trans (h.trans ((ENNReal.div_le_div_right hn _).trans_eq ?_))
  rw [← ENNReal.ofReal_div_of_pos hεs]
  congr 1
  field_simp [hε.ne',(hs n).ne']

end NHBandPoisson
