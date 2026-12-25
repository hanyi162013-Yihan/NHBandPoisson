module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Nonnegative independent coordinates with summable means give
an integrable sum. Its Laplace transform is the limit of the finite products. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

def nonnegativeSeriesSample (x : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, ENNReal.ofReal (x k)).toReal

theorem measurable_nonnegativeSeriesSample : Measurable nonnegativeSeriesSample := by
  have h : Measurable (fun x : ℕ → ℝ ↦ ∑' k : ℕ, ENNReal.ofReal (x k)) :=
    Measurable.tsum (fun k ↦ (measurable_pi_apply k).ennreal_ofReal)
  exact h.ennreal_toReal

def nonnegativeIndependentSumLaw (P : ℕ → ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.infinitePi (fun k ↦ (P k : Measure ℝ))).map nonnegativeSeriesSample,
    ⟨by rw [Measure.map_apply measurable_nonnegativeSeriesSample MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem ae_nonnegativeIndependentSumLaw_nonneg (P : ℕ → ProbabilityMeasure ℝ) :
    ∀ᵐ t ∂(nonnegativeIndependentSumLaw P : Measure ℝ), 0 ≤ t := by
  apply (ae_map_iff measurable_nonnegativeSeriesSample.aemeasurable measurableSet_Ici).mpr
  exact ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg

private theorem lintegral_nonnegativeProductSeries_eq
    (P : ℕ → ProbabilityMeasure ℝ)
    (h₀ : ∀ k, ∀ᵐ x ∂(P k : Measure ℝ), 0 ≤ x)
    (hI : ∀ k, Integrable id (P k : Measure ℝ)) :
    let μ := Measure.infinitePi (fun k ↦ (P k : Measure ℝ))
    (∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (x k) ∂μ) =
      ∑' k : ℕ, ENNReal.ofReal (∫ t, t ∂(P k : Measure ℝ)) := by
  intro μ
  rw [lintegral_tsum]
  · apply tsum_congr
    intro k
    have hMap : μ.map (fun x : ℕ → ℝ ↦ x k) = (P k : Measure ℝ) :=
      Measure.infinitePi_map_eval _ k
    have hk : Measurable (fun x : ℕ → ℝ ↦ x k) := measurable_pi_apply k
    have h := lintegral_map (μ:=μ) (f:=ENNReal.ofReal) ENNReal.measurable_ofReal hk
    change (∫⁻ t, ENNReal.ofReal t ∂μ.map (fun x : ℕ → ℝ ↦ x k)) =
      ∫⁻ x, ENNReal.ofReal (x k) ∂μ at h
    rw [← h,hMap]
    exact (ofReal_integral_eq_lintegral_ofReal (hI k) (h₀ k)).symm
  · exact fun k ↦ (measurable_pi_apply k).ennreal_ofReal.aemeasurable

theorem integrable_id_and_mean_nonnegativeIndependentSumLaw
    (P : ℕ → ProbabilityMeasure ℝ)
    (h₀ : ∀ k, ∀ᵐ x ∂(P k : Measure ℝ), 0 ≤ x)
    (hI : ∀ k, Integrable id (P k : Measure ℝ))
    (hS : Summable (fun k ↦ ∫ x, x ∂(P k : Measure ℝ))) :
    Integrable id (nonnegativeIndependentSumLaw P : Measure ℝ) ∧
      (∫ t, t ∂(nonnegativeIndependentSumLaw P : Measure ℝ)) =
        ∑' k : ℕ, ∫ x, x ∂(P k : Measure ℝ) := by
  let μ := Measure.infinitePi (fun k ↦ (P k : Measure ℝ))
  let F (f : ℕ → ℝ) := ∑' k : ℕ, ENNReal.ofReal (f k)
  have hF : Measurable F := Measurable.tsum fun k ↦ (measurable_pi_apply k).ennreal_ofReal
  have hEq : (∫⁻ f, F f ∂μ) = ∑' k : ℕ, ENNReal.ofReal (∫ x, x ∂(P k : Measure ℝ)) :=
    lintegral_nonnegativeProductSeries_eq P h₀ hI
  have hFin : (∫⁻ f, F f ∂μ) ≠ ∞ := hEq ▸ hS.tsum_ofReal_ne_top
  have hJ : Integrable nonnegativeSeriesSample μ :=
    integrable_toReal_of_lintegral_ne_top hF.aemeasurable hFin
  refine ⟨?_,?_⟩
  · change Integrable id (μ.map nonnegativeSeriesSample)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable measurable_nonnegativeSeriesSample.aemeasurable]
    exact hJ
  · have hh := integral_map (μ:=μ) measurable_nonnegativeSeriesSample.aemeasurable
        (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    change (∫ t, t ∂(nonnegativeIndependentSumLaw P : Measure ℝ)) = ∫ f, (F f).toReal ∂μ at hh
    rw [hh,integral_toReal hF.aemeasurable (ae_lt_top hF hFin),hEq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg_of_ae (h₀ k)) hS]
    exact ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ integral_nonneg_of_ae (h₀ k))

set_option maxHeartbeats 3500000 in
theorem tendsto_nonnegativeIndependentSumLaw_laplace_product
    (P : ℕ → ProbabilityMeasure ℝ)
    (h₀ : ∀ k, ∀ᵐ x ∂(P k : Measure ℝ), 0 ≤ x)
    (hI : ∀ k, Integrable id (P k : Measure ℝ))
    (hS : Summable (fun k ↦ ∫ x, x ∂(P k : Measure ℝ)))
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, ∫ t, Real.exp (-u*t) ∂(P k : Measure ℝ))
      atTop (𝓝 (∫ t, Real.exp (-u*t) ∂(nonnegativeIndependentSumLaw P : Measure ℝ))) := by
  let μ := Measure.infinitePi (fun k ↦ (P k : Measure ℝ))
  let F (f : ℕ → ℝ) := ∑' k : ℕ, ENNReal.ofReal (f k)
  let S (n : ℕ) (f : ℕ → ℝ) := ∑ k ∈ Finset.range n, f k
  let E (t : ℝ) := Real.exp (-u*t)
  have hE : Continuous E := Real.continuous_exp.comp (continuous_id.const_mul _)
  have hF : Measurable F := Measurable.tsum fun k ↦ (measurable_pi_apply k).ennreal_ofReal
  have hFin : (∫⁻ f, F f ∂μ) ≠ ∞ :=
    (lintegral_nonnegativeProductSeries_eq P h₀ hI).symm ▸ hS.tsum_ofReal_ne_top
  have hX (k : ℕ) : Measurable (fun f : ℕ → ℝ ↦ f k) := measurable_pi_apply k
  have hM (k : ℕ) : MeasurePreserving (fun f : ℕ → ℝ ↦ f k) μ (P k : Measure ℝ) :=
    ⟨hX k,Measure.infinitePi_map_eval _ k⟩
  have hPos : ∀ᵐ f ∂μ, ∀ k : ℕ, 0 ≤ f k :=
    ae_all_iff.mpr fun k ↦ (hM k).quasiMeasurePreserving.ae (h₀ k)
  have hTS : ∀ᵐ f ∂μ, Tendsto (fun n ↦ S n f) atTop (𝓝 (F f).toReal) := by
    filter_upwards [hPos,ae_lt_top hF hFin] with f hf hFf
    have h := (ENNReal.tendsto_toReal hFf.ne).comp
      ((ENNReal.summable.hasSum (f:=fun k : ℕ ↦ ENNReal.ofReal (f k))).tendsto_sum_nat)
    refine h.congr fun n ↦ ?_
    change (∑ k ∈ Finset.range n, ENNReal.ofReal (f k)).toReal = S n f
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf k),ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun k _ ↦ hf k
  have hProd (n : ℕ) : (∫ f, E (S n f) ∂μ) =
      ∏ k ∈ Finset.range n, ∫ t, E t ∂(P k : Measure ℝ) := by
    have hInd : iIndepFun (fun (k : ℕ) (f : ℕ → ℝ) ↦ f k) μ :=
      iIndepFun_infinitePi (X:=fun _ ↦ id) (fun _ ↦ measurable_id)
    have h := (hInd.restrict (Finset.range n)).integral_fun_prod_comp (f:=fun _ ↦ E)
      (fun k ↦ (hX k.val).aemeasurable) (fun _ ↦ hE.measurable.aestronglyMeasurable)
    have hL (f : ℕ → ℝ) : E (S n f) = ∏ k : (Finset.range n : Finset ℕ), E (f k.val) := by
      calc
        _ = ∏ k ∈ Finset.range n, E (f k) := by
          unfold E S
          rw [Finset.mul_sum,Real.exp_sum]
        _ = _ := ((Finset.range n).prod_coe_sort (fun k ↦ E (f k))).symm
    have hR (k : ℕ) : (∫ f, E (f k) ∂μ) = ∫ t, E t ∂(P k : Measure ℝ) := by
      rw [← integral_map (hX k).aemeasurable hE.measurable.aestronglyMeasurable,(hM k).map_eq]
    rw [show (fun f ↦ E (S n f)) = (fun f ↦ ∏ k : (Finset.range n : Finset ℕ), E (f k.val)) from funext hL]
    change (∫ f, ∏ k : (Finset.range n : Finset ℕ), E (f k.val) ∂μ) =
      ∏ k : (Finset.range n : Finset ℕ), ∫ f, E (f k.val) ∂μ at h
    rw [h]
    simp_rw [hR]
    exact (Finset.range n).prod_coe_sort (fun k ↦ ∫ t, E t ∂(P k : Measure ℝ))
  change Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, ∫ t, E t ∂(P k : Measure ℝ))
    atTop (𝓝 (∫ t, E t ∂(nonnegativeIndependentSumLaw P : Measure ℝ)))
  simp_rw [← hProd]
  have hMap := integral_map (μ:=μ) measurable_nonnegativeSeriesSample.aemeasurable hE.measurable.aestronglyMeasurable
  change (∫ t, E t ∂(nonnegativeIndependentSumLaw P : Measure ℝ)) = ∫ f, E ((F f).toReal) ∂μ at hMap
  rw [hMap]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ)) ?_ (integrable_const _) ?_ ?_
  · exact fun n ↦ (hE.measurable.comp (Finset.measurable_fun_sum _ fun k _ ↦ hX k)).aestronglyMeasurable
  · intro n
    filter_upwards [hPos] with f hf
    exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le <|
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
        (Finset.sum_nonneg fun k _ ↦ hf k))
  · exact hTS.mono fun f hf ↦ (hE.tendsto _).comp hf

end NHBandPoisson
