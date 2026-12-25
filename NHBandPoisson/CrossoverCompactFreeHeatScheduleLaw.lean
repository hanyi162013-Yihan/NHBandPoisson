module

public import NHBandPoisson.CrossoverCompactHeatBlockProducts
public import NHBandPoisson.CrossoverCompactFreeHeatEndpointLaw
public import NHBandPoisson.GinibreFiniteProductDensity

/-! Independent heat laws at a finite schedule of durations converge
in total variation when each zero limiting duration is eventually zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 15000000 in
theorem tendsto_tvDist_crossoverCompactFreeHeatSchedule (k : ℕ) {r : ℕ}
    (s : ℕ→Fin r→ℝ) (s₀ : Fin r→ℝ) (hs₀ : ∀ i,0≤s₀ i)
    (hs : ∀ i,Tendsto (fun n ↦ s n i) atTop (𝓝 (s₀ i)))
    (hZero : ∀ i,s₀ i=0 → ∀ᶠ n in atTop,s n i=0) :
    let μ n := Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (s n i):Measure (G[k])))
    let μ₀ := Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (s₀ i):Measure (G[k])))
    Tendsto (fun n ↦ tvDist (μ n) μ₀) atTop (𝓝 0) := by
  intro μ μ₀
  classical
  let a n i := if 0<s n i then s n i else s₀ i
  let base i : Measure (G[k]) := if s₀ i=0 then Measure.dirac 1 else H[k]
  let f (v : Fin r→ℝ) (i : Fin r) (u : G[k]) : ℝ≥0∞ :=
    if s₀ i=0 then 1 else ginibreSpectralHeatKernel k (v i) u
  let p v (x : Fin r→G[k]) := ∏ i,f v i (x i)
  let M := Measure.pi base
  have hBase (i : Fin r) : IsProbabilityMeasure (base i) := by
    by_cases h : s₀ i=0
    · rw [show base i=Measure.dirac 1 from ite_eq_left h]
      infer_instance
    · rw [show base i=H[k] from ite_eq_right h]
      infer_instance
  let : ∀ i,IsProbabilityMeasure (base i) := hBase
  have hf (v : Fin r→ℝ) (i : Fin r) : Measurable (f v i) := by
    by_cases h : s₀ i=0
    · simpa only [f,ite_eq_left h] using (measurable_const (a:=(1:ℝ≥0∞)))
    · simpa only [f,ite_eq_right h] using measurable_ginibreSpectralHeatKernel k (v i)
  have hp (v : Fin r→ℝ) : Measurable (p v) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hf v i).comp (measurable_pi_apply i)
  have hA (i : Fin r) (hi : s₀ i≠0) : ∀ n,0<a n i :=
    fun n ↦ by
      by_cases hn : 0<s n i
      · simpa only [a,ite_eq_left hn] using hn
      · simpa only [a,ite_eq_right hn] using (lt_of_le_of_ne (hs₀ i) hi.symm)
  have hMap (v : Fin r→ℝ) (hv : ∀ i,s₀ i≠0 → 0<v i) (i : Fin r) :
      (base i).withDensity (f v i) =
        (crossoverCompactHeatLaw k (if s₀ i=0 then 0 else v i):Measure (G[k])) := by
    by_cases h : s₀ i=0
    · simp only [base,f,ite_eq_left h,coe_crossoverCompactHeatLaw_zero]
      exact withDensity_one
    · simp only [base,f,ite_eq_right h,coe_crossoverCompactHeatLaw_of_pos k (hv i h)]
  have hMu (v : Fin r→ℝ) (hv : ∀ i,s₀ i≠0 → 0<v i) :
      M.withDensity (p v) =
        Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (if s₀ i=0 then 0 else v i):Measure (G[k]))) := by
    let hP (i : Fin r) : IsProbabilityMeasure ((base i).withDensity (f v i)) := by
      rw [hMap v hv i]
      infer_instance
    let : ∀ i,SigmaFinite ((base i).withDensity (f v i)) := fun i ↦ by
      let := hP i
      infer_instance
    rw [← pi_withDensity_eq_withDensity_fin base (f v) (hf v)]
    exact congrArg Measure.pi (funext (hMap v hv))
  have hMass (v : Fin r→ℝ) (hv : ∀ i,s₀ i≠0 → 0<v i) : (∫⁻ x,p v x ∂M)=1 := by
    have hM := congrArg (fun μ : Measure (Fin r→G[k]) ↦ μ Set.univ) (hMu v hv)
    rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at hM
  have h₀ (i : Fin r) (hi : s₀ i≠0) : 0<s₀ i := lt_of_le_of_ne (hs₀ i) hi.symm
  have hPoint (i : Fin r) (u : G[k]) :
      Tendsto (fun n ↦ f (a n) i u) atTop (𝓝 (f s₀ i u)) := by
    by_cases hi : s₀ i=0
    · simp only [f,ite_eq_left hi,tendsto_const_nhds]
    · have hTa : Tendsto (fun n ↦ a n i) atTop (𝓝 (s₀ i)) := by
        refine (hs i).congr' ?_
        filter_upwards [(hs i).eventually (Ioi_mem_nhds (h₀ i hi))] with n hn
        exact (ite_eq_left hn).symm
      simpa only [f,ite_eq_right hi] using tendsto_ginibreSpectralHeatKernel_of_time k u (h₀ i hi) hTa
  have hTV := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one M (fun n ↦ p (a n)) (p s₀)
    (fun n ↦ hp _) (hp _) (fun n ↦ hMass _ (fun i hi ↦ hA i hi n)) (hMass _ h₀)
    (ae_of_all _ fun x ↦ ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
      (fun i _ ↦ hPoint i (x i)) (fun i _ ↦ by
        by_cases hi : s₀ i=0
        · simp only [f,ite_eq_left hi]
          exact ENNReal.one_ne_top
        · simp only [f,ite_eq_right hi]
          exact ginibreSpectralHeatKernel_ne_top k _ _))
  refine hTV.congr' ?_
  have hAll : ∀ᶠ n in atTop,∀ i,if s₀ i=0 then s n i=0 else 0<s n i := by
    rw [eventually_all]
    intro i
    by_cases hi : s₀ i=0
    · simpa only [ite_eq_left hi] using hZero i hi
    · simpa only [ite_eq_right hi] using (hs i).eventually (Ioi_mem_nhds (h₀ i hi))
  filter_upwards [hAll] with n hn
  rw [hMu _ (fun i hi ↦ hA i hi n),hMu _ h₀]
  have hEq (i : Fin r) : (if s₀ i=0 then 0 else a n i)=s n i := by
    by_cases hi : s₀ i=0
    · simpa only [ite_eq_left hi] using (show s n i=0 by simpa only [ite_eq_left hi] using hn i).symm
    · have hp := show 0<s n i by simpa only [ite_eq_right hi] using hn i
      simp only [a,ite_eq_right hi,ite_eq_left hp]
  have he₀ (i : Fin r) : (if s₀ i=0 then 0 else s₀ i)=s₀ i := by
    split <;> simp_all
  simp only [hEq,he₀,μ,μ₀]

end NHBandPoisson
