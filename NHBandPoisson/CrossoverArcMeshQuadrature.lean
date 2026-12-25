module

public import NHBandPoisson.CrossoverArcStepKernelAE
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Left-endpoint quadrature converges in integrated norm for bounded
functions continuous almost everywhere on the interval. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def crossoverArcMeshTime (n j : ℕ) : ℝ := (j:ℝ)/(n+1)

theorem crossoverArcMeshTime_zero (n : ℕ) : crossoverArcMeshTime n 0=0 := by
  simp [crossoverArcMeshTime]

theorem crossoverArcMeshTime_end (n : ℕ) : crossoverArcMeshTime n (n+1)=1 := by
  change ((n+1:ℕ):ℝ)/(n+1)=1
  rw [Nat.cast_succ,div_self (by positivity)]

theorem monotone_crossoverArcMeshTime (n : ℕ) : Monotone (crossoverArcMeshTime n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem crossoverArcMeshTime_mem (n : ℕ) {j : ℕ} (hj : j≤n+1) :
    crossoverArcMeshTime n j∈Icc (0:ℝ) 1 := by
  rw [← crossoverArcMeshTime_zero n,← crossoverArcMeshTime_end n]
  exact ⟨monotone_crossoverArcMeshTime n (Nat.zero_le j),monotone_crossoverArcMeshTime n hj⟩

theorem crossoverArcMeshTime_sub (n j : ℕ) :
    crossoverArcMeshTime n (j+1)-crossoverArcMeshTime n j=1/(n+1) := by
  unfold crossoverArcMeshTime
  rw [Nat.cast_succ,← sub_div]
  congr 1
  ring

theorem crossoverCausalNode_eq_meshTime_of_mem {n j : ℕ} {t : ℝ}
    (ht : t∈Ico (crossoverArcMeshTime n j) (crossoverArcMeshTime n (j+1))) :
    crossoverCausalNode n t=crossoverArcMeshTime n j := by
  have hN : 0<(n+1:ℝ) := by positivity
  have ht₀ : 0≤t := (div_nonneg (Nat.cast_nonneg j) hN.le).trans ht.1
  have h₁ : ((j:ℝ)/(n+1))≤t := ht.1
  have h₂ : t<((j:ℝ)+1)/(n+1) := by
    simpa only [crossoverArcMeshTime,Nat.cast_succ] using ht.2
  have hCell : crossoverCausalCell n t=j := by
    apply (Nat.floor_eq_iff (mul_nonneg hN.le ht₀)).mpr
    exact ⟨by simpa only [mul_comm t] using (div_le_iff₀ hN).mp h₁,
      by simpa only [mul_comm t] using (lt_div_iff₀ hN).mp h₂⟩
  unfold crossoverCausalNode crossoverArcMeshTime
  rw [hCell]

theorem intervalIntegrable_crossoverArcMeshSampleError
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : ℝ→E) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤B) (n : ℕ) :
    IntervalIntegrable (fun x ↦ ‖f (crossoverCausalNode n x)-f x‖) volume 0 1 := by
  have hm : Measurable (fun x ↦ ‖f (crossoverCausalNode n x)-f x‖) :=
    ((hf.comp (measurable_crossoverCausalNode n)).sub hf).norm
  apply (continuous_const (y:=2*B)).intervalIntegrable (μ:=volume) 0 1 |>.mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
  have hx' : x∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
  rw [Real.norm_of_nonneg (norm_nonneg _),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hB _ (crossoverCausalNode_bounds n hx').1) (hB x hx'))

theorem tendsto_integral_crossoverArcMeshSampleError
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : ℝ→E) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤B)
    (hCont : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc 0 1), ContinuousAt f x) :
    Tendsto (fun n ↦ ∫ x in (0:ℝ)..1, ‖f (crossoverCausalNode n x)-f x‖) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let G (n : ℕ) (x : ℝ) := ‖f (crossoverCausalNode n x)-f x‖
  have hI (n : ℕ) : Integrable (G n) μ :=
    (intervalIntegrable_crossoverArcMeshSampleError f hf hB n).1
  have hConst : Integrable (fun _ : ℝ ↦ 2*B) μ :=
    (continuous_const (y:=2*B)).intervalIntegrable (μ:=volume) 0 1 |>.1
  have hB' (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖≤2*B := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
    have hx' : x∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self hx
    rw [Real.norm_of_nonneg (norm_nonneg _),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB _ (crossoverCausalNode_bounds n hx').1) (hB x hx'))
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 0) := by
    filter_upwards [hCont,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx hIoc
    have hT := hx.tendsto.comp (tendsto_crossoverCausalNode (Ioc_subset_Icc_self hIoc))
    have hT₀ : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 (f x)) := tendsto_const_nhds
    simpa only [G,Function.comp_def,sub_self,norm_zero] using (hT.sub hT₀).norm
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ 2*B)
    (fun n ↦ (hI n).aestronglyMeasurable) hConst hB' hL
  simpa only [G,integral_zero,intervalIntegral.integral_of_le (show (0:ℝ)≤1 from zero_le_one)] using h

theorem crossoverArcMeshSampleError_sum_eq_integral
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : ℝ→E) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤B) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ∫ x in crossoverArcMeshTime n j..crossoverArcMeshTime n (j+1),
      ‖f (crossoverArcMeshTime n j)-f x‖) =
      ∫ x in (0:ℝ)..1, ‖f (crossoverCausalNode n x)-f x‖ := by
  let a := crossoverArcMeshTime n
  let G (x : ℝ) := ‖f (crossoverCausalNode n x)-f x‖
  have hI : IntervalIntegrable G volume 0 1 := intervalIntegrable_crossoverArcMeshSampleError f hf hB n
  have hG (j : ℕ) (hj : j<n+1) : IntervalIntegrable G volume (a j) (a (j+1)) := by
    apply hI.mono_set
    rw [uIcc_of_le zero_le_one,uIcc_of_le (monotone_crossoverArcMeshTime n (Nat.le_succ j))]
    exact Icc_subset_Icc (crossoverArcMeshTime_mem n hj.le).1 (crossoverArcMeshTime_mem n hj).2
  change (∑ j ∈ Finset.range (n+1), ∫ x in a j..a (j+1),‖f (a j)-f x‖)=∫ x in (0:ℝ)..1,G x
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∫ x in a j..a (j+1),G x := by
      apply Finset.sum_congr rfl
      intro j _
      apply intervalIntegral.integral_congr_Ioo_of_le (monotone_crossoverArcMeshTime n (Nat.le_succ j))
      intro x hx
      have hNode := crossoverCausalNode_eq_meshTime_of_mem (n:=n) (j:=j) ⟨hx.1.le,hx.2⟩
      change ‖f (a j)-f x‖=‖f (crossoverCausalNode n x)-f x‖
      rw [hNode]
    _ = _ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=n+1) hG
      change _ = ∫ x in crossoverArcMeshTime n 0..crossoverArcMeshTime n (n+1), G x at h
      rwa [crossoverArcMeshTime_zero,crossoverArcMeshTime_end] at h

end NHBandPoisson
