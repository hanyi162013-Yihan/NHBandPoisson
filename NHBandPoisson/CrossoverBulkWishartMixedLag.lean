module

public import NHBandPoisson.CrossoverBulkWishartEntryMoments
public import NHBandPoisson.SquareMomentComparison
public import Mathlib.Probability.Independence.Integration

/-! Independence of the Wishart sites makes the mixed radial trace
terms small even for correlated scores on the other factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {I Ω Ω' : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']

private theorem integral_sq_sum_mul_independent_reference
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : I→Ω→ℝ) (Y : I→Ω'→ℝ) (hX : ∀ i,MemLp (X i) 2 μ)
    (hY : ∀ i,MemLp (Y i) 2 ν)
    (hCov : ∀ i j,i≠j → (∫ x,X i x*X j x ∂μ)=0)
    {b : ℝ} (hb : ∀ i,(∫ x,(X i x)^2 ∂μ)≤b) :
    let Z (z : Ω×Ω') := ∑ i,X i z.1*Y i z.2
    Integrable (fun z ↦ Z z^2) (μ.prod ν) ∧
      (∫ z,Z z^2 ∂μ.prod ν)≤b*∑ i,∫ y,(Y i y)^2 ∂ν := by
  intro Z
  classical
  let A (i j : I) := ∫ x,X i x*X j x ∂μ
  let B (i j : I) := ∫ y,Y i y*Y j y ∂ν
  let f (i j : I) (z : Ω×Ω') := (X i z.1*X j z.1)*(Y i z.2*Y j z.2)
  have hI (i j : I) : Integrable (f i j) (μ.prod ν) :=
    ((hX i).integrable_mul (hX j)).smul_prod ((hY i).integrable_mul (hY j))
  have hEq (z : Ω×Ω') : Z z^2=∑ i,∑ j,f i j z := by
    simp only [Z,pow_two,Finset.sum_mul,Finset.mul_sum,f,mul_mul_mul_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hEq]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j,?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j]
  have hE (i : I) : (∫ z,∑ j,f i j z ∂μ.prod ν)=A i i*B i i := by
    rw [integral_finsetSum _ fun j _ ↦ hI i j]
    have h (j : I) : (∫ z,f i j z ∂μ.prod ν)=A i j*B i j :=
      integral_prod_mul (fun x ↦ X i x*X j x) (fun y ↦ Y i y*Y j y)
    simp only [h]
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)
    rw [show A i j=0 from hCov i j (Ne.symm hj),zero_mul]
  simp_rw [hE,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change A i i*B i i≤b*(∫ y,Y i y^2 ∂ν)
  simp only [A,B,← pow_two]
  exact mul_le_mul_of_nonneg_right (hb i) (integral_nonneg fun _ ↦ sq_nonneg _)

set_option maxHeartbeats 4800000 in
theorem integrable_and_integral_sq_crossoverWishart_mixed_coordinates
    {k : ℕ} (r : ℕ) (imaginary : Bool) (s t : Fin k)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Y : I→Ω→ℝ)
    (hY : ∀ i,MemLp (Y i) 2 ν) :
    let W := ((r+1:ℕ):ℝ)
    let μ := Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw W (r+1) k)
    let Z (z : (I→Matrix (Fin k) (Fin k) ℂ)×Ω) :=
      ∑ i,crossoverWishartCenteredEntry imaginary s t (z.1 i)*Y i z.2
    Integrable (fun z ↦ Z z^2) (μ.prod ν) ∧
      (∫ z,Z z^2 ∂μ.prod ν)≤(10/W)*∑ i,∫ y,(Y i y)^2 ∂ν := by
  intro W μ Z
  let η := ginibreScaledWishartLaw W (r+1) k
  let F := crossoverWishartCenteredEntry imaginary s t
  have hF : Measurable F := measurable_crossoverWishartCenteredEntry imaginary s t
  obtain ⟨_,hMean,hI,hB,_,_⟩ := integrable_and_integral_crossoverWishartCenteredEntry_moments r imaginary s t
  change (∫ x,F x ∂η)=0 at hMean
  change Integrable (fun x ↦ F x^2) η at hI
  change (∫ x,F x^2 ∂η)≤10/W at hB
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I ↦ η))
  let X (i : I) (S : I→Matrix (Fin k) (Fin k) ℂ) := F (S i)
  have hL : MemLp F 2 η := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hI
  have hEval (i : I) : MeasurePreserving (fun S : I→Matrix (Fin k) (Fin k) ℂ ↦ S i) μ η :=
    measurePreserving_eval _ i
  have hX (i : I) : MemLp (X i) 2 μ := hL.comp_measurePreserving (hEval i)
  have hInd : iIndepFun X μ := iIndepFun_pi (fun _ ↦ hF.aemeasurable)
  have hMeas (i : I) : Measurable (X i) := hF.comp (measurable_pi_apply i)
  have hMean' (i : I) : (∫ S,X i S ∂μ)=0 := by
    have h := integral_map (μ:=μ) (hEval i).measurable.aemeasurable hF.aestronglyMeasurable
    rw [(hEval i).map_eq,hMean] at h
    exact h.symm
  have hCov (i j : I) (hij : i≠j) : (∫ S,X i S*X j S ∂μ)=0 := by
    rw [(hInd.indepFun hij).integral_fun_mul_eq_mul_integral (hMeas i).aestronglyMeasurable
      (hMeas j).aestronglyMeasurable,hMean',zero_mul]
  have hDiag (i : I) : (∫ S,X i S^2 ∂μ)≤10/W := by
    have h := integral_map (μ:=μ) (hEval i).measurable.aemeasurable (hF.pow_const 2).aestronglyMeasurable
    rw [(hEval i).map_eq] at h
    exact h.symm.trans_le hB
  exact integral_sq_sum_mul_independent_reference μ ν X Y hX hY hCov hDiag

theorem tendsto_integral_abs_crossoverWishart_mixed_coordinates
    {k : ℕ} (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (imaginary : Bool) (s t : Fin k)
    {Ξ : ℕ→Type*} [∀ n,MeasurableSpace (Ξ n)] (ν : ∀ n,Measure (Ξ n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (Y : ∀ n,Fin (l n+1)→Ξ n→ℝ) (hY : ∀ n i,MemLp (Y n i) 2 (ν n))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,(∑ i,∫ y,(Y n i y)^2 ∂ν n)≤B) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    Tendsto (fun n ↦ ∫ z,|∑ i,crossoverWishartCenteredEntry imaginary s t (z.1 i)*Y n i z.2|
      ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  intro W μ
  have hW : Tendsto W atTop atTop := by
    simpa only [W,Nat.cast_add,Nat.cast_one,Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp hr)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (((tendsto_inv_atTop_zero.comp hW).const_mul 10).mul_const B)
  simp only [mul_zero,zero_mul,Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ h
  filter_upwards [hEnergy] with n hn
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (r n+1) k) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : IsProbabilityMeasure (μ n) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k))
  obtain ⟨hI,hSq⟩ := integrable_and_integral_sq_crossoverWishart_mixed_coordinates
    (r n) imaginary s t (ν n) (Y n) (hY n)
  let Z (z : (Fin (l n+1)→Matrix (Fin k) (Fin k) ℂ)×Ξ n) :=
    ∑ i,crossoverWishartCenteredEntry imaginary s t (z.1 i)*Y n i z.2
  have hZ : Integrable Z ((μ n).prod (ν n)) := by
    apply integrable_finsetSum
    intro i _
    have h₁ := (integrable_and_integral_crossoverWishartCenteredEntry_moments (r n) imaginary s t).1
    have hEval := measurePreserving_eval (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k) i
    have h₂ := hEval.integrable_comp_of_integrable h₁
    exact h₂.smul_prod ((hY n i).integrable (by norm_num))
  have hL : MemLp Z 2 ((μ n).prod (ν n)) :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mpr hI
  refine (integral_abs_le_sqrt_integral_sq hL).trans (Real.sqrt_le_sqrt (hSq.trans ?_))
  exact (mul_le_mul_of_nonneg_left hn (show 0≤10/W n by positivity)).trans_eq (by
    change 10/W n*B=10*(W n)⁻¹*B
    rw [div_eq_mul_inv])

end NHBandPoisson
