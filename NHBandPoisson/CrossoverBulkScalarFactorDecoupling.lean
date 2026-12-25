module

public import NHBandPoisson.CrossoverSourceWeightedFourthMoment
public import Mathlib.MeasureTheory.Integral.Prod

/-! A scalar determinant correction with a constant limit can be
replaced inside a likelihood-weighted integral. The independent radial
factor then separates exactly at each ring length. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem tendsto_integral_sub_crossoverBulkScalarFactor_product
    {X Y : ℕ→Type*} [∀ n,MeasurableSpace (X n)] [∀ n,MeasurableSpace (Y n)]
    (μ : ∀ n,Measure (X n)) (ν : ∀ n,Measure (Y n))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (g : ∀ n,X n→ℂ) (w : ∀ n,Y n→ℂ) (F : ∀ n,(X n×Y n)→ℂ) (c : ℂ)
    (hg : ∀ n,Measurable (g n)) (hw : ∀ n,Measurable (w n)) (hF : ∀ n,Measurable (F n))
    {G W B : ℝ} (hG : 0≤G) (hW : 0≤W) (hB : 0≤B)
    (hG₂ : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖g n x‖^2) (μ n) ∧ (∫ x,‖g n x‖^2 ∂μ n)≤G)
    (hW₂ : ∀ᶠ n in atTop,Integrable (fun y ↦ ‖w n y‖^2) (ν n) ∧ (∫ y,‖w n y‖^2 ∂ν n)≤W)
    (hF₄ : ∀ᶠ n in atTop,Integrable (fun z ↦ ‖F n z-c‖^4) ((μ n).prod (ν n)) ∧
      (∫ z,‖F n z-c‖^4 ∂(μ n).prod (ν n))≤B)
    (hProb : ∀ ε>0,Tendsto (fun n ↦ ((μ n).prod (ν n)).real {z | ε<‖F n z-c‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ z,g n z.1*w n z.2*F n z ∂(μ n).prod (ν n))-
      c*(∫ x,g n x ∂μ n)*(∫ y,w n y ∂ν n)) atTop (𝓝 0) := by
  let ρ n := (μ n).prod (ν n)
  let v (n : ℕ) (z : X n×Y n) := g n z.1*w n z.2
  let p (n : ℕ) (z : X n×Y n) := ‖v n z‖
  let H (n : ℕ) (z : X n×Y n) := F n z-c
  have hv n : Measurable (v n) := ((hg n).comp measurable_fst).mul ((hw n).comp measurable_snd)
  have hp n : Measurable (p n) := (hv n).norm
  have hH n : Measurable (H n) := (hF n).sub_const c
  have hp₂ : ∀ᶠ n in atTop,Integrable (fun z ↦ (p n z)^2) (ρ n) ∧
      (∫ z,(p n z)^2 ∂ρ n)≤G*W := by
    filter_upwards [hG₂,hW₂] with n hn hm
    have hS (z : X n×Y n) : (p n z)^2=‖g n z.1‖^2*‖w n z.2‖^2 := by
      change ‖g n z.1*w n z.2‖^2=_
      rw [norm_mul,mul_pow]
    simp only [hS,ρ]
    refine ⟨hn.1.mul_prod hm.1,?_⟩
    rw [integral_prod_mul (fun x ↦ ‖g n x‖^2) (fun y ↦ ‖w n y‖^2)]
    exact mul_le_mul hn.2 hm.2 (integral_nonneg fun _ ↦ sq_nonneg _) hG
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((μ n).prod (ν n)))
  have hMean := tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth ρ p hp
    (fun n z ↦ norm_nonneg _) H hH (mul_nonneg hG hW) hB hp₂ hF₄ hProb
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hMean
  filter_upwards [hp₂,hF₄] with n hpₙ hFₙ
  have hV : MemLp (v n) 2 (ρ n) :=
    (memLp_two_iff_integrable_sq_norm (hv n).aestronglyMeasurable).mpr hpₙ.1
  have hH₂ : Integrable (fun z ↦ ‖H n z‖^2) (ρ n) := by
    refine (hFₙ.1.add (integrable_const (1:ℝ))).mono' ((hH n).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖H n z‖^2≤‖H n z‖^4+1
    nlinarith only [sq_nonneg (‖H n z‖^2-1)]
  have hHLp : MemLp (H n) 2 (ρ n) :=
    (memLp_two_iff_integrable_sq_norm (hH n).aestronglyMeasurable).mpr hH₂
  have hVH : Integrable (fun z ↦ v n z*H n z) (ρ n) := hV.integrable_mul hHLp
  have hVc : Integrable (fun z ↦ v n z*c) (ρ n) := (hV.integrable (by norm_num)).mul_const c
  have hSum (z : X n×Y n) : v n z*F n z=v n z*H n z+v n z*c := by unfold H; ring
  change ‖(∫ z,v n z*F n z ∂ρ n)-c*(∫ x,g n x ∂μ n)*(∫ y,w n y ∂ν n)‖≤_
  have hExact : (∫ z,v n z*c ∂ρ n)=c*(∫ x,g n x ∂μ n)*(∫ y,w n y ∂ν n) := by
    rw [integral_mul_const]
    unfold v ρ
    rw [integral_prod_mul]
    ring
  simp only [hSum,integral_add hVH hVc,hExact,add_sub_cancel_right]
  simpa only [norm_mul,p] using norm_integral_le_integral_norm (fun z ↦ v n z*H n z)

end NHBandPoisson
