module

public import NHBandPoisson.CompactCharacteristicCovarianceTests

/-! Characteristic factorization passes through normalized continuous
weights of the compact observation with a uniform limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 16000000 in
theorem tendsto_compactCharacteristicCovariance_of_continuous_reweight
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)]
    {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ ν : ∀ n,Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (u : ∀ n,X n→G) (c : ∀ n,X n→ℂ)
    (hu : ∀ n,Measurable (u n)) (hc : ∀ n,Measurable (c n)) (hc₁ : ∀ n x,‖c n x‖≤1)
    (r : ℕ→C(G,ℂ)) (r₀ : C(G,ℂ)) (hr : Tendsto r atTop (𝓝 r₀))
    (hRead : ∀ (n : ℕ) (f : X n→ℂ),Measurable f →
      (∫ x,f x ∂ν n)=∫ x,r n (u n x)*f x ∂μ n)
    (hCov : ∀ f : C(G,ℂ),Tendsto
      (fun n ↦ compactCharacteristicCovarianceCLM (μ n) (hu n) (hc n) (hc₁ n) f) atTop (𝓝 0))
    (f : C(G,ℂ)) :
    Tendsto (fun n ↦ (∫ x,c n x ∂ν n)-(∫ x,c n x ∂μ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ compactCharacteristicCovarianceCLM (ν n) (hu n) (hc n) (hc₁ n) f)
        atTop (𝓝 0) := by
  let A n := compactCharacteristicCovarianceCLM (μ n) (hu n) (hc n) (hc₁ n)
  have hA (n : ℕ) : ‖A n‖≤2 := norm_compactCharacteristicCovarianceCLM_le _ _ _ _
  have hMove (g : ℕ→C(G,ℂ)) (g₀ : C(G,ℂ)) (hg : Tendsto g atTop (𝓝 g₀)) :
      Tendsto (fun n ↦ A n (g n)) atTop (𝓝 0) := by
    have hNorm : Tendsto (fun n ↦ (2:ℝ)*‖g n-g₀‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (hg.sub_const g₀).norm.const_mul 2
    have hDiff : Tendsto (fun n ↦ A n (g n-g₀)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNorm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ((A n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)))
    have hFixed : Tendsto (fun n ↦ A n g₀) atTop (𝓝 0) := hCov g₀
    simpa only [map_sub,sub_add_cancel,zero_add] using hDiff.add hFixed
  have hMult := hMove (fun n ↦ r n*f) (r₀*f) (hr.mul_const f)
  have hR := hMove r r₀ hr
  have hMass (n : ℕ) : (∫ x,r n (u n x) ∂μ n)=1 := by
    have h := hRead n (fun _ ↦ 1) measurable_const
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using h.symm
  have hMark : Tendsto (fun n ↦ (∫ x,c n x ∂ν n)-(∫ x,c n x ∂μ n)) atTop (𝓝 0) := by
    refine hR.congr fun n ↦ ?_
    have hC := hRead n (c n) (hc n)
    have hComm : (∫ x,c n x*r n (u n x) ∂μ n)=∫ x,r n (u n x)*c n x ∂μ n :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    simp only [A,compactCharacteristicCovarianceCLM_apply,hMass,mul_one,hC,hComm]
  refine ⟨hMark,?_⟩
  let m n := ∫ x,f (u n x) ∂ν n
  have hB : IsBoundedUnder (·≤·) atTop (fun n ↦ ‖m n‖) := by
    refine ⟨‖f‖,Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ:=ν n) (ae_of_all _ fun x ↦ f.norm_coe_le_norm (u n x))
  have hAll := hMult.sub (hR.zero_mul_isBoundedUnder_le hB)
  simp only [sub_self] at hAll
  refine hAll.congr fun n ↦ ?_
  have hf : Measurable (fun x ↦ f (u n x)) := f.continuous.measurable.comp (hu n)
  have hF : m n=∫ x,r n (u n x)*f (u n x) ∂μ n := hRead n _ hf
  have hC := hRead n (c n) (hc n)
  have hCF := hRead n (fun x ↦ c n x*f (u n x)) ((hc n).mul hf)
  simp only [A,compactCharacteristicCovarianceCLM_apply,ContinuousMap.mul_apply,hMass,mul_one,hCF,hC]
  rw [← hF]
  have hComm₁ : (∫ x,c n x*r n (u n x) ∂μ n)=∫ x,r n (u n x)*c n x ∂μ n :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hComm₂ : (∫ x,c n x*(r n (u n x)*f (u n x)) ∂μ n)=
      ∫ x,r n (u n x)*(c n x*f (u n x)) ∂μ n :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_left_comm _ _ _)
  rw [hComm₁,hComm₂]
  change _= _ - _ * m n
  ring

end NHBandPoisson
