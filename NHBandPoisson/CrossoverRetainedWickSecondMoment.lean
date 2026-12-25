module

public import NHBandPoisson.CrossoverChannelWickRetainedLimit

/-! The retained independent-block approximation has second
moment converging to the variance in its Gaussian limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem integral_sq_crossoverGaussianBlock_sum {d : ℕ} (hd : 0<d)
    (f : (Fin d→ℝ)→ℝ) (hf : Measurable f) (h₂ : MemLp f 2 (crossoverGaussianBlockLaw d))
    (h₀ : (∫ x,f x ∂crossoverGaussianBlockLaw d)=0) (n : ℕ) :
    (∫ x,(∑ j∈Finset.range n,f (crossoverGaussianBlock d x j))^2 ∂crossoverInfiniteInnovationLaw)=
      (n:ℝ)*variance f (crossoverGaussianBlockLaw d) := by
  let μ := crossoverInfiniteInnovationLaw
  let ν := crossoverGaussianBlockLaw d
  let X (j : ℕ) (x : ℕ→ℝ) := f (crossoverGaussianBlock d x j)
  let S (x : ℕ→ℝ) := ∑ j∈Finset.range n,X j x
  have hMP (j : ℕ) := measurePreserving_crossoverGaussianBlock_apply hd j
  have hL (j : ℕ) : MemLp (X j) 2 μ := h₂.comp_measurePreserving (hMP j)
  have hM (j : ℕ) : (∫ x,X j x ∂μ)=0 := by
    have h := integral_map (μ:=μ) (hMP j).aemeasurable hf.aestronglyMeasurable
    rw [(hMP j).map_eq,h₀] at h
    exact h.symm
  have hV (j : ℕ) : variance (X j) μ=variance f ν := by
    change variance (f ∘ fun x ↦ crossoverGaussianBlock d x j) μ=_
    rw [← variance_map hf.aemeasurable (hMP j).aemeasurable,(hMP j).map_eq]
  have hIndep : iIndepFun X μ := (iIndepFun_crossoverGaussianBlock hd).comp
    (fun _ ↦ f) (fun _ ↦ hf)
  have hSE : S=∑ j∈Finset.range n,X j := funext fun x ↦ by simp only [S,Finset.sum_apply]
  have hS : MemLp S 2 μ := by
    rw [hSE]
    exact memLp_finsetSum' (Finset.range n) (fun j _ ↦ hL j)
  have hSM : (∫ x,S x ∂μ)=0 := by
    rw [show (∫ x,S x ∂μ)=(∫ x,(∑ j∈Finset.range n,X j x) ∂μ) by rfl,
      integral_finsetSum _ (fun j _ ↦ (hL j).integrable (by norm_num))]
    simp only [hM,Finset.sum_const_zero]
  have hSV : variance S μ=∑ j∈Finset.range n,variance (X j) μ := by
    have h := IndepFun.variance_sum (s:=Finset.range n) (fun j _ ↦ hL j)
      (fun _ _ _ _ hne ↦ hIndep.indepFun hne)
    rw [hSE]
    exact h
  have hSq := variance_eq_sub hS
  rw [hSM,zero_pow (by decide : (2:ℕ)≠0),sub_zero,hSV] at hSq
  change (∫ x,S x^2 ∂μ)=_
  erw [← hSq]
  simp only [hV,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)

set_option maxHeartbeats 7700000 in
theorem tendsto_integral_sq_crossoverRetainedChannelWickSum {K : Type*} {kept gap : ℕ}
    (hd : 0<kept+gap) (B : Finset K) (a : K→Fin 3→ℕ) (b : K→Fin 3→I) (c : K→ℝ)
    (ha : ∀ j∈B,∀ r,a j r≤gap) :
    Tendsto (fun L : ℕ ↦ ∫ x,
      (crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap) x)^2 ∂μ[L])
      atTop (𝓝 (crossoverChannelWickBlockVarianceRate (kept:=kept) (gap:=gap) B a b c)) := by
  let d := kept+gap
  let V (L : ℕ) := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap)
  let f := crossoverChannelWickBlockPolynomial (kept:=kept) (gap:=gap) B a b c
  let σ := variance f (crossoverGaussianBlockLaw (d*Fintype.card I))
  have hf : Measurable f := measurable_crossoverWickBlockPolynomial _ _ _
  have h₂ : MemLp f 2 (crossoverGaussianBlockLaw (d*Fintype.card I)) :=
    memLp_crossoverWickBlockPolynomial_two _ _ _
  have h₀ : (∫ x,f x ∂crossoverGaussianBlockLaw (d*Fintype.card I))=0 :=
    integral_crossoverWickBlockPolynomial _ _ _
  have hT := (tendsto_crossoverBlockCount_div_length hd).mul_const σ
  change Tendsto (fun L : ℕ ↦ ∫ x,(V L x)^2 ∂μ[L]) atTop (𝓝 (σ/(d:ℝ)))
  have hT' : Tendsto (fun L : ℕ ↦ ((L/d:ℕ):ℝ)/L*σ) atTop (𝓝 (σ/(d:ℝ))) := by
    simpa only [d,one_div,div_eq_mul_inv,mul_comm,mul_one] using hT
  refine hT'.congr fun L ↦ ?_
  have hMP := measurePreserving_crossoverFiniteChannelInnovations I L
  have hL : MemLp (V L) 2 (μ[L]) :=
    memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hMap := integral_map (μ:=crossoverInfiniteInnovationLaw) hMP.aemeasurable
    (show AEStronglyMeasurable (fun x ↦ (V L x)^2)
      (crossoverInfiniteInnovationLaw.map (crossoverFiniteChannelInnovations I L)) from
      hMP.map_eq.symm ▸ hL.integrable_sq.aestronglyMeasurable)
  rw [hMP.map_eq] at hMap
  rw [hMap]
  have hF (x : ℕ→ℝ) : V L (crossoverFiniteChannelInnovations I L x) =
      (Real.sqrt L)⁻¹*∑ j∈Finset.range (L/d),f (crossoverGaussianBlock (d*Fintype.card I) x j) := by
    unfold V crossoverNormalizedChannelWickSumOn
    rw [crossoverRetainedChannelWickSum_eq_blocks B a b c ha]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock (d*Fintype.card I) x j))]
  simp_rw [hF,mul_pow,integral_const_mul]
  rw [integral_sq_crossoverGaussianBlock_sum (Nat.mul_pos hd Fintype.card_pos) f hf h₂ h₀]
  simp only [inv_pow,Real.sq_sqrt (Nat.cast_nonneg L),div_eq_mul_inv,σ]
  ring

end NHBandPoisson
