module

public import NHBandPoisson.CrossoverChannelWickRetainedSum

/-! The retained labeled Wick sums converge by the independent-block
CLT on their equivalent scalar innovation blocks. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)

def crossoverChannelWickBlockVarianceRate {K : Type*} {kept gap : ℕ}
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) : ℝ :=
  variance (crossoverChannelWickBlockPolynomial (kept:=kept) (gap:=gap) B a b c)
    (crossoverGaussianBlockLaw ((kept+gap)*Fintype.card I)) / ((kept+gap:ℕ):ℝ)

set_option maxHeartbeats 4600000 in
theorem tendstoInDistribution_crossoverRetainedChannelWickSum [Nonempty I]
    {K : Type*} {kept gap : ℕ} (hd : 0<kept+gap)
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ j ∈ B, ∀ r, a j r ≤ gap) :
    TendstoInDistribution (fun (L : ℕ) (x : Fin L × I → ℝ) ↦
      crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap) x)
      atTop (id : ℝ → ℝ) (fun L ↦ μ[L])
      (gaussianReal 0 (crossoverChannelWickBlockVarianceRate (kept:=kept) (gap:=gap) B a b c).toNNReal) := by
  let d := kept+gap
  let V (L : ℕ) := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap)
  let f := crossoverChannelWickBlockPolynomial (kept:=kept) (gap:=gap) B a b c
  have hf : Measurable f := measurable_crossoverWickBlockPolynomial _ _ _
  let σ := variance f (crossoverGaussianBlockLaw (d*Fintype.card I))
  let s (L : ℕ) := Real.sqrt (((L/d:ℕ):ℝ)/L)
  let s₀ := Real.sqrt (1/(d:ℝ))
  let X (n : ℕ) (x : ℕ → ℝ) := (Real.sqrt n)⁻¹ *
    ∑ j ∈ Finset.range n, f (crossoverGaussianBlock (d*Fintype.card I) x j)
  have hX := tendstoInDistribution_crossoverGaussianBlockSum (Nat.mul_pos hd Fintype.card_pos) f hf
    (memLp_crossoverWickBlockPolynomial_two _ _ _) (integral_crossoverWickBlockPolynomial _ _ _)
  have hL (L : ℕ) : AEMeasurable (V L) (μ[L]) :=
    (memLp_crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap)).aemeasurable
  have hY : TendstoInDistribution (fun L ↦ X (L/d)) atTop (id : ℝ → ℝ)
      (fun _ ↦ crossoverInfiniteInnovationLaw) (gaussianReal 0 σ.toNNReal) :=
    ⟨fun L ↦ hX.forall_aemeasurable (L/d),measurable_id.aemeasurable,
      hX.tendsto.comp (Nat.tendsto_div_const_atTop hd.ne')⟩
  have hs : Tendsto s atTop (𝓝 s₀) :=
    (Real.continuous_sqrt.continuousAt (x := 1/(d:ℝ))).tendsto.comp
      (tendsto_crossoverBlockCount_div_length hd)
  have hS : TendstoInMeasure crossoverInfiniteInnovationLaw (fun L (_ : ℕ → ℝ) ↦ s L)
      atTop (fun _ ↦ s₀) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ hs)
  have h := hY.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2*p.1) (by fun_prop) hS (fun _ ↦ measurable_const.aemeasurable)
  have hEq (L : ℕ) (x : ℕ → ℝ) : V L (crossoverFiniteChannelInnovations I L x)=s L*X (L/d) x := by
    unfold V crossoverNormalizedChannelWickSumOn X
    rw [crossoverRetainedChannelWickSum_eq_blocks B a b c ha]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock (d*Fintype.card I) x j))]
    change (Real.sqrt L)⁻¹*(∑ j ∈ Finset.range (L/d), f (crossoverGaussianBlock (d*Fintype.card I) x j)) =
      s L*((Real.sqrt ((L/d:ℕ):ℝ))⁻¹*(∑ j ∈ Finset.range (L/d), f (crossoverGaussianBlock (d*Fintype.card I) x j)))
    by_cases hz : L/d=0
    · simp [hz]
    · have hpos : 0 < Real.sqrt ((L/d:ℕ):ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
      have hscale : s L*(Real.sqrt ((L/d:ℕ):ℝ))⁻¹ = (Real.sqrt L)⁻¹ := by
        unfold s
        rw [Real.sqrt_div (Nat.cast_nonneg _),div_eq_mul_inv,mul_right_comm,
          mul_inv_cancel₀ hpos.ne',one_mul]
      rw [← mul_assoc,hscale]
  have hG : (gaussianReal 0 σ.toNNReal).map (fun x : ℝ ↦ s₀*x) =
      gaussianReal 0 (crossoverChannelWickBlockVarianceRate (kept:=kept) (gap:=gap) B a b c).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ (variance_nonneg _ _),s₀,
      Real.sq_sqrt (by positivity : 0≤1/(d:ℝ)),crossoverChannelWickBlockVarianceRate,
      Real.coe_toNNReal _ (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)),σ,f,d]
    ring
  have hMap (L : ℕ) : (μ[L]).map (V L) =
      crossoverInfiniteInnovationLaw.map (fun x ↦ s L*X (L/d) x) := by
    have hMP := measurePreserving_crossoverFiniteChannelInnovations I L
    have hm := hL L
    simp_rw [← hEq]
    rw [← hMP.map_eq] at hm ⊢
    exact AEMeasurable.map_map_of_aemeasurable hm hMP.aemeasurable
  apply TendstoInDistribution.of_tendsto_charFun hL measurable_id.aemeasurable
  intro t
  have hT := h.tendsto_charFun t
  change Tendsto
    (fun L ↦ charFun (crossoverInfiniteInnovationLaw.map (fun x ↦ s L*X (L/d) x)) t)
    atTop (𝓝 (charFun ((gaussianReal 0 σ.toNNReal).map (fun x : ℝ ↦ s₀*x)) t)) at hT
  simpa only [← hMap,hG,Measure.map_id] using hT

end NHBandPoisson
