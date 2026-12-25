module

public import NHBandPoisson.CrossoverRetainedWickBlocks
public import NHBandPoisson.CrossoverWickSubsetVariance
public import NHBandPoisson.CharacteristicFunctionL2Comparison
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Weak limits for fixed-block approximations and the quantitative
mean-square bound for their discrepancy from the cyclic Wick sum. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverNormalizedWickSumOn {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (c : K → ℝ) (S : Finset (Fin L)) (x : Fin L → ℝ) : ℝ :=
  (Real.sqrt L)⁻¹ * ∑ i ∈ S, ∑ b ∈ B, c b*crossoverShiftedWickTriple (finRotate L).symm (a b) i x

theorem memLp_crossoverNormalizedWickSumOn {L : ℕ} {K : Type*} (B : Finset K)
    (a : K → Fin 3 → ℕ) (c : K → ℝ) (S : Finset (Fin L)) :
    MemLp (crossoverNormalizedWickSumOn B a c S) 2 (crossoverGaussianBlockLaw L) := by
  have h := memLp_crossoverWickBlockPolynomial_two (S ×ˢ B)
    (fun p : Fin L × K ↦ fun r ↦ ((finRotate L).symm^(a p.2 r)) p.1) (fun p ↦ c p.2)
  unfold crossoverGaussianBlockLaw
  convert h.const_smul ((Real.sqrt L)⁻¹) using 1
  funext x
  simp only [crossoverNormalizedWickSumOn,crossoverWickBlockPolynomial,Finset.sum_product,
    Pi.smul_apply,smul_eq_mul,crossoverShiftedWickTriple]

theorem integral_sq_crossoverNormalizedWickSumOn_le {L : ℕ} (hL : 0<L)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) (S : Finset (Fin L)) :
    (∫ x, (crossoverNormalizedWickSumOn B a c S x)^2 ∂crossoverGaussianBlockLaw L) ≤
      18*((S.card:ℝ)/L)*(∑ j ∈ B, |c j|)^2 := by
  have hSum (x : Fin L → ℝ) :
      (∑ i ∈ S, ∑ b ∈ B, c b*crossoverShiftedWickTriple (finRotate L).symm (a b) i x) =
        ∑ b ∈ B, c b*(∑ i ∈ S, crossoverShiftedWickTriple (finRotate L).symm (a b) i x) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  unfold crossoverNormalizedWickSumOn crossoverGaussianBlockLaw
  simp_rw [hSum,mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_sq_crossoverWeightedWickSubset_le B _ a c S)
    (sq_nonneg _)).trans_eq ?_
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem integral_sq_crossoverRetainedWickSum_error_le {L kept gap : ℕ} (hL : 0<L)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) :
    (∫ x, (crossoverNormalizedWickSumOn B a c Finset.univ x -
      crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L kept gap) x)^2
        ∂crossoverGaussianBlockLaw L) ≤
      18*((((L/(kept+gap))*gap+L%(kept+gap):ℕ):ℝ)/L)*(∑ j ∈ B, |c j|)^2 := by
  let S := crossoverRetainedWickSites L kept gap
  have h (x : Fin L → ℝ) :
      crossoverNormalizedWickSumOn B a c Finset.univ x - crossoverNormalizedWickSumOn B a c S x =
        crossoverNormalizedWickSumOn B a c (Finset.univ \ S) x := by
    unfold crossoverNormalizedWickSumOn
    rw [← mul_sub,← Finset.sum_sdiff (Finset.subset_univ S)]
    ring
  simp_rw [show crossoverRetainedWickSites L kept gap = S from rfl,h]
  simpa only [S,card_crossoverOmittedWickSites] using
    integral_sq_crossoverNormalizedWickSumOn_le hL B a c (Finset.univ \ S)

theorem tendsto_crossoverBlockCount_div_length {d : ℕ} (hd : 0<d) :
    Tendsto (fun L : ℕ ↦ ((L/d:ℕ):ℝ)/L) atTop (𝓝 (1/(d:ℝ))) := by
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hR : Tendsto (fun L : ℕ ↦ ((L%d:ℕ):ℝ)/L) atTop (𝓝 0) := by
    have hUpper := hInv.const_mul (d:ℝ)
    simp only [mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · exact Eventually.of_forall fun L ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun L ↦ by
        change ((L%d:ℕ):ℝ)/L ≤ (d:ℝ)*(L:ℝ)⁻¹
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt L hd).le) (Nat.cast_nonneg _)
  have h := (hR.const_sub (1:ℝ)).div_const (d:ℝ)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : ((L/d:ℕ):ℝ)*(d:ℝ)+((L%d:ℕ):ℝ)=L := by exact_mod_cast Nat.div_add_mod' L d
  change (1-((L%d:ℕ):ℝ)/L)/(d:ℝ) = ((L/d:ℕ):ℝ)/L
  field_simp
  linarith

def crossoverWickBlockVarianceRate {K : Type*} {kept gap : ℕ}
    (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) : ℝ :=
  variance (crossoverWickBlockPolynomial (Finset.univ ×ˢ B)
    (fun p : Fin kept × K ↦ fun r ↦ crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 r))
    (fun p ↦ c p.2)) (crossoverGaussianBlockLaw (kept+gap)) / ((kept+gap:ℕ):ℝ)

theorem tendstoInDistribution_crossoverRetainedWickSum {K : Type*} {kept gap : ℕ}
    (hd : 0<kept+gap) (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ)
    (ha : ∀ b ∈ B, ∀ r, a b r≤gap) :
    TendstoInDistribution (fun (L : ℕ) (x : Fin L → ℝ) ↦
      crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L kept gap) x)
        atTop (id : ℝ → ℝ) crossoverGaussianBlockLaw
        (gaussianReal 0 (crossoverWickBlockVarianceRate (kept:=kept) (gap:=gap) B a c).toNNReal) := by
  let d := kept+gap
  let V (L : ℕ) := crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L kept gap)
  let f := crossoverWickBlockPolynomial (Finset.univ ×ˢ B)
    (fun p : Fin kept × K ↦ fun r ↦ crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 r)) (fun p ↦ c p.2)
  have hf : Measurable f := measurable_crossoverWickBlockPolynomial _ _ _
  let σ := variance f (crossoverGaussianBlockLaw d)
  let s (L : ℕ) := Real.sqrt (((L/d:ℕ):ℝ)/L)
  let s₀ := Real.sqrt (1/(d:ℝ))
  let X (n : ℕ) (x : ℕ → ℝ) := (Real.sqrt n)⁻¹ *
    ∑ j ∈ Finset.range n, f (crossoverGaussianBlock d x j)
  have hX := tendstoInDistribution_crossoverGaussianBlockSum hd f hf
    (memLp_crossoverWickBlockPolynomial_two _ _ _) (integral_crossoverWickBlockPolynomial _ _ _)
  have hL (L : ℕ) : AEMeasurable (V L) (crossoverGaussianBlockLaw L) :=
    (memLp_crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L kept gap)).aemeasurable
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
  have hEq (L : ℕ) (x : ℕ → ℝ) : V L (crossoverFiniteInnovations L x)=s L*X (L/d) x := by
    unfold V crossoverNormalizedWickSumOn X
    rw [crossoverRetainedWickSum_eq_blocks B a c ha]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock d x j))]
    change (Real.sqrt L)⁻¹*(∑ j ∈ Finset.range (L/d), f (crossoverGaussianBlock d x j)) =
      s L*((Real.sqrt ((L/d:ℕ):ℝ))⁻¹*(∑ j ∈ Finset.range (L/d), f (crossoverGaussianBlock d x j)))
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
      gaussianReal 0 (crossoverWickBlockVarianceRate (kept:=kept) (gap:=gap) B a c).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ (variance_nonneg _ _),s₀,
      Real.sq_sqrt (by positivity : 0≤1/(d:ℝ)),crossoverWickBlockVarianceRate,
      Real.coe_toNNReal _ (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)),σ,f,d]
    ring
  have hMap (L : ℕ) : (crossoverGaussianBlockLaw L).map (V L) =
      crossoverInfiniteInnovationLaw.map (fun x ↦ s L*X (L/d) x) := by
    have hMP := measurePreserving_crossoverFiniteInnovations L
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
