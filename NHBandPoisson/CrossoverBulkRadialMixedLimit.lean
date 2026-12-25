module

public import NHBandPoisson.CrossoverBulkRadialMixedTrace
public import NHBandPoisson.CrossoverBulkWishartMixedLagLimit
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay

/-! A radial mixed term of the actual scalar stencil vanishes under
the product reference whenever the remaining linear fields have
bounded total second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_norm_crossoverBulkRadialMixedTrace
    {δ : ℝ} (hδ : 0<δ) (a : ℕ→ℂ) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (R R₁ V V₁ : ∀ n,Ω n→J[l n]→M) (A L : ∀ n,Ω n→J[l n]→Block)
    {B : ℝ} :
    let T (n : ℕ) (x : Ω n) := ginibreRingScalarDeterminantTerms (a n) (R n x) (R₁ n x)
      (V n x) (V₁ n x) (A n x) (L n x)
    let H (n : ℕ) (c : Fin 9) (i : J[l n]) (x : Ω n) :=
      crossoverFlavorPartialTrace ((T n x c).linearTensor i)
    (∀ n c i s t (b : Bool),MemLp (fun x ↦ if b then (H n c i x s t).im else (H n c i x s t).re) 2 (ν n)) →
    (∀ᶠ n in atTop,∀ c s t (b : Bool),
      (∑ i,∫ x,(if b then (H n c i x s t).im else (H n c i x s t).re)^2 ∂ν n)≤B) →
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    let G (n : ℕ) := ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:P)
    Tendsto (fun n ↦ ∫ z,‖(((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1))*
      ((G n)⁻¹*(∑ c,(T n z.2 c).linear))).trace‖ ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  intro T H hH hEnergy W μ G
  let K (n : ℕ) (p : Fin 9×J[l n]) := crossoverRankOneRegularTraceLagCoefficient (l n) (a n) 0 p.1 p.2
  obtain ⟨C,b,hC,hb,hb₁,hDecay⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  have hSum : ∀ᶠ n in atTop,(∑ p,‖K n p‖)≤9*(C*(2*(1-b)⁻¹)) := by
    filter_upwards [hBulk,hl.eventually_ge_atTop 2] with n hn hL
    have h (c : Fin 9) : (∑ j : J[l n],‖K n (c,j)‖)≤C*(2*(1-b)⁻¹) := by
      refine (Finset.sum_le_sum fun (j : J[l n]) _ ↦ hDecay (l n) (by omega) (a n) hn 0 c j).trans ?_
      rw [← Finset.mul_sum]
      simp_rw [cyclicBlockDistance_comm _ (0:J[l n])]
      exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le (0:J[l n]) hb.le hb₁) hC.le
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun c _ ↦ h c).trans_eq (by simp [nsmul_eq_mul])
  have h := tendsto_integral_norm_crossoverWishart_weighted_mixedLagSum r l hr ν H hH hEnergy K hSum
  refine h.congr' ?_
  filter_upwards [hBulk] with n hn
  apply integral_congr_ae
  filter_upwards with z
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
  have hTrace := trace_crossoverBulkRadialLinearPatch_mul_scalar_linear (a n) hG
    (R n z.2) (R₁ n z.2) (V n z.2) (V₁ n z.2) (fun i ↦ z.1 i-1) (A n z.2) (L n z.2)
  change (((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1))*
    ((G n)⁻¹*(∑ c,(T n z.2 c).linear))).trace=∑ c,∑ j : J[l n],K n (c,j)*
      ∑ i,((z.1 i-1)*H n c (i+j) z.2).trace at hTrace
  rw [hTrace,Fintype.sum_prod_type]

end NHBandPoisson
