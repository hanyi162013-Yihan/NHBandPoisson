module

public import NHBandPoisson.CrossoverBulkRadialTraceSplit
public import NHBandPoisson.CrossoverBulkWishartTraceLag
public import NHBandPoisson.CrossoverCyclicLagMeanTransfer
public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay

/-! The pure radial part of the physical scalar log determinant
converges to the zero-lag Wishart variance times the flat kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Kronecker Fin.IntCast Fin.CommRing

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 6100000 in
theorem tendsto_integral_norm_crossoverBulkRadialTrace_sub
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    let G (n : ℕ) := ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:P)
    let z := (k:ℂ)*crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ 0 0 0*
      (τ*crossoverWishartRadialVariance k:ℝ)
    Tendsto (fun n ↦ ∫ S,‖(( (G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ S i-1))^2).trace-z‖
      ∂μ n) atTop (𝓝 0) := by
  intro W μ G z
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let K (n : ℕ) := crossoverRankOneRegularTraceLagCoefficient (l n) (a n) 0 0
  let K₀ := crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ 0 0
  let u := τ*crossoverWishartRadialVariance k
  let U₀ (j : ℤ) : ℂ := if j=0 then (u:ℂ) else 0
  let U (n : ℕ) (j : J[l n]) (S : J[l n]→M) : ℂ := (crossoverWishartCenteredTraceLag j S:ℝ)
  let B := 20*(k:ℝ)^2*(‖τ‖+1)+‖(u:ℂ)‖
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨C,b,hC,hb,hb₁,hDecay⟩ := exists_crossoverRankOneRegularTraceLagCoefficient_geometric hδ
  have hSum := tendsto_integral_norm_crossoverCyclicLagSum_sub μ l hl K K₀ U U₀
    (C:=C) (r:=b) (B:=B) ?_ hC.le hb.le hb₁ hB ?_ ?_ ?_ ?_ ?_
  · have h₀ : (∑' j : ℤ,K₀ j*U₀ j)=K₀ 0*(u:ℂ) := by
      rw [tsum_eq_single 0]
      · simp only [U₀,ite_true]
      · intro j hj
        simp only [U₀,ite_eq_right hj,mul_zero]
    rw [h₀] at hSum
    have h := hSum.const_mul ‖(k:ℂ)‖
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hBulk] with n hn
    rw [← integral_const_mul]
    apply integral_congr_ae
    have hHerm : ∀ᵐ S ∂μ n,∀ i,(S i).IsHermitian := ae_all_iff.2 fun i ↦
      (measurePreserving_eval (fun _ : J[l n] ↦ η n) i).quasiMeasurePreserving.ae
        (ae_ginibreScaledWishartLaw_isHermitian (W n) (r n+1) k)
    filter_upwards [hHerm] with S hS
    have hD (i j : J[l n]) : (((S i-1)*(S j-1)).trace.re:ℂ)=((S i-1)*(S j-1)).trace :=
      ginibreHermitian_trace_mul_eq_ofReal_re ((hS i).sub Matrix.isHermitian_one)
        ((hS j).sub Matrix.isHermitian_one)
    have hJ (j : J[l n]) : U n j S=∑ i,((S i-1)*(S (i+j)-1)).trace := by
      change ((∑ i,((S i-1)*(S (i+j)-1)).trace.re:ℝ):ℂ)=_
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hD i (i+j)
    have hUnit := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    change ‖(k:ℂ)‖*‖(∑ j,K n j*U n j S)-K₀ 0*(u:ℂ)‖=
      ‖(((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ S i-1))^2).trace-z‖
    rw [← norm_mul,trace_sq_crossoverBulkRadialLinearPatch (a n) hUnit]
    simp only [hJ,z,K,K₀,u,← mul_assoc,mul_sub]
  · exact Eventually.of_forall fun n j ↦
      ((integrable_and_integral_abs_crossoverWishartCenteredTraceLag_le (r n) j).1.ofReal (𝕜:=ℂ))
  · filter_upwards [hBulk,hl.eventually_ge_atTop 2] with n hn hL j
    exact hDecay (l n) (by omega) (a n) hn 0 0 j
  · have hAspect : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)/W n≤‖τ‖+1 :=
      hτ.eventually_le_const ((le_abs_self τ).trans_lt (lt_add_one _))
    filter_upwards [hAspect] with n hn j
    change (∫ S,‖(crossoverWishartCenteredTraceLag j S:ℂ)‖ ∂μ n)≤B
    simp only [Complex.norm_real,Real.norm_eq_abs]
    refine (integrable_and_integral_abs_crossoverWishartCenteredTraceLag_le (r n) j).2.trans ?_
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro j
    by_cases hj : j=0
    · simp only [U₀,hj,ite_true,B]
      exact le_add_of_nonneg_left (by positivity)
    · simp only [U₀,ite_eq_right hj,norm_zero]
      exact hB
  · exact tendsto_crossoverRankOneRegularTraceLagCoefficient hδ hδ₁ a a₀ ha hA hBulk l hl 0 0
  · intro j
    have h := tendsto_integral_abs_crossoverWishartCenteredTraceLag_sub (k:=k) r l hr hl hτ j
    have hU : U₀ j=((if j=0 then u else 0:ℝ):ℂ) := by by_cases hj : j=0 <;> simp [U₀,hj]
    simpa only [U,hU,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,u] using h

end NHBandPoisson
