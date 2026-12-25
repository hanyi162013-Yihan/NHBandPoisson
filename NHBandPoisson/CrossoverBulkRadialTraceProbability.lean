module

public import NHBandPoisson.CrossoverBulkRadialTraceLimit
public import NHBandPoisson.CrossoverBulkTraceProbability

/-! The integrable Wishart lag readouts turn the radial mean estimate
into convergence in probability on the physical radial reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 5000000 in
theorem integrable_crossoverBulkRadialTrace
    (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (r : ℕ) :
    let W := ((r+1:ℕ):ℝ)
    let η := ginibreScaledWishartLaw W (r+1) k
    let μ := Measure.pi (fun _ : J[l] ↦ η)
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    Integrable (fun S : J[l]→M ↦ ((G⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ S i-1))^2).trace) μ := by
  intro W η μ G
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : J[l] ↦ η))
  have hH : ∀ᵐ S ∂μ,∀ i,(S i).IsHermitian := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : J[l] ↦ η) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian W (r+1) k)
  let X (j : J[l]) (S : J[l]→M) := (crossoverWishartCenteredTraceLag j S:ℂ)
  let K := crossoverRankOneRegularTraceLagCoefficient l a 0 0
  have hX (j : J[l]) : Integrable (X j) μ :=
    (integrable_and_integral_abs_crossoverWishartCenteredTraceLag_le r j).1.ofReal (𝕜:=ℂ)
  have hU : Integrable (fun S ↦ (k:ℂ)*∑ j,K j*X j S) μ :=
    (integrable_finsetSum _ fun j _ ↦ (hX j).const_mul _).const_mul _
  refine hU.congr ?_
  filter_upwards [hH] with S hS
  have hEntry (i j : J[l]) : (((S i-1)*(S j-1)).trace.re:ℂ)=((S i-1)*(S j-1)).trace :=
    ginibreHermitian_trace_mul_eq_ofReal_re ((hS i).sub Matrix.isHermitian_one) ((hS j).sub Matrix.isHermitian_one)
  have hLag (j : J[l]) : X j S=∑ i,((S i-1)*(S (i+j)-1)).trace := by
    change ((∑ i,((S i-1)*(S (i+j)-1)).trace.re:ℝ):ℂ)=_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hEntry i (i+j)
  rw [trace_sq_crossoverBulkRadialLinearPatch (a:=a) hA]
  simp only [hLag,K]

set_option maxHeartbeats 4200000 in
theorem tendsto_measureReal_crossoverBulkRadialTrace_sub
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
    ∀ e>0,Tendsto (fun n ↦ (μ n).real {S |
      e<‖(((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ S i-1))^2).trace-z‖}) atTop (𝓝 0) := by
  intro W μ G z
  let Ξ (n : ℕ) := J[l n]→M
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let Q (n : ℕ) (S : Ξ n) : ℂ :=
    (((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ S i-1))^2).trace
  have hMean : Tendsto (fun n ↦ ∫ S,‖Q n S-z‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverBulkRadialTrace_sub (k:=k) hδ hδ₁ a a₀ ha hA hBulk r l hr hl hτ
  have hI : ∀ᶠ n in atTop, Integrable (fun S ↦ ‖Q n S-z‖) (μ n) := by
    filter_upwards [hBulk] with n hn
    have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    have hQ : Integrable (Q n) (μ n) := integrable_crossoverBulkRadialTrace (k:=k) (l:=l n) (a n) hInv (r n)
    exact (hQ.sub (integrable_const z)).norm
  exact tendsto_measureReal_norm_of_tendsto_integral_norm (Ω:=Ξ) (E:=ℂ) μ
    (fun n S ↦ Q n S-z) hI hMean

end NHBandPoisson
