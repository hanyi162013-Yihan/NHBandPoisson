module

public import NHBandPoisson.CrossoverBulkGaussianPairLag
public import NHBandPoisson.CrossoverBulkQuadraticTraceLimit

/-! The fixed-lag Gaussian limits also hold for any fixed polynomial
of degree two in shifted linear coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Fin.IntCast Fin.CommRing

namespace NHBandPoisson

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem crossoverBulkGaussianCoordinateLag_eq_shifted {l : ℕ} (w : ℕ→ℝ) (W : ℝ)
    (s t : ℤ) (u v : I) (x : Fin (l+1)×I→ℝ) :
    let f := crossoverFilteredCoordinate (finRotate (l+1)).symm (Finset.range (l+1)) w x
    ((∑ i : Fin (l+1),f (i+Int.cast s) u*f (i+Int.cast t) v)/W)=
      crossoverBulkGaussianCoordinateLag w W (Int.cast (t-s) : Fin (l+1)) u v x := by
  intro f
  change (∑ i : Fin (l+1),f (i+Int.cast s) u*f (i+Int.cast t) v)/W=
    (∑ i : Fin (l+1),f i u*f (i+Int.cast (t-s)) v)/W
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Int.cast (-s) : Fin (l+1)))]
  simp only [Equiv.coe_addRight,Int.cast_neg,Int.cast_add,sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero]
  simp only [add_comm (-(Int.cast s : Fin (l+1))) (Int.cast t)]

set_option maxHeartbeats 5400000 in
theorem tendsto_integral_norm_crossoverBulkGaussianQuadraticCombination_sub
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (q W : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hW : Tendsto W atTop atTop)
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (s t : A→ℤ) (u v : A→I) (c : A→ℕ→ℂ) (c₀ : A→ℂ)
    (hc : ∀ a,Tendsto (c a) atTop (𝓝 (c₀ a))) :
    let Sites (n : ℕ) := Fin (l n+1)
    let μ (n : ℕ) := Measure.pi (fun _ : Sites n×I ↦ gaussianReal 0 1)
    let w (n : ℕ) := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight (q n) (l n+1))
    let X (n : ℕ) (x : Sites n×I→ℝ) :=
      crossoverFilteredCoordinate (finRotate (l n+1)).symm (Finset.range (l n+1)) (w n) x
    let a (j : A) := if u j=v j then
      τ*((crossoverScalarARParameter q₀)^(t j-s j).natAbs*crossoverScalarInfiniteVariance q₀) else 0
    Tendsto (fun n ↦ ∫ x,‖(∑ j,c j n*((∑ i : Sites n,
      X n x (i+Int.cast (s j)) (u j)*X n x (i+Int.cast (t j)) (v j))/W n:ℝ))-
      (∑ j,c₀ j*(a j:ℂ))‖ ∂μ n) atTop (𝓝 0) := by
  intro Sites μ w X a
  let U (j : A) (n : ℕ) (x : Sites n×I→ℝ) : ℂ :=
    (crossoverBulkGaussianCoordinateLag (w n) (W n) (Int.cast (t j-s j) : Sites n) (u j) (v j) x:ℝ)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Sites n×I ↦ gaussianReal 0 1))
  have hI (j : A) (n : ℕ) : Integrable (U j n) (μ n) := by
    let d : Sites n := Int.cast (t j-s j)
    let b := crossoverBulkGaussianCoordinateLagMean (w n) (W n) d (u j) (v j)
    let Y := crossoverBulkGaussianCoordinateLag (w n) (W n) d (u j) (v j)
    have hL := (memLp_and_integral_sq_crossoverBulkGaussianCoordinateLag_sub (w n) (W n) d (u j) (v j)).1
    change MemLp (fun x ↦ Y x-b) 2 (μ n) at hL
    have hR : Integrable Y (μ n) := ((hL.integrable (by norm_num)).add (integrable_const b)).congr
      (ae_of_all _ fun x ↦ by change Y x-b+b=Y x; exact sub_add_cancel _ _)
    exact hR.ofReal (𝕜:=ℂ)
  have hL (j : A) : Tendsto (fun n ↦ ∫ x,‖U j n x-(a j:ℂ)‖ ∂μ n) atTop (𝓝 0) := by
    simpa only [U,a,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
      tendsto_integral_abs_crossoverBulkGaussianCoordinateLag_sub hδ hδ₁ hq₀ hq₀' q W hq hW hBulk l hl hτ
        (t j-s j) (u j) (v j)
  have hTerm (j : A) : Tendsto (fun n ↦ ∫ x,‖c j n*U j n x-c₀ j*(a j:ℂ)‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_const_mul_sub μ (U j) (c j) (a j:ℂ) (c₀ j) (hI j) (hc j) (hL j)
  have h := tendsto_integral_norm_finsetSum_sub_const Finset.univ μ
    (fun j n x ↦ c j n*U j n x) (fun j ↦ c₀ j*(a j:ℂ))
    (fun j _ n ↦ (hI j n).const_mul _) (fun j _ ↦ hTerm j)
  refine h.congr fun n ↦ ?_
  apply integral_congr_ae
  filter_upwards with x
  have hEq (j : A) : ((∑ i : Sites n,X n x (i+Int.cast (s j)) (u j)*
      X n x (i+Int.cast (t j)) (v j))/W n)=
      crossoverBulkGaussianCoordinateLag (w n) (W n) (Int.cast (t j-s j) : Sites n) (u j) (v j) x :=
    crossoverBulkGaussianCoordinateLag_eq_shifted (w n) (W n) (s j) (t j) (u j) (v j) x
  simp only [hEq,U]

end NHBandPoisson
