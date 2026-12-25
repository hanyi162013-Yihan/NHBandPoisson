module

public import NHBandPoisson.CrossoverBulkWishartMixedLag
public import NHBandPoisson.CrossoverReferenceIntegralConvergence

/-! A mixed quadratic trace against an independent array of centered
Wishart matrices vanishes for every bounded-energy comparison field. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private def bulkComplexComponent (b : Bool) (z : ℂ) : ℝ :=
  if b then z.im else z.re

private def bulkComplexComponentFactor (b : Bool) : ℂ := if b then Complex.I else 1

private theorem sum_bulkComplexComponent (z : ℂ) :
    (∑ b : Bool,bulkComplexComponentFactor b*(bulkComplexComponent b z:ℂ))=z := by
  simp only [Fintype.sum_bool,bulkComplexComponent,bulkComplexComponentFactor,ite_true,
    Bool.false_eq_true,ite_false,one_mul]
  rw [add_comm,mul_comm Complex.I]
  exact Complex.re_add_im z

set_option maxHeartbeats 4900000 in
theorem tendsto_integral_norm_crossoverWishart_mixed_matrix_trace
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (H : ∀ n,Fin (l n+1)→Ω n→M)
    (hH : ∀ n i s t (b : Bool),MemLp (fun x ↦ if b then (H n i x s t).im else (H n i x s t).re) 2 (ν n))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,∀ s t (b : Bool),
      (∑ i,∫ x,(if b then (H n i x s t).im else (H n i x s t).re)^2 ∂ν n)≤B) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    Tendsto (fun n ↦ ∫ z,‖∑ i,((z.1 i-1)*H n i z.2).trace‖ ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  intro W μ
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let Sites (n : ℕ) := Fin (l n+1)
  let Ξ (n : ℕ) := (Sites n→M)×Ω n
  let ρ (n : ℕ) := (μ n).prod (ν n)
  let I := (F×F)×(Bool×Bool)
  let c (p : I) := bulkComplexComponentFactor p.2.1*bulkComplexComponentFactor p.2.2
  let X (p : I) := crossoverWishartCenteredEntry p.2.1 p.1.1 p.1.2
  let Y (p : I) (n : ℕ) (i : Sites n) (x : Ω n) := bulkComplexComponent p.2.2 (H n i x p.1.2 p.1.1)
  let f (p : I) (n : ℕ) (z : Ξ n) := (∑ i,X p (z.1 i)*Y p n i z.2:ℝ)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Sites n ↦ η n))
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure ((_ : Measure _).prod _))
  have hY (p : I) (n : ℕ) (i : Sites n) : MemLp (Y p n i) 2 (ν n) := hH n i p.1.2 p.1.1 p.2.2
  have hL (p : I) : Tendsto (fun n ↦ ∫ z,|f p n z| ∂ρ n) atTop (𝓝 0) :=
    tendsto_integral_abs_crossoverWishart_mixed_coordinates r l hr p.2.1 p.1.1 p.1.2 ν (Y p)
      (hY p) (hEnergy.mono fun n hn ↦ hn p.1.2 p.1.1 p.2.2)
  have hI (p : I) (n : ℕ) : Integrable (f p n) (ρ n) := by
    apply integrable_finsetSum
    intro i _
    have h := (integrable_and_integral_crossoverWishartCenteredEntry_moments (r n) p.2.1 p.1.1 p.1.2).1
    have he := measurePreserving_eval (fun _ : Sites n ↦ η n) i
    exact (he.integrable_comp_of_integrable h).smul_prod ((hY p n i).integrable (by norm_num))
  have hFL (p : I) : Tendsto (fun n ↦ ∫ z,‖c p*(f p n z:ℂ)-0‖ ∂ρ n) atTop (𝓝 0) := by
    have h := (hL p).const_mul ‖c p‖
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,integral_const_mul]
  have h := tendsto_integral_norm_finsetSum_sub_const Finset.univ ρ
    (fun p n z ↦ c p*(f p n z:ℂ)) (fun _ ↦ 0)
    (fun p _ n ↦ ((hI p n).ofReal (𝕜:=ℂ)).const_mul _) (fun p _ ↦ hFL p)
  simp only [Finset.sum_const_zero,sub_zero] at h
  refine h.congr fun n ↦ ?_
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  have hEntry (i : Sites n) (s t : F) :
      (z.1 i-1) s t*H n i z.2 t s=
        ∑ b : Bool×Bool, c ((s,t),b)*((X ((s,t),b) (z.1 i)*Y ((s,t),b) n i z.2:ℝ):ℂ) := by
    conv_lhs =>
      rw [← sum_bulkComplexComponent ((z.1 i-1) s t),← sum_bulkComplexComponent (H n i z.2 t s)]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hX (b' : Bool) : bulkComplexComponent b' ((z.1 i-1) s t)=
        crossoverWishartCenteredEntry b' s t (z.1 i) := rfl
    simp only [c,X,Y,Complex.ofReal_mul,hX]
    ring
  change (∑ p : I,c p*(f p n z:ℂ))=∑ i,((z.1 i-1)*H n i z.2).trace
  simp only [f,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [I,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simpa only [Fintype.sum_prod_type] using (hEntry i s t).symm

end NHBandPoisson
