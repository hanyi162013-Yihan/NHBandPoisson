module

public import NHBandPoisson.CrossoverBulkWishartMixedMatrix

/-! A uniformly summable lag kernel preserves the vanishing mixed
Wishart trace. The bound is uniform over every moving cyclic lag. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Fin.CommRing

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem integrable_comp_complex_of_integrable_components
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω→ℂ)
    (hre : Integrable (fun x ↦ (f x).re) μ) (him : Integrable (fun x ↦ (f x).im) μ) :
    Integrable f μ := by
  have h := (hre.ofReal (𝕜:=ℂ)).add ((him.ofReal (𝕜:=ℂ)).mul_const Complex.I)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  change (((f x).re:ℂ)+((f x).im:ℂ)*Complex.I)=f x
  exact Complex.re_add_im (f x)

set_option maxHeartbeats 6800000 in
theorem tendsto_integral_norm_crossoverWishart_weighted_mixedLagSum
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    {A : Type*} [Fintype A] [Nonempty A]
    (H : ∀ n,A→Fin (l n+1)→Ω n→M)
    (hH : ∀ n (a : A) i s t (b : Bool),
      MemLp (fun x ↦ if b then (H n a i x s t).im else (H n a i x s t).re) 2 (ν n))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,∀ (a : A) s t (b : Bool),
      (∑ i,∫ x,(if b then (H n a i x s t).im else (H n a i x s t).re)^2 ∂ν n)≤B)
    (C : ∀ n,A×Fin (l n+1)→ℂ) {K : ℝ}
    (hSum : ∀ᶠ n in atTop,(∑ p,‖C n p‖)≤K) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    Tendsto (fun n ↦ ∫ z,‖∑ p,C n p*∑ i,((z.1 i-1)*H n p.1 (i+p.2) z.2).trace‖
      ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  intro W μ
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let Sites (n : ℕ) := Fin (l n+1)
  let Indices (n : ℕ) := A×Sites n
  let Ξ (n : ℕ) := (Sites n→M)×Ω n
  let ρ (n : ℕ) := (μ n).prod (ν n)
  let Z (n : ℕ) (p : Indices n) (z : Ξ n) := ∑ i,((z.1 i-1)*H n p.1 (i+p.2) z.2).trace
  let S (n : ℕ) (p : Indices n) := ∫ z,‖Z n p z‖ ∂ρ n
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Sites n ↦ η n))
  have hR (n : ℕ) (s t : F) : Integrable (fun A : M ↦ (A-1) s t) (η n) := by
    apply integrable_comp_complex_of_integrable_components
    · exact (integrable_and_integral_crossoverWishartCenteredEntry_moments (r n) false s t).1
    · exact (integrable_and_integral_crossoverWishartCenteredEntry_moments (r n) true s t).1
  have hHC (n : ℕ) (a : A) (i : Sites n) (s t : F) : Integrable (fun x ↦ H n a i x s t) (ν n) := by
    apply integrable_comp_complex_of_integrable_components
    · exact (hH n a i s t false).integrable (by norm_num)
    · exact (hH n a i s t true).integrable (by norm_num)
  have hI (n : ℕ) (p : Indices n) : Integrable (Z n p) (ρ n) := by
    simp only [Z,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro s _
    apply integrable_finsetSum
    intro t _
    have hm := measurePreserving_eval (fun _ : Sites n ↦ η n) i
    exact (hm.integrable_comp_of_integrable (hR n s t)).smul_prod (hHC n p.1 (i+p.2) t s)
  have hMax (n : ℕ) : ∃ j : Indices n,∀ p : Indices n,S n p≤S n j := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Indices n)) (S n) Finset.univ_nonempty
    exact ⟨j,fun p ↦ hj p (Finset.mem_univ _)⟩
  choose j hJ using hMax
  have hJLimit : Tendsto (fun n ↦ S n (j n)) atTop (𝓝 0) := by
    apply tendsto_integral_norm_crossoverWishart_mixed_matrix_trace r l hr ν
      (fun n i x ↦ H n (j n).1 (i+(j n).2) x) (fun n i s t b ↦ hH n (j n).1 (i+(j n).2) s t b)
    filter_upwards [hEnergy] with n hn s t b
    let g (i : Sites n) := ∫ x,(if b then (H n (j n).1 i x s t).im else (H n (j n).1 i x s t).re)^2 ∂ν n
    exact (Equiv.sum_comp (Equiv.addRight (j n).2) g).le.trans (hn (j n).1 s t b)
  have h := hJLimit.const_mul K
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [hSum] with n hn
  change (∫ z,‖∑ p,C n p*Z n p z‖ ∂ρ n)≤K*S n (j n)
  have hL (p : Indices n) : Integrable (fun z ↦ ‖C n p‖*‖Z n p z‖) (ρ n) :=
    (hI n p).norm.const_mul _
  calc
    _ ≤ ∫ z,∑ p,‖C n p‖*‖Z n p z‖ ∂ρ n := by
      refine integral_mono (integrable_finsetSum _ (fun p _ ↦ (hI n p).const_mul _)).norm
        (integrable_finsetSum _ fun p _ ↦ hL p) (fun z ↦ ?_)
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun p ↦ C n p*Z n p z)
    _ = ∑ p,‖C n p‖*S n p := by
      rw [integral_finsetSum _ (fun p _ ↦ hL p)]
      simp only [integral_const_mul,S]
      rfl
    _ ≤ ∑ p,‖C n p‖*S n (j n) := Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (hJ n p) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hn (integral_nonneg fun _ ↦ norm_nonneg _)

end NHBandPoisson
