module

public import NHBandPoisson.CrossoverBulkQuadraticTraceLimit

/-! A finite linear combination of shifted empirical lags preserves
the fixed-lag mean limit and the uniform first-moment bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]

theorem exists_tendsto_integral_norm_crossoverBulkLagLinearReadout
    {I : Type*} [Fintype I] (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (l : ℕ→ℕ) (X : ∀ n,Fin (l n+1)→Ω n→ℂ) (x₀ : ℤ→ℂ)
    {B : ℝ} (hB : 0≤B)
    (hI : ∀ᶠ n in atTop,∀ j,Integrable (X n j) (μ n) ∧ (∫ x,‖X n j x‖ ∂μ n)≤B)
    (hX : ∀ j : ℤ,Tendsto (fun n ↦ ∫ x,‖X n (Int.cast j) x-x₀ j‖ ∂μ n) atTop (𝓝 0))
    {B₀ : ℝ} (hB₀ : 0≤B₀) (hX₀ : ∀ j,‖x₀ j‖≤B₀)
    (w : ℕ→I→ℂ) (w₀ : I→ℂ) (hw : ∀ i,Tendsto (fun n ↦ w n i) atTop (𝓝 (w₀ i)))
    (s : I→ℤ) :
    let R (n : ℕ) (j : Fin (l n+1)) (x : Ω n) := ∑ i,w n i*X n (j+Int.cast (s i)) x
    let R₀ (j : ℤ) := ∑ i,w₀ i*x₀ (j+s i)
    ∃ C : ℝ,0≤C ∧
      (∀ᶠ n in atTop,∀ j,Integrable (R n j) (μ n) ∧ (∫ x,‖R n j x‖ ∂μ n)≤C) ∧
      (∀ j,‖R₀ j‖≤C) ∧
      ∀ j : ℤ,Tendsto (fun n ↦ ∫ x,‖R n (Int.cast j) x-R₀ j‖ ∂μ n) atTop (𝓝 0) := by
  intro R R₀
  let C := (∑ i,(‖w₀ i‖+1))*(B+B₀)
  have hC : 0≤C := by unfold C; positivity
  have hW : ∀ᶠ n in atTop,∀ i,‖w n i‖≤‖w₀ i‖+1 := by
    have h := (eventually_all_finset (Finset.univ : Finset I)).mpr
      (fun i _ ↦ (hw i).norm.eventually_le_const (lt_add_one _))
    simpa only [Finset.mem_univ,true_implies] using h
  refine ⟨C,hC,?_,?_,?_⟩
  · filter_upwards [hI,hW] with n hn hWn j
    have hR : Integrable (R n j) (μ n) :=
      integrable_finsetSum _ fun i _ ↦ (hn _).1.const_mul _
    have hS : Integrable (fun x ↦ ∑ i,‖w n i‖*‖X n (j+Int.cast (s i)) x‖) (μ n) :=
      integrable_finsetSum _ fun i _ ↦ (hn _).1.norm.const_mul _
    refine ⟨hR,(integral_mono hR.norm hS (fun x ↦ ?_)).trans ?_⟩
    · simpa only [R,norm_mul] using norm_sum_le Finset.univ
        (fun i ↦ w n i*X n (j+Int.cast (s i)) x)
    · rw [integral_finsetSum _ (fun i _ ↦ (hn (j+Int.cast (s i))).1.norm.const_mul _)]
      simp only [integral_const_mul]
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul (hWn i)
        ((hn _).2.trans (le_add_of_nonneg_right hB₀)) (integral_nonneg (fun _ ↦ norm_nonneg _))
        (by positivity))
  · intro j
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,C,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (le_add_of_nonneg_right zero_le_one)
      ((hX₀ _).trans (le_add_of_nonneg_left hB)) (norm_nonneg _) (by positivity)
  · intro j
    let F (i : I) (n : ℕ) (x : Ω n) := w n i*X n (Int.cast (j+s i)) x
    let G (i : I) := w₀ i*x₀ (j+s i)
    have hIF : ∀ᶠ n in atTop,∀ i∈(Finset.univ : Finset I),Integrable (F i n) (μ n) :=
      hI.mono fun _ hn i _ ↦ (hn _).1.const_mul _
    have hG (i : I) : Tendsto (fun n ↦ ∫ x,‖F i n x-G i‖ ∂μ n) atTop (𝓝 0) :=
      tendsto_integral_norm_const_mul_sub_of_eventually_integrable μ _ _ _ _
        (hI.mono fun _ hn ↦ (hn _).1) (hw i) (hX (j+s i))
    simpa only [F,G,R,R₀,Int.cast_add] using
      tendsto_integral_norm_finsetSum_sub_const_of_eventually_integrable Finset.univ μ F G hIF (fun i _ ↦ hG i)

end NHBandPoisson
