module

public import NHBandPoisson.PlanarLocalVariationLimit

/-! Total variation convergence passes to an unbounded nonnegative
observable when its squares have uniformly bounded means. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_sq_and_tendsto_integral_of_tvDist_of_square_bound
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) (ν : Measure X) [∀ n,IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hTV : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0))
    {f : X→ℝ} (hf : Measurable f) (hf₀ : ∀ x,0≤f x)
    (hI : ∀ n,Integrable (fun x ↦ f x^2) (μ n)) {C : ℝ}
    (hBound : ∀ n,(∫ x,f x^2 ∂μ n)≤C) :
    Integrable (fun x ↦ f x^2) ν ∧ (∫ x,f x^2 ∂ν)≤C ∧
      Tendsto (fun n ↦ ∫ x,f x ∂μ n) atTop (𝓝 (∫ x,f x ∂ν)) := by
  let g (x : X) := f x^2
  have hg : Measurable g := hf.pow_const 2
  have hg₀ (x : X) : 0≤g x := sq_nonneg _
  let G (m : ℕ) (x : X) := min (g x) m
  have hG (m : ℕ) : Measurable (G m) := hg.min measurable_const
  have hG₀ (m : ℕ) (x : X) : 0≤G m x := le_min (hg₀ x) (Nat.cast_nonneg _)
  have hGB (m : ℕ) (x : X) : |G m x|≤m := by
    rw [abs_of_nonneg (hG₀ m x)]
    exact min_le_right _ _
  have hC : 0≤C := (integral_nonneg hg₀).trans (hBound 0)
  have hM (m : ℕ) : (∫ x,G m x ∂ν)≤C := by
    apply le_of_tendsto (tendsto_integral_of_tvDist_tendsto_zero μ ν hTV (hG m) (hGB m))
    exact .of_forall fun n ↦ (integral_mono
      (Integrable.of_bound (hG m).aestronglyMeasurable _ (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hGB m x)) (hI n) (fun x ↦ min_le_left _ _)).trans (hBound n)
  have hL : (∫⁻ x,ENNReal.ofReal (g x) ∂ν)≤ENNReal.ofReal C := by
    have hEQ (x : X) : (⨆ m : ℕ,ENNReal.ofReal (G m x))=ENNReal.ofReal (g x) := by
      obtain ⟨m,hm⟩ := exists_nat_ge (g x)
      refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      exact (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (G m x)) m).trans_eq'
        (congrArg ENNReal.ofReal (min_eq_left hm))
    simp_rw [← hEQ]
    rw [lintegral_iSup (fun m ↦ (hG m).ennreal_ofReal)
      (fun _ _ h x ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))]
    apply iSup_le
    intro m
    have hInt : Integrable (G m) ν := Integrable.of_bound (hG m).aestronglyMeasurable _
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hGB m x)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall (hG₀ m))]
    exact ENNReal.ofReal_le_ofReal (hM m)
  have hIg : Integrable g ν := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
    (.of_forall hg₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
  have hBν : (∫ x,g x ∂ν)≤C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIg (.of_forall hg₀)] at hL
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hL
  refine ⟨hIg,hBν,?_⟩
  have hInt (ρ : Measure X) [IsFiniteMeasure ρ] (hgρ : Integrable g ρ) : Integrable f ρ :=
    ((integrable_const 1).add hgρ).mono' hf.aestronglyMeasurable
      (.of_forall fun x ↦ by
        change ‖f x‖≤1+f x^2
        rw [Real.norm_of_nonneg (hf₀ x)]
        nlinarith [sq_nonneg (f x-1)])
  have hTail (ρ : Measure X) [IsFiniteMeasure ρ] (hgρ : Integrable g ρ)
      (hBρ : (∫ x,g x ∂ρ)≤C) {R : ℝ} (hR : 0<R) :
      |(∫ x,f x ∂ρ)-(∫ x,min (f x) R ∂ρ)|≤C/R := by
    have hIcut : Integrable (fun x ↦ min (f x) R) ρ := Integrable.of_bound
      (hf.min measurable_const).aestronglyMeasurable R (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (hf₀ x) hR.le)]; exact min_le_right _ _)
    rw [← integral_sub (hInt ρ hgρ) hIcut]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ x,g x/R ∂ρ := by
        apply integral_mono ((hInt ρ hgρ).sub hIcut).abs (hgρ.div_const R)
        intro x
        change |f x-min (f x) R|≤g x/R
        rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        by_cases hx : f x≤R
        · rw [min_eq_left hx,sub_self]
          exact div_nonneg (hg₀ x) hR.le
        · rw [min_eq_right (le_of_not_ge hx)]
          apply (le_div_iff₀ hR).mpr
          unfold g
          nlinarith [mul_nonneg (hf₀ x) (sub_nonneg.mpr (le_of_not_ge hx))]
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hBρ hR.le
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hCinv : Tendsto (fun R : ℝ ↦ C/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C
  obtain ⟨R,hR,hSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hCinv.eventually_lt_const (show (0:ℝ)<ε/3 by positivity))).exists
  have hcut := tendsto_integral_of_tvDist_tendsto_zero μ ν hTV (hf.min measurable_const) (M:=R) (fun x ↦ by
    rw [abs_of_nonneg (le_min (hf₀ x) hR.le)]
    exact min_le_right _ _)
  filter_upwards [Metric.tendsto_nhds.1 hcut (ε/3) (by positivity)] with n hn
  have hn₁ := hTail (μ n) (hI n) (hBound n) hR
  have hn₂ := hTail ν hIg hBν hR
  let a := ∫ x,f x ∂μ n
  let b := ∫ x,min (f x) R ∂μ n
  let c := ∫ x,min (f x) R ∂ν
  let d := ∫ x,f x ∂ν
  change dist b c<ε/3 at hn
  change |a-b|≤C/R at hn₁
  change |d-c|≤C/R at hn₂
  change dist a d<ε
  rw [Real.dist_eq] at hn ⊢
  calc
    _ ≤ |a-b|+|b-d| := abs_sub_le _ _ _
    _ ≤ |a-b|+(|b-c|+|c-d|) := add_le_add_right (abs_sub_le b c d) _
    _ < _ := by rw [abs_sub_comm c d]; linarith only [hn,hn₁,hn₂,hSmall]

end NHBandPoisson
