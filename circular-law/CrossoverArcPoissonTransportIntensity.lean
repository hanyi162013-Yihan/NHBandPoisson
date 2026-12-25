module

public import CrossoverArcPoissonCombinedIntensity
public import NHBandPoisson.CrossoverArcShiftedCountTransport

/-! Convert the integrated disk-intensity estimates to the intensity
terms of the count-vector transport bound. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

private theorem integrable_crossoverWindowIntegral_pow (σ : Measure Ω) [IsFiniteMeasure σ]
    {D : Set ℂ} (hD : IsCompact D) {g : Ω × ℂ → ℝ} (hg : Measurable g)
    {K : ℝ} (hBound : ∀ p,‖g p‖≤K) (n : ℕ) :
    Integrable (fun X ↦ (∫ u in D,g (X,u))^n) σ := by
  let μ := (volume : Measure ℂ).restrict D
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hG : Measurable (fun X ↦ ∫ u,g (X,u) ∂μ) := hg.stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const ((K*μ.real univ)^n)).mono' (hG.pow_const n).aestronglyMeasurable
    (ae_of_all _ fun X ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le_const (ae_of_all _ fun u ↦ hBound (X,u))) n

theorem lintegral_crossoverArcIntensitySquares_eq (σ : Measure Ω) [IsFiniteMeasure σ]
    {D : Set ℂ} (hD : IsCompact D) (f : J → Ω × ℂ → ℝ) (hf : ∀ j,Measurable (f j))
    (K : J → ℝ) (hBound : ∀ j p,‖f j p‖≤K j) :
    (∫⁻ X,ENNReal.ofReal (∑ j,(∫ u in D,f j (X,u))^2) ∂σ) =
      ENNReal.ofReal (∑ j,∫ X,(∫ u in D,f j (X,u))^2 ∂σ) := by
  have hI (j : J) : Integrable (fun X ↦ (∫ u in D,f j (X,u))^2) σ :=
    integrable_crossoverWindowIntegral_pow σ hD (hf j) (hBound j) 2
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun j _ ↦ hI j))
      (ae_of_all _ fun X ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg (∫ u in D,f j (X,u)))),
    integral_finsetSum _ (fun j _ ↦ hI j)]

theorem lintegral_crossoverArcIntensityRateMismatch_le (σ : Measure Ω) [IsFiniteMeasure σ]
    {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (f : J → Ω × ℂ → ℝ) (hf : ∀ j,Measurable (f j)) (K : J → ℝ)
    (hBound : ∀ j p,‖f j p‖≤K j)
    (c : ℝ) (ν : I → ℝ≥0) (hν : ∀ i,(ν i:ℝ)=volume.real (D i)*c) :
    (∫⁻ X,ENNReal.ofReal (∑ i,|(∑ j,∫ u in D i,f j (X,u))-(ν i:ℝ)|) ∂σ)≤
      ENNReal.ofReal (∫ X,(∫ (u : ℂ) in (⋃ i,D i),|(∑ j,f j (X,u))-c|) ∂σ) := by
  let G (p : Ω × ℂ) := (∑ j,f j p)-c
  let C := (∑ j,K j)+|c|
  have hG : Measurable G := (Finset.measurable_fun_sum _ (fun j _ ↦ hf j)).sub_const c
  have hBoundG (p : Ω × ℂ) : ‖G p‖≤C := by
    simp only [G,C,Real.norm_eq_abs]
    calc
      _ ≤ |∑ j,f j p|+|c| := abs_sub _ _
      _ ≤ (∑ j,|f j p|)+|c| := add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ _ := add_le_add_left (Finset.sum_le_sum fun j _ ↦ by simpa only [Real.norm_eq_abs] using hBound j p) _
  have hSlice (X : Ω) (i : I) (g : Ω × ℂ → ℝ) (hg : Measurable g)
      (B : ℝ) (hB : ∀ p,‖g p‖≤B) : IntegrableOn (fun u ↦ g (X,u)) (D i) volume := by
    let μD := (volume : Measure ℂ).restrict (D i)
    have : IsFiniteMeasure μD := ⟨by rw [Measure.restrict_apply_univ]; exact (hD i).measure_lt_top⟩
    exact (integrable_const B).mono'
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ hB (X,u))
  have hAbs (X : Ω) (i : I) : IntegrableOn (fun u ↦ |G (X,u)|) (D i) volume := by
    refine hSlice X i (fun p ↦ |G p|) hG.abs C (fun p ↦ ?_)
    simpa only [Real.norm_eq_abs,abs_abs] using hBoundG p
  have hP (X : Ω) (i : I) :
      |(∑ j,∫ u in D i,f j (X,u))-(ν i:ℝ)|≤∫ u in D i,|G (X,u)| := by
    let μD := (volume : Measure ℂ).restrict (D i)
    have : IsFiniteMeasure μD := ⟨by rw [Measure.restrict_apply_univ]; exact (hD i).measure_lt_top⟩
    have hF j : Integrable (fun u ↦ f j (X,u)) μD := hSlice X i _ (hf j) _ (hBound j)
    have hInt : Integrable (fun u ↦ ∑ j,f j (X,u)) μD :=
      integrable_finsetSum _ (fun j _ ↦ hF j)
    have hConst : (∫ _ in D i,c)=volume.real (D i)*c := by
      rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
      rfl
    rw [hν,← hConst,← integral_finsetSum _ (fun j _ ↦ hF j),← integral_sub hInt (integrable_const _)]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μD) (fun u ↦ G (X,u)))
  have hU : IsCompact (⋃ i,D i) := isCompact_iUnion hD
  have hGI : Integrable (fun X ↦ ∫ (u : ℂ) in (⋃ i,D i),|G (X,u)|) σ := by
    have hB (p : Ω × ℂ) : ‖|G p|‖≤C := by simpa only [Real.norm_eq_abs,abs_abs] using hBoundG p
    simpa only [pow_one] using integrable_crossoverWindowIntegral_pow σ hU hG.abs hB 1
  change _≤ENNReal.ofReal (∫ X,(∫ (u : ℂ) in (⋃ i,D i),|G (X,u)|) ∂σ)
  rw [ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ fun X ↦ integral_nonneg (fun _ ↦ abs_nonneg _))]
  apply lintegral_mono
  intro X
  apply ENNReal.ofReal_le_ofReal
  rw [integral_iUnion_fintype (fun i ↦ (hD i).measurableSet) hDis (hAbs X)]
  exact Finset.sum_le_sum fun i _ ↦ hP X i

end NHBandPoisson
