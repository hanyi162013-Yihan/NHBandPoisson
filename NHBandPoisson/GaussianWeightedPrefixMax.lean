module

public import NHBandPoisson.GaussianWeightedPrefixPath
public import NHBandPoisson.UnitDyadicGaussianNormTail
public import NHBandPoisson.GaussianTailEvenMoments

/-! Dyadic chaining bounds the maximum of weighted Gaussian prefixes
at the same scale as a single terminal weighted sum. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {ℓ : ℕ}

theorem measureReal_norm_gaussianWeightedPrefixPath_gt_le
    {v : ℝ≥0} {S : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hS : S.PosSemidef)
    (hCov : ((v : ℝ) • 1 - S).PosSemidef) (b : Fin ℓ → ℝ)
    {A : ℝ} (hb : ∀ i, |b i| ≤ A)
    (hScale : (v : ℝ) * A^2 * (ℓ : ℝ) ≤ 1) {r : ℝ} (hr : 64 ≤ r) :
    (multivariateGaussian 0 S).real {x | r < ‖gaussianWeightedPrefixPath b x‖} ≤
      12 * Real.exp (-(1/64) * r^2) := by
  let μ := multivariateGaussian 0 S
  let T := gaussianWeightedPrefixPath b
  let P := μ.map T
  have hT : Measurable T := T.continuous.measurable
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr
    inferInstance
  have hPush (s t : unitInterval) {τ : ℝ≥0} (hτ : dist t s ≤ τ) :
      HasSubgaussianMGF (fun f : C(unitInterval, ℝ) ↦ f t - f s) τ P := by
    have hBound : (v : ℝ) * A^2 * (ℓ : ℝ) * dist t s ≤ τ :=
      (mul_le_mul_of_nonneg_right hScale dist_nonneg).trans (by simpa only [one_mul] using hτ)
    have h := hasSubgaussianMGF_gaussianWeightedPrefixPath_sub hS hCov b hb s t hBound
    refine ⟨?_, ?_⟩
    · intro a
      have ha : Measurable (fun f : C(unitInterval, ℝ) ↦ Real.exp (a * (f t-f s))) := by fun_prop
      rw [integrable_map_measure ha.aestronglyMeasurable hT.aemeasurable]
      exact h.integrable_exp_mul a
    · intro a
      have ha : Measurable (fun f : C(unitInterval, ℝ) ↦ Real.exp (a * (f t-f s))) := by fun_prop
      change (∫ f, Real.exp (a * (f t-f s)) ∂P) ≤ _
      rw [integral_map hT.aemeasurable ha.aestronglyMeasurable]
      exact h.mgf_le a
  have hZero : ∀ᵐ f ∂P, f 0 = 0 := by
    have hz : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
    exact (ae_map_iff hT.aemeasurable hz).mpr (ae_of_all _ (gaussianWeightedPrefixPath_zero b))
  have hPoint (t : unitInterval) (x : ℝ) (hx : 0 ≤ x) :
      P.real {f | x < |f t|} ≤ 2 * Real.exp (-(1/2)*x^2) := by
    have ht : dist t (0 : unitInterval) ≤ (1 : ℝ≥0) := by
      rw [Subtype.dist_eq, show ((0:unitInterval):ℝ)=0 from rfl, Real.dist_eq, sub_zero,
        abs_of_nonneg t.property.1]
      exact t.property.2
    have h := measureReal_abs_gt_le_of_subgaussian (hPush 0 t ht) hx
    rw [NNReal.coe_one, show -x^2/(2*(1:ℝ)) = -(1/2)*x^2 by ring] at h
    refine le_trans (le_of_eq ?_) h
    apply measureReal_congr
    filter_upwards [hZero] with f hf
    rw [hf, sub_zero]
  have hEdge (m : ℕ) (i : Fin (2^m)) (x : ℝ) (hx : 0 ≤ x) :
      P.real {f | x < dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ))} ≤
        2 * Real.exp (-1*(2:ℝ)^m*x^2/2) := by
    let s := unitDyadicGrid m i.castSucc
    let t := unitDyadicGrid m i.succ
    have hd : dist t s = ((2:ℝ)^m)⁻¹ := dist_unitDyadicGrid_adjacent m i
    have h := measureReal_abs_gt_le_of_subgaussian (hPush t s (τ := (dist s t).toNNReal)
      (by rw [Real.coe_toNNReal _ dist_nonneg])) hx
    rw [Real.coe_toNNReal _ dist_nonneg,dist_comm s t,hd] at h
    have he : -x^2/(2*(((2:ℝ)^m)⁻¹)) = -1*(2:ℝ)^m*x^2/2 := by
      field_simp
    simpa only [Real.dist_eq,he] using h
  have hr₀ : 0 ≤ r := by linarith
  have hSmall : Real.exp (-(1 * (2 : ℝ)^0*(r/8)^2)/8) ≤ 1/4 := by
    have he : (4:ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
    have h₁ : Real.exp (-(1 * (2 : ℝ)^0*(r/8)^2)/8) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr) hr₀]
    exact h₁.trans (by rw [Real.exp_neg]; simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he)
  have h := measureReal_norm_gt_le_of_unitDyadicGaussianBounds P (D := 1) (by norm_num)
    hPoint hEdge 0 (a := r/2) (C := r/8) (by positivity) (by positivity) hSmall
  rw [show r/2+4*(r/8)=r by ring] at h
  norm_num only [pow_zero,Nat.zero_add,mul_one,one_mul] at h
  have h₁ : Real.exp (-(1/2)*(r/2)^2) ≤ Real.exp (-(1/64)*r^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg r]
  have h₂ : -(r/8)^2 = -(1/64)*r^2 := by ring
  rw [h₂] at h
  rw [← show P.real {f | r < ‖f‖} = μ.real {x | r < ‖T x‖} from
    map_measureReal_apply hT (measurableSet_lt measurable_const continuous_norm.measurable)]
  exact h.trans (by linarith only [h₁])

theorem exists_integral_norm_gaussianWeightedPrefixPath_evenPow_le (p : ℕ) :
    ∃ K > (0 : ℝ), ∀ {ℓ : ℕ} {v : ℝ≥0} {S : Matrix (Fin ℓ) (Fin ℓ) ℝ},
      S.PosSemidef → ((v : ℝ) • 1 - S).PosSemidef → ∀ (b : Fin ℓ → ℝ) {A σ : ℝ},
      0 ≤ A → (∀ i, |b i| ≤ A) → 0 < σ → (v : ℝ) * A^2 * (ℓ : ℝ) ≤ σ^2 →
      let μ := multivariateGaussian 0 S
      Integrable (fun x ↦ ‖gaussianWeightedPrefixPath b x‖^(p*2)) μ ∧
        (∫ x, ‖gaussianWeightedPrefixPath b x‖^(p*2) ∂μ) ≤ K*σ^(p*2) := by
  obtain ⟨K,hK,hM⟩ := exists_integral_evenPow_le_of_gaussianTail
    (c := 1/64) (C := 12) (x₀ := 64) (by norm_num) (by norm_num) p
  refine ⟨K,hK,?_⟩
  intro ℓ v S hS hCov b A σ _hA hb hσ hScale μ
  let b' (i : Fin ℓ) := b i / σ
  have hB' (i : Fin ℓ) : |b' i| ≤ A/σ := by
    dsimp only [b']
    rw [abs_div,abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hb i) hσ.le
  have hScale' : (v:ℝ)*(A/σ)^2*(ℓ:ℝ)≤1 := by
    calc
      _ = ((v:ℝ)*A^2*(ℓ:ℝ))/σ^2 := by ring
      _ ≤ 1 := (div_le_one₀ (sq_pos_of_pos hσ)).mpr hScale
  have h₀ := hM μ ((gaussianWeightedPrefixPath b').continuous.norm.measurable.aemeasurable)
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    (fun _ hr ↦ measureReal_norm_gaussianWeightedPrefixPath_gt_le hS hCov b' hB' hScale' hr)
  have hPath (x : EuclideanSpace ℝ (Fin ℓ)) :
      gaussianWeightedPrefixPath b x = σ • gaussianWeightedPrefixPath b' x := by
    ext t
    rw [ContinuousMap.smul_apply,gaussianWeightedPrefixPath_apply,gaussianWeightedPrefixPath_apply,
      smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b']
    field_simp
  simp_rw [hPath,norm_smul,Real.norm_eq_abs,abs_of_pos hσ,mul_pow]
  refine ⟨h₀.1.const_mul _,?_⟩
  rw [integral_const_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left h₀.2 (by positivity)

end NHBandPoisson
