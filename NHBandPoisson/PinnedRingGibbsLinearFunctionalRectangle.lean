module

public import NHBandPoisson.QuadraticRingLinearFunctionalProduct
public import NHBandPoisson.LocalProductDensityComparison
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! A bound on the log density along the first coordinate of a rectangle
gives a product approximation after splitting a Gibbs linear readout. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 3800000 in
theorem exists_tvDist_pinnedRingGibbsLinearFunctionalProduct_le_of_rectangle
    {q δ W M ε : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1-δ) (hW : 0 < W) (hGap : M < W/2) (hε : 0 ≤ ε)
    (k : ℕ) (F : RingIncrements (k+1) →L[ℝ] ℝ) (v : RingIncrements (k+1)) (hV : 0 < F v)
    (hv : ∀ y : RingIncrements (k+1), (∑ i, v.val i*flatScoreLinear q (k+1) y.val i) = F y)
    (H : RingIncrements (k+1) → ℝ) (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ M*(∑ i, |y.val i-z.val i|))
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞)
    (A : Set ℝ) (B : Set ↥F.ker) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
    let T := linearFunctionalSplit F v hV.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    let γ := gaussianReal 0 (F v).toNNReal
    let μ := P.map T
    μ (A ×ˢ B) ≠ 0 → 0 < γ.real A →
    (∀ p ∈ A ×ˢ B, |ringGibbsLogRatio q W H (T.symm p) - ringGibbsLogRatio q W H p.2.val| ≤ ε) →
    ∃ Q : ProbabilityMeasure (↥F.ker),
      tvDist μ (γ.prod (Q : Measure (↥F.ker))) ≤
        2*((Real.exp ε)^2/γ.real A-1)+2*(μ.real (A ×ˢ B)ᶜ+γ.real Aᶜ) := by
  intro P T γ μ hSpos hApos hErr
  let E := ↥F.ker
  let L := k+1
  let S := A ×ˢ B
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements L))
  let U := ringGibbsLogRatio q W H
  let Z := ∫ y, Real.exp (U y) ∂Q
  have hT := T.continuous.measurable
  obtain ⟨P₀,hQ⟩ := exists_map_quadraticRingGaussianIncrementLaw_eq_linearFunctional_product
    hq hδ hδ' hBulk hW k F v hV hv
  have hQ' : Q.map T = γ.prod (P₀ : Measure E) := hQ
  let f (p : ℝ × E) := ENNReal.ofReal (Real.exp (U (T.symm p))/Z)
  let g (b : E) := ENNReal.ofReal (Real.exp (U b.val)/Z)
  have hU : Measurable U := measurable_ringGibbsLogRatio q W hH
  have hf : Measurable f := ((Real.continuous_exp.measurable.comp
    (hU.comp T.symm.continuous.measurable)).div_const Z).ennreal_ofReal
  have hg : Measurable g := ((Real.continuous_exp.measurable.comp
    (hU.comp measurable_subtype_coe)).div_const Z).ennreal_ofReal
  have hDensity : μ = (γ.prod (P₀ : Measure E)).withDensity f := by
    have hTilt : P = Q.tilted U :=
      toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hGap k hH hLip hFin
    have hF : (fun y : RingIncrements L ↦ ENNReal.ofReal (Real.exp (U y)/Z)) = f ∘ T := by
      funext y
      simp only [Function.comp_apply,f,T.symm_apply_apply]
    change P.map T = _
    rw [hTilt,Measure.tilted,← show Z = (∫ y, Real.exp (U y) ∂Q) from rfl,hF,
      map_withDensity_comp_of_measurePreserving (⟨hT,hQ'⟩ :
        MeasurePreserving T Q (γ.prod (P₀ : Measure E))) hf]
  have hRatio (x y : ℝ) (hxy : x ≤ y+ε) :
      ENNReal.ofReal (Real.exp x/Z) ≤ ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp y/Z) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← mul_div_assoc,← Real.exp_add,add_comm ε y]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxy)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _))
  have hd : 1 ≤ Real.exp ε := Real.one_le_exp_iff.mpr hε
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  obtain ⟨R,hR⟩ := exists_tvDist_prod_le_of_rectangular_density_ratio
    γ (P₀ : Measure E) μ hA hB hApos hSpos hd hf hg hDensity
    (fun p hp ↦ hRatio _ _ (by have h := (abs_le.mp (hErr p hp)).1; linarith only [h]))
    (fun p hp ↦ hRatio _ _ (by have h := (abs_le.mp (hErr p hp)).2; linarith only [h]))
  exact ⟨R,hR⟩

end NHBandPoisson
