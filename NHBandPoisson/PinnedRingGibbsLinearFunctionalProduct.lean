module

public import NHBandPoisson.QuadraticRingLinearFunctionalProduct
public import NHBandPoisson.LocalProductDensityComparison
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! The nonlinear ring law nearly factors along a linear observation.
The high-probability cube controls the change of its log density when
that coordinate is refreshed with the remaining coordinates fixed
in the inverse-Hessian decomposition. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem exists_tvDist_pinnedRingGibbsLinearFunctionalProduct_le :
    ∃ C > (0:ℝ), ∀ {q δ W M r K D s : ℝ},
    0 ≤ q → 0 < δ → δ ≤ 1 → q ≤ 1-δ → (hW : 0 < W) → 0 ≤ M → M < W/2 →
    0 ≤ r → 0 ≤ K → 0 ≤ D → 0 ≤ s → s ≤ Real.sqrt W*r → (1+2*D)*r ≤ 1 →
    ∀ (k : ℕ) (F : RingIncrements (k+1) →L[ℝ] ℝ) (v : RingIncrements (k+1)) (hV : 0 < F v),
    (∀ y : RingIncrements (k+1), (∑ i, v.val i*flatScoreLinear q (k+1) y.val i) = F y) →
    (∑ i, |v.val i|) ≤ K*F v →
    (∀ i, |v.val i| ≤ D*F v) →
    ∀ (H : RingIncrements (k+1) → ℝ), Measurable H →
    (∀ y z, H y-H z ≤ M*(∑ i, |y.val i-z.val i|)) →
    ∀ hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞,
    let P := (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
    let T := linearFunctionalSplit F v hV.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    let γ := gaussianReal 0 (F v).toNNReal
    let A : Set ℝ := {x | |x| ≤ s}
    let ε := (W*C*((1+2*D)*r)^2+M)*(K*s/Real.sqrt W)
    P (incrementCube (k+1) r ∩ {y | |Real.sqrt W*F y| ≤ s}) ≠ 0 → 0 < γ.real A →
    ∃ Q : ProbabilityMeasure (↥F.ker),
      tvDist (P.map T) (γ.prod (Q : Measure (↥F.ker))) ≤
        2*((Real.exp ε)^2/γ.real A-1)+
          2*(P.real (incrementCube (k+1) r ∩ {y | |Real.sqrt W*F y| ≤ s})ᶜ+γ.real Aᶜ) := by
  obtain ⟨C,hC,hCmp⟩ := exists_ringGibbsLogRatio_cube_abs_sub_le
  refine ⟨C,hC,?_⟩
  intro q δ W M r K D s hq hδ hδ' hBulk hW hM hGap hr hK hD hs hScale hSmall
    k F v hV hv hVnorm hPoint H hH hLip hFin P T γ A ε hCubeP hApos
  let E := ↥F.ker
  let L := k+1
  let B : Set E := {b | b.val ∈ incrementCube L ((1+D)*r)}
  let S := A ×ˢ B
  let μ := P.map T
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements L))
  let U := ringGibbsLogRatio q W H
  let Z := ∫ y, Real.exp (U y) ∂Q
  let a := Real.sqrt W
  have ha : 0 < a := Real.sqrt_pos.mpr hW
  have hT := T.continuous.measurable
  have hB : MeasurableSet B := (measurableSet_incrementCube _ _).preimage measurable_subtype_coe
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  have hS : MeasurableSet S := hA.prod hB
  let Good : Set (RingIncrements L) := incrementCube L r ∩ {y | |a*F y| ≤ s}
  have hCoeff (x : ℝ) (hx : |x| ≤ s) : |x/(a*F v)| ≤ s/(a*F v) := by
    rw [abs_div,abs_of_pos (mul_pos ha hV)]
    exact div_le_div_of_nonneg_right hx (mul_nonneg ha.le hV.le)
  have hCoeff' (y : RingIncrements L) (hy : |a*F y| ≤ s) : |F y/F v| ≤ r/F v := by
    rw [abs_mul,abs_of_pos ha] at hy
    rw [abs_div,abs_of_pos hV]
    exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left (hy.trans hScale) ha) hV.le
  have hInclusion : Good ⊆ T ⁻¹' S := by
    intro y hy
    refine ⟨hy.2,?_⟩
    intro i
    change |y.val i-(F y/F v)*v.val i| ≤ (1+D)*r
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul (hCoeff' y hy.2) (hPoint i) (abs_nonneg _) (by positivity : 0 ≤ r/F v)
    have hAlg : (r/F v)*(D*F v) = D*r := by field_simp [hV.ne']
    rw [hAlg] at h
    exact (add_le_add (hy.1 i) h).trans_eq (by ring)
  have hPre : μ S = P (T ⁻¹' S) := Measure.map_apply hT hS
  have hSpos : μ S ≠ 0 := by
    rw [hPre]
    exact ne_of_gt ((pos_iff_ne_zero.mpr hCubeP).trans_le (measure_mono hInclusion))
  have hOut : μ.real Sᶜ ≤ P.real Goodᶜ := by
    change (P.map T).real Sᶜ ≤ _
    rw [map_measureReal_apply hT hS.compl,preimage_compl]
    exact measureReal_mono (compl_subset_compl.mpr hInclusion)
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
  have hErr (p : ℝ × E) (hp : p ∈ S) : |U (T.symm p)-U p.2.val| ≤ ε := by
    have h1 : |p.1| ≤ s := hp.1
    have h2 : p.2.val ∈ incrementCube L ((1+D)*r) := hp.2
    let t := p.1/(a*F v)
    have ht : |t| ≤ s/(a*F v) := hCoeff p.1 h1
    have ht' : |t| ≤ r/F v := ht.trans (by
      apply (div_le_iff₀ (mul_pos ha hV)).mpr
      rw [show (r/F v)*(a*F v) = a*r by field_simp [hV.ne']]
      exact hScale)
    have hShift : T.symm p = p.2.val+t • v := linearFunctionalSplit_symm_apply _ _ _ _ _ _
    have hVnorm' : |t| * (∑ i, |v.val i|) ≤ K*s/a := by
      have h := mul_le_mul ht hVnorm (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (div_nonneg hs (mul_nonneg ha.le hV.le))
      exact h.trans_eq (by field_simp [ha.ne',hV.ne'])
    have hDist : (∑ i, |(T.symm p).val i-p.2.val.val i|) ≤ K*s/a := by
      rw [hShift]
      have he (i : Fin L) : (p.2.val+t • v).val i-p.2.val.val i = t*v.val i := by
        change p.2.val.val i+t*v.val i-p.2.val.val i = _
        ring
      simp_rw [he,abs_mul,← Finset.mul_sum]
      exact hVnorm'
    have hNear (i : Fin L) : |(T.symm p).val i| ≤ (1+2*D)*r := by
      rw [hShift]
      change |p.2.val.val i+t*v.val i| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h := mul_le_mul ht' (hPoint i) (abs_nonneg _) (div_nonneg hr hV.le)
      have he : (r/(F v))*(D*(F v)) = D*r := by field_simp [hV.ne']
      rw [he] at h
      exact (add_le_add (h2 i) h).trans_eq (by ring)
    have hR₀ : 0 ≤ (1+2*D)*r := by positivity
    have hR (i : Fin L) : |p.2.val.val i| ≤ (1+2*D)*r :=
      (h2 i).trans (by nlinarith only [mul_nonneg hD hr])
    have hq' : q ≤ 1 := by linarith only [hBulk,hδ]
    exact (hCmp q W M ((1+2*D)*r) hq hq' hW.le hR₀ hSmall H hLip p.2.val (T.symm p) hR hNear).trans
      ((mul_le_mul_of_nonneg_left hDist (by positivity)).trans_eq (by unfold ε; rfl))
  have hRatio (x y : ℝ) (hxy : x ≤ y+ε) :
      ENNReal.ofReal (Real.exp x/Z) ≤ ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp y/Z) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← mul_div_assoc,← Real.exp_add,add_comm ε y]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxy)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hd : 1 ≤ Real.exp ε := Real.one_le_exp_iff.mpr hε
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  obtain ⟨R,hR⟩ := exists_tvDist_prod_le_of_rectangular_density_ratio
    γ (P₀ : Measure E) μ hA hB hApos hSpos hd hf hg hDensity
    (fun p hp ↦ hRatio _ _ (by have h := (abs_le.mp (hErr p hp)).1; linarith only [h]))
    (fun p hp ↦ hRatio _ _ (by have h := (abs_le.mp (hErr p hp)).2; linarith only [h]))
  refine ⟨R,hR.trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hOut le_rfl) (by norm_num))

end NHBandPoisson
