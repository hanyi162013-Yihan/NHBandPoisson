module

public import NHBandPoisson.CrossoverArcCenterGibbsNormalization
public import NHBandPoisson.CrossoverArcCenterReferencePathLaw
public import NHBandPoisson.ExponentialTiltQuadraticTestBounds

/-! A Gaussian L² bound controls the Gibbs expectation of any observable
supported on the regular amplitude cube. The angular innovation is retained
in both measures. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterTangentLaw (l : ℕ) (W : ℝ) : Measure Ω[l] :=
  (quadraticRingGaussianIncrementLaw 0 W l : Measure _).prod (crossoverRankOneInnovationLaw l : Measure _)

theorem crossoverArcCenterReferenceLaw_eq_tilted_tangent (l : ℕ) {W : ℝ} (hW : 0<W) :
    (crossoverArcCenterReferenceLaw l hW : Measure Ω[l]) =
      (crossoverArcCenterTangentLaw l W).tilted
        (fun z ↦ ringGibbsLogRatio 0 W (fun _ ↦ 0) z.1) := by
  let Q := (quadraticRingGaussianIncrementLaw 0 W l : Measure (RingIncrements (l+1)))
  let ν := (crossoverRankOneInnovationLaw l : Measure (Fin (l+1)→ℝ))
  let U := ringGibbsLogRatio (ℓ:=l+1) 0 W (fun _ ↦ 0)
  have hP : (crossoverScalarFrameLaw l (q:=0) le_rfl zero_le_one hW : Measure _)=Q.tilted U :=
    toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt (q:=0) (δ:=1) (L:=0) le_rfl zero_lt_one le_rfl
      (by norm_num) hW (half_pos hW) l measurable_const (by simp) _
  change (crossoverScalarFrameLaw l le_rfl zero_le_one hW : Measure _).prod ν =
    (Q.prod ν).tilted (fun z ↦ U z.1)
  rw [hP]
  have hZ : (∫ z : Ω[l],Real.exp (U z.1) ∂Q.prod ν)=∫ x,Real.exp (U x) ∂Q := by
    simpa only [probReal_univ,one_smul] using integral_fun_fst (μ:=Q) (ν:=ν) (fun x ↦ Real.exp (U x))
  simp only [Measure.tilted,hZ]
  exact prod_withDensity_left (((measurable_ringGibbsLogRatio 0 W measurable_const).exp.div_const _).ennreal_ofReal)

theorem exists_integral_crossoverArcCenterReferenceLaw_regular_le_tangent (T : ℝ) :
    ∃ r D W₀ : ℝ, 0<r ∧ 0<D ∧ ∀ l : ℕ, 3≤l+1 → ∀ {W : ℝ} (hW : 0<W), W₀≤W → (l+1:ℝ)/W≤T →
      ∀ F : Ω[l]→ℝ, (∀ z,0≤F z) → (∀ z,z.1∉incrementCube (l+1) r → F z=0) →
      MemLp F 2 (crossoverArcCenterTangentLaw l W) →
      let μ := (crossoverArcCenterReferenceLaw l hW : Measure Ω[l])
      Integrable F μ ∧ (∫ z,F z ∂μ)≤D*Real.sqrt (∫ z,(F z)^2 ∂crossoverArcCenterTangentLaw l W) := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_integral_cube_exp_crossoverArcCenterGibbsTilt_le (P:=2) (by norm_num)
  obtain ⟨c,W₀,hc,hNorm⟩ := exists_crossoverArcCenterGibbsNormalization_lower T
  refine ⟨r,c⁻¹*Real.sqrt (Real.exp (C*T)),W₀,hr,by positivity,?_⟩
  intro l hl W hW hWidth hRatio F hFpos hSupp hF μ
  let Q := (quadraticRingGaussianIncrementLaw 0 W l : Measure (RingIncrements (l+1)))
  let ν := (crossoverRankOneInnovationLaw l : Measure (Fin (l+1)→ℝ))
  let γ := Q.prod ν
  let U := ringGibbsLogRatio (ℓ:=l+1) 0 W (fun _ ↦ 0)
  let E (x : RingIncrements (l+1)) := Real.exp (U x)
  let S := incrementCube (l+1) r
  let G := S.indicator E
  let Z := ∫ x,E x ∂Q
  have hG (x) : 0≤G x := Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hm : Measurable G := (measurable_ringGibbsLogRatio 0 W measurable_const).exp.indicator (measurableSet_incrementCube _ _)
  obtain ⟨hEI,hZ⟩ := hNorm l hl hW hWidth hRatio
  have hZ' : 0<Z := hc.trans_le hZ
  have hZeq : (∫ z : Ω[l],E z.1 ∂γ)=Z := by
    simpa only [probReal_univ,one_smul] using integral_fun_fst (μ:=Q) (ν:=ν) E
  obtain ⟨hgi,hgb⟩ := H l hl hW hr le_rfl 2 (by norm_num)
  have heq (x) : G x^2=S.indicator (fun x ↦ Real.exp (2*U x)) x := by
    by_cases hx : x∈S
    · simp [G,hx,E,Real.exp_add,two_mul,pow_two]
    · simp [G,hx]
  have hG2 : MemLp G 2 Q := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (by simp_rw [heq]; exact hgi)
  have hGF : MemLp (fun z : Ω[l] ↦ G z.1) 2 γ := hG2.comp_measurePreserving measurePreserving_fst
  have hBound : (∫ z : Ω[l],(G z.1)^2 ∂γ)≤Real.exp (C*T) := by
    rw [show (∫ z : Ω[l],(G z.1)^2 ∂γ)=∫ x,(G x)^2 ∂Q by
      simpa only [probReal_univ,one_smul] using integral_fun_fst (μ:=Q) (ν:=ν) (fun x ↦ (G x)^2)]
    simp_rw [heq]
    exact hgb.trans (Real.exp_le_exp.mpr (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hRatio hC.le))
  have hEq (z : Ω[l]) : E z.1*F z=G z.1*F z := by
    by_cases hz : z.1∈S
    · simp [G,hz]
    · simp [hSupp z hz]
  have hProd := hGF.integrable_mul hF
  have hCauchy := integral_mul_norm_le_sqrt_integral_sq hGF hF
  simp only [Real.norm_of_nonneg (hFpos _),Real.norm_of_nonneg (hG _)] at hCauchy
  have hμ : μ=γ.tilted (fun z ↦ U z.1) := crossoverArcCenterReferenceLaw_eq_tilted_tangent l hW
  constructor
  · rw [hμ,integrable_tilted_iff (hEI.comp_fst ν)]
    change Integrable (fun z ↦ E z.1*F z) _
    simpa only [hEq] using (show Integrable (fun z ↦ G z.1*F z) γ from hProd)
  · rw [hμ,integral_tilted]
    change (∫ z : Ω[l],(E z.1/(∫ y : Ω[l],E y.1 ∂γ))*F z ∂γ)≤_
    rw [hZeq]
    simp_rw [div_eq_inv_mul,mul_assoc,hEq,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hCauchy (inv_nonneg.mpr hZ'.le)).trans (by
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (inv_anti₀ hc hZ) (Real.sqrt_le_sqrt hBound) (Real.sqrt_nonneg _) (inv_nonneg.mpr hc.le))
        (Real.sqrt_nonneg _))

end NHBandPoisson
