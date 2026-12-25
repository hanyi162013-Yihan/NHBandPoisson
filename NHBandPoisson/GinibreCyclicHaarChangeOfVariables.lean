module

public import NHBandPoisson.GinibreCyclicTransferRegularity
public import NHBandPoisson.GinibreProductHaarChangeOfVariables

/-! The local cyclic change of variables for the product of normalized Haar measures. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k

def ginibreCyclicHaarJacobian {J : Type*} [Fintype J] [DecidableEq J]
    (prev : J ≃ J) (β₀ β₁ : ℝ) (x : J × I → ℝ) : ℝ :=
  |(ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det| *
    (ginibreAngularProductChartDensity (ginibreCyclicCoordinateTransfer prev β₀ β₁ x) /
      ginibreAngularProductChartDensity x)

private theorem ginibreExponentialChartDensity_nonneg (x : I → ℝ) :
    0≤ginibreExponentialChartDensity x := by
  unfold ginibreExponentialChartDensity ginibreCayleyDensity
  positivity

private theorem ginibreLocalProductExponentialDensity_of_mem {l : ℕ} {r : ℝ} (x : Fin l × I → ℝ)
    (hx : x ∈ ginibreProductExponentialBox r) :
    ginibreLocalProductExponentialDensity r x =
      ((ginibreCayleyUnitaryMeasure k univ)⁻¹)^l *
        ENNReal.ofReal (ginibreAngularProductChartDensity x) := by
  classical
  unfold ginibreLocalProductExponentialDensity ginibreAngularProductChartDensity
  have h (i : Fin l) : ginibreLocalExponentialDensity r (ginibreAngularCoordinateSlice k i x) =
      (ginibreCayleyUnitaryMeasure k univ)⁻¹ *
        ENNReal.ofReal (ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k i x)) := by
    unfold ginibreLocalExponentialDensity
    rw [Set.indicator_of_mem (hx i)]
    rfl
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ginibreExponentialChartDensity_nonneg _)]

theorem exists_ginibreCyclicHaarChangeOfVariables_both (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ r : ℝ, 0<C ∧ 0<δ ∧ 0<r ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))
      let ρ := ginibreLocalProductExponentialDensity (k:=k) (J:=Fin (l+1)) r
      (∀ x ∈ S, ∃ ε : ℝ, |ε|≤C*∑ i, ginibreHilbertSchmidtSq (ginibreCyclicCoordinateMatrix x i) ∧
        J x = (β₁^(l+1)-(-β₀)^(l+1))^(k*k)*Real.exp ε) ∧
      (∀ t : Set (Fin (l+1) × I → ℝ), MeasurableSet t → t ⊆ S →
        ∀ g : (Fin (l+1) → ComplexUnitary (Fin k)) → ℝ≥0∞, Measurable g →
        (∫⁻ u in E '' t, g u ∂μ) = ∫⁻ x in t, g (E x) ∂volume.withDensity ρ) ∧
      (∀ t : Set (Fin (l+1) × I → ℝ), MeasurableSet t → t ⊆ S →
        ∀ g : (Fin (l+1) → ComplexUnitary (Fin k)) → ℝ≥0∞, Measurable g →
        (∫⁻ u in E '' (T '' t), g u ∂μ) =
          ∫⁻ x in t, ENNReal.ofReal (J x)*g (E (T x)) ∂volume.withDensity ρ) := by
  obtain ⟨r,hr,hHaar⟩ := exists_ginibreProductExponential_haar k
  obtain ⟨d,hd,hReg⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k) hk hqMax₀ hqMax₁ hr
  obtain ⟨C,e,hC,he,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨B,f,hB,hf,hRatio⟩ := exists_ginibreCyclicHaarDensityRatio_formula (k:=k) hk hqMax₀ hqMax₁
  let δ := min d (min e f)
  refine ⟨C,δ,r,hC,lt_min hd (lt_min he hf),hr,fun l q hq ↦ ⟨?_,?_,?_⟩⟩
  · intro x hx
    exact hJac l q hq x (fun i ↦ (hx i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro t ht hSub g hg
    obtain ⟨hInj,hρ,_,hMap⟩ := hHaar (l+1)
    obtain ⟨_,_,hBox,_⟩ := hReg l q hq
    have htB : t ⊆ ginibreProductExponentialBox r :=
      fun x hx ↦ hBox (fun i ↦ ((hSub hx) i).trans (min_le_left _ _))
    rw [lintegral_ginibreProductHaarChart_image hInj hρ hMap ht htB g hg,
      restrict_withDensity ht]
    exact (lintegral_withDensity_eq_lintegral_mul _ hρ
      (hg.comp continuous_ginibreProductExponential.measurable)).symm
  · intro t ht hSub g hg
    let prev := (finRotate (l+1)).symm
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
    let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
    let E := @ginibreProductExponential k (Fin (l+1)) _
    let ρ := ginibreLocalProductExponentialDensity (k:=k) (J:=Fin (l+1)) r
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))
    have htd : t ⊆ ginibreCyclicTransferDomain d :=
      fun x hx i ↦ ((hSub hx) i).trans (min_le_left _ _)
    obtain ⟨hInj,hDiff,hBox,hImBox⟩ := hReg l q hq
    obtain ⟨hE,hρ,_,hMap⟩ := hHaar (l+1)
    have hIm : T '' t ⊆ ginibreProductExponentialBox r := (Set.image_mono htd).trans hImBox
    have hCov := lintegral_ginibreProductHaarChart_changeOfVariables hE hρ hMap
      ht (fun x hx ↦ hDiff x (htd hx)) (hInj.mono htd) hIm g hg
    change (∫⁻ u in E '' (T '' t), g u ∂μ) =
      ∫⁻ x in t, ENNReal.ofReal (J x)*g (E (T x)) ∂volume.withDensity ρ
    rw [hCov,restrict_withDensity ht]
    have hA : (ginibreCayleyUnitaryMeasure k univ)⁻¹ < ⊤ :=
      (ENNReal.inv_ne_top.mpr (ginibreCayleyUnitaryMeasure_univ_ne_zero k)).lt_top
    have hFinite (x : Fin (l+1) × I → ℝ) : ρ x < ⊤ := by
      classical
      unfold ρ ginibreLocalProductExponentialDensity
      apply ENNReal.prod_lt_top
      intro i _
      unfold ginibreLocalExponentialDensity
      by_cases hi : ginibreAngularCoordinateSlice k i x ∈ Metric.ball 0 r
      · rw [Set.indicator_of_mem hi]
        exact ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top
      · rw [Set.indicator_of_notMem hi]
        exact ENNReal.zero_lt_top
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ
      (Filter.Eventually.of_forall hFinite)]
    apply setLIntegral_congr_fun ht
    intro x hx
    have ⟨ε,hε,hPosX,hPosY,hR⟩ := hRatio l q hq x
      (fun i ↦ ((hSub hx) i).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hBX := hBox (htd hx)
    have hBY := hIm ⟨x,hx,rfl⟩
    have hDetEq : (fderiv ℝ T x).det = (ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det := by
      change (fderiv ℝ T x).toLinearMap.det = _
      rw [← LinearMap.det_toMatrix']
      rfl
    change ENNReal.ofReal |(fderiv ℝ T x).det| * (ρ (T x)*g (E (T x))) =
      ρ x * (ENNReal.ofReal (J x)*g (E (T x)))
    have hMultiply : ginibreAngularProductChartDensity x * J x =
        |(ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det| *
          ginibreAngularProductChartDensity (T x) := by
      let P := ginibreAngularProductChartDensity x
      let Q := ginibreAngularProductChartDensity (T x)
      let A := |(ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x).det|
      change P*(A*(Q/P))=A*Q
      calc
        _ = A*((Q/P)*P) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hPosX.ne']
    have hWeight : ρ x * ENNReal.ofReal (J x) =
        ENNReal.ofReal |(fderiv ℝ T x).det| * ρ (T x) := by
      dsimp only [ρ]
      rw [ginibreLocalProductExponentialDensity_of_mem _ hBX,
        ginibreLocalProductExponentialDensity_of_mem _ hBY,hDetEq,
        mul_assoc,← ENNReal.ofReal_mul hPosX.le,hMultiply,ENNReal.ofReal_mul (abs_nonneg _)]
      ac_rfl
    rw [← mul_assoc,← mul_assoc,hWeight]

theorem exists_ginibreCyclicHaarChangeOfVariables (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ r : ℝ, 0<C ∧ 0<δ ∧ 0<r ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))
      let ρ := ginibreLocalProductExponentialDensity (k:=k) (J:=Fin (l+1)) r
      (∀ x ∈ S, ∃ ε : ℝ, |ε|≤C*∑ i, ginibreHilbertSchmidtSq (ginibreCyclicCoordinateMatrix x i) ∧
        J x = (β₁^(l+1)-(-β₀)^(l+1))^(k*k)*Real.exp ε) ∧
      (∀ t : Set (Fin (l+1) × I → ℝ), MeasurableSet t → t ⊆ S →
        ∀ g : (Fin (l+1) → ComplexUnitary (Fin k)) → ℝ≥0∞, Measurable g →
        (∫⁻ u in E '' (T '' t), g u ∂μ) =
          ∫⁻ x in t, ENNReal.ofReal (J x)*g (E (T x)) ∂volume.withDensity ρ) := by
  obtain ⟨C,δ,r,hC,hδ,hr,h⟩ :=
    exists_ginibreCyclicHaarChangeOfVariables_both hk hqMax₀ hqMax₁
  refine ⟨C,δ,r,hC,hδ,hr,fun l q hq ↦ ?_⟩
  exact ⟨(h l q hq).1,(h l q hq).2.2⟩

end NHBandPoisson
