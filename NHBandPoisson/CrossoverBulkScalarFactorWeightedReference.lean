module

public import NHBandPoisson.CrossoverBulkScalarFactorProductEnvelope
public import NHBandPoisson.CrossoverBulkScalarFactorBoundedTests

/-! Component energy moments and likelihood moments suffice for
weighted replacement of the bulk scalar factor on its common chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem withDensity_univ_le_of_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : Ω→ℝ≥0∞} (hd : Measurable d) {B : ℝ≥0∞}
    (hB : (∫⁻ x,(d x)^2 ∂μ)≤B) :
    μ.withDensity d univ≤B^(1/2:ℝ) := by
  have h := withDensity_apply_le_lintegral_sq_mul_measure_sqrt μ hd MeasurableSet.univ
  rw [measure_univ (μ:=μ),ENNReal.one_rpow,mul_one] at h
  exact h.trans (ENNReal.rpow_le_rpow hB (by norm_num))

set_option maxHeartbeats 6400000 in
theorem tendsto_integral_norm_crossoverBulkScalarFactor_weightedReference_with_integrable
    (l : ℕ→ℕ) {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Ω n)) (κ : ∀ n,Measure (Fin (l n)→X))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    [∀ n,IsProbabilityMeasure (κ n)]
    (Y : ∀ n,Ω n→J[l n]→M) (hY : ∀ n,Measurable (Y n))
    (g : ∀ n,(J[l n]→M)→ℝ≥0∞) (w : ∀ n,Ω n→ℝ≥0∞) (p : ∀ n,(Fin (l n)→X)→ℝ≥0∞)
    (hg : ∀ n,Measurable (g n)) (hw : ∀ n,Measurable (w n)) (hp : ∀ n,Measurable (p n))
    {G W P R U V : ℝ≥0∞} (hG : G≠⊤) (hW : W≠⊤) (hP : P≠⊤) (hR : R≠⊤) (hU : U≠⊤) (hV : V≠⊤)
    (hG₂ : ∀ᶠ n in atTop,(∫⁻ x,(g n x)^2 ∂μ n)≤G)
    (hW₂ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤W)
    (hP₂ : ∀ᶠ n in atTop,(∫⁻ x,(p n x)^2 ∂κ n)≤P)
    {H : ℝ} (hH : 0≤H)
    (hRad : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
      ((2*H)*ginibreWishartFieldClippedOperatorEnergy x)) ∂(μ n).withDensity (g n))≤R)
    (hAng : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
      ((4*H)*∑ i,‖Y n x i‖^2)) ∂(ν n).withDensity (w n))≤U)
    (hPos : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp ((6*H)*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂(κ n).withDensity (p n))≤V) :
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
    ∀ (A : ∀ n,Set (E n)) (f : ∀ n,E n→ℂ) (c : ℂ),
      (∀ n,MeasurableSet (A n)) → (∀ n,Measurable (f n)) →
      (∀ᶠ n in atTop,∀ z∈A n,∀ i,‖z.1 i-1‖≤1) →
      (∀ᶠ n in atTop,∀ z∈A n,‖f n z‖≤Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) i)^2)) →
      (∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<‖(A n).indicator (f n) z-c‖}) atTop (𝓝 0)) →
      (∀ᶠ n in atTop,((ρ n).withDensity (d n)) univ≠⊤ ∧
        Integrable (fun z ↦ (A n).indicator (f n) z-c) ((ρ n).withDensity (d n))) ∧
      Tendsto (fun n ↦ ∫ z,‖(A n).indicator (f n) z-c‖ ∂(ρ n).withDensity (d n)) atTop (𝓝 0) := by
  intro E ρ d A f c hA hf hSmall hEnv hProb
  let σ n := (ν n).prod (κ n)
  let μ' n := (μ n).withDensity (g n)
  let ν' n := (ν n).withDensity (w n)
  let κ' n := (κ n).withDensity (p n)
  let D := G^(1/2:ℝ)*(W^(1/2:ℝ)*P^(1/2:ℝ))
  have hD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP))
  have hwp n : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ w n z.1*p n z.2) :=
    ((hw n).comp measurable_fst).mul ((hp n).comp measurable_snd)
  have hd n : Measurable (d n) := ((hg n).comp measurable_fst).mul ((hwp n).comp measurable_snd)
  let : ∀ n,IsProbabilityMeasure (σ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (κ n)))
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((μ n).prod (σ n)))
  have hProd₂ : ∀ᶠ n in atTop,(∫⁻ z,(d n z)^2 ∂ρ n)≤G*(W*P) := by
    filter_upwards [hG₂,hW₂,hP₂] with n h₁ h₂ h₃
    have hPow (z : E n) : (d n z)^2=(g n z.1)^2*((w n z.2.1)^2*(p n z.2.2)^2) := by
      unfold d
      rw [mul_pow,mul_pow]
    simp only [hPow,ρ]
    have hm : Measurable (fun z : Ω n×(Fin (l n)→X) ↦ (w n z.1)^2*(p n z.2)^2) :=
      (((hw n).pow_const 2).comp measurable_fst).mul (((hp n).pow_const 2).comp measurable_snd)
    rw [lintegral_prod_mul ((hg n).pow_const 2).aemeasurable hm.aemeasurable,
      lintegral_prod_mul ((hw n).pow_const 2).aemeasurable ((hp n).pow_const 2).aemeasurable]
    exact mul_le_mul' h₁ (mul_le_mul' h₂ h₃)
  let C : ℝ≥0∞ := 2*((R*(U*V))+ENNReal.ofReal (‖c‖^2)*D)
  have hC : C≠⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hR (ENNReal.mul_ne_top hU hV),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD⟩)
  have hMom : ∀ᶠ n in atTop,(∫⁻ z,ENNReal.ofReal (‖(A n).indicator (f n) z-c‖^2)
      ∂(ρ n).withDensity (d n))≤C := by
    filter_upwards [hG₂,hW₂,hP₂,hRad,hAng,hPos,hSmall,hEnv] with n h₁ h₂ h₃ hr hu hv hs he
    have hμ := withDensity_univ_le_of_sq (μ n) (hg n) h₁
    have hν := withDensity_univ_le_of_sq (ν n) (hw n) h₂
    have hκ := withDensity_univ_le_of_sq (κ n) (hp n) h₃
    let : IsFiniteMeasure (μ' n) := ⟨hμ.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG))⟩
    let : IsFiniteMeasure (ν' n) := ⟨hν.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW))⟩
    let : IsFiniteMeasure (κ' n) := ⟨hκ.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP))⟩
    have hEq : (μ' n).prod ((ν' n).prod (κ' n))=(ρ n).withDensity (d n) := by
      rw [show (ν' n).prod (κ' n)=(σ n).withDensity (fun z ↦ w n z.1*p n z.2) from prod_withDensity (hw n) (hp n)]
      exact prod_withDensity (hg n) (hwp n)
    have hMass : ((μ' n).prod ((ν' n).prod (κ' n))) univ≤D := by
      simp only [← univ_prod_univ,Measure.prod_prod]
      exact mul_le_mul' hμ (mul_le_mul' hν hκ)
    rw [← hEq]
    exact lintegral_crossoverBulkRetainedScalarFactor_sq_sub_le (k:=k) (l:=l n)
      (μ' n) (ν' n) (κ' n) (Y n) (hY n) (A n) (f n) c hH hs he hr hu hv hMass
  have hD₂ := ENNReal.mul_ne_top hG (ENNReal.mul_ne_top hW hP)
  have hMeas n : Measurable ((A n).indicator (f n)) := (hf n).indicator (hA n)
  exact ⟨eventually_finite_and_integrable_scalarError_underDensity ρ d hd
    (fun n ↦ (A n).indicator (f n)) hMeas c hD₂ hC hProd₂ hMom,
    tendsto_integral_norm_crossoverBulkScalarFactor_underDensity ρ d hd
      (fun n ↦ (A n).indicator (f n)) hMeas c hD₂ hC hProd₂ hMom hProb⟩

theorem tendsto_integral_norm_crossoverBulkScalarFactor_weightedReference
    (l : ℕ→ℕ) {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (J[l n]→M)) (ν : ∀ n,Measure (Ω n)) (κ : ∀ n,Measure (Fin (l n)→X))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    [∀ n,IsProbabilityMeasure (κ n)]
    (Y : ∀ n,Ω n→J[l n]→M) (hY : ∀ n,Measurable (Y n))
    (g : ∀ n,(J[l n]→M)→ℝ≥0∞) (w : ∀ n,Ω n→ℝ≥0∞) (p : ∀ n,(Fin (l n)→X)→ℝ≥0∞)
    (hg : ∀ n,Measurable (g n)) (hw : ∀ n,Measurable (w n)) (hp : ∀ n,Measurable (p n))
    {G W P R U V : ℝ≥0∞} (hG : G≠⊤) (hW : W≠⊤) (hP : P≠⊤) (hR : R≠⊤) (hU : U≠⊤) (hV : V≠⊤)
    (hG₂ : ∀ᶠ n in atTop,(∫⁻ x,(g n x)^2 ∂μ n)≤G)
    (hW₂ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤W)
    (hP₂ : ∀ᶠ n in atTop,(∫⁻ x,(p n x)^2 ∂κ n)≤P)
    {H : ℝ} (hH : 0≤H)
    (hRad : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
      ((2*H)*ginibreWishartFieldClippedOperatorEnergy x)) ∂(μ n).withDensity (g n))≤R)
    (hAng : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
      ((4*H)*∑ i,‖Y n x i‖^2)) ∂(ν n).withDensity (w n))≤U)
    (hPos : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp ((6*H)*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂(κ n).withDensity (p n))≤V) :
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
    ∀ (A : ∀ n,Set (E n)) (f : ∀ n,E n→ℂ) (c : ℂ),
      (∀ n,MeasurableSet (A n)) → (∀ n,Measurable (f n)) →
      (∀ᶠ n in atTop,∀ z∈A n,∀ i,‖z.1 i-1‖≤1) →
      (∀ᶠ n in atTop,∀ z∈A n,‖f n z‖≤Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) i)^2)) →
      (∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<‖(A n).indicator (f n) z-c‖}) atTop (𝓝 0)) →
      Tendsto (fun n ↦ ∫ z,‖(A n).indicator (f n) z-c‖ ∂(ρ n).withDensity (d n)) atTop (𝓝 0) := by
  intro E ρ d A f c hA hf hSmall hEnv hProb
  exact (tendsto_integral_norm_crossoverBulkScalarFactor_weightedReference_with_integrable
    (k:=k) l μ ν κ Y hY g w p hg hw hp hG hW hP hR hU hV hG₂ hW₂ hP₂
    hH hRad hAng hPos A f c hA hf hSmall hEnv hProb).2

end NHBandPoisson
