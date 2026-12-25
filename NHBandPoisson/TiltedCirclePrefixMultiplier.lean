module

public import NHBandPoisson.TiltedCirclePhase

/-! Lemma 8.1 under the independent phase measures with complex tilts. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

noncomputable def tiltedCirclePhaseProductLaw {n : ℕ} (ξ : Fin n → ℂ) :
    Measure (Fin n → PhaseAngleCircle) :=
  Measure.pi (fun i ↦ tiltedCirclePhaseLaw (ξ i))

noncomputable def phaseCircleL2Norm {n : ℕ} (ξ : Fin n → ℂ) (F : (Fin n → PhaseAngleCircle) → ℂ) : ℝ :=
  Real.sqrt (∫ θ, ‖F θ‖^2 ∂tiltedCirclePhaseProductLaw ξ)

theorem measurePreserving_phaseTiltCoordinates {n : ℕ} (ξ : Fin n → ℂ) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ fun i ↦ phaseTiltCoordinate (ξ i) (x i))
      (phaseProductAngleLaw (fun i ↦ ‖ξ i‖)) (tiltedCirclePhaseProductLaw ξ) :=
  measurePreserving_pi _ _ (fun i ↦ measurePreserving_phaseTiltCoordinate (ξ i))

theorem phaseCircleL2Norm_eq_centered {n : ℕ} (ξ : Fin n → ℂ)
    {F : (Fin n → PhaseAngleCircle) → ℂ} (hF : Continuous F) {G : (Fin n → ℝ) → ℂ}
    (hG : ∀ x, F (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=G x) :
    phaseCircleL2Norm ξ F=phaseProductL2Norm (fun i ↦ ‖ξ i‖) G := by
  let T (x : Fin n → ℝ) (i : Fin n) := phaseTiltCoordinate (ξ i) (x i)
  have hT := measurePreserving_phaseTiltCoordinates ξ
  have hMeas : Continuous (fun θ ↦ ‖F θ‖^2) := hF.norm.pow _
  unfold phaseCircleL2Norm phaseProductL2Norm
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hMeas.aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun x ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (hG x)))

noncomputable def phaseCirclePrefix {n : ℕ} (j : Fin n) (θ : Fin n → PhaseAngleCircle) : ℂ :=
  ∏ i, if i≤j then phaseOnAngle (θ i) else 1

noncomputable def phaseCirclePrefixMultiplier {n : ℕ}
    (v₀ : ℂ) (v : Fin n → ℂ) (θ : Fin n → PhaseAngleCircle) : ℂ :=
  v₀+∑ j, v j*phaseCirclePrefix j θ

noncomputable def phaseCircleLaurentPolynomial {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (θ : Fin n → PhaseAngleCircle) : ℂ :=
  ∑ r, c r*(∏ i, phaseOnAngle (θ i)^(k r i))

theorem continuous_phaseCirclePrefixMultiplier {n : ℕ} (v₀ : ℂ) (v : Fin n → ℂ) :
    Continuous (phaseCirclePrefixMultiplier v₀ v) := by
  apply continuous_const.add
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  by_cases h : i≤j
  · exact (continuous_phaseOnAngle.comp (continuous_apply i)).congr (fun _ ↦ by simp [h])
  · exact (continuous_const : Continuous (fun _ : Fin n → PhaseAngleCircle ↦ (1:ℂ))).congr
      (fun _ ↦ by simp [h])

theorem continuous_phaseCircleLaurentPolynomial {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) :
    Continuous (phaseCircleLaurentPolynomial c k) := by
  apply continuous_finsetSum
  intro r _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact (continuous_phaseOnAngle.comp (continuous_apply i)).zpow₀ _ (fun θ ↦ Or.inl (by
    intro h
    change phaseOnAngle (θ i)=0 at h
    have hn : ‖phaseOnAngle (θ i)‖=0 := by rw [h,norm_zero]
    exact one_ne_zero ((norm_phaseOnAngle (θ i)).symm.trans hn)))

noncomputable def phaseTiltPrefixRotation {n : ℕ} (ξ : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∏ i, if i≤j then (phaseTiltCenter (ξ i):ℂ) else 1

theorem norm_phaseTiltPrefixRotation {n : ℕ} (ξ : Fin n → ℂ) (j : Fin n) :
    ‖phaseTiltPrefixRotation ξ j‖=1 := by
  unfold phaseTiltPrefixRotation
  rw [norm_prod]
  exact Finset.prod_eq_one (fun i _ ↦ by by_cases h : i≤j <;> simp [h])

theorem phaseCirclePrefix_comp_tilt {n : ℕ} (ξ : Fin n → ℂ) (j : Fin n) (x : Fin n → ℝ) :
    phaseCirclePrefix j (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=
      phaseTiltPrefixRotation ξ j*phasePrefixFunction j x := by
  unfold phaseCirclePrefix phaseTiltPrefixRotation phasePrefixFunction
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ ↦ by by_cases h : i≤j <;> simp [h,phaseOnAngle_tiltCoordinate])

noncomputable def phaseTiltLaurentRotation {n : ℕ} (ξ : Fin n → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∏ i, (phaseTiltCenter (ξ i):ℂ)^(k i)

theorem phaseCircleLaurentPolynomial_comp_tilt {n : ℕ} (ξ : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (x : Fin n → ℝ) :
    phaseCircleLaurentPolynomial c k (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=
      phaseProductLaurentPolynomial (fun r ↦ c r*phaseTiltLaurentRotation ξ (k r)) k x := by
  unfold phaseCircleLaurentPolynomial phaseProductLaurentPolynomial
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc]
  congr 1
  unfold phaseTiltLaurentRotation phaseLaurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ ↦ by rw [phaseOnAngle_tiltCoordinate,mul_zpow])

theorem phaseCirclePrefixMultiplier_comp_tilt {n : ℕ} (ξ : Fin n → ℂ) (v₀ : ℂ)
    (v : Fin n → ℂ) (x : Fin n → ℝ) :
    phaseCirclePrefixMultiplier v₀ v (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=
      phasePrefixMultiplier v₀ (fun i ↦ v i*phaseTiltPrefixRotation ξ i) x := by
  unfold phaseCirclePrefixMultiplier phasePrefixMultiplier
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [phaseCirclePrefix_comp_tilt,mul_assoc])

/-- The fourth-moment prefix estimate of Lemma 8.1 for a Laurent polynomial
whose exponents lie in a translate of a cube of side length `d`. -/
theorem phaseCircleL2Norm_prefixMultiplier_fourth (d : ℕ) {n : ℕ} (ξ : Fin n → ℂ)
    (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ)
    (hb : ∀ r i, b i≤k r i ∧ k r i≤b i+d) :
    phaseCircleL2Norm ξ (fun θ ↦ (phaseCirclePrefixMultiplier v₀ v θ)^2*
      phaseCircleLaurentPolynomial c k θ)≤
      (phaseMultiplierConstant (d+2)*phaseMultiplierConstant (d+1))*
        phaseMultiplierWeightedSquare (2*d+5) (fun i ↦ ‖ξ i‖) v₀ v*
        phaseCircleL2Norm ξ (phaseCircleLaurentPolynomial c k) := by
  let v' (i : Fin n) := v i*phaseTiltPrefixRotation ξ i
  let c' (r : I) := c r*phaseTiltLaurentRotation ξ (k r)
  have hP := phaseCircleL2Norm_eq_centered ξ (continuous_phaseCircleLaurentPolynomial c k)
    (phaseCircleLaurentPolynomial_comp_tilt ξ c k)
  have hC : Continuous (fun θ ↦ (phaseCirclePrefixMultiplier v₀ v θ)^2*phaseCircleLaurentPolynomial c k θ) :=
    ((continuous_phaseCirclePrefixMultiplier v₀ v).pow 2).mul (continuous_phaseCircleLaurentPolynomial c k)
  have hF : ∀ x : Fin n → ℝ,
      (phaseCirclePrefixMultiplier v₀ v (fun i ↦ phaseTiltCoordinate (ξ i) (x i)))^2*
        phaseCircleLaurentPolynomial c k (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=
        (phasePrefixMultiplier v₀ v' x)^2*phaseProductLaurentPolynomial c' k x := by
    intro x
    rw [phaseCirclePrefixMultiplier_comp_tilt ξ,phaseCircleLaurentPolynomial_comp_tilt ξ]
  rw [phaseCircleL2Norm_eq_centered ξ hC hF,hP]
  have hW : phaseMultiplierWeightedSquare (2*d+5) (fun i ↦ ‖ξ i‖) v₀ v' =
      phaseMultiplierWeightedSquare (2*d+5) (fun i ↦ ‖ξ i‖) v₀ v := by
    simp only [phaseMultiplierWeightedSquare,v',norm_mul,norm_phaseTiltPrefixRotation,mul_one]
  rw [← hW]
  exact phaseProductL2Norm_laurentPrefixMultiplier_fourth d _ (fun i ↦ norm_nonneg (ξ i)) v₀ v' c' k b hb

end NHBandPoisson
