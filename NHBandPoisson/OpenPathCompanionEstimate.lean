module

public import NHBandPoisson.BandPencilAnalyticEstimate
public import NHBandPoisson.OpenPencilLogArea
public import NHBandPoisson.PoissonDensityDiskCounts
public import NHBandPoisson.SpectralBoundaryNull

/-! Average the deterministic companion estimate over the open path
and its independent resampled row. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem lintegral_eigenvalueCount_closedBall_le_density {W ℓ : ℕ} (hW : 0<W) (hℓ : 0<ℓ)
    (c : ℂ) (R : ℝ) (B : ℝ≥0∞) (hB : ∀ w∈ball c R, finiteOpenDensity W ℓ w≤B) :
    (∫⁻ A : BandMatrix W ℓ, (eigenvalueCountIn A (closedBall c R):ℝ≥0∞) ∂openMatrixLaw W ℓ)≤
      ((W*ℓ:ℕ):ℝ≥0∞)*B*volume (ball c R) := by
  have hEq : ∀ᵐ A ∂openMatrixLaw W ℓ, eigenvalueCountIn A (closedBall c R)=eigenvalueCountIn A (ball c R) := by
    filter_upwards [ae_open_eigenvalues_notMem_sphere hW hℓ c R] with A hA
    unfold eigenvalueCountIn
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_ball,mem_closedBall]
    have hNe := hA j
    rw [mem_sphere] at hNe
    exact ⟨fun h ↦ lt_of_le_of_ne h hNe,le_of_lt⟩
  have hh : (∫⁻ A : BandMatrix W ℓ, (eigenvalueCountIn A (closedBall c R):ℝ≥0∞) ∂openMatrixLaw W ℓ) =
      expectedOpenDiskCount W ℓ c R := by
    unfold expectedOpenDiskCount
    apply lintegral_congr_ae
    filter_upwards [hEq] with A h
    rw [h,ENNReal.ofReal_natCast]
  exact hh ▸ expectedOpenDiskCount_le_of_pointwise_density hW hℓ c R B hB

set_option maxHeartbeats 2000000 in
theorem exists_openPencilCompanionCount_expectation_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ K>0, ∀ W ℓ : ℕ, 0<W → ∀ (i : Site W ℓ) (c : ℂ) {R r : ℝ},
      0<r → 8*r≤R → ball c (4*R)⊆bulk δ → ∀ B : ℝ≥0∞,
      (∀ w∈ball c (4*R), finiteOpenDensity W ℓ w≤B) →
      let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
      (∫⁻ A, ∫⁻ y, (∫⁻ x in ball c (2*R),
        (bandPencilCompanionCount A i (embeddedGaussianRow e y) x r:ℝ≥0∞))
        ∂Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W) ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (r/R)*
        (ENNReal.ofReal (K*Real.log (2*((W*ℓ:ℕ):ℝ)))*volume (ball c (4*R)))+
        ENNReal.ofReal (r*R)*(((W*ℓ:ℕ):ℝ≥0∞)*B*volume (ball c (4*R)))) := by
  obtain ⟨C,hC,hEst⟩ := exists_bandPencilCompanionCount_integrated_bound
  obtain ⟨K,hK,hLog⟩ := exists_openRowResolventDerivative_absLog_regionIntegral_le hδ hδ'
  refine ⟨C,hC,K,hK,?_⟩
  intro W ℓ hW i c R r hr hR hBulk B hB e
  let μ := openMatrixLaw W ℓ
  let ν := Measure.pi (fun _ : OpenRowColumns i ↦ entryLaw W)
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let V := ball c (4*R)
  let U := closedBall c (4*R)
  let T (A : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    ∫⁻ w in V, ENNReal.ofReal |Real.log ‖deriv (rowResolventQuotient A i (embeddedGaussianRow e y)) w‖|
  let D (A : BandMatrix W ℓ) := (eigenvalueCountIn A U:ℝ≥0∞)
  let a := ENNReal.ofReal (r/R)
  let b := ENNReal.ofReal (r*R)
  let F (A : BandMatrix W ℓ) (y : OpenRowColumns i → ℂ) :=
    ∫⁻ x in ball c (2*R), (bandPencilCompanionCount A i (embeddedGaussianRow e y) x r:ℝ≥0∞)
  have hσ : 0<σ := by dsimp [σ]; positivity
  have hℓ : 0<ℓ := Nat.zero_lt_of_lt i.1.isLt
  have hDm : Measurable D := by
    have h := (measurable_eigenvalueCountIn_real (W := W) (ℓ := ℓ) (S := U) measurableSet_closedBall).ennreal_ofReal
    simpa only [ENNReal.ofReal_natCast] using h
  have hPoint : ∀ᵐ A ∂μ, (∫⁻ y, F A y ∂ν)≤
      ENNReal.ofReal C*(a*(∫⁻ y, T A y ∂ν)+b*D A) := by
    filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW,
      ae_openCharpoly_coprime_principalMinors (ℓ := ℓ) hW] with A hS hCoprime
    let j : OpenRowColumns i := ⟨i,Or.inl rfl⟩
    have hj : e j=i := rfl
    have hY : ∀ᵐ y ∂ν, ∀ w, (shiftedDetPolynomial A).eval w=0 →
        (rowReplacementDetPolynomial A i (embeddedGaussianRow e y)).eval w≠0 := by
      simp only [ν,σ,entryLaw_eq_circularGaussian]
      exact ae_rowReplacementDetPolynomial_ne_zero_at_spectrum hσ A i e j hj
        (fun w hw ↦ shiftedPrincipalMinor_det_ne_zero_at_root_of_coprime A i (hCoprime i) hw)
    have h : ∀ᵐ y ∂ν, F A y≤ENNReal.ofReal C*(a*T A y+b*D A) := by
      filter_upwards [hY] with y hy
      exact hEst A i (embeddedGaussianRow e y) hS hy c hr hR
    refine (lintegral_mono_ae h).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const,measure_univ,mul_one]
  change (∫⁻ A, ∫⁻ y, F A y ∂ν ∂μ)≤_
  refine (lintegral_mono_ae hPoint).trans ?_
  have hD' : Measurable (fun A ↦ b*D A) := measurable_const.mul hDm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hD',
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul _ hDm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hLog W ℓ hW i V measurableSet_ball hBulk) zero_le
  · exact mul_le_mul_of_nonneg_left (lintegral_eigenvalueCount_closedBall_le_density hW hℓ c _ B hB) zero_le

end NHBandPoisson
