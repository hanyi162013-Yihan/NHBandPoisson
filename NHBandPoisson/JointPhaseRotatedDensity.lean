module

public import NHBandPoisson.JointPhaseDetGibbs
public import NHBandPoisson.JointPhaseRotatedBlockLaw
public import NHBandPoisson.JointPhaseBondTiltBounds
public import NHBandPoisson.JointPhaseRotationMeasure
public import NHBandPoisson.TiltedCircleFourthIntegral

/-! The rotated weight factors into the phase-independent potential,
the product of relative bond tilts, and the determinant moment. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace NHBandPoisson

variable {n W : ℕ}

noncomputable def pathPhaseAlignedDetPrefactor (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ) :
    (Fin (2*n+1) → ℂ) → ℝ :=
  pathPhaseInterleavedDetWeight W σ u t z
    (Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t))

noncomputable def pathPhaseAlignedGibbsWeight (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (κ width : ℝ) : (Fin (2*n+1) → ℂ) → ℝ≥0∞ :=
  phaseGibbsWeight (pathPhaseGram u t κ z) (pathPhaseVertexMask n) κ width
    (pathPhaseAlignedDetPrefactor W σ u t z)

theorem measurable_pathPhaseAlignedGibbsWeight (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ) (κ width : ℝ) :
    Measurable (pathPhaseAlignedGibbsWeight W σ u t z κ width) :=
  measurable_phaseGibbsWeight _ _ _ _ (measurable_pathPhaseInterleavedDetWeight _ _ _ _ _ _)

theorem pathPhaseAlignedDetPrefactor_rotate (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (g : Fin (2*n+1) → ℂ) (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    pathPhaseAlignedDetPrefactor W σ u t z (pathPhaseRotateCoordinates ε g)=
      ∫ x, ‖(pathPhaseRotatedSampleMatrix W u t z (g ∘ pathPhaseEdgeIndex)
        (g ∘ pathPhaseVertexIndex) ε x).det‖^4 ∂pathPhaseNoiseLaw W n σ := by
  have hY : pathPhaseRotateCoordinates ε g ∘ pathPhaseEdgeIndex=
      fun e ↦ ε e.castSucc*g (pathPhaseEdgeIndex e) := by
    funext e
    simp [pathPhaseRotateCoordinates]
  have hU : pathPhaseRotateCoordinates ε g ∘ pathPhaseVertexIndex=
      fun i ↦ ε i*g (pathPhaseVertexIndex i) := by
    funext j
    simp [pathPhaseRotateCoordinates]
  unfold pathPhaseAlignedDetPrefactor pathPhaseInterleavedDetWeight
  rw [hY,hU,pathPhaseDetWeight_rotate _ _ _ _ _ _ _ _ hε]
  simp only [pathPhaseRotatedSampleMatrix,pathPhaseNonamplitudeSample,pathPhaseAugmentedAmplitude,
    Function.comp_apply]
  rw [add_comm (pathAmplitudeExpansion u t (fun e ↦ ε e.castSucc*g (pathPhaseEdgeIndex e)))]
  rfl

theorem integrable_pathPhaseRotatedSample_detFourth (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (y : Fin n → ℂ) (w ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    Integrable (fun x ↦ ‖(pathPhaseRotatedSampleMatrix W u t z y w ε x).det‖^4)
      (pathPhaseNoiseLaw W n σ) := by
  let T := pathPhaseMixedColumnRotation (W := W) ε
  let M := pathPhaseLiftMatrix W (pathPhaseAugmentedAmplitude u t (fun e ↦ ε e.castSucc*y e))+
    pathPhaseEntryAction T ((-z) • pathPhaseTransverseMean W u t w)
  have hI := (measurePreserving_pathPhaseMixedColumnRotation (W := W) σ ε hε).integrable_comp_of_integrable
    (integrable_det_pow_pathPhaseProjectNoise σ u t M 4)
  have hMatrix (x : PathPhaseNoiseSample W n) : pathPhaseRotatedSampleMatrix W u t z y w ε x=
      M+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix (pathPhaseSampleEntryAction T x)) := by
    simp only [pathPhaseRotatedSampleMatrix,pathPhaseNonamplitudeSample,pathPhaseNoiseMatrix_sampleEntryAction,
      T,M,pathPhaseEntryAction_add,pathPhaseProjectNoise_mixedColumnRotation,add_assoc]
  change Integrable (fun x ↦ ‖(M+pathPhaseProjectNoise u t
    (pathPhaseNoiseMatrix (pathPhaseSampleEntryAction T x))).det‖^4) _ at hI
  simpa only [hMatrix] using hI

theorem continuous_pathPhaseRotatedSampleMatrix_prefix (u t : Fin (n+1) → ℝ) (z : ℂ)
    (y : Fin n → ℂ) (w : Fin (n+1) → ℂ) :
    Continuous (fun p : (Fin n → PhaseAngleCircle) × PathPhaseNoiseSample W n ↦
      pathPhaseRotatedSampleMatrix W u t z y w (pathPhasePrefixUnit p.1) p.2) := by
  apply continuous_matrix
  intro p q
  let X := (Fin n → PhaseAngleCircle) × PathPhaseNoiseSample W n
  have hN : Continuous (fun x : X ↦ pathPhaseNonamplitudeSample W u t z w x.2 p q) := by
    unfold pathPhaseNonamplitudeSample
    simp only [Matrix.add_apply]
    exact continuous_const.add ((((continuous_pathPhaseProjectNoise u t).comp continuous_pathPhaseNoiseMatrix).matrix_elem p q).comp continuous_snd)
  have hA : Continuous (fun x : X ↦ pathPhaseLiftMatrix W
      (pathPhaseAugmentedAmplitude u t (fun e ↦ pathPhasePrefixUnit x.1 e.castSucc*y e)) p q) := by
    by_cases hpq : p.2=0 ∧ q.2=0
    · simp only [pathPhaseLiftMatrix,Matrix.of_apply,hpq,true_and,ite_true,pathPhaseAugmentedAmplitude,
        Matrix.add_apply,pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      apply Continuous.add _ continuous_const
      apply continuous_finsetSum
      intro e _
      exact (((continuous_pathPhasePrefixUnit e.castSucc).comp continuous_fst).mul continuous_const).mul continuous_const
    · simpa only [pathPhaseLiftMatrix,Matrix.of_apply,hpq,ite_false] using
        (continuous_const : Continuous (fun _ : X ↦ (0:ℂ)))
  have hE : Continuous (fun x : X ↦ pathPhaseMixedColumnRotation (pathPhasePrefixUnit x.1) p q) := by
    by_cases hpq : p.2=0 ∧ q.2≠0
    · simp only [pathPhaseMixedColumnRotation,ite_eq_left hpq]
      exact
        (continuous_pathPhasePrefixUnit q.1).comp (continuous_fst : Continuous (Prod.fst : X → _))
    · simpa only [pathPhaseMixedColumnRotation,hpq,ite_false] using
        (continuous_const : Continuous (fun _ : X ↦ (1:ℂ)))
  exact hA.add (hN.mul hE)

theorem pathPhaseRotateCoordinates_mem_domain_iff (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖=1) (g : Fin (2*n+1) → ℂ) :
    pathPhaseRotateCoordinates ε g∈phaseGibbsDomain (pathPhaseVertexMask n) ↔
      g∈phaseGibbsDomain (pathPhaseVertexMask n) := by
  simp only [phaseGibbsDomain,Set.mem_ofPred_eq,pathPhaseRotateCoordinates,norm_mul,hε,one_mul]

theorem pathPhaseAlignedGibbsWeight_prefix (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ) (κ width : ℝ)
    (g : Fin (2*n+1) → ℂ) (θ : Fin n → PhaseAngleCircle) :
    let A := pathPhaseGram u t κ z
    let ξ := pathPhaseBondTilt A width g
    let C := (phaseGibbsDomain (pathPhaseVertexMask n)).indicator
      (fun g' ↦ ENNReal.ofReal (Real.exp (-width*pathPhasePotentialBase A κ g'))) g
    pathPhaseAlignedGibbsWeight W σ u t z κ width (pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g)=
      C*(phaseCircleTiltWeight ξ θ*
        ∫⁻ x, ENNReal.ofReal (‖(pathPhaseRotatedSampleMatrix W u t z (g ∘ pathPhaseEdgeIndex)
          (g ∘ pathPhaseVertexIndex) (pathPhasePrefixUnit θ) x).det‖^4) ∂pathPhaseNoiseLaw W n σ) := by
  intro A ξ C
  have hD := pathPhaseRotateCoordinates_mem_domain_iff (pathPhasePrefixUnit θ) (norm_pathPhasePrefixUnit θ) g
  by_cases hg : g∈phaseGibbsDomain (pathPhaseVertexMask n)
  · have hRot := hD.mpr hg
    unfold pathPhaseAlignedGibbsWeight phaseGibbsWeight
    rw [Set.indicator_of_mem hRot,pathPhaseAlignedDetPrefactor_rotate W σ u t z g (pathPhasePrefixUnit θ) (nnnorm_pathPhasePrefixUnit θ)]
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_pathPhaseRotatedSample_detFourth σ u t z _ _ _ (nnnorm_pathPhasePrefixUnit θ))
      (ae_of_all _ (fun _ ↦ by positivity))]
    rw [exp_phaseGibbsEnergy_prefix_factor _ (isHermitian_pathPhaseGram u t κ z) (pathPhaseGram_band u t κ z)]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    simp only [C,A,ξ,Set.indicator_of_mem hg,phaseCircleTiltWeight]
    ring
  · have hRot := fun h ↦ hg (hD.mp h)
    simp only [pathPhaseAlignedGibbsWeight,phaseGibbsWeight,Set.indicator_of_notMem hRot,C,
      Set.indicator_of_notMem hg,zero_mul]

end NHBandPoisson
