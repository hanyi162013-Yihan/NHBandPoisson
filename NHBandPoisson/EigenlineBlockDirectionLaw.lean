module

public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.CoordinateTail
public import NHBandPoisson.PoissonSelectedLocations
public import NHBandPoisson.KacRice
public import NHBandPoisson.LeftEigenlineKernel
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! Under the periodic eigenpair intensity the normalized coordinate
shares have an independent spherical Gaussian law in each block. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function TopologicalSpace
open scoped ENNReal Matrix

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ}

def squaredDirectionShares {I : Type*} (v : I → ℂ) : I → ℝ :=
  fun i ↦ ‖v i‖ ^ 2

theorem measurable_squaredDirectionShares {I : Type*} : Measurable (squaredDirectionShares (I := I)) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).norm.pow_const 2

def sphericalCoordinateShareLaw (W : ℕ) : Measure (Fin W → ℝ) :=
  (kernelSphereLaw (Fin W)).map squaredDirectionShares

instance : IsProbabilityMeasure (sphericalCoordinateShareLaw W) :=
  (Measure.isProbabilityMeasure_map_iff measurable_squaredDirectionShares.aemeasurable).mpr inferInstance

def blockCoordinateShareLaw (W L : ℕ) : Measure (Fin L → Fin W → ℝ) :=
  Measure.pi fun _ ↦ sphericalCoordinateShareLaw W

instance : IsProbabilityMeasure (blockCoordinateShareLaw W L) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin L ↦ sphericalCoordinateShareLaw W))

def eigenlineCoordinateShares (P : BandMatrix W L) (b : Fin L) (i : Fin W) : ℝ :=
  (P (b, i) (b, i)).re / markedBlockMass P b

theorem measurable_eigenlineCoordinateShares : Measurable (eigenlineCoordinateShares (W := W) (L := L)) :=
  Measurable.of_eval fun b ↦ Measurable.of_eval fun i ↦
    (Complex.continuous_re.comp (continuous_id.matrix_elem (b, i) (b, i))).measurable.div
      (continuous_markedBlockMass b).measurable

def spectralAndBlockMasses (p : EigenpairMark W L) : ℂ × (Fin L → ℝ) :=
  (p.1, fun b ↦ markedBlockMass p.2 b)

theorem measurable_spectralAndBlockMasses : Measurable (spectralAndBlockMasses (W := W) (L := L)) :=
  measurable_fst.prodMk (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)

def blockUnitaryHaar (W L : ℕ) : Measure (Fin L → ComplexUnitary (Fin W)) :=
  Measure.pi fun _ ↦ complexUnitaryHaar (Fin W)

instance : IsProbabilityMeasure (blockUnitaryHaar W L) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin L ↦ complexUnitaryHaar (Fin W)))

def unitaryBlockMark (U : Fin L → ComplexUnitary (Fin W)) (p : EigenpairMark W L) : EigenpairMark W L :=
  conjugateEigenpairMark (diagonalBlockMatrix fun b ↦ (U b).val) p

theorem continuous_unitaryBlockDiagonal :
    Continuous (fun U : Fin L → ComplexUnitary (Fin W) ↦ diagonalBlockMatrix fun b ↦ (U b).val) := by
  apply continuous_matrix
  intro i j
  by_cases h : i.1 = j.1
  · simp only [diagonalBlockMatrix, Matrix.of_apply, if_pos h]
    exact ((continuous_subtype_val.comp (continuous_apply i.1)).matrix_elem i.2 j.2)
  · simp only [diagonalBlockMatrix, Matrix.of_apply, if_neg h]
    exact continuous_const

theorem measurable_unitaryBlockMark :
    Measurable (fun q : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W)) ↦ unitaryBlockMark q.2 q.1) := by
  have : SecondCountableTopology (ComplexUnitary (Fin W)) := inferInstance
  have : OpensMeasurableSpace (Fin L → ComplexUnitary (Fin W)) := inferInstance
  have : SecondCountableTopology (Fin L → ComplexUnitary (Fin W)) := inferInstance
  have hD := (continuous_unitaryBlockDiagonal (W := W) (L := L)).comp
    (continuous_snd : Continuous (Prod.snd : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W)) → _))
  exact ((continuous_fst.comp continuous_fst).prodMk
    ((hD.mul (continuous_snd.comp continuous_fst)).mul hD.matrix_conjTranspose)).measurable

theorem ae_indexedRightEigenpairCounting_positiveBlockProjector
    (μ : Measure (BandMatrix W L)) (hW : 0 < W)
    (hSep : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hNZ : ∀ᵐ A ∂μ, ∀ z v, totalMass v = 1 → RightEigenpair A z v → ∀ i, v i ≠ 0) :
    ∀ᵐ p ∂(∑ j : Fin (Fintype.card (Site W L)), μ.map (indexedRightEigenpair j)),
      p.2 ∈ lineProjector '' {v | totalMass v = 1} ∧ ∀ b, 0 < markedBlockMass p.2 b := by
  let E := lineProjector '' {v : BandVector W L | totalMass v = 1}
  have hE : MeasurableSet E := (isCompact_unitVectors.image continuous_lineProjector).isClosed.measurableSet
  have hM : MeasurableSet {p : EigenpairMark W L | p.2 ∈ E ∧ ∀ b, 0 < markedBlockMass p.2 b} := by
    rw [show {p : EigenpairMark W L | p.2 ∈ E ∧ ∀ b, 0 < markedBlockMass p.2 b} =
      Prod.snd ⁻¹' E ∩ ⋂ b : Fin L, {p | 0 < markedBlockMass p.2 b} by ext p; simp]
    exact (measurable_snd hE).inter (MeasurableSet.iInter fun b ↦ measurableSet_lt measurable_const
      ((continuous_markedBlockMass b).measurable.comp measurable_snd))
  rw [ae_finsetSum_measure_iff]
  intro j _
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hM).mpr
  filter_upwards [hSep, hNZ] with A hA hNonzero
  obtain ⟨v, hv, hEig, hP⟩ := orderedRightLine_spec hA j
  change orderedRightLine A j ∈ E ∧ ∀ b, 0 < markedBlockMass (orderedRightLine A j) b
  rw [hP]
  exact ⟨mem_image_of_mem _ hv, fun b ↦ by
    rw [markedBlockMass_lineProjector]
    exact blockMass_pos_of_coords_ne_zero hW v (hNonzero _ _ hv hEig) b⟩

theorem ae_rightEigenpairIntensity_positiveBlockProjector (hW : 0 < W) (hL : 4 ≤ L) :
    ∀ᵐ p ∂rightEigenpairIntensity W L, p.2 ∈ lineProjector '' {v | totalMass v = 1} ∧
      ∀ b, 0 < markedBlockMass p.2 b := by
  unfold rightEigenpairIntensity
  apply Measure.ae_smul_measure
  exact ae_indexedRightEigenpairCounting_positiveBlockProjector (matrixLaw W L) hW
    (ae_charpoly_separable hW) (ae_unit_rightEigenpair_coords_ne_zero hW hL)

theorem spectralAndBlockMasses_unitaryBlockMark_lineProjector
    (U : Fin L → ComplexUnitary (Fin W)) (z : ℂ) (v : BandVector W L) :
    spectralAndBlockMasses (unitaryBlockMark U (z, lineProjector v)) =
      spectralAndBlockMasses (z, lineProjector v) := by
  let A (b : Fin L) := (U b).val
  let D := diagonalBlockMatrix A
  refine Prod.ext rfl ?_
  funext b
  change markedBlockMass (D * lineProjector v * Dᴴ) b = markedBlockMass (lineProjector v) b
  rw [← lineProjector_mulVec, markedBlockMass_lineProjector, markedBlockMass_lineProjector]
  exact blockMass_diagonalBlockMatrix_mulVec A (fun b ↦ complexUnitary_conjTranspose_mul (U b)) v b

theorem eigenlineCoordinateShares_unitaryBlockMark_lineProjector (U : Fin L → ComplexUnitary (Fin W))
    (z : ℂ) (v : BandVector W L) (hV : ∀ b, 0 < blockMass v b) (b : Fin L) :
    eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2 b =
      squaredDirectionShares ((U b).val *ᵥ normalizedGaussianDirection (fun i ↦ v (b, i))) := by
  let A (c : Fin L) := (U c).val
  let D := diagonalBlockMatrix A
  let t := Real.sqrt (blockMass v b)
  have ht : 0 < t := Real.sqrt_pos_of_pos (hV b)
  have ht₂ : t ^ 2 = blockMass v b := Real.sq_sqrt (hV b).le
  funext i
  change ((D * lineProjector v * Dᴴ) (b, i) (b, i)).re / markedBlockMass (D * lineProjector v * Dᴴ) b = _
  rw [← lineProjector_mulVec, lineProjector_apply_diag, markedBlockMass_lineProjector,
    blockMass_diagonalBlockMatrix_mulVec A (fun c ↦ complexUnitary_conjTranspose_mul (U c)),
    diagonalBlockMatrix_mulVec_block]
  unfold squaredDirectionShares normalizedGaussianDirection
  rw [Matrix.mulVec_smul]
  change _ = ‖(↑t⁻¹ : ℂ) * (A b *ᵥ (fun j ↦ v (b, j))) i‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le), inv_pow, ht₂]
  exact div_eq_inv_mul _ _


theorem map_blockUnitaryHaar_eigenlineCoordinateShares (hW : 0 < W)
    (z : ℂ) (v : BandVector W L) (hV : ∀ b, 0 < blockMass v b) :
    (blockUnitaryHaar W L).map (fun U ↦ eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2) =
      blockCoordinateShareLaw W L := by
  have : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  let w (b : Fin L) := normalizedGaussianDirection (fun i ↦ v (b, i))
  have hLength (b : Fin L) : directionLengthSq (w b) = 1 := by
    apply directionLengthSq_normalizedGaussianDirection
    intro h
    have hPos : 0 < directionLengthSq (fun i ↦ v (b, i)) := hV b
    exact hPos.ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  let G (b : Fin L) (U : ComplexUnitary (Fin W)) := squaredDirectionShares (U.val *ᵥ w b)
  have hG (b : Fin L) : Measurable (G b) :=
    measurable_squaredDirectionShares.comp (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hPt : (fun U ↦ eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2) =
      (fun U b ↦ G b (U b)) := by
    funext U b
    exact eigenlineCoordinateShares_unitaryBlockMark_lineProjector U z v hV b
  rw [hPt, blockUnitaryHaar, Measure.pi_map_pi (fun b ↦ (hG b).aemeasurable), blockCoordinateShareLaw]
  congr 1
  funext b
  change (complexUnitaryHaar (Fin W)).map (squaredDirectionShares ∘ fun U : ComplexUnitary (Fin W) ↦ U.val *ᵥ w b) = _
  rw [← Measure.map_map measurable_squaredDirectionShares
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable,
    map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw (hLength b), sphericalCoordinateShareLaw]

theorem map_rightEigenpairIntensity_unitaryBlockMark (U : Fin L → ComplexUnitary (Fin W)) :
    (rightEigenpairIntensity W L).map (unitaryBlockMark U) = rightEigenpairIntensity W L := by
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  have hM : Measurable (unitaryBlockMark U) := measurable_conjugateEigenpairMark D
  ext E hE
  let f : EigenpairMark W L → ℝ≥0∞ := E.indicator 1
  have hF : Measurable f := measurable_const.indicator hE
  change (rightEigenpairIntensity W L).map (unitaryBlockMark U) E = _
  calc
    _ = ∫⁻ p, f p ∂(rightEigenpairIntensity W L).map (unitaryBlockMark U) :=
      (lintegral_indicator_one hE).symm
    _ = ∫⁻ p, f (unitaryBlockMark U p) ∂rightEigenpairIntensity W L := lintegral_map hF hM
    _ = ∫⁻ p, f p ∂rightEigenpairIntensity W L :=
      lintegral_rightEigenpairIntensity_conjugation (fun b ↦ (U b).val)
        (fun b ↦ complexUnitary_mul_conjTranspose (U b)) (fun b ↦ complexUnitary_conjTranspose_mul (U b)) hF
    _ = _ := lintegral_indicator_one hE

theorem map_prod_unitaryBlockMark_of_invariant (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ]
    (hInv : ∀ U : Fin L → ComplexUnitary (Fin W), μ.map (unitaryBlockMark U) = μ) :
    (μ.prod (blockUnitaryHaar W L)).map (fun p ↦ unitaryBlockMark p.2 p.1) = μ := by
  let ν := blockUnitaryHaar W L
  let G (q : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W))) := unitaryBlockMark q.2 q.1
  have hG : Measurable G := measurable_unitaryBlockMark
  ext E hE
  rw [Measure.map_apply hG hE, Measure.prod_apply_symm (hG hE)]
  have hTerm (U : Fin L → ComplexUnitary (Fin W)) : μ ((fun p ↦ (p, U)) ⁻¹' (G ⁻¹' E)) = μ E := by
    change μ ((unitaryBlockMark U) ⁻¹' E) = _
    have hU : Measurable (unitaryBlockMark U) := measurable_conjugateEigenpairMark _
    rw [← Measure.map_apply hU hE, hInv U]
  change (∫⁻ U, μ ((fun p ↦ (p, U)) ⁻¹' (G ⁻¹' E)) ∂ν) = _
  simp_rw [hTerm, lintegral_const, measure_univ, mul_one]

theorem map_prod_rightEigenpairIntensity_unitaryBlockMark (hW : 0 < W) (hL : 0 < L) :
    ((rightEigenpairIntensity W L).prod (blockUnitaryHaar W L)).map (fun p ↦ unitaryBlockMark p.2 p.1) =
      rightEigenpairIntensity W L := by
  have : IsProbabilityMeasure (rightEigenpairIntensity W L) := isProbabilityMeasure_rightEigenpairIntensity hW hL
  exact map_prod_unitaryBlockMark_of_invariant _ map_rightEigenpairIntensity_unitaryBlockMark

theorem map_eigenpairMeasure_blockCoordinateShares_of_unitaryInvariant
    (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ] (hW : 0 < W)
    (hInv : ∀ U : Fin L → ComplexUnitary (Fin W), μ.map (unitaryBlockMark U) = μ)
    (hGood : ∀ᵐ p ∂μ, p.2 ∈ lineProjector '' {v | totalMass v = 1} ∧ ∀ b, 0 < markedBlockMass p.2 b) :
    μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  let ν := blockUnitaryHaar W L
  let κ := blockCoordinateShareLaw W L
  let T (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  let G (q : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W))) := unitaryBlockMark q.2 q.1
  let F (q : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W))) := eigenlineCoordinateShares (G q).2
  let H (p : EigenpairMark W L × (Fin L → Fin W → ℝ)) := (spectralAndBlockMasses p.1, p.2)
  have hT : Measurable T := measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hG : Measurable G := measurable_unitaryBlockMark
  have hF : Measurable F := measurable_eigenlineCoordinateShares.comp (measurable_snd.comp hG)
  have hH : Measurable H := measurable_spectralAndBlockMasses.prodMap measurable_id
  have hLaw : ∀ᵐ p ∂μ, ν.map (fun U ↦ F (p, U)) = κ := by
    filter_upwards [hGood] with p hp
    obtain ⟨v, hv, he⟩ := hp.1
    have hV (b : Fin L) : 0 < blockMass v b := by
      rw [← markedBlockMass_lineProjector, he]
      exact hp.2 b
    have hp' : (p.1, lineProjector v) = p := Prod.ext rfl he
    rw [← hp']
    exact map_blockUnitaryHaar_eigenlineCoordinateShares hW p.1 v hV
  have hEq : T ∘ G =ᵐ[μ.prod ν] H ∘ (fun p ↦ (p.1, F p)) := by
    have hFirst : MeasurePreserving (Prod.fst : EigenpairMark W L × (Fin L → ComplexUnitary (Fin W)) → _)
        (μ.prod ν) μ := measurePreserving_fst
    filter_upwards [hFirst.quasiMeasurePreserving.ae hGood] with p hp
    obtain ⟨v, hv, he⟩ := hp.1
    have hp' : (p.1.1, lineProjector v) = p.1 := Prod.ext rfl he
    change (spectralAndBlockMasses (unitaryBlockMark p.2 p.1), F p) = (spectralAndBlockMasses p.1, F p)
    refine Prod.ext ?_ rfl
    change spectralAndBlockMasses (unitaryBlockMark p.2 p.1) = spectralAndBlockMasses p.1
    rw [← hp']
    exact spectralAndBlockMasses_unitaryBlockMark_lineProjector p.2 p.1.1 v
  have hRandom : (μ.prod ν).map G = μ := map_prod_unitaryBlockMark_of_invariant μ hInv
  change μ.map T = (μ.map spectralAndBlockMasses).prod κ
  calc
    _ = ((μ.prod ν).map G).map T := by rw [hRandom]
    _ = _ := ?_
  rw [Measure.map_map hT hG, Measure.map_congr hEq,
    ← Measure.map_map hH (measurable_fst.prodMk hF), map_prod_state_dependent_readout μ ν κ F hF hLaw]
  change (μ.prod κ).map (Prod.map spectralAndBlockMasses id) = _
  rw [← Measure.map_prod_map _ _ measurable_spectralAndBlockMasses measurable_id, Measure.map_id]


theorem map_rightEigenpairIntensity_blockCoordinateShares (hW : 0 < W) (hL : 4 ≤ L) :
    (rightEigenpairIntensity W L).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((rightEigenpairIntensity W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  have : IsProbabilityMeasure (rightEigenpairIntensity W L) := isProbabilityMeasure_rightEigenpairIntensity hW (by omega)
  exact map_eigenpairMeasure_blockCoordinateShares_of_unitaryInvariant _ hW
    map_rightEigenpairIntensity_unitaryBlockMark (ae_rightEigenpairIntensity_positiveBlockProjector hW hL)

theorem map_rightEigenpairCountingMeasure_blockCoordinateShares (hW : 0 < W) (hL : 4 ≤ L) :
    (rightEigenpairCountingMeasure W L).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((rightEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  have hN : (0 : ℝ≥0∞) < (W * L : ℕ) := by exact_mod_cast Nat.mul_pos hW (by omega : 0 < L)
  have hMu : ((W * L : ℕ) : ℝ≥0∞) • rightEigenpairIntensity W L = rightEigenpairCountingMeasure W L := by
    rw [rightEigenpairIntensity, smul_smul, ENNReal.mul_inv_cancel hN.ne' (ENNReal.natCast_ne_top _), one_smul]
  have hT : Measurable (fun p : EigenpairMark W L ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  rw [← hMu, Measure.map_smul _ hT.aemeasurable, Measure.map_smul _ measurable_spectralAndBlockMasses.aemeasurable,
    map_rightEigenpairIntensity_blockCoordinateShares hW hL, Measure.prod_smul_left]

theorem map_eigenpairMeasure_conjugateSpectralMark_blockCoordinateShares_of_map
    (μ : Measure (EigenpairMark W L))
    (hMap : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L)) :
    (μ.map conjugateSpectralMark).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((μ.map conjugateSpectralMark).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  let T (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  let c (p : ℂ × (Fin L → ℝ)) := (Complex.conjCLE p.1, p.2)
  have hT : Measurable T := measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hc : Measurable c := (Complex.conjCLE.continuous.measurable.comp measurable_fst).prodMk measurable_snd
  change (μ.map conjugateSpectralMark).map T = _
  rw [Measure.map_map hT measurable_conjugateSpectralMark,
    Measure.map_map measurable_spectralAndBlockMasses measurable_conjugateSpectralMark]
  change μ.map (Prod.map c id ∘ T) =
    (μ.map (c ∘ spectralAndBlockMasses)).prod _
  rw [← Measure.map_map (hc.prodMap measurable_id) hT,
    show μ.map T = _ from hMap,
    ← Measure.map_prod_map _ _ hc measurable_id, Measure.map_id, Measure.map_map hc measurable_spectralAndBlockMasses]

theorem map_leftEigenpairCountingMeasure_blockCoordinateShares (hW : 0 < W) (hL : 4 ≤ L) :
    (leftEigenpairCountingMeasure W L).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      ((leftEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := by
  rw [leftEigenpairCountingMeasure_eq_map]
  exact map_eigenpairMeasure_conjugateSpectralMark_blockCoordinateShares_of_map _
    (map_rightEigenpairCountingMeasure_blockCoordinateShares hW hL)

theorem map_cond_eigenpairMeasure_blockCoordinateShares_of_map (μ : Measure (EigenpairMark W L)) [IsFiniteMeasure μ]
    (hMap : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L))
    {E : Set (ℂ × (Fin L → ℝ))} (hE : MeasurableSet E) :
    (cond μ (spectralAndBlockMasses ⁻¹' E)).map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (cond (μ.map spectralAndBlockMasses) E).prod (blockCoordinateShareLaw W L) := by
  let ν := μ.map spectralAndBlockMasses
  let κ := blockCoordinateShareLaw W L
  let T (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.map spectralAndBlockMasses))
  have hMP : MeasurePreserving T μ (ν.prod κ) :=
    ⟨measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd),
      hMap⟩
  change (cond μ (T ⁻¹' (Prod.fst ⁻¹' E))).map T = (cond ν E).prod κ
  rw [cond_map_of_measurePreserving hMP (measurable_fst hE), cond_prod_preimage_fst]

theorem map_cond_rightEigenpairIntensity_blockCoordinateShares (hW : 0 < W) (hL : 4 ≤ L)
    {E : Set (ℂ × (Fin L → ℝ))} (hE : MeasurableSet E) :
    (cond (rightEigenpairIntensity W L) (spectralAndBlockMasses ⁻¹' E)).map
      (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (cond ((rightEigenpairIntensity W L).map spectralAndBlockMasses) E).prod (blockCoordinateShareLaw W L) := by
  have : IsProbabilityMeasure (rightEigenpairIntensity W L) := isProbabilityMeasure_rightEigenpairIntensity hW (by omega)
  exact map_cond_eigenpairMeasure_blockCoordinateShares_of_map _
    (map_rightEigenpairIntensity_blockCoordinateShares hW hL) hE

end NHBandPoisson
