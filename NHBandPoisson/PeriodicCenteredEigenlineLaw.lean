module

public import NHBandPoisson.PeriodicUniformAnchorLaw

/-! Centering at a sampled maximizing block gives a size-biased
matrix law independent of the original anchor. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical Matrix

namespace NHBandPoisson

theorem map_withDensity_comp_of_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {T : X → Y} (hT : MeasurePreserving T μ ν) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ T)).map T = ν.withDensity w := by
  ext B hB
  rw [Measure.map_apply hT.measurable hB, withDensity_apply _ (hT.measurable hB),
    withDensity_apply _ hB, ← lintegral_indicator (hT.measurable hB), ← lintegral_indicator hB]
  have he : (T ⁻¹' B).indicator (w ∘ T) = B.indicator w ∘ T := by
    funext x
    by_cases h : T x ∈ B <;> simp [Function.comp_apply, h]
  rw [he]
  exact hT.lintegral_comp (hw.indicator hB)

variable {W L : ℕ} [NeZero L]

def centerAtRingAnchor (p : BandMatrix W L × Fin L) : BandMatrix W L × Fin L :=
  (rotateRingBlocks p.2 p.1, p.2)

theorem measurable_centerAtRingAnchor : Measurable (centerAtRingAnchor (W := W) (L := L)) := by
  apply measurable_from_prod_countable_left
  intro b
  exact ((measurePreserving_rotateRingBlocks (W := W) b).measurable).prodMk measurable_const

def centeredEigenlineLaw (left : Bool) (j : Fin (Fintype.card (Site W L))) :
    Measure (BandMatrix W L) :=
  (L : ℝ≥0∞) • (matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j 0)

theorem map_weightedMaximizer_rotate_to_zero (left : Bool) (j : Fin (Fintype.card (Site W L)))
    (b : Fin L) :
    ((matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j b)).map (rotateRingBlocks b) =
      (matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j 0) := by
  have he : (fun A : BandMatrix W L ↦ orientedLineMaximizerWeight left A j b) =
      (fun A ↦ orientedLineMaximizerWeight left A j 0) ∘ rotateRingBlocks b := by
    funext A
    change _ = orientedLineMaximizerWeight left (rotateRingBlocks b A) j 0
    rw [orientedLineMaximizerWeight_rotate, zero_add]
  rw [he]
  exact map_withDensity_comp_of_measurePreserving (measurePreserving_rotateRingBlocks b)
    (measurable_orientedLineMaximizerWeight left j 0)

theorem map_orientedLineAnchorLaw_centerAtRingAnchor (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    (orientedLineAnchorLaw left j).map centerAtRingAnchor =
      (centeredEigenlineLaw left j).prod (uniformOn (univ : Set (Fin L))) := by
  have : IsProbabilityMeasure (orientedLineAnchorLaw left j) :=
    isProbabilityMeasure_orientedLineAnchorLaw (NeZero.pos L) left j
  have : Nonempty (Fin L) := ⟨0⟩
  let ν := (matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j 0)
  apply Measure.ext_prod
  intro D C hD hC
  have hApply : ((orientedLineAnchorLaw left j).map centerAtRingAnchor) (D ×ˢ C) =
      ∑ b : Fin L, if b ∈ C then ν D else 0 := by
    rw [Measure.map_apply measurable_centerAtRingAnchor (hD.prod hC), orientedLineAnchorLaw,
      Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro b _
    let f (A : BandMatrix W L) := (A, b)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hf (measurable_centerAtRingAnchor (hD.prod hC)), preimage_preimage]
    change ((matrixLaw W L).withDensity (fun A ↦ orientedLineMaximizerWeight left A j b))
      ((centerAtRingAnchor ∘ f) ⁻¹' (D ×ˢ C)) = _
    by_cases hb : b ∈ C
    · have he : (centerAtRingAnchor ∘ f) ⁻¹' (D ×ˢ C) = rotateRingBlocks b ⁻¹' D := by
        ext A
        simp [centerAtRingAnchor, f, hb]
      rw [he, ite_eq_left hb, ← Measure.map_apply (measurePreserving_rotateRingBlocks b).measurable hD,
        map_weightedMaximizer_rotate_to_zero]
    · have he : (centerAtRingAnchor ∘ f) ⁻¹' (D ×ˢ C) = ∅ := by
        ext A
        simp [centerAtRingAnchor, f, hb]
      rw [he, ite_eq_right hb, measure_empty]
  rw [hApply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Measure.prod_prod, uniformOn_univ,
    Fintype.card_fin, centeredEigenlineLaw, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  let C' := (Finset.univ.filter (fun b : Fin L ↦ b ∈ C))
  have hSet : (C' : Set (Fin L)) = C := by ext b; simp [C']
  have hCount : Measure.count C = (C'.card : ℝ≥0∞) :=
    (congrArg Measure.count hSet).symm.trans (Measure.count_apply_finset C')
  rw [hCount]
  change (C'.card : ℝ≥0∞) * ν D = ((L : ℝ≥0∞) * ν D) * ((L : ℝ≥0∞)⁻¹ * C'.card)
  calc
    _ = ((L : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)) * (ν D * C'.card) := by
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne L) (ENNReal.natCast_ne_top L), one_mul, mul_comm]
    _ = _ := by ac_rfl

theorem map_fst_centerAtRingAnchor (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    (orientedLineAnchorLaw left j).map (fun p ↦ (centerAtRingAnchor p).1) = centeredEigenlineLaw left j := by
  have : Nonempty (Fin L) := ⟨0⟩
  change (orientedLineAnchorLaw left j).map (Prod.fst ∘ centerAtRingAnchor) = _
  rw [← Measure.map_map measurable_fst measurable_centerAtRingAnchor, map_orientedLineAnchorLaw_centerAtRingAnchor,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem isProbabilityMeasure_centeredEigenlineLaw (left : Bool)
    (j : Fin (Fintype.card (Site W L))) : IsProbabilityMeasure (centeredEigenlineLaw left j) := by
  have : IsProbabilityMeasure (orientedLineAnchorLaw left j) :=
    isProbabilityMeasure_orientedLineAnchorLaw (NeZero.pos L) left j
  rw [← map_fst_centerAtRingAnchor]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp measurable_centerAtRingAnchor).aemeasurable).mpr inferInstance

theorem centeredEigenlineLaw_absolutelyContinuous (left : Bool)
    (j : Fin (Fintype.card (Site W L))) : centeredEigenlineLaw left j ≪ matrixLaw W L := by
  intro U hU
  rw [centeredEigenlineLaw, Measure.smul_apply, withDensity_absolutelyContinuous _ _ hU, smul_zero]

theorem map_centeredEigenlineLaw_eq_of_invariant (left : Bool)
    (j : Fin (Fintype.card (Site W L))) {X : Type*} [MeasurableSpace X]
    (F : BandMatrix W L → X) (hF : Measurable F) (hInv : ∀ a A, F (rotateRingBlocks a A) = F A) :
    (centeredEigenlineLaw left j).map F = (matrixLaw W L).map F := by
  rw [← map_fst_centerAtRingAnchor, ← map_fst_orientedLineAnchorLaw (NeZero.pos L) left j]
  change ((orientedLineAnchorLaw left j).map (Prod.fst ∘ centerAtRingAnchor)).map F = _
  rw [Measure.map_map hF (measurable_fst.comp measurable_centerAtRingAnchor), Measure.map_map hF measurable_fst]
  exact congrArg ((orientedLineAnchorLaw left j).map) (funext fun p ↦ hInv p.2 p.1)

theorem orderedEigenvalues_rotateRingBlocks (a : Fin L) (A : BandMatrix W L) :
    orderedEigenvalues (rotateRingBlocks a A) = orderedEigenvalues A :=
  orderedEigenvalues_eq_of_charpoly_eq (charpoly_submatrix_siteEquiv A (ringBlockRotation W a))

theorem map_centeredEigenlineLaw_orderedEigenvalues (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    (centeredEigenlineLaw left j).map orderedEigenvalues = (matrixLaw W L).map orderedEigenvalues :=
  map_centeredEigenlineLaw_eq_of_invariant left j orderedEigenvalues measurable_orderedEigenvalues
    orderedEigenvalues_rotateRingBlocks

theorem map_orientedLineAnchorLaw_orderedEigenvalues (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    (orientedLineAnchorLaw left j).map (fun p ↦ (orderedEigenvalues p.1, p.2)) =
      ((matrixLaw W L).map orderedEigenvalues).prod (uniformOn (univ : Set (Fin L))) :=
  map_orientedLineAnchorLaw_eq_product left j orderedEigenvalues measurable_orderedEigenvalues
    orderedEigenvalues_rotateRingBlocks

theorem ae_centeredEigenlineLaw_blockZero_maximizes (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    ∀ᵐ A ∂centeredEigenlineLaw left j,
      IsBlockMassMaximizer (markedBlockMass (orderedRightLine (if left then Aᴴ else A) j)) 0 := by
  let F (A : BandMatrix W L) := markedBlockMass (orderedRightLine (if left then Aᴴ else A) j)
  have hF (b : Fin L) : Measurable (fun A ↦ F A b) := by
    have hAdj : Measurable (fun A : BandMatrix W L ↦ if left then Aᴴ else A) := by
      cases left
      · exact measurable_id
      · exact (continuous_adjoint W L).measurable
    exact (continuous_markedBlockMass b).measurable.comp ((measurable_orderedRightLine j).comp hAdj)
  let U : Set (BandMatrix W L) := {A | IsBlockMassMaximizer (F A) 0}
  have hU : MeasurableSet U := by
    have he : U = ⋂ b, {A | F A b ≤ F A 0} := by ext A; simp [U, IsBlockMassMaximizer]
    rw [he]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le (hF b) (hF 0)
  change centeredEigenlineLaw left j Uᶜ = 0
  rw [centeredEigenlineLaw, Measure.smul_apply, withDensity_apply _ hU.compl]
  have hZero (A : BandMatrix W L) (hA : A ∈ Uᶜ) : orientedLineMaximizerWeight left A j 0 = 0 := by
    change blockMaximizerWeight (F A) 0 = 0
    have hNot : (0 : Fin L) ∉ blockMaximizerSet (F A) := by
      simpa [U, blockMaximizerSet] using hA
    exact ite_eq_right hNot
  rw [setLIntegral_congr_fun hU.compl hZero, lintegral_zero, smul_zero]

theorem ae_centeredEigenlineLaw_actualEigenline (hW : 0 < W) (left : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    ∀ᵐ A ∂centeredEigenlineLaw left j,
      let B := if left then Aᴴ else A
      ∃ v : BandVector W L, totalMass v = 1 ∧ RightEigenpair B (orderedEigenvalues B j) v ∧
        orderedRightLine B j = lineProjector v ∧ IsBlockMassMaximizer (blockMass v) 0 := by
  have hAC := centeredEigenlineLaw_absolutelyContinuous left j
  have hSimple : ∀ᵐ A ∂centeredEigenlineLaw left j, (if left then Aᴴ else A).charpoly.Separable := by
    apply (Measure.ae_le_iff_absolutelyContinuous.mpr hAC)
    cases left
    · exact ae_charpoly_separable hW
    · have hs : ∀ᵐ A ∂(matrixLaw W L).map Matrix.conjTranspose, A.charpoly.Separable := by
        rw [matrixLaw_map_adjoint W L]
        exact ae_charpoly_separable hW
      exact (ae_map_iff (continuous_adjoint W L).measurable.aemeasurable
        measurableSet_charpoly_separable).mp hs
  filter_upwards [hSimple, ae_centeredEigenlineLaw_blockZero_maximizes left j] with A hA hMax
  obtain ⟨v, hv, hE, hP⟩ := orderedRightLine_spec hA j
  refine ⟨v, hv, hE, hP, ?_⟩
  simpa only [hP, IsBlockMassMaximizer, markedBlockMass_lineProjector] using hMax

end NHBandPoisson
