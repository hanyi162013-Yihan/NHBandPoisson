module

public import NHBandPoisson.Asymptotic
public import NHBandPoisson.Intensity

/-! From a tail for a uniformly marked bulk eigenpair to the simultaneous
event in Theorem 1.1. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Read the squared block mass from the diagonal of the orthogonal
projector encoding a unit eigenline. -/
noncomputable def markedBlockMass (P : BandMatrix W ℓ) (b : Fin ℓ) : ℝ :=
  ∑ a : Fin W, (P (b, a) (b, a)).re

theorem markedBlockMass_lineProjector (v : BandVector W ℓ) (b : Fin ℓ) :
    markedBlockMass (lineProjector v) b = blockMass v b := by
  simp only [markedBlockMass, lineProjector_apply_diag, blockMass]

theorem continuous_markedBlockMass (b : Fin ℓ) :
    Continuous (fun P : BandMatrix W ℓ ↦ markedBlockMass P b) :=
  continuous_finsetSum _ fun a _ ↦ Complex.continuous_re.comp
    (continuous_id.matrix_elem (b, a) (b, a))

def badLineMarks (r q : ℝ) : Set (BandMatrix W ℓ) :=
  (⋃ b : Fin ℓ, ⋃ c : Fin ℓ,
    {P | Real.exp r * markedBlockMass P c < markedBlockMass P b}) ∪
  (⋃ i : Site W ℓ, {P | q * markedBlockMass P i.1 < (P i i).re})

theorem measurableSet_badLineMarks (r q : ℝ) :
    MeasurableSet (badLineMarks (W := W) (ℓ := ℓ) r q) := by
  refine (MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun c ↦ ?_).union
    (MeasurableSet.iUnion fun i ↦ ?_)
  · exact measurableSet_lt
      ((continuous_const.mul (continuous_markedBlockMass c)).measurable)
      (continuous_markedBlockMass b).measurable
  · exact measurableSet_lt
      ((continuous_const.mul (continuous_markedBlockMass i.1)).measurable)
      (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).measurable

def badEigenpairMarks (δ r q : ℝ) : Set (EigenpairMark W ℓ) :=
  bulk δ ×ˢ badLineMarks r q

theorem measurableSet_badEigenpairMarks (δ r q : ℝ) :
    MeasurableSet (badEigenpairMarks (W := W) (ℓ := ℓ) δ r q) :=
  (isCompact_bulk δ).isClosed.measurableSet.prod (measurableSet_badLineMarks r q)

private theorem indexedRightEigenpair_eq_of_unit {A : BandMatrix W ℓ}
    (hA : A.charpoly.Separable) {z : ℂ} {v : BandVector W ℓ}
    (hv : totalMass v = 1) (he : RightEigenpair A z v) :
    ∃ j, indexedRightEigenpair j A = (z, lineProjector v) := by
  have hz := (exists_unit_rightEigenpair_iff_isRoot A z).1 ⟨v, hv, he⟩
  have hroot := (Polynomial.mem_roots A.charpoly_monic.ne_zero).2 hz
  obtain ⟨j, hzj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).1 hroot
  obtain ⟨w, hw, hew, hP⟩ := orderedRightLine_spec hA j
  rw [hzj] at hew
  exact ⟨j, Prod.ext hzj
    (hP.trans (rightEigenpair_lineProjector_unique hA hw hv hew he))⟩

theorem one_le_count_of_profileRightBad {δ r q : ℝ} {A : BandMatrix W ℓ}
    (hA : A.charpoly.Separable) (hbad : A ∈ profileRightBad δ r q) :
    1 ≤ rightEigenpairCount (badEigenpairMarks δ r q) A := by
  rcases hbad with hratio | hcoordinate
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hratio
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hb
    obtain ⟨z, hz, v, hv, he, hgt⟩ := hc
    obtain ⟨j, hj⟩ := indexedRightEigenpair_eq_of_unit hA hv he
    apply one_le_rightEigenpairCount (j := j)
    rw [hj]
    exact ⟨hz, Or.inl (Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2
      ⟨c, by simpa only [Set.mem_ofPred_eq, markedBlockMass_lineProjector]
        using sub_pos.mp hgt⟩⟩)⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hcoordinate
    obtain ⟨z, hz, v, hv, he, hgt⟩ := hi
    obtain ⟨j, hj⟩ := indexedRightEigenpair_eq_of_unit hA hv he
    apply one_le_rightEigenpairCount (j := j)
    rw [hj]
    exact ⟨hz, Or.inr (Set.mem_iUnion.2 ⟨i, by
      simpa only [Set.mem_ofPred_eq, markedBlockMass_lineProjector, lineProjector_apply_diag]
        using sub_pos.mp hgt⟩)⟩

/-- The actual probability of a violating eigenvector is bounded by the
expected marked count, i.e. N times the normalized joint intensity. -/
theorem measure_profileRightBad_le_intensity (hW : 0 < W) (hℓ : 0 < ℓ) (δ r q : ℝ) :
    matrixLaw W ℓ (profileRightBad δ r q) ≤
      ((W * ℓ : ℕ) : ℝ≥0∞) * rightEigenpairIntensity W ℓ (badEigenpairMarks δ r q) := by
  let s := badEigenpairMarks (W := W) (ℓ := ℓ) δ r q
  have hs : MeasurableSet s := measurableSet_badEigenpairMarks δ r q
  have hcover := (ae_charpoly_separable (ℓ := ℓ) hW).mono fun _ hA hbad ↦
    one_le_count_of_profileRightBad (δ := δ) (r := r) (q := q) hA hbad
  have hmarkov : matrixLaw W ℓ {A | 1 ≤ rightEigenpairCount s A} ≤
      ∫⁻ A, rightEigenpairCount s A ∂matrixLaw W ℓ := by
    simpa only [one_mul] using
      mul_meas_ge_le_lintegral₀ (measurable_rightEigenpairCount hs).aemeasurable 1
  calc
    _ ≤ _ := (measure_mono_ae hcover).trans hmarkov
    _ = _ := (lintegral_rightEigenpairCount hs).trans
      (rightEigenpairCountingMeasure_eq hW hℓ s)

/-- The joint-intensity input at the exponent used before the union bound. -/
def FiniteIntensityProfileEstimate : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ W ℓ : ℕ, W₀ ≤ W → 1 ≤ W → 4 ≤ ℓ → ℓ ≤ W →
        rightEigenpairIntensity W ℓ
          (badEigenpairMarks δ (logMassScale C W ℓ) (coordinateScale C W ℓ)) ≤
            ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-(D + 1)))

/-- Joint-intensity input with the quadratic mass-range correction. -/
def FiniteIntensityProfileEstimateWithQuadratic (a : ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → δ < 1 → 0 < D →
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧
      ∀ W ℓ : ℕ, W₀ ≤ W → 1 ≤ W → 4 ≤ ℓ → ℓ ≤ W →
        rightEigenpairIntensity W ℓ
          (badEigenpairMarks δ (logMassScaleWithQuadratic a C W ℓ) (coordinateScale C W ℓ)) ≤
            ENNReal.ofReal (((W * ℓ : ℕ) : ℝ) ^ (-(D + 1)))

theorem finiteBulkProfileEstimateWithQuadratic_of_intensity (a : ℝ)
    (h : FiniteIntensityProfileEstimateWithQuadratic a) : FiniteBulkProfileEstimateWithQuadratic a := by
  intro δ D hδ₀ hδ₁ hD
  obtain ⟨C, W₀, hC, h⟩ := h δ D hδ₀ hδ₁ hD
  refine ⟨C, W₀, hC, ?_⟩
  intro W ℓ hw₀ hw hℓ hℓw
  have hℓpos : 0 < ℓ := (by decide : 0 < 4).trans_le hℓ
  refine (measure_profileRightBad_le_intensity hw hℓpos _ _ _).trans
    ((mul_le_mul_of_nonneg_left (h W ℓ hw₀ hw hℓ hℓw) zero_le).trans_eq ?_)
  rw [← ENNReal.ofReal_natCast (W * ℓ), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  set N : ℝ := ((W * ℓ : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hw hℓpos)
  calc
    N * N ^ (-(D + 1)) = N ^ (1 + -(D + 1)) := by
      rw [Real.rpow_add hN, Real.rpow_one]
    _ = N ^ (-D) := by
      congr 1
      ring

theorem finiteBulkProfileEstimate_of_intensity (h : FiniteIntensityProfileEstimate) :
    FiniteBulkProfileEstimate := by
  have h' : FiniteIntensityProfileEstimateWithQuadratic 0 := by
    simpa only [FiniteIntensityProfileEstimateWithQuadratic, FiniteIntensityProfileEstimate,
      logMassScaleWithQuadratic_zero] using h
  simpa only [FiniteBulkProfileEstimateWithQuadratic, FiniteBulkProfileEstimate,
    logMassScaleWithQuadratic_zero] using finiteBulkProfileEstimateWithQuadratic_of_intensity 0 h'

theorem theorem1_1_of_finiteIntensityProfileEstimateWithQuadratic (a : ℝ)
    (h : FiniteIntensityProfileEstimateWithQuadratic a) : Theorem1_1 :=
  theorem1_1_of_finiteBulkProfileEstimateWithQuadratic a
    (finiteBulkProfileEstimateWithQuadratic_of_intensity a h)

theorem theorem1_1_of_finiteIntensityProfileEstimate (h : FiniteIntensityProfileEstimate) :
    Theorem1_1 :=
  theorem1_1_of_finiteBulkProfileEstimate (finiteBulkProfileEstimate_of_intensity h)

end NHBandPoisson
