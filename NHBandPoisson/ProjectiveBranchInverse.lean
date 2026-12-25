module

public import NHBandPoisson.ProjectiveChart

/-! Inverse chart coordinates for measurable spectral branches. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Encode a marked line in the chart where its i-th coordinate is one.
The eigenvalue is stored at index i of the chart parameter. -/
noncomputable def pinnedCoordinates (i : Site W ℓ) (p : EigenpairMark W ℓ) : BandVector W ℓ :=
  fun k ↦ if k = i then p.1 else p.2 k i / p.2 i i

theorem measurable_pinnedCoordinates (i : Site W ℓ) :
    Measurable (pinnedCoordinates i) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases h : k = i
  · simpa only [pinnedCoordinates, ite_eq_left h] using
      (measurable_fst : Measurable (Prod.fst : EigenpairMark W ℓ → ℂ))
  · simp only [pinnedCoordinates, ite_eq_right h]
    exact (measurable_snd.eval_matrix (i := k) (j := i)).div
      (measurable_snd.eval_matrix (i := i) (j := i))

@[simp] theorem pinnedCoordinates_at_pin (i : Site W ℓ) (p : EigenpairMark W ℓ) :
    pinnedCoordinates i p i = p.1 := by simp [pinnedCoordinates]

theorem pinnedVector_of_coordinates (i : Site W ℓ) (z : ℂ) {v : BandVector W ℓ}
    (hi : v i ≠ 0) :
    pinnedVector i (pinnedCoordinates i (z, lineProjector v)) = (v i)⁻¹ • v := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [pinnedVector_at_pin, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  · change (if j = i then 1 else if j = i then z else
      (v j * Complex.conjCLE (v i)) / (v i * Complex.conjCLE (v i))) =
        (v i)⁻¹ * v j
    rw [ite_eq_right h, ite_eq_right h]
    have hconj : Complex.conjCLE (v i) ≠ 0 :=
      fun hz ↦ hi (Complex.conjCLE.injective (by simpa only [map_zero] using hz))
    field_simp [hi, hconj]

/-- Diagonals on which the labelled eigenpair lies in the all-nonzero chart. -/
def goodBranchDiagonal (O : BandMatrix W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
    Set (BandVector W ℓ) :=
  {d | (O + Matrix.diagonal d).charpoly.Separable ∧
    ∀ k, 0 < (orderedRightLine (O + Matrix.diagonal d) j k k).re}

theorem measurableSet_goodBranchDiagonal (O : BandMatrix W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : MeasurableSet (goodBranchDiagonal O j) := by
  have hm : Measurable (fun d : BandVector W ℓ ↦ O + Matrix.diagonal d) :=
    (continuous_const.add (continuous_id.matrix_diagonal)).measurable
  have hm' (k : Site W ℓ) :
      MeasurableSet {d : BandVector W ℓ | 0 < (orderedRightLine (O + Matrix.diagonal d) j k k).re} :=
    measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp
      (((measurable_orderedRightLine j).comp hm).eval_matrix (i := k) (j := k)))
  have h : goodBranchDiagonal O j = ((fun d ↦ O + Matrix.diagonal d) ⁻¹'
        {A : BandMatrix W ℓ | A.charpoly.Separable}) ∩
      ⋂ k : Site W ℓ, {d | 0 < (orderedRightLine (O + Matrix.diagonal d) j k k).re} := by
    ext d
    simp [goodBranchDiagonal]
  rw [h]
  exact (measurableSet_charpoly_separable.preimage hm).inter (MeasurableSet.iInter hm')

/-- Spectral coordinates solve the chart equations on a good diagonal. -/
theorem pinnedCoordinates_mem_branch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) {d : BandVector W ℓ}
    (hd : d ∈ goodBranchDiagonal O j) :
    let x := pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d))
    x ∈ pinnedBranch O i j ∧ pinnedDiagonal O i x = d := by
  let A := O + Matrix.diagonal d
  let z := orderedEigenvalues A j
  let P := orderedRightLine A j
  let x := pinnedCoordinates i (z, P)
  obtain ⟨v, _, he, hP⟩ := orderedRightLine_spec hd.1 j
  have hv (k : Site W ℓ) : v k ≠ 0 := by
    have h := hd.2 k
    change 0 < (P k k).re at h
    rw [show P = lineProjector v from hP, lineProjector_apply_diag] at h
    intro hz
    simp [hz] at h
  have hpin : pinnedVector i x = (v i)⁻¹ • v := by
    change pinnedVector i (pinnedCoordinates i (z, P)) = _
    rw [show P = lineProjector v from hP, pinnedVector_of_coordinates i z (hv i)]
  have hx : x ∈ pinnedDomain i := by
    intro k
    rw [hpin]
    exact mul_ne_zero (inv_ne_zero (hv i)) (hv k)
  have hz : x i = z := pinnedCoordinates_at_pin i _
  have hex : RightEigenpair A (x i) (pinnedVector i x) := by
    rw [hpin, hz]
    change A *ᵥ ((v i)⁻¹ • v) = z • ((v i)⁻¹ • v)
    rw [Matrix.mulVec_smul, show A *ᵥ v = z • v from he, smul_comm]
  have hd' : pinnedDiagonal O i x = d := pinnedDiagonal_eq_of_rightEigenpair O i hx hex
  have hA : pinnedMatrix O i x = A := congrArg (fun d ↦ O + Matrix.diagonal d) hd'
  exact ⟨⟨hx, hA ▸ hd.1, hA ▸ hz.symm⟩, hd'⟩

theorem pinnedDiagonal_mem_goodBranch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) {x : BandVector W ℓ}
    (hx : x ∈ pinnedBranch O i j) :
    pinnedDiagonal O i x ∈ goodBranchDiagonal O j := by
  refine ⟨hx.2.1, ?_⟩
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hx.2.1 j
  have hv₀ : v ≠ 0 := by
    intro hzero
    simp [hzero, totalMass, blockMass] at hv
  rw [hx.2.2] at he
  obtain ⟨c, hc⟩ := rightEigenpair_eq_smul_of_separable hx.2.1 hv₀ he
    (pinnedMatrix_rightEigenpair O i hx.1)
  intro k
  change 0 < (orderedRightLine (pinnedMatrix O i x) j k k).re
  rw [hP, lineProjector_apply_diag]
  apply sq_pos_of_pos
  apply norm_pos_iff.2
  intro hz
  have hh := congrFun hc k
  have hzero : pinnedVector i x k = 0 := by
    rw [← hh, Pi.smul_apply, smul_eq_mul, hz, mul_zero]
  exact hx.1 k hzero

theorem image_pinnedBranch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    pinnedDiagonal O i '' pinnedBranch O i j = goodBranchDiagonal O j := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact pinnedDiagonal_mem_goodBranch O i j hx
  · intro hd
    obtain ⟨hx, heq⟩ := pinnedCoordinates_mem_branch O i j hd
    exact ⟨_, hx, heq⟩

theorem pinnedCoordinates_pinnedMatrix (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) {x : BandVector W ℓ}
    (hx : x ∈ pinnedBranch O i j) :
    pinnedCoordinates i (indexedRightEigenpair j (pinnedMatrix O i x)) = x := by
  have hh := pinnedCoordinates_mem_branch O i j (pinnedDiagonal_mem_goodBranch O i j hx)
  exact pinnedDiagonal_injOn_branch O i j hh.1 hx hh.2

/-- Fixed off-diagonal change of variables, tested against any marked-eigenpair observable. -/
theorem pinnedBranch_weighted_lintegral (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) (μ : Measure (BandVector W ℓ)) [IsAddHaarMeasure μ]
    (g F : BandVector W ℓ → ℝ≥0∞) :
    (∫⁻ d in goodBranchDiagonal O j, g d *
      F (pinnedCoordinates i (indexedRightEigenpair j (O + Matrix.diagonal d))) ∂μ) =
      ∫⁻ x in pinnedBranch O i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal O i) x).det| *
          (g (pinnedDiagonal O i x) * F x) ∂μ := by
  rw [← image_pinnedBranch O i j, pinnedBranch_changeOfVariables]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedBranch O i j)] with x hx
  have heq := pinnedCoordinates_pinnedMatrix O i j hx
  change pinnedCoordinates i (indexedRightEigenpair j
    (O + Matrix.diagonal (pinnedDiagonal O i x))) = x at heq
  simp only [heq]

end NHBandPoisson
