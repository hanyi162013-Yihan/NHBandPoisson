module

public import NHBandPoisson.ProjectiveIntensity
public import NHBandPoisson.ResidualJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Compactness.Lindelof

/-! Sum the projective branches and remove exceptional sets from the intensity. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_pinnedDiagonal_joint (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedDiagonal p.1 i p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  have hv := (continuous_pinnedVector i).comp
    (continuous_snd : Continuous (Prod.snd : BandMatrix W ℓ × BandVector W ℓ → BandVector W ℓ))
  have hm := continuous_fst.matrix_mulVec hv
  unfold pinnedDiagonal
  exact ((measurable_pi_apply i).comp measurable_snd).sub
    ((((continuous_apply j).comp hm).measurable).div (((continuous_apply j).comp hv).measurable))

theorem measurable_pinnedMatrix_joint (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedMatrix p.1 i p.2) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro k
  have h : Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦
      Matrix.diagonal (pinnedDiagonal p.1 i p.2)) :=
    continuous_id.matrix_diagonal.measurable.comp (measurable_pinnedDiagonal_joint i)
  exact (measurable_fst.eval_matrix (i := j) (j := k)).add (h.eval_matrix (i := j) (j := k))

/-- The Gaussian diagonal density times the absolute Jacobian in the pinned chart. -/
noncomputable def pinnedIntensityWeight (O : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det‖ ^ 2 /
    ∏ j, ‖pinnedVector i x j‖ ^ 2) *
      diagonalDensity W ℓ (pinnedDiagonal O i x)

theorem measurable_pinnedIntensityWeight (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedIntensityWeight p.1 i p.2) := by
  have h := (continuous_pinnedResidualJacobianMatrix i).matrix_det.norm.pow 2
  have hp : Continuous (fun x : BandVector W ℓ ↦ ∏ j, ‖pinnedVector i x j‖ ^ 2) := by
    apply continuous_finsetProd
    intro j _
    exact (((continuous_apply j).comp (continuous_pinnedVector i)).norm).pow 2
  unfold pinnedIntensityWeight
  exact (ENNReal.measurable_ofReal.comp
    ((h.measurable.comp ((measurable_pinnedMatrix_joint i).prodMk measurable_snd)).div
      (hp.measurable.comp measurable_snd))).mul
        ((measurable_diagonalDensity W ℓ).comp (measurable_pinnedDiagonal_joint i))

theorem pinnedIntensityWeight_eq (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    pinnedIntensityWeight O i x =
      ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal O i) x).det| *
        diagonalDensity W ℓ (pinnedDiagonal O i x) := by
  rw [pinnedIntensityWeight, pinnedDiagonal_abs_det_fderiv O i hx,
    pinnedResidual_abs_det_fderiv]

/-- The chart point with a simple spectrum belongs to precisely one spectral branch. -/
theorem iUnion_pinnedBranch (O : BandMatrix W ℓ) (i : Site W ℓ) :
    (⋃ j, pinnedBranch O i j) =
      {x | x ∈ pinnedDomain i ∧ (pinnedMatrix O i x).charpoly.Separable} := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hx⟩
    exact ⟨hx.1, hx.2.1⟩
  · rintro ⟨hx, hs⟩
    let A := pinnedMatrix O i x
    have hv : pinnedVector i x ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    have he : Module.End.HasEigenvector A.mulVecLin (x i) (pinnedVector i x) :=
      ⟨Module.End.mem_eigenspace_iff.2 (pinnedMatrix_rightEigenpair O i hx), hv⟩
    have hz := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin (x i)).1
      (Module.End.hasEigenvalue_of_hasEigenvector he)
    rw [Matrix.charpoly_mulVecLin] at hz
    obtain ⟨j, hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A (x i)).1
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).2 hz)
    exact ⟨j, hx, hs, hj⟩

theorem pairwise_disjoint_pinnedBranch (O : BandMatrix W ℓ) (i : Site W ℓ) :
    Pairwise (fun j k ↦ Disjoint (pinnedBranch O i j) (pinnedBranch O i k)) :=
  fun _ _ hjk ↦ Set.disjoint_left.2 fun _ hj hk ↦
    hjk (orderedEigenvalues_injective_of_separable hj.2.1 (hj.2.2.trans hk.2.2.symm))

theorem measurableSet_pinnedBranch_joint (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    MeasurableSet {p : BandMatrix W ℓ × BandVector W ℓ | p.2 ∈ pinnedBranch p.1 i j} :=
  ((measurableSet_pinnedDomain i).preimage measurable_snd).inter
    ((measurableSet_charpoly_separable.preimage (measurable_pinnedMatrix_joint i)).inter
      (measurableSet_eq_fun ((measurable_orderedEigenvalues.eval (a := j)).comp
        (measurable_pinnedMatrix_joint i)) ((measurable_pi_apply i).comp measurable_snd)))

/-- Sum the labelled area formulas to get a single integral over the chart. -/
theorem lintegral_countingMeasure_pinnedCoordinates_unlabelled (hW : 0 < W) (hℓ : 4 ≤ ℓ)
    (i : Site W ℓ) {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ) =
      ∫⁻ b, ∫⁻ x in {x | x ∈ pinnedDomain i ∧
          (pinnedMatrix (assembleOffDiagonal b) i x).charpoly.Separable},
        pinnedIntensityWeight (assembleOffDiagonal b) i x * F x
        ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ := by
  let O (b : OffDiagonalEntry W ℓ → ℂ) := assembleOffDiagonal b
  let J (p : BandMatrix W ℓ × BandVector W ℓ) := pinnedIntensityWeight p.1 i p.2 * F p.2
  have hJ : Measurable J := (measurable_pinnedIntensityWeight i).mul (hF.comp measurable_snd)
  let K (j : Fin (Fintype.card (Site W ℓ))) (b : OffDiagonalEntry W ℓ → ℂ) :=
    ∫⁻ x in pinnedBranch (O b) i j, J (O b, x) ∂(volume : Measure (BandVector W ℓ))
  have hK (j : Fin (Fintype.card (Site W ℓ))) : Measurable (K j) := by
    have hm := (hJ.indicator (measurableSet_pinnedBranch_joint i j)).lintegral_prod_right'
      (ν := (volume : Measure (BandVector W ℓ)))
    have h := hm.comp (continuous_assembleOffDiagonal W ℓ).measurable
    convert h using 1
    funext b
    dsimp only [K]
    rw [← lintegral_indicator (measurableSet_pinnedBranch (O b) i j)]
    apply lintegral_congr
    intro x
    let S := {p : BandMatrix W ℓ × BandVector W ℓ | p.2 ∈ pinnedBranch p.1 i j}
    change (pinnedBranch (O b) i j).indicator (fun y ↦ J (O b, y)) x = S.indicator J (O b, x)
    by_cases hx : x ∈ pinnedBranch (O b) i j
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (O b, x) ∈ S from hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (O b, x) ∉ S from hx)]
  rw [lintegral_countingMeasure_pinnedCoordinates hW hℓ i hF]
  have he (j : Fin (Fintype.card (Site W ℓ))) :
      (∫⁻ b, ∫⁻ x in pinnedBranch (O b) i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal (O b) i) x).det| *
          (diagonalDensity W ℓ (pinnedDiagonal (O b) i x) * F x)
        ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ) =
          ∫⁻ b, K j b ∂offDiagonalLaw W ℓ := by
    apply lintegral_congr
    intro b
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_pinnedBranch (O b) i j)] with x hx
    change _ = pinnedIntensityWeight (O b) i x * F x
    rw [pinnedIntensityWeight_eq (O b) i hx.1, mul_assoc]
  simp only [← show O = assembleOffDiagonal from rfl, he]
  rw [← lintegral_finsetSum Finset.univ (fun j _ ↦ hK j)]
  apply lintegral_congr
  intro b
  change (∑ j, ∫⁻ x in pinnedBranch (O b) i j, J (O b, x) ∂volume) = _
  have h := lintegral_biUnion_finset (μ := (volume : Measure (BandVector W ℓ)))
    (s := Finset.univ) (t := pinnedBranch (O b) i)
    ((pairwise_disjoint_pinnedBranch (O b) i).set_pairwise _)
    (fun j _ ↦ measurableSet_pinnedBranch (O b) i j) (fun x ↦ J (O b, x))
  simp only [Finset.mem_univ, Set.iUnion_true, iUnion_pinnedBranch] at h
  exact h.symm

private theorem contDiffAt_pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    ContDiffAt ℝ 1 (pinnedDiagonal O i) x := by
  have hproj (j : Site W ℓ) : ContDiffAt ℝ 1 (fun y : BandVector W ℓ ↦ y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site W ℓ ↦ ℂ) j).contDiff.contDiffAt
  have hv (j : Site W ℓ) : ContDiffAt ℝ 1 (fun y ↦ pinnedVector i y j) x := by
    by_cases hj : j = i
    · simpa only [pinnedVector, ite_eq_left hj] using
        (contDiffAt_const (c := (1 : ℂ)) : ContDiffAt ℝ 1 _ x)
    · simpa only [pinnedVector, ite_eq_right hj] using hproj j
  apply contDiffAt_pi.2
  intro j
  change ContDiffAt ℝ 1 (fun y : BandVector W ℓ ↦ y i -
    (∑ k, O j k * pinnedVector i y k) / pinnedVector i y j) x
  have hsum : ContDiffAt ℝ 1 (fun y : BandVector W ℓ ↦ ∑ k, O j k * pinnedVector i y k) x :=
    ContDiffAt.sum (fun k _ ↦ contDiffAt_const.mul (hv k))
  simp only [div_eq_mul_inv]
  exact (hproj i).sub (hsum.mul ((hv j).inv (hx j)))

private theorem exists_open_injOn_pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i)
    (hd : (fderiv ℝ (pinnedDiagonal O i) x).det ≠ 0) :
    ∃ U : Set (BandVector W ℓ), IsOpen U ∧ x ∈ U ∧ Set.InjOn (pinnedDiagonal O i) U := by
  let D := fderiv ℝ (pinnedDiagonal O i) x
  let E := D.toContinuousLinearEquivOfDetNeZero hd
  have hE : (E : BandVector W ℓ →L[ℝ] BandVector W ℓ) = D :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero D hd
  have h : HasStrictFDerivAt (pinnedDiagonal O i) (E : BandVector W ℓ →L[ℝ] BandVector W ℓ) x := by
    rw [hE]
    exact (contDiffAt_pinnedDiagonal O i hx).hasStrictFDerivAt one_ne_zero
  let e := h.toOpenPartialHomeomorph (pinnedDiagonal O i)
  exact ⟨e.source, e.open_source, h.mem_toOpenPartialHomeomorph_source, e.injOn⟩

private theorem pinnedDiagonal_abs_det_pos (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i)
    (hj : (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det ≠ 0) :
    0 < |(fderiv ℝ (pinnedDiagonal O i) x).det| := by
  rw [pinnedDiagonal_abs_det_fderiv O i hx, pinnedResidual_abs_det_fderiv]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hj))
    (Finset.prod_pos fun j _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hx j)))

set_option maxHeartbeats 800000 in
private theorem volume_bad_noncritical_pinned_zero (O : BandMatrix W ℓ) (i : Site W ℓ)
    (hbad : (volume : Measure (BandVector W ℓ))
      {d | ¬ (O + Matrix.diagonal d).charpoly.Separable} = 0) :
    (volume : Measure (BandVector W ℓ)) {x | x ∈ pinnedDomain i ∧
      ¬ (pinnedMatrix O i x).charpoly.Separable ∧
      (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det ≠ 0} = 0 := by
  let μ : Measure (BandVector W ℓ) := volume
  let f := pinnedDiagonal O i
  let S : Set (BandVector W ℓ) := {x | x ∈ pinnedDomain i ∧ ¬ (pinnedMatrix O i x).charpoly.Separable ∧
    (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det ≠ 0}
  have hS : MeasurableSet S := by
    have hD : Measurable (fun p : BandMatrix W ℓ × BandVector W ℓ ↦
        (pinnedResidualJacobianMatrix p.1 i p.2).det) :=
      (continuous_pinnedResidualJacobianMatrix i).matrix_det.measurable
    have hPair : Measurable (fun x : BandVector W ℓ ↦ (pinnedMatrix O i x, x)) :=
      (measurable_pinnedMatrix O i).prodMk measurable_id
    have hJ : Measurable (fun x : BandVector W ℓ ↦
        (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det) := by
      change Measurable ((fun p : BandMatrix W ℓ × BandVector W ℓ ↦
        (pinnedResidualJacobianMatrix p.1 i p.2).det) ∘ (fun x ↦ (pinnedMatrix O i x, x)))
      exact hD.comp hPair
    exact (measurableSet_pinnedDomain i).inter
      ((measurableSet_charpoly_separable.preimage (measurable_pinnedMatrix O i)).compl.inter
        (measurableSet_eq_fun hJ measurable_const).compl)
  have hpos (x : S) : 0 < |(fderiv ℝ f x).det| :=
    pinnedDiagonal_abs_det_pos O i x.property.1 x.property.2.2
  have hcover (x : S) : ∃ U : Set (BandVector W ℓ), IsOpen U ∧ x.val ∈ U ∧ Set.InjOn f U :=
    exists_open_injOn_pinnedDiagonal O i x.property.1 (abs_pos.mp (hpos x))
  choose U hUo hxU hUinj using hcover
  have hsub : S ⊆ ⋃ x : S, U x := fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨r, hr, hsr⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hUo hsub
  have hzero (j : S) : μ (S ∩ U j) = 0 := by
    let T := S ∩ U j
    have ht : MeasurableSet T := hS.inter (hUo j).measurableSet
    have hd (x : BandVector W ℓ) (hx : x ∈ T) : HasFDerivWithinAt f (fderiv ℝ f x) T x :=
      (differentiableAt_pinnedDiagonal O i hx.1.1).hasFDerivAt.hasFDerivWithinAt
    have hi : μ (f '' T) = 0 := by
      apply measure_mono_null _ hbad
      rintro y ⟨x, hx, rfl⟩
      exact hx.1.2.1
    have hz := (lintegral_abs_det_fderiv_eq_addHaar_image μ ht hd
      ((hUinj j).mono Set.inter_subset_right)).trans hi
    have hm := aemeasurable_ofReal_abs_det_fderivWithin μ ht hd
    have ha := (lintegral_eq_zero_iff' hm).1 hz
    have hh : ∀ᵐ _x ∂μ.restrict T, False := by
      filter_upwards [ha, ae_restrict_mem ht] with x hx hw
      exact (ENNReal.ofReal_pos.mpr (hpos ⟨x, hw.1⟩)).ne' hx
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hh
  have hnull : μ (⋃ j ∈ r, S ∩ U j) = 0 :=
    (measure_biUnion_null_iff hr).2 (fun j _ ↦ hzero j)
  refine measure_mono_null ?_ hnull
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hsr hx)
  obtain ⟨hj', hxu⟩ := Set.mem_iUnion.1 hj
  exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj', hx, hxu⟩⟩

private theorem volume_absolutelyContinuous_diagonalLaw (hW : 0 < W) :
    (volume : Measure (BandVector W ℓ)) ≪ diagonalLaw W ℓ := by
  rw [diagonalLaw_eq_withDensity hW]
  apply withDensity_absolutelyContinuous' (measurable_diagonalDensity W ℓ).aemeasurable
  exact ae_of_all _ fun d ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    rw [entryDensity_eq_radial hW]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private theorem setLIntegral_pinnedIntensityWeight_eq (O : BandMatrix W ℓ) (i : Site W ℓ)
    (hbad : (volume : Measure (BandVector W ℓ))
      {d | ¬ (O + Matrix.diagonal d).charpoly.Separable} = 0) (F : BandVector W ℓ → ℝ≥0∞) :
    (∫⁻ x in {x | x ∈ pinnedDomain i ∧ (pinnedMatrix O i x).charpoly.Separable},
        pinnedIntensityWeight O i x * F x) =
      ∫⁻ x in pinnedDomain i, pinnedIntensityWeight O i x * F x := by
  let T := {x | x ∈ pinnedDomain i ∧ (pinnedMatrix O i x).charpoly.Separable}
  have hT : MeasurableSet T := (measurableSet_pinnedDomain i).inter
    (measurableSet_charpoly_separable.preimage (measurable_pinnedMatrix O i))
  change (∫⁻ x in T, pinnedIntensityWeight O i x * F x) = _
  rw [← lintegral_indicator hT, ← lintegral_indicator (measurableSet_pinnedDomain i)]
  apply lintegral_congr_ae
  have hae : ∀ᵐ x : BandVector W ℓ ∂volume, ¬ (x ∈ pinnedDomain i ∧
      ¬ (pinnedMatrix O i x).charpoly.Separable ∧
      (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det ≠ 0) := by
    rw [ae_iff]
    simpa only [not_not] using volume_bad_noncritical_pinned_zero O i hbad
  filter_upwards [hae] with x hx
  by_cases hd : x ∈ pinnedDomain i
  · by_cases hs : (pinnedMatrix O i x).charpoly.Separable
    · rw [Set.indicator_of_mem (show x ∈ T from ⟨hd, hs⟩), Set.indicator_of_mem hd]
    · have hzero : (pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x).det = 0 := by
        by_contra hn
        exact hx ⟨hd, hs, hn⟩
      rw [Set.indicator_of_notMem (show x ∉ T from fun h ↦ hs h.2),
        Set.indicator_of_mem hd, pinnedIntensityWeight, hzero]
      simp
  · rw [Set.indicator_of_notMem (show x ∉ T from fun h ↦ hd h.1), Set.indicator_of_notMem hd]

private theorem lintegral_pinnedIntensityWeight_swap (i : Site W ℓ)
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ b, ∫⁻ x in pinnedDomain i, pinnedIntensityWeight (assembleOffDiagonal b) i x * F x
        ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ) =
      ∫⁻ x in pinnedDomain i, (∫⁻ b, pinnedIntensityWeight (assembleOffDiagonal b) i x
        ∂offDiagonalLaw W ℓ) * F x ∂(volume : Measure (BandVector W ℓ)) := by
  let μ := (volume : Measure (BandVector W ℓ)).restrict (pinnedDomain i)
  let ν := offDiagonalLaw W ℓ
  let J (p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ) :=
    pinnedIntensityWeight (assembleOffDiagonal p.1) i p.2
  let K (p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ) := J p * F p.2
  have hb : Measurable (fun p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ ↦
      (assembleOffDiagonal p.1, p.2)) :=
    ((continuous_assembleOffDiagonal W ℓ).measurable.comp measurable_fst).prodMk measurable_snd
  have hJ : Measurable J := by
    change Measurable ((fun p : BandMatrix W ℓ × BandVector W ℓ ↦ pinnedIntensityWeight p.1 i p.2) ∘
      (fun p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ ↦ (assembleOffDiagonal p.1, p.2)))
    exact (measurable_pinnedIntensityWeight i).comp hb
  have hK : Measurable K := hJ.mul (hF.comp measurable_snd)
  change (∫⁻ b, ∫⁻ x, K (b, x) ∂μ ∂ν) = ∫⁻ x, (∫⁻ b, J (b, x) ∂ν) * F x ∂μ
  rw [← lintegral_prod K hK.aemeasurable, lintegral_prod_symm' K hK]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun b ↦ J (b, x)) := hJ.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ b, J (b, x) * F x ∂ν) = _
  exact lintegral_mul_const (F x) hm

theorem setLIntegral_pinnedIntensityWeight_eq_of_ae_separable
    (hW : 0<W) (O : BandMatrix W ℓ) (i : Site W ℓ)
    (h : ∀ᵐ d ∂diagonalLaw W ℓ, (O+Matrix.diagonal d).charpoly.Separable)
    (F : BandVector W ℓ → ℝ≥0∞) :
    (∫⁻ x in {x | x∈pinnedDomain i ∧ (pinnedMatrix O i x).charpoly.Separable},
      pinnedIntensityWeight O i x*F x)=∫⁻ x in pinnedDomain i, pinnedIntensityWeight O i x*F x :=
  setLIntegral_pinnedIntensityWeight_eq O i
    (volume_absolutelyContinuous_diagonalLaw hW (ae_iff.1 h)) F

theorem ae_setLIntegral_pinnedIntensityWeight_eq (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ∀ᵐ b ∂offDiagonalLaw W ℓ, ∀ F : BandVector W ℓ → ℝ≥0∞,
      (∫⁻ x in {x | x∈pinnedDomain i ∧ (pinnedMatrix (assembleOffDiagonal b) i x).charpoly.Separable},
        pinnedIntensityWeight (assembleOffDiagonal b) i x*F x) =
      ∫⁻ x in pinnedDomain i, pinnedIntensityWeight (assembleOffDiagonal b) i x*F x := by
  let O (b : OffDiagonalEntry W ℓ → ℂ) := assembleOffDiagonal b
  have hae := ae_good_diagonal_given_offDiagonal hW hℓ (Fintype.equivFin (Site W ℓ) i)
  filter_upwards [hae] with b hb F
  have hbad : (volume : Measure (BandVector W ℓ)) {d | ¬ (O b+Matrix.diagonal d).charpoly.Separable}=0 :=
    volume_absolutelyContinuous_diagonalLaw hW (ae_iff.1 (hb.mono fun d h ↦ h.1))
  exact setLIntegral_pinnedIntensityWeight_eq (O b) i hbad F

/-- Density in the pinned projective chart after discarding the exceptional sets. -/
theorem lintegral_countingMeasure_pinnedCoordinates_density (hW : 0 < W) (hℓ : 4 ≤ ℓ)
    (i : Site W ℓ) {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates i p) ∂rightEigenpairCountingMeasure W ℓ) =
      ∫⁻ x in pinnedDomain i, (∫⁻ b, pinnedIntensityWeight (assembleOffDiagonal b) i x
        ∂offDiagonalLaw W ℓ) * F x ∂(volume : Measure (BandVector W ℓ)) := by
  rw [lintegral_countingMeasure_pinnedCoordinates_unlabelled hW hℓ i hF]
  rw [← lintegral_pinnedIntensityWeight_swap i hF]
  exact lintegral_congr_ae ((ae_setLIntegral_pinnedIntensityWeight_eq hW hℓ i).mono (fun _ h ↦ h F))

end NHBandPoisson
