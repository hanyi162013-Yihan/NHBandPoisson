module

public import NHBandPoisson.OpenRightIrregularTail
public import NHBandPoisson.BoxInverseMarkJointIntegral
public import NHBandPoisson.JointPinnedAdjugateLines
public import NHBandPoisson.FiniteDensityFromInverseMoment

/-! Transfer the ordinary right-profile tail to the part of the
second inverse mark carried by irregular profiles. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {n k : ℕ}

theorem measurableSet_openPathScoreRegular (c : ℝ) :
    MeasurableSet {p : ℂ × (Fin n → ℝ) | OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c p.2} := by
  have hR (b : Fin (n+1)) : Measurable (fun y : Fin n → ℝ ↦ openPathVertexRatio y b) := by
    unfold openPathVertexRatio openPathVertexLeft openPathVertexRight
    apply Measurable.add (Measurable.add measurable_const ?_) ?_
    · apply Finset.measurable_fun_sum
      intro e _
      split
      · exact Real.continuous_exp.measurable.comp ((measurable_pi_apply e).neg)
      · exact measurable_const
    · apply Finset.measurable_fun_sum
      intro e _
      split
      · exact Real.continuous_exp.measurable.comp (measurable_pi_apply e)
      · exact measurable_const
  have hM (b : Fin (n+1)) : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
      openPathVertexMargin (fun _ ↦ ‖p.1‖^2) p.2 b) :=
    measurable_const.sub (((measurable_fst.norm.pow_const 2).const_mul 3).div ((hR b).comp measurable_snd))
  have h : {p : ℂ × (Fin n → ℝ) | OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c p.2} =
      (⋂ e : Fin n, {p | |p.2 e|≤Real.log 20}) ∩
      (⋂ b : Fin (n+1), {p | c≤openPathVertexMargin (fun _ ↦ ‖p.1‖^2) p.2 b}) := by
    ext p
    simp [OpenPathScoreRegular]
  rw [h]
  refine (MeasurableSet.iInter fun e ↦ ?_).inter (MeasurableSet.iInter fun b ↦ ?_)
  · have hE : Measurable (fun p : ℂ × (Fin n → ℝ) ↦ p.2 e) :=
      (measurable_pi_apply e).comp measurable_snd
    simpa only [Real.norm_eq_abs] using measurableSet_le hE.norm (measurable_const (a := Real.log 20))
  · exact measurableSet_le measurable_const (hM b)

noncomputable def openRightAdjugateProfile (k n : ℕ) (p : ℂ × BandMatrix (k+1) (n+1)) : Fin n → ℝ :=
  pathLogMassIncrements (blockMass (jointPinnedAdjugateLine (shiftedBandMatrix p.2 p.1) (0,0)))

theorem measurable_openRightAdjugateProfile (k n : ℕ) : Measurable (openRightAdjugateProfile k n) := by
  apply measurable_pathLogMassIncrements.comp
  apply (measurable_pi_iff.mpr fun b ↦ (continuous_blockMass b).measurable).comp
  apply (measurable_jointPinnedAdjugateLine (0,0)).comp
  exact (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable

noncomputable def openIrregularProfileTest (n : ℕ) (c : ℝ) : ℂ × (Fin n → ℝ) → ℝ≥0∞ :=
  {p | ¬OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c p.2}.indicator 1

theorem measurable_openIrregularProfileTest (n : ℕ) (c : ℝ) :
    Measurable (openIrregularProfileTest n c) :=
  measurable_const.indicator (measurableSet_openPathScoreRegular c).compl

noncomputable def openIrregularRightTest (k n : ℕ) (c : ℝ) (p : ℂ × BandMatrix (k+1) (n+1)) : ℝ≥0∞ :=
  openIrregularProfileTest n c (p.1,openRightAdjugateProfile k n p)

theorem measurable_openIrregularRightTest (k n : ℕ) (c : ℝ) :
    Measurable (openIrregularRightTest k n c) :=
  (measurable_openIrregularProfileTest n c).comp
    (measurable_fst.prodMk (measurable_openRightAdjugateProfile k n))

theorem ae_openRightAdjugateProfile_eq_pinned (k n : ℕ) :
    ∀ᵐ A ∂openMatrixLaw (k+1) (n+1), ∀ j : Fin (Fintype.card (Site (k+1) (n+1))),
      openRightAdjugateProfile k n (orderedEigenvalues A j,A)=
        pathLogMassIncrements (blockMass (pinnedVector (0,0)
          (pinnedCoordinates (0,0) (indexedRightEigenpair j A)))) := by
  have hW : 0<k+1 := Nat.succ_pos _
  filter_upwards [ae_openCharpoly_separable (ℓ:=n+1) hW,
    ae_openCharpoly_coprime_principalMinors (ℓ:=n+1) hW,
    ae_open_unit_rightEigenpair_coords_ne_zero (ℓ:=n+1) hW] with A hS hC hNZ j
  let i : Site (k+1) (n+1) := (0,0)
  let z := orderedEigenvalues A j
  let Y := shiftedBandMatrix A z
  obtain ⟨v,hv,hEv,hLine⟩ := orderedRightLine_spec hS j
  have hi : v i≠0 := hNZ z v hv hEv i
  have hP : pinnedVector i (pinnedCoordinates i (indexedRightEigenpair j A))=(v i)⁻¹ • v := by
    unfold indexedRightEigenpair
    rw [hLine]
    exact pinnedVector_of_coordinates i z hi
  have hE : Y *ᵥ ((v i)⁻¹ • v)=0 := by
    unfold Y shiftedBandMatrix
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul,
      show A*ᵥv=z • v from hEv,smul_comm (v i)⁻¹ z,sub_self]
  have hReg := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
  have hMinor : Y.adjugate i i≠0 := by
    rw [adjugate_diag_eq_principalMinor_det]
    exact (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (hReg.2.2 i)
  have hPin : ((v i)⁻¹ • v) i=1 := by simp [Pi.smul_apply,smul_eq_mul,hi]
  have hV := eq_jointPinnedAdjugateLine_of_kernel Y i _ hMinor hPin hE
  unfold openRightAdjugateProfile
  rw [hP,hV]

set_option maxHeartbeats 1700000 in
theorem lintegral_openRightIrregularSpectralSum (k n : ℕ) (c : ℝ)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site (k+1) (n+1))),
        openIrregularRightTest k n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j)
      ∂openMatrixLaw (k+1) (n+1)) =
    pinnedChartMassConstantWidth k n * ∫⁻ z,
      (∫⁻ y in {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y}, openRightUnmarkedIncrementWeight k n z y)*F z := by
  let G (p : ℂ × (Fin n → ℝ)) := openIrregularProfileTest n c p*F p.1
  have hG : Measurable G := (measurable_openIrregularProfileTest n c).mul (hF.comp measurable_fst)
  have h := lintegral_open_pinnedRight_incrementProfile k n hG
  dsimp only at h
  refine (lintegral_congr_ae ?_).trans (h.trans ?_)
  · filter_upwards [ae_openRightAdjugateProfile_eq_pinned k n] with A hA
    apply Finset.sum_congr rfl
    intro j _
    unfold openIrregularRightTest G
    rw [hA j]
  · apply congrArg (fun x : ℝ≥0∞ ↦ pinnedChartMassConstantWidth k n*x)
    apply lintegral_congr
    intro z
    let U := openRightUnmarkedIncrementWeight k n z
    let S : Set (Fin n → ℝ) := {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y}
    have hS : MeasurableSet S := (measurableSet_openPathScoreRegular c).compl.preimage
      (measurable_const.prodMk measurable_id)
    have hU : Measurable U := by
      change Measurable (((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedIncrementWeight k n p.1 p.2)) ∘
        (fun x : Fin n → ℝ ↦ (z,x)))
      exact (measurable_openRightUnmarkedIncrementWeight k n).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ hU,← lintegral_indicator hS]
    apply lintegral_congr
    intro y
    have hS' : (z,y)∈{p : ℂ × (Fin n → ℝ) | ¬OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c p.2} ↔ y∈S := Iff.rfl
    change U y*(openIrregularProfileTest n c (z,y)*F z)=S.indicator (fun t ↦ U t*F z) y
    by_cases hy : y∈S
    · rw [openIrregularProfileTest,Set.indicator_of_mem (hS'.mpr hy),Pi.one_apply,
        Set.indicator_of_mem hy,one_mul]
    · rw [openIrregularProfileTest,Set.indicator_of_notMem (mt hS'.mp hy),
        Set.indicator_of_notMem hy,zero_mul,mul_zero]

end NHBandPoisson
