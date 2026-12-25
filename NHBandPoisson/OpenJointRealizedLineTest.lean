module

public import NHBandPoisson.OpenJointProjectiveLaw
public import NHBandPoisson.OpenJointRegularReferenceBound
public import NHBandPoisson.BoxInverseMarkJointIntegral

/-! The two-line chart tests the ordinary spectral mark and the
right-profile regularity event at each labeled eigenvalue. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem jointPinnedAdjugateLine_reindex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (Y : Matrix B B ℂ) (i : A) :
    jointPinnedAdjugateLine (Y.submatrix e e) i=jointPinnedAdjugateLine Y (e i) ∘ e := by
  funext j
  simp only [jointPinnedAdjugateLine,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,Function.comp_apply]

theorem jointPinnedAdjugateLine_repin {A : Type*} [Fintype A] [DecidableEq A] (Y : Matrix A A ℂ)
    (i j : A) (hY : Y.det=0) (h : ∀ k,Y.adjugate k k≠0) :
    jointPinnedAdjugateLine Y j=(jointPinnedAdjugateLine Y i j)⁻¹ • jointPinnedAdjugateLine Y i := by
  let r := jointPinnedAdjugateLine Y i
  have hrj : r j≠0 := jointPinnedAdjugateLine_ne_zero Y i hY h j
  symm
  exact eq_jointPinnedAdjugateLine_of_kernel Y j _ (h j) (inv_mul_cancel₀ hrj) (by
    rw [Matrix.mulVec_smul,mulVec_jointPinnedAdjugateLine Y i hY,smul_zero])

theorem pathLogMassIncrements_of_smul (v : BandVector W (n+1)) {a : ℂ} (ha : a≠0)
    (hv : ∀ j,0<blockMass v j) :
    pathLogMassIncrements (blockMass (a • v))=pathLogMassIncrements (blockMass v) := by
  have hMass : blockMass (a • v)=fun j ↦ ‖a‖^2*blockMass v j := funext (blockMass_smul a v)
  rw [hMass,pathLogMassIncrements_const_mul _ (sq_pos_of_pos (norm_pos_iff.mpr ha)) _ hv]

theorem pathLogMassIncrements_normalizedDirection (v : BandVector W (n+1)) (hv : ∀ j,0<blockMass v j) :
    pathLogMassIncrements (blockMass (normalizedGaussianDirection v))=pathLogMassIncrements (blockMass v) := by
  have hV : v≠0 := by
    intro h
    have h₀ := hv 0
    simp [h,blockMass] at h₀
  have hD : 0<directionLengthSq v := lt_of_le_of_ne (directionLengthSq_nonneg v)
    (fun h ↦ hV ((directionLengthSq_eq_zero_iff v).mp h.symm))
  unfold normalizedGaussianDirection
  exact pathLogMassIncrements_of_smul v
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hD).ne')) hv

noncomputable def openRegularRightTest (W n : ℕ) (c : ℝ) (p : ℂ × BandMatrix (W+2) (n+1)) : ℝ≥0∞ :=
  {q : ℂ × (Fin n → ℝ) | OpenPathScoreRegular (fun _ ↦ ‖q.1‖^2) c q.2}.indicator 1
    (p.1,openRightAdjugateProfile (W+1) n p)

theorem measurable_openRegularRightTest (W n : ℕ) (c : ℝ) :
    Measurable (openRegularRightTest W n c) :=
  (measurable_const.indicator (measurableSet_openPathScoreRegular c)).comp
    (measurable_fst.prodMk (measurable_openRightAdjugateProfile (W+1) n))

theorem openRegularRightTest_add_irregular (W n : ℕ) (c : ℝ) (p : ℂ × BandMatrix (W+2) (n+1)) :
    openRegularRightTest W n c p+openIrregularRightTest (W+1) n c p=1 := by
  by_cases h : OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c (openRightAdjugateProfile (W+1) n p) <;>
    simp [openRegularRightTest,openIrregularRightTest,openIrregularProfileTest,h]

theorem openRegularRightTest_le_one (W n : ℕ) (c : ℝ) (p : ℂ × BandMatrix (W+2) (n+1)) :
    openRegularRightTest W n c p≤1 := by
  rw [← openRegularRightTest_add_irregular W n c p]
  exact le_self_add

theorem openRegularRightTest_spectralLine (hW : 0<W+2) (c : ℝ)
    (x : OpenDirectedEntry (W+2) (n+1) → ℂ) (j : JointSpectralLabel (OpenJointScalarCount (W+2) (n+1)))
    (hReg : JointLabeledCofactorsNonzero (openJointScalarSupport hW (Nat.succ_pos n)) j
      (openJointScalarEntries hW (Nat.succ_pos n) x)) :
    let hN := Nat.succ_pos n
    let S := openJointScalarSupport hW hN
    let A := assembleOpen x
    let z := jointLabeledEigenvalue S j (openJointScalarEntries hW hN x)
    let Y := jointLabeledShift S j (openJointScalarEntries hW hN x)
    let R := normalizedGaussianDirection (jointPinnedAdjugateLine Y (Fin.last (OpenJointScalarCount (W+2) (n+1))))
    pathPhaseRegularProfileIndicator c z (openJointRightProfile hW R)=openRegularRightTest W n c (z,A) := by
  intro hN S A z Y R
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW hN
  let i := Fin.last (OpenJointScalarCount (W+2) (n+1))
  let a := e i
  let b : Site (W+2) (n+1) := (0,0)
  let B := A-z • 1
  let r := jointPinnedAdjugateLine B a
  let r₀ := jointPinnedAdjugateLine B b
  have hY : Y=B.submatrix e e := jointLabeledShift_openJointScalar hW hN x j
  have hDetY : Y.det=0 := det_jointLabeledShift S j (openJointScalarEntries hW hN x)
  have hDet : B.det=0 := by simpa only [hY,Matrix.det_submatrix_equiv_self] using hDetY
  have hC (p : Site (W+2) (n+1)) : B.adjugate p p≠0 := by
    have h := hReg (e.symm p)
    change Y.adjugate (e.symm p) (e.symm p)≠0 at h
    simpa only [hY,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,Equiv.apply_symm_apply] using h
  have hR : R ∘ e.symm=normalizedGaussianDirection r := by
    unfold R
    rw [hY,jointPinnedAdjugateLine_reindex,← normalizedGaussianDirection_comp_equiv]
    congr 1
    funext j
    simp [r,a,i]
  have hr (i : Site (W+2) (n+1)) : r i≠0 := jointPinnedAdjugateLine_ne_zero B a hDet hC i
  have hr₀ (i : Site (W+2) (n+1)) : r₀ i≠0 := jointPinnedAdjugateLine_ne_zero B b hDet hC i
  have ht : ∀ j,0<blockMass (normalizedGaussianDirection r) j :=
    blockMass_pos_of_coords_ne_zero hW _ (fun j ↦ normalizedGaussianDirection_apply_ne_zero _ _ (hr j))
  have hrT := blockMass_pos_of_coords_ne_zero hW r hr
  have hr₀T := blockMass_pos_of_coords_ne_zero hW r₀ hr₀
  have hRepin : r=(r₀ a)⁻¹ • r₀ := jointPinnedAdjugateLine_repin B b a hDet hC
  have hEq : pathLogMassIncrements (blockMass r)=pathLogMassIncrements (blockMass r₀) := by
    rw [hRepin,pathLogMassIncrements_of_smul r₀ (inv_ne_zero (hr₀ a)) hr₀T]
  have hP : pathLogMassIncrements (openJointRightProfile hW R)=openRightAdjugateProfile (W+1) n (z,A) := by
    unfold openJointRightProfile
    rw [hR,pathLogMassIncrements_normalizedDirection r hrT,hEq]
    rfl
  have hPos : ∀ j,0<openJointRightProfile hW R j := by unfold openJointRightProfile; rwa [hR]
  unfold pathPhaseRegularProfileIndicator openRegularRightTest
  by_cases h : OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c (openRightAdjugateProfile (W+1) n (z,A)) <;>
    simp [pathPhaseProfileRegular,hP,hPos,h]

noncomputable def openJointMarkedLineTest (hW : 0<W+2) (c : ℝ) (g : ℝ≥0∞ → ℝ≥0∞)
    (F : ℂ → ℝ≥0∞) (p : ℂ × JointLinePair (OpenJointScalarCount (W+2) (n+1))) : ℝ≥0∞ :=
  g (jointProjectiveLineMark (W+2) (openJointScalarSupport hW (Nat.succ_pos n)) p.2.1 p.2.2)*
    (pathPhaseRegularProfileIndicator c p.1 (openJointRightProfile hW p.2.2)*F p.1)

theorem measurable_openJointMarkedLineTest (hW : 0<W+2) (c : ℝ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (openJointMarkedLineTest (n:=n) hW c g F) := by
  let S := openJointScalarSupport hW (Nat.succ_pos n)
  have hI : Measurable (fun p : ℂ × JointLinePair (OpenJointScalarCount (W+2) (n+1)) ↦
      pathPhaseRegularProfileIndicator c p.1 (openJointRightProfile hW p.2.2)) :=
    (measurable_pathPhaseRegularProfileIndicator c).comp
      (measurable_fst.prodMk ((measurable_openJointRightProfile hW).comp measurable_snd.snd))
  exact (hg.comp ((measurable_jointProjectiveLineMark (W+2) S).comp measurable_snd)).mul
    (hI.mul (hF.comp measurable_fst))

theorem openJointMarkedLineTest_phase (hW : 0<W+2) (c : ℝ) (g : ℝ≥0∞ → ℝ≥0∞) (F : ℂ → ℝ≥0∞)
    (z : ℂ) (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ)
    (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    openJointMarkedLineTest hW c g F (z,a • l,b • r)=openJointMarkedLineTest hW c g F (z,l,r) := by
  have ha₀ : a≠0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  have hb₀ : b≠0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero)
  have h : openJointRightProfile hW (b • r)=openJointRightProfile hW r := by
    unfold openJointRightProfile
    change blockMass (b • (r ∘ _))=blockMass (r ∘ _)
    funext j
    rw [blockMass_smul,hb,one_pow,one_mul]
  unfold openJointMarkedLineTest
  rw [jointProjectiveLineMark_smul _ _ ha₀ hb₀,h]

set_option maxHeartbeats 2600000 in
theorem lintegral_openJointMarkedLineTest_eq_spectralSum (hW : 0<W+2) (c : ℝ)
    {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    let hN := Nat.succ_pos n
    let k := OpenJointScalarCount (W+2) (n+1)
    let S := openJointScalarSupport hW hN
    let hS := openJointScalarSupport_pivots hW hN
    (∑ j : JointSpectralLabel k,∫⁻ x,jointChartUnitLineTest S hS (openJointMarkedLineTest hW c g F)
        (jointSquareBranchInverse S j (openJointScalarEntries hW hN x)) ∂openSampleLaw (W+2) (n+1))=
      ∫⁻ A, ∑ j, g (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))*
        (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
          ∂openMatrixLaw (W+2) (n+1) := by
  intro hN k S hS
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW hN
  let d := finCongr (Fintype.card_congr e)
  let H (p : ℂ × BandMatrix (W+2) (n+1)) :=
    g (boxTotalSpectralMark OpenAdjacent p.2 p.1)*(openRegularRightTest W n c p*F p.1)
  have hH : Measurable H := (hg.comp (measurable_boxTotalSpectralMark OpenAdjacent)).mul
    ((measurable_openRegularRightTest W n c).mul (hF.comp measurable_fst))
  have hm (j : JointSpectralLabel k) :
      Measurable (fun A : BandMatrix (W+2) (n+1) ↦ H (orderedEigenvalues A (d j),A)) :=
    hH.comp (((measurable_pi_apply (d j)).comp measurable_orderedEigenvalues).prodMk measurable_id)
  have hEq (j : JointSpectralLabel k) :
      (∫⁻ x,jointChartUnitLineTest S hS (openJointMarkedLineTest hW c g F)
        (jointSquareBranchInverse S j (openJointScalarEntries hW hN x)) ∂openSampleLaw (W+2) (n+1))=
        ∫⁻ A,H (orderedEigenvalues A (d j),A) ∂openMatrixLaw (W+2) (n+1) := by
    rw [show openMatrixLaw (W+2) (n+1)=(openSampleLaw (W+2) (n+1)).map assembleOpen from rfl,
      lintegral_map (hm j) (continuous_assembleOpen _ _).measurable]
    apply lintegral_congr_ae
    have hAE : ∀ᵐ x ∂openSampleLaw (W+2) (n+1),
        JointLabeledCofactorsNonzero S j (openJointScalarEntries hW hN x) := by
      have h := measurePreserving_openJointScalarEntries hW hN
      have hv := ae_openJointLabeledCofactorsNonzero hW hN j
      rw [← h.map_eq] at hv
      exact ae_of_ae_map h.measurable.aemeasurable hv
    filter_upwards [hAE] with x hx
    let E := openJointScalarEntries hW hN x
    let Y := jointLabeledShift S j E
    let i := Fin.last k
    let l := jointPinnedAdjugateLine Yᵀ i
    let r := jointPinnedAdjugateLine Y i
    let z := jointLabeledEigenvalue S j E
    let A := assembleOpen x
    have hl : l i=1 := by
      apply jointPinnedAdjugateLine_at_pin
      simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hx i
    have hr : r i=1 := jointPinnedAdjugateLine_at_pin _ _ (hx i)
    have he : z=orderedEigenvalues A (d j) := jointLabeledEigenvalue_openJointScalar hW hN x j
    rw [← he]
    unfold jointChartUnitLineTest jointSquareBranchInverse
    rw [jointChartParametersOfEntry_entries]
    change openJointMarkedLineTest hW c g F
      (z,normalizedGaussianDirection (jointChartLine (l ∘ Fin.castSucc)),
        normalizedGaussianDirection (jointChartLine (r ∘ Fin.castSucc)))=H (z,A)
    rw [jointChartLine_restrict_eq l hl,jointChartLine_restrict_eq r hr]
    unfold openJointMarkedLineTest H
    rw [← boxTotalSpectralMark_eq_openJointProjectiveLineMark hW hN x j hx,
      openRegularRightTest_spectralLine hW c x j hx]
  simp_rw [hEq]
  rw [← lintegral_finsetSum _ (fun j _ ↦ hm j)]
  apply lintegral_congr
  intro A
  exact d.sum_comp (fun j ↦ H (orderedEigenvalues A j,A))

end NHBandPoisson
