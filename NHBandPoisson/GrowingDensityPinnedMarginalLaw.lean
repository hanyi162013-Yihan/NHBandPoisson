module

public import NHBandPoisson.GrowingDensityPinnedBetaMarginal
public import NHBandPoisson.GrowingDensityPinnedActualJointLaw
public import NHBandPoisson.GrowingDensityClippedPathMoments

/-! The normalized marginal of the measured pinned Gaussian-row law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval

namespace NHBandPoisson

theorem lintegral_growingDensityPinnedJointWeight_marginal (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    (∫⁻ u in Ioo (0:ℝ) 1,growingDensityPinnedJointWeight k r q y u)=
      ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y)*
        growingDensityPinnedMarginalPrefactor k r q y) := by
  let D := growingDensityPinnedBranchPrefactor (k+2) r false q y
  let T := growingDensityPinnedBranchPrefactor (k+2) r true q y
  let t := growingDensityIncrementTilt r q y
  let E := Real.exp (-((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y)
  let B (u : ℝ) := ENNReal.ofReal (growingDensityPinBeta k u)*
    ENNReal.ofReal (Real.exp (((k:ℝ)+2)*t*u))*
    (ENNReal.ofReal u*ENNReal.ofReal D+ENNReal.ofReal (1-u)*ENNReal.ofReal T)
  have hWide' : 12≤δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  have hD : 0<D := growingDensityPinnedBranchPrefactor_pos (by omega) r false hq.1 hδ hq.2 hWide' y
  have hT : 0<T := growingDensityPinnedBranchPrefactor_pos (by omega) r true hq.1 hδ hq.2 hWide' y
  have hB : Measurable B := by unfold B growingDensityPinBeta; fun_prop
  have hE (u : ℝ) : growingDensityPinnedJointWeight k r q y u=ENNReal.ofReal E*B u := by
    unfold growingDensityPinnedJointWeight E B
    push_cast
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have he : ((k:ℝ)+2)*u*growingDensityIncrementTilt r q y=((k:ℝ)+2)*t*u := by unfold t; ring
    rw [he]
    change ENNReal.ofReal (growingDensityPinBeta k u)*
        (ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y))*
          ENNReal.ofReal (Real.exp (((k:ℝ)+2)*t*u)))*
        (ENNReal.ofReal u*ENNReal.ofReal D+ENNReal.ofReal (1-u)*ENNReal.ofReal T)=_
    ac_rfl
  simp_rw [hE]
  rw [lintegral_const_mul _ hB]
  unfold B growingDensityPinnedMarginalPrefactor
  rw [lintegral_growingDensityBetaBranch k hD.le hT t,← ENNReal.ofReal_mul (Real.exp_nonneg _)]

def growingDensityPinnedMarginalWeight (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (q : ℝ) (y : Fin n→ℝ) : ℝ :=
  Real.exp (-((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y)*
    growingDensityPinnedMarginalPrefactor k r q y

def growingDensityPinnedMarginalBase (k : ℕ) {n : ℕ} (r : Fin (n+1)) (q : ℝ) :
    Measure (Fin n→ℝ) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (growingDensityPinnedMarginalWeight k r q y))

def growingDensityPinnedMarginalMeasure (k : ℕ) {n : ℕ} (r : Fin (n+1)) (q : ℝ) :
    Measure (Fin n→ℝ) :=
  let ν := growingDensityPinnedMarginalBase k r q
  (ν univ)⁻¹ • ν

theorem measurable_growingDensityPinnedMarginalWeight (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) :
    Measurable (growingDensityPinnedMarginalWeight k r q) :=
  (Real.continuous_exp.measurable.comp ((measurable_openPathPotential _).const_mul (-((k:ℝ)+2)))).mul
    (measurable_growingDensityPinnedMarginalPrefactor k r hδ hq hWide)

theorem growingDensityPinnedMarginalWeight_pos (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    0<growingDensityPinnedMarginalWeight k r q y :=
  mul_pos (Real.exp_pos _) (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide y)

private theorem growingDensityPinnedJointConstant_pos_ne_top (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) (z : ℂ) :
    0<growingDensityPinnedJointConstant k r z ∧ growingDensityPinnedJointConstant k r z≠∞ := by
  have hw : (0:ℝ)<(k+2:ℕ) := by positivity
  have hTheta : 0<openKernelThetaConstant z ((r,0):Site (k+2) (n+1)) 0 := by
    unfold openKernelThetaConstant
    positivity
  have hCofactor : 0<growingDensityPinCofactorConstant (k+2) n (‖z‖^2) := by
    unfold growingDensityPinCofactorConstant kernelReferenceConstant
    positivity
  have hFactorial : (((k+1).factorial:ℕ):ℝ≥0∞)≠0 := by
    exact_mod_cast (Nat.factorial_pos (k+1)).ne'
  have hGamma : 0<kernelGammaNormalization (k+1) n := by
    unfold kernelGammaNormalization
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (by exact_mod_cast (Nat.factorial_pos _).ne')
  have hGamma' : kernelGammaNormalization (k+1) n≠∞ := by
    unfold kernelGammaNormalization
    apply ENNReal.mul_ne_top
    · exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hFactorial)
    · exact ENNReal.natCast_ne_top _
  unfold growingDensityPinnedJointConstant
  exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero hGamma.ne' (ENNReal.ofReal_pos.2 hTheta).ne') (ENNReal.ofReal_pos.2 hCofactor).ne'),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hGamma' ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩

private theorem growingDensityPinnedMarginalBase_mass (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite ((r,0):Site (k+2) (n+1))))=
      growingDensityPinnedJointConstant k r z*growingDensityPinnedMarginalBase k r (‖z‖^2) univ := by
  have h := lintegral_growingDensityOpenPinnedKernel_jointWeight k z r
    (F:=fun _ ↦ 1) measurable_const
  dsimp only at h
  simp only [lintegral_const,measure_univ,mul_one] at h
  simp_rw [lintegral_growingDensityPinnedJointWeight_marginal k r hδ hq hWide] at h
  rw [lintegral_const_mul' _ _ (growingDensityPinnedJointConstant_pos_ne_top k r z).2] at h
  unfold growingDensityPinnedMarginalBase
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact h

theorem growingDensityPinnedMarginalBase_ne_zero_ne_top (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    growingDensityPinnedMarginalBase k r (‖z‖^2) univ≠0 ∧
      growingDensityPinnedMarginalBase k r (‖z‖^2) univ≠∞ := by
  have h := growingDensityPinnedMarginalBase_mass k z r hδ hq hWide
  constructor
  · intro h0
    rw [h0,mul_zero] at h
    exact gaussianProjectiveChartConstant_ne_zero _ h
  · intro ht
    have hC := (growingDensityPinnedJointConstant_pos_ne_top k r z).1.ne'
    rw [ht,ENNReal.mul_top hC] at h
    exact gaussianProjectiveChartConstant_ne_top _ h

theorem isProbabilityMeasure_growingDensityPinnedMarginalMeasure (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    IsProbabilityMeasure (growingDensityPinnedMarginalMeasure k r (‖z‖^2)) := by
  obtain ⟨h0,ht⟩ := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide
  refine ⟨?_⟩
  unfold growingDensityPinnedMarginalMeasure
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 ht]

/-- A collapsed conditional response inside the joint integral gives
the corresponding expectation under the normalized increment marginal. -/
theorem lintegral_growingDensityPinnedJoint_collapse (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) {F : (Fin n→ℝ)×ℝ→ℝ≥0∞} (hF : Measurable F)
    {G : (Fin n→ℝ)→ℝ≥0∞} (hG : Measurable G)
    (hCollapse : ∀ y, (∫⁻ u in Ioo (0:ℝ) 1,growingDensityPinnedJointWeight k r (‖z‖^2) y u*F (y,u))=
      ENNReal.ofReal (growingDensityPinnedMarginalWeight k r (‖z‖^2) y)*G y) :
    let i : Site (k+2) (n+1) := (r,0)
    (∫⁻ A,F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
      growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+2) (n+1))=
      ∫⁻ y,G y ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  intro i
  let ν := growingDensityPinnedMarginalBase k r (‖z‖^2)
  let c := growingDensityPinnedJointConstant k r z
  let C := gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))
  have h := lintegral_growingDensityOpenPinnedKernel_jointWeight k z r hF
  dsimp only at h
  simp_rw [hCollapse] at h
  rw [lintegral_const_mul' _ _ (growingDensityPinnedJointConstant_pos_ne_top k r z).2] at h
  have hW : Measurable (fun y ↦ ENNReal.ofReal (growingDensityPinnedMarginalWeight k r (‖z‖^2) y)) :=
    ENNReal.measurable_ofReal.comp (measurable_growingDensityPinnedMarginalWeight k r hδ hq hWide)
  have hDensity : (∫⁻ y,G y ∂ν)=
      ∫⁻ y,ENNReal.ofReal (growingDensityPinnedMarginalWeight k r (‖z‖^2) y)*G y :=
    lintegral_withDensity_eq_lintegral_mul _ hW hG
  rw [← hDensity] at h
  change C*(∫⁻ A,F _ ∂openMatrixLaw (k+2) (n+1))=c*(∫⁻ y,G y ∂ν) at h
  have hNorm : C=c*ν univ := growingDensityPinnedMarginalBase_mass k z r hδ hq hWide
  have hC : C⁻¹*C=1 := ENNReal.inv_mul_cancel (gaussianProjectiveChartConstant_ne_zero _)
    (gaussianProjectiveChartConstant_ne_top _)
  obtain ⟨hν0,hνt⟩ := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide
  have hInv : C⁻¹*c=(ν univ)⁻¹ := by
    calc
      _ = (C⁻¹*c)*(ν univ*(ν univ)⁻¹) := by rw [ENNReal.mul_inv_cancel hν0 hνt,mul_one]
      _ = (C⁻¹*(c*ν univ))*(ν univ)⁻¹ := by ac_rfl
      _ = _ := by rw [← hNorm,hC,one_mul]
  have h' := congrArg (fun t : ℝ≥0∞ ↦ C⁻¹*t) h
  rw [← mul_assoc,← mul_assoc,hC,one_mul,hInv] at h'
  unfold growingDensityPinnedMarginalMeasure
  rw [lintegral_smul_measure,smul_eq_mul]
  exact h'

theorem growingDensityPinnedMarginalMeasure_eq_normalizedGibbs (k : ℕ) {n : ℕ}
    (r : Fin (n+2)) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    growingDensityPinnedMarginalMeasure k r q=
      growingDensityNormalizedGibbsMeasure ((k:ℝ)+2) (openPathPotential (fun _ ↦ q))
        (fun y ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q y)) := by
  unfold growingDensityPinnedMarginalMeasure growingDensityNormalizedGibbsMeasure
  have he : growingDensityPinnedMarginalBase k r q=
      growingDensityGibbsMeasure ((k:ℝ)+2) (openPathPotential (fun _ ↦ q))
        (fun y ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q y)) := by
    unfold growingDensityPinnedMarginalBase growingDensityGibbsMeasure
    congr 1
    funext y
    unfold growingDensityPinnedMarginalWeight
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide y)]
    congr 1
    ring
  rw [he]

theorem integrable_growingDensityPinnedMarginalWeight (k : ℕ) {n : ℕ} (z : ℂ)
    (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    Integrable (growingDensityPinnedMarginalWeight k r (‖z‖^2)) := by
  have hM := measurable_growingDensityPinnedMarginalWeight k r hδ hq hWide
  apply (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (growingDensityPinnedMarginalWeight_pos k r hδ hq hWide y).le)).mp
  have h := (growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide).2
  simpa only [growingDensityPinnedMarginalBase,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h

/-- The marginal is the law of the actual independent log increments,
with the joint pin share integrated out. -/
theorem lintegral_growingDensityPinnedIncrementLaw (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) {G : (Fin n→ℝ)→ℝ≥0∞} (hG : Measurable G) :
    let i : Site (k+2) (n+1) := (r,0)
    (∫⁻ A,G (openKernelLogMassIncrements (pinnedRowCandidate A z i)) ∂openMatrixLaw (k+2) (n+1))=
      ∫⁻ y,G y ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  intro i
  apply lintegral_growingDensityPinnedJoint_collapse k z r hδ hq hWide (hG.comp measurable_fst) hG
  intro y
  change (∫⁻ u in Ioo (0:ℝ) 1,growingDensityPinnedJointWeight k r (‖z‖^2) y u*G y)=_
  have hJ : Measurable (growingDensityPinnedJointWeight k r (‖z‖^2) y) := by
    unfold growingDensityPinnedJointWeight growingDensityPinBeta
    dsimp only
    fun_prop
  rw [lintegral_mul_const _ hJ]
  exact congrArg (fun t : ℝ≥0∞ ↦ t*G y) (lintegral_growingDensityPinnedJointWeight_marginal k r hδ hq hWide y)

end NHBandPoisson
