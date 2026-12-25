module

public import NHBandPoisson.GrowingDensityPinnedMarginalLaw
public import NHBandPoisson.GrowingDensityPinnedNormalizedTail

/-! The pinned increment marginal as the sum of the two integrated branches. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPinnedBranchMass (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (A : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (0:ℝ) 1,
    ENNReal.ofReal (u^(if transverse then 0 else 1)*(1-u)^(k+(if transverse then 1 else 0)))*
      growingDensityPinnedBranchTiltedMeasure (k+2) r transverse q u A

private def pinnedBranchIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u^(if transverse then 0 else 1)*(1-u)^(k+(if transverse then 1 else 0)))*
    (openPathGibbsWeight (fun _ ↦ q) (k+2:ℕ)
      (fun y ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r transverse q y)) y*
      ENNReal.ofReal (Real.exp (u*((k+2:ℕ):ℝ)*growingDensityIncrementTilt r q y)))

private theorem measurable_pinnedBranchIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ pinnedBranchIntegrand k r transverse q p.1 p.2) := by
  unfold pinnedBranchIntegrand
  have hH := (continuous_log_growingDensityPinnedBranchPrefactor (by omega) r transverse
    hq.1 hδ hq.2 hWide).measurable
  have hE := measurable_openPathGibbsWeight (fun _ ↦ q) ((k+2:ℕ):ℝ) hH
  have ht := measurable_growingDensityIncrementTilt r q
  fun_prop

private theorem lintegral_pinnedBranchIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (∫⁻ y in A, ∫⁻ u in Ioo (0:ℝ) 1, pinnedBranchIntegrand k r transverse q y u) =
      growingDensityPinnedBranchMass k r transverse q A := by
  rw [lintegral_lintegral_swap (measurable_pinnedBranchIntegrand k r transverse hδ hq hWide).aemeasurable]
  unfold growingDensityPinnedBranchMass
  apply lintegral_congr
  intro u
  have hH := (continuous_log_growingDensityPinnedBranchPrefactor (by omega) r transverse
    hq.1 hδ hq.2 hWide).measurable
  have hE := measurable_openPathGibbsWeight (fun _ ↦ q) ((k+2:ℕ):ℝ) hH
  have hT : Measurable (fun y ↦ ENNReal.ofReal
      (Real.exp (u*((k+2:ℕ):ℝ)*growingDensityIncrementTilt r q y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_growingDensityIncrementTilt r q).const_mul (u*((k+2:ℕ):ℝ))))
  unfold pinnedBranchIntegrand growingDensityPinnedBranchTiltedMeasure growingDensityPinnedBranchBaseMeasure
  have hm := withDensity_mul (volume : Measure (Fin n → ℝ)) hE hT
  rw [← hm, withDensity_apply _ hA]
  exact lintegral_const_mul _ (hE.mul hT)

private theorem growingDensityPinnedJointWeight_eq_branchIntegrands (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) (y : Fin n → ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    growingDensityPinnedJointWeight k r q y u = (k+1:ℕ) *
      (pinnedBranchIntegrand k r false q y u + pinnedBranchIntegrand k r true q y u) := by
  have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
  have hLog (b : Bool) := Real.exp_log
    (growingDensityPinnedBranchPrefactor_pos (by omega) r b hq.1 hδ hq.2 hWide y)
  have hβ : ENNReal.ofReal (growingDensityPinBeta k u) =
      (k+1:ℕ)*ENNReal.ofReal ((1-u)^k) := by
    unfold growingDensityPinBeta
    rw [ENNReal.ofReal_mul (by positivity)]
    norm_cast
  have hB₀ : ENNReal.ofReal (u*(1-u)^k) = ENNReal.ofReal u*ENNReal.ofReal ((1-u)^k) :=
    ENNReal.ofReal_mul hu.1.le
  have hB₁ : ENNReal.ofReal ((1-u)^(k+1)) = ENNReal.ofReal ((1-u)^k)*ENNReal.ofReal (1-u) := by
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hu₁ _)]
  unfold growingDensityPinnedJointWeight pinnedBranchIntegrand openPathGibbsWeight
  simp only [Bool.false_eq_true, ↓reduceIte, pow_one, Nat.add_zero, pow_zero, one_mul]
  simp only [hβ, hB₀, hB₁, Real.exp_add, hLog, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show ((k+2:ℕ):ℝ)*u = u*((k+2:ℕ):ℝ) by ring, mul_add]
  rw [mul_add]
  congr 1 <;> ac_rfl

theorem growingDensityPinnedMarginalBase_eq_branchMass (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    growingDensityPinnedMarginalBase k r q A = (k+1:ℕ) *
      (growingDensityPinnedBranchMass k r false q A + growingDensityPinnedBranchMass k r true q A) := by
  have hWide' : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  let B (b : Bool) (y : Fin n → ℝ) (u : ℝ) := pinnedBranchIntegrand k r b q y u
  have hB (b : Bool) : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ B b p.1 p.2) :=
    measurable_pinnedBranchIntegrand k r b hδ hq hWide'
  have he (y : Fin n → ℝ) : (∫⁻ u in Ioo (0:ℝ) 1, growingDensityPinnedJointWeight k r q y u) =
      (k+1:ℕ)*((∫⁻ u in Ioo (0:ℝ) 1, B false y u)+(∫⁻ u in Ioo (0:ℝ) 1, B true y u)) := by
    have hm (b : Bool) : Measurable (B b y) := (hB b).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      (fun u hu ↦ growingDensityPinnedJointWeight_eq_branchIntegrands k r hδ hq hWide' y hu))]
    change (∫⁻ u in Ioo (0:ℝ) 1, (k+1:ℕ)*(B false y+B true y) u) = _
    rw [lintegral_const_mul _ ((hm false).add (hm true))]
    rw [show (B false y+B true y) = (fun u ↦ B false y u+B true y u) by rfl,
      lintegral_add_left (hm false)]
  let L (b : Bool) (y : Fin n → ℝ) := ∫⁻ u in Ioo (0:ℝ) 1, B b y u
  have hI (b : Bool) : Measurable (L b) :=
    (hB b).lintegral_prod_right'
  rw [growingDensityPinnedMarginalBase, withDensity_apply _ hA]
  have hWeight (y : Fin n → ℝ) : ENNReal.ofReal (growingDensityPinnedMarginalWeight k r q y) =
      ∫⁻ u in Ioo (0:ℝ) 1, growingDensityPinnedJointWeight k r q y u :=
    (lintegral_growingDensityPinnedJointWeight_marginal k r hδ hq hWide y).symm
  simp_rw [hWeight, he]
  change (∫⁻ y in A, (k+1:ℕ)*(L false+L true) y) = _
  rw [lintegral_const_mul _ ((hI false).add (hI true))]
  rw [show L false+L true = (fun y ↦ L false y+L true y) by rfl, lintegral_add_left (hI false)]
  congr 1
  exact congrArg₂ (·+·) (lintegral_pinnedBranchIntegrand k r false hδ hq hWide' hA)
    (lintegral_pinnedBranchIntegrand k r true hδ hq hWide' hA)


theorem neZero_growingDensityPinnedBranchBaseMeasure {W n : ℕ} (hW : 2 ≤ W)
    (r : Fin (n+1)) (transverse : Bool) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*(W:ℝ)) : NeZero (growingDensityPinnedBranchBaseMeasure W r transverse q) := by
  constructor
  apply Measure.measure_univ_ne_zero.mp
  rw [growingDensityPinnedBranchBaseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (openPathGibbsWeight_lintegral_pos _ _ ((continuous_log_growingDensityPinnedBranchPrefactor hW r
    transverse hq.1 hδ hq.2 hWide).measurable)).ne'

theorem growingDensityPinnedBranchMass_univ_ne_zero_ne_top (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) (transverse : Bool) {δ : ℝ} (hδ : 0 < δ)
    (hq : ‖z‖^2 ∈ Icc 0 (1-δ)) (hW : 41 ≤ k+2) (hWide : 12 ≤ δ*((k:ℝ)+2)) :
    growingDensityPinnedBranchMass k r transverse (‖z‖^2) univ ≠ 0 ∧
      growingDensityPinnedBranchMass k r transverse (‖z‖^2) univ ≠ ∞ := by
  have hWide' : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  let q := ‖z‖^2
  let μ := growingDensityPinnedBranchBaseMeasure (k+2) r transverse q
  let ν := growingDensityPinnedBranchTiltedMeasure (k+2) r transverse q
  have : IsFiniteMeasure μ := isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW r transverse hδ hq hWide'
  have : NeZero μ := neZero_growingDensityPinnedBranchBaseMeasure (by omega) r transverse hδ hq hWide'
  constructor
  · let f (u : ℝ) := ENNReal.ofReal (u^(if transverse then 0 else 1)*(1-u)^(k+(if transverse then 1 else 0)))*
        ν u univ
    have hf : Measurable f := by
      unfold f
      apply Measurable.mul (by fun_prop)
      exact measurable_growingDensityPinnedBranchTiltedMeasure_apply r transverse q MeasurableSet.univ
    have hP (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < f u := by
      have h₀ : 0 < 1-u := sub_pos.mpr hu.2
      unfold f ν
      rw [growingDensityPinnedBranchTiltedMeasure_univ r transverse hq.1]
      have hZ := growingDensityPinPartition_pos μ (Nat.cast_nonneg (α:=ℝ) (k+2))
        (measurable_growingDensityIncrementTilt r q)
        (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) u
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hu.1 _) (pow_pos h₀ _))).ne'
        (ENNReal.ofReal_pos.mpr hZ).ne'
    change (∫⁻ u in Ioo (0:ℝ) 1,f u) ≠ 0
    apply ne_of_gt
    apply (lintegral_pos_iff_support hf).mpr
    refine (show 0 < volume.restrict (Ioo (0:ℝ) 1) (Ioo 0 1) by simp [Measure.restrict_apply, Real.volume_Ioo]).trans_le ?_
    exact measure_mono fun u hu ↦ (hP u hu).ne'
  · have hT := (growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide).2
    rw [growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq hWide MeasurableSet.univ] at hT
    have hC : ((k+1:ℕ):ℝ≥0∞) ≠ 0 := by norm_cast
    intro h
    cases transverse <;> simp_all

end NHBandPoisson
