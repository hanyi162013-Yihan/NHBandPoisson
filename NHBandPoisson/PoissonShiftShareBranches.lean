module

public import NHBandPoisson.GrowingDensityPinnedActualTail

/-! Appendix C.1. Integrate both branches on a specified share event. The
original marginal integrated out the entire share coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def probeShareBranchMass (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (0:ℝ) 1 ∩ S,
    ENNReal.ofReal (u^(if transverse then 0 else 1)*(1-u)^(k+(if transverse then 1 else 0)))*
      growingDensityPinnedBranchTiltedMeasure (k+2) r transverse q u univ

private def probeShareIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (y : Fin n → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u^(if transverse then 0 else 1)*(1-u)^(k+(if transverse then 1 else 0)))*
    (openPathGibbsWeight (fun _ ↦ q) (k+2:ℕ)
      (fun y ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r transverse q y)) y*
      ENNReal.ofReal (Real.exp (u*((k+2:ℕ):ℝ)*growingDensityIncrementTilt r q y)))

private theorem measurable_probeShareIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ probeShareIntegrand k r transverse q p.1 p.2) := by
  unfold probeShareIntegrand
  have hH := (continuous_log_growingDensityPinnedBranchPrefactor (by omega) r transverse
    hq.1 hδ hq.2 hWide).measurable
  have hE := measurable_openPathGibbsWeight (fun _ ↦ q) ((k+2:ℕ):ℝ) hH
  have ht := measurable_growingDensityIncrementTilt r q
  fun_prop

private theorem lintegral_probeShareIntegrand (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) (S : Set ℝ) :
    (∫⁻ y, ∫⁻ u in Ioo (0:ℝ) 1 ∩ S, probeShareIntegrand k r transverse q y u) =
      probeShareBranchMass k r transverse q S := by
  rw [lintegral_lintegral_swap (measurable_probeShareIntegrand k r transverse hδ hq hWide).aemeasurable]
  unfold probeShareBranchMass
  apply lintegral_congr
  intro u
  have hH := (continuous_log_growingDensityPinnedBranchPrefactor (by omega) r transverse
    hq.1 hδ hq.2 hWide).measurable
  have hE := measurable_openPathGibbsWeight (fun _ ↦ q) ((k+2:ℕ):ℝ) hH
  have hT : Measurable (fun y ↦ ENNReal.ofReal
      (Real.exp (u*((k+2:ℕ):ℝ)*growingDensityIncrementTilt r q y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_growingDensityIncrementTilt r q).const_mul (u*((k+2:ℕ):ℝ))))
  unfold probeShareIntegrand growingDensityPinnedBranchTiltedMeasure growingDensityPinnedBranchBaseMeasure
  have hm := withDensity_mul (volume : Measure (Fin n → ℝ)) hE hT
  rw [← hm, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_const_mul _ (hE.mul hT)

private theorem probeShare_joint_eq (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k+2:ℕ):ℝ)) (y : Fin n → ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    growingDensityPinnedJointWeight k r q y u = (k+1:ℕ) *
      (probeShareIntegrand k r false q y u + probeShareIntegrand k r true q y u) := by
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
  unfold growingDensityPinnedJointWeight probeShareIntegrand openPathGibbsWeight
  simp only [Bool.false_eq_true, ↓reduceIte, pow_one, Nat.add_zero, pow_zero, one_mul]
  simp only [hβ, hB₀, hB₁, Real.exp_add, hLog, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show ((k+2:ℕ):ℝ)*u = u*((k+2:ℕ):ℝ) by ring, mul_add]
  rw [mul_add]
  congr 1 <;> ac_rfl

theorem probeShare_joint (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (S : Set ℝ) :
    (∫⁻ y, ∫⁻ u in Ioo (0:ℝ) 1 ∩ S, growingDensityPinnedJointWeight k r q y u) =
      (k+1:ℕ) * (probeShareBranchMass k r false q S + probeShareBranchMass k r true q S) := by
  have hWide' : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  let B (b : Bool) (y : Fin n → ℝ) (u : ℝ) := probeShareIntegrand k r b q y u
  have hB (b : Bool) : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ B b p.1 p.2) :=
    measurable_probeShareIntegrand k r b hδ hq hWide'
  have he (y : Fin n → ℝ) : (∫⁻ u in Ioo (0:ℝ) 1 ∩ S, growingDensityPinnedJointWeight k r q y u) =
      (k+1:ℕ)*((∫⁻ u in Ioo (0:ℝ) 1 ∩ S, B false y u)+(∫⁻ u in Ioo (0:ℝ) 1 ∩ S, B true y u)) := by
    have hm (b : Bool) : Measurable (B b y) := (hB b).comp (measurable_const.prodMk measurable_id)
    have hu : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1 ∩ S), u ∈ Ioo (0:ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioo).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    rw [lintegral_congr_ae (hu.mono (fun u hu ↦
      probeShare_joint_eq k r hδ hq hWide' y hu))]
    change (∫⁻ u in Ioo (0:ℝ) 1 ∩ S, (k+1:ℕ)*(B false y+B true y) u) = _
    rw [lintegral_const_mul _ ((hm false).add (hm true))]
    rw [show (B false y+B true y) = (fun u ↦ B false y u+B true y u) by rfl,
      lintegral_add_left (hm false)]
  let L (b : Bool) (y : Fin n → ℝ) := ∫⁻ u in Ioo (0:ℝ) 1 ∩ S, B b y u
  have hI (b : Bool) : Measurable (L b) :=
    (hB b).lintegral_prod_right'
  simp_rw [he]
  change (∫⁻ y, (k+1:ℕ)*(L false+L true) y) = _
  rw [lintegral_const_mul _ ((hI false).add (hI true))]
  rw [show L false+L true = (fun y ↦ L false y+L true y) by rfl, lintegral_add_left (hI false)]
  congr 1
  exact congrArg₂ (·+·) (lintegral_probeShareIntegrand k r false hδ hq hWide' S)
    (lintegral_probeShareIntegrand k r true hδ hq hWide' S)


end NHBandPoisson

