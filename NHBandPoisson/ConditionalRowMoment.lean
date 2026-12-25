module

public import NHBandPoisson.PinnedResolvent
public import NHBandPoisson.GaussianInverseMoment
public import Mathlib.Data.Matrix.Basis

/-! Fractional moments of a resolvent column conditional on the exterior row data. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

/-- Add independent samples to the supported columns in a single row. -/
noncomputable def addGaussianRow (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) : BandMatrix W ℓ :=
  A + ∑ j, Matrix.single i (e j) (x j)

theorem addGaussianRow_off_pin (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) {j : Site W ℓ} (hj : j ≠ i) (k : Site W ℓ) :
    addGaussianRow A i e x j k = A j k := by
  simp [addGaussianRow, Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply_of_row_ne hj.symm]

theorem pinnedRowCandidate_addGaussianRow (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) :
    pinnedRowCandidate (addGaussianRow A i e x) z i = pinnedRowCandidate A z i :=
  pinnedRowCandidate_eq_of_exterior_eq z i (fun _ hj k ↦ addGaussianRow_off_pin A i e x hj k)

theorem shiftedPrincipalMinor_addGaussianRow (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) :
    principalMinor (shiftedBandMatrix (addGaussianRow A i e x) z) i =
      principalMinor (shiftedBandMatrix A z) i := by
  ext j k
  change addGaussianRow A i e x j.val k.val - (z • (1 : BandMatrix W ℓ)) j.val k.val =
      A j.val k.val - (z • (1 : BandMatrix W ℓ)) j.val k.val
  rw [addGaussianRow_off_pin A i e x j.property k.val]

/-- Conditioned on the exterior, the row residual is a fixed linear action
of the independent Gaussian row plus a deterministic shift. -/
theorem pinnedRowResidual_addGaussianRow (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) :
    pinnedRowResidual (addGaussianRow A i e x) z i =
      gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) x + pinnedRowResidual A z i := by
  let v := pinnedRowCandidate A z i
  rw [pinnedRowResidual_eq_action_sub, pinnedRowCandidate_addGaussianRow,
    pinnedRowResidual_eq_action_sub]
  change ((A + ∑ j, Matrix.single i (e j) (x j)) *ᵥ v) i - z =
      gaussianRowAction (fun j ↦ v (e j)) x + ((A *ᵥ v) i - z)
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.single_mulVec_eq, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    gaussianRowAction, mul_comm (x _)]
  ring

theorem ae_pinnedRowResidual_addGaussianRow_ne_zero (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (hi : i ∈ Set.range e) {σ : ℝ≥0} (hσ : 0 < σ) :
    ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ), pinnedRowResidual (addGaussianRow A i e x) z i ≠ 0 := by
  let a (j : J) := pinnedRowCandidate A z i (e j)
  let b := pinnedRowResidual A z i
  let σ' := gaussianRowActionVariance σ a
  have ha : ∃ j, a j ≠ 0 := by
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, by simp [a, hj]⟩
  have hσ' : 0 < σ' := gaussianRowActionVariance_pos hσ ha
  have hNull : ∀ᵐ w ∂circularGaussian σ', w ≠ -b := by
    rw [circularGaussian_eq_withDensity hσ'.ne']
    have hv : ∀ᵐ w : ℂ ∂volume, w ≠ -b := by
      rw [ae_iff]
      simp
    exact (withDensity_absolutelyContinuous _ _).ae_le hv
  have h := (ae_map_iff (continuous_gaussianRowAction a).measurable.aemeasurable
    (measurableSet_singleton (-b)).compl).mp
    (by simpa only [map_gaussianRowAction_circularGaussian] using hNull :
        ∀ᵐ w ∂(Measure.pi (fun _ : J ↦ circularGaussian σ)).map (gaussianRowAction a), w ≠ -b)
  filter_upwards [h] with x hx
  rw [pinnedRowResidual_addGaussianRow]
  exact fun he ↦ hx (eq_neg_of_add_eq_zero_left he)

/-- Squared norm of the restriction of a vector to a finite set of sites. -/
noncomputable def restrictedMass (S : Finset (Site W ℓ)) (v : BandVector W ℓ) : ℝ :=
  ∑ j ∈ S, ‖v j‖ ^ 2

theorem restrictedMass_nonneg (S : Finset (Site W ℓ)) (v : BandVector W ℓ) : 0 ≤ restrictedMass S v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem restrictedMass_smul (S : Finset (Site W ℓ)) (v : BandVector W ℓ) (c : ℂ) :
    restrictedMass S (c • v) = ‖c‖ ^ 2 * restrictedMass S v := by
  simp only [restrictedMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- The conditional fractional Green function bound for an entire subset of
one column, with arbitrary deterministic shifts in the row. -/
theorem lintegral_conditional_resolventColumn_le (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (hi : i ∈ Set.range e)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (S : Finset (Site W ℓ)) {σ : ℝ≥0} (hσ : 0 < σ) {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ x, ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix (addGaussianRow A i e x) z)⁻¹.col i)) ^ q)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) *
        (restrictedMass S (pinnedRowCandidate A z i) /
          (2 * (σ : ℝ) * ∑ j, ‖pinnedRowCandidate A z i (e j)‖ ^ 2)) ^ q) := by
  let a (j : J) := pinnedRowCandidate A z i (e j)
  let R := restrictedMass S (pinnedRowCandidate A z i)
  let b := pinnedRowResidual A z i
  let ν := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let v := 2 * (σ : ℝ) * ∑ j, ‖a j‖ ^ 2
  have ha : ∃ j, a j ≠ 0 := by
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, by simp [a,hj]⟩
  have hR : 0 ≤ R := restrictedMass_nonneg _ _
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hP : Measurable (fun x : J → ℂ ↦ ENNReal.ofReal ((‖gaussianRowAction a x - (-b)‖ ^ 2) ^ (-q))) :=
    ENNReal.measurable_ofReal.comp ((measurable_realRpow_const (-q)).comp
      (((continuous_gaussianRowAction a).sub continuous_const).norm.pow 2).measurable)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (R ^ q) *
        ENNReal.ofReal ((‖gaussianRowAction a x - (-b)‖ ^ 2) ^ (-q)) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_pinnedRowResidual_addGaussianRow_ne_zero A z i e hi hσ] with x hx
      let M := addGaussianRow A i e x
      have hB' : (principalMinor (shiftedBandMatrix M z) i).det ≠ 0 := by
        rw [show principalMinor (shiftedBandMatrix M z) i = _ from shiftedPrincipalMinor_addGaussianRow A z i e x]
        exact hB
      have hM := shiftedBandMatrix_det_ne_zero_of_pinnedResidual M z i hB' hx
      change ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix M z)⁻¹.col i)) ^ q) = _
      rw [resolventColumn_eq_inv_residual_smul_candidate M z i hB' hM,
        show pinnedRowCandidate M z i = _ from pinnedRowCandidate_addGaussianRow A z i e x,
        restrictedMass_smul, norm_inv, inv_pow, Real.mul_rpow (by positivity) hR,
        ← Real.rpow_neg_eq_inv_rpow, ENNReal.ofReal_mul (by positivity), mul_comm]
      rw [show pinnedRowResidual M z i = gaussianRowAction a x - (-b) by
        simp only [M, pinnedRowResidual_addGaussianRow, a, b, sub_neg_eq_add]]
    _ ≤ ENNReal.ofReal (R ^ q) * ENNReal.ofReal ((1 + (1 - q)⁻¹) * v ^ (-q)) := by
      rw [lintegral_const_mul _ hP]
      exact mul_le_mul_of_nonneg_left (lintegral_gaussianRowAction_inverseSquaredPower_le hσ a ha (-b) hq₀ hq) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change R ^ q * ((1 + (1 - q)⁻¹) * v ^ (-q)) = (1 + (1 - q)⁻¹) * (R / v) ^ q
      rw [Real.div_rpow hR hv, Real.rpow_neg hv, div_eq_mul_inv]
      ring

end NHBandPoisson
