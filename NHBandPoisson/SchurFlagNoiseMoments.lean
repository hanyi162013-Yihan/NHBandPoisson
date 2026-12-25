module

public import NHBandPoisson.RingVarianceProfile
public import NHBandPoisson.SchurFlagRegressionEnergy
public import NHBandPoisson.SchurFlagVolumeFactor
public import Mathlib.Data.Nat.Choose.Sum

/-! The Gaussian samples in the intrinsic regression have finite polynomial energy moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

theorem integrable_circularGaussian_norm_sq_pow (σ : ℝ≥0) (a : ℕ) :
    Integrable (fun z : ℂ ↦ (‖z‖^2)^a) (circularGaussian σ) := by
  let c := Real.sqrt (2*(σ : ℝ))
  let g (z : ℂ) := (c : ℂ)*z
  let f (z : ℂ) := (‖z‖^2)^a
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hg : Measurable g := (continuous_const.mul continuous_id).measurable
  have hf : Measurable f := ((continuous_norm.pow 2).pow _).measurable
  have hσ : (circularGaussian (1/2)).map g = circularGaussian σ := by
    refine (circularGaussian_map_real_mul (1/2) c).trans (congrArg circularGaussian ?_)
    have he : (⟨c^2,sq_nonneg c⟩ : ℝ≥0) * (1/2) = σ := by
      apply NNReal.eq
      change c^2 * (1/2:ℝ) = (σ:ℝ)
      rw [show c^2 = 2*(σ:ℝ) from Real.sq_sqrt (by positivity)]
      ring
    exact he
  apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ show 0 ≤ f z from by unfold f; positivity))).mp
  rw [← hσ,lintegral_map hf.ennreal_ofReal hg]
  have hScale (z : ℂ) : ENNReal.ofReal (f (g z)) =
      ENNReal.ofReal (c^(2*a)) * ENNReal.ofReal ((‖z‖^2)^a) := by
    unfold f g
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_pow,mul_pow,← pow_mul,
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [hScale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,unitCircularGaussian_norm_sq_moment]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)

private theorem integrable_circularGaussian_one_add_norm_sq_pow (σ : ℝ≥0) (a : ℕ) :
    Integrable (fun z : ℂ ↦ (1+‖z‖^2)^a) (circularGaussian σ) := by
  simp_rw [add_comm (1:ℝ),add_pow,one_pow,mul_one]
  apply integrable_finsetSum
  intro j _
  exact (integrable_circularGaussian_norm_sq_pow σ j).mul_const _

private theorem one_add_sum_le_prod_one_add {J : Type*} (s : Finset J) (f : J → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    1 + ∑ j ∈ s, f j ≤ ∏ j ∈ s, (1+f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj]
    calc
      _ ≤ (1+f j) * (1 + ∑ i ∈ s, f i) := by
        have hSum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ ↦ hf i
        nlinarith only [mul_nonneg (hf j) hSum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hf j])

section Noise

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

theorem integrable_schurFlagRegressionSampleLaw_energy_pow (σ : ℝ≥0) (a : ℕ) :
    Integrable (fun x : SchurFlagSplitRows S q ↦ (1 + ∑ r, directionLengthSq (x r))^a)
      (schurFlagRegressionSampleLaw S q σ) := by
  let T (r : R) (x : Fin k ⊕ SchurFlagFreeLabel S q r → ℂ) :=
    ∏ j, (1+‖x j‖^2)^a
  have hT (r : R) : Integrable (T r)
      (Measure.pi (fun _ : Fin k ⊕ SchurFlagFreeLabel S q r ↦ circularGaussian σ)) :=
    Integrable.fintype_prod_dep (fun _ ↦ integrable_circularGaussian_one_add_norm_sq_pow σ a)
  have h := Integrable.fintype_prod_dep hT
  apply h.mono'
  · exact ((continuous_const.add (continuous_finsetSum _
      (fun r _ ↦ continuous_directionLengthSq.comp (continuous_apply r)))).pow _).measurable.aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    have hRow (r : R) : 1 + directionLengthSq (x r) ≤ ∏ j, (1 + ‖x r j‖^2) :=
      one_add_sum_le_prod_one_add _ _ (fun _ ↦ sq_nonneg _)
    have hE (r : R) : 0 ≤ directionLengthSq (x r) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS : 0 ≤ ∑ r, directionLengthSq (x r) := Finset.sum_nonneg fun r _ ↦ hE r
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith only [hS]) _)]
    calc
      _ ≤ (∏ r, (1+directionLengthSq (x r)))^a :=
        pow_le_pow_left₀ (by linarith only [hS]) (one_add_sum_le_prod_one_add _ _ hE) _
      _ ≤ ∏ r, T r (x r) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_le_prod₀ (fun r _ ↦ pow_nonneg (by linarith only [hE r]) _)
        intro r _
        unfold T
        rw [Finset.prod_pow]
        exact pow_le_pow_left₀ (by linarith only [hE r]) (hRow r) _

theorem lintegral_schurFlagRegressionSampleLaw_energy_pow_ne_top (σ : ℝ≥0) (a : ℕ) :
    (∫⁻ x : SchurFlagSplitRows S q, ENNReal.ofReal ((1 + ∑ r, directionLengthSq (x r))^a)
      ∂schurFlagRegressionSampleLaw S q σ) ≠ ⊤ :=
  (integrable_schurFlagRegressionSampleLaw_energy_pow S q σ a).lintegral_lt_top.ne

end Noise

end NHBandPoisson
