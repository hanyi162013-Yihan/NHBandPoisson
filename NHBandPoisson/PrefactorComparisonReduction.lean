module

public import NHBandPoisson.GibbsConcentration
public import NHBandPoisson.LogMassTailReduction

/-! The remaining comparison input for the proof of Theorem 1.1. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- The true Jacobian factor as a function of the cyclic increments. -/
noncomputable def ringJacobianPrefactor (n k : ℕ) (z : ℂ) (y : RingIncrements (k + 1)) : ℝ≥0∞ :=
  profileJacobian n k (z, (pinnedIncrementEquiv k).symm y)

/-- The true Gibbs weight on increments, without the factor depending only on z. -/
noncomputable def ringProfileWeight (n k : ℕ) (z : ℂ) (y : RingIncrements (k + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((n + 2 : ℕ) : ℝ) * periodicEnergy (‖z‖ ^ 2) y.val)) *
    ringJacobianPrefactor n k z y

theorem measurable_ringJacobianPrefactor (n k : ℕ) (z : ℂ) :
    Measurable (ringJacobianPrefactor n k z) :=
  (measurable_profileJacobian n k).comp
    (measurable_const.prodMk (pinnedIncrementEquiv k).symm.continuous.measurable)

theorem measurable_ringProfileWeight (n k : ℕ) (z : ℂ) : Measurable (ringProfileWeight n k z) := by
  have hV : Measurable (fun y : RingIncrements (k + 1) ↦ periodicEnergy (‖z‖ ^ 2) y.val) :=
    (continuous_periodicEnergy _ _).measurable.comp measurable_subtype_coe
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hV.const_mul _))).mul
    (measurable_ringJacobianPrefactor n k z)

theorem logProfileWeight_eq_ringProfileWeight (n k : ℕ) (z : ℂ) (x : Fin k → ℝ) :
    logProfileWeight n k (z, x) =
      profileSpectralWeight n k z * ringProfileWeight n k z (pinnedIncrementEquiv k x) := by
  unfold logProfileWeight profileGibbsEnergy ringProfileWeight ringJacobianPrefactor
  rw [pinnedIncrementEquiv_val, ContinuousLinearEquiv.symm_apply_apply, mul_assoc]
  rfl

/-- Polynomial comparison of the actual Jacobian prefactor to a positive
reference weight with uniform log slopes, as in Appendix C. -/
def PolynomialRingPrefactorComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (η L P : ℝ) (W₀ : ℕ), 0 < η ∧ 0 ≤ L ∧ 0 ≤ P ∧
      ∀ (n k : ℕ), W₀ ≤ n + 2 → 4 ≤ k + 1 → k + 1 ≤ n + 2 →
        ∀ z ∈ bulk δ, ∃ H : RingIncrements (k + 1) → ℝ, Measurable H ∧
          (∀ y y', H y - H y' ≤ L * ∑ i, |y.val i - y'.val i|) ∧
          (∀ y, ringJacobianPrefactor n k z y ≤
            ENNReal.ofReal ((((n + 2) * (k + 1) : ℕ) : ℝ) ^ P) *
              ENNReal.ofReal (Real.exp (H y))) ∧
          (∀ y ∈ incrementCube (k + 1) η, ENNReal.ofReal (Real.exp (H y)) ≤
            ENNReal.ofReal ((((n + 2) * (k + 1) : ℕ) : ℝ) ^ P) * ringJacobianPrefactor n k z y)

theorem ringProfileWeight_tail_to_logProfileWeight (n k : ℕ) (z : ℂ) (r : ℝ)
    {c : ℝ≥0∞}
    (htail : (∫⁻ y in {y : RingIncrements (k + 1) | ∃ a b, r < ringLogMassDiff y a b},
      ringProfileWeight n k z y ∂pinnedIncrementMeasure k) ≤
        c * ∫⁻ y, ringProfileWeight n k z y ∂pinnedIncrementMeasure k) :
    (∫⁻ x in profileLogRangeBad k r, logProfileWeight n k (z, x)) ≤
      c * ∫⁻ x, logProfileWeight n k (z, x) := by
  let e := pinnedIncrementEquiv k
  let A : Set (RingIncrements (k + 1)) := {y | ∃ a b, r < ringLogMassDiff y a b}
  let G := ringProfileWeight n k z
  have hG := measurable_ringProfileWeight n k z
  have hpre : e ⁻¹' A = profileLogRangeBad k r := by
    ext x
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, profileLogRangeBad, Set.mem_iUnion, e,
      ringLogMassDiff_pinnedIncrementEquiv]
  have hpres : MeasurePreserving e (volume : Measure (Fin k → ℝ)) (pinnedIncrementMeasure k) :=
    ⟨e.continuous.measurable, rfl⟩
  have hset : (∫⁻ x in profileLogRangeBad k r, G (e x)) = ∫⁻ y in A, G y ∂pinnedIncrementMeasure k := by
    rw [← hpre]
    exact hpres.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding G A
  have hall : (∫⁻ x, G (e x)) = ∫⁻ y, G y ∂pinnedIncrementMeasure k := hpres.lintegral_comp hG
  have hm : Measurable (fun x ↦ G (e x)) := hG.comp e.continuous.measurable
  simp_rw [logProfileWeight_eq_ringProfileWeight n k z]
  change (∫⁻ x in profileLogRangeBad k r, profileSpectralWeight n k z * G (e x)) ≤
    c * ∫⁻ x, profileSpectralWeight n k z * G (e x)
  rw [lintegral_const_mul _ hm, lintegral_const_mul _ hm, hset, hall]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left htail zero_le

theorem ringProfileWeight_compare_of_jacobian (n k : ℕ) (z : ℂ)
    {η : ℝ} {H : RingIncrements (k+1) → ℝ} {a : ℝ≥0∞}
    (hFG : ∀ y, ringJacobianPrefactor n k z y≤a*ENNReal.ofReal (Real.exp (H y)))
    (hGF : ∀ y∈incrementCube (k+1) η,
      ENNReal.ofReal (Real.exp (H y))≤a*ringJacobianPrefactor n k z y) :
    (∀ y, ringProfileWeight n k z y≤a*gibbsWeight (‖z‖^2) (n+2 : ℕ) H y) ∧
    (∀ y∈incrementCube (k+1) η,
      gibbsWeight (‖z‖^2) (n+2 : ℕ) H y≤a*ringProfileWeight n k z y) := by
  let F := ringProfileWeight n k z
  let E₀ (y : RingIncrements (k + 1)) :=
    ENNReal.ofReal (Real.exp (-((n + 2 : ℕ) : ℝ) * periodicEnergy (‖z‖ ^ 2) y.val))
  have hG (y : RingIncrements (k + 1)) :
      gibbsWeight (‖z‖ ^ 2) (n + 2 : ℕ) H y = E₀ y * ENNReal.ofReal (Real.exp (H y)) := by
    unfold gibbsWeight E₀
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h1 (y : RingIncrements (k + 1)) : F y ≤ a * gibbsWeight (‖z‖ ^ 2) (n + 2 : ℕ) H y := by
    change E₀ y * ringJacobianPrefactor n k z y ≤ _
    rw [hG, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hFG y) zero_le
  have h2 (y : RingIncrements (k + 1)) (hy : y ∈ incrementCube (k + 1) η) :
      gibbsWeight (‖z‖ ^ 2) (n + 2 : ℕ) H y ≤ a * F y := by
    rw [hG]
    change E₀ y * ENNReal.ofReal (Real.exp (H y)) ≤ a * (E₀ y * ringJacobianPrefactor n k z y)
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hGF y hy) zero_le
  exact ⟨h1,h2⟩

/-- The finite mass-range estimate follows from the prefactor comparison. -/
theorem finiteIntensityMassRangeEstimate_of_prefactorComparison
    (h : PolynomialRingPrefactorComparison) : FiniteIntensityMassRangeEstimate 1 := by
  intro δ E hδ hδ₁ hE
  obtain ⟨η, L, P, W₀, hη, hL, hP, hcomp⟩ := h δ hδ hδ₁
  obtain ⟨C, W₁, hC, htail⟩ := exists_gibbsComparison_rangeTail hδ hδ₁.le hL hη hE hP
  refine ⟨C, max W₀ W₁, hC, ?_⟩
  intro W ℓ hw _ hℓ hℓW
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, W = n + 2 := ⟨W - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  apply rightEigenpairIntensity_massRange_le_of_density n k hℓ (isCompact_bulk δ).isClosed.measurableSet
  intro z hz
  obtain ⟨H, hH, hLip, hFG, hGF⟩ := hcomp n k ((le_max_left _ _).trans hw) hℓ hℓW z hz
  have hq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hqδ : ‖z‖ ^ 2 ≤ 1 - δ := hz
  obtain ⟨h1,h2⟩ := ringProfileWeight_compare_of_jacobian n k z hFG hGF
  have hh := htail (n + 2) k ((le_max_right _ _).trans hw) hℓ hℓW (‖z‖ ^ 2) hq hqδ
    hH (measurable_ringProfileWeight n k z) hLip h1 h2
  exact ringProfileWeight_tail_to_logProfileWeight n k z _ hh

/-- Theorem 1.1 follows once Appendix C's comparison is established for the
actual Jacobian prefactor. -/
theorem theorem1_1_of_polynomialRingPrefactorComparison (h : PolynomialRingPrefactorComparison) :
    Theorem1_1 :=
  theorem1_1_of_finiteIntensityMassRangeEstimate zero_le_one
    (finiteIntensityMassRangeEstimate_of_prefactorComparison h)

end NHBandPoisson
