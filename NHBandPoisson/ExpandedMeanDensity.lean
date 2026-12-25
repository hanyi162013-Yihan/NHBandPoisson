module

public import NHBandPoisson.RingOpenDensityBallMeans
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Definition 1.1 of BandColumn_expanded. The finite per-site density
is normalized by the matrix size. The mean count in every Borel set
determines this density almost everywhere, and its continuous version
is unique at every point. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

/-- Equation (1.1), first identity, with eigenvalues counted with
algebraic multiplicity. The Borel set need not be bounded. -/
theorem expanded_mean_density (hW : 0 < W) (hL : 0 < L) {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ A, (eigenvalueCountIn A U : ℝ) ∂matrixLaw W L) =
      ((W*L:ℕ):ℝ) * ∫ z in U, (finiteRingDensity W L z).toReal :=
  integral_eigenvalueCountIn_eq_density (matrixLaw W L) hU
    ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteRingDensity_ne_top hW hL) (expectedSpectrum_matrixLaw_apply hW hL hU)

/-- The finite-volume characterization in Definition 1.1. -/
def IsRingMeanDensity (W L : ℕ) (f : ℂ → ℝ) : Prop :=
  ∀ U : Set ℂ, MeasurableSet U →
    (∫ A, (eigenvalueCountIn A U : ℝ) ∂matrixLaw W L) = ((W*L:ℕ):ℝ) * ∫ z in U, f z

theorem isRingMeanDensity_finiteRingDensity (hW : 0 < W) (hL : 0 < L) :
    IsRingMeanDensity W L (fun z ↦ (finiteRingDensity W L z).toReal) :=
  fun _ ↦ expanded_mean_density hW hL

theorem IsRingMeanDensity.integral_eq_one {f : ℂ → ℝ} (h : IsRingMeanDensity W L f)
    (hW : 0 < W) (hL : 0 < L) : (∫ z, f z) = 1 := by
  have hcount (A : BandMatrix W L) : eigenvalueCountIn A univ = W*L := by
    simp [eigenvalueCountIn,Site,Nat.mul_comm]
  have hu := h univ MeasurableSet.univ
  simp only [hcount,integral_const,probReal_univ,one_smul,setIntegral_univ] at hu
  apply mul_left_cancel₀ (show ((W*L:ℕ):ℝ) ≠ 0 by positivity)
  rw [mul_one]
  exact hu.symm

theorem integral_finiteRingDensity_toReal (hW : 0 < W) (hL : 0 < L) :
    (∫ z, (finiteRingDensity W L z).toReal) = 1 :=
  (isRingMeanDensity_finiteRingDensity hW hL).integral_eq_one hW hL

theorem integrable_finiteRingDensity_toReal (hW : 0 < W) (hL : 0 < L) :
    Integrable (fun z ↦ (finiteRingDensity W L z).toReal) :=
  integrable_of_integral_eq_one (integral_finiteRingDensity_toReal hW hL)

theorem lintegral_finiteRingDensity_eq_one (hW : 0 < W) (hL : 0 < L) :
    (∫⁻ z, finiteRingDensity W L z) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_finiteRingDensity_toReal hW hL)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  simp only [integral_finiteRingDensity_toReal hW hL,ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW hL _)] at h
  exact h.symm

/-- The count identity alone suffices for integrability and uniqueness
up to volume-null sets, by taking the whole plane as the first test. -/
theorem expanded_mean_density_iff_ae (hW : 0 < W) (hL : 0 < L) (f : ℂ → ℝ) :
    IsRingMeanDensity W L f ↔ f =ᵐ[volume] fun z ↦ (finiteRingDensity W L z).toReal := by
  constructor
  · intro h
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (integrable_of_integral_eq_one (h.integral_eq_one hW hL))
      (integrable_finiteRingDensity_toReal hW hL)
    intro U hU _
    exact mul_left_cancel₀ (show ((W*L:ℕ):ℝ) ≠ 0 by positivity)
      ((h U hU).symm.trans (expanded_mean_density hW hL hU))
  · intro hf U hU
    rw [expanded_mean_density hW hL hU,integral_congr_ae (ae_restrict_of_ae hf)]

theorem expanded_mean_density_iff_of_continuous (hW : 0 < W) (hL : 0 < L)
    {f : ℂ → ℝ} (hf : Continuous f) :
    IsRingMeanDensity W L f ↔ f = fun z ↦ (finiteRingDensity W L z).toReal := by
  rw [expanded_mean_density_iff_ae hW hL]
  exact ⟨fun h ↦ Measure.eq_of_ae_eq h hf (continuous_finiteRingDensity_toReal hW hL),
    fun h ↦ Filter.EventuallyEq.of_eq h⟩

/-- There is a unique continuous density satisfying the defining
identity for every Borel set. -/
theorem expanded_mean_density_existsUnique (hW : 0 < W) (hL : 0 < L) :
    ∃! f : ℂ → ℝ, Continuous f ∧ IsRingMeanDensity W L f :=
  ⟨_,⟨continuous_finiteRingDensity_toReal hW hL,isRingMeanDensity_finiteRingDensity hW hL⟩,
    fun _ h ↦ (expanded_mean_density_iff_of_continuous hW hL h.1).mp h.2⟩

end NHBandPoisson
