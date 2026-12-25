module

public import NHBandPoisson.PinDiagonalChartDerivative
public import NHBandPoisson.EntryDensity
public import NHBandPoisson.ChartJacobian
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Exact area formula for one diagonal coordinate with a spectral cofactor mark. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Polynomial Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Diagonal parameters with a simple labelled root that avoids the pinned minor. -/
def goodPinDiagonalBranch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : Set ℂ :=
  {d | (addPinDiagonal A i d).charpoly.Separable ∧
    (principalMinor A i).charpoly.eval (orderedEigenvalues (addPinDiagonal A i d) j) ≠ 0}

/-- The spectral-side branch of the inverse diagonal map. -/
def pinSpectralBranch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : Set ℂ :=
  {z | (principalMinor A i).charpoly.eval z ≠ 0 ∧
    let B := addPinDiagonal A i (pinSpectralParameter A i z)
    B.charpoly.Separable ∧ orderedEigenvalues B j = z}

theorem measurableSet_goodPinDiagonalBranch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    MeasurableSet (goodPinDiagonalBranch A i j) := by
  have hM := (continuous_addPinDiagonal A i).measurable
  have hE : Measurable (fun d ↦ orderedEigenvalues (addPinDiagonal A i d) j) :=
    (measurable_orderedEigenvalues.eval (a := j)).comp hM
  exact (measurableSet_charpoly_separable.preimage hM).inter
    ((measurableSet_singleton (0 : ℂ)).compl.preimage
      ((principalMinor A i).charpoly.continuous.measurable.comp hE))

theorem measurableSet_pinSpectralBranch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    MeasurableSet (pinSpectralBranch A i j) := by
  have hM : Measurable (fun z ↦ addPinDiagonal A i (pinSpectralParameter A i z)) :=
    (continuous_addPinDiagonal A i).measurable.comp (measurable_pinSpectralParameter A i)
  have hE : Measurable (fun z ↦ orderedEigenvalues (addPinDiagonal A i (pinSpectralParameter A i z)) j) :=
    (measurable_orderedEigenvalues.eval (a := j)).comp hM
  exact ((measurableSet_singleton (0 : ℂ)).compl.preimage
      (principalMinor A i).charpoly.continuous.measurable).inter
    ((measurableSet_charpoly_separable.preimage hM).inter (measurableSet_eq_fun hE measurable_id))

theorem injOn_pinSpectralParameter_branch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    Set.InjOn (pinSpectralParameter A i) (pinSpectralBranch A i j) := by
  intro z hz w hw h
  exact hz.2.2.symm.trans ((congrArg (fun d ↦ orderedEigenvalues (addPinDiagonal A i d) j) h).trans hw.2.2)

theorem image_pinSpectralBranch (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    pinSpectralParameter A i '' pinSpectralBranch A i j = goodPinDiagonalBranch A i j := by
  ext d
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨hz.2.1, ?_⟩
    rw [hz.2.2]
    exact hz.1
  · intro hd
    let B := addPinDiagonal A i d
    let z := orderedEigenvalues B j
    have hr : B.charpoly.IsRoot z :=
      (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp
        ((mem_roots_iff_exists_orderedEigenvalues B z).mpr ⟨j,rfl⟩)
    have h := (isRoot_addPinDiagonal_iff_eq_parameter A i z d hd.2).mp hr
    refine ⟨z, ⟨hd.2, ?_⟩, h.symm⟩
    rw [← h]
    exact ⟨hd.1,rfl⟩

private noncomputable def scalarComplexRealCLM (d : ℂ) : ℂ →L[ℝ] ℂ :=
  (d • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private theorem det_scalarComplexRealCLM (d : ℂ) : (scalarComplexRealCLM d).det = ‖d‖ ^ 2 := by
  change LinearMap.det ((d • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, Module.finrank_self, pow_one,
    LinearMap.det_id, mul_one, Algebra.norm_complex_eq]
  change Complex.normSq d = _
  exact Complex.normSq_eq_norm_sq _

private theorem hasFDerivAt_real_scalarComplexRealCLM {f : ℂ → ℂ} {w d : ℂ}
    (h : HasDerivAt f d w) : HasFDerivAt f (scalarComplexRealCLM d) w := by
  have hh := h.hasFDerivAt.restrictScalars ℝ
  convert hh using 1
  ext z
  change d * z = z * d
  exact mul_comm _ _

theorem eval_derivative_ne_zero_of_root_separable {p : ℂ[X]} {z : ℂ}
    (hS : p.Separable) (hZ : p.IsRoot z) : p.derivative.eval z ≠ 0 := by
  have h := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp hS z
  change p.eval z = 0 at hZ
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact h.resolve_left (fun h' ↦ h' hZ)

theorem measurable_pinDiagonalResidueWeight_joint (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Measurable (fun p : ℂ × ℂ ↦ pinDiagonalResidueWeight (addPinDiagonal A i p.2) i p.1) := by
  simp_rw [pinDiagonalResidueWeight, principalMinor_addPinDiagonal, charpoly_addPinDiagonal,
    Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C]
  let P := A.charpoly
  let Q := (principalMinor A i).charpoly
  have h1 : Measurable (fun p : ℂ × ℂ ↦ Q.eval p.1) := Q.continuous.measurable.comp measurable_fst
  have h2 : Measurable (fun p : ℂ × ℂ ↦ P.derivative.eval p.1 - p.2 * Q.derivative.eval p.1) :=
    (P.derivative.continuous.measurable.comp measurable_fst).sub
      (measurable_snd.mul (Q.derivative.continuous.measurable.comp measurable_fst))
  exact (h1.div h2).norm.pow_const 2

/-- A Gaussian scalar diagonal integral over a simple spectral branch.
The squared diagonal cofactor ratio cancels the full planar Jacobian. -/
theorem lintegral_pinSpectralBranch_gaussian (hW : 0 < W) (A : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ d in goodPinDiagonalBranch A i j,
      ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i d) i
        (orderedEigenvalues (addPinDiagonal A i d) j)) * F (orderedEigenvalues (addPinDiagonal A i d) j,d)
        ∂entryLaw W) =
      ∫⁻ z in pinSpectralBranch A i j, entryDensity W (pinSpectralParameter A i z) *
        F (z, pinSpectralParameter A i z) := by
  let E (d : ℂ) := orderedEigenvalues (addPinDiagonal A i d) j
  let R (d : ℂ) := ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i d) i (E d))
  let T := pinSpectralParameter A i
  let G (d : ℂ) := entryDensity W d * (R d * F (E d,d))
  have hE : Measurable E := (measurable_orderedEigenvalues.eval (a := j)).comp
    (continuous_addPinDiagonal A i).measurable
  have hR : Measurable R := ENNReal.measurable_ofReal.comp
    ((measurable_pinDiagonalResidueWeight_joint A i).comp (hE.prodMk measurable_id))
  have hF' : Measurable (fun d ↦ R d * F (E d,d)) := hR.mul (hF.comp (hE.prodMk measurable_id))
  have hU := measurableSet_goodPinDiagonalBranch A i j
  change (∫⁻ d in goodPinDiagonalBranch A i j, R d * F (E d,d) ∂entryLaw W)= _
  rw [entryLaw_eq_withDensity hW, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_entryDensity W) hF' hU]
  change (∫⁻ d in goodPinDiagonalBranch A i j, G d) = _
  have hDer (z : ℂ) (hz : z ∈ pinSpectralBranch A i j) :
      HasDerivAt T (deriv T z) z := by
    have hr := (isRoot_addPinDiagonal_iff_eq_parameter A i z (T z) hz.1).mpr rfl
    have hd := hasDerivAt_pinSpectralParameter A i hz.1 hr
    exact hd.deriv.symm ▸ hd
  have hArea := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ)
    (s := pinSpectralBranch A i j) (f := T) (f' := fun z ↦ scalarComplexRealCLM (deriv T z))
    (measurableSet_pinSpectralBranch A i j)
    (fun z hz ↦ (hasFDerivAt_real_scalarComplexRealCLM (hDer z hz)).hasFDerivWithinAt)
    (injOn_pinSpectralParameter_branch A i j) G
  rw [show T '' pinSpectralBranch A i j = goodPinDiagonalBranch A i j from image_pinSpectralBranch A i j] at hArea
  rw [hArea]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinSpectralBranch A i j)] with z hz
  have hZ : E (T z) = z := hz.2.2
  have hRoot := (isRoot_addPinDiagonal_iff_eq_parameter A i z (T z) hz.1).mpr rfl
  have hc := pinDiagonalResidueWeight_mul_norm_deriv_sq A i hz.1 hRoot
    (eval_derivative_ne_zero_of_root_separable hz.2.1 hRoot)
  have hProd : ENNReal.ofReal (‖deriv T z‖ ^ 2) *
      ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i (T z)) i z) = 1 := by
    rw [mul_comm, ← ENNReal.ofReal_mul (show 0 ≤ pinDiagonalResidueWeight _ _ _ from sq_nonneg _),
      hc, ENNReal.ofReal_one]
  rw [det_scalarComplexRealCLM, abs_of_nonneg (sq_nonneg _)]
  unfold G R
  rw [hZ, ← show T z = pinSpectralParameter A i z from rfl]
  calc
    _ = (ENNReal.ofReal (‖deriv T z‖ ^ 2) *
        ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i (T z)) i z)) *
        (entryDensity W (T z) * F (z,T z)) := by ac_rfl
    _ = _ := by rw [hProd, one_mul]

end NHBandPoisson
