module

public import NHBandPoisson.GaussianRowSpectralChart
public import Mathlib.Analysis.Normed.Field.Basic

/-! The simple-eigenvalue projector from the resolvent pole. -/

@[expose] public section

open Filter Polynomial
open scoped Matrix Polynomial Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem eval_charpoly_eq_det_smul_sub {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (z : ℂ) : A.charpoly.eval z = (z • 1 - A).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext j k
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- The normalized adjugate which gives the resolvent coefficient at a
simple eigenvalue. -/
noncomputable def spectralResidueProjector (A : BandMatrix W ℓ) (w : ℂ) : BandMatrix W ℓ :=
  (A.charpoly.derivative.eval w)⁻¹ • (w • 1 - A).adjugate

theorem spectralResidueProjector_diag (A : BandMatrix W ℓ) (w : ℂ) (i : Site W ℓ) :
    spectralResidueProjector A w i i =
      (principalMinor A i).charpoly.eval w / A.charpoly.derivative.eval w := by
  have h : principalMinor (w • 1 - A) i = w • 1 - principalMinor A i := by
    ext j k
    have hjk : j.val = k.val ↔ j = k := Subtype.val_injective.eq_iff
    simp [principalMinor, Matrix.one_apply, hjk]
  simp only [spectralResidueProjector, Matrix.smul_apply, smul_eq_mul,
    adjugate_diag_eq_principalMinor_det, h, ← eval_charpoly_eq_det_smul_sub, div_eq_mul_inv, mul_comm]

theorem pinDiagonalResidueWeight_eq_projector (A : BandMatrix W ℓ) (w : ℂ) (i : Site W ℓ) :
    pinDiagonalResidueWeight A i w = ‖spectralResidueProjector A w i i‖ ^ 2 := by
  rw [pinDiagonalResidueWeight, spectralResidueProjector_diag]

/-- Remove a single linear root factor from the characteristic polynomial. -/
noncomputable def deflatedCharpoly (A : BandMatrix W ℓ) (w : ℂ) : ℂ[X] :=
  A.charpoly /ₘ (X - C w)

theorem charpoly_eq_mul_deflatedCharpoly (A : BandMatrix W ℓ) {w : ℂ} (hw : A.charpoly.IsRoot w) :
    A.charpoly = (X - C w) * deflatedCharpoly A w :=
  (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hw).symm

theorem eval_deflatedCharpoly_at_root (A : BandMatrix W ℓ) {w : ℂ} (hw : A.charpoly.IsRoot w) :
    (deflatedCharpoly A w).eval w = A.charpoly.derivative.eval w := by
  conv_rhs => rw [charpoly_eq_mul_deflatedCharpoly A hw]
  simp [Polynomial.derivative_mul]

private theorem continuous_spectralAdjugate (A : BandMatrix W ℓ) :
    Continuous (fun z : ℂ ↦ (z • 1 - A).adjugate) := by
  apply continuous_matrix
  intro i j
  exact (continuous_adjugate_apply i j).comp ((continuous_id.smul continuous_const).sub continuous_const)

/-- The scaled resolvent converges to the normalized adjugate at a simple root. -/
theorem tendsto_resolvent_simple_projector (A : BandMatrix W ℓ) {w : ℂ}
    (hA : A.charpoly.Separable) (hw : A.charpoly.IsRoot w) :
    Tendsto (fun z : ℂ ↦ (w - z) • (shiftedBandMatrix A z)⁻¹)
      (𝓝[≠] w) (𝓝 (spectralResidueProjector A w)) := by
  let q := deflatedCharpoly A w
  let M (z : ℂ) : BandMatrix W ℓ := z • 1 - A
  let F (z : ℂ) := (q.eval z)⁻¹ • (M z).adjugate
  have hq : q.eval w ≠ 0 := by
    rw [show q.eval w = A.charpoly.derivative.eval w from eval_deflatedCharpoly_at_root A hw]
    exact eval_derivative_ne_zero_of_root_separable hA hw
  have hCon : ContinuousAt F w :=
    (q.continuous.continuousAt.inv₀ hq).smul (continuous_spectralAdjugate A).continuousAt
  have hLim : Tendsto F (𝓝[≠] w) (𝓝 (spectralResidueProjector A w)) := by
    have he : F w = spectralResidueProjector A w := by
      unfold F spectralResidueProjector
      rw [show q.eval w = A.charpoly.derivative.eval w from eval_deflatedCharpoly_at_root A hw]
    rw [← he]
    exact hCon.continuousWithinAt
  have hEv : ∀ᶠ z in 𝓝[≠] w, (w-z) • (shiftedBandMatrix A z)⁻¹ = F z := by
    have hqn : ∀ᶠ z in 𝓝 w, q.eval z ≠ 0 :=
      q.continuous.continuousAt.eventually_ne hq
    filter_upwards [hqn.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ({w}ᶜ : Set ℂ) ∈ 𝓝[≠] w)] with z hqz hzne
    have hz : z ≠ w := hzne
    have hdet : (M z).det = (z - w) * q.eval z := by
      rw [show (M z).det = A.charpoly.eval z from (eval_charpoly_eq_det_smul_sub A z).symm,
        charpoly_eq_mul_deflatedCharpoly A hw]
      simp [q]
    have hMn : (M z).det ≠ 0 := by rw [hdet]; exact mul_ne_zero (sub_ne_zero.mpr hz) hqz
    have hshift : shiftedBandMatrix A z = -M z := by simp [M, shiftedBandMatrix, neg_sub]
    have hInv : (shiftedBandMatrix A z)⁻¹ = -(M z)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [hshift, neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMn)]
    rw [hInv, smul_neg, ← neg_smul, neg_sub, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, hdet]
    unfold F
    congr 1
    field_simp [sub_ne_zero.mpr hz, hqz]
  exact hLim.congr' (Filter.EventuallyEq.symm hEv)

/-- The normalized adjugate maps into the right eigenspace. -/
theorem spectralResidueProjector_apply_isEigenvector (A : BandMatrix W ℓ) {w : ℂ}
    (hw : A.charpoly.IsRoot w) (v : BandVector W ℓ) :
    A *ᵥ (spectralResidueProjector A w *ᵥ v) = w • (spectralResidueProjector A w *ᵥ v) := by
  let M : BandMatrix W ℓ := w • 1 - A
  have hdet : M.det = 0 := (eval_charpoly_eq_det_smul_sub A w).symm.trans hw
  have h : M * spectralResidueProjector A w = 0 := by
    rw [spectralResidueProjector, Matrix.mul_smul, show w • 1 - A = M from rfl,
      Matrix.mul_adjugate, hdet, zero_smul, smul_zero]
  have hv : M *ᵥ (spectralResidueProjector A w *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  apply (sub_eq_zero.mp ?_).symm
  simpa only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv

/-- The normalized adjugate fixes every vector at the simple eigenvalue. -/
theorem spectralResidueProjector_apply_eq_self (A : BandMatrix W ℓ) {w : ℂ}
    (hA : A.charpoly.Separable) (hw : A.charpoly.IsRoot w) (v : BandVector W ℓ)
    (hv : A *ᵥ v = w • v) : spectralResidueProjector A w *ᵥ v = v := by
  let q := deflatedCharpoly A w
  let M (z : ℂ) : BandMatrix W ℓ := z • 1 - A
  let F (z : ℂ) := (M z).adjugate *ᵥ v
  let G (z : ℂ) := q.eval z • v
  have hf : Continuous F := (continuous_spectralAdjugate A).matrix_mulVec continuous_const
  have hg : Continuous G := q.continuous.smul continuous_const
  have hEq : F =ᶠ[𝓝[≠] w] G := by
    filter_upwards [(self_mem_nhdsWithin : ({w}ᶜ : Set ℂ) ∈ 𝓝[≠] w)] with z hn
    have hz : z ≠ w := hn
    have hdet : (M z).det = (z - w) * q.eval z := by
      rw [show (M z).det = A.charpoly.eval z from (eval_charpoly_eq_det_smul_sub A z).symm,
        charpoly_eq_mul_deflatedCharpoly A hw]
      simp [q]
    have hM : M z *ᵥ v = (z-w) • v := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
    have h := congrArg (fun B : BandMatrix W ℓ ↦ B *ᵥ v) (Matrix.adjugate_mul (M z))
    change ((M z).adjugate * M z) *ᵥ v = ((M z).det • 1) *ᵥ v at h
    rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
      hdet, mul_smul] at h
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz)).smul_left_cancel.mp h
  let : NeBot (𝓝[≠] w) := inferInstance
  have hv' : F w = G w := tendsto_nhds_unique_of_eventuallyEq
    hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt hEq
  have hq : q.eval w = A.charpoly.derivative.eval w := eval_deflatedCharpoly_at_root A hw
  have hn : A.charpoly.derivative.eval w ≠ 0 := eval_derivative_ne_zero_of_root_separable hA hw
  rw [spectralResidueProjector, Matrix.smul_mulVec, show (w • 1 - A).adjugate *ᵥ v = F w from rfl,
    hv', show G w = q.eval w • v from rfl, hq, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- At a simple eigenvalue the resolvent coefficient is idempotent. -/
theorem spectralResidueProjector_idempotent (A : BandMatrix W ℓ) {w : ℂ}
    (hA : A.charpoly.Separable) (hw : A.charpoly.IsRoot w) :
    spectralResidueProjector A w * spectralResidueProjector A w = spectralResidueProjector A w := by
  ext i j
  let v : BandVector W ℓ := Pi.single j 1
  have h := spectralResidueProjector_apply_eq_self A hA hw
    (spectralResidueProjector A w *ᵥ v) (spectralResidueProjector_apply_isEigenvector A hw v)
  rw [Matrix.mulVec_mulVec] at h
  simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h i

end NHBandPoisson
