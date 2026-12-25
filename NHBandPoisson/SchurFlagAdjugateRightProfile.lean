module

public import NHBandPoisson.SchurFlagSelectedSimpleRoot

/-! The normalized column mass of an adjugate reads off the right
eigenline at any simple root, including on Schur fibres whose unselected
eigenvalues can repeat. -/

@[expose] public noncomputable section

open Matrix Filter Polynomial
open scoped BigOperators Polynomial Topology

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

def adjugateRightBlockMassProfile (X₀ : M) (z : ℂ) (i : Fin L) : ℝ :=
  let A := (z • (1 : M) - X₀).adjugate
  (L : ℝ) * (∑ j : I, ∑ a : Fin W, ‖A (i, a) j‖ ^ 2) / ∑ j : I, ∑ r : I, ‖A r j‖ ^ 2

theorem measurable_adjugateRightBlockMassProfile :
    Measurable (fun p : M × ℂ => adjugateRightBlockMassProfile p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  let A (p : M × ℂ) := (p.2 • (1 : M) - p.1).adjugate
  have hA : Continuous A := ((continuous_snd.smul continuous_const).sub continuous_fst).matrix_adjugate
  have h (r j : I) : Measurable (fun p => ‖A p r j‖ ^ 2) := ((hA.matrix_elem r j).norm.pow 2).measurable
  exact (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun a _ => h (i, a) j)).div
    (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun r _ => h r j)

private theorem adjugate_mulVec_eq_derivative_smul_of_eigenvector
    (X₀ : M) (z : ℂ) (hRoot : X₀.charpoly.IsRoot z) (v : BandVector W L)
    (hv : X₀ *ᵥ v = z • v) :
    (z • (1 : M) - X₀).adjugate *ᵥ v = X₀.charpoly.derivative.eval z • v := by
  let q := deflatedCharpoly X₀ z
  let A (w : ℂ) : M := w • 1 - X₀
  let f (w : ℂ) := (A w).adjugate *ᵥ v
  let g (w : ℂ) := q.eval w • v
  have hA : Continuous A := (continuous_id.smul continuous_const).sub continuous_const
  have hf : Continuous f := hA.matrix_adjugate.matrix_mulVec continuous_const
  have hg : Continuous g := q.continuous.smul continuous_const
  have hEq : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [(self_mem_nhdsWithin : ({z}ᶜ : Set ℂ) ∈ 𝓝[≠] z)] with w hw
    have hne : w - z ≠ 0 := sub_ne_zero.mpr hw
    have hdet : (A w).det = (w - z) * q.eval w := by
      rw [show (A w).det = X₀.charpoly.eval w from (eval_charpoly_eq_det_smul_sub X₀ w).symm,
        charpoly_eq_mul_deflatedCharpoly X₀ hRoot]
      simp [q]
    have hMul : A w *ᵥ v = (w - z) • v := by
      simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
    have h := congrArg (fun B : M => B *ᵥ v) (Matrix.adjugate_mul (A w))
    change ((A w).adjugate * A w) *ᵥ v = ((A w).det • 1) *ᵥ v at h
    rw [← Matrix.mulVec_mulVec, hMul, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, hdet, mul_smul] at h
    exact (isUnit_iff_ne_zero.mpr hne).smul_left_cancel.mp h
  let _ : NeBot (𝓝[≠] z) := inferInstance
  have h := tendsto_nhds_unique_of_eventuallyEq hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt hEq
  change _ = q.eval z • v at h
  rw [show q.eval z = X₀.charpoly.derivative.eval z from eval_deflatedCharpoly_at_root X₀ hRoot] at h
  exact h

private theorem rightEigenpair_eq_smul_of_rootMultiplicity_le_one {X₀ : M} {z : ℂ}
    (hSimple : X₀.charpoly.rootMultiplicity z ≤ 1) {v w : BandVector W L}
    (hv : v ≠ 0) (hev : RightEigenpair X₀ z v) (hew : RightEigenpair X₀ z w) :
    ∃ c : ℂ, c • v = w := by
  let E := Module.End.eigenspace X₀.mulVecLin z
  let v₀ : E := ⟨v, Module.End.mem_eigenspace_iff.2 hev⟩
  let w₀ : E := ⟨w, Module.End.mem_eigenspace_iff.2 hew⟩
  have hv₀ : v₀ ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hUpper : Module.finrank ℂ E ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le X₀.mulVecLin z
    rw [X₀.charpoly_mulVecLin] at h
    exact h.trans hSimple
  have hLower : 0 < Module.finrank ℂ E := Module.finrank_pos_iff_exists_ne_zero.2 ⟨v₀, hv₀⟩
  have hd : Module.finrank ℂ E = 1 := by omega
  obtain ⟨c, h⟩ := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).1 hd w₀
  exact ⟨c, congrArg Subtype.val h⟩

set_option maxHeartbeats 3200000 in
theorem adjugateRightBlockMassProfile_eq_of_simple_eigenvector (X₀ : M) (z : ℂ)
    (hRoot : X₀.charpoly.IsRoot z) (hSimple : X₀.charpoly.rootMultiplicity z ≤ 1)
    (v : BandVector W L) (hv : v ≠ 0) (he : RightEigenpair X₀ z v) (i : Fin L) :
    adjugateRightBlockMassProfile X₀ z i = (L : ℝ) * blockMass v i / totalMass v := by
  let A := z • (1 : M) - X₀
  let B := A.adjugate
  have hDer : X₀.charpoly.derivative.eval z ≠ 0 := by
    intro h
    have hTwo := (Polynomial.one_lt_rootMultiplicity_iff_isRoot X₀.charpoly_monic.ne_zero).mpr
      ⟨hRoot, h⟩
    omega
  have hB : B ≠ 0 := by
    intro hz
    have h := adjugate_mulVec_eq_derivative_smul_of_eigenvector X₀ z hRoot v he
    change B *ᵥ v = _ at h
    rw [hz, Matrix.zero_mulVec] at h
    exact (smul_ne_zero hDer hv) h.symm
  have hDet : A.det = 0 := (eval_charpoly_eq_det_smul_sub X₀ z).symm.trans hRoot
  have hBCol (j : I) : RightEigenpair X₀ z (B.col j) := by
    have hAB : A * B = 0 := by
      unfold B
      rw [Matrix.mul_adjugate, hDet, zero_smul]
    have h : A *ᵥ B.col j = 0 := by
      rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]
    change X₀ *ᵥ B.col j = z • B.col j
    exact (sub_eq_zero.mp (by simpa only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      using h : z • B.col j - X₀ *ᵥ B.col j = 0)).symm
  choose c hc using fun j => rightEigenpair_eq_smul_of_rootMultiplicity_le_one hSimple hv he (hBCol j)
  have hEntry (r j : I) : ‖B r j‖ ^ 2 = ‖c j‖ ^ 2 * ‖v r‖ ^ 2 := by
    have h := congrFun (hc j) r
    change c j * v r = B r j at h
    rw [← h, norm_mul, mul_pow]
  let S := ∑ j, ‖c j‖ ^ 2
  have hS : S ≠ 0 := by
    intro hZero
    have hz (j : I) : ‖c j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c j‖)).mp hZero j (Finset.mem_univ j)
    apply hB
    ext r j
    have h := hEntry r j
    rw [hz j, zero_mul] at h
    simpa using h
  have hMass : (∑ r : I, ‖v r‖ ^ 2) = totalMass v := by
    unfold totalMass blockMass
    exact Fintype.sum_prod_type _
  unfold adjugateRightBlockMassProfile
  change (L : ℝ) * (∑ j : I, ∑ a : Fin W, ‖B (i, a) j‖ ^ 2) /
      (∑ j : I, ∑ r : I, ‖B r j‖ ^ 2) = _
  simp_rw [hEntry, ← Finset.mul_sum, ← Finset.sum_mul]
  change (L : ℝ) * (S * blockMass v i) / (S * (∑ r : I, ‖v r‖ ^ 2)) = _
  rw [hMass, show (L : ℝ) * (S * blockMass v i) = S * ((L : ℝ) * blockMass v i) by ring,
    mul_div_mul_left _ _ hS]

end NHBandPoisson
