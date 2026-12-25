module

public import NHBandPoisson.OpenKernelAlignedSphereLaw
public import NHBandPoisson.LogProfileJacobian

/-! Common mass scaling disappears from the aligned projective law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

theorem exists_blockCoord_ne_zero_of_blockMass_pos {W ℓ : ℕ} (v : BandVector W ℓ)
    (b : Fin ℓ) (hb : 0 < blockMass v b) : ∃ j : Fin W, v (b,j) ≠ 0 := by
  by_contra! h
  have hz : blockMass v b = 0 := by simp [blockMass,h]
  exact hb.ne' hz

theorem openKernelProjectedWeight_smul_of_unit {W n : ℕ} (hW : 0 < W) (z : ℂ)
    (i : Site W (n+1)) (o : Fin W → ℂ) (ho : directionLengthSq o = 1)
    (v : BandVector W (n+1)) (hv : ∀ b, 0 < blockMass v b)
    {c : ℂ} (hc : c ≠ 0) :
    openKernelProjectedWeight z i o (c • v) = openKernelProjectedWeight z i o v := by
  obtain ⟨U,hU,hCol⟩ := exists_diagonalBlockUnitary_col i o ho
  let D := diagonalBlockMatrix U
  let V (b : Fin (n+1)) := (U b)ᴴ
  let u := Dᴴ *ᵥ v
  let e : Fin W → ℂ := Pi.single i.2 1
  have hO : U i.1 *ᵥ e = o := by
    unfold e
    rw [Matrix.mulVec_single]
    funext j
    have h := hCol (i.1,j)
    rw [Matrix.col_apply] at h
    simpa [diagonalBlockMatrix,Matrix.col_apply] using h
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hu : D *ᵥ u = v := by
    unfold u
    rw [Matrix.mulVec_mulVec,hD,Matrix.one_mulVec]
  have huM (b : Fin (n+1)) : 0 < blockMass u b := by
    rw [show u = diagonalBlockMatrix V *ᵥ v from by unfold u D V; rw [diagonalBlockMatrix_conjTranspose]]
    rw [blockMass_diagonalBlockMatrix_mulVec V (fun b ↦ by simp [V,hU b])]
    exact hv b
  have hS (b : Fin (n+1)) : 0 < openKernelNeighborMass u b :=
    (huM b).trans_le (blockMass_le_openKernelNeighborMass u b)
  have hSc (b : Fin (n+1)) : 0 < openKernelNeighborMass (c • u) b := by
    apply lt_of_lt_of_le _ (blockMass_le_openKernelNeighborMass (c • u) b)
    rw [blockMass_smul]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) (huM b)
  have hA (r : DeletedSite i) : ∃ j : OpenKernelActive r.val, u j.val ≠ 0 := by
    obtain ⟨a,ha⟩ := exists_blockCoord_ne_zero_of_blockMass_pos u r.val.1 (huM r.val.1)
    exact ⟨⟨(r.val.1,a),Or.inl rfl⟩,ha⟩
  have hMove : D *ᵥ (c • u) = c • v := by rw [Matrix.mulVec_smul,hu]
  rw [← hMove, ← hO, openKernelProjectedWeight_unitary z i U hU,
    openKernelProjectedWeight_basis hW z i _ hSc, openKernelProjectiveWeight_smul hW z i hc u hA,
    ← openKernelProjectedWeight_basis hW z i u hS]
  rw [← openKernelProjectedWeight_unitary z i U hU e u,hu]

theorem alignedVector_smul_mass {W ℓ : ℕ} (e : Fin W) {s : ℝ} (hs : 0 ≤ s) (μ : Fin ℓ → ℝ) :
    alignedVector e (s • μ) = (↑(Real.sqrt s) : ℂ) • alignedVector e μ := by
  funext j
  by_cases he : j.2 = e
  · simp [alignedVector,he,Real.sqrt_mul hs,Complex.ofReal_mul,smul_eq_mul]
  · simp [alignedVector,he]

theorem lintegral_openKernelAlignedWeight_smul_mass {W n : ℕ} (hW : 0 < W) (z : ℂ)
    (i : Site W (n+1)) (e : Fin W) {s : ℝ} (hs : 0 < s) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 < μ b) {H : BandVector W (n+1) → ℝ≥0∞}
    (hH : ∀ (c : ℂ), c ≠ 0 → ∀ v, H (c • v) = H v) :
    (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (s • μ)) * H (alignedVector e (s • μ))
      ∂kernelSphereLaw (Fin W)) =
      ∫⁻ o, openKernelProjectedWeight z i o (alignedVector e μ) * H (alignedVector e μ)
        ∂kernelSphereLaw (Fin W) := by
  have hc : (↑(Real.sqrt s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  rw [alignedVector_smul_mass e hs.le μ, hH _ hc]
  apply lintegral_congr_ae
  let : Nonempty (Fin W) := ⟨e⟩
  filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin W)] with o ho
  rw [openKernelProjectedWeight_smul_of_unit hW z i o ho _ (fun b ↦ by
    rw [blockMass_alignedVector e μ b (hμ b).le]
    exact hμ b) hc]

end NHBandPoisson
