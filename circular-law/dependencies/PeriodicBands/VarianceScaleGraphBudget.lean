module

public import PeriodicBands.FrameCoordinateInverse

/-! # The square variance normalization costs at most w/2 in graph volume

The scalar identity factor has Hilbert--Schmidt energy exactly w, so the
product and energy bounds suffice without a separate logarithmic estimate.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem variance_scale_identity_energy {m w : ℕ} (hm : 0 < m) :
    (∑ i, ∑ j, ‖(((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2) = w := by
  classical
  let s := Real.sqrt ((w : ℝ) / m)
  have hRow (i : Fin m) :
      (∑ j, ‖((s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2) = s ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · intro j _ hji
      simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hji), smul_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    · simp
  change (∑ i : Fin m, ∑ j, ‖((s : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2) = w
  simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show s ^ 2 = (w : ℝ) / m from Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hmNe : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem variance_scale_identity_graph_budget {m w : ℕ} (hm : 0 < m) :
    graphLogVolume (((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ≤ (w : ℝ) / 2 := by
  have h := graphLogVolume_le_half_energy
    (((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
  rwa [variance_scale_identity_energy hm] at h

theorem fresh_variance_deformation_graph_budget {m w : ℕ} (hm : 0 < m)
    (F B : Matrix (Fin m) (Fin m) ℂ) :
    graphLogVolume ((((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • F) * B) ≤
      graphLogVolume F + graphLogVolume B + (w : ℝ) / 2 := by
  let S : Matrix (Fin m) (Fin m) ℂ := ((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • 1
  have hScale : (((Real.sqrt ((w : ℝ) / m) : ℝ) : ℂ) • F) = S * F := by
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hScale]
  have hProduct := graphLogVolume_mul_le (S * F) B
  have hFirst := graphLogVolume_mul_le S F
  have hBudget : graphLogVolume S ≤ (w : ℝ) / 2 := variance_scale_identity_graph_budget hm
  linarith

end PeriodicBands
