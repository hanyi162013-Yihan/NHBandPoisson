module

public import NHBandPoisson.GinibreJacobiNormalizedStability
public import NHBandPoisson.GaussianProductPowerMoments

/-! A fixed-rank Jacobi determinant has a uniform bound even when the raw
normal columns are large, because its normalized columns are isometric. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Nonempty F]

theorem norm_ginibreJacobi_isometricMatrix_le (T : Matrix I I ℂ) (C : Matrix I F ℂ)
    (hC : Cᴴ*C=1) : ‖Cᴴ*T*C‖≤‖T‖ := by
  have hSq := Matrix.l2_opNorm_conjTranspose_mul_self C
  rw [hC,norm_one] at hSq
  have hN : ‖C‖=1 := by nlinarith only [hSq,norm_nonneg C,sq_nonneg (‖C‖-1)]
  calc
    _ ≤ ‖Cᴴ*T‖*‖C‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Cᴴ‖*‖T‖)*‖C‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose,hN,one_mul,mul_one]

theorem norm_det_ginibreJacobi_ratio_le (T : Matrix I I ℂ) (C : Matrix I F ℂ)
    (hC : Cᴴ*C=1) (d₀ : ℂ) (hd₀ : 1≤‖d₀‖) {K : ℝ} (hK : ‖T‖≤K) :
    ‖(Cᴴ*T*C).det/d₀‖≤((Fintype.card F).factorial:ℝ)*K^(Fintype.card F) := by
  let B := Cᴴ*T*C
  have hB : ‖B‖≤K := (norm_ginibreJacobi_isometricMatrix_le T C hC).trans hK
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) hd₀).trans
  simpa only [Fintype.card_perm] using norm_det_le_of_entries_le B
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm B i j).trans hB)

end NHBandPoisson
