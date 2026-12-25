module

public import NHBandPoisson.SchurFlagHaarChartDensity

/-! The exact factorial normalization of the affine Haar density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

def schurFlagHaarGramWeight (m : ℕ) (T : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ∏ j : Fin k, ‖(T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det‖ ^ 2 *
    (‖T j j‖ ^ 2) ^ schurFlagColumnExponent (m := m) j

private theorem schurFlagHaarGramWeight_factor_pos
    (m : ℕ) (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0)
    (j : Fin k) :
    0 < ‖(T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det‖ ^ 2 *
      (‖T j j‖ ^ 2) ^ schurFlagColumnExponent (m := m) j := by
  have hD (i : Fin k) : T i i ≠ 0 := hT.det_ne_zero_iff.mp hDet i
  have hp : (T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det ≠ 0 := by
    have ht : (T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).IsUpperTriangular :=
      fun _ _ h ↦ hT h
    exact ht.det_ne_zero_iff.mpr (fun i ↦ hD (flagPrefixIndex j i))
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))
    (pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (hD j))) _)

theorem schurFlagHaarGramWeight_pos
    (m : ℕ) (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0) :
    0 < schurFlagHaarGramWeight m T :=
  Finset.prod_pos (fun j _ ↦ schurFlagHaarGramWeight_factor_pos m T hT hDet j)

theorem schurFlagHaarChartDensity_eq
    (u : SchurFlagFrameCoords k m) (U : ComplexUnitary R) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0)
    (hQ : schurFlagUnitaryColumns U * T = schurFlagFrameOfCoords u) :
    schurFlagHaarChartDensity u =
      ENNReal.ofReal ((schurFlagReferenceVolumeFactor (k+m) k * schurFlagHaarGramWeight m T)⁻¹) := by
  let a (j : Fin k) := schurFlagColumnExponent (m := m) j
  let D (j : Fin k) := ‖(T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det‖ ^ 2 * (‖T j j‖ ^ 2) ^ a j
  have hD (j : Fin k) : 0 < D j := schurFlagHaarGramWeight_factor_pos m T hT hDet j
  have hc : Fintype.card (SchurFlagChartIndex k m) = (k+m)*k := by
    rw [Fintype.card_congr (schurFlagChartEntryEquiv k m),Fintype.card_prod,Fintype.card_sum]
    simp
  have hN (j : Fin k) : k+m - (j.val+1) = a j := by
    dsimp [a,schurFlagColumnExponent]
    omega
  have hπ (j : Fin k) : Real.pi ^ (k+m) = Real.pi ^ (j.val+1) * Real.pi ^ a j := by
    rw [← pow_add]
    congr 1
    have h := hN j
    omega
  have hC := lintegral_schurFlagColumnProduct U T hT hDet
  dsimp only at hC
  rw [hQ] at hC
  unfold schurFlagHaarChartDensity
  have hConst : ENNReal.ofReal (Real.pi⁻¹ ^ ((k+m)*k)) =
      ∏ _j : Fin k, ENNReal.ofReal (Real.pi⁻¹ ^ (k+m)) := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul,ENNReal.ofReal_pow (by positivity)]
  rw [hC,hc,hConst,← Finset.prod_mul_distrib]
  change (∏ j : Fin k, ENNReal.ofReal (Real.pi⁻¹ ^ (k+m)) *
    (ENNReal.ofReal (Real.pi^(j.val+1) / D j) * (a j).factorial)) = _
  unfold schurFlagReferenceVolumeFactor schurFlagHaarGramWeight
  simp_rw [hN]
  change _ = ENNReal.ofReal (((∏ j : Fin k, Real.pi ^ a j / ((a j).factorial : ℝ)) *
    ∏ j : Fin k, D j)⁻¹)
  rw [← Finset.prod_mul_distrib,← Finset.prod_inv_distrib,
    ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow,hπ j]
  field_simp [Real.pi_pos.ne', (hD j).ne']

end NHBandPoisson
