module

public import NHBandPoisson.GinibreLocalAngularSuppression

/-! A microscopic diagonal offset changes the radial trace by at most its size times a rank constant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem norm_trace_ginibreRingRadialShift_sub_scalarAngular_le (z : F → ℂ) (a : ℂ) (Y : J → ComplexUnitary F)
    (i : J) (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det)
    (hInv : ‖(ginibreRingRadialAngularFactor Y i)⁻¹‖ ≤ 2)
    (hz : ∀ j, ‖z j‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hOffset : ∀ j, ‖z j-a‖ ≤ ρ) :
    ‖(ginibreRingRadialShift z Y i).trace-((‖a‖^2:ℝ):ℂ)*((ginibreRingRadialAngularFactor Y i)⁻¹).trace‖ ≤
      4*(k:ℝ)^5*ρ := by
  let T := (Y i).val
  let Z := Matrix.diagonal z
  let A := a • (1:M)
  let Γ := ginibreRingRadialAngularFactor Y i
  let G := T*Γ⁻¹
  let S := A*G*Aᴴ*Tᴴ
  have hT : Tᴴ*T=1 := complexUnitary_conjTranspose_mul (Y i)
  have hU : ‖T‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one (Y i))
  have hZ : ‖Z‖ ≤ 1 := Matrix.norm_diagonal z ▸ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hz)
  have hA : ‖A‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases h : i=j <;> simp [A,h,ha]
  have hG : ‖G‖ ≤ 2*(k:ℝ) := by
    change ‖Γ⁻¹‖≤2 at hInv
    calc
      _ ≤ (k:ℝ)*‖T‖*‖Γ⁻¹‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*1*2 := by gcongr
      _ = _ := by ring
  have hDiff : ‖Z-A‖ ≤ ρ := norm_diagonal_sub_scalar_le_ginibre z a hρ hOffset
  have hAdj : ‖Zᴴ-Aᴴ‖ ≤ ρ := by rw [← Matrix.conjTranspose_sub,Matrix.norm_conjTranspose]; exact hDiff
  have hEq : ginibreRingRadialShift z Y i-S = (Z-A)*G*Zᴴ*Tᴴ+A*G*(Zᴴ-Aᴴ)*Tᴴ := by
    rw [ginibreRingRadialShift_eq_angularInverse z Y i hΓ]
    change Z*G*Zᴴ*Tᴴ-A*G*Aᴴ*Tᴴ = _
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  have hRight : ‖(Z-A)*G*Zᴴ*Tᴴ‖ ≤ 2*(k:ℝ)^4*ρ := by
    calc
      _ ≤ (k:ℝ)^3*‖Z-A‖*‖G‖*‖Zᴴ‖*‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k:ℝ)^3*ρ*(2*(k:ℝ))*1*1 := by rw [Matrix.norm_conjTranspose Z,Matrix.norm_conjTranspose T]; gcongr
      _ = _ := by ring
  have hLeft : ‖A*G*(Zᴴ-Aᴴ)*Tᴴ‖ ≤ 2*(k:ℝ)^4*ρ := by
    calc
      _ ≤ (k:ℝ)^3*‖A‖*‖G‖*‖Zᴴ-Aᴴ‖*‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k:ℝ)^3*1*(2*(k:ℝ))*ρ*1 := by rw [Matrix.norm_conjTranspose T]; gcongr
      _ = _ := by ring
  have hNorm : ‖ginibreRingRadialShift z Y i-S‖ ≤ 4*(k:ℝ)^4*ρ := by
    rw [hEq]
    exact (norm_add_le _ _).trans ((add_le_add hRight hLeft).trans_eq (by ring))
  have hTrace : S.trace=((‖a‖^2:ℝ):ℂ)*(Γ⁻¹).trace := by
    unfold S A G
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,smul_smul,mul_comm (star a),
      Complex.star_def,Complex.mul_conj,Matrix.trace_smul,Matrix.trace_mul_cycle,hT,Matrix.one_mul,smul_eq_mul]
    rw [Complex.sq_norm]
  have hErr := (norm_trace_le_card_mul_entrywise_norm (ginibreRingRadialShift z Y i-S)).trans
    (mul_le_mul_of_nonneg_left hNorm (by positivity))
  rw [Matrix.trace_sub,hTrace] at hErr
  exact hErr.trans_eq (by ring)

theorem trace_re_ginibreRingRadialShift_le (z : F → ℂ) (a : ℂ) (Y : J → ComplexUnitary F)
    (i : J) (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det)
    (hInv : ‖(ginibreRingRadialAngularFactor Y i)⁻¹‖ ≤ 2)
    (hz : ∀ j, ‖z j‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hOffset : ∀ j, ‖z j-a‖ ≤ ρ) :
    (ginibreRingRadialShift z Y i).trace.re ≤
      ‖a‖^2*((ginibreRingRadialAngularFactor Y i)⁻¹).trace.re+4*(k:ℝ)^5*ρ := by
  have h := norm_trace_ginibreRingRadialShift_sub_scalarAngular_le z a Y i hΓ hInv hz ha hρ hOffset
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  linarith only [hr]

end NHBandPoisson
