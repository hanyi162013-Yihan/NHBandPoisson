module

public import NHBandPoisson.GinibreRadialAngularChart
public import NHBandPoisson.GinibreMatrixExponentialQuadraticControl
public import NHBandPoisson.CrossoverCenterPhysicalTensorTerms

/-! After freezing the microscopic offset in the radial block,
the scalar radial shift has an explicit second-order jet in left increments. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem ginibreRingRadialShift_scalar_eq_leftIncrementStencil (hl : 3≤l+1) (a : ℂ) (u : J→U) (i : J) :
    let V (j : J) := ginibreRingRelativeUnitary u j (next j)
    ginibreRingRadialShift (fun _ ↦ a) u i =
      ((‖a‖^2:ℝ):ℂ) • (((1/3:ℂ) • ((V (prev i))ᴴ+1+V i) : M)⁻¹) := by
  intro V
  have hDiag : Matrix.diagonal (fun _ : F ↦ a)=a • (1:M) := by
    ext r s
    by_cases h : r=s <;> simp [h]
  have hInv : (u i).val⁻¹=(u i).valᴴ :=
    Matrix.inv_eq_right_inv (complexUnitary_mul_conjTranspose (u i))
  have hV : (u i).val*ginibreRingAngularLower u i=(1/3:ℂ) • ((V (prev i))ᴴ+1+V i) := by
    rw [ginibreRingAngularLower_eq_neighbors hl,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_add,
      complexUnitary_mul_conjTranspose (u i)]
    have h₁ : (V (prev i))ᴴ=(u i).val*(u (prev i)).valᴴ := by
      unfold V ginibreRingRelativeUnitary
      rw [Equiv.apply_symm_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [h₁]
    rfl
  rw [ginibreRingRadialShift,hDiag,← hV,Matrix.mul_inv_rev,hInv]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]
  rw [Complex.star_def,mul_comm (starRingEnd ℂ a) a,Complex.mul_conj,Complex.sq_norm]

def crossoverBulkScalarAngularLinear (Y : J→M) (i : J) : M :=
  (1/3:ℂ) • (((-Complex.I) • Y (prev i))ᴴ+(-Complex.I) • Y i)

def crossoverBulkScalarAngularQuadratic (Y : J→M) (i : J) : M :=
  (1/3:ℂ) • ((((1/2:ℂ) • ((-Complex.I) • Y (prev i))^2):M)ᴴ+
    (1/2:ℂ) • ((-Complex.I) • Y i)^2)

def crossoverBulkScalarRadialLinear (q : ℝ) (S Y : J→M) (i : J) : M :=
  S i-1+(q:ℂ) • crossoverBulkScalarAngularLinear Y i

def crossoverBulkScalarRadialQuadratic (q : ℝ) (Y : J→M) (i : J) : M :=
  -(q:ℂ) • ((crossoverBulkScalarAngularLinear Y i)^2-crossoverBulkScalarAngularQuadratic Y i)

set_option maxHeartbeats 4800000 in
theorem ginibreRingScalarRadial_quadratic_control (hl : 3≤l+1) (a : ℂ) (ha : ‖a‖^2≤1)
    (u : J→U) (S Y : J→M)
    (hMatch : ∀ j,ginibreRingRelativeUnitary u j (next j)=crossoverCenterPhysicalAngular Y j)
    (i : J) {r : ℝ} (hr : 0≤r) (hr₀ : r≤1/24)
    (hS : ‖S i-1‖≤r) (hY : ‖Y i‖≤r) (hPrev : ‖Y (prev i)‖≤r) :
    GinibreQuadraticMatrixControl r 1600
      (S i-ginibreRingRadialShift (fun _ ↦ a) u i) (((1-‖a‖^2:ℝ):ℂ) • (1:M))
      (crossoverBulkScalarRadialLinear (‖a‖^2) S Y i)
      (crossoverBulkScalarRadialQuadratic (‖a‖^2) Y i) := by
  let Z (j : J) := (-Complex.I) • Y j
  let V (j : J) := crossoverCenterPhysicalAngular Y j
  have hAngle (j : J) (hj : ‖Y j‖≤r) :
      GinibreQuadraticMatrixControl r 4 (V j) 1 (Z j) ((1/2:ℂ) • (Z j)^2) :=
    ginibreMatrixExponential_quadratic_control (Nat.succ_pos k) _ hr (hr₀.trans (by norm_num))
      (by simpa only [Z,norm_smul,norm_neg,Complex.norm_I,one_mul] using hj)
  have hId : GinibreQuadraticMatrixControl r 1 (1:M) 1 0 0 := by
    simpa only [norm_one] using GinibreQuadraticMatrixControl.const r hr (1:M)
  let A := (1/3:ℂ) • ((V (prev i))ᴴ+1+V i)
  let B := crossoverBulkScalarAngularLinear Y i
  let C := crossoverBulkScalarAngularQuadratic Y i
  have hA : GinibreQuadraticMatrixControl r 3 A 1 B C := by
    have h := (((hAngle (prev i) hPrev).conjTranspose.add hId).add (hAngle i hY)).smul (1/3)
    have h₁ : (1/3:ℂ) • ((1:M)+1+1)=1 := by
      rw [show (1:M)+1+1=(3:ℂ) • (1:M) by
        rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul],smul_smul]
      norm_num
    simpa only [Matrix.conjTranspose_one,add_zero,h₁,show ‖(1/3:ℂ)‖*(4+1+4)=3 by norm_num [norm_div],
      A,B,C,crossoverBulkScalarAngularLinear,crossoverBulkScalarAngularQuadratic,Z] using h
  have hAi := hA.inv_one hr (hr₀.trans (by norm_num)) (by linarith only [hr₀] : 3*3*r≤1/2)
  have hS' : GinibreQuadraticMatrixControl r 1 (S i) 1 (S i-1) 0 := by
    refine ⟨zero_le_one,by simp,by simpa using hS,by simp [sq_nonneg],
      ?_⟩
    rw [sub_self,sub_zero,norm_zero,one_mul]
    positivity
  have h := hS'.sub (hAi.smul ((‖a‖^2:ℝ):ℂ))
  have hq : ‖((‖a‖^2:ℝ):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact ha
  have hK : 1+‖((‖a‖^2:ℝ):ℂ)‖*(1+3+9*3^2+54*3^3)≤1600 := by
    calc
      _ ≤ (1:ℝ)+1*(1+3+9*3^2+54*3^3) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hq
          (by norm_num : (0:ℝ)≤1+3+9*3^2+54*3^3)) 1
      _ ≤ _ := by norm_num
  have hFlat : (1:M)-((‖a‖^2:ℝ):ℂ) • (1:M)=(((1-‖a‖^2:ℝ):ℂ) • (1:M)) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  simpa only [ginibreRingRadialShift_scalar_eq_leftIncrementStencil hl a u i,hMatch,A,
    V,B,C,crossoverBulkScalarRadialLinear,crossoverBulkScalarRadialQuadratic,smul_neg,sub_neg_eq_add,zero_sub,
    neg_smul,hFlat] using h.weaken hr hK

theorem sum_trace_crossoverBulkScalarRadialLinear (q : ℝ) (S Y : J→M)
    (hY : ∀ i, (Y i).IsHermitian) :
    (∑ i,(crossoverBulkScalarRadialLinear q S Y i).trace)=∑ i,(S i-1).trace := by
  simp only [crossoverBulkScalarRadialLinear,crossoverBulkScalarAngularLinear,Matrix.trace_add,
    Matrix.trace_smul,← Finset.smul_sum,Finset.sum_add_distrib]
  have hCancel : (∑ i,(((-Complex.I) • Y (prev i))ᴴ).trace)+(∑ i,(-Complex.I) • (Y i).trace)=0 := by
    simp only [Matrix.conjTranspose_smul,(hY _).eq,Matrix.trace_smul,
      Equiv.sum_comp prev (fun i ↦ star (-Complex.I) • (Y i).trace)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← add_smul]
    simp
  rw [Finset.smul_sum,hCancel,smul_zero,smul_zero,add_zero]

end NHBandPoisson
