module

public import NHBandPoisson.GinibreRadialShiftL2
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.GinibreRingRelativeUnitaryLinear

/-! Local determinant radii in terms of the retained frame increments,
angular logarithms, and Wishart deviations. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def ginibreRingScalarAngularConstant (k : ℕ) : ℝ := 2+2*(k:ℝ)*(Real.exp 1+1)

def ginibreRingScalarFrameSize (g h : J → M) (i : J) : ℝ := ‖g i-1‖+‖h i-1‖

def ginibreRingScalarLocalRadius (g h S Ξ : J → M) (ρ : ℝ) (i : J) : ℝ :=
  ginibreRingScalarFrameSize g h i+ginibreRingScalarFrameSize g h (next i)+‖S i-1‖+
    ginibreRingScalarAngularConstant k*(ginibreMatrixOperatorNorm (Ξ i)+ginibreMatrixOperatorNorm (Ξ (prev i))+ρ)

theorem ginibreRingScalarAngularConstant_nonneg (k : ℕ) : 0≤ginibreRingScalarAngularConstant k := by
  unfold ginibreRingScalarAngularConstant
  positivity

theorem norm_ginibreRingAngularAdjacent_sub_one_le (hk : 0<k) (Y : J → U) (Ξ : J → M)
    (hΞ : ∀ i, (Ξ i).IsHermitian)
    (hY : ∀ i, Y (next i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i))
    (i : J) (hSmall : ginibreMatrixOperatorNorm (Ξ i)≤1) :
    ‖((Y i)⁻¹*Y (next i)).val-1‖≤ginibreRingScalarAngularConstant k*ginibreMatrixOperatorNorm (Ξ i) := by
  let t := ginibreMatrixOperatorNorm (Ξ i)
  have ht : 0≤t := by unfold t; rw [ginibreMatrixOperatorNorm_eq]; positivity
  have h := ginibreRingRelativeUnitary_adjacent_affine hk Y Ξ hΞ hY i ht hSmall le_rfl
  dsimp only at h
  rw [← l2_norm_ginibreRingRelativeUnitary_sub_one]
  refine (h.2.1.norm_deviation_le ht hSmall).trans ?_
  change 2*((k:ℝ)*(Real.exp 1+1))*t≤ginibreRingScalarAngularConstant k*t
  apply mul_le_mul_of_nonneg_right _ ht
  unfold ginibreRingScalarAngularConstant
  linarith

theorem ginibreRingScalarLocalRadius_nonneg (g h S Ξ : J → M) {ρ : ℝ} (hρ : 0≤ρ) (i : J) :
    0≤ginibreRingScalarLocalRadius g h S Ξ ρ i := by
  unfold ginibreRingScalarLocalRadius ginibreRingScalarFrameSize
  simp only [ginibreMatrixOperatorNorm_eq]
  exact add_nonneg (by positivity) (mul_nonneg (ginibreRingScalarAngularConstant_nonneg k) (by positivity))

set_option maxHeartbeats 4400000 in
theorem ginibreRingScalarLocalRadius_controls (hk : 0<k) (hl : 3≤l+1)
    (a : ℂ) (ha : ‖a‖≤1) (z : F → ℂ) (hz : ∀ j, ‖z j‖≤1)
    {ρ : ℝ} (hρ : 0≤ρ) (hOff : ∀ j, ‖z j-a‖≤ρ)
    (g h S Ξ : J → M) (Y : J → U)
    (hΞ : ∀ i, (Ξ i).IsHermitian)
    (hY : ∀ i, Y (next i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i))
    (hSmall : ∀ i, ginibreRingScalarLocalRadius g h S Ξ ρ i≤1) (i : J) :
    let r := ginibreRingScalarLocalRadius g h S Ξ ρ i
    let R := S i-ginibreRingRadialShift z Y i
    ‖g i-1‖≤r ∧ ‖h i-1‖≤r ∧ ‖g (next i)-1‖≤r ∧ ‖h (next i)-1‖≤r ∧
      ‖R-((1-‖a‖^2:ℝ):ℂ) • (1:M)‖≤r ∧
      ginibreMatrixOperatorNorm (Ξ i)≤r ∧ ginibreMatrixOperatorNorm (Ξ (prev i))≤r := by
  intro r R
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  let t (j : J) := ginibreMatrixOperatorNorm (Ξ j)
  let A := ginibreRingScalarAngularConstant k
  let C := 2*((k:ℝ)*(Real.exp 1+1))
  have ht (j : J) : 0≤t j := by unfold t; rw [ginibreMatrixOperatorNorm_eq]; positivity
  have hC : 0≤C := by unfold C; positivity
  have hA : 2≤A := by unfold A ginibreRingScalarAngularConstant; linarith only [hC]
  have hAC : C≤A := by unfold A C ginibreRingScalarAngularConstant; linarith
  have hSum (j : J) : A*(t j+t (prev j)+ρ)≤ginibreRingScalarLocalRadius g h S Ξ ρ j := by
    exact le_add_of_nonneg_left (by unfold ginibreRingScalarFrameSize; positivity)
  have hBound (j : J) : t j≤ginibreRingScalarLocalRadius g h S Ξ ρ j ∧
      t (prev j)≤ginibreRingScalarLocalRadius g h S Ξ ρ j := by
    have h := (mul_le_mul_of_nonneg_right (show 1≤A by linarith only [hA])
      (add_nonneg (add_nonneg (ht j) (ht (prev j))) hρ)).trans (hSum j)
    rw [one_mul] at h
    constructor <;> linarith only [h,ht j,ht (prev j),hρ]
  have hInc (j : J) : ‖((Y j)⁻¹*Y (next j)).val-1‖≤C*t j := by
    have h₁ := (hBound j).1.trans (hSmall j)
    have h := ginibreRingRelativeUnitary_adjacent_affine hk Y Ξ hΞ hY j (ht j) h₁ le_rfl
    dsimp only at h
    rw [← l2_norm_ginibreRingRelativeUnitary_sub_one]
    exact h.2.1.norm_deviation_le (ht j) h₁
  have hBack : ‖((Y (prev i))⁻¹*Y i).val-1‖≤C*t (prev i) := by
    have h := hInc (prev i)
    rwa [Equiv.apply_symm_apply] at h
  have hForward : ‖((Y (next i))⁻¹*Y i).val-1‖≤C*t i := by
    rw [l2_norm_ginibreUnitaryRelative_sub_one_symm]
    exact hInc i
  have hNear : C*t (prev i)+C*t i≤1 := by
    refine le_trans ?_ ((hSum i).trans (hSmall i))
    rw [← mul_add,add_comm (t (prev i)) (t i)]
    exact mul_le_mul hAC (le_add_of_nonneg_right hρ) (add_nonneg (ht _) (ht _)) (by linarith only [hA])
  obtain ⟨hInv,hDev⟩ := ginibreRadialAngular_inverse_and_norm_le hl Y i
    (mul_nonneg hC (ht _)) (mul_nonneg hC (ht _)) hNear hBack hForward
  have hShift := norm_ginibreRadialShift_sub_scalar_le_l2 z a Y i hInv hρ hz ha hOff hDev
  have hRadEq : R-((1-‖a‖^2:ℝ):ℂ) • (1:M)=
    (S i-1)-(ginibreRingRadialShift z Y i-‖a‖^2 • 1) := by
    unfold R
    push_cast
    rw [sub_smul,one_smul]
    ext a b
    simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_pow]
    ring
  have hRad : ‖R-((1-‖a‖^2:ℝ):ℂ) • (1:M)‖≤r := by
    rw [hRadEq]
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl hShift).trans ?_)
    have h' : (2/3:ℝ)*(C*t (prev i)+C*t i)+2*ρ≤A*(t i+t (prev i)+ρ) := by
      nlinarith only [mul_nonneg hC (ht i),mul_nonneg hC (ht (prev i)),
        mul_nonneg (sub_nonneg.mpr hAC) (ht i),mul_nonneg (sub_nonneg.mpr hAC) (ht (prev i)),
        mul_nonneg (sub_nonneg.mpr hA) hρ]
    refine (add_le_add le_rfl h').trans ?_
    unfold r ginibreRingScalarLocalRadius ginibreRingScalarFrameSize
    exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl
  have hRest : ‖g i-1‖+‖h i-1‖+‖g (next i)-1‖+‖h (next i)-1‖≤r := by
    unfold r ginibreRingScalarLocalRadius ginibreRingScalarFrameSize
    have hA₀ := ginibreRingScalarAngularConstant_nonneg k
    nlinarith only [norm_nonneg (S i-1),mul_nonneg hA₀ (add_nonneg (add_nonneg (ht i) (ht (prev i))) hρ)]
  refine ⟨?_,?_,?_,?_,hRad,(hBound i).1,(hBound i).2⟩ <;>
    linarith only [hRest,norm_nonneg (g i-1),norm_nonneg (h i-1),norm_nonneg (g (next i)-1),norm_nonneg (h (next i)-1)]

end NHBandPoisson
