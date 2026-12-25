module

public import NHBandPoisson.GinibreMicroscopicSource
public import NHBandPoisson.GinibreAngularLogExpansion

/-! The inverse angular factor has an explicit linear part and a quadratic remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibreRingRadialAngularFactor_eq_exponentialDeviation
    {l : ℕ} (hl : 3≤l+1) (Y : Fin (l+1) → U) (ξ : Fin (l+1) → M)
    (hξ : ∀ i, (ξ i).IsHermitian)
    (hY : ∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i))
    (i : Fin (l+1)) :
    ginibreRingRadialAngularFactor Y i =
      1+ginibreAngularExponentialDeviation (ξ ((finRotate (l+1)).symm i)) (ξ i) := by
  let p := (finRotate (l+1)).symm i
  let t := ginibreHermitianExponential (ξ i) (hξ i)
  have hp : Y i=Y p*ginibreHermitianExponential (ξ p) (hξ p) := by
    have h := hY p
    rwa [show finRotate (l+1) p=i from Equiv.apply_symm_apply _ _] at h
  have hPrev : (Y p)⁻¹*Y i=ginibreHermitianExponential (ξ p) (hξ p) := by
    rw [hp]
    group
  have hNext : (Y (finRotate (l+1) i))⁻¹*Y i=t⁻¹ := by
    rw [hY i]
    change ((Y i)*t)⁻¹*(Y i)=t⁻¹
    group
  have hi : (t⁻¹).val=t.val⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    change t.val*t.valᴴ=1
    exact Unitary.mul_star_self_of_mem t.property
  have ht : (t⁻¹).val=ginibreMatrixExponential ((-Complex.I) • ξ i) := by
    rw [hi]
    change (ginibreMatrixExponential (Complex.I • ξ i))⁻¹=_
    rw [ginibreMatrixExponential_nonsing_inv,neg_smul]
  have h := ginibreRingRadialAngularFactor_sub_one_eq hl Y i
  change ginibreRingRadialAngularFactor Y i-(1:M) =
    (1/3:ℂ) • ((((Y p)⁻¹*Y i).val-1)+(((Y (finRotate (l+1) i))⁻¹*Y i).val-1)) at h
  rw [hPrev,hNext,ht] at h
  change ginibreRingRadialAngularFactor Y i-(1:M)=ginibreAngularExponentialDeviation (ξ p) (ξ i) at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem exists_norm_ginibreAngularInverse_sub_linear_le (hk : 0<k) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ X Y : M, ∀ r : ℝ, 0≤r → r≤δ →
      ginibreMatrixOperatorNorm X≤r → ginibreMatrixOperatorNorm Y≤r →
      let Γ := (1:M)+ginibreAngularExponentialDeviation X Y
      IsUnit Γ.det ∧ ‖Γ⁻¹-1+ginibreAngularDevLinear X Y‖ ≤ C*r^2 ∧
        ‖Γ⁻¹-1‖≤C*r := by
  obtain ⟨s,hs,hInv⟩ := exists_ginibreInverse_near_one (k:=k) (show 0<(1:ℝ) from one_pos)
  let d := 3+Real.exp 1
  let δ := min 1 (s/d)
  let C := 2*(k:ℝ)^2*d^2+d+1
  have hd : 0<d := by dsimp [d]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨δ,C,lt_min zero_lt_one (div_pos hs hd),hC,fun X Y r hr hr' hx hy ↦ ?_⟩
  let Γ := (1:M)+ginibreAngularExponentialDeviation X Y
  let E := ginibreAngularExponentialDeviation X Y
  let A := ginibreAngularDevLinear X Y
  have hr₁ : r≤1 := hr'.trans (min_le_left _ _)
  obtain ⟨hA,hB,hC'⟩ := norm_ginibreAngularDeviation_coefficients_le hk X Y hr hx hy
  have hRem := norm_ginibreAngularExponentialDeviation_sub_cubic_le hk X Y hr hr₁ hx hy
  obtain ⟨hEOp,hEAOp,_⟩ := norm_ginibreAngularCubic_components_le E A _ _ hr hr₁
    (Real.exp_nonneg 1) hA hB hC' hRem
  have hE : ‖E‖≤d*r := (norm_le_ginibreMatrixOperatorNorm E).trans hEOp
  have hEA : ‖E-A‖≤d*r^2 := (norm_le_ginibreMatrixOperatorNorm (E-A)).trans hEAOp
  have hA' : ‖A‖≤r := (norm_le_ginibreMatrixOperatorNorm A).trans hA
  have hΓ : ‖Γ-(1:M)‖≤s := by
    rw [show Γ-(1:M)=E by dsimp [Γ,E]; abel]
    exact hE.trans (by rw [mul_comm]; exact (le_div_iff₀ hd).mp (hr'.trans (min_le_right _ _)))
  obtain ⟨hU,hi⟩ := hInv Γ hΓ
  have hOne : ‖(1:M)‖≤1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hG : ‖Γ⁻¹‖≤2 := by
    rw [show Γ⁻¹=Γ⁻¹-(1:M)+1 by abel]
    exact (norm_add_le _ _).trans ((add_le_add hi.le hOne).trans_eq (by norm_num))
  have hForm : Γ⁻¹-1+E=Γ⁻¹*E^2 := by
    have hPoly : Γ*(1-E)=1-E^2 := by dsimp only [Γ,E]; noncomm_ring
    have h := congrArg (fun Z : M ↦ Γ⁻¹*Z) hPoly
    change Γ⁻¹*(Γ*(1-E))=Γ⁻¹*(1-E^2) at h
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hU,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one] at h
    calc
      _ = Γ⁻¹-(1-E) := by abel
      _ = _ := by rw [h]; abel
  have hG2 : ‖Γ⁻¹*E^2‖≤2*(k:ℝ)^2*d^2*r^2 := by
    have hE2 : ‖E^2‖≤(k:ℝ)*(d*r)^2 := by
      calc
        _ ≤ (k:ℝ)*‖E‖*‖E‖ := by rw [pow_two]; exact norm_mul_matrix_entrywise_le _ _
        _ = (k:ℝ)*‖E‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE 2) (by positivity)
    calc
      _ ≤ (k:ℝ)*‖Γ⁻¹‖*‖E^2‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*2*((k:ℝ)*(d*r)^2) := by gcongr
      _ = _ := by ring
  let K := 2*(k:ℝ)^2*d^2+d
  have hErr : ‖Γ⁻¹-1+A‖≤K*r^2 := by
    rw [show Γ⁻¹-1+A=(Γ⁻¹-1+E)-(E-A) by abel,hForm]
    exact (norm_sub_le _ _).trans ((add_le_add hG2 hEA).trans_eq (by dsimp only [K]; ring))
  have hKC : K≤C := by change K≤K+1; linarith
  refine ⟨hU,hErr.trans (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)),?_⟩
  rw [show Γ⁻¹-(1:M)=(Γ⁻¹-1+A)-A by abel]
  have hSq : r^2≤r := by rw [pow_two]; exact mul_le_of_le_one_right hr hr₁
  calc
    _ ≤ ‖Γ⁻¹-1+A‖+‖A‖ := norm_sub_le _ _
    _ ≤ K*r^2+r := add_le_add hErr hA'
    _ ≤ K*r+r := add_le_add_left (mul_le_mul_of_nonneg_left hSq (by dsimp [K]; positivity)) _
    _ = _ := by dsimp only [K,C]; ring

end NHBandPoisson
