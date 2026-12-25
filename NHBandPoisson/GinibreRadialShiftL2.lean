module

public import NHBandPoisson.GinibreRadialAngularChart
public import NHBandPoisson.GinibreL2InversePerturbation

/-! Operator-norm control of the translated radial coordinate by the two
adjacent angles and the microscopic source offset. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ} [Nonempty (Fin k)]
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem norm_ginibreRadialShift_sub_scalar_le_l2 (z : F → ℂ) (a : ℂ) (Y : J → U)
    (i : J) (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det)
    {ρ η : ℝ} (hρ : 0≤ρ) (hz : ∀ j, ‖z j‖≤1) (ha : ‖a‖≤1) (hz' : ∀ j, ‖z j-a‖≤ρ)
    (hΓ' : ‖(ginibreRingRadialAngularFactor Y i)⁻¹-1‖≤η) :
    ‖ginibreRingRadialShift z Y i-‖a‖^2 • (1:M)‖≤η+2*ρ := by
  let Z := Matrix.diagonal z
  let A := a • (1:M)
  let T := (Y i).val
  let Γ := ginibreRingRadialAngularFactor Y i
  have hZ : ‖Z‖≤1 := by
    rw [show Z=Matrix.diagonal z from rfl,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
  have hA : ‖A‖≤1 := by rwa [norm_smul,norm_one,mul_one]
  have hT : ‖T‖=1 := CStarRing.norm_coe_unitary (Y i)
  have hDT : ‖Tᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose T).trans hT
  have hD : ‖Z-A‖≤ρ := by
    have he : Z-A=Matrix.diagonal (fun j ↦ z j-a) := by
      unfold Z A
      ext i j
      by_cases e : i=j
      · subst j; simp
      · simp [Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]
    rw [he,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hρ).mpr hz'
  have hDA : ‖Zᴴ-Aᴴ‖≤ρ := by
    rwa [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  have hZA : ‖Zᴴ‖≤1 := (Matrix.l2_opNorm_conjTranspose Z).trans_le hZ
  have hFlat : A*T*Aᴴ*Tᴴ=‖a‖^2 • (1:M) := by
    unfold A
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,complexUnitary_mul_conjTranspose (Y i),
      smul_smul,mul_comm (star a),Complex.star_def,Complex.mul_conj]
    rw [Complex.sq_norm]
    ext j s
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  rw [ginibreRingRadialShift_eq_angularInverse z Y i hΓ,← hFlat]
  change ‖Z*(T*Γ⁻¹)*Zᴴ*Tᴴ-A*T*Aᴴ*Tᴴ‖≤_
  rw [show Z*(T*Γ⁻¹)*Zᴴ*Tᴴ-A*T*Aᴴ*Tᴴ=
    Z*T*(Γ⁻¹-1)*Zᴴ*Tᴴ+(Z-A)*T*Zᴴ*Tᴴ+A*T*(Zᴴ-Aᴴ)*Tᴴ by noncomm_ring]
  have h1 : ‖Z*T*(Γ⁻¹-1)*Zᴴ*Tᴴ‖≤η := by
    calc
      _ ≤ ‖Z‖*‖T‖*‖Γ⁻¹-1‖*‖Zᴴ‖*‖Tᴴ‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ _ := by
        rw [hT,hDT,mul_one,mul_one]
        exact (mul_le_mul
          ((mul_le_mul hZ hΓ' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) hZA
          (norm_nonneg _) ((norm_nonneg _).trans hΓ')).trans_eq (mul_one _)
  have h2 : ‖(Z-A)*T*Zᴴ*Tᴴ‖≤ρ := by
    calc
      _ ≤ ‖Z-A‖*‖T‖*‖Zᴴ‖*‖Tᴴ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ _ := by rw [hT,hDT,mul_one,mul_one]; exact (mul_le_mul hD hZA (norm_nonneg _) hρ).trans_eq (mul_one _)
  have h3 : ‖A*T*(Zᴴ-Aᴴ)*Tᴴ‖≤ρ := by
    calc
      _ ≤ ‖A‖*‖T‖*‖Zᴴ-Aᴴ‖*‖Tᴴ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ _ := by rw [hT,hDT,mul_one,mul_one]; exact (mul_le_mul hA hDA (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

theorem ginibreRadialAngular_inverse_and_norm_le (hl : 3≤l+1) (Y : J → U) (i : J)
    {a b : ℝ} (_ha : 0≤a) (_hb : 0≤b) (hSmall : a+b≤1)
    (hp : ‖((Y ((finRotate (l+1)).symm i))⁻¹*Y i).val-1‖≤a)
    (hn : ‖((Y (finRotate (l+1) i))⁻¹*Y i).val-1‖≤b) :
    let Γ := ginibreRingRadialAngularFactor Y i
    IsUnit Γ.det ∧ ‖Γ⁻¹-1‖≤(2/3)*(a+b) := by
  intro Γ
  have h0 : ‖Γ-1‖≤(1/3)*(a+b) := by
    rw [ginibreRingRadialAngularFactor_sub_one_eq hl Y i,norm_smul]
    have he : ‖(1/3:ℂ)‖=(1/3:ℝ) := by norm_num [norm_div]
    rw [he]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hp hn)) (by norm_num)
  have hSmall' : ‖(1:M)⁻¹‖*‖Γ-1‖≤1/2 := by
    rw [inv_one,norm_one,one_mul]
    linarith only [h0,hSmall]
  obtain ⟨hD,hInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le (1:M) Γ (by simp)
    (show (1/2:ℝ)<1 by norm_num) hSmall'
  have hInv' : ‖Γ⁻¹‖≤2 := by norm_num at hInv; exact hInv
  refine ⟨hD,?_⟩
  rw [show Γ⁻¹-1=Γ⁻¹*(1-Γ) by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul _ hD]]
  calc
    _ ≤ ‖Γ⁻¹‖*‖1-Γ‖ := norm_mul_le _ _
    _ ≤ 2*((1/3)*(a+b)) := mul_le_mul hInv' (by rwa [norm_sub_rev]) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end NHBandPoisson
