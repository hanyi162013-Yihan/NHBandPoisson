module

public import NHBandPoisson.GinibreRadialShiftL2
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The first-order contribution of traceless spectral marks to the
radial diagonal trace vanishes at the flat angular matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

private theorem norm_crossoverRadialQuad_le (D C A : M) (u : U) :
    ‖D*u.val*C*Aᴴ*u.valᴴ‖≤‖D‖*‖C‖*‖A‖ := by
  have hU : ‖u.val‖=1 := CStarRing.norm_coe_unitary u
  have hUi : ‖u.valᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose _).trans hU
  have h : ‖D*u.val*C*Aᴴ*u.valᴴ‖≤(((‖D‖*‖u.val‖)*‖C‖)*‖Aᴴ‖)*‖u.valᴴ‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
  simpa only [hU,hUi,Matrix.l2_opNorm_conjTranspose,mul_one] using h

private theorem norm_trace_crossoverRadialQuad_le (D C A : M) (u : U) :
    ‖(D*u.val*C*Aᴴ*u.valᴴ).trace‖≤(k+1:ℝ)*‖D‖*‖C‖*‖A‖ := by
  let T := D*u.val*C*Aᴴ*u.valᴴ
  have h : ‖T.trace‖≤(k+1:ℝ)*‖T‖ := by
    apply (norm_sum_le _ _).trans
    calc
      (∑ i : F, ‖T i i‖) ≤ ∑ _i : F, ‖T‖ := Finset.sum_le_sum fun i _ ↦ by
        let v : EuclideanSpace ℂ F := PiLp.single 2 i 1
        have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
        have hb := (PiLp.norm_apply_le ((EuclideanSpace.equiv F ℂ).symm (T *ᵥ ⇑v)) i).trans
          (T.l2_opNorm_mulVec v)
        rw [hv,mul_one] at hb
        simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using hb
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (k+1:ℝ)*(‖D‖*‖C‖*‖A‖) :=
      h.trans (mul_le_mul_of_nonneg_left (norm_crossoverRadialQuad_le D C A u) (by positivity))
    _ = _ := by ring

theorem norm_ginibreRing_shiftedRadial_sub_markless_le (a : ℂ) (z : F→ℂ)
    (y : J→U) (i : J) (hΓ : IsUnit (ginibreRingRadialAngularFactor y i).det)
    (ha : ‖a‖≤1) (hz : ∀ j,‖z j‖≤1) {ρ : ℝ} (hρ : 0≤ρ) (hd : ∀ j,‖z j-a‖≤ρ) :
    ‖ginibreRingRadialShift z y i-ginibreRingRadialShift (fun _ ↦ a) y i‖≤
      2*ρ*‖(ginibreRingRadialAngularFactor y i)⁻¹‖ := by
  let Z := Matrix.diagonal z
  let A := Matrix.diagonal (fun _ : F ↦ a)
  let T := (y i).val
  let C := (ginibreRingRadialAngularFactor y i)⁻¹
  have hDiff : Z-A=Matrix.diagonal (fun j ↦ z j-a) := by
    ext j p
    by_cases h : j=p <;> simp [h,Z,A]
  have hD : ‖Z-A‖≤ρ := by
    rw [hDiff,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hρ).mpr hd
  have hZ : ‖Z‖≤1 := by
    unfold Z
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
  have hA : ‖A‖≤1 := by
    unfold A
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ ↦ ha)
  rw [ginibreRingRadialShift_eq_angularInverse z y i hΓ,
    ginibreRingRadialShift_eq_angularInverse (fun _ ↦ a) y i hΓ]
  change ‖Z*(T*C)*Zᴴ*Tᴴ-A*(T*C)*Aᴴ*Tᴴ‖≤_
  have hSplit : Z*(T*C)*Zᴴ*Tᴴ-A*(T*C)*Aᴴ*Tᴴ=
      (Z-A)*T*C*Zᴴ*Tᴴ+A*T*C*(Z-A)ᴴ*Tᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  have h₁ := norm_crossoverRadialQuad_le (Z-A) C Z (y i)
  have h₂ := norm_crossoverRadialQuad_le A C (Z-A) (y i)
  change ‖(Z-A)*T*C*Zᴴ*Tᴴ‖≤_ at h₁
  change ‖A*T*C*(Z-A)ᴴ*Tᴴ‖≤_ at h₂
  calc
    _ ≤ ‖Z-A‖*‖C‖*‖Z‖+‖A‖*‖C‖*‖Z-A‖ := add_le_add h₁ h₂
    _ ≤ ρ*‖C‖*1+1*‖C‖*ρ := by gcongr
    _ = _ := by unfold C; ring

set_option maxHeartbeats 4200000 in
theorem norm_trace_ginibreRing_shiftedRadial_sub_markless_le (a : ℂ) (d : F→ℂ)
    (hd : (Matrix.diagonal d).trace=0) (σ : ℝ) (y : J→U) (i : J)
    (hΓ : IsUnit (ginibreRingRadialAngularFactor y i).det) :
    let Γ := (ginibreRingRadialAngularFactor y i)⁻¹
    let z j := a+(σ:ℂ)*d j
    let B := ‖(Matrix.diagonal d)‖
    ‖(ginibreRingRadialShift z y i-ginibreRingRadialShift (fun _ ↦ a) y i).trace‖≤
      (k+1:ℝ)*(2 * |σ| * ‖a‖*B*‖Γ-1‖+σ^2*B^2*‖Γ‖) := by
  intro Γ z B
  let D := Matrix.diagonal d
  let A := a • (1:M)
  let T := (y i).val
  let M₁ (C : M) := D*T*C*Aᴴ*Tᴴ
  let M₂ (C : M) := A*T*C*Dᴴ*Tᴴ
  let M₃ (C : M) := D*T*C*Dᴴ*Tᴴ
  have hA : Matrix.diagonal (fun _ : F ↦ a)=A := by
    ext j s
    by_cases h : j=s <;> simp [h,A,Matrix.diagonal_apply,Matrix.one_apply]
  have hZ : Matrix.diagonal z=A+(σ:ℂ) • D := by
    ext j s
    by_cases h : j=s
    · subst s
      simp [z,A,D,Matrix.smul_apply,smul_eq_mul]
    · simp [h,A,D,Matrix.diagonal_apply_ne,Matrix.one_apply_ne,Matrix.smul_apply]
  have hZadj : (Matrix.diagonal z)ᴴ=Aᴴ+(σ:ℂ) • Dᴴ := by
    simp only [hZ,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,show star (σ:ℂ)=(σ:ℂ) from Complex.conj_ofReal _]
  have hU₁ : T*Tᴴ=1 := complexUnitary_mul_conjTranspose (y i)
  have hU₂ : Tᴴ*T=1 := complexUnitary_conjTranspose_mul (y i)
  have hTrace₁ : (M₁ 1).trace=0 := by
    simp only [M₁,A,Matrix.mul_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.trace_smul]
    rw [Matrix.mul_assoc D T Tᴴ,hU₁,Matrix.mul_one,show D.trace=0 from hd,smul_zero]
  have hTrace₂ : (M₂ 1).trace=0 := by
    simp only [M₂,A,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,Matrix.trace_smul]
    rw [Matrix.trace_mul_cycle T,hU₂,Matrix.one_mul,Matrix.trace_conjTranspose,show D.trace=0 from hd,star_zero,smul_zero]
  have hTrace (C : M) :
      ((σ:ℂ) • M₁ C+(σ:ℂ) • M₂ C+((σ:ℂ)^2) • M₃ C).trace=
        ((σ:ℂ) • M₁ (C-1)+(σ:ℂ) • M₂ (C-1)+((σ:ℂ)^2) • M₃ C).trace := by
    have h₁ : M₁ (C-1)=M₁ C-M₁ 1 := by simp only [M₁,Matrix.mul_sub,Matrix.sub_mul]
    have h₂ : M₂ (C-1)=M₂ C-M₂ 1 := by simp only [M₂,Matrix.mul_sub,Matrix.sub_mul]
    simp only [h₁,h₂,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,hTrace₁,hTrace₂,sub_zero]
  have hRad : ginibreRingRadialShift z y i-ginibreRingRadialShift (fun _ ↦ a) y i=
      (σ:ℂ) • M₁ Γ+(σ:ℂ) • M₂ Γ+(σ:ℂ)^2 • M₃ Γ := by
    rw [ginibreRingRadialShift_eq_angularInverse z y i hΓ,
      ginibreRingRadialShift_eq_angularInverse (fun _ ↦ a) y i hΓ,hA,hZadj,hZ]
    dsimp only [M₁,M₂,M₃,Γ,T]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_two]
    simp only [Matrix.mul_assoc,smul_add,smul_smul]
    abel
  rw [hRad,hTrace,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
  have b₁ := norm_trace_crossoverRadialQuad_le D (Γ-1) A (y i)
  have b₂ := norm_trace_crossoverRadialQuad_le A (Γ-1) D (y i)
  have b₃ := norm_trace_crossoverRadialQuad_le D Γ D (y i)
  have hNorm : ‖A‖=‖a‖ := by rw [show A=a • (1:M) from rfl,norm_smul,norm_one,mul_one]
  rw [hNorm] at b₁ b₂
  change ‖(σ:ℂ) • (M₁ (Γ-1)).trace+(σ:ℂ) • (M₂ (Γ-1)).trace+
    (σ:ℂ)^2 • (M₃ Γ).trace‖≤_
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left b₂ (abs_nonneg _))) (mul_le_mul_of_nonneg_left b₃ (sq_nonneg _))).trans_eq ?_
  unfold B D
  ring

end NHBandPoisson
