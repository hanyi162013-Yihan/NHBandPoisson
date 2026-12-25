module

public import NHBandPoisson.GinibreOrdinarySiteBound
public import NHBandPoisson.SchurFlagDeterminantBounds

/-! The angular penalty survives large ordinary determinant powers on the radial chart. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem mul_le_one_sub_exp_neg_of_le {x b : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) :
    Real.exp (-b)*x ≤ 1-Real.exp (-x) := by
  calc
    _ ≤ Real.exp (-x)*x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hb)) hx
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
      rw [mul_add,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
      linarith only [h]

theorem pow_le_aligned_mul_exp_of_loss {f a d g b ρ : ℝ} (n : ℕ)
    (hf : 0 ≤ f) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hb : g ≤ b)
    (hd : ρ*a ≤ d) (h : f ≤ a-(1-Real.exp (-g/18))*d) :
    f^n ≤ a^n*Real.exp (-(ρ*Real.exp (-b/18)/18)*(n:ℝ)*g) := by
  let c := ρ*Real.exp (-b/18)/18
  have hLoss := mul_le_one_sub_exp_neg_of_le (x:=g/18) (b:=b/18)
    (by positivity) (by linarith)
  have hLoss' : Real.exp (-b/18)*(g/18) ≤ 1-Real.exp (-g/18) := by
    simpa only [neg_div] using hLoss
  have hnn : 0 ≤ 1-Real.exp (-g/18) := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hPenalty : c*g*a ≤ (1-Real.exp (-g/18))*d := by
    calc
      _ = (Real.exp (-b/18)*(g/18))*(ρ*a) := by unfold c; ring
      _ ≤ (1-Real.exp (-g/18))*(ρ*a) := mul_le_mul_of_nonneg_right hLoss' (mul_nonneg hρ ha)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hnn
  have hBound : f ≤ a*Real.exp (-c*g) := by
    calc
      _ ≤ a-(1-Real.exp (-g/18))*d := h
      _ ≤ a-c*g*a := sub_le_sub_left hPenalty _
      _ = a*(1+(-c*g)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (-c*g)) ha
  have hpow := pow_le_pow_left₀ hf hBound n
  rw [mul_pow,← Real.exp_nat_mul] at hpow
  change _ ≤ a^n*Real.exp (-c*(n:ℝ)*g)
  convert hpow using 3
  ring

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)

private theorem ginibreHilbertSchmidtSq_unitary_sub_one_le (U : ComplexUnitary F) :
    ginibreHilbertSchmidtSq (U.val-1) ≤ 4*(k:ℝ)^2 := by
  unfold ginibreHilbertSchmidtSq
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  unfold directionLengthSq
  calc
    _ ≤ ∑ _i : F, ∑ _j : F, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h₁ : ‖(1:M) i j‖ ≤ 1 := by by_cases h : i=j <;> simp [Matrix.one_apply,h]
      have h₂ : ‖(U.val-1) i j‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith only [norm_complexUnitary_entry_le_one U i j,h₁])
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem ginibreRingAngularGap_range (Y : J → ComplexUnitary F) (i : J) :
    0 ≤ ginibreRingAngularGap Y i ∧ ginibreRingAngularGap Y i ≤ 8*(k:ℝ)^2 := by
  have hnn (A : M) : 0 ≤ ginibreHilbertSchmidtSq A :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  unfold ginibreRingAngularGap
  exact ⟨add_nonneg (hnn _) (hnn _),by
    have h₁ := ginibreHilbertSchmidtSq_unitary_sub_one_le ((Y ((finRotate (l+1)).symm i))⁻¹*Y i)
    have h₂ := ginibreHilbertSchmidtSq_unitary_sub_one_le ((Y (finRotate (l+1) i))⁻¹*Y i)
    linarith only [h₁,h₂]⟩

theorem ginibreRingOrdinary_pow_le_aligned_mul_exp_of_det_ratio (hL : 3 ≤ l+1)
    (n : ℕ) (z : F → ℂ) (X : J → M) (Y : J → ComplexUnitary F) (i : J) (hX : (X i).PosSemidef)
    {e ρ : ℝ} (he : 0 ≤ e) (hz : ∀ a, ‖z a‖ ≤ e) (hρ : 0 ≤ ρ)
    (hr : ρ*(X i+((e^2:ℝ):ℂ) • (1:M)).det.re ≤ (X i).det.re) :
    ‖(ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
      (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det‖^n ≤
      (X i+((e^2:ℝ):ℂ) • (1:M)).det.re^n *
        Real.exp (-(ρ*Real.exp (-(8*(k:ℝ)^2)/18)/18)*(n:ℝ)*ginibreRingAngularGap Y i) := by
  have hPSD : (X i+((e^2:ℝ):ℂ) • (1:M)).PosSemidef :=
    hX.add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩))
  exact pow_le_aligned_mul_exp_of_loss n (norm_nonneg _)
    (Complex.nonneg_iff.mp hPSD.det_nonneg).1 hρ
    (ginibreRingAngularGap_range Y i).1 (ginibreRingAngularGap_range Y i).2 hr
    (norm_det_ginibreRingOrdinary_redistributed_le hL z X Y i hX he hz)

private theorem det_re_radial_shift_eq_prod (R : M) (hR : R.IsHermitian) (q : ℝ) :
    (R+(q:ℂ) • (1:M)).det.re = ∏ i, (hR.eigenvalues i+q) := by
  let U : ComplexUnitary F := hR.eigenvectorUnitary
  let X := Unitary.conjStarAlgAut ℂ M U
  let D := Matrix.diagonal (fun i ↦ (hR.eigenvalues i:ℂ))
  let E := Matrix.diagonal (fun i ↦ ((hR.eigenvalues i+q:ℝ):ℂ))
  have hE : E=D+(q:ℂ) • (1:M) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [E,D]
    · simp [E,D,h]
  have hR' : R=X D := hR.spectral_theorem
  have hDet (A : M) : (X A).det=A.det := by
    change (U.val*A*U.valᴴ).det = _
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,
      complexUnitary_mul_conjTranspose U,Matrix.det_one,one_mul]
  conv_lhs => rw [hR']
  rw [← map_one X,← map_smul X,← map_add X,← hE,hDet]
  unfold E
  rw [Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

private theorem radial_eigenvalues_lower_of_cone (R : M) (hR : R.IsHermitian) (δ : ℝ)
    (h : (R-(δ:ℂ) • (1:M)).PosSemidef) (i : F) : δ ≤ hR.eigenvalues i := by
  let U : ComplexUnitary F := hR.eigenvectorUnitary
  let D := Matrix.diagonal (fun i ↦ (hR.eigenvalues i:ℂ))
  have hR' : R=U.val*D*U.valᴴ := hR.spectral_theorem
  have hRD : U.valᴴ*R*U.val=D := by
    rw [hR',← Matrix.mul_assoc U.valᴴ (U.val*D) U.valᴴ,← Matrix.mul_assoc U.valᴴ U.val D,
      complexUnitary_conjTranspose_mul U,Matrix.one_mul,Matrix.mul_assoc D U.valᴴ U.val,
      complexUnitary_conjTranspose_mul U,Matrix.mul_one]
  have hG := h.conjTranspose_mul_mul_same U.val
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    complexUnitary_conjTranspose_mul U,hRD] at hG
  have hd := (Complex.nonneg_iff.mp (hG.diag_nonneg (i := i))).1
  simp only [D,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    Matrix.diagonal_apply_eq,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at hd
  exact hd

theorem det_re_radial_shift_ratio_lower (R : M) (hR : R.IsHermitian) {δ q qMax : ℝ}
    (hδ : 0 < δ) (hq : 0 ≤ q) (hqMax : q ≤ qMax) (hRδ : (R-(δ:ℂ) • (1:M)).PosSemidef) :
    (δ/(δ+qMax))^k*(R+(q:ℂ) • (1:M)).det.re ≤ R.det.re := by
  have hDen : 0 < δ+qMax := add_pos_of_pos_of_nonneg hδ (hq.trans hqMax)
  have hDiag (i : F) : δ ≤ hR.eigenvalues i := radial_eigenvalues_lower_of_cone R hR δ hRδ i
  have hPoint (i : F) : (δ/(δ+qMax))*(hR.eigenvalues i+q) ≤ hR.eigenvalues i := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).mpr
    have h := mul_le_mul_of_nonneg_right (hDiag i) hq
    have h' := mul_le_mul_of_nonneg_left hqMax (hδ.le.trans (hDiag i))
    nlinarith only [h,h']
  have h := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ ↦ mul_nonneg (div_nonneg hδ.le hDen.le)
      (add_nonneg (hδ.le.trans (hDiag i)) hq)) (fun i _ ↦ hPoint i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← det_re_radial_shift_eq_prod R hR q] at h
  have h0 : R.det.re = ∏ i, hR.eigenvalues i := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using det_re_radial_shift_eq_prod R hR 0
  rwa [h0]

/-- Inside a fixed positive radial cone the ordinary powers have a uniform angular penalty. -/
theorem ginibreRingOrdinary_pow_le_aligned_mul_exp_on_cone (hL : 3 ≤ l+1)
    (n : ℕ) (z : F → ℂ) (X : J → M) (Y : J → ComplexUnitary F) (i : J)
    (hX : (X i).PosSemidef)
    {e δ qMax : ℝ} (he : 0 ≤ e) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hRadial : (X i-(δ:ℂ) • (1:M)).PosSemidef) :
    ‖(ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ ginibreRingOrdinaryWeight j i) i
      (fun j ↦ X j*(Y j).val) (fun j ↦ (Y j).valᴴ)).det‖^n ≤
      (X i+((e^2:ℝ):ℂ) • (1:M)).det.re^n *
        Real.exp (-((δ/(δ+qMax))^k*Real.exp (-(8*(k:ℝ)^2)/18)/18)*(n:ℝ)*
          ginibreRingAngularGap Y i) := by
  apply ginibreRingOrdinary_pow_le_aligned_mul_exp_of_det_ratio hL n z X Y i hX he hz
  · exact pow_nonneg (div_nonneg hδ.le (by linarith [sq_nonneg e])) _
  · exact det_re_radial_shift_ratio_lower (X i) hX.isHermitian hδ (sq_nonneg e) heq hRadial

end NHBandPoisson
