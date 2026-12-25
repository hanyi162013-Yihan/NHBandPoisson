module

public import NHBandPoisson.GinibreSchurFrameGaugeBounds

/-! The scalar-source error is controlled by the fourth powers of the
local frame increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "C" => (16*(Fintype.card I:ℝ))

omit [Nonempty I] in
private theorem ginibreSchurFrame_card_mul_norm_sq_le {A : M} {b : ℝ} (h : ‖A‖ ≤ b) :
    ginibreComplexFrobeniusSq A ≤ ((Fintype.card I:ℝ)*b)^2 := by
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _j : I, ∑ _i : I, b^2 := Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((norm_entry_le_ginibreL2OperatorNorm A i j).trans h) _
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

private theorem sum_ginibreSchurFrameGaugeLocal_fourth_le (e : Equiv.Perm J) (ε : J → ℝ) :
    (∑ i, (ε (e.symm i)+ε i+ε (e i))^4) ≤ 81*∑ i, (ε i)^4 := by
  have hPower (a b c : ℝ) : (a+b+c)^4 ≤ 27*(a^4+b^4+c^4) := by
    have h₁ : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
      nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
    have h₂ : (a^2+b^2+c^2)^2 ≤ 3*(a^4+b^4+c^4) := by
      nlinarith only [sq_nonneg (a^2-b^2),sq_nonneg (a^2-c^2),sq_nonneg (b^2-c^2)]
    calc
      _ = ((a+b+c)^2)^2 := by ring
      _ ≤ (3*(a^2+b^2+c^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
      _ = 9*(a^2+b^2+c^2)^2 := by ring
      _ ≤ _ := by linarith only [h₂]
  calc
    _ ≤ ∑ i, 27*((ε (e.symm i))^4+(ε i)^4+(ε (e i))^4) :=
      Finset.sum_le_sum fun i _ ↦ hPower _ _ _
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        show (∑ i, (ε (e.symm i))^4)=(∑ i, (ε i)^4) from Equiv.sum_comp e.symm (fun j ↦ (ε j)^4),
        show (∑ i, (ε (e i))^4)=(∑ i, (ε i)^4) from Equiv.sum_comp e (fun j ↦ (ε j)^4)]
      ring

theorem norm_ginibreSchurFramePairing_scalar_error_le_of_small_increments
    (e : Equiv.Perm J) (H : J → Mˣ) (ε : J → ℝ) (T : M)
    (hε : ∀ i, 0 ≤ ε i) (hSmall : ∀ i, ε i ≤ 1/20)
    (hForward : ∀ i, ‖(g e H i:M)-1‖ ≤ ε i)
    (hBackward : ∀ i, ‖((g e H i)⁻¹ : Mˣ).val-1‖ ≤ ε i) :
    let F := G ∘ H
    let A := S e F
    ‖ginibreSchurFramePairing F A T 1-(Fintype.card J:ℂ)*star T.trace‖ ≤
      (3*C^2)*Real.sqrt (ginibreSchurFrameCost F A T/(1/2)) * Real.sqrt (∑ i, (ε i)^4) := by
  intro F A
  let ν (i : J) := ε (e.symm i)+ε i+ε (e i)
  have hν (i : J) : 0 ≤ ν i := add_nonneg (add_nonneg (hε _) (hε _)) (hε _)
  have hC : 0 ≤ C := by positivity
  have hC' : 3 ≤ C := by
    have h := Fintype.card_pos (α := I)
    exact_mod_cast (show 3 ≤ 16*Fintype.card I by omega)
  have hF (i : J) : (F i).PosDef := frameMassGram_posDef (H i)
  have hS (i : J) : (A i).PosDef := frameMassThreePointAverage_posDef _ _ hF i
  have hMean (i : J) : A i=(1/3:ℂ) • (F i+F (e i)+F (e.symm i)) := by
    change (1/3:ℂ) • (F (e.symm i)+F i+F (e i)) = _
    congr 1
    abel
  have hGauge (i : J) := ginibreSchurFrameGauge_bounds e H ε hε hSmall hForward hBackward i
  simp only at hGauge
  have hP (i : J) : ‖(H i:M)⁻¹*(F i-F (e i))*(H i:M)⁻¹ᴴ‖ ≤ C*ν i :=
    (hGauge i).2.1.trans (mul_le_mul_of_nonneg_right hC' (hν i))
  have hQ (i : J) :
      ginibreComplexFrobeniusSq ((H i:M)ᴴ*((A i)⁻¹-(A (e i))⁻¹)*(H i:M)) ≤ (C*ν i)^2 := by
    exact (ginibreSchurFrame_card_mul_norm_sq_le (hGauge i).2.2).trans_eq (by ring)
  have hPair := norm_ginibreSchurFramePairing_scalar_error_le_of_gauge F A (fun i ↦ (H i:M)) T e
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (H i).isUnit)
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hS i).isUnit) (fun _ ↦ rfl) hMean
    ν hν (a:=1/2) (by norm_num) hC (fun i ↦ by
      rw [show ((1/2:ℝ):ℂ)=(1/2:ℂ) by norm_num]
      exact (hGauge i).1) hP hQ
  have hRoot : Real.sqrt (∑ i, (ν i)^4) ≤ 9*Real.sqrt (∑ i, (ε i)^4) := by
    have h := Real.sqrt_le_sqrt (sum_ginibreSchurFrameGaugeLocal_fourth_le e ε)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤81),show Real.sqrt 81=9 by
      rw [show (81:ℝ)=9^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h
  exact hPair.trans ((mul_le_mul_of_nonneg_left hRoot (by positivity)).trans_eq (by ring))

theorem abs_ginibreSchurFrameCost_scalar_error_le_of_small_increments
    (e : Equiv.Perm J) (H : J → Mˣ) (ε : J → ℝ) (T : M) (a : ℂ)
    (hε : ∀ i, 0 ≤ ε i) (hSmall : ∀ i, ε i ≤ 1/20)
    (hForward : ∀ i, ‖(g e H i:M)-1‖ ≤ ε i)
    (hBackward : ∀ i, ‖((g e H i)⁻¹ : Mˣ).val-1‖ ≤ ε i) :
    let F := G ∘ H
    let A := S e F
    let X := ginibreSchurFrameCost F A T
    |ginibreSchurFrameCost F A (a • (1:M)+T)-
      (‖a‖^2*ginibreSchurFrameCost F A 1+2*((Fintype.card J:ℂ)*a*star T.trace).re+X)| ≤
      (6*‖a‖*C^2)*Real.sqrt (X/(1/2)) * Real.sqrt (∑ i, (ε i)^4) := by
  intro F A X
  have hF (i : J) : (F i).PosDef := frameMassGram_posDef (H i)
  have hS (i : J) : (A i).PosDef := frameMassThreePointAverage_posDef _ _ hF i
  let D := ginibreSchurFramePairing F A T 1-(Fintype.card J:ℂ)*star T.trace
  have hEq : ginibreSchurFrameCost F A (a • (1:M)+T)-
      (‖a‖^2*ginibreSchurFrameCost F A 1+2*((Fintype.card J:ℂ)*a*star T.trace).re+X) =
      2*(a*D).re := by
    rw [ginibreSchurFrameCost_add_scalar _ _ _ _ (fun i ↦ (hF i).isHermitian)
      (fun i ↦ (hS i).isHermitian)]
    have h : a*D = a*ginibreSchurFramePairing F A T 1-(Fintype.card J:ℂ)*a*star T.trace := by
      unfold D
      ring
    rw [h,Complex.sub_re]
    unfold X
    ring
  rw [hEq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ 2*‖a*D‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 2*‖a‖*‖D‖ := by rw [norm_mul,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (norm_ginibreSchurFramePairing_scalar_error_le_of_small_increments e H ε T hε hSmall hForward hBackward)
      (by positivity)).trans_eq (by ring)

end NHBandPoisson
