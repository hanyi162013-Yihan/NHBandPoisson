module

public import NHBandPoisson.GinibreSchurFrameMixedGauge
public import NHBandPoisson.SchurFlagFrameIncrements
public import NHBandPoisson.GinibreBandedInverse
public import Mathlib.Analysis.Matrix.Order

/-! Both covariance matrices adjacent to an edge can be expressed
in the frame at the left end of that edge. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "V" => frameMassIncrementAverage

private theorem frameMassGram_congruence (H K : Mˣ) :
    (H:M)*G K*(H:M)ᴴ = G (H*K) := by
  simp only [frameMassGram,Units.val_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem ginibreSchurFrameGauge_congruence_cancel (H : Mˣ) (A : M) :
    (H:M)⁻¹*((H:M)*A*(H:M)ᴴ)*(H:M)⁻¹ᴴ = A := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp H.isUnit
  have hR : (H:M)ᴴ*(H:M)⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ h,Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [hR,Matrix.mul_one,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.one_mul]

private theorem ginibreSchurFrameGauge_inverse_cancel (H : Mˣ) (A : M) :
    (H:M)ᴴ*((H:M)*A*(H:M)ᴴ)⁻¹*(H:M) = A⁻¹ := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp H.isUnit
  have hR : IsUnit (H:M)ᴴ.det := by rw [Matrix.det_conjTranspose]; exact h.star
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hR,Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,
    Matrix.mul_one]

def ginibreSchurFrameGaugeNext (e : Equiv.Perm J) (H : J → Mˣ) (i : J) : M :=
  (1/3:ℂ) • (1+G (g e H i)+G (g e H i*g e H (e i)))

theorem frameMassThreePointAverage_eq_ginibreSchurFrameGaugeNext
    (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    S e (G ∘ H) (e i) = (H i:M)*ginibreSchurFrameGaugeNext e H i*(H i:M)ᴴ := by
  unfold ginibreSchurFrameGaugeNext frameMassThreePointAverage
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_one,frameMassGram_congruence,frameMassGram_congruence,e.symm_apply_apply]
  have h₁ : H i*g e H i = H (e i) := by
    rw [frameMassIncrement,← mul_assoc,mul_inv_cancel,one_mul]
  have h₂ : H i*(g e H i*g e H (e i)) = H (e (e i)) := by
    rw [← mul_assoc,h₁,frameMassIncrement,← mul_assoc,mul_inv_cancel,one_mul]
  rw [h₁,h₂]
  rfl

theorem ginibreSchurFrameGauge_inverse_difference
    (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    (H i:M)ᴴ*((S e (G ∘ H) i)⁻¹-(S e (G ∘ H) (e i))⁻¹)*(H i:M) =
      (V e H i)⁻¹-(ginibreSchurFrameGaugeNext e H i)⁻¹ := by
  rw [frameMassThreePointAverage_eq_ginibreSchurFrameGaugeNext,
    frameMassThreePointAverage_eq_increment_congruence,Matrix.mul_sub,Matrix.sub_mul,
    ginibreSchurFrameGauge_inverse_cancel,ginibreSchurFrameGauge_inverse_cancel]

theorem ginibreSchurFrameGauge_inverse
    (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    (H i:M)ᴴ*(S e (G ∘ H) i)⁻¹*(H i:M) = (V e H i)⁻¹ := by
  rw [frameMassThreePointAverage_eq_increment_congruence,ginibreSchurFrameGauge_inverse_cancel]

theorem ginibreSchurFrameGauge_gram_difference
    (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    (H i:M)⁻¹*(G (H i)-G (H (e i)))*(H i:M)⁻¹ᴴ = 1-G (g e H i) := by
  have h₁ : G (H i) = (H i:M)*1*(H i:M)ᴴ := by simp [frameMassGram]
  have h₂ : (H i:M)*G (g e H i)*(H i:M)ᴴ = G (H (e i)) := by
    rw [frameMassGram_congruence,frameMassIncrement,← mul_assoc,mul_inv_cancel,one_mul]
  rw [h₁,← h₂,Matrix.mul_sub,Matrix.sub_mul,ginibreSchurFrameGauge_congruence_cancel,
    ginibreSchurFrameGauge_congruence_cancel]

theorem ginibreSchurFrameGaugeNext_posDef (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    (ginibreSchurFrameGaugeNext e H i).PosDef :=
  ((Matrix.PosDef.one.add (frameMassGram_posDef _)).add (frameMassGram_posDef _)).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

end NHBandPoisson
