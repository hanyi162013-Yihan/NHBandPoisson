module

public import NHBandPoisson.SchurFlagFrameAction

/-! Exact change from site masses to relative frame increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

section Increments

variable {I J : Type*} [Fintype J] [DecidableEq J]

def frameMassGram (H : (Matrix J J ℂ)ˣ) : Matrix J J ℂ :=
  (H : Matrix J J ℂ) * (H : Matrix J J ℂ)ᴴ

theorem frameMassGram_posDef (H : (Matrix J J ℂ)ˣ) : (frameMassGram H).PosDef := by
  unfold frameMassGram
  have h : Function.Injective ((H : Matrix J J ℂ)ᴴ).mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp H.isUnit).star
  have hp := Matrix.PosDef.one.conjTranspose_mul_mul_same h
  simpa only [Matrix.conjTranspose_conjTranspose,Matrix.mul_one] using hp

def frameMassIncrement (e : Equiv.Perm I) (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    (Matrix J J ℂ)ˣ :=
  (H i)⁻¹ * H (e i)

def frameMassIncrementAverage (e : Equiv.Perm I) (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    Matrix J J ℂ :=
  (1/3 : ℂ) • (frameMassGram (frameMassIncrement e H (e.symm i))⁻¹ + 1 +
    frameMassGram (frameMassIncrement e H i))

theorem frameMassIncrementAverage_posDef (e : Equiv.Perm I) (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    (frameMassIncrementAverage e H i).PosDef :=
  (((frameMassGram_posDef _).add Matrix.PosDef.one).add (frameMassGram_posDef _)).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

private theorem mul_gram_mul_conjTranspose (M N : (Matrix J J ℂ)ˣ) :
    (M : Matrix J J ℂ) * frameMassGram N * (M : Matrix J J ℂ)ᴴ =
      frameMassGram (M*N) := by
  simp only [frameMassGram,Units.val_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem congruence_frameMassIncrement_next (e : Equiv.Perm I)
    (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    (H i : Matrix J J ℂ) * frameMassGram (frameMassIncrement e H i) *
      (H i : Matrix J J ℂ)ᴴ = frameMassGram (H (e i)) := by
  rw [mul_gram_mul_conjTranspose,frameMassIncrement,← mul_assoc,mul_inv_cancel,one_mul]

private theorem congruence_frameMassIncrement_prev (e : Equiv.Perm I)
    (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    (H i : Matrix J J ℂ) * frameMassGram (frameMassIncrement e H (e.symm i))⁻¹ *
      (H i : Matrix J J ℂ)ᴴ = frameMassGram (H (e.symm i)) := by
  rw [mul_gram_mul_conjTranspose,frameMassIncrement,e.apply_symm_apply,_root_.mul_inv_rev,
    ← mul_assoc,mul_inv_cancel,one_mul,inv_inv]

theorem frameMassThreePointAverage_eq_increment_congruence (e : Equiv.Perm I)
    (H : I → (Matrix J J ℂ)ˣ) (i : I) :
    frameMassThreePointAverage e (frameMassGram ∘ H) i =
      (H i : Matrix J J ℂ) * frameMassIncrementAverage e H i * (H i : Matrix J J ℂ)ᴴ := by
  unfold frameMassThreePointAverage frameMassIncrementAverage
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.add_mul,Matrix.add_mul,Matrix.mul_one,
    congruence_frameMassIncrement_prev,congruence_frameMassIncrement_next]
  rfl

private theorem log_det_congruence_sub_gram (H : (Matrix J J ℂ)ˣ)
    (A : Matrix J J ℂ) (hA : A.PosDef) :
    Real.log ((H : Matrix J J ℂ) * A * (H : Matrix J J ℂ)ᴴ).det.re -
      Real.log (frameMassGram H).det.re = Real.log A.det.re := by
  have hDet : ((H : Matrix J J ℂ) * A * (H : Matrix J J ℂ)ᴴ).det =
      (frameMassGram H).det * A.det := by
    simp only [frameMassGram,Matrix.det_mul]
    ring
  have hGram := (Complex.pos_iff.mp (frameMassGram_posDef H).det_pos)
  have ha := (Complex.pos_iff.mp hA.det_pos).1
  rw [hDet,Complex.mul_re,← hGram.2,zero_mul,sub_zero,Real.log_mul hGram.1.ne' ha.ne']
  ring

private theorem trace_gram_mul_congruence_inv (H : (Matrix J J ℂ)ˣ) (A : Matrix J J ℂ) :
    (frameMassGram H * ((H : Matrix J J ℂ) * A * (H : Matrix J J ℂ)ᴴ)⁻¹).trace =
      (A⁻¹).trace := by
  let K : Matrix J J ℂ := H
  have hK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp H.isUnit
  have hKH : IsUnit Kᴴ.det := by rw [Matrix.det_conjTranspose]; exact hK.star
  change (K*Kᴴ*(K*A*Kᴴ)⁻¹).trace = _
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc K Kᴴ Kᴴ⁻¹,Matrix.mul_nonsing_inv _ hKH,Matrix.mul_one,
    Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ hK,Matrix.one_mul]

theorem frameMassMarkedAction_eq_increments [Fintype I] (e : Equiv.Perm I)
    (H : I → (Matrix J J ℂ)ˣ) (q : ℝ) :
    frameMassMarkedAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) q =
      ∑ i, (Real.log (frameMassIncrementAverage e H i).det.re +
        q * ((frameMassIncrementAverage e H i)⁻¹.trace.re - Fintype.card J)) := by
  unfold frameMassMarkedAction frameMassAction
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [frameMassThreePointAverage_eq_increment_congruence]
  simp only [Function.comp_apply]
  rw [log_det_congruence_sub_gram _ _ (frameMassIncrementAverage_posDef e H i),
    trace_gram_mul_congruence_inv]

end Increments

end NHBandPoisson
