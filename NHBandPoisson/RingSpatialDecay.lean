module

public import NHBandPoisson.RingFirstBlockMoment
public import NHBandPoisson.OpenSpatialDecay

/-! Large-width spatial decay on the periodic Gaussian ring. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ m : ℕ}

theorem cyclicBlockDistance_zero_le_forward [NeZero ℓ] (b : Fin ℓ) :
    cyclicBlockDistance 0 b≤b.val := by
  simpa only [Int.natAbs_natCast] using
    cyclicBlockDistance_le_natAbs_of_shift 0 b (b.val : ℤ) (by simp)

theorem cyclicBlockDistance_zero_le_backward [NeZero ℓ] (b : Fin ℓ) :
    cyclicBlockDistance 0 b≤ℓ-b.val := by
  have h := cyclicBlockDistance_le_natAbs_of_shift 0 b ((b.val : ℤ)-(ℓ : ℤ)) (by simp)
  have he : (b.val : ℤ)-(ℓ : ℤ)= -((ℓ-b.val : ℕ) : ℤ) := by
    rw [Nat.cast_sub b.isLt.le]
    ring
  rw [he,Int.natAbs_neg,Int.natAbs_natCast] at h
  exact h

theorem boxResolventBlockMoment_ring_rotate [NeZero ℓ] (z : ℂ) (p : ℝ) (a b c : Fin ℓ) :
    boxResolventBlockMoment (matrixLaw W ℓ) b c z p =
      boxResolventBlockMoment (matrixLaw W ℓ) (b+a) (c+a) z p := by
  let e := ringBlockRotation W a
  let ν := matrixLaw W ℓ
  let F (A : BandMatrix W ℓ) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ b c)
  have hF : Measurable F := measurable_boxResolventBlockFactor W b c z p
  have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) ν ν :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_blockRotation W a⟩
  calc
    _ = ∫⁻ A, F (A.submatrix e e) ∂ν := (hM.lintegral_comp hF).symm
    _ = _ := by
      apply lintegral_congr
      intro A
      have he : shiftedBandMatrix (A.submatrix e e) z =
          (shiftedBandMatrix A z).submatrix e e :=
        (submatrix_shiftedBandMatrix A z e.toEmbedding).symm
      unfold F
      rw [he,Matrix.inv_submatrix_equiv]
      rfl

theorem ringBoxResolventBlockMoment_first_le_of_bounds (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (E F H : ℕ → ℝ≥0∞)
    (hOpen : ∀ ℓ : ℕ, ∀ a b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p≤E (openBlockDistance a b))
    (hDiag : gaussianDiagonalInverseBound W W p≤H 0)
    (hStep : ∀ d e : ℕ, e≤d+1 → openResolventBlockStepCost W p*E d≤F e)
    (hFour : ∀ d, 4*F d≤H d) (b : Fin (m+3)) :
    boxResolventBlockMoment (matrixLaw W (m+3)) 0 b z p≤H (cyclicBlockDistance 0 b) := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [cyclicBlockDistance_self]
    exact (ringBoxResolventBlockMoment_diag_le hW 0 z hp hp').trans hDiag
  · let l := Fin.last (m+1)
    let D := cyclicBlockDistance (0 : Fin (m+3)) j.succ
    let S := openResolventBlockStepCost W p
    let M (a : Fin (m+2)) := boxResolventBlockMoment (openMatrixLaw W (m+2)) a j z p
    have hBound (a : Fin (m+2)) (ha : D≤openBlockDistance a j+1) : S*M a≤F D :=
      (mul_le_mul_right (hOpen _ a j) S).trans (hStep (openBlockDistance a j) D ha)
    have hF : D≤openBlockDistance (0 : Fin (m+2)) j+1 := by
      change cyclicBlockDistance 0 j.succ≤_
      have h := cyclicBlockDistance_zero_le_forward j.succ
      simpa [openBlockDistance,Fin.val_succ] using h
    have hL : D≤openBlockDistance l j+1 := by
      have h := cyclicBlockDistance_zero_le_backward j.succ
      have h' : j.val≤l.val := by have := j.isLt; change j.val≤m+1; omega
      have he : (m+3)-j.succ.val=openBlockDistance l j+1 := by
        unfold openBlockDistance
        rw [Nat.sub_eq_zero_of_le h',add_zero]
        change m+3-(j.val+1)=m+1-j.val+1
        omega
      rw [he] at h
      exact h
    calc
      _ ≤ 2*S*(M 0+M l) := ringBoxResolventBlockMoment_first_step hW z hp hp' j
      _ = 2*(S*M 0+S*M l) := by ring
      _ ≤ 2*(F D+F D) := mul_le_mul_right (add_le_add (hBound 0 hF) (hBound l hL)) 2
      _ = 4*F D := by ring
      _ ≤ _ := hFour D

theorem ringBoxResolventBlockMoment_le_of_bounds (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (E F H : ℕ → ℝ≥0∞)
    (hOpen : ∀ ℓ : ℕ, ∀ a b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p≤E (openBlockDistance a b))
    (hDiag : gaussianDiagonalInverseBound W W p≤H 0)
    (hStep : ∀ d e : ℕ, e≤d+1 → openResolventBlockStepCost W p*E d≤F e)
    (hFour : ∀ d, 4*F d≤H d) (a b : Fin (m+3)) :
    boxResolventBlockMoment (matrixLaw W (m+3)) a b z p≤H (cyclicBlockDistance a b) := by
  have h := ringBoxResolventBlockMoment_first_le_of_bounds hW z hp hp' E F H hOpen hDiag hStep hFour (b-a)
  have hM := boxResolventBlockMoment_ring_rotate (W := W) z p a 0 (b-a)
  have hD := cyclicBlockDistance_rotate a 0 (b-a)
  rw [zero_add,sub_add_cancel] at hM hD
  rw [hM,← hD] at h
  exact h

theorem ringBoxResolventBlockMoment_first_le_largeWidth (hW : 0<W) (z : ℂ) (C : ℝ) (hC : 0≤C)
    (hOpen : ∀ ℓ : ℕ, ∀ a b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z (3/4) ≤
        ENNReal.ofReal (C*(W : ℝ)^14*Real.exp (-(↑(openBlockDistance a b))/(64*(W : ℝ)))))
    (b : Fin (m+3)) :
    boxResolventBlockMoment (matrixLaw W (m+3)) 0 b z (3/4) ≤
      ENNReal.ofReal (max 15 (4*(30*C*Real.exp 1))*(W : ℝ)^17*
        Real.exp (-(↑(cyclicBlockDistance 0 b))/(64*(W : ℝ)))) := by
  let E (d : ℕ) := ENNReal.ofReal (C*(W : ℝ)^14*Real.exp (-(d : ℝ)/(64*(W : ℝ))))
  let F (d : ℕ) := ENNReal.ofReal (30*C*Real.exp 1*(W : ℝ)^17*
    Real.exp (-(d : ℝ)/(64*(W : ℝ))))
  let H (d : ℕ) := ENNReal.ofReal (max 15 (4*(30*C*Real.exp 1))*(W : ℝ)^17*
    Real.exp (-(d : ℝ)/(64*(W : ℝ))))
  apply ringBoxResolventBlockMoment_first_le_of_bounds hW z (p := 3/4) (by norm_num) (by norm_num)
    E F H hOpen ?_ ?_ ?_ b
  · unfold H
    simp only [Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one]
    refine (gaussianDiagonalInverseBound_threeQuarters_le hW).trans (ENNReal.ofReal_le_ofReal ?_)
    have hW1 : (1 : ℝ)≤W := by exact_mod_cast hW
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (by decide)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · intro d e he
    refine (openResolventBlockStepCost_mul_envelope hW C hC 14 d).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hNat : (e : ℝ) ≤ ((d+1 : ℕ) : ℝ) := by exact_mod_cast he
    exact div_le_div_of_nonneg_right (neg_le_neg hNat) (by positivity)
  · intro d
    unfold F H
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 4*(30*C*Real.exp 1*(W : ℝ)^17*Real.exp (-(d : ℝ)/(64*(W : ℝ)))) =
        4*(30*C*Real.exp 1)*(W : ℝ)^17*Real.exp (-(d : ℝ)/(64*(W : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.exp_nonneg _)

/-- The periodic estimate in Proposition 3.3 for sufficiently large
width and for rings with at least three blocks. -/
theorem ringBoxResolventBlockMoment_spatialDecay_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      ∀ m : ℕ, ∀ a b : Fin (m+3), boxResolventBlockMoment (matrixLaw W (m+3)) a b z (3/4)≤
        ENNReal.ofReal (C*(W : ℝ)^17*Real.exp (-(↑(cyclicBlockDistance a b))/(64*(W : ℝ)))) := by
  obtain ⟨C,hC,W₀,hOpen⟩ := openBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'
  refine ⟨max 15 (4*(30*C*Real.exp 1)),(by norm_num : (0:ℝ)<15).trans_le (le_max_left ..),W₀,?_⟩
  intro W hW hW2 z hz m a b
  have hW0 : 0<W := by omega
  have h := ringBoxResolventBlockMoment_first_le_largeWidth (m := m) hW0 z C hC.le
    (hOpen W hW hW2 z hz) (b-a)
  have hM := boxResolventBlockMoment_ring_rotate (W := W) z (3/4) a 0 (b-a)
  have hD := cyclicBlockDistance_rotate a 0 (b-a)
  rw [zero_add,sub_add_cancel] at hM hD
  rw [hM,← hD] at h
  exact h

end NHBandPoisson
