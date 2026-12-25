module

public import NHBandPoisson.OpenAlignedMassNumerator
public import NHBandPoisson.OpenPointwiseProfileLaw
public import NHBandPoisson.PathDirectionalCurvature
public import NHBandPoisson.PathSlotShares

/-! The exact normalized open-chain log-profile density satisfies the
directional curvature estimate in the squared path increments. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def openProfileDensity (k : ℕ) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  let μ := pinnedProfileMass x
  Real.exp (-((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ)) *
    (determinantMoment (openScaledAlignedMoments 0 (0 : Fin (k+1)) z μ)).re / ∏ j, μ j

noncomputable def openProfilePotential (k : ℕ) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  -Real.log (openProfileDensity k z x)

theorem openProfileDensity_nonneg (k : ℕ) (z : ℂ) (x : Fin n → ℝ) : 0 ≤ openProfileDensity k z x := by
  let μ := pinnedProfileMass x
  have hμ := pinnedProfileMass_pos x
  have hA : 0 ≤ (determinantMoment (openScaledAlignedMoments 0 (0 : Fin (k+1)) z μ)).re := by
    rw [determinantMoment_openScaledAlignedMoments _ _ _ _ (fun j ↦ (hμ j).le),Complex.re_ofReal_mul]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hμ j).le)
      (determinantMoment_nonneg _ (openRightAffineRowMoment_posSemidef _ _ _))
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _) hA) (Finset.prod_nonneg fun j _ ↦ (hμ j).le)

theorem openRightUnmarkedLogWeight_eq_density (k : ℕ) (z : ℂ) (x : Fin n → ℝ) :
    openRightUnmarkedLogWeight k n z x =
      ENNReal.ofReal (openFullActionConstant (k+1) (n+1) z) * ENNReal.ofReal (openProfileDensity k z x) := by
  let μ := pinnedProfileMass x
  let A := (determinantMoment (openScaledAlignedMoments 0 (0 : Fin (k+1)) z μ)).re
  let P := ∏ j, μ j
  have hp : 0 < P := Finset.prod_pos (fun j _ ↦ pinnedProfileMass_pos x j)
  have h := ofReal_openScaled_determinantMoment_eq_jacobian 0 (0 : Fin (k+1)) z μ
    (pinnedProfileMass_pos x) rfl
  change ENNReal.ofReal A = ENNReal.ofReal P *
    expectedOpenInvariantJacobian z (alignedVector (0 : Fin (k+1)) μ) at h
  have hJ : expectedOpenInvariantJacobian z (alignedVector (0 : Fin (k+1)) μ) =
      ENNReal.ofReal (A/P) := by
    have hp₀ := (ENNReal.ofReal_pos.mpr hp).ne'
    rw [← one_mul (expectedOpenInvariantJacobian z (alignedVector (0 : Fin (k+1)) μ)),
      ← ENNReal.inv_mul_cancel hp₀ ENNReal.ofReal_ne_top,mul_assoc,← h,
      ← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    congr 1
    ring
  let V := Real.exp (-((k+1:ℕ):ℝ) *
    openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ))
  let C := openFullActionConstant (k+1) (n+1) z
  change ENNReal.ofReal (C*V)*expectedOpenInvariantJacobian z (alignedVector (0:Fin (k+1)) μ) =
    ENNReal.ofReal C*ENNReal.ofReal (V*A/P)
  rw [hJ,ENNReal.ofReal_mul (openFullActionConstant_pos (by omega) (n+1) z).le,mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_div_assoc]

theorem measurable_openProfileDensity (k n : ℕ) (z : ℂ) : Measurable (openProfileDensity (n := n) k z) := by
  have h := (measurable_openRightUnmarkedLogWeight k n).comp
    ((measurable_const.prodMk measurable_id) : Measurable (fun x : Fin n → ℝ ↦ (z,x)))
  change Measurable (fun x ↦ openRightUnmarkedLogWeight k n z x) at h
  have hp := openFullActionConstant_pos (by omega : 0<k+1) (n+1) z
  let C := openFullActionConstant (k+1) (n+1) z
  have hId : (fun x : Fin n → ℝ ↦ C⁻¹*(openRightUnmarkedLogWeight k n z x).toReal) =
      openProfileDensity k z := by
    funext x
    rw [openRightUnmarkedLogWeight_eq_density,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal (openProfileDensity_nonneg k z x)]
    change C⁻¹*(C*openProfileDensity k z x)=_
    rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  rw [← hId]
  exact (ENNReal.measurable_toReal.comp h).const_mul C⁻¹

theorem openAlignedMassNumerator_pos (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x : Fin n → ℝ) :
    0 < openAlignedMassNumerator (0 : Fin (k+1)) z x := by
  let a : Fin (k+1) := 0
  let f := openAlignedMassNumerator (n := n) a z
  have hF := openAlignedMassNumerator_logConvex (n := n) a z hz
  have hSome : ∃ y : Fin n → ℝ, 0 < f y := by
    by_contra! hc
    have hw (y : Fin n → ℝ) : openRightUnmarkedLogWeight k n z y = 0 := by
      have hs : 0 < ∏ j, openAlignedMass (pinnedProfileMass y) j ^ (5*(k+1)) :=
        Finset.prod_pos fun j _ ↦ pow_pos (openAlignedMass_pos _ (pinnedProfileMass_pos y) j) _
      have hA := nonpos_of_mul_nonpos_right (hc y) hs
      have hD : openProfileDensity k z y ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hA)
          (Finset.prod_nonneg fun j _ ↦ (pinnedProfileMass_pos y j).le)
      rw [openRightUnmarkedLogWeight_eq_density,ENNReal.ofReal_eq_zero.mpr hD,mul_zero]
    have hP := (openPinnedProfilePartition_pos_ne_top k n z).1
    simp only [openPinnedProfilePartition,hw,lintegral_zero,lt_self_iff_false] at hP
  obtain ⟨y,hy⟩ := hSome
  have hx := hF.2 y (x-y)
  have he : y+(x-y)=x := by abel
  rw [he] at hx
  exact pos_of_mul_pos_left ((sq_pos_of_pos hy).trans_le hx) (hF.1 _)

private theorem re_openScaledMoment_pos (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x : Fin n → ℝ) :
    0 < (determinantMoment (openScaledAlignedMoments 0 (0 : Fin (k+1)) z (pinnedProfileMass x))).re :=
  pos_of_mul_pos_right (openAlignedMassNumerator_pos k z hz x) (Finset.prod_nonneg fun j _ ↦
    pow_nonneg (openAlignedMass_pos _ (pinnedProfileMass_pos x) j).le _)

theorem openProfileDensity_pos (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x : Fin n → ℝ) :
    0 < openProfileDensity k z x :=
  div_pos (mul_pos (Real.exp_pos _) (re_openScaledMoment_pos k z hz x))
    (Finset.prod_pos fun j _ ↦ pinnedProfileMass_pos x j)

theorem openProfilePotential_eq (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x : Fin n → ℝ) :
    openProfilePotential k z x =
      ((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements (pinnedProfileMass x)) +
      ∑ j, pinnedRealProfile x j +
      (5*((k+1:ℕ):ℝ))*∑ j, Real.log (openAlignedMass (pinnedProfileMass x) j) -
      Real.log (openAlignedMassNumerator (0 : Fin (k+1)) z x) := by
  let μ := pinnedProfileMass x
  let W := k+1
  let S := openAlignedMass μ
  let A := (determinantMoment (openScaledAlignedMoments 0 (0 : Fin W) z μ)).re
  let V := openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ)
  have hA : 0 < A := re_openScaledMoment_pos k z hz x
  have hμ := pinnedProfileMass_pos x
  have hS (j : Fin (n+1)) : 0 < S j := openAlignedMass_pos μ hμ j
  have hProdS : 0 < ∏ j, S j ^ (5*W) := Finset.prod_pos fun j _ ↦ pow_pos (hS j) _
  have hProdμ : 0 < ∏ j, μ j := Finset.prod_pos fun j _ ↦ hμ j
  change -Real.log (Real.exp (-(W:ℝ)*V)*A/(∏ j,μ j)) =
    (W:ℝ)*V + ∑ j, pinnedRealProfile x j + (5*(W:ℝ))*∑ j,Real.log (S j) -
      Real.log ((∏ j,S j^(5*W))*A)
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hA.ne') hProdμ.ne',
    Real.log_mul (Real.exp_pos _).ne' hA.ne',Real.log_exp,Real.log_mul hProdS.ne' hA.ne',
    Real.log_prod (fun j _ ↦ (hμ j).ne'),Real.log_prod (fun j _ ↦ pow_ne_zero _ (hS j).ne')]
  have hlog (j : Fin (n+1)) : Real.log (pinnedProfileMass x j)=pinnedRealProfile x j := by
    rw [pinnedProfileMass_eq_exp,Real.log_exp]
  simp only [hlog,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum]
  ring

private theorem openAlignedMass_eq_kernel {W : ℕ} (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ j,0<μ j) (k : Fin (n+1)) :
    openAlignedMass μ k = openKernelNeighborMass (alignedVector a μ) k := by
  simp only [openKernelNeighborMass,blockMass_alignedVector a μ _ (hμ _).le]
  unfold openAlignedMass openSupportedMass
  rw [← Finset.sum_filter]
  symm
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := OpenAdjacent k) μ)

theorem sum_log_openAlignedMass (x : Fin n → ℝ) :
    (∑ j, Real.log (openAlignedMass (pinnedProfileMass x) j)) =
      (∑ j, pinnedRealProfile x j) + openPathPotential (fun _ ↦ 0) (pathLogMassIncrements (pinnedProfileMass x)) +
        ((n+1:ℕ):ℝ)*Real.log 3 := by
  let μ := pinnedProfileMass x
  let y := pathLogMassIncrements μ
  have hμ := pinnedProfileMass_pos x
  have hD (j : Fin (n+1)) : openAlignedMass μ j = μ j*openPathVertexRatio y j := by
    rw [openAlignedMass_eq_kernel (0 : Fin 1) μ hμ]
    exact ((div_eq_iff (hμ j).ne').mp (openKernelNeighborMass_aligned_div_eq_pathRatio (0 : Fin 1) μ hμ j)).trans
      (mul_comm _ _)
  have h (j : Fin (n+1)) :
      Real.log (openAlignedMass μ j)=pinnedRealProfile x j + ratioEnergy 0 (openPathVertexRatio y j) + Real.log 3 := by
    rw [hD,Real.log_mul (hμ j).ne' (openPathVertexRatio_pos y j).ne',
      pinnedProfileMass_eq_exp,Real.log_exp,ratioEnergy,
      Real.log_div (openPathVertexRatio_pos y j).ne' (by norm_num)]
    ring
  change (∑ j,Real.log (openAlignedMass μ j)) =
    (∑ j,pinnedRealProfile x j)+openPathPotential (fun _ ↦ 0) y+((n+1:ℕ):ℝ)*Real.log 3
  simp only [h,openPathPotential,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Directional curvature of the exact density, measured in path differences. -/
theorem openProfilePotential_symmetric_upper (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x h : Fin n → ℝ) :
    openProfilePotential k z (x+h)+openProfilePotential k z (x-h) ≤
      2*openProfilePotential k z x +
        (84*((k+1:ℕ):ℝ))*∑ e : Fin n,(pinnedRealProfile h e.succ-pinnedRealProfile h e.castSucc)^2 := by
  let y := pathLogMassIncrements (pinnedProfileMass x)
  let d (e : Fin n) := pinnedRealProfile h e.succ-pinnedRealProfile h e.castSucc
  have hlin (f g : Fin n → ℝ) (j : Fin (n+1)) :
      pinnedRealProfile (f+g) j=pinnedRealProfile f j+pinnedRealProfile g j := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [pinnedRealProfile]
    · rfl
  have hlin' (j : Fin (n+1)) :
      pinnedRealProfile (x-h) j=pinnedRealProfile x j-pinnedRealProfile h j := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [pinnedRealProfile]
    · rfl
  have hAdd : pathLogMassIncrements (pinnedProfileMass (x+h))=y+d := by
    funext e
    simp only [y,d,pathLogMassIncrements,pinnedProfileMass_eq_exp,Real.log_exp,hlin,Pi.add_apply]
    ring
  have hSub : pathLogMassIncrements (pinnedProfileMass (x-h))=y-d := by
    funext e
    simp only [y,d,pathLogMassIncrements,pinnedProfileMass_eq_exp,Real.log_exp,hlin',Pi.sub_apply]
    ring
  have hq : ‖z‖^2≤1 := by nlinarith only [hz,norm_nonneg z]
  have hV := openPathPotential_symmetric_upper (fun _ ↦ ‖z‖^2) (fun _ ↦ sq_nonneg _) (fun _ ↦ hq) y d
  have h0 := openPathPotential_symmetric_upper (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) y d
  have hP := (openAlignedMassNumerator_logConvex (n := n) (0 : Fin (k+1)) z hz).log_midpoint_le
    (openAlignedMassNumerator_pos k z hz) x h
  simp only [openProfilePotential_eq k z hz,sum_log_openAlignedMass,hAdd,hSub,hlin,hlin',
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change _ ≤ _ + (84*((k+1:ℕ):ℝ))*∑ e,d e^2
  nlinarith only [mul_le_mul_of_nonneg_left hV (by positivity : 0≤((k+1:ℕ):ℝ)),
    mul_le_mul_of_nonneg_left h0 (by positivity : 0≤5*((k+1:ℕ):ℝ)), hP]

end NHBandPoisson
