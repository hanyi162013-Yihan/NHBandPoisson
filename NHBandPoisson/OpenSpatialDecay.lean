module

public import NHBandPoisson.BoxResolventTranspose
public import NHBandPoisson.OpenEndpointSpatialDecay

/-! Large-width open-chain decay for every ordered pair of blocks. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def openBlockDistance (a b : Fin ℓ) : ℕ := a.val-b.val+(b.val-a.val)

theorem openBlockDistance_comm (a b : Fin ℓ) : openBlockDistance a b=openBlockDistance b a := by
  unfold openBlockDistance
  rw [add_comm]

theorem openEndpointMoment_eq_blockMoment (W r : ℕ) (hr : 0<r) (z : ℂ) (p : ℝ) :
    openEndpointMoment W r hr z p =
      boxResolventBlockMoment (openMatrixLaw W r) ⟨0,hr⟩ ⟨r-1,by omega⟩ z p := rfl

theorem openResolventBlockStepCost_threeQuarters_le (hW : 0<W) :
    openResolventBlockStepCost W (3/4)≤ENNReal.ofReal (30*(W : ℝ)^3) := by
  unfold openResolventBlockStepCost
  refine (mul_le_mul_of_nonneg_right (gaussianDiagonalInverseBound_threeQuarters_le hW) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem openResolventBlockStepCost_mul_envelope (hW : 0<W) (C : ℝ) (hC : 0≤C) (k d : ℕ) :
    openResolventBlockStepCost W (3/4)*
      ENNReal.ofReal (C*(W : ℝ)^k*Real.exp (-(d : ℝ)/(64*(W : ℝ)))) ≤
      ENNReal.ofReal (30*C*Real.exp 1*(W : ℝ)^(k+3)*Real.exp (-((d+1 : ℕ) : ℝ)/(64*(W : ℝ)))) := by
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have h' : (1 : ℝ)/(64*(W : ℝ))≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hE : Real.exp (-(d : ℝ)/(64*(W : ℝ)))≤
      Real.exp 1*Real.exp (-((d+1 : ℕ) : ℝ)/(64*(W : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ = -((d : ℝ)+1)/(64*(W : ℝ))+1/(64*(W : ℝ)) := by ring
      _ ≤ 1+(-((d : ℝ)+1)/(64*(W : ℝ))) := by linarith
  refine (mul_le_mul_of_nonneg_right (openResolventBlockStepCost_threeQuarters_le hW) zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 30*(W : ℝ)^3*(C*(W : ℝ)^k*
          (Real.exp 1*Real.exp (-((d+1 : ℕ) : ℝ)/(64*(W : ℝ))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem openBoxResolventBlockMoment_first_le_of_bounds (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (E F : ℕ → ℝ≥0∞)
    (hEnd : ∀ d : ℕ, openEndpointMoment W (d+1) (by omega) z p≤E d)
    (hDiag : gaussianDiagonalInverseBound W W p≤F 0)
    (hStep : ∀ d, openResolventBlockStepCost W p*E d≤F (d+1))
    (b : Fin ℓ) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b z p≤F b.val := by
  let a : Fin ℓ := ⟨0,Nat.zero_lt_of_lt b.isLt⟩
  by_cases hb : b.val=0
  · have hab : a=b := Fin.ext hb.symm
    rw [← hab]
    exact (openBoxResolventBlockMoment_diag_le hW a z hp hp').trans hDiag
  · have hb0 : 0<b.val := Nat.pos_of_ne_zero hb
    let t : Fin b.val := ⟨0,hb0⟩
    have ha : openLeftBlock b t=a := Fin.ext (openLeftBlock_val b t)
    have h := openBoxResolventBlockMoment_left_step hW b t z hp hp'
    rw [ha] at h
    rw [boxResolventBlockMoment_swap_of_transpose _ (openMatrixLaw_map_transpose W ℓ) a b]
    have hS : boxResolventBlockMoment (openMatrixLaw W ℓ) b a z p≤
        openResolventBlockStepCost W p*openEndpointMoment W b.val hb0 z p := by
      rw [openEndpointMoment_eq_blockMoment,boxResolventBlockMoment_swap_of_transpose _
        (openMatrixLaw_map_transpose W b.val)]
      exact h
    have hD : b.val-1+1=b.val := by omega
    have hE := hEnd (b.val-1)
    rw [openEndpointMoment_congr_length W hD _ hb0 z p] at hE
    have hF := hStep (b.val-1)
    rw [hD] at hF
    exact hS.trans ((mul_le_mul_right hE _).trans hF)

theorem openBoxResolventBlockMoment_ordered_le_of_bounds (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (E F : ℕ → ℝ≥0∞)
    (hFirst : ∀ ℓ : ℕ, ∀ b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b z p≤E b.val)
    (hDiag : gaussianDiagonalInverseBound W W p≤F 0)
    (hStep : ∀ d, openResolventBlockStepCost W p*E d≤F (d+1))
    (a b : Fin ℓ) (hab : a≤b) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p≤F (b.val-a.val) := by
  by_cases heq : a=b
  · subst b
    rw [Nat.sub_self]
    exact (openBoxResolventBlockMoment_diag_le hW a z hp hp').trans hDiag
  · have hlt : a.val<b.val := (show a<b from lt_of_le_of_ne hab heq)
    let j : Fin (openRightLength a) := ⟨b.val-(a.val+1),by
      have := b.isLt
      unfold openRightLength
      omega⟩
    have hJ : openRightBlock a j=b := by
      apply Fin.ext
      rw [openRightBlock_val]
      change a.val+1+(b.val-(a.val+1))=b.val
      omega
    have h := openBoxResolventBlockMoment_right_step hW a j z hp hp'
    rw [hJ] at h
    have hF := hStep j.val
    have hDist : j.val+1=b.val-a.val := by change b.val-(a.val+1)+1=b.val-a.val; omega
    rw [hDist] at hF
    exact h.trans ((mul_le_mul_right (hFirst _ j) _).trans hF)

theorem openBoxResolventBlockMoment_le_of_bounds (hW : 0<W) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (E F : ℕ → ℝ≥0∞)
    (hFirst : ∀ ℓ : ℕ, ∀ b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b z p≤E b.val)
    (hDiag : gaussianDiagonalInverseBound W W p≤F 0)
    (hStep : ∀ d, openResolventBlockStepCost W p*E d≤F (d+1)) (a b : Fin ℓ) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p≤F (openBlockDistance a b) := by
  have hOrd (a b : Fin ℓ) (hab : a≤b) :
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p≤F (openBlockDistance a b) := by
    rw [openBlockDistance,Nat.sub_eq_zero_of_le (show a.val≤b.val from hab),zero_add]
    exact openBoxResolventBlockMoment_ordered_le_of_bounds hW z hp hp' E F hFirst hDiag hStep a b hab
  rcases le_total a b with hab | hba
  · exact hOrd a b hab
  · rw [boxResolventBlockMoment_swap_of_transpose _ (openMatrixLaw_map_transpose W ℓ) a b,
      openBlockDistance_comm]
    exact hOrd b a hba

theorem openLargeWidthEnvelope_step (hW : 0<W) (C : ℝ) (hC : 0≤C) (k : ℕ) :
    ∀ d : ℕ, openResolventBlockStepCost W (3/4)*
      ENNReal.ofReal (C*(W : ℝ)^k*Real.exp (-(d : ℝ)/(64*(W : ℝ))))≤
      ENNReal.ofReal (max 15 (30*C*Real.exp 1)*(W : ℝ)^(k+3)*
        Real.exp (-((d+1 : ℕ) : ℝ)/(64*(W : ℝ)))) := by
  intro d
  refine (openResolventBlockStepCost_mul_envelope hW C hC k d).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    (Real.exp_nonneg _)

theorem openLargeWidthEnvelope_diag (hW : 0<W) (C : ℝ) {k : ℕ} (hk : 2≤k) :
    gaussianDiagonalInverseBound W W (3/4)≤ENNReal.ofReal
      (max 15 (30*C*Real.exp 1)*(W : ℝ)^k*Real.exp (-(↑(0 : ℕ) : ℝ)/(64*(W : ℝ)))) := by
  simp only [Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one]
  refine (gaussianDiagonalInverseBound_threeQuarters_le hW).trans (ENNReal.ofReal_le_ofReal ?_)
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast hW
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 hk) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem openBoxResolventBlockMoment_first_le (hW : 0<W) (z : ℂ) (C : ℝ) (hC : 0≤C)
    (hEnd : ∀ d : ℕ, openEndpointMoment W (d+1) (by omega) z (3/4)≤
      ENNReal.ofReal (C*(W : ℝ)^8*Real.exp (-(d : ℝ)/(64*(W : ℝ)))))
    (b : Fin ℓ) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b z (3/4) ≤
      ENNReal.ofReal (max 15 (30*C*Real.exp 1)*(W : ℝ)^11*
        Real.exp (-(b.val : ℝ)/(64*(W : ℝ)))) :=
  openBoxResolventBlockMoment_first_le_of_bounds hW z (p := 3/4) (by norm_num) (by norm_num)
    (fun d ↦ ENNReal.ofReal (C*(W : ℝ)^8*Real.exp (-(d : ℝ)/(64*(W : ℝ)))))
    (fun d ↦ ENNReal.ofReal (max 15 (30*C*Real.exp 1)*(W : ℝ)^11*Real.exp (-(d : ℝ)/(64*(W : ℝ)))))
    hEnd
    (openLargeWidthEnvelope_diag hW C (k := 11) (by decide)) (openLargeWidthEnvelope_step hW C hC 8) b

theorem openBoxResolventBlockMoment_ordered_le (hW : 0<W) (z : ℂ) (C : ℝ) (hC : 0≤C)
    (hFirst : ∀ ℓ : ℕ, ∀ b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b z (3/4) ≤
        ENNReal.ofReal (C*(W : ℝ)^11*Real.exp (-(b.val : ℝ)/(64*(W : ℝ)))))
    (a b : Fin ℓ) (hab : a≤b) :
    boxResolventBlockMoment (openMatrixLaw W ℓ) a b z (3/4) ≤
      ENNReal.ofReal (max 15 (30*C*Real.exp 1)*(W : ℝ)^14*
        Real.exp (-((b.val-a.val : ℕ) : ℝ)/(64*(W : ℝ)))) :=
  openBoxResolventBlockMoment_ordered_le_of_bounds hW z (p := 3/4) (by norm_num) (by norm_num)
    (fun d ↦ ENNReal.ofReal (C*(W : ℝ)^11*Real.exp (-(d : ℝ)/(64*(W : ℝ)))))
    (fun d ↦ ENNReal.ofReal (max 15 (30*C*Real.exp 1)*(W : ℝ)^14*Real.exp (-(d : ℝ)/(64*(W : ℝ)))))
    hFirst
    (openLargeWidthEnvelope_diag hW C (k := 14) (by decide)) (openLargeWidthEnvelope_step hW C hC 11) a b hab

/-- The open-chain estimate in Proposition 3.3, for sufficiently large
width, holds for every pair of blocks at three-halves power. -/
theorem openBoxResolventBlockMoment_spatialDecay_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      ∀ ℓ : ℕ, ∀ a b : Fin ℓ, boxResolventBlockMoment (openMatrixLaw W ℓ) a b z (3/4)≤
        ENNReal.ofReal (C*(W : ℝ)^14*Real.exp (-((openBlockDistance a b : ℕ) : ℝ)/(64*(W : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := openEndpointMoment_spatialDecay_largeWidth hδ hδ'
  let A : ℝ := max 15 (30*C*Real.exp 1)
  have hA : 0<A := (by norm_num : (0:ℝ)<15).trans_le (le_max_left ..)
  refine ⟨max 15 (30*A*Real.exp 1),(by norm_num : (0:ℝ)<15).trans_le (le_max_left ..),W₀,?_⟩
  intro W hW hW2 z hz ℓ a b
  have hW0 : 0<W := by omega
  have hOne (ℓ : ℕ) (b : Fin ℓ) := openBoxResolventBlockMoment_first_le hW0 z C hC.le (h W hW hW2 z hz) b
  have hOrdered (a b : Fin ℓ) (hab : a≤b) :
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z (3/4) ≤
        ENNReal.ofReal (max 15 (30*A*Real.exp 1)*(W : ℝ)^14*
          Real.exp (-(↑(openBlockDistance a b))/(64*(W : ℝ)))) := by
    rw [openBlockDistance,Nat.sub_eq_zero_of_le (show a.val≤b.val from hab),zero_add]
    exact openBoxResolventBlockMoment_ordered_le hW0 z A hA.le hOne a b hab
  rcases le_total a b with hab | hba
  · exact hOrdered a b hab
  · rw [boxResolventBlockMoment_swap_of_transpose _ (openMatrixLaw_map_transpose W ℓ) a b,
      openBlockDistance_comm]
    exact hOrdered b a hba

end NHBandPoisson
