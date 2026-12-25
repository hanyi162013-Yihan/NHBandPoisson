module

public import NHBandPoisson.OpenEndpointGapBound

/-! Quantitative gap bounds at power three quarters of the squared
Frobenius mass. Regular gaps of quadratic length absorb the polynomial
cost of their retained block and both joining bonds. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W r : ℕ}

theorem gaussianDiagonalInverseBound_threeQuarters_le (hW : 0<W) :
    gaussianDiagonalInverseBound W W (3/4) ≤ ENNReal.ofReal (15*(W : ℝ)^2) := by
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hR : (3*(W : ℝ))^(3/4 : ℝ) ≤ 3*(W : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ)≤3*(W : ℝ) by linarith) (by norm_num : (3/4 : ℝ)≤1)
  unfold gaussianDiagonalInverseBound
  rw [← ENNReal.ofReal_natCast W,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num at *
  nlinarith [mul_le_mul_of_nonneg_left hR (show (0 : ℝ)≤W by positivity)]

theorem openEndpointMoment_short_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      ∀ r : ℕ, ∀ hr : 2≤r, r≤W^2 →
      openEndpointMoment W r (by omega) z (3/4) ≤
        ENNReal.ofReal (30*(W : ℝ)^2*Real.exp (C-((r-1 : ℕ) : ℝ)/(16*(W : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := lintegral_openResolventShortCorner_le δ hδ hδ'
  refine ⟨C,hC,W₀+1,?_⟩
  intro W hW hW2 z hz r hr hrW
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W≠0 by omega)
  obtain ⟨m,rfl⟩ : ∃ m, r=m+2 := ⟨r-2,by omega⟩
  have hm : m+1≤(k+1)^2 := by
    change m+2≤(k+1)^2 at hrW
    omega
  have hShort := h k (by omega) (by omega) z hz m hm
  have hCount : m+2-1=m+1 := by omega
  rw [hCount]
  exact hShort

theorem openGapMomentBound_threeQuarters_le {C : ℝ} (hC : 0≤C) (hW : 0<W) (z : ℂ)
    (hShort : ∀ hr : 2≤r, openEndpointMoment W r (by omega) z (3/4) ≤
      ENNReal.ofReal (30*(W : ℝ)^2*Real.exp (C-((r-1 : ℕ) : ℝ)/(16*(W : ℝ))))) :
    gaussianDiagonalInverseBound W W (3/4)*openGapMomentBound W r z (3/4) ≤
      ENNReal.ofReal (1800*Real.exp (C+1)*(W : ℝ)^6 *
        Real.exp (-(((r : ℕ) : ℝ)+1)/(32*(W : ℝ)))) := by
  let w : ℝ := W
  have hw : 1≤w := by
    change (1 : ℝ)≤(W : ℝ)
    exact_mod_cast (show 1≤W by omega)
  have hw0 : 0<w := zero_lt_one.trans_le hw
  let s : ℝ := r
  have hB := gaussianDiagonalInverseBound_threeQuarters_le hW
  have hEnvelope : 1800*Real.exp (C+1)*w^6*Real.exp (-(s+1)/(32*w)) =
      1800*w^6*Real.exp (C+1-(s+1)/(32*w)) := by
    calc
      _ = 1800*w^6*(Real.exp (C+1)*Real.exp (-(s+1)/(32*w))) := by ring
      _ = _ := by rw [← Real.exp_add,neg_div]; rfl
  have hSmall (t : ℝ) (ht : t≤2) : 1≤Real.exp (C+1-t/(32*w)) := by
    apply Real.one_le_exp_iff.mpr
    have hQ : t/(32*w)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [show 1800*Real.exp (C+1)*(W : ℝ)^6*Real.exp (-(↑r+1)/(32*(W : ℝ))) = _ from hEnvelope]
  by_cases hr0 : r=0
  · subst r
    rw [openGapMomentBound,dite_eq_right (by decide : ¬0<(0:ℕ))]
    refine (mul_le_mul_of_nonneg_right hB zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hE : 1≤Real.exp (C+1-(s+1)/(32*w)) := hSmall (s+1) (by norm_num [s])
    calc
      _ = 30*w^3 := by unfold w; ring
      _ ≤ 30*w^6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by norm_num)
      _ ≤ 1800*w^6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  · have hr : 0<r := Nat.pos_of_ne_zero hr0
    rw [openGapMomentBound,dite_eq_left hr]
    by_cases hr1 : r=1
    · subst r
      have hF := (openEndpointMoment_one_le hW z (by norm_num : (0:ℝ)<3/4)
        (by norm_num : (3/4:ℝ)<1)).trans hB
      calc
        _ ≤ ENNReal.ofReal (15*w^2)*(ENNReal.ofReal (2*w)*ENNReal.ofReal (15*w^2)*ENNReal.ofReal (2*w)) := by
          gcongr
        _ = ENNReal.ofReal (900*w^6) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0≤2*w),← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hE : 1≤Real.exp (C+1-(s+1)/(32*w)) := hSmall (s+1) (by norm_num [s])
          exact (mul_le_mul_of_nonneg_right (by norm_num : (900 : ℝ)≤1800) (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) hE)
    · have hr2 : 2≤r := by omega
      have hF := hShort hr2
      calc
        _ ≤ ENNReal.ofReal (15*w^2)*(ENNReal.ofReal (2*w)*
            ENNReal.ofReal (30*w^2*Real.exp (C-((r-1 : ℕ) : ℝ)/(16*w)))*ENNReal.ofReal (2*w)) := by
          gcongr
        _ = ENNReal.ofReal (1800*w^6*Real.exp (C-((r-1 : ℕ) : ℝ)/(16*w))) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0≤2*w),← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hs1 : ((r-1 : ℕ) : ℝ)=s-1 := by
            change ((r-1 : ℕ) : ℝ)=(r : ℝ)-1
            simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1≤r))
          have hS : 0≤s := by positivity
          rw [hs1]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have h1 : 0<(32 : ℝ)*w := by positivity
          have h2 : (16 : ℝ)*w≠0 := by positivity
          have h3 : (32 : ℝ)*w≠0 := h1.ne'
          field_simp [h2,h3]
          nlinarith

end NHBandPoisson
