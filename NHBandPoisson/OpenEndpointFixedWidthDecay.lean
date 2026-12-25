module

public import NHBandPoisson.OpenGapUniformContraction

/-! Exponential endpoint decay at each fixed width, uniformly on compact
sets of spectral parameters. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem openEndpointMoment_spatialDecay_fixedWidth {W : ℕ} (hW : 0 < W)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0, ∀ z ∈ K, ∀ d : ℕ,
      openEndpointMoment W (d+1) (by omega) z p ≤ ENNReal.ofReal (C * Real.exp (-c*d)) := by
  obtain ⟨n,_,p,hp,hp',ρ,hρ,hρ',hCon⟩ := exists_openGap_uniform_contraction hW hK hK'
  let k := n+1
  let A := openSmallPowerDiagonalBound W p
  let J := openSmallPowerBondBound W p
  let B := gaussianDiagonalInverseBound W W p
  let H := max 1 (B * ENNReal.ofReal (2*(W : ℝ)))
  let L := max (A*J) ((openSmallPowerGapBase W)^p * (B * H^k))
  let M := max 1 (max B (A*L))
  have hA : A < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top).ne
  have hJ : J < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_lt_top.ne
  have hB : B < ⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hH : H < ⊤ := max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top)
  have hL : L < ⊤ := max_lt (ENNReal.mul_lt_top hA hJ) (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp.le (openSmallPowerGapBase_lt_top W).ne)
    (ENNReal.mul_lt_top hB (ENNReal.pow_lt_top hH)))
  have hM : M < ⊤ := max_lt ENNReal.one_lt_top (max_lt hB (ENNReal.mul_lt_top hA hL))
  have hM₁ : 1 ≤ M := le_max_left ..
  have hM₀ : 0 < M.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hM₁).ne' hM.ne
  let c := -Real.log ρ / (↑k+1)
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hρ hρ')) (by positivity)
  have hce : c*(↑k+1) = -Real.log ρ :=
    div_mul_cancel₀ _ (by positivity)
  let C := M.toReal*Real.exp (c*(↑k+1))
  have hC : 0 < C := mul_pos hM₀ (Real.exp_pos _)
  have hbase (z : ℂ) (s : ℕ) (hs : 0 < s) :
      A * openGapMomentBoundAt W s z p J =
        (openSmallPowerGapBase W)^p * openEndpointMoment W s hs z p := by
    rw [openGapMomentBoundAt,dite_eq_left hs,openSmallPowerGapBase_rpow W hp]
    unfold A J
    ac_rfl
  have hLeft (z : ℂ) (s : ℕ) (hs : s ≤ k) :
      A * openGapMomentBoundAt W s z p J ≤ L := by
    by_cases hs₀ : s=0
    · subst s
      simp only [openGapMomentBoundAt,dite_eq_right (lt_irrefl 0)]
      exact le_max_left ..
    · have hsPos : 0 < s := by omega
      have he : (s-1)+1=s := by omega
      have h := openEndpointMoment_le_emptyGapLayout hW z hp (by linarith) (s-1)
      rw [openEndpointMoment_congr_length W he _ hsPos z p] at h
      have hPow : (B * ENNReal.ofReal (2*(W : ℝ)))^(s-1) ≤ H^k :=
        (pow_le_pow_left' (le_max_right ..) _).trans
          (pow_le_pow_right' (le_max_left ..) (by omega))
      rw [hbase z s hsPos]
      exact (mul_le_mul_right (h.trans (mul_le_mul_right hPow B)) _).trans (le_max_right ..)
  refine ⟨p,hp,hp',C,hC,c,hc,?_⟩
  intro z hz d
  have hD : 0 ≤ c*(↑k+1) := by positivity
  by_cases hd₀ : d=0
  · subst d
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    refine (openEndpointMoment_one_le hW z hp (by linarith)).trans ?_
    calc
      B ≤ M := (le_max_left ..).trans (le_max_right ..)
      _ = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
        ((mul_one M.toReal).symm.trans_le (mul_le_mul_of_nonneg_left
          (Real.one_le_exp_iff.mpr hD) hM₀.le))
  · let q := (d-1)/(k+1)
    let s := (d-1)%(k+1)
    have hs : s ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hd : q*(k+1)+(s+1)=d := by
      have h := Nat.div_add_mod (d-1) (k+1)
      rw [Nat.mul_comm] at h
      change q*(k+1)+s=d-1 at h
      omega
    have hk : A * openGapMomentBoundAt W k z p J ≤ ENNReal.ofReal ρ := by
      rw [hbase z k (by unfold k; omega)]
      exact hCon z hz
    have hL' := hLeft z s hs
    have h := openEndpointMoment_le_regularLayout_of_bounds k q s hW z hp A J
      (fun Y ↦ lintegral_denseDiagonalInverseBlock_le_smallPower hW Y hp (by linarith))
      (lintegral_denseJoiningBond_le_smallPower hW hp (by linarith))
    rw [openEndpointMoment_congr_length W (congrArg (·+1) hd) _ (by omega) z p] at h
    refine h.trans ?_
    calc
      _ ≤ A * (ENNReal.ofReal ρ)^q * L :=
        mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hk q) A) hL'
      _ = (A*L)*(ENNReal.ofReal ρ)^q := by ac_rfl
      _ ≤ M*(ENNReal.ofReal ρ)^q := mul_le_mul_left ((le_max_right ..).trans (le_max_right ..)) _
      _ = ENNReal.ofReal (M.toReal*ρ^q) := by
        rw [ENNReal.ofReal_mul hM₀.le,ENNReal.ofReal_toReal hM.ne,ENNReal.ofReal_pow hρ.le q]
      _ ≤ ENNReal.ofReal (C * Real.exp (-c*d)) := by
        apply ENNReal.ofReal_le_ofReal
        have hR : ρ^q=Real.exp (-(c*(↑k+1))*↑q) := by
          rw [mul_comm,Real.exp_nat_mul,hce,neg_neg,Real.exp_log hρ]
        rw [hR]
        unfold C
        rw [mul_assoc,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hM₀.le
        apply Real.exp_le_exp.mpr
        have he : (d : ℝ)=(q : ℝ)*(↑k+1)+(↑s+1) := by exact_mod_cast hd.symm
        rw [he]
        have hmul := mul_le_mul_of_nonneg_left (show (s:ℝ)≤k by exact_mod_cast hs) hc.le
        linarith

end NHBandPoisson
