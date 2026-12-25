module

public import NHBandPoisson.OpenGapQuantitative

/-! Large-width spatial decay between the endpoints of an open chain at
all distances. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

theorem regularOpenGap_absorbs_polynomial (D : ℝ) :
    ∃ W₀ : ℕ, ∀ W≥W₀, 0<W →
      D*(W : ℝ)^6*Real.exp (-(↑(W^2 : ℕ)+1)/(64*(W : ℝ)))≤1 := by
  let M : ℝ := (64:ℝ)^7*5040
  refine ⟨⌈D*M⌉₊,?_⟩
  intro W hW hW0
  let w : ℝ := W
  have hw : 0<w := by
    change (0 : ℝ)<(W : ℝ)
    exact_mod_cast hW0
  have hDM : D*M≤w := (Nat.le_ceil _).trans (by
    change (⌈D*M⌉₊ : ℝ)≤(W : ℝ)
    exact_mod_cast hW)
  have hP : D*w^6≤(w/64)^7/5040 := by
    calc
      _ ≤ (w/M)*w^6 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by unfold M; positivity)).mpr hDM)
        (by positivity)
      _ = _ := by unfold M; ring
  have hExp : Real.exp (-(↑(W^2 : ℕ)+1)/(64*w))≤Real.exp (-(w/64)) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_pow]
    change -(w^2+1)/(64*w)≤ -(w/64)
    rw [div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  have hExp7 := Real.pow_div_factorial_le_exp (w/64) (by positivity) 7
  norm_num [Nat.factorial] at hExp7
  calc
    _ ≤ Real.exp (w/64)*Real.exp (-(w/64)) := mul_le_mul (hP.trans hExp7) hExp (by positivity) (by positivity)
    _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem openGapEnvelope_split_exp (D w d : ℝ) :
    D*w^6*Real.exp (-d/(32*w)) =
      (D*w^6*Real.exp (-d/(64*w)))*Real.exp (-d/(64*w)) := by
  rw [mul_assoc (D*w^6),← Real.exp_add]
  congr 2
  ring

theorem openEndpointMoment_congr_length (W : ℕ) {r s : ℕ} (h : r=s) (hr : 0<r) (hs : 0<s)
    (z : ℂ) (p : ℝ) : openEndpointMoment W r hr z p=openEndpointMoment W s hs z p := by
  subst s
  rfl

/-- The three-halves Frobenius moment decays exponentially in the full
endpoint distance, with a polynomial prefactor uniform in the length. -/
theorem openEndpointMoment_spatialDecay_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      ∀ d : ℕ, openEndpointMoment W (d+1) (by omega) z (3/4) ≤
        ENNReal.ofReal (C*(W : ℝ)^8 * Real.exp (-(d : ℝ)/(64*(W : ℝ)))) := by
  obtain ⟨C,hC,W₁,hShort⟩ := openEndpointMoment_short_le hδ hδ'
  let D := 1800*Real.exp (C+1)
  have hD : 0<D := by unfold D; positivity
  have hD1 : 1≤D := by
    have hE : 1≤Real.exp (C+1) := Real.one_le_exp_iff.mpr (by linarith)
    unfold D
    linarith
  obtain ⟨W₂,hW₂⟩ := regularOpenGap_absorbs_polynomial D
  refine ⟨15*D,by positivity,max W₁ W₂,?_⟩
  intro W hW hW2 z hz d
  have hW0 : 0<W := by omega
  have hw : (1:ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hw0 : (0:ℝ)<W := by positivity
  let B := gaussianDiagonalInverseBound W W (3/4)
  let M (r : ℕ) := B*openGapMomentBound W r z (3/4)
  have hB := gaussianDiagonalInverseBound_threeQuarters_le hW0
  have hM (r : ℕ) (hr : r≤W^2) :
      M r≤ENNReal.ofReal (D*(W : ℝ)^6*Real.exp (-(↑r+1)/(32*(W : ℝ)))) :=
    openGapMomentBound_threeQuarters_le hC hW0 z
      (fun hr' ↦ hShort W ((le_max_left ..).trans hW) hW2 z hz r hr' hr)
  by_cases hd0 : d=0
  · subst d
    simp only [zero_add,Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one]
    refine (openEndpointMoment_one_le hW0 z (by norm_num) (by norm_num)).trans (hB.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hp : (W : ℝ)^2≤(W : ℝ)^8 := pow_le_pow_right₀ hw (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hD1 (show 0≤(W : ℝ)^8 by positivity)]
  · let k := W^2
    let q := (d-1)/(k+1)
    let s := (d-1)%(k+1)
    have hs : s≤k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hd : q*(k+1)+(s+1)=d := by
      have h := Nat.div_add_mod (d-1) (k+1)
      rw [Nat.mul_comm] at h
      change q*(k+1)+s=d-1 at h
      omega
    let α : ℝ := -(↑k+1)/(64*(W : ℝ))
    let β : ℝ := -(↑s+1)/(64*(W : ℝ))
    have hk : M k≤ENNReal.ofReal (Real.exp α) := by
      refine (hM k le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [openGapEnvelope_split_exp]
      have h := hW₂ W ((le_max_right ..).trans hW) hW0
      exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg α)).trans_eq (one_mul _)
    have hs' : M s≤ENNReal.ofReal (D*(W : ℝ)^6*Real.exp β) := by
      refine (hM s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [openGapEnvelope_split_exp]
      have hβ : Real.exp β≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hβ (Real.exp_nonneg β)).trans_eq (one_mul _)) (by positivity)
    have hL := openEndpointMoment_le_regularLayout k q s hW0 z (by norm_num : (0:ℝ)<3/4)
      (by norm_num : (3/4:ℝ)<1)
    rw [openEndpointMoment_congr_length W (congrArg (·+1) hd) _ (by omega) z (3/4)] at hL
    calc
      _ ≤ B*(M k)^q*(M s) := hL
      _ ≤ ENNReal.ofReal (15*(W : ℝ)^2)*(ENNReal.ofReal (Real.exp α))^q*
          ENNReal.ofReal (D*(W : ℝ)^6*Real.exp β) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _) q,
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hSum : (q : ℝ)*α+β=-(d : ℝ)/(64*(W : ℝ)) := by
          have hD' : (q : ℝ)*((k : ℝ)+1)+((s : ℝ)+1)=(d : ℝ) := by exact_mod_cast hd
          unfold α β
          rw [← hD']
          ring
        rw [← Real.exp_nat_mul,← hSum,Real.exp_add]
        ring

end NHBandPoisson
