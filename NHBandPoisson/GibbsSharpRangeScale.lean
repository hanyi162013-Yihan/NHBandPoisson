module

public import NHBandPoisson.RingEnergyRangeTail

/-! With at most one block per unit of bandwidth, the squared
increment bound and the score deviation both fit the sharp scale. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def gibbsSharpRangeConstant (δ B L D : ℝ) : ℝ :=
  2*(B*(48/δ)*(Real.log 2+3*L^2/δ+2*D)+L+Real.sqrt (28*D))/(2*δ/9)

theorem gibbsSharpRangeConstant_pos {δ B L D : ℝ} (hδ : 0<δ) (hB : 0≤B)
    (hL : 0≤L) (hD : 0<D) : 0<gibbsSharpRangeConstant δ B L D := by
  have h := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
  unfold gibbsSharpRangeConstant
  positivity

theorem gibbsEnergyBondBound_le_logMassScale {δ B L D : ℝ} (hδ : 0<δ)
    (hB : 0≤B) (hL : 0≤L) (hD : 0≤D) {W ℓ : ℕ} (hℓ : 0<ℓ) (hℓW : ℓ≤W)
    (hlog : 1≤Real.log ((W*ℓ:ℕ):ℝ)) :
    let u := D*Real.log ((W*ℓ:ℕ):ℝ)
    let T := gibbsIncrementEnergyThreshold ℓ δ W L u
    2*gibbsEnergyBondBound ℓ δ B W L T u≤logMassScale (gibbsSharpRangeConstant δ B L D) W ℓ := by
  dsimp only
  let X := Real.log ((W*ℓ:ℕ):ℝ)
  let t := Real.sqrt (((W*ℓ:ℕ):ℝ)*X)/W
  let c := 2*δ/9
  let U := Real.log 2+3*L^2/δ+2*D
  let T := gibbsIncrementEnergyThreshold ℓ δ W L (D*X)
  have hw₁ : (1:ℝ)≤W := by exact_mod_cast hℓ.trans_le hℓW
  have hw : (0:ℝ)<W := zero_lt_one.trans_le hw₁
  have hℓ₁ : (1:ℝ)≤ℓ := by exact_mod_cast hℓ
  have hX : 0≤X := zero_le_one.trans hlog
  have hc : 0<c := by unfold c; positivity
  have ht : 0≤t := by unfold t; positivity
  have ht₂ : t^2=(ℓ:ℝ)*(X/W) := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have hXW : X/W≤2 := by
    have h := (log_matrixSize_le_two_log_width hℓ hℓW).trans
      (show 2*Real.log (W:ℝ)≤2*(W:ℝ) by linarith [Real.log_le_sub_one_of_pos hw])
    exact (div_le_iff₀ hw).mpr (by simpa only [mul_comm] using h)
  have hlW : (ℓ:ℝ)/W≤1 := (div_le_one hw).mpr (by exact_mod_cast hℓW)
  have hl : (ℓ:ℝ)/W≤t := by
    apply (sq_le_sq₀ (by positivity) ht).mp
    rw [ht₂]
    calc
      _ ≤ (ℓ:ℝ)/W := by nlinarith only [mul_nonneg (show 0≤(ℓ:ℝ)/W by positivity) (sub_nonneg.mpr hlW)]
      _ ≤ _ := by
        rw [← mul_div_assoc,mul_comm (ℓ:ℝ) X]
        exact div_le_div_of_nonneg_right
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg ℓ)) hw.le
  have hx : X/W≤2*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hsq : (X/W)^2≤2*(X/W) := by
      nlinarith only [mul_nonneg (show 0≤X/W by positivity) (sub_nonneg.mpr hXW)]
    have hcompare : X/W≤(ℓ:ℝ)*(X/W) := le_mul_of_one_le_left (by positivity) hℓ₁
    rw [mul_pow,ht₂]
    linarith only [hsq,hcompare,show 0≤X/W by positivity]
  have hlogTwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv : (ℓ:ℝ)/(W:ℝ)^2≤(ℓ:ℝ)/W := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hw
    nlinarith only [mul_nonneg hw.le (sub_nonneg.mpr hw₁)]
  have hT : T≤(48/δ)*U*t := by
    have he : T=(48/δ)*(Real.log 2*((ℓ:ℝ)/W)+(3*L^2/δ)*((ℓ:ℝ)/(W:ℝ)^2)+D*(X/W)) := by
      unfold T gibbsIncrementEnergyThreshold
      field_simp
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold U
    calc
      _ ≤ Real.log 2*t+(3*L^2/δ)*t+D*(2*t) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl hlogTwo)
          (mul_le_mul_of_nonneg_left (hdiv.trans hl) (by positivity))) (mul_le_mul_of_nonneg_left hx hD)
      _ = _ := by ring
  have hr : Real.sqrt (28*(ℓ:ℝ)*(D*X)/W)=Real.sqrt (28*D)*t := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),ht₂]
    ring
  change 2*((B*T+L*(ℓ:ℝ)/W+Real.sqrt (28*(ℓ:ℝ)*(D*X)/W))/c)≤
    (2*(B*(48/δ)*U+L+Real.sqrt (28*D))/c)*t
  rw [hr]
  calc
    _ ≤ 2*((B*((48/δ)*U*t)+L*t+Real.sqrt (28*D)*t)/c) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hc.le
      have hL' : L*(ℓ:ℝ)/W≤L*t := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hl hL
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT hB) hL') le_rfl
    _ = _ := by ring

end NHBandPoisson
