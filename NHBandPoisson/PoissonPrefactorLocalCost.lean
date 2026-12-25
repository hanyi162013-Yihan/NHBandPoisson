module

public import NHBandPoisson.PoissonPrefactorLocalStatement

/-! Cost of finding good exterior cuts at a fixed precision. Each bad row
provides exponential decay in W, so a fixed number of rows pays for the
two boundary fluxes even if the exterior table is arbitrary. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Topology

namespace NHBandPoisson

variable {W : ℕ}

theorem probeFixedBuffer_log_absorb (A : ℝ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ W : ℕ in atTop, A*Real.log W ≤ c*(W:ℝ) := by
  have h := ((isLittleO_log_rpow_atTop (r:=1) zero_lt_one).const_mul_left A).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with W hW
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Nat.cast_nonneg W : (0:ℝ) ≤ W)]
      using hW)

private theorem probeFixedBuffer_ratio_log (hW : (2:ℝ) ≤ W) (D : ℝ) (hD : 0≤D)
    (hl : 1≤Real.log W) :
    Real.log (Real.exp (2*D)*(1+3*(W:ℝ)) / probeBufferUnit W D) + Real.log 8 ≤
      (60+5*D)*Real.log W := by
  let w := (W:ℝ)
  have hw : 0<w := by linarith
  have h1 : Real.log (1+3*w) ≤ 4+Real.log w := by
    refine (Real.log_le_log (by positivity) (show 1+3*w≤4*w by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hw.ne']
    exact add_le_add (Real.log_le_self (by norm_num)) le_rfl
  have h2 : Real.log (w+1) ≤ 2+Real.log w := by
    refine (Real.log_le_log (by positivity) (show w+1≤2*w by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hw.ne']
    exact add_le_add (Real.log_le_self (by norm_num)) le_rfl
  have h3 := Real.log_le_self (by norm_num : (0:ℝ)≤3)
  have h4 := mul_le_mul_of_nonneg_left hl hD
  unfold probeBufferUnit probeBufferBase
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_div (by positivity) (by positivity),Real.log_one,
      Real.log_div (by positivity) (by positivity),Real.log_exp]
  push_cast
  unfold w at *
  linarith only [h1,h2,h3,h4,hl,Real.log_le_self (by norm_num : (0:ℝ)≤8)]

theorem exists_probeFixedBuffer_scale (D : ℝ) (hD : 0≤D) {s : ℝ} (hs : 0<s) :
    ∃ U : ℕ, 5 ≤ growingDensityPinnedBufferLength U ∧
      ∀ᶠ W : ℕ in atTop, ∀ m : ℕ, growingDensityPinnedBufferLength U ≤ m+3 →
        probeBufferPenalty W D s m ≤ Real.exp (-(W:ℝ)) := by
  let B := ⌈288/s^2⌉₊+5
  have hB : growingDensityPinnedBufferLength (B^2)=B := by
    unfold growingDensityPinnedBufferLength
    rw [← Real.sqrt_eq_rpow,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),Nat.floor_natCast]
  refine ⟨B^2,by rw [hB]; unfold B; omega,?_⟩
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1,
    probeFixedBuffer_log_absorb (60+5*D) (show 0<s^2/32 by positivity)]
    with W hW hl hCost m hm
  rw [hB] at hm
  have hm' : 288/s^2 ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold B at hm; omega))
  have hGain := (div_le_iff₀ (by positivity : 0<s^2)).mp hm'
  let w : ℝ := W
  have hw : 0<w := zero_lt_two.trans_le hW
  let A := Real.exp (2*D)*(1+3*w)
  let P := probeBufferUnit W D
  have hA : 0<A := by unfold A; positivity
  have hP : 0<P := by
    have hw' : (0:ℝ)<W := hw
    unfold P probeBufferUnit probeBufferBase
    positivity
  have hRatio : A^m/probeBufferDenom W D m =
      Real.exp (8*w + (m:ℝ)*Real.log (A/P)) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (div_pos hA hP)]
    unfold probeBufferDenom
    rw [Real.exp_neg]
    change A^m/((Real.exp (8*w))⁻¹*P^m)=_
    rw [div_pow]
    field_simp
  have hPower : (8*Real.exp (-w*s^2/16))^m =
      Real.exp ((m:ℝ)*(Real.log 8 + -w*s^2/16)) := by
    rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8)]
  have hLog : Real.log (A/P) + Real.log 8 ≤ s^2/32*w :=
    (probeFixedBuffer_ratio_log hW D hD hl).trans hCost
  change (A^m/probeBufferDenom W D m)*(8*Real.exp (-w*s^2/16))^m ≤ Real.exp (-w)
  rw [hRatio,hPower,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg m : (0:ℝ)≤m),
    mul_le_mul_of_nonneg_right hGain hw.le]

end NHBandPoisson
