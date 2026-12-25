module

public import NHBandPoisson.CrossoverSpatialAngularDefectConditional

/-! When a positive failure already selects the defect sector, the
angular envelope includes the empty angular set. Its normalized
conditional mass still grows by only a polynomial in the width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

def crossoverSpatialAngularFullEnvelope {l k : ℕ} (R : Finset J[l])
    (W : ℕ) (c q G : ℝ) (Y : J[l] → U[k]) : ℝ≥0∞ :=
  crossoverSpatialAngularSectorEnvelope R (crossoverCompactAngularDefectSet q
    (ginibreRingAngularIncrement Y)) W c q G Y

set_option maxHeartbeats 4000000 in
theorem exists_crossoverSpatialAngularFullEnvelope_conditional_le (k : ℕ) {c G H qMax : ℝ}
    (hc : 0 < c) (hG : 0 ≤ G) (hH : 0 < H) (hMax : 0 < qMax) :
    ∃ q A B : ℝ, 0 < q ∧ q ≤ qMax ∧ 0 < A ∧ 1 ≤ B ∧
      ∀ (l W : ℕ → ℕ), Tendsto W atTop atTop →
      (∀ᶠ n in atTop, 3 ≤ l n+1) → (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*W n) →
      ∀ᶠ n in atTop, ∀ R : Finset J[l n],
        (∫⁻ Y : J[l n] → U[k], crossoverSpatialAngularFullEnvelope R (W n) c q G Y
          ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) /
          crossoverCompactAngularTangentVolume k (l n) (W n) ≤
        ENNReal.ofReal A*(ENNReal.ofReal B)^R.card*ENNReal.ofReal ((W n:ℝ)^Fintype.card K[k]) := by
  obtain ⟨q₀,A,B,β,W₀,hq₀,hA,hB,hβ,hW₀,HS⟩ := exists_crossoverSpatialAngularSectorEnvelope_le k hc hG hH
  let q := min qMax q₀
  have hq : 0 < q := lt_min hMax hq₀
  refine ⟨q,3*A*B,B,hq,min_le_left _ _,by positivity,hB,?_⟩
  intro l W hW hL hAspect
  let w (n : ℕ) := (W n:ℝ)
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hp : Tendsto (fun n => w n*Real.exp (-(β*q)*w n)) atTop (𝓝 0) := by
    let a := β*q
    have ha : 0 < a := mul_pos hβ hq
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hw.const_mul_atTop ha)).const_mul a⁻¹
    have he (n : ℕ) : a⁻¹*((a*w n)*Real.exp (-(a*w n)))=w n*Real.exp (-a*w n) := by
      rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,neg_mul]
    simpa only [Function.comp_apply,pow_one,he,mul_zero] using h
  have hWsmall : ∀ᶠ n in atTop,
      (l n+1:ℝ)*(B*Real.exp (-β*(W n:ℝ)*q)) ≤ 1 := by
    have h := (hp.const_mul (H*B)).eventually_le_const (show (H*B)*0 < 1 by simp)
    filter_upwards [h,hAspect] with n hn hRatio
    have he : -β*(W n:ℝ)*q = -(β*q)*w n := by unfold w; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hRatio (by positivity)).trans
      ((show H*(W n:ℝ)*(B*Real.exp (-(β*q)*w n)) =
        (H*B)*(w n*Real.exp (-(β*q)*w n)) by unfold w; ring).le.trans hn)
  filter_upwards [hL,hAspect,hw.eventually_ge_atTop W₀,hWsmall] with n hLn hAn hWn hs
  intro R
  classical
  let Γ := (Finset.univ : Finset J[l n]).powerset
  let z := B*Real.exp (-β*(w n)*q)
  let μ := Measure.pi (fun _ : J[l n] => complexUnitaryHaar (Fin (k+1)))
  let Z := crossoverCompactAngularTangentVolume k (l n) (W n)
  have hz : 0 ≤ z := by unfold z; positivity
  have hSum : (∑ S ∈ Γ,z^S.card) ≤ 3 := by
    have hD := crossoverDefectSetSum_le_of_small (l n+1) hz (by simpa only [z,w,Nat.cast_succ] using hs)
    have hEq : (∑ S ∈ Γ,z^S.card) = crossoverDefectSetSum (l n+1) z+1 := by
      have hMem : ∅ ∈ Γ := Finset.mem_powerset.mpr (Finset.empty_subset _)
      simpa only [crossoverDefectSetSum,Finset.card_empty,pow_zero] using
        (Finset.sum_erase_add Γ (fun S : Finset J[l n] => z^S.card) hMem).symm
    rw [hEq]
    have he : ((l n+1:ℕ):ℝ)*z ≤ 1 := by simpa only [z,w,Nat.cast_succ] using hs
    linarith only [hD,he]
  have hDom (Y : J[l n] → U[k]) : crossoverSpatialAngularFullEnvelope R (W n) c q G Y ≤
      ∑ S ∈ Γ, crossoverSpatialAngularSectorEnvelope R S (W n) c q G Y := by
    unfold crossoverSpatialAngularFullEnvelope
    exact Finset.single_le_sum (f := fun S => crossoverSpatialAngularSectorEnvelope R S (W n) c q G Y)
      (fun _ _ => zero_le) (Finset.mem_powerset.mpr (Finset.subset_univ _))
  have h := (lintegral_mono (μ:=μ) hDom).trans
    (HS (l n) (W n) hLn hWn hAn q hq.le (min_le_right _ _) R Γ)
  apply ENNReal.div_le_of_le_mul
  calc
    _ ≤ ENNReal.ofReal (A*(w n)^Fintype.card K[k]*B^(1+R.card)*(∑ S ∈ Γ,z^S.card))*Z := h
    _ ≤ ENNReal.ofReal (A*(w n)^Fintype.card K[k]*B^(1+R.card)*3)*Z :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSum (by unfold w; positivity))) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_pow (zero_le_one.trans hB),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [pow_add,pow_one]
      unfold w
      ring

end NHBandPoisson
