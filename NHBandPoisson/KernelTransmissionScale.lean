module

public import NHBandPoisson.KernelTransmissionSeed
public import NHBandPoisson.PathBoundarySums

/-! The cubic bulk error is negligible compared with the transmission
exponent as the width tends to infinity. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

noncomputable def kernelTransmissionBulkFloor (δ : ℝ) (W : ℕ) : ℝ :=
  (1000/δ)*kernelScoreSeedThreshold W+9/(8*δ*(W : ℝ))

theorem kernelScoreSeedThreshold_nonneg (W : ℕ) : 0≤kernelScoreSeedThreshold W := by
  unfold kernelScoreSeedThreshold
  positivity

theorem kernelTransmissionBulkFloor_nonneg {δ : ℝ} (hδ : 0<δ) (W : ℕ) :
    0≤kernelTransmissionBulkFloor δ W := by
  unfold kernelTransmissionBulkFloor
  positivity [kernelScoreSeedThreshold_nonneg W]

private theorem tendsto_logQuadraticCube_div_width :
    Tendsto (fun W : ℕ ↦ (Real.log (4*(W : ℝ)^2))^3/(W : ℝ)) atTop (𝓝 0) := by
  have hC : Tendsto (fun W : ℕ ↦ 2*(W : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1/2) 0 3 (by norm_num)).comp hC
  have h' : Tendsto (fun W : ℕ ↦ (Real.log (2*(W : ℝ)))^3/(W : ℝ)) atTop (𝓝 0) := by
    convert h using 1
    funext W
    dsimp only [Function.comp_apply]
    rw [show (1/2 : ℝ)*(2*(W : ℝ))+0 = W by ring]
  have h8 := h'.const_mul (8 : ℝ)
  simp only [mul_zero] at h8
  refine h8.congr' (Filter.Eventually.of_forall fun W ↦ ?_)
  change 8*((Real.log (2*(W : ℝ)))^3/(W : ℝ))=(Real.log (4*(W : ℝ)^2))^3/(W : ℝ)
  rw [show 4*(W : ℝ)^2=(2*(W : ℝ))^2 by ring,Real.log_pow]
  push_cast
  ring

private theorem tendsto_width_mul_scoreRoot_cube :
    Tendsto (fun W : ℕ ↦ (W : ℝ)*(Real.sqrt (44*Real.log (4*(W : ℝ)^2)/(W : ℝ)))^3)
      atTop (𝓝 0) := by
  have hC := tendsto_logQuadraticCube_div_width.const_mul ((44 : ℝ)^3)
  simp only [mul_zero] at hC
  have hR := (Real.continuous_sqrt.continuousAt.tendsto.comp hC)
  rw [Real.sqrt_zero] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with W hW
  have hWp : (0 : ℝ)<W := by exact_mod_cast hW
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hLog : 0≤Real.log (4*(W : ℝ)^2) := Real.log_nonneg (by
    linarith only [one_le_pow₀ (n := 2) hW1])
  let b := 44*Real.log (4*(W : ℝ)^2)/(W : ℝ)
  let x := (W : ℝ)*(Real.sqrt b)^3
  have hb : 0≤b := by unfold b; positivity
  have hx : 0≤x := by unfold x; positivity
  change Real.sqrt (44^3*(Real.log (4*(W : ℝ)^2)^3/(W : ℝ))) = x
  have hSq : x^2=44^3*(Real.log (4*(W : ℝ)^2)^3/(W : ℝ)) := by
    unfold x
    rw [mul_pow,← pow_mul,show (3 : ℕ)*2=2*3 from rfl,pow_mul,Real.sq_sqrt hb]
    unfold b
    field_simp [hWp.ne']
  rw [← hSq,Real.sqrt_sq_eq_abs,abs_of_nonneg hx]

/-- Multiplying the cube of the profile floor by the width still gives
a vanishing quantity. -/
theorem tendsto_width_mul_kernelTransmissionBulkFloor_cube {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun W : ℕ ↦ (W : ℝ)*(kernelTransmissionBulkFloor δ W)^3) atTop (𝓝 0) := by
  let c : ℝ := 1000/δ
  let a : ℝ := 17*c+9/(8*δ)
  have hc : 0≤c := by unfold c; positivity
  have ha : 0≤a := by unfold a; positivity
  have he (W : ℕ) : kernelTransmissionBulkFloor δ W =
      a/(W : ℝ)+c*Real.sqrt (44*Real.log (4*(W : ℝ)^2)/(W : ℝ)) := by
    unfold kernelTransmissionBulkFloor kernelScoreSeedThreshold a c
    simp only [mul_div_assoc,div_mul_eq_mul_div,add_div]
    ring
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hW : Tendsto (fun W : ℕ ↦ (W : ℝ)^2) atTop atTop := by
    simpa only [pow_two] using hCast.atTop_mul_atTop₀ hCast
  have hA : Tendsto (fun W : ℕ ↦ (4*a^3)/((W : ℝ)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hW
  have hC := tendsto_width_mul_scoreRoot_cube.const_mul (4*c^3)
  simp only [mul_zero] at hC
  have H := hA.add hC
  simp only [add_zero] at H
  refine squeeze_zero' (Filter.Eventually.of_forall fun W ↦
    mul_nonneg (by positivity) (pow_nonneg (kernelTransmissionBulkFloor_nonneg hδ W) _)) ?_ H
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with W hW
  have hWp : (0 : ℝ)<W := by exact_mod_cast hW
  rw [he]
  have hnonA : 0≤a/(W : ℝ) := div_nonneg ha hWp.le
  have hnonC : 0≤c*Real.sqrt (44*Real.log (4*(W : ℝ)^2)/(W : ℝ)) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_cube_le_four_mul_sum_cube hnonA hnonC) hWp.le).trans_eq ?_
  field_simp [hWp.ne']

theorem kernelTransmissionBulkFloor_eventually_le {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ W : ℕ in atTop, kernelTransmissionBulkFloor δ W≤ε := by
  have h := (tendsto_width_mul_kernelTransmissionBulkFloor_cube hδ).eventually
    (Iio_mem_nhds (show 0<ε^3 by positivity))
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with W hW h1
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast h1
  have hF := kernelTransmissionBulkFloor_nonneg hδ W
  have hBound := (le_mul_of_one_le_left (pow_nonneg hF 3) hW1).trans_lt hW
  by_contra! hLarge
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hLarge.le 3)) hBound

end NHBandPoisson
