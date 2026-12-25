module

public import NHBandPoisson.CrossoverCharacteristicLinearCancellation

/-! Quadratic block remainder bounds give a quantitative decoupling
estimate for characteristic marks at the critical diffusion scale. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem exists_norm_integral_characteristic_block_covariance_le
    (μ : Measure X) [IsProbabilityMeasure μ] (w A B : X→ℝ)
    (hw : Integrable w μ) (hw₂ : Integrable (fun x ↦ (w x)^2) μ)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA₀ : ∀ x,0≤A x) (hB₀ : ∀ x,0≤B x)
    (hWB : Integrable (fun x ↦ |w x| * B x) μ)
    (hWA : Integrable (fun x ↦ (w x)^2*A x) μ)
    (hW₀ : ∫ x,w x ∂μ=0) :
    ∃ D>0,∀ {t α : ℝ},0<t → t≤1 → ∀ (V Y : X→E) (v : E),
      Integrable V μ → AEStronglyMeasurable Y μ →
      (∀ x,‖Y x‖≤Real.sqrt t*A x) → (∀ x,‖V x-v-Y x‖≤t*B x) →
      (∫ x,(w x:ℂ) • Y x ∂μ)=0 →
      let c x := Complex.exp (Complex.I*(↑(α*w x):ℂ))
      ‖(∫ x,c x • V x ∂μ)-(∫ x,c x ∂μ) • (∫ x,V x ∂μ)‖≤
        D*(|α| * t+α^2*Real.sqrt t) := by
  let M₁ := ∫ x,|w x| * B x ∂μ
  let M₂ := ∫ x,(w x)^2*A x ∂μ
  let M₃ := ∫ x,(w x)^2 ∂μ
  let M₄ := ∫ x,A x+B x ∂μ
  have hM₁ : 0≤M₁ := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hB₀ x)
  have hM₂ : 0≤M₂ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hA₀ x)
  have hM₃ : 0≤M₃ := integral_nonneg fun _ ↦ sq_nonneg _
  have hM₄ : 0≤M₄ := integral_nonneg fun x ↦ add_nonneg (hA₀ x) (hB₀ x)
  let D := 1+M₁+3*M₂+3*M₃*M₄
  have hD : 0<D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro t α ht ht₁ V Y v hV hYM hY hR hCross c
  let s := Real.sqrt t
  have hs : 0≤s := Real.sqrt_nonneg _
  have hts : t≤s := (Real.le_sqrt ht.le ht.le).mpr (by nlinarith)
  have hYI : Integrable Y μ := (hA.const_mul s).mono' hYM (ae_of_all _ hY)
  have hRY : Integrable (fun x ↦ V x-v-Y x) μ := (hV.sub (integrable_const v)).sub hYI
  have hVd : Integrable (fun x ↦ V x-v) μ := hV.sub (integrable_const v)
  let a (x : X) := α*w x
  have ha : Integrable a μ := hw.const_mul α
  have ha₂ : Integrable (fun x ↦ (a x)^2) μ := by
    simpa only [a,mul_pow] using hw₂.const_mul (α^2)
  have hErr : Integrable (fun x ↦ |a x| * ‖V x-v-Y x‖) μ := by
    have hM := ha.abs.aestronglyMeasurable.mul hRY.norm.aestronglyMeasurable
    refine (hWB.const_mul (|α| * t)).mono' hM (ae_of_all _ fun x ↦ ?_)
    change ‖|a x| * ‖V x-v-Y x‖‖≤_
    rw [Real.norm_of_nonneg (by positivity),show a x=α*w x from rfl,abs_mul]
    calc
      _ ≤ (|α| * |w x|)*(t*B x) := mul_le_mul_of_nonneg_left (hR x) (by positivity)
      _ = _ := by ring
  have hSec : Integrable (fun x ↦ 3*(a x)^2*‖Y x‖) μ := by
    have hM := (ha₂.const_mul 3).aestronglyMeasurable.mul hYI.norm.aestronglyMeasurable
    refine (hWA.const_mul (3*α^2*s)).mono' hM (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity),show a x=α*w x from rfl,mul_pow]
    calc
      _ ≤ 3*(α^2*(w x)^2)*(s*A x) := mul_le_mul_of_nonneg_left (hY x) (by positivity)
      _ = _ := by ring
  have hLin : Integrable (fun x ↦ (Complex.I*(a x:ℂ)) • Y x) μ := by
    have hC : Integrable (fun x ↦ Complex.I*(a x:ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp ha).const_mul _
    have hM := hC.aestronglyMeasurable.smul hYM
    refine ((hA.add hWA).const_mul (|α| * s)).mono' hM (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,show a x=α*w x from rfl,abs_mul]
    have hW : |w x|≤1+(w x)^2 := by nlinarith only [sq_nonneg (|w x|-1/2),sq_abs (w x)]
    calc
      _ ≤ (|α| * |w x|)*(s*A x) := mul_le_mul_of_nonneg_left (hY x) (by positivity)
      _ ≤ (|α| * (1+(w x)^2))*(s*A x) := by gcongr; exact mul_nonneg hs (hA₀ x)
      _ = _ := by
        change (|α| * (1+(w x)^2))*(s*A x)=(|α| * s)*(A x+(w x)^2*A x)
        ring
  have hLin₀ : (∫ x,(Complex.I*(a x:ℂ)) • Y x ∂μ)=0 := by
    simp only [a,Complex.ofReal_mul,← smul_smul,integral_smul,hCross,smul_zero]
  have ha₀ : ∫ x,a x ∂μ=0 := by simp only [a,integral_const_mul,hW₀,mul_zero]
  have hCov := norm_integral_characteristic_smul_sub_product_le_of_linear μ a V Y v
    ha ha₂ hV hYI hErr hSec hLin ha₀ hLin₀
  have hR₁ : (∫ x,|a x| * ‖V x-v-Y x‖ ∂μ)≤(|α| * t)*M₁ := by
    rw [← integral_const_mul]
    apply integral_mono hErr (hWB.const_mul _)
    intro x
    change |a x| * ‖V x-v-Y x‖ ≤ (|α| * t)*(|w x| * B x)
    rw [show a x=α*w x from rfl,abs_mul]
    calc
      _ ≤ (|α| * |w x|)*(t*B x) := mul_le_mul_of_nonneg_left (hR x) (by positivity)
      _ = _ := by ring
  have hR₂ : (∫ x,3*(a x)^2*‖Y x‖ ∂μ)≤(3*α^2*s)*M₂ := by
    rw [← integral_const_mul]
    apply integral_mono hSec (hWA.const_mul _)
    intro x
    change 3*(a x)^2*‖Y x‖≤(3*α^2*s)*((w x)^2*A x)
    rw [show a x=α*w x from rfl,mul_pow]
    calc
      _ ≤ 3*(α^2*(w x)^2)*(s*A x) := mul_le_mul_of_nonneg_left (hY x) (by positivity)
      _ = _ := by ring
  have hR₃ : (∫ x,3*(a x)^2 ∂μ)=(3*α^2)*M₃ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp only [a]; ring
  have hR₄ : (∫ x,‖V x-v‖ ∂μ)≤s*M₄ := by
    rw [← integral_const_mul]
    apply integral_mono hVd.norm ((hA.add hB).const_mul _)
    intro x
    calc
      _ ≤ ‖V x-v-Y x‖+‖Y x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (V x-v-Y x) (Y x)
      _ ≤ t*B x+s*A x := add_le_add (hR x) (hY x)
      _ ≤ s*B x+s*A x := by gcongr; exact hB₀ x
      _ = _ := by change s*B x+s*A x=s*(A x+B x); ring
  have hR₃₄ : (∫ x,3*(a x)^2 ∂μ)*(∫ x,‖V x-v‖ ∂μ) ≤ (3*α^2*M₃)*(s*M₄) := by
    rw [hR₃]
    exact mul_le_mul_of_nonneg_left hR₄ (by positivity)
  have hOne : M₁≤D := by unfold D; nlinarith only [hM₂,mul_nonneg hM₃ hM₄]
  have hTwo : 3*M₂+3*M₃*M₄≤D := by unfold D; linarith only [hM₁]
  calc
    _ ≤ (|α| * t)*M₁+(3*α^2*s)*M₂+(3*α^2*M₃)*(s*M₄) :=
      hCov.trans (add_le_add (add_le_add hR₁ hR₂) hR₃₄)
    _ = M₁*(|α| * t)+(3*M₂+3*M₃*M₄)*(α^2*s) := by ring
    _ ≤ D*(|α| * t)+D*(α^2*s) :=
      add_le_add (mul_le_mul_of_nonneg_right hOne (by positivity))
        (mul_le_mul_of_nonneg_right hTwo (by positivity))
    _ = _ := by rw [mul_add]

end NHBandPoisson
