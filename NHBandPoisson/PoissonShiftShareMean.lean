module

public import NHBandPoisson.PoissonShiftShareEvent
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrate the exponential tail of the rescaled missing share.
The restriction on the marked block leaves a bounded end layer. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_probeMatrixShare_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (r : Fin (n+1)),
      r.val + 2*d + 3 ≤ n → (n:ℝ) ≤ ((k:ℝ)+2)^2 → ∀ z ∈ bulk δ,
        (∫⁻ A, ENNReal.ofReal (((k:ℝ)+2) * probeMatrixShare (r,0) z A)
          ∂openMatrixLaw (k+2) (n+1)) ≤ ENNReal.ofReal C := by
  obtain ⟨d,c,η,W₀,hc,hη,_,h⟩ := exists_probeShare_branch_tail hδ hδ'
  let B := 4 * (1 + 16 / c)^2
  let a := -c / 8
  have ha : a < 0 := by unfold a; linarith
  have hB : 0 < B := by unfold B; positivity
  have hi : IntegrableOn (fun t : ℝ ↦ B * Real.exp (a*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  have hAt : Tendsto (fun k : ℕ ↦ (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hSize : Tendsto (fun w : ℝ ↦ w^2*(2*Real.exp (-η*w))) atTop (𝓝 0) := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 η hη).const_mul 2
    simpa only [mul_zero, Real.rpow_two, mul_left_comm (2:ℝ)] using he
  refine ⟨d,B * (-1 / a),mul_pos hB (div_pos_of_neg_of_neg (by norm_num) ha),?_⟩
  filter_upwards [hAt.eventually (eventually_ge_atTop W₀),hAt.eventually (eventually_ge_atTop (12/δ)),
    hAt.eventually (hSize.eventually_lt_const (by positivity : 0 < c/6))] with k hw hw' hs
  intro n r hr hn z hz
  let i : Site (k+2) (n+1) := (r,0)
  let W := (k:ℝ)+2
  let Y (A : BandMatrix (k+2) (n+1)) := W * probeMatrixShare i z A
  have hY : Measurable Y := (measurable_probeMatrixShare i z).const_mul W
  have hW : 0 < W := by unfold W; positivity
  have hY₀ (A : BandMatrix (k+2) (n+1)) : 0 ≤ Y A :=
    mul_nonneg hW.le (growingDensityPinShare_pinned_mem_Ioc _ _ _).1.le
  have hq : ‖z‖ ^ 2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hWide : 12 ≤ δ * W := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw'
  have hSmall : (n:ℝ) * (2 * Real.exp (-η*W)) ≤ c/6 :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans hs.le
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hY₀) hY.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (B * Real.exp (a*t)) := by
      apply lintegral_mono
      intro t
      have hb := h r hr z hq k hw hSmall (t/W)
      have ht := probeMatrixShare_tail_of_branches k z r hδ hq hWide hb
      have he : {A | t/W < probeMatrixShare i z A} = {A | t < Y A} := by
        ext A
        rw [mem_ofPred,div_lt_iff₀ hW,mul_comm]
        rfl
      change openMatrixLaw (k+2) (n+1) {A | t < Y A} ≤ _
      rw [← he]
      apply ht.trans_eq
      rw [show (k:ℝ)+2 = W from rfl,mul_div_cancel₀ t hW.ne',
        show -c*t/8 = a*t by unfold a; ring]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ ↦ by positivity)),
        integral_const_mul,integral_exp_mul_Ioi ha,mul_zero,Real.exp_zero]

end NHBandPoisson

