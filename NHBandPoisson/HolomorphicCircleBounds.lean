module

public import Mathlib.Analysis.Complex.MeanValue

/-! Cauchy bounds for squared moduli on an interior disk, in terms of
an enclosing circular mean. -/

@[expose] public section

open Metric Set Real

namespace NHBandPoisson

theorem circleAverage_sq_le_average_sq {g : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hr : 0≤r) (hg : ContinuousOn g (sphere z r)) :
    (circleAverage g z r)^2≤circleAverage (fun w ↦ g w^2) z r := by
  let M := circleAverage g z r
  have h₂ : CircleIntegrable (fun w ↦ g w^2) z r := (hg.pow 2).circleIntegrable hr
  have h₁ : CircleIntegrable (fun w ↦ (2*M)*g w) z r := (continuousOn_const.mul hg).circleIntegrable hr
  have hC : CircleIntegrable (fun _ : ℂ ↦ M^2) z r := (continuousOn_const (c := M^2)).circleIntegrable hr
  have hN : 0≤circleAverage (fun w ↦ (g w-M)^2) z r :=
    circleAverage_nonneg_of_nonneg (fun _ _ ↦ sq_nonneg _)
  have he (w : ℂ) : (g w-M)^2=g w^2-(2*M)*g w+M^2 := by ring
  simp_rw [he] at hN
  let U (w : ℂ) := g w^2
  let V (w : ℂ) := (2*M)*g w
  change 0≤circleAverage (fun w ↦ (U-V) w+M^2) z r at hN
  have hUV : CircleIntegrable (U-V) z r := h₂.sub h₁
  have hU : CircleIntegrable U z r := h₂
  have hV : CircleIntegrable V z r := h₁
  rw [circleAverage_fun_add hUV hC,circleAverage_sub hU hV] at hN
  change 0≤circleAverage (fun w ↦ g w^2) z r-circleAverage (fun w ↦ (2*M)*g w) z r+
    circleAverage (fun _ : ℂ ↦ M^2) z r at hN
  rw [
    show (fun w ↦ (2*M)*g w)=fun w ↦ (2*M) • g w from rfl,circleAverage_fun_smul,circleAverage_const] at hN
  change 0≤circleAverage (fun w ↦ g w^2) z r-(2*M)*M+M^2 at hN
  change M^2≤_
  nlinarith only [hN]

set_option maxHeartbeats 600000 in
theorem holomorphic_sq_variation_le_circleAverage {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R r : ℝ} (hR : 0<R) (hr : 3*R/4≤r) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    ‖f 0‖^2≤circleAverage (fun w ↦ ‖f w‖^2) 0 r ∧
    ‖f ζ‖^2≤9*circleAverage (fun w ↦ ‖f w‖^2) 0 r ∧
    |‖f ζ‖^2-‖f 0‖^2|≤16*(‖ζ‖/R)*circleAverage (fun w ↦ ‖f w‖^2) 0 r := by
  let M := circleAverage (fun w ↦ ‖f w‖) 0 r
  let Q := circleAverage (fun w ↦ ‖f w‖^2) 0 r
  have hr₀ : 0<r := by linarith
  have hζr : ‖ζ‖<r := by linarith
  have hM : 0≤M := circleAverage_nonneg_of_nonneg (fun w _ ↦ norm_nonneg (f w))
  have hMQ : M^2≤Q :=
    circleAverage_sq_le_average_sq hr₀.le hf.continuous.norm.continuousOn
  have hfc : DiffContOnCl ℂ f (ball 0 |r|) := ⟨hf.differentiableOn,hf.continuous.continuousOn⟩
  have hC : ‖f 0‖≤M := by
    have hAvg : circleAverage f 0 r=f 0 := hfc.circleAverage
    rw [← hAvg]
    exact norm_circleAverage_le_circleAverage_norm
  let G (w : ℂ) := w/(w-ζ)*f w
  have hdom (w : ℂ) (hw : w∈sphere (0:ℂ) r) : w-ζ≠0 := by
    have hw' : ‖w‖=r := by simpa [mem_sphere,dist_zero_right] using hw
    exact sub_ne_zero.mpr (fun h ↦ hζr.ne ((congrArg norm h).symm.trans hw'))
  have hGc : ContinuousOn G (sphere 0 r) :=
    (continuous_id.continuousOn.div ((continuous_id.sub continuous_const).continuousOn) hdom).mul
      hf.continuous.continuousOn
  have hGi := hGc.circleIntegrable hr₀.le
  have hFi := hf.continuous.continuousOn.circleIntegrable (c := (0:ℂ)) hr₀.le
  have hRep : circleAverage G 0 r=f ζ := by
    have hζb : ζ∈ball (0:ℂ) |r| := by simpa [mem_ball,dist_zero_right,abs_of_pos hr₀] using hζr
    simpa only [G,sub_zero,smul_eq_mul] using hfc.circleAverage_smul_div hζb
  have hDenom (w : ℂ) (hw : w∈sphere (0:ℂ) |r|) :
      ‖w‖=r ∧ r-‖ζ‖≤‖w-ζ‖ := by
    have hw' : ‖w‖=r := by simpa [mem_sphere,dist_zero_right,abs_of_pos hr₀] using hw
    exact ⟨hw',by simpa [hw'] using norm_sub_norm_le w ζ⟩
  have hZ : ‖f ζ‖≤3*M := by
    have hGnorm : CircleIntegrable (fun w ↦ ‖G w‖) 0 r := hGc.norm.circleIntegrable hr₀.le
    have h3 : CircleIntegrable (fun w ↦ (3:ℝ)*‖f w‖) 0 r :=
      (continuous_const.mul hf.continuous.norm).continuousOn.circleIntegrable hr₀.le
    calc
      ‖f ζ‖=‖circleAverage G 0 r‖ := by rw [hRep]
      _ ≤ circleAverage (fun w ↦ ‖G w‖) 0 r := norm_circleAverage_le_circleAverage_norm
      _ ≤ circleAverage (fun w ↦ (3:ℝ)*‖f w‖) 0 r := by
        apply circleAverage_mono hGnorm h3
        intro w hw
        obtain ⟨hwr,hLower⟩ := hDenom w hw
        have hp : 0<‖w-ζ‖ := by linarith
        simp only [G,norm_mul,norm_div,hwr]
        apply mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (norm_nonneg _)
      _ = 3*M := circleAverage_fun_smul (a := (3:ℝ))
  have hDiff : ‖f ζ-f 0‖≤(4*(‖ζ‖/R))*M := by
    let H (w : ℂ) := G w-f w
    have hRepH : circleAverage H 0 r=f ζ-f 0 := by
      rw [show H=(fun w ↦ G w-f w) from rfl,circleAverage_fun_sub hGi hFi,hRep,hfc.circleAverage]
    have hH : CircleIntegrable (fun w ↦ ‖H w‖) 0 r :=
      (hGc.sub hf.continuous.continuousOn).norm.circleIntegrable hr₀.le
    have h4 : CircleIntegrable (fun w ↦ (4*(‖ζ‖/R))*‖f w‖) 0 r :=
      (continuous_const.mul hf.continuous.norm).continuousOn.circleIntegrable hr₀.le
    calc
      ‖f ζ-f 0‖=‖circleAverage H 0 r‖ := by rw [hRepH]
      _ ≤ circleAverage (fun w ↦ ‖H w‖) 0 r := norm_circleAverage_le_circleAverage_norm
      _ ≤ circleAverage (fun w ↦ (4*(‖ζ‖/R))*‖f w‖) 0 r := by
        apply circleAverage_mono hH h4
        intro w hw
        obtain ⟨_,hLower⟩ := hDenom w hw
        have hp : 0<‖w-ζ‖ := by linarith
        have he : H w=ζ/(w-ζ)*f w := by
          unfold H G
          field_simp [norm_pos_iff.mp hp]
          ring
        rw [he,norm_mul,norm_div]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          ‖ζ‖/‖w-ζ‖≤‖ζ‖/(R/4) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)
          _ = _ := by ring
      _ = _ := circleAverage_fun_smul (a := (4*(‖ζ‖/R)))
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hC 2).trans hMQ,?_,?_⟩
  · refine (pow_le_pow_left₀ (norm_nonneg _) hZ 2).trans ?_
    rw [mul_pow,show (3:ℝ)^2=9 by norm_num]
    exact mul_le_mul_of_nonneg_left hMQ (by positivity)
  · have he : |‖f ζ‖^2-‖f 0‖^2|=|‖f ζ‖-‖f 0‖| *(‖f ζ‖+‖f 0‖) := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0≤‖f ζ‖+‖f 0‖),mul_comm]
    rw [he]
    calc
      _ ≤ ((4*(‖ζ‖/R))*M)*(4*M) :=
        mul_le_mul ((abs_norm_sub_norm_le _ _).trans hDiff) (by linarith) (by positivity) (by positivity)
      _ = (16*(‖ζ‖/R))*M^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMQ (by positivity)

end NHBandPoisson
