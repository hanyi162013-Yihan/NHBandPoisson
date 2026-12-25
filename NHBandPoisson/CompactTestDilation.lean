module

public import NHBandPoisson.PoissonUnfoldedRingMeanLimit
public import NHBandPoisson.PoissonProduct

/-! Small dilations change compact spectral tests by a small multiple
of a fixed compact test. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_compactTest_dilation_bound {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 1)) {f : ℂ → ℝ}
    (hf : Continuous f) (hF : HasCompactSupport f) :
    ∃ b : ℂ → ℝ, Continuous b ∧ HasCompactSupport b ∧ (∀ w,0≤b w) ∧ (∀ w,b w≤1) ∧
      ∀ ε>0, ∀ᶠ a in l, ∀ w, |f ((r a:ℂ)*w)-f w|≤ε*b w := by
  obtain ⟨R,hR,hSupp⟩ := hF.isBounded.subset_ball_lt 0 (0:ℂ)
  let b (w : ℂ) := max 0 (min 1 (2*R+1-‖w‖))
  have hB : Continuous b := by unfold b; fun_prop
  have hB₀ (w : ℂ) : 0≤b w := le_max_left _ _
  have hB₁ (w : ℂ) : b w≤1 := max_le (by norm_num) (min_le_left _ _)
  have hBC : HasCompactSupport b := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:ℂ) (2*R+1)) isClosed_closedBall
    intro w hw
    have hN : 2*R+1<‖w‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hw
    unfold b
    rw [min_eq_right (by linarith),max_eq_left (by linarith)]
  have hFzero (w : ℂ) (hw : R≤‖w‖) : f w=0 := by
    by_contra hn
    have h := hSupp (subset_tsupport _ (Function.mem_support.mpr hn))
    have h' : ‖w‖<R := by simpa only [mem_ball,dist_zero_right] using h
    linarith
  refine ⟨b,hB,hBC,hB₀,hB₁,?_⟩
  intro ε hε
  let K := closedBall (0:ℂ) (4*R)
  have hu := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0:ℂ) (4*R)).uniformContinuousOn_of_continuous
    (hf.continuousOn (s := K)))
  obtain ⟨δ,hδ,hUC⟩ := hu ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hr) (δ/(2*R+1)) (by positivity),
    (tendsto_order.mp hr).1 (1/2) (by norm_num),(tendsto_order.mp hr).2 2 (by norm_num)]
    with a hClose hLo hHi
  intro w
  have ha₀ : 0<r a := by linarith
  have hNrm : ‖(r a:ℂ)*w‖=r a*‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha₀]
  by_cases hw : ‖w‖≤2*R
  · have hb : b w=1 := by unfold b; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    have hwK : w∈K := by rw [mem_closedBall,dist_zero_right]; linarith
    have hrwK : (r a:ℂ)*w∈K := by
      rw [mem_closedBall,dist_zero_right,hNrm]
      nlinarith only [hHi,hw,norm_nonneg w,mul_nonneg (sub_nonneg.mpr hHi.le) (norm_nonneg w),hR]
    have hd : dist ((r a:ℂ)*w) w = |r a-1| * ‖w‖ := by
      rw [dist_eq_norm,show ((r a:ℂ)*w-w)=((r a-1:ℝ):ℂ)*w by push_cast; ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hc : |r a-1|<δ/(2*R+1) := by simpa only [Real.dist_eq] using hClose
    have hδw : dist ((r a:ℂ)*w) w<δ := by
      rw [hd]
      have h := (lt_div_iff₀ (show 0<2*R+1 by positivity)).mp hc
      nlinarith only [h,abs_nonneg (r a-1),
        mul_nonneg (abs_nonneg (r a-1)) (sub_nonneg.mpr hw)]
    rw [hb,mul_one]
    exact (by simpa only [Real.dist_eq] using hUC _ hrwK _ hwK hδw : |f ((r a:ℂ)*w)-f w|<ε).le
  · have hw' : 2*R<‖w‖ := lt_of_not_ge hw
    have hrw : R≤‖(r a:ℂ)*w‖ := by
      rw [hNrm]
      nlinarith only [hw',mul_nonneg (sub_nonneg.mpr hLo.le) (norm_nonneg w)]
    rw [hFzero _ hrw,hFzero _ (by linarith),sub_zero,abs_zero]
    exact mul_nonneg hε.le (hB₀ _)

end NHBandPoisson
