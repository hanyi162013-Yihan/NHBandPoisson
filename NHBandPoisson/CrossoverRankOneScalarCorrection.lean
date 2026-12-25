module

public import NHBandPoisson.CrossoverPinnedClippedScalarTilt
public import NHBandPoisson.CrossoverRankOneRegularAngularEnvelope
public import NHBandPoisson.CrossoverScalarLikelihoodVolume

/-! The positive and angular log likelihoods after removing the
quadratic Gaussian action on the regular rank-one chart. -/

@[expose] public noncomputable section

open Asymptotics Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

def crossoverRankOnePositiveScalarCorrection {L : ℕ} (q W : ℝ) (b : Fin L → ℝ) : ℝ :=
  -W*(∑ i, (crossoverScalarFrameStepEnergy q (b ((finRotate L).symm i)) (b i)-
    crossoverScalarActionQuadratic q (b ((finRotate L).symm i)) (b i)))

def crossoverRankOneAngularScalarCorrection {L : ℕ} (q W : ℝ) (y : Fin L → ℝ) : ℂ :=
  ∑ i, (crossoverRankOneAngularLogWeight W q (crossoverRankOneAngularFactor
    (y ((finRotate L).symm i)) (y i))+
    (W:ℂ)*(crossoverScalarActionQuadratic q (y ((finRotate L).symm i)) (y i):ℂ))

theorem measurable_crossoverRankOnePositiveScalarCorrection {L : ℕ} (q W : ℝ) :
    Measurable (crossoverRankOnePositiveScalarCorrection (L:=L) q W) := by
  unfold crossoverRankOnePositiveScalarCorrection crossoverScalarFrameStepEnergy localEnergy
    ratioEnergy neighborhoodRatio crossoverScalarActionQuadratic
  fun_prop

theorem measurable_crossoverRankOneAngularScalarCorrection {L : ℕ} (q W : ℝ) :
    Measurable (crossoverRankOneAngularScalarCorrection (L:=L) q W) := by
  unfold crossoverRankOneAngularScalarCorrection
  apply Finset.measurable_sum
  intro i _
  let p (y : Fin L → ℝ) := y ((finRotate L).symm i)
  let x (y : Fin L → ℝ) := y i
  let T (y : Fin L → ℝ) := crossoverRankOneAngularFactor (p y) (x y)
  have hp : Measurable p := (continuous_apply _).measurable
  have hx : Measurable x := (continuous_apply _).measurable
  have hT : Measurable T := by
    unfold T crossoverRankOneAngularFactor
    have hpc := Complex.ofRealCLM.continuous.measurable.comp hp
    have hxc := Complex.ofRealCLM.continuous.measurable.comp hx
    exact (((Complex.continuous_exp.measurable.comp (hpc.mul_const Complex.I)).add measurable_const).add
      (Complex.continuous_exp.measurable.comp (hxc.neg.mul_const Complex.I))).div_const _
  have hQ : Measurable (fun y ↦ (crossoverScalarActionQuadratic q (p y) (x y):ℂ)) := by
    unfold crossoverScalarActionQuadratic p x
    fun_prop
  unfold crossoverRankOneAngularLogWeight
  have hLog := Complex.measurable_log.comp hT
  exact (((hLog.add ((hT.inv.sub measurable_const).const_mul (q:ℂ))).const_mul (W:ℂ)).sub hLog).add
    (hQ.const_mul (W:ℂ))

theorem crossoverRankOnePositiveScalarCorrection_eq_clipped {l : ℕ} (q W ρ : ℝ) (x : Fin (l+1) → ℝ)
    (hx : ∀ i, |crossoverRankOneScalarReference q W x i|≤ρ) :
    crossoverRankOnePositiveScalarCorrection q W (crossoverRankOneScalarReference q W x) =
      -W*crossoverPinnedAdjacentClippedSum (crossoverPositiveScalarRemainder q) q W ρ x := by
  rw [crossoverPinnedAdjacentClippedSum_eq _ x hx]
  simp only [crossoverRankOnePositiveScalarCorrection,crossoverPositiveScalarRemainder,
    crossoverScalarAdjacent_proj,show (1:Fin 2)≠0 by decide,ite_false,ite_true]

def crossoverScalarAdjacentFourth (z : E) : ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) ((0:Fin 2),()) z)^4+(EuclideanSpace.proj (𝕜:=ℝ) ((1:Fin 2),()) z)^4

theorem contDiff_crossoverScalarAdjacentFourth : ContDiff ℝ ⊤ crossoverScalarAdjacentFourth := by
  unfold crossoverScalarAdjacentFourth
  fun_prop

theorem isBigO_crossoverScalarAdjacentFourth :
    crossoverScalarAdjacentFourth =O[𝓝 (0:E)] (fun z ↦ ‖z‖^3) := by
  apply IsBigO.of_bound 2
  filter_upwards [Metric.ball_mem_nhds (0:E) zero_lt_one] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have h₀ (i : Fin 2) : |z (i,())|≤‖z‖ :=
    (Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le z (i,())
  have h₁ (i : Fin 2) : (z (i,()))^4≤‖z‖^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (h₀ i) 4
    rwa [← abs_pow,abs_of_nonneg (show 0≤(z (i,()))^4 by positivity)] at h
  have h₂ : ‖z‖^4≤‖z‖^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hz.le
  change ‖(z (0,()))^4+(z (1,()))^4‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),two_mul]
  exact add_le_add ((h₁ 0).trans h₂) ((h₁ 1).trans h₂)

theorem crossoverPinnedAdjacentFourth_eq {l : ℕ} {q W ρ : ℝ} (x : Fin (l+1) → ℝ)
    (hx : ∀ i, |crossoverRankOneScalarReference q W x i|≤ρ) :
    crossoverPinnedAdjacentClippedSum crossoverScalarAdjacentFourth q W ρ x =
      2*(∑ i, (crossoverRankOneScalarReference q W x i)^4) := by
  rw [crossoverPinnedAdjacentClippedSum_eq _ x hx]
  simp only [crossoverScalarAdjacentFourth,crossoverScalarAdjacent_proj,
    show (1:Fin 2)≠0 by decide,ite_false,ite_true,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate (l+1)).symm (fun i ↦ (crossoverRankOneScalarReference q W x i)^4)]
  ring

private theorem quarticCompactRemainder_le_of_cubic_bound {q p x C r : ℝ}
    (h : ‖Complex.log (crossoverRankOneAngularFactor p x)+
      (q:ℂ)*((crossoverRankOneAngularFactor p x)⁻¹-1)-
      (Complex.I*((1-q)*(p-x)/3:ℝ)-crossoverScalarActionQuadratic q p x+
        Complex.I*(crossoverScalarActionCubic q p x:ℂ))‖≤C*r^4) :
    (Complex.log (crossoverRankOneAngularFactor p x)+
      (q:ℂ)*((crossoverRankOneAngularFactor p x)⁻¹-1)).re+crossoverScalarActionQuadratic q p x≤C*r^4 := by
  let T := crossoverRankOneAngularFactor p x
  let Remainder := Complex.log T+(q:ℂ)*(T⁻¹-1)-
    (Complex.I*((1-q)*(p-x)/3:ℝ)-crossoverScalarActionQuadratic q p x+
      Complex.I*(crossoverScalarActionCubic q p x:ℂ))
  have hRe : Remainder.re = (Complex.log T+(q:ℂ)*(T⁻¹-1)).re+crossoverScalarActionQuadratic q p x := by
    unfold Remainder
    simp [Complex.mul_re]
  rw [← hRe]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm Remainder).trans h)

theorem exists_crossoverRankOneAngularScalarCorrection_re_le :
    ∃ ρ C : ℝ, 0<ρ ∧ 0<C ∧ ∀ {L : ℕ} {q W r : ℝ}, 0≤q → q≤1 → 0≤W →
      r≤ρ → ∀ (y : Fin L → ℝ), (∀ i, |y i|≤r) →
      (crossoverRankOneAngularScalarCorrection q W y).re ≤
        2*C*W*(∑ i, (y i)^4)+(4/3)*(∑ i, (y i)^2) := by
  obtain ⟨ρ,C,hρ,hC,H⟩ := exists_crossoverRankOneAngularAction_cubic_bound
  refine ⟨min ρ (1/2),C,lt_min hρ (by norm_num),hC,?_⟩
  intro L q W r hq hq' hW hr y hy
  let e := (finRotate L).symm
  have hLocal (i : Fin L) :
      (crossoverRankOneAngularLogWeight W q (crossoverRankOneAngularFactor (y (e i)) (y i))+
        (W:ℂ)*(crossoverScalarActionQuadratic q (y (e i)) (y i):ℂ)).re≤
        C*W*((y (e i))^4+(y i)^4)+(2/3)*((y (e i))^2+(y i)^2) := by
    let p := y (e i)
    let x := y i
    let R := max |p| |x|
    have hR : 0≤R := (abs_nonneg p).trans (le_max_left _ _)
    have hRρ : R≤ρ := (max_le (hy _) (hy _)).trans (hr.trans (min_le_left _ _))
    have hR4 : R^4≤p^4+x^4 := by
      unfold R
      rcases le_total |p| |x| with h₁|h₁
      · rw [max_eq_right h₁,← abs_pow,abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h₁,← abs_pow,abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
    have hQ := quarticCompactRemainder_le_of_cubic_bound
      (H hR hRρ (le_max_left |p| |x|) (le_max_right |p| |x|) hq hq')
    have hN := neg_log_norm_crossoverRankOneAngularFactor_le
      (show |p|+|x|≤1 from (add_le_add (hy _) (hy _)).trans
        (by linarith only [hr.trans (min_le_right ρ (1/2))]))
    have hQuartic : W*((Complex.log (crossoverRankOneAngularFactor p x)+
        (q:ℂ)*((crossoverRankOneAngularFactor p x)⁻¹-1)).re+
        crossoverScalarActionQuadratic q p x)≤C*W*(p^4+x^4) :=
      (mul_le_mul_of_nonneg_left (hQ.trans (mul_le_mul_of_nonneg_left hR4 hC.le)) hW).trans_eq (by ring)
    change (crossoverRankOneAngularLogWeight W q (crossoverRankOneAngularFactor p x)+
      (W:ℂ)*(crossoverScalarActionQuadratic q p x:ℂ)).re≤_
    simp only [crossoverRankOneAngularLogWeight,Complex.add_re,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hQuartic ⊢
    rw [Complex.log_re]
    rw [Complex.log_re] at hQuartic
    linarith only [hQuartic,hN]
  unfold crossoverRankOneAngularScalarCorrection
  rw [Complex.re_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hLocal i).trans_eq ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp e (fun i ↦ (y i)^4),Equiv.sum_comp e (fun i ↦ (y i)^2)]
  ring

end NHBandPoisson
