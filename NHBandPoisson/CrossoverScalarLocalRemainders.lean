module

public import NHBandPoisson.CrossoverScalarPositiveCubic
public import NHBandPoisson.GinibreCyclicClippedTilt

/-! Local actions on the unaffected scalar edges. -/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)
local notation "prev" => (EuclideanSpace.proj (𝕜 := ℝ) ((1 : Fin 2), ()))
local notation "curr" => (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), ()))

def crossoverPositiveScalarRemainder (q : ℝ) (z : E) : ℝ :=
  crossoverScalarFrameStepEnergy q (prev z) (curr z) -
    crossoverScalarActionQuadratic q (prev z) (curr z)

def crossoverCompactScalarRemainder (q : ℝ) (z : E) : ℝ :=
  let T := crossoverRankOneAngularFactor (prev z) (curr z)
  (Complex.log T+(q:ℂ)*(T⁻¹-1)).re+crossoverScalarActionQuadratic q (prev z) (curr z)

theorem abs_crossoverScalarActionCubic_le {q p x r : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hp : |p| ≤ r) (hx : |x| ≤ r) :
    |crossoverScalarActionCubic q p x| ≤ r^3 := by
  have hx₃ : |x^3| ≤ r^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hp₃ : |p^3| ≤ r^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have hpx : |p*x^2| ≤ r^3 := by
    rw [abs_mul, abs_pow, show r^3 = r*r^2 by ring]
    exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) hr
  have hxp : |x*p^2| ≤ r^3 := by
    rw [abs_mul, abs_pow, show r^3 = r*r^2 by ring]
    exact mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg _) hp _) (by positivity) hr
  have hq₀ : 0 ≤ (3*q+2)/162 := by positivity
  have hq₁ : (3*q+2)/162 ≤ 5/162 := by linarith only [hq']
  have hA : |x^3-p^3| ≤ 2*r^3 := (abs_sub _ _).trans
    ((add_le_add hx₃ hp₃).trans_eq (two_mul _).symm)
  have hB : |p*x^2-x*p^2| ≤ 2*r^3 := (abs_sub _ _).trans
    ((add_le_add hpx hxp).trans_eq (two_mul _).symm)
  rw [crossoverScalarActionCubic_expand]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hq₀,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/54)]
  refine (add_le_add (mul_le_mul hq₁ hA (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hB (by norm_num))).trans ?_
  nlinarith only [pow_nonneg hr 3]

private theorem crossover_scalarCoordinate_abs_le (z : E) (i : Fin 2) :
    |z (i,())| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (i,())

theorem isBigO_crossoverPositiveScalarRemainder {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    crossoverPositiveScalarRemainder q =O[𝓝 (0:E)] (fun z ↦ ‖z‖^3) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_crossoverPositiveScalarAction_cubic_bound
  apply IsBigO.of_bound (C+1)
  filter_upwards [Metric.ball_mem_nhds (0:E) (lt_min hδ zero_lt_one)] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hp := crossover_scalarCoordinate_abs_le z 1
  have hx := crossover_scalarCoordinate_abs_le z 0
  have h := H (norm_nonneg z) (hz.le.trans (min_le_left _ _)) hp hx hq hq'
  have hCubic := abs_crossoverScalarActionCubic_le hq hq' (norm_nonneg z) hp hx
  have hr : ‖z‖^4 ≤ ‖z‖^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (hz.le.trans (min_le_right _ _))
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
  unfold crossoverPositiveScalarRemainder
  change |crossoverScalarFrameStepEnergy q (z (1,())) (z (0,())) -
    crossoverScalarActionQuadratic q (z (1,())) (z (0,()))| ≤ _
  rw [show ∀ (u v w : ℝ), u-v = (u-(v+w))+w by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add (h.trans
    (mul_le_mul_of_nonneg_left hr hC.le)) hCubic).trans_eq ?_)
  ring

theorem isBigO_crossoverCompactScalarRemainder {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    crossoverCompactScalarRemainder q =O[𝓝 (0:E)] (fun z ↦ ‖z‖^3) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := exists_crossoverRankOneAngularAction_cubic_bound
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds (0:E) (lt_min hδ zero_lt_one)] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hp := crossover_scalarCoordinate_abs_le z 1
  have hx := crossover_scalarCoordinate_abs_le z 0
  have h := H (norm_nonneg z) (hz.le.trans (min_le_left _ _)) hp hx hq hq'
  dsimp only at h
  let T := crossoverRankOneAngularFactor (prev z) (curr z)
  let e := Complex.log T+(q:ℂ)*(T⁻¹-1)-
    (Complex.I*((1-q)*(prev z-curr z)/3:ℝ)-
      crossoverScalarActionQuadratic q (prev z) (curr z)+
      Complex.I*(crossoverScalarActionCubic q (prev z) (curr z):ℂ))
  have he : e.re = crossoverCompactScalarRemainder q z := by
    unfold e crossoverCompactScalarRemainder
    have hRe (u v : ℝ) : (Complex.I*(u:ℂ)-(v:ℂ)).re = -v := by
      simp [Complex.mul_re,Complex.I_re,Complex.I_im]
    have hRe' (u : ℝ) : (Complex.I*(u:ℂ)).re = 0 := by
      simp [Complex.mul_re,Complex.I_re,Complex.I_im]
    simp only [Complex.sub_re, Complex.add_re, hRe, hRe', add_zero, sub_neg_eq_add, T]
  rw [← he, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm e).trans (h.trans (mul_le_mul_of_nonneg_left (by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _), pow_succ]
    exact mul_le_of_le_one_right (by positivity) (hz.le.trans (min_le_right _ _))
    ) hC.le))

private theorem contDiffAt_crossoverScalarQuadratic (q : ℝ) :
    ContDiffAt ℝ ⊤ (fun z : E ↦ crossoverScalarActionQuadratic q (prev z) (curr z)) 0 := by
  unfold crossoverScalarActionQuadratic
  fun_prop

theorem contDiffAt_crossoverPositiveScalarRemainder (q : ℝ) :
    ContDiffAt ℝ ⊤ (crossoverPositiveScalarRemainder q) 0 := by
  let R (z : E) := neighborhoodRatio (prev z) (curr z)
  have hR : ContDiffAt ℝ ⊤ R 0 := by
    unfold R neighborhoodRatio
    fun_prop
  have hR₀ : 0 < R 0 := neighborhoodRatio_pos _ _
  have hDiv : ContDiffAt ℝ ⊤ (fun z ↦ R z/3) 0 := hR.div_const _
  have hR₃ : 0 < R 0/3 := div_pos hR₀ (by norm_num)
  have hLog₀ : ContDiffAt ℝ ⊤ Real.log (R 0/3) := Real.contDiffAt_log.mpr hR₃.ne'
  have hLog : ContDiffAt ℝ ⊤ (fun z ↦ Real.log (R z/3)) 0 := by
    exact ContDiffAt.comp (g := Real.log) (f := fun z : E ↦ R z/3) 0 hLog₀ hDiv
  have hInv : ContDiffAt ℝ ⊤ (fun z ↦ 3/R z - 1) 0 :=
    (contDiffAt_const.div hR hR₀.ne').sub contDiffAt_const
  have hQ : ContDiffAt ℝ ⊤ (fun _ : E ↦ q) 0 := contDiffAt_const
  have hLin : ContDiffAt ℝ ⊤ (fun z : E ↦ (1-q)*(curr z-prev z)/3) 0 := by fun_prop
  unfold crossoverPositiveScalarRemainder crossoverScalarFrameStepEnergy localEnergy ratioEnergy
  exact ((hLog.add (hQ.mul hInv)).sub hLin).sub (contDiffAt_crossoverScalarQuadratic q)

theorem contDiffAt_crossoverCompactScalarRemainder (q : ℝ) :
    ContDiffAt ℝ ⊤ (crossoverCompactScalarRemainder q) 0 := by
  let T (z : E) := crossoverRankOneAngularFactor (prev z) (curr z)
  let N (z : E) := (3+2*(Real.cos (prev z)+Real.cos (curr z)+Real.cos (prev z+curr z)))/9
  let C (z : E) := (Real.cos (prev z)+1+Real.cos (curr z))/3
  have hN : ContDiffAt ℝ ⊤ N 0 := by
    unfold N
    fun_prop
  have hC : ContDiffAt ℝ ⊤ C 0 := by
    unfold C
    fun_prop
  have hN₀ : N 0 ≠ 0 := by norm_num [N]
  have hExpr : crossoverCompactScalarRemainder q =
      fun z ↦ Real.log (N z)/2 + q*(C z/N z-1) +
        crossoverScalarActionQuadratic q (prev z) (curr z) := by
    funext z
    have hSq : Complex.normSq (T z) = N z :=
      (Complex.normSq_eq_norm_sq _).trans (crossoverRankOneAngularFactor_normSq _ _)
    have hRe : (T z).re = C z := by
      unfold T C crossoverRankOneAngularFactor
      simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
    have hLog : (Complex.log (T z)).re = Real.log (N z)/2 := by
      rw [Complex.log_re, ← hSq, Complex.normSq_eq_norm_sq, Real.log_pow]
      push_cast
      ring
    change (Complex.log (T z)+(q:ℂ)*((T z)⁻¹-1)).re +
      crossoverScalarActionQuadratic q (prev z) (curr z) = _
    simp only [Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re,
      Complex.one_re, Complex.inv_re, hSq, hRe, hLog]
  rw [hExpr]
  have hLog₀ : ContDiffAt ℝ ⊤ Real.log (N 0) := Real.contDiffAt_log.mpr hN₀
  have hQ : ContDiffAt ℝ ⊤ (fun _ : E ↦ q) 0 := contDiffAt_const
  have hRat : ContDiffAt ℝ ⊤ (fun z ↦ C z/N z-1) 0 :=
    (hC.div hN hN₀).sub contDiffAt_const
  exact ((((hLog₀.comp 0 hN).div_const 2).add (hQ.mul hRat)).add
    (contDiffAt_crossoverScalarQuadratic q))

end NHBandPoisson
