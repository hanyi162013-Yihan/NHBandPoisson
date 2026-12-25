module

public import NHBandPoisson.CrossoverArcShortArcSeries

/-! After the interior alternating gaps are fixed, the exterior
insertion ranges over the remainder of the circle. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem crossoverArc_cyclicExteriorHeatGap_eq (k : ℝ→ℝ) (hk : Continuous k)
    (hPeriod : Function.Periodic k 1) {u v a b : ℝ} (hgap : v-u=a+b) :
    (∫ y in (0:ℝ)..u, k (1/2+a+(y-v)))+
        (∫ y in v..1, k (1/2+a+(y-v))) =
      crossoverArcHeatSpan k a b := by
  let f (y : ℝ) := k ((1/2+a-v)+y)
  have hf : Continuous f := hk.comp (continuous_const.add continuous_id)
  have hp : Function.Periodic f 1 := by
    intro y
    unfold f
    rw [← add_assoc, hPeriod]
  have heq (y : ℝ) : k (1/2+a+(y-v))=f y := by
    unfold f
    congr 1
    ring
  have hShift : (∫ y in (0:ℝ)..u, f y)=∫ y in (1:ℝ)..(1+u), f y := by
    calc
      _ = ∫ y in (0:ℝ)..u, f (1+y) := by
        apply intervalIntegral.integral_congr
        intro y _
        change f y = f (1+y)
        rw [add_comm (1:ℝ) y]
        exact (hp y).symm
      _ = _ := by
        simpa only [add_zero] using
          intervalIntegral.integral_comp_add_left (f:=f) (a:=0) (b:=u) 1
  simp_rw [heq]
  rw [hShift, add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable v 1) (hf.intervalIntegrable 1 (1+u))]
  unfold f crossoverArcHeatSpan
  rw [intervalIntegral.integral_comp_add_left]
  congr 1
  · ring
  · linarith

theorem crossoverArc_cyclicExteriorHeatGap_eq_one (k : ℝ→ℝ) (hk : Continuous k)
    (hPeriod : Function.Periodic k 1) (hMass : (∫ y in (0:ℝ)..1, k y)=1) (x : ℝ) :
    (∫ y in (0:ℝ)..x, k (1/2+(y-x)))+
        (∫ y in x..1, k (1/2+(y-x)))=1 := by
  have h := crossoverArc_cyclicExteriorHeatGap_eq k hk hPeriod
    (u:=x) (v:=x) (a:=0) (b:=0) (by ring)
  simp only [add_zero] at h
  rw [h]
  unfold crossoverArcHeatSpan
  simp only [add_zero, sub_zero]
  rw [show (3/2:ℝ)=1/2+1 by ring, hPeriod.intervalIntegral_add_eq (1/2) 0, zero_add, hMass]

theorem crossoverArcShortArcCoefficient_zero_eq_cyclicIntegral (k : ℝ→ℝ) (hk : Continuous k)
    (hPeriod : Function.Periodic k 1) (hMass : (∫ y in (0:ℝ)..1, k y)=1) (d : ℝ) :
    crossoverArcShortArcCoefficient k d 0 =
      ∫ x in (0:ℝ)..d, ((∫ y in (0:ℝ)..x, k (1/2+(y-x)))+
        (∫ y in x..1, k (1/2+(y-x)))) := by
  simp_rw [crossoverArc_cyclicExteriorHeatGap_eq_one k hk hPeriod hMass]
  simp [crossoverArcShortArcCoefficient, intervalIntegral.integral_const, smul_eq_mul]

end NHBandPoisson
