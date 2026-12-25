module

public import NHBandPoisson.CrossoverSourcePositiveMixedExponent
public import NHBandPoisson.CrossoverSourcePositiveWeightedCost

/-! Completing the source square bounds the exact translated positive
exponent above by a constant times the scaled closed-frame quartic. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

def crossoverSourcePositiveShiftedExponent {k l : ℕ} (W : ℝ) (a : ℂ) (T : M[k+1]) (u : U[k+1,l]) : ℝ :=
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  (-W)*(ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+(e:ℂ) • T)-‖a‖^2*ginibreRingPhysicalSchurCost u 1)

theorem crossoverSourcePositiveShiftedExponent_eq {k l : ℕ} (W : ℝ) (a : ℂ) (T : M[k+1])
    (hT : T.trace = 0) (u : U[k+1,l]) :
    let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
    crossoverSourcePositiveShiftedExponent W a T u =
      -crossoverSourcePositiveFiniteCost W T u-W*ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T) := by
  intro e
  unfold crossoverSourcePositiveShiftedExponent crossoverSourcePositiveFiniteCost ginibreRingPhysicalSchurMixedError
  simp only [Matrix.trace_smul,hT,smul_zero,star_zero,mul_zero,Complex.zero_re,add_zero]
  change (-W)*(ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+(e:ℂ) • T)-‖a‖^2*ginibreRingPhysicalSchurCost u 1) =
    -(W*ginibreRingPhysicalSchurCost u ((e:ℂ) • T))-W*(ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+(e:ℂ) • T)-
      (‖a‖^2*ginibreRingPhysicalSchurCost u 1+ginibreRingPhysicalSchurCost u ((e:ℂ) • T)))
  ring

theorem measurable_crossoverSourcePositiveShiftedExponent {k l : ℕ} (W : ℝ) (a : ℂ) (T : M[k+1]) (hT : T.trace = 0) :
    Measurable (crossoverSourcePositiveShiftedExponent (l := l) W a T) := by
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  have he : crossoverSourcePositiveShiftedExponent (l := l) W a T = fun u ↦
      -crossoverSourcePositiveFiniteCost W T u-W*ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T) :=
    funext (crossoverSourcePositiveShiftedExponent_eq W a T hT)
  rw [he]
  exact (measurable_crossoverSourcePositiveFiniteCost _ _).neg.sub
    (((measurable_ginibreRingPhysicalSchurMixedError a).comp (measurable_id.prodMk measurable_const)).const_mul W)

set_option maxHeartbeats 5700000 in
theorem exists_crossoverSourcePositiveShiftedExponent_upper (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {l : ℕ} {W : ℝ}, 0 < W → ∀ (a : ℂ), ‖a‖ ≤ 1 → ∀ (T : M[k+1]), T.trace=0 →
      ∀ (u : U[k+1,l]), (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ 1/160) →
      crossoverSourcePositiveShiftedExponent W a T u ≤ C*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u) := by
  obtain ⟨B,hB,hBound⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  refine ⟨B^2/4,by positivity,?_⟩
  intro l W hW a ha T hT u hu
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let P := crossoverSourcePositiveFiniteCost W T u
  let D := W*ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T)
  let Q := W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
  have hP : 0 ≤ P := crossoverSourcePositiveFiniteCost_nonneg hW.le T u
  have hQ : 0 ≤ Q := mul_nonneg hW.le (ginibreFrameFieldQuartic_nonneg _)
  have hD : |D| ≤ B*Real.sqrt P*Real.sqrt Q := by
    have hm := mul_le_mul_of_nonneg_left (hBound u a ((e:ℂ) • T) ha hu) hW.le
    unfold D
    rw [abs_mul,abs_of_nonneg hW.le]
    refine hm.trans_eq ?_
    let P₀ := ginibreRingPhysicalSchurCost u ((e:ℂ) • T)
    let Q₀ := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
    change W*(B*Real.sqrt P₀*Real.sqrt Q₀) = B*Real.sqrt (W*P₀)*Real.sqrt (W*Q₀)
    rw [Real.sqrt_mul hW.le P₀,Real.sqrt_mul hW.le Q₀]
    have hh := Real.sq_sqrt hW.le
    conv_lhs => rw [← hh]
    ring
  have hY : B*Real.sqrt P*Real.sqrt Q ≤ P + B^2/4*Q := by
    have h := sq_nonneg (Real.sqrt P - (B/2)*Real.sqrt Q)
    rw [sub_sq,mul_pow,Real.sq_sqrt hP,Real.sq_sqrt hQ] at h
    nlinarith only [h]
  rw [crossoverSourcePositiveShiftedExponent_eq W a T hT]
  change -P-D ≤ B^2/4*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
  rw [mul_assoc]
  exact (show -P-D ≤ -P+|D| by linarith only [neg_le_abs D]).trans
    (by linarith only [hD.trans hY])

end NHBandPoisson
