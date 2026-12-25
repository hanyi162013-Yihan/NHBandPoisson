module

public import NHBandPoisson.GinibreWrappedHermiteBounds
public import NHBandPoisson.GinibreUnitaryHeatSummable
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The sum of the nonzero angular lifts is holomorphic on the local
chart and exponentially small on its complex boundary. -/

@[expose] public noncomputable section

open Metric
open scoped BigOperators

namespace NHBandPoisson

def ginibreWrappedHermiteNonzeroLift (m : ℕ) (t c : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  if n=0 then 0 else ginibreWrappedHermiteLift m t c n z

def ginibreWrappedHermiteTail (m : ℕ) (t c : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, ginibreWrappedHermiteNonzeroLift m t c n z

def ginibreWrappedHermiteColumn (m : ℕ) (t c : ℝ) (z : ℂ) : ℂ :=
  ginibreWrappedHermiteLift m t c 0 z + ginibreWrappedHermiteTail m t c z

private def gaussianLiftMajorant (m : ℕ) (n : ℤ) : ℝ :=
  (1+|(n:ℝ)|)^m * Real.exp (-2*(n:ℝ)^2)

private theorem summable_gaussianLiftMajorant (m : ℕ) : Summable (gaussianLiftMajorant m) := by
  unfold gaussianLiftMajorant
  convert summable_ginibreShiftedGaussian_mul_pow m 0 4 (by norm_num) using 1
  funext n
  simp only [sub_zero]
  congr 2
  ring

private theorem exists_ginibreWrappedHermiteNonzeroLift_majorant (m : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (z : ℂ) (n : ℤ), 0<t → t≤1 → ‖z‖≤1 →
      ‖ginibreWrappedHermiteNonzeroLift m t c n z‖ ≤
        (C*(Real.sqrt t)⁻¹^m * Real.exp (-2/t))*gaussianLiftMajorant m n := by
  obtain ⟨C,hC,_,hTail⟩ := exists_ginibreWrappedHermiteLift_bounds m c
  refine ⟨C,hC,fun t z n ht h1 hz ↦ ?_⟩
  by_cases hn : n=0
  · simp only [ginibreWrappedHermiteNonzeroLift,ite_eq_left hn,norm_zero]
    unfold gaussianLiftMajorant
    positivity
  · simpa only [ginibreWrappedHermiteNonzeroLift,ite_eq_right hn,gaussianLiftMajorant] using
      hTail t z n ht h1 hz hn

theorem summable_norm_ginibreWrappedHermiteNonzeroLift (m : ℕ) (t c : ℝ) (z : ℂ)
    (ht : 0<t) (ht1 : t≤1) (hz : ‖z‖≤1) :
    Summable fun n : ℤ ↦ ‖ginibreWrappedHermiteNonzeroLift m t c n z‖ := by
  obtain ⟨C,_,hC⟩ := exists_ginibreWrappedHermiteNonzeroLift_majorant m c
  exact ((summable_gaussianLiftMajorant m).mul_left
    (C*(Real.sqrt t)⁻¹^m * Real.exp (-2/t))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ hC t z n ht ht1 hz)

theorem exists_norm_ginibreWrappedHermiteTail_le (m : ℕ) (c : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ (t : ℝ) (z : ℂ), 0<t → t≤1 → ‖z‖≤1 →
      ‖ginibreWrappedHermiteTail m t c z‖ ≤ K*(Real.sqrt t)⁻¹^m * Real.exp (-2/t) := by
  obtain ⟨C,hC,hE⟩ := exists_ginibreWrappedHermiteNonzeroLift_majorant m c
  let S := ∑' n : ℤ, gaussianLiftMajorant m n
  have hS : 0≤S := tsum_nonneg (fun n ↦ by unfold gaussianLiftMajorant; positivity)
  refine ⟨C*(1+S),by positivity,?_⟩
  intro t z ht ht1 hz
  let D := C*(Real.sqrt t)⁻¹^m * Real.exp (-2/t)
  have hD : 0≤D := by dsimp [D]; positivity
  have hs := summable_norm_ginibreWrappedHermiteNonzeroLift m t c z ht ht1 hz
  unfold ginibreWrappedHermiteTail
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc
    _ ≤ ∑' n : ℤ, D*gaussianLiftMajorant m n :=
      hs.tsum_le_tsum (fun n ↦ hE t z n ht ht1 hz) ((summable_gaussianLiftMajorant m).mul_left D)
    _ = D*S := tsum_mul_left
    _ ≤ D*(1+S) := mul_le_mul_of_nonneg_left (by linarith) hD
    _ = _ := by dsimp [D]; ring

theorem differentiableOn_ginibreWrappedHermiteTail (m : ℕ) (t c : ℝ)
    (ht : 0<t) (ht1 : t≤1) :
    DifferentiableOn ℂ (ginibreWrappedHermiteTail m t c) (ball 0 1) := by
  obtain ⟨C,_,hC⟩ := exists_ginibreWrappedHermiteNonzeroLift_majorant m c
  unfold ginibreWrappedHermiteTail
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F:=ginibreWrappedHermiteNonzeroLift m t c)
    ((summable_gaussianLiftMajorant m).mul_left (C*(Real.sqrt t)⁻¹^m * Real.exp (-2/t))) ?_ ?_ ?_
  · intro n
    change DifferentiableOn ℂ (fun z ↦ if n=0 then (0:ℂ)
      else ginibreWrappedHermiteLift m t c n z) (ball 0 1)
    by_cases hn : n=0
    · simp only [ite_eq_left hn]
      change DifferentiableOn ℂ (fun _ : ℂ ↦ (0:ℂ)) (ball (0:ℂ) 1)
      fun_prop
    · simp only [ite_eq_right hn]
      exact (differentiable_ginibreWrappedHermiteLift m t c n).differentiableOn
  · exact isOpen_ball
  · intro n z hz
    exact hC t z n ht ht1 (mem_ball_zero_iff.mp hz).le

theorem differentiableOn_ginibreWrappedHermiteColumn (m : ℕ) (t c R : ℝ)
    (ht : 0<t) (ht1 : t≤1) (hR : R<1) :
    DifferentiableOn ℂ (ginibreWrappedHermiteColumn m t c) (closedBall 0 R) :=
  (differentiable_ginibreWrappedHermiteLift m t c 0).differentiableOn.add
    ((differentiableOn_ginibreWrappedHermiteTail m t c ht ht1).mono
      (closedBall_subset_ball hR))

theorem ginibreWrappedHermiteColumn_eq_tsum (m : ℕ) (t c : ℝ) (z : ℂ)
    (ht : 0<t) (ht1 : t≤1) (hz : ‖z‖≤1) :
    ginibreWrappedHermiteColumn m t c z = ∑' n : ℤ, ginibreWrappedHermiteLift m t c n z := by
  have he (n : ℤ) : ginibreWrappedHermiteLift m t c n z =
      (if n=0 then ginibreWrappedHermiteLift m t c 0 z else 0)+
        ginibreWrappedHermiteNonzeroLift m t c n z := by
    by_cases h : n=0
    · subst n; simp [ginibreWrappedHermiteNonzeroLift]
    · simp [ginibreWrappedHermiteNonzeroLift,h]
  have hs := hasSum_ite_eq (0:ℤ) (ginibreWrappedHermiteLift m t c 0 z)
  have hsTail := (summable_norm_ginibreWrappedHermiteNonzeroLift m t c z ht ht1 hz).of_norm
  rw [funext he,Summable.tsum_add hs.summable hsTail,hs.tsum_eq]
  rfl

end NHBandPoisson
