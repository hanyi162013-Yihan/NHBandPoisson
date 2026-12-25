module

public import NHBandPoisson.CrossoverGaussianEulerTaylorError

/-! A uniform one-step consistency estimate along a reference heat
orbit controls the full iteration of a contractive Euler kernel. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem norm_crossover_contractive_iteration_sub_orbit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E→L[ℝ]E) (hP : ‖P‖≤1)
    (f : ℕ→E) (N : ℕ) (err : ℝ)
    (hStep : ∀ j<N,‖P (f j)-f (j+1)‖≤err) :
    ‖((P : E→E)^[N]) (f 0)-f N‖≤(N:ℝ)*err := by
  have h (j : ℕ) (hj : j≤N) : ‖((P : E→E)^[j]) (f 0)-f j‖≤(j:ℝ)*err := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j<N := Nat.lt_of_succ_le hj
      let y := ((P : E→E)^[j]) (f 0)
      rw [Function.iterate_succ_apply']
      change ‖P y-f (j+1)‖≤_
      calc
        _ ≤ ‖P y-P (f j)‖+‖P (f j)-f (j+1)‖ := by
          rw [← sub_add_sub_cancel (P y) (P (f j)) (f (j+1))]
          exact norm_add_le _ _
        _ ≤ ‖y-f j‖+err := by
          apply add_le_add _ (hStep j hj')
          rw [← map_sub]
          exact (P.le_opNorm _).trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (y-f j)))
        _ ≤ (j:ℝ)*err+err := add_le_add (ih hj'.le) le_rfl
        _ = _ := by push_cast; ring
  exact h N le_rfl

theorem tendsto_crossover_contractive_euler_iteration_sub_orbit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : ℕ→E→L[ℝ]E) (f : ℕ→ℕ→E)
    (N : ℕ→ℕ) (ε : ℕ→ℝ) {C T : ℝ}
    (hP : ∀ᶠ n in atTop,‖P n‖≤1) (hε : Tendsto ε atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (N n:ℝ)*(ε n)^2) atTop (𝓝 T))
    (hStep : ∀ᶠ n in atTop,∀ j<N n,‖P n (f n j)-f n (j+1)‖≤C*(ε n)^3) :
    Tendsto (fun n ↦ (((P n : E→E)^[N n]) (f n 0))-f n (N n)) atTop (𝓝 0) := by
  have hErr : Tendsto (fun n ↦ (N n:ℝ)*(C*(ε n)^3)) atTop (𝓝 0) := by
    have h := (hTime.mul hε).const_mul C
    rw [mul_zero,mul_zero] at h
    apply h.congr
    intro n
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hErr
  filter_upwards [hP,hStep] with n hn hSn
  exact norm_crossover_contractive_iteration_sub_orbit (P n) hn (f n) (N n) _ hSn

end NHBandPoisson
