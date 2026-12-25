module

public import NHBandPoisson.CrossoverArcEulerStability

/-! Uniform perturbations of the sampled coefficients give uniform
transfer perturbations on bounded meshes. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem norm_crossoverArcEuler_le {A : Type*} [NormedRing A] [NormOneClass A]
    (U L : ℕ→A) (n : ℕ) {c : ℝ}
    (h₀ : U 0=1) (hL : ∀ j<n,‖L j‖≤c)
    (hU : ∀ j<n,U (j+1)=(1+L j)*U j) :
    ‖U n‖≤Real.exp ((n:ℝ)*c) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have h := ih (fun j hj ↦ hL j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hU j (Nat.lt_succ_of_lt hj))
    have hFactor : ‖1+L n‖≤1+c := by
      refine (norm_add_le 1 (L n)).trans ?_
      rw [norm_one]
      exact add_le_add le_rfl (hL n (Nat.lt_succ_self n))
    have hExp : 1+c≤Real.exp c := by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp c
    rw [hU n (Nat.lt_succ_self n)]
    calc
      _ ≤ ‖1+L n‖*‖U n‖ := norm_mul_le _ _
      _ ≤ Real.exp c*Real.exp ((n:ℝ)*c) :=
        mul_le_mul (hFactor.trans hExp) h (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring

theorem norm_crossoverArcEuler_sub_le_of_factor_error {A : Type*} [NormedRing A] [NormOneClass A]
    (U V L K : ℕ→A) (n : ℕ) {c ε : ℝ} (hc : 0≤c) (hε : 0≤ε)
    (hU₀ : U 0=1) (hV₀ : V 0=1)
    (hL : ∀ j<n,‖L j‖≤c) (hK : ∀ j<n,‖K j‖≤c)
    (hU : ∀ j<n,U (j+1)=(1+L j)*U j) (hV : ∀ j<n,V (j+1)=(1+K j)*V j)
    (hLK : ∀ j<n,‖L j-K j‖≤ε) :
    ‖U n-V n‖≤(n:ℝ)*ε*Real.exp (2*(n:ℝ)*c) := by
  have hBound (j : ℕ) (hj : j<n) : ‖V j‖≤Real.exp ((n:ℝ)*c) := by
    refine (norm_crossoverArcEuler_le V K j hV₀
      (fun i hi ↦ hK i (hi.trans hj)) (fun i hi ↦ hV i (hi.trans hj))).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hc)
  have hErr (j : ℕ) (hj : j<n) : ‖(1+L j)*V j-V (j+1)‖≤ε*Real.exp ((n:ℝ)*c) := by
    rw [hV j hj,← sub_mul,add_sub_add_left_eq_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hLK j hj) (hBound j hj) (norm_nonneg _) hε)
  have h := norm_crossoverArcEuler_error_le U V L (fun _ ↦ ε*Real.exp ((n:ℝ)*c)) n hc
    (hU₀.trans hV₀.symm) hL hU (fun _ _ ↦ mul_nonneg hε (Real.exp_pos _).le) hErr
  refine h.trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ = ((n:ℝ)*ε)*(Real.exp ((n:ℝ)*c)*Real.exp ((n:ℝ)*c)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem tendsto_crossoverArcEuler_of_uniform_factor_error_on_meshes {A : Type*}
    [NormedRing A] [NormOneClass A] (N : ℕ→ℕ) (U V L K : ℕ→ℕ→A) (ε : ℕ→ℝ)
    {M : ℝ} (hM : 0≤M)
    (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n,0≤ε n)
    (hU₀ : ∀ n,U n 0=1) (hV₀ : ∀ n,V n 0=1)
    (hL : ∀ n j,j<N n+1 → ‖L n j‖≤(1/(N n+1):ℝ)*M)
    (hK : ∀ n j,j<N n+1 → ‖K n j‖≤(1/(N n+1):ℝ)*M)
    (hU : ∀ n j,j<N n+1 → U n (j+1)=(1+L n j)*U n j)
    (hV : ∀ n j,j<N n+1 → V n (j+1)=(1+K n j)*V n j)
    (hLK : ∀ n j,j<N n+1 → ‖L n j-K n j‖≤(1/(N n+1):ℝ)*ε n)
    {Y : A} (hY : Tendsto (fun n ↦ V n (N n+1)) atTop (𝓝 Y)) :
    Tendsto (fun n ↦ U n (N n+1)) atTop (𝓝 Y) := by
  have hBound (n : ℕ) : ‖U n (N n+1)-V n (N n+1)‖≤ε n*Real.exp (2*M) := by
    have h := norm_crossoverArcEuler_sub_le_of_factor_error (U n) (V n) (L n) (K n) (N n+1)
      (mul_nonneg (by positivity) hM) (mul_nonneg (by positivity) (hε₀ n))
      (hU₀ n) (hV₀ n) (hL n) (hK n) (hU n) (hV n) (hLK n)
    have hFactor (x : ℝ) : ((N n+1:ℕ):ℝ)*((1/(N n+1):ℝ)*x)=x := by
      rw [Nat.cast_succ]
      field_simp
    have hExp : 2*((N n+1:ℕ):ℝ)*((1/(N n+1):ℝ)*M)=2*M := by rw [mul_assoc,hFactor]
    rwa [hFactor,hExp] at h
  have hNorm := squeeze_zero (fun n ↦ norm_nonneg (U n (N n+1)-V n (N n+1))) hBound
    (by simpa only [zero_mul] using hε.mul_const (Real.exp (2*M)))
  have hDiff : Tendsto (fun n ↦ U n (N n+1)-V n (N n+1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  simpa only [sub_add_cancel,zero_add] using hDiff.add hY

theorem tendsto_crossoverArcEuler_of_uniform_factor_error {A : Type*}
    [NormedRing A] [NormOneClass A] (U V L K : ℕ→ℕ→A) (ε : ℕ→ℝ) {M : ℝ} (hM : 0≤M)
    (hε : Tendsto ε atTop (𝓝 0)) (hε₀ : ∀ n,0≤ε n)
    (hU₀ : ∀ n,U n 0=1) (hV₀ : ∀ n,V n 0=1)
    (hL : ∀ n j,j<n+1 → ‖L n j‖≤(1/(n+1):ℝ)*M)
    (hK : ∀ n j,j<n+1 → ‖K n j‖≤(1/(n+1):ℝ)*M)
    (hU : ∀ n j,j<n+1 → U n (j+1)=(1+L n j)*U n j)
    (hV : ∀ n j,j<n+1 → V n (j+1)=(1+K n j)*V n j)
    (hLK : ∀ n j,j<n+1 → ‖L n j-K n j‖≤(1/(n+1):ℝ)*ε n)
    {Y : A} (hY : Tendsto (fun n ↦ V n (n+1)) atTop (𝓝 Y)) :
    Tendsto (fun n ↦ U n (n+1)) atTop (𝓝 Y) :=
  tendsto_crossoverArcEuler_of_uniform_factor_error_on_meshes id U V L K ε hM
    hε hε₀ hU₀ hV₀ hL hK hU hV hLK hY

end NHBandPoisson
