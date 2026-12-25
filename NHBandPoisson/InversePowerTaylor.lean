module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-! A reciprocal power has a signed Taylor remainder on the
whole positive axis. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Nat

namespace NHBandPoisson

variable (a : ℝ)

def inversePowerDerivativeCoefficient (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (-a-(j:ℝ))

def inversePowerTaylorCoefficient (n : ℕ) : ℝ :=
  inversePowerDerivativeCoefficient a n/(n ! : ℝ)

theorem inversePowerTaylorCoefficient_eq_product (n : ℕ) :
    inversePowerTaylorCoefficient a n =
      (-1:ℝ)^n*(∏ j ∈ Finset.range n, (a+(j:ℝ)))/(n ! : ℝ) := by
  unfold inversePowerTaylorCoefficient inversePowerDerivativeCoefficient
  simp_rw [show ∀ j : ℕ, -a-(j:ℝ) = (-1)*(a+(j:ℝ)) by intro j; ring]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

private theorem inversePower_contDiffAt {n : ℕ} {z : ℝ} (hz : -1 < z) :
    ContDiffAt ℝ n (fun y : ℝ ↦ (1+y)^(-a)) z := by
  have h : ContDiffAt ℝ n (fun y : ℝ ↦ 1+y) z := by fun_prop
  exact h.rpow_const_of_ne (by linarith)

private theorem iteratedDeriv_inversePower (n : ℕ) {z : ℝ} (hz : -1 < z) :
    iteratedDeriv n (fun y : ℝ ↦ (1+y)^(-a)) z =
      inversePowerDerivativeCoefficient a n*(1+z)^(-a-(n:ℝ)) := by
  induction n generalizing z with
  | zero => simp [inversePowerDerivativeCoefficient]
  | succ n ih =>
    let exponent := -a-(n:ℝ)
    have hEq : iteratedDeriv n (fun y : ℝ ↦ (1+y)^(-a)) =ᶠ[𝓝 z]
        (fun y : ℝ ↦ inversePowerDerivativeCoefficient a n*(1+y)^exponent) :=
      Filter.Eventually.mono (Ioi_mem_nhds hz) fun y hy ↦ ih hy
    have hd0 : HasDerivAt (fun y : ℝ ↦ 1+y) 1 z := by
      simpa only [id_eq] using (hasDerivAt_id z).const_add 1
    have hd := (hd0.rpow_const (p:=exponent) (Or.inl (by linarith))).const_mul
      (inversePowerDerivativeCoefficient a n)
    rw [iteratedDeriv_succ,hEq.deriv_eq,hd.deriv]
    unfold inversePowerDerivativeCoefficient
    rw [Finset.prod_range_succ, Nat.cast_succ]
    have ha : exponent-1 = -a-((n:ℝ)+1) := by unfold exponent; ring
    rw [ha]
    unfold exponent
    ring

theorem exists_inversePower_taylor_remainder (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∃ y ∈ Icc (0:ℝ) z,
      (1+z)^(-a)-(∑ j ∈ Finset.range n, inversePowerTaylorCoefficient a j*z^j) =
        inversePowerTaylorCoefficient a n*z^n*(1+y)^(-a-(n:ℝ)) := by
  cases n with
  | zero => exact ⟨z,⟨hz,le_rfl⟩,by simp [inversePowerTaylorCoefficient,inversePowerDerivativeCoefficient]⟩
  | succ n =>
    rcases hz.eq_or_lt with rfl | hz
    · refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
      rw [Finset.sum_eq_single 0]
      · simp [inversePowerTaylorCoefficient,inversePowerDerivativeCoefficient]
      · intro j _ hj
        simp [zero_pow hj]
      · simp
    let f (y : ℝ) := (1+y)^(-a)
    have hf : ContDiffOn ℝ (n+1) f (uIcc 0 z) := by
      intro y hy
      rw [uIcc_of_le hz.le] at hy
      exact (inversePower_contDiffAt a (lt_of_lt_of_le (by norm_num) hy.1)).contDiffWithinAt
    obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hz.ne hf
    rw [uIoo_of_le hz.le] at hy
    have hT : taylorWithinEval f n (uIcc 0 z) 0 z =
        ∑ j ∈ Finset.range (n+1), inversePowerTaylorCoefficient a j*z^j := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz.ne)
        (inversePower_contDiffAt a (by norm_num : (-1:ℝ)<0)) left_mem_uIcc,
        iteratedDeriv_inversePower a j (by norm_num : (-1:ℝ)<0)]
      simp only [sub_zero,add_zero,Real.one_rpow,mul_one,smul_eq_mul,inversePowerTaylorCoefficient]
      ring
    refine ⟨y,⟨hy.1.le,hy.2.le⟩,?_⟩
    rw [hT,sub_zero,iteratedDeriv_inversePower a _ (by linarith [hy.1])] at he
    refine he.trans ?_
    unfold inversePowerTaylorCoefficient
    ring

theorem abs_inversePower_taylor_remainder_le (ha : 0 ≤ a) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |(1+z)^(-a)-(∑ j ∈ Finset.range n, inversePowerTaylorCoefficient a j*z^j)| ≤
      |inversePowerTaylorCoefficient a n| * z^n := by
  obtain ⟨y,hy,he⟩ := exists_inversePower_taylor_remainder a n hz
  have h1 : 1 ≤ 1+y := by linarith [hy.1]
  have hpos : 0 ≤ (1+y)^(-a-(n:ℝ)) := Real.rpow_nonneg (zero_le_one.trans h1) _
  have hle := Real.rpow_le_one_of_one_le_of_nonpos h1
    (by linarith only [ha,Nat.cast_nonneg (α:=ℝ) n] : -a-(n:ℝ) ≤ 0)
  rw [he,abs_mul,abs_mul,abs_of_nonneg hpos,abs_of_nonneg (pow_nonneg hz _)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg hz _)) hle


theorem natSucc_mul_inversePowerTaylorCoefficient_succ (n : ℕ) :
    ((n:ℝ)+1)*inversePowerTaylorCoefficient a (n+1) =
      (-a)*inversePowerTaylorCoefficient (a+1) n := by
  have hD : inversePowerDerivativeCoefficient a (n+1) =
      (-a)*inversePowerDerivativeCoefficient (a+1) n := by
    unfold inversePowerDerivativeCoefficient
    rw [Finset.prod_range_succ',Nat.cast_zero,sub_zero,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Nat.cast_succ]
    ring
  unfold inversePowerTaylorCoefficient
  rw [hD,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hN : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hN,show ((n:ℝ)+1) ≠ 0 by positivity]

end NHBandPoisson
