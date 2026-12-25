module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import NHBandPoisson.GinibreExponentialHaarRestrict
public import NHBandPoisson.GinibreMatrixHeatLocalLog

/-! In standardized Frobenius coordinates the local heat density
times Haar volume has a controlled density ratio to the flat Gaussian. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactHeatCoordinates (t : ℝ) (x : V) : V :=
  fun p ↦ crossoverCompactFrobeniusWeight p*(Real.sqrt t*x p)

def crossoverCompactHeatGaussianDensity (t : ℝ) (x : V) : ℝ :=
  let y := crossoverCompactHeatCoordinates t x
  let u := ginibreHermitianCoordinateExp y
  let E := ∑ p, x p ^ 2
  (ginibreUnitaryHeatReal k t u/(ginibreHeatGaussianPrefactor k t*Real.exp (-E/2)))*
    (ginibreExponentialChartDensity y/ginibreExponentialChartDensity (0:V))

theorem norm_crossoverCompactHeatCoordinates_le (t : ℝ) (x : V) :
    ‖crossoverCompactHeatCoordinates t x‖≤Real.sqrt t*Real.sqrt (∑ p,x p^2) := by
  let E := ∑ p,x p^2
  have hE : 0≤E := Finset.sum_nonneg fun p _ ↦ sq_nonneg (x p)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  intro p
  have hW : |crossoverCompactFrobeniusWeight p|≤1 := by
    unfold crossoverCompactFrobeniusWeight
    split_ifs
    · norm_num
    · have h : 1≤Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_le_one_of_one_le₀ h
  have hx : |x p|≤Real.sqrt E := (Real.le_sqrt (abs_nonneg _) hE).mpr (by
    rw [sq_abs]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (x q)) (Finset.mem_univ p))
  simp only [crossoverCompactHeatCoordinates,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 1*(Real.sqrt t*Real.sqrt E) :=
      mul_le_mul hW (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates {t : ℝ} (ht : 0<t) (x : V) :
    ginibreHilbertSchmidtSq (ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)) =
      t*(∑ p,x p^2) := by
  have h : ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)=
      crossoverCompactFrobeniusCoordinates k (fun p ↦ Real.sqrt t*x p) := by
    rw [crossoverCompactFrobeniusCoordinates_apply,ginibreHermitianCoordinateMap_apply]
    rfl
  rw [h,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
  simp only [mul_pow,Real.sq_sqrt ht.le,Finset.mul_sum]

theorem exists_crossoverCompactHeatGaussianDensity_log_le (k : ℕ) :
    ∃ t₀ ε C : ℝ, 0<t₀ ∧ 0<ε ∧ 0<C ∧
      ∀ (t : ℝ),0<t → t≤t₀ → ∀ x : Fin k×Fin k→ℝ,
      t*(∑ p,x p^2)<ε →
      0<crossoverCompactHeatGaussianDensity t x ∧
      |Real.log (crossoverCompactHeatGaussianDensity t x)|≤C*t*(1+∑ p,x p^2) := by
  obtain ⟨T,ε₀,A,hT,hε₀,hA,H⟩ := exists_ginibreHeatMatrixLog_relative k
  obtain ⟨B,r,hB,hr,HU⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k
  refine ⟨T,min ε₀ (r^2),A+B,hT,lt_min hε₀ (sq_pos_of_pos hr),by positivity,?_⟩
  intro t ht htT x hx
  let E := ∑ p,x p^2
  let y := crossoverCompactHeatCoordinates t x
  let X := ginibreHermitianCoordinateMap k y
  let u := ginibreHermitianCoordinateExp y
  have hE : 0≤E := Finset.sum_nonneg fun p _ ↦ sq_nonneg (x p)
  have hNorm : ‖y‖^2≤t*E := by
    have h := pow_le_pow_left₀ (norm_nonneg y) (norm_crossoverCompactHeatCoordinates_le t x) 2
    rwa [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hE] at h
  have hy : ‖y‖<r := by
    by_contra! h
    exact (not_le_of_gt ((lt_of_lt_of_le hx (min_le_right _ _))))
      ((pow_le_pow_left₀ hr.le h 2).trans hNorm)
  have hHS : ginibreHilbertSchmidtSq X=t*E :=
    ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht x
  have hX : X.IsHermitian := by
    dsimp only [X]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates y
  have hU : u.val=ginibreMatrixExponential (Complex.I • X) := by
    rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
  obtain ⟨hRp,hRl⟩ := H t ht htT X hX (hHS.symm ▸ hx.trans_le (min_le_left _ _)) u hU
  have hEx : -ginibreHilbertSchmidtSq X/(2*t)=-E/2 := by rw [hHS]; field_simp
  rw [hEx] at hRp hRl
  obtain ⟨hDp,hDl⟩ := HU y hy
  have hD₀ : 0<ginibreExponentialChartDensity (0:(Fin k×Fin k→ℝ)) :=
    (HU 0 (by simpa only [norm_zero] using hr)).1
  let R := ginibreUnitaryHeatReal k t u/(ginibreHeatGaussianPrefactor k t*Real.exp (-E/2))
  let D := ginibreExponentialChartDensity y/ginibreExponentialChartDensity (0:(Fin k×Fin k→ℝ))
  change 0<R*D ∧ |Real.log (R*D)|≤_
  refine ⟨mul_pos hRp (div_pos hDp hD₀),?_⟩
  rw [Real.log_mul hRp.ne' (div_pos hDp hD₀).ne']
  calc
    _ ≤ |Real.log R|+|Real.log D| := abs_add_le _ _
    _ ≤ A*(t+t*E)+B*(t*E) := by
      refine add_le_add ?_ ?_
      · simpa only [hHS] using hRl
      · dsimp only [D]
        rw [Real.log_div hDp.ne' hD₀.ne']
        exact hDl.trans (mul_le_mul_of_nonneg_left hNorm hB.le)
    _ ≤ _ := by nlinarith only [mul_nonneg hB.le ht.le]

theorem tendsto_crossoverCompactHeatGaussianDensity (x : V)
    (t : ℕ→ℝ) (h₀ : ∀ᶠ n in atTop,0<t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverCompactHeatGaussianDensity (t n) x) atTop (𝓝 1) := by
  obtain ⟨T,ε,C,hT,hε,hC,H⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  let E := ∑ p,x p^2
  have hSmall : ∀ᶠ n in atTop,t n*E<ε := by
    have h := ht.mul_const E
    rw [zero_mul] at h
    exact h.eventually_lt_const hε
  have hEval : ∀ᶠ n in atTop,0<crossoverCompactHeatGaussianDensity (t n) x ∧
      |Real.log (crossoverCompactHeatGaussianDensity (t n) x)|≤C*t n*(1+E) := by
    filter_upwards [h₀,ht.eventually_lt_const hT,hSmall] with n hPos hT' hSmall'
    exact H (t n) hPos hT'.le x hSmall'
  have hLim : Tendsto (fun n ↦ C*t n*(1+E)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ht.const_mul C).mul_const (1+E)
  have hLog : Tendsto (fun n ↦ Real.log (crossoverCompactHeatGaussianDensity (t n) x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hLim
    simpa only [Real.norm_eq_abs] using hEval.mono fun n hn ↦ hn.2
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hLog
  rw [Real.exp_zero] at hExp
  refine hExp.congr' (hEval.mono fun n hn ↦ ?_)
  exact Real.exp_log hn.1

end NHBandPoisson
