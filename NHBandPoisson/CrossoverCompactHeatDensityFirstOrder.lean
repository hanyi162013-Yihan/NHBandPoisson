module

public import NHBandPoisson.CrossoverCompactHaarDensityQuadratic
public import NHBandPoisson.CrossoverCompactHeatQuadraticGaussian

/-! In standardized Frobenius coordinates, the first-order correction
to the compact heat density consists of a time term, the heat
Jacobian term, and the Haar volume term. -/

@[expose] public noncomputable section

open Filter Set Matrix
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactStandardHaarQuadratic (k₀ : ℕ) (x : Fin k₀×Fin k₀→ℝ) : ℝ :=
  crossoverCompactHaarLogQuadratic (crossoverCompactHeatCoordinates 1 x)

theorem crossoverCompactHeatCoordinates_eq_smul_one (t : ℝ) (x : V) :
    crossoverCompactHeatCoordinates t x=Real.sqrt t • crossoverCompactHeatCoordinates 1 x := by
  funext p
  simp only [crossoverCompactHeatCoordinates,Real.sqrt_one,one_mul,Pi.smul_apply,smul_eq_mul]
  ring

private theorem crossoverCompactHeatQuadratic_heatCoordinates {t : ℝ} (ht : 0<t) (x : V) :
    crossoverCompactHeatQuadratic (ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x))=
      t*crossoverCompactStandardHeatQuadratic k x := by
  let X := ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)
  have hT : X.trace.re=Real.sqrt t*(∑ i : Fin k,x (i,i)) := by
    simp only [X,ginibreHermitianCoordinateMap_apply,Matrix.trace,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_diag,Complex.ofReal_re]
    simp [crossoverCompactHeatCoordinates,crossoverCompactFrobeniusWeight]
  rw [crossoverCompactHeatQuadratic,hT,ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht,
    mul_pow,Real.sq_sqrt ht.le,crossoverCompactStandardHeatQuadratic]
  ring

private theorem exp_neg_half_inv_le_eight_sq {t : ℝ} (ht : 0<t) :
    Real.exp (-1/(2*t))≤8*t^2 := by
  have hp : 0<(1/(2*t):ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp (1/(2*t)) hp.le 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,mul_one] at h
  have h' := one_div_le_one_div_of_le (show 0<(1/(2*t))^2/2 by positivity) h
  rw [neg_div,Real.exp_neg,← one_div]
  refine h'.trans_eq ?_
  field_simp
  ring

theorem tendsto_crossoverCompactHaarLog_div (x : V) (t : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Real.log (ginibreExponentialChartDensity (crossoverCompactHeatCoordinates (t n) x))-
      Real.log (ginibreExponentialChartDensity (0:V)))/t n) atTop (𝓝 (crossoverCompactStandardHaarQuadratic k x)) := by
  let y n := crossoverCompactHeatCoordinates (t n) x
  let E := ∑ p,x p^2
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hRadius : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.continuousAt.tendsto.comp ht₀).mul_const (Real.sqrt E))
    rw [Real.sqrt_zero,zero_mul] at h
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_crossoverCompactHeatCoordinates_le (t n) x) h
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε/(1+E)
  have hc : 0<c := div_pos hε (by positivity)
  obtain ⟨r,hr,hApprox⟩ := exists_abs_ginibreExponentialChartLog_sub_quadratic_le k hc
  filter_upwards [hRadius.eventually_lt_const hr] with n hn
  have hNorm : ‖y n‖^2≤t n*E := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverCompactHeatCoordinates_le (t n) x) 2
    rwa [mul_pow,Real.sq_sqrt (ht n).le,Real.sq_sqrt hE] at h
  have hQ : crossoverCompactHaarLogQuadratic (y n)=t n*crossoverCompactStandardHaarQuadratic k x := by
    dsimp only [y]
    rw [crossoverCompactHeatCoordinates_eq_smul_one,crossoverCompactHaarLogQuadratic_smul,Real.sq_sqrt (ht n).le]
    rfl
  have h := (hApprox (y n) hn).trans (mul_le_mul_of_nonneg_left hNorm hc.le)
  rw [hQ] at h
  change dist ((Real.log (ginibreExponentialChartDensity (y n))-
    Real.log (ginibreExponentialChartDensity (0:V)))/t n) _ < ε
  rw [Real.dist_eq,div_sub' (ht n).ne',abs_div,abs_of_pos (ht n)]
  apply (div_lt_iff₀ (ht n)).mpr
  have hLess : c*E<ε := by
    calc
      _ < c*(1+E) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = ε := by dsimp only [c]; field_simp
  refine h.trans_lt ?_
  calc
    _ = (c*E)*t n := by ring
    _ < ε*t n := mul_lt_mul_of_pos_right hLess (ht n)

theorem tendsto_crossoverCompactHeatGaussianDensity_log_div (x : V) (t : ℕ→ℝ)
    (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (crossoverCompactHeatGaussianDensity (t n) x)/t n) atTop
      (𝓝 (crossoverCompactHeatTimeCoefficient k+crossoverCompactStandardHeatQuadratic k x+
        crossoverCompactStandardHaarQuadratic k x)) := by
  let y n := crossoverCompactHeatCoordinates (t n) x
  let X n := ginibreHermitianCoordinateMap k (y n)
  let u n := ginibreHermitianCoordinateExp (y n)
  let E := ∑ p,x p^2
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHS (n : ℕ) : ginibreHilbertSchmidtSq (X n)=t n*E :=
    ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates (ht n) x
  have hX (n : ℕ) : (X n).IsHermitian := by
    dsimp only [X]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hU (n : ℕ) : (u n).val=ginibreMatrixExponential (Complex.I • X n) := by
    dsimp only [u,X]
    rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
  obtain ⟨T,r,A,B,hT,hr,hA,hB,hApprox⟩ := exists_ginibreAngularHeatLogRatio_correction k
  have hSmall : ∀ᶠ n in atTop,t n*E<r := by
    have h := ht₀.mul_const E
    rw [zero_mul] at h
    exact h.eventually_lt_const hr
  let R n := ginibreAngularHeatLogRatio k (t n) (X n) (u n)
  let a := crossoverCompactHeatTimeCoefficient k+crossoverCompactStandardHeatQuadratic k x
  have hHeat : Tendsto (fun n ↦ R n/t n) atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (show Tendsto (fun n ↦ (8*A+B*E^2)*t n) atTop (𝓝 0) from by
      simpa only [mul_zero] using ht₀.const_mul (8*A+B*E^2))
    filter_upwards [ht₀.eventually_lt_const hT,hSmall] with n hn hrn
    have h := (hApprox (t n) (ht n) hn.le (X n) (hX n) ((hHS n).symm ▸ hrn) (u n) (hU n)).2
    have hR : |R n-t n*a|≤(8*A+B*E^2)*(t n)^2 := by
      have hQ := crossoverCompactHeatQuadratic_heatCoordinates (ht n) x
      change crossoverCompactHeatQuadratic (X n)=_ at hQ
      rw [hHS n,hQ,← mul_add] at h
      exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left (exp_neg_half_inv_le_eight_sq (ht n)) hA.le)
        le_rfl)).trans_eq (by ring)
    rw [Real.norm_eq_abs,div_sub' (ht n).ne',abs_div,abs_of_pos (ht n)]
    apply (div_le_iff₀ (ht n)).mpr
    exact hR.trans_eq (by ring)
  have hHaar := tendsto_crossoverCompactHaarLog_div x t ht ht₀
  refine (hHeat.add hHaar).congr' ?_
  obtain ⟨_,s,_,hs,hHaarPos⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k
  have hRadius : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.continuousAt.tendsto.comp ht₀).mul_const (Real.sqrt E))
    rw [Real.sqrt_zero,zero_mul] at h
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_crossoverCompactHeatCoordinates_le (t n) x) h
  filter_upwards [ht₀.eventually_lt_const hT,hSmall,hRadius.eventually_lt_const hs] with n hn hrn hsn
  have hPos := (hApprox (t n) (ht n) hn.le (X n) (hX n) ((hHS n).symm ▸ hrn) (u n) (hU n)).1
  have hExp : -ginibreHilbertSchmidtSq (X n)/(2*t n)=-E/2 := by rw [hHS n]; field_simp [(ht n).ne']
  have hD₀ : 0<ginibreExponentialChartDensity (0:V) := (hHaarPos 0 (by simpa only [norm_zero] using hs)).1
  have hDP := (hHaarPos (y n) hsn).1
  have hRatio : 0<ginibreUnitaryHeatReal k (t n) (u n)/
      (ginibreHeatGaussianPrefactor k (t n)*Real.exp (-E/2)) :=
    div_pos hPos (mul_pos (ginibreHeatGaussianPrefactor_pos _ _ (ht n)) (Real.exp_pos _))
  rw [← add_div]
  congr 1
  dsimp only [R,ginibreAngularHeatLogRatio]
  rw [hExp]
  change _=Real.log ((ginibreUnitaryHeatReal k (t n) (u n)/(ginibreHeatGaussianPrefactor k (t n)*Real.exp (-E/2)))*
    (ginibreExponentialChartDensity (y n)/ginibreExponentialChartDensity (0:V)))
  rw [Real.log_mul hRatio.ne' (div_pos hDP hD₀).ne',Real.log_div hDP.ne' hD₀.ne']

end NHBandPoisson
