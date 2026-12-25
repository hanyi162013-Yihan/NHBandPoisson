module

public import NHBandPoisson.GinibreCayleyHaarMeasure
public import NHBandPoisson.GinibreExponentialCayley
public import NHBandPoisson.GinibreSmoothParity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The exact exponential-chart density has a quadratic logarithmic correction. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "V" => (F × F → ℝ)

theorem contDiffAt_det_of_entries {E R I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NontriviallyNormedField R] [NormedAlgebra ℝ R] [Fintype I]
    [DecidableEq I] {A : E → Matrix I I R} {n : WithTop ℕ∞} {x : E}
    (h : ∀ i j, ContDiffAt ℝ n (fun y ↦ A y i j) x) :
    ContDiffAt ℝ n (fun y ↦ (A y).det) x := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  have hProd (s : Finset I) : ContDiffAt ℝ n (fun y ↦ ∏ i ∈ s, A y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c:=(1:R)))
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h (σ i) i).mul ih
  exact hProd Finset.univ

private theorem contDiffAt_det_continuousLinearMap {I E : Type*} [Fintype I]
    [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → (I → ℝ) →L[ℝ] (I → ℝ)} {x : E}
    (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun y ↦ (f y).det) x := by
  have h (y : E) : (f y).det = ((f y).toLinearMap.toMatrix').det :=
    (LinearMap.det_toMatrix' (f y).toLinearMap).symm
  simp only [h]
  apply contDiffAt_det_of_entries
  intro i j
  simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
  exact (ContinuousLinearMap.proj i).contDiff.contDiffAt.comp x
    (hf.clm_apply contDiffAt_const)

def ginibreExponentialChartDensity (x : V) : ℝ :=
  ginibreCayleyDensity (ginibreHermitianCoordinateMap k (ginibreExponentialCayley x)) *
    |(fderiv ℝ (ginibreExponentialCayley (k:=k)) x).det|

private theorem ginibreCayleyDensity_coords_even (x : V) :
    ginibreCayleyDensity (ginibreHermitianCoordinateMap k (-x)) =
      ginibreCayleyDensity (ginibreHermitianCoordinateMap k x) := by
  have hH : (ginibreHermitianCoordinateMap k x).IsHermitian := by
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have hD : ginibreCayleyDenominator (-(ginibreHermitianCoordinateMap k x)) =
      (ginibreCayleyDenominator (ginibreHermitianCoordinateMap k x))ᴴ := by
    rw [ginibreCayleyDenominator_conjTranspose _ hH,ginibreCayleyDenominator,
      ginibreCayleyNumerator,smul_neg,sub_neg_eq_add]
  simp only [map_neg,ginibreCayleyDensity,hD,Matrix.det_conjTranspose,norm_star]

private theorem contDiffAt_ginibreCayleyDensity_coords (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x : V ↦ ginibreCayleyDensity (ginibreHermitianCoordinateMap k x)) 0 := by
  let D (x : V) := ginibreCayleyDenominator (ginibreHermitianCoordinateMap k x)
  have hD₀ : D 0=1 := by simp [D,ginibreCayleyDenominator]
  have hD (i j : F) : ContDiffAt ℝ n (fun x : V ↦ D x i j) 0 := by
    let l : V →ₗ[ℝ] ℂ :=
      { toFun := fun x ↦ (ginibreHermitianCoordinateMap k x) i j
        map_add' := by intro x y; rw [map_add,Matrix.add_apply]
        map_smul' := by intro t x; rw [map_smul,Matrix.smul_apply]; rfl }
    change ContDiffAt ℝ n (fun x : V ↦ (1:M) i j - Complex.I*(l x)) 0
    exact contDiffAt_const.sub (contDiffAt_const.mul l.toContinuousLinearMap.contDiff.contDiffAt)
  have hd := contDiffAt_det_of_entries hD
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp (0:V) hd
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp (0:V) hd
  have hSq : ContDiffAt ℝ n (fun x : V ↦ Complex.normSq (D x).det) 0 := by
    simp only [Complex.normSq_apply]
    exact (hRe.mul hRe).add (hIm.mul hIm)
  have hPow := hSq.pow k
  have h0 : Complex.normSq (D 0).det ^ k ≠ 0 := by simp [hD₀]
  have hInv := (contDiffAt_inv (𝕜:=ℝ) h0).comp 0 hPow
  have hEq : (fun x : V ↦ ginibreCayleyDensity (ginibreHermitianCoordinateMap k x)) =
      fun x : V ↦ (Complex.normSq (D x).det^k)⁻¹ := by
    funext x
    simp only [ginibreCayleyDensity,D,Complex.normSq_eq_norm_sq,← pow_mul]
  rw [hEq]
  exact hInv

private theorem ginibreExponentialChartJacobian_zero :
    (fderiv ℝ (@ginibreExponentialCayley k) 0).det=(1/2:ℝ)^(k*k) := by
  rw [hasFDerivAt_ginibreExponentialCayley_zero.fderiv]
  change (((1/2:ℝ) • (LinearMap.id : V →ₗ[ℝ] V)).det)=(1/2:ℝ)^(k*k)
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_fin]

theorem ginibreExponentialChartDensity_zero :
    ginibreExponentialChartDensity (0:V)=(1/2:ℝ)^(k*k) := by
  rw [ginibreExponentialChartDensity,ginibreExponentialCayley_zero,map_zero,
    ginibreExponentialChartJacobian_zero,abs_of_pos (by positivity)]
  simp [ginibreCayleyDensity,ginibreCayleyDenominator]

theorem eventually_ginibreExponentialChartDensity_pos :
    ∀ᶠ x : V in 𝓝 0, 0<ginibreExponentialChartDensity x := by
  let D (x : V) := (fderiv ℝ (ginibreExponentialCayley (k:=k)) x).det
  have hD : ContinuousAt D 0 := (contDiffAt_det_continuousLinearMap
    ((contDiffAt_ginibreExponentialCayley (k:=k) 3).fderiv_right (m:=2) (by norm_num))).continuousAt
  have hD₀ : 0<D 0 := by rw [show D 0=_ from ginibreExponentialChartJacobian_zero]; positivity
  filter_upwards [hD.eventually (Ioi_mem_nhds hD₀)] with x hx
  have hx' : 0<D x := hx
  have hp := ginibreCayleyCoordinateDensity_pos (ginibreExponentialCayley x)
  have hp' := ENNReal.ofReal_pos.mp hp
  exact mul_pos hp' (abs_pos.mpr hx'.ne')

theorem contDiffAt_ginibreExponentialChartDensity :
    ContDiffAt ℝ 2 (@ginibreExponentialChartDensity k) 0 := by
  let D (x : V) := (fderiv ℝ (ginibreExponentialCayley (k:=k)) x).det
  have hD : ContDiffAt ℝ 2 D 0 := contDiffAt_det_continuousLinearMap
    ((contDiffAt_ginibreExponentialCayley (k:=k) 3).fderiv_right (by norm_num))
  have hD₀ : 0<D 0 := by rw [show D 0=_ from ginibreExponentialChartJacobian_zero]; positivity
  have hρ := (contDiffAt_ginibreCayleyDensity_coords (k:=k) 2)
  have hθ := contDiffAt_ginibreExponentialCayley (k:=k) 2
  rw [← ginibreExponentialCayley_zero (k:=k)] at hρ
  apply ((hρ.comp 0 hθ).mul hD).congr_of_eventuallyEq
  filter_upwards [hD.continuousAt.eventually (Ioi_mem_nhds hD₀)] with x hx
  change _ * |D x| = _ * D x
  rw [abs_of_pos hx]
  rfl

theorem exists_abs_log_ginibreExponentialChartDensity_sub_le_sq (k₀ : ℕ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∀ x : Fin k₀ × Fin k₀ → ℝ, ‖x‖<r →
      0<ginibreExponentialChartDensity x ∧
      |Real.log (ginibreExponentialChartDensity x)-
        Real.log (ginibreExponentialChartDensity (0 : Fin k₀ × Fin k₀ → ℝ))| ≤ C*‖x‖^2 := by
  let D := @ginibreExponentialChartDensity k₀
  have h0 : 0<D 0 := by rw [show D 0=_ from ginibreExponentialChartDensity_zero]; positivity
  have hDiff : ContDiffAt ℝ 2 (Real.log ∘ D) 0 :=
    (Real.contDiffAt_log.mpr h0.ne').comp 0 contDiffAt_ginibreExponentialChartDensity
  have hEven : ∀ᶠ x in 𝓝 (0 : Fin k₀ × Fin k₀ → ℝ), (Real.log ∘ D) (-x)=(Real.log ∘ D) x := by
    have hD := eventually_fderiv_even_of_eventually_odd
      (contDiffAt_ginibreExponentialCayley (k:=k₀) 1) eventually_ginibreExponentialCayley_odd
    filter_upwards [hD,eventually_ginibreExponentialCayley_odd (k:=k₀)] with x hx hθ
    change Real.log (ginibreExponentialChartDensity (-x)) =
      Real.log (ginibreExponentialChartDensity x)
    rw [ginibreExponentialChartDensity,ginibreExponentialChartDensity,hθ,hx,
      ginibreCayleyDensity_coords_even]
  obtain ⟨C,r,hC,hr,hBound⟩ := exists_norm_sub_le_sq_of_eventually_even hDiff hEven
  obtain ⟨s,hs,hPos⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_ginibreExponentialChartDensity_pos (k:=k₀))
  refine ⟨C,min r s,hC,lt_min hr hs,fun x hx ↦ ⟨?_,?_⟩⟩
  · exact hPos x (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.trans_le (min_le_right _ _)))
  · simpa only [Function.comp_apply,Real.norm_eq_abs] using hBound x (hx.trans_le (min_le_left _ _))

end NHBandPoisson
