module

public import NHBandPoisson.CrossoverCompactHaarDensityQuadratic
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The Haar density ratio of the nonlinear inverse is approximated
by the linear-filter quadratic. The error is controlled by an
arbitrarily small energy term and a cubic cutoff term. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactHaarPowerLog (b : ℝ) (x : V) : ℝ :=
  Real.log (ginibreExponentialChartDensity (b • x))-Real.log (ginibreExponentialChartDensity x)

set_option maxHeartbeats 4000000 in
theorem exists_abs_sum_crossoverCompactHaarPowerLog_sub_linear_le
    {m A D : ℝ} (hm₀ : 0≤m) (hm : m<1) (hA : 0<A) (hD : 1≤D) :
    ∃ K>0,∀ e>0,∃ δ>0,∀ {J : Type} [Fintype J] (p : J≃J)
      (z x y : J→M) (b r : ℝ), |b|≤D → 0≤r → r≤δ → (∀ i,‖z i‖≤r) →
      (∀ i,‖x i‖≤A*ginibreGeometricMemory p m (fun j ↦ ‖z j‖) i) →
      (∀ i,‖x i-y i‖≤A*ginibreGeometricMemory p m (fun j ↦ ‖z j‖^2) i) →
      let rd := ginibreHermitianCoordinateReadout k
      |(∑ i,crossoverCompactHaarPowerLog b (rd (x i)))-
        (b^2-1)*∑ i,crossoverCompactHaarLogQuadratic (rd (y i))|≤
        e*(∑ i,‖z i‖^2)+K*(Fintype.card J:ℝ)*r^3 := by
  let B := A/(1-m)
  let H := ‖iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V)‖
  have hB : 0<B := div_pos hA (sub_pos.mpr hm)
  have hH : 0≤H := norm_nonneg _
  let K := 1+(D^2+1)*(2*H*B^2)
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro e he
  obtain ⟨d,hd,hTaylor⟩ :=
    exists_abs_sum_crossoverCompactHaarPowerLog_sub_quadratic_le k hD (div_pos he (by positivity : 0<B^2))
  refine ⟨min 1 (d/(2*B)),lt_min zero_lt_one (div_pos hd (by positivity)),?_⟩
  intro J _ p z x y b r hb hr hrδ hz hx hxy rd
  have hX (i : J) : ‖x i‖≤B*r :=
    (hx i).trans ((mul_le_mul_of_nonneg_left
      (ginibreGeometricMemory_le_const p hm₀ hm _ (fun _ ↦ norm_nonneg _) hz i) hA.le).trans_eq (by
        dsimp only [B]; ring))
  have hXY (i : J) : ‖x i-y i‖≤B*r^2 :=
    (hxy i).trans ((mul_le_mul_of_nonneg_left
      (ginibreGeometricMemory_le_const p hm₀ hm _ (fun _ ↦ sq_nonneg _)
        (fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (hz j) 2) i) hA.le).trans_eq (by
          dsimp only [B]; ring))
  have hY (i : J) : ‖y i‖≤2*B*r := by
    have h := norm_sub_le (x i) (x i-y i)
    rw [sub_sub_cancel] at h
    have hR : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr (hrδ.trans (min_le_left _ _)))]
    nlinarith only [h,hX i,hXY i,mul_le_mul_of_nonneg_left hR hB.le]
  have hRd (Z : M) : ‖rd Z‖≤‖Z‖ := norm_ginibreHermitianCoordinateReadout_le_operator Z
  have hSmall (i : J) : ‖rd (x i)‖<d := by
    have h := (le_div_iff₀ (show 0<2*B by positivity)).mp (hrδ.trans (min_le_right _ _))
    refine (hRd _).trans_lt ((hX i).trans_lt ?_)
    linarith
  have hEnergy : (∑ i,‖rd (x i)‖^2)≤B^2*∑ i,‖z i‖^2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hRd (x i)) 2).trans
      (sum_pow_ginibreGeometricMemory_bounds p hm₀ hm hA.le _ _
        (fun i ↦ norm_nonneg (x i)) (fun i ↦ norm_nonneg (z i)) hx).1
  let Q := @crossoverCompactHaarLogQuadratic k
  let F := ∑ i,crossoverCompactHaarPowerLog b (rd (x i))
  let U := (b^2-1)*∑ i,Q (rd (x i))
  let V₀ := (b^2-1)*∑ i,Q (rd (y i))
  have hOne : |F-U|≤e*∑ i,‖z i‖^2 := by
    refine (hTaylor (fun i ↦ rd (x i)) b hb hSmall).trans ?_
    refine (mul_le_mul_of_nonneg_left hEnergy (by positivity)).trans_eq ?_
    field_simp [hB.ne']
  have hLocal (i : J) : |Q (rd (x i))-Q (rd (y i))|≤(2*H*B^2)*r^3 := by
    have hM : max ‖rd (x i)‖ ‖rd (y i)‖≤2*B*r :=
      max_le ((hRd _).trans ((hX i).trans (by nlinarith only [mul_nonneg hB.le hr]))) ((hRd _).trans (hY i))
    have hDiff : ‖rd (x i)-rd (y i)‖≤B*r^2 := by
      rw [← map_sub]
      exact (hRd _).trans (hXY i)
    refine (abs_crossoverCompactHaarLogQuadratic_sub_le _ _).trans ?_
    calc
      _ ≤ H*(2*B*r)*(B*r^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM hH) hDiff (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hTwo : |U-V₀|≤K*(Fintype.card J:ℝ)*r^3 := by
    have hβ : |b^2-1|≤D^2+1 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _),abs_one,← sq_abs b]
      gcongr)
    dsimp only [U,V₀]
    rw [← mul_sub,abs_mul,← Finset.sum_sub_distrib]
    have hf : |∑ i,(Q (rd (x i))-Q (rd (y i)))|≤(Fintype.card J:ℝ)*((2*H*B^2)*r^3) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hLocal i).trans_eq
        (by simp [nsmul_eq_mul]))
    refine (mul_le_mul hβ hf (abs_nonneg _) (by positivity)).trans ?_
    dsimp only [K]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)) (pow_nonneg hr 3)]
  have hEq : F-V₀=(F-U)+(U-V₀) := by ring
  change |F-V₀|≤_
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add hOne hTwo)

end NHBandPoisson
