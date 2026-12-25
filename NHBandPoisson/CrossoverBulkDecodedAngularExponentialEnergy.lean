module

public import NHBandPoisson.CrossoverBulkDecodedAngularEnergy
public import NHBandPoisson.CrossoverCriticalAngularEnergy
public import NHBandPoisson.CrossoverSourceCompactChartEnergy

/-! The decoded angular chart energy inherits fixed exponential
moments from the total step energy of the compact heat bridge. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

set_option maxHeartbeats 2500000 in
theorem exists_eventually_lintegral_exp_crossoverBulkDecodedAngularEnergy_le
    {T b C e A : ℝ} (hT : 0<T) (hb : 0≤b) (hb' : b<1) (hC : 0≤C) (hA : 0≤A)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) (hHerm : ∀ u,(ζ u).IsHermitian)
    (hExp : ∀ u,ginibreAngularStepEnergy u<e →
      ginibreMatrixExponential (Complex.I • ζ u)=u.val)
    (hZero : ∀ u,e≤ginibreAngularStepEnergy u → ζ u=0)
    (hNorm : ∀ u,ginibreMatrixOperatorNorm (ζ u)≤Real.pi/((k+1:ℕ)+1:ℝ))
    (Z : ∀ n,(J[l n]→G)→V[l n]) (anchor : ∀ n,(J[l n]→G)→G)
    (hMem : ∀ n x i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)≤
      C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ n in atTop,
      let ν := ginibreSpectralHeatBridge (k+1) (t n) (l n)
      let E (x : J[l n]→G) := ∑ i,‖crossoverCenterPhysicalAngularLog (anchor n x) (Z n x) i‖^2
      (∫⁻ x,ENNReal.ofReal (Real.exp (A*E x)) ∂ν)≤ENNReal.ofReal B := by
  let d : ℝ := ((k+1:ℕ):ℝ)
  let Q := (d*(Real.pi/2))^2
  let P := ((d*C)/(1-b))^2
  have hζ (u : G) : (ginibreMatrixOperatorNorm (ζ u))^2≤Q*ginibreAngularStepEnergy u := by
    by_cases hu : ginibreAngularStepEnergy u<e
    · have hP : d*ginibreMatrixOperatorNorm (ζ u)≤Real.pi := by
        refine (mul_le_mul_of_nonneg_left (hNorm u) (by positivity : 0≤d)).trans ?_
        change d*(Real.pi/(d+1))≤Real.pi
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<d+1)]
        nlinarith only [Real.pi_pos]
      have hH : ginibreHilbertSchmidtSq (ζ u)≤Real.pi^2 := by
        refine (ginibreHilbertSchmidtSq_le_operator (ζ u)).trans ?_
        change d^2*(ginibreMatrixOperatorNorm (ζ u))^2≤Real.pi^2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤d) (NNReal.coe_nonneg _)) hP 2
      have h := norm_ginibreHermitian_le_sqrt_angularStepEnergy (ζ u) (hHerm u) u
        (hExp u hu).symm hH
      change ginibreMatrixOperatorNorm (ζ u)≤d*(Real.pi/2)*Real.sqrt (ginibreAngularStepEnergy u) at h
      have h₂ := pow_le_pow_left₀ (NNReal.coe_nonneg _) h 2
      rwa [mul_pow,Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at h₂
    · rw [hZero u (le_of_not_gt hu)]
      have h : ginibreMatrixOperatorNorm (0:M)=0 := by
        open scoped Matrix.Norms.Operator in
          exact norm_zero
      rw [h,zero_pow (by decide : (2:ℕ)≠0)]
      exact mul_nonneg (sq_nonneg _) (ginibreAngularStepEnergy_nonneg _)
  obtain ⟨t₀,B,ht₀',hB,hMoment⟩ := exists_ginibreSpectralHeatBridge_total_energy_fixed_exp_le
    (k+1) (Nat.succ_pos _) (a:=T/2) (b:=T+1) (A:=A*(P*Q)) (by positivity) (by linarith) (by positivity)
  refine ⟨B,hB,?_⟩
  filter_upwards [hl.eventually_ge_atTop 1,ht₀.eventually_le_const ht₀',
    hTime.eventually_const_le (show T/2<T by linarith),hTime.eventually_le_const (show T<T+1 by linarith)]
    with n hn hSmall hLo hHi ν E
  refine (lintegral_mono (g:=fun x ↦ ENNReal.ofReal (Real.exp ((A*(P*Q))*ginibreTotalStepEnergy x))) ?_).trans
    (hMoment (ht n) hSmall _ hn hLo hHi)
  intro x
  let z := ginibreCyclicCoordinateMatrix (Z n x)
  have hz : (∑ i,‖z i‖^2)≤P*(∑ i,ginibreMatrixOperatorNorm (ζ (x i))^2) := by
    refine (sum_pow_ginibreGeometricMemory_bounds (finRotate (l n+1)).symm hb hb'
      (show 0≤d*C by positivity) (fun i ↦ ‖z i‖) (fun i ↦ ginibreMatrixOperatorNorm (ζ (x i)))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ NNReal.coe_nonneg _) ?_).1
    intro i
    refine (l2_norm_le_rank_mul_ginibreMatrixOperatorNorm (z i)).trans ?_
    have hd : (k+1:ℝ)=d := by simp only [d,Nat.cast_add,Nat.cast_one]
    rw [hd]
    change d*ginibreMatrixOperatorNorm (z i)≤
      d*C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMem n x i) (by positivity : 0≤d)
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) ↦ hζ (x i))
  rw [← Finset.mul_sum] at hSum
  have hE : E x≤(P*Q)*ginibreTotalStepEnergy x := by
    change (∑ i,‖crossoverCenterPhysicalAngularLog (anchor n x) (Z n x) i‖^2)≤_
    simp only [norm_crossoverCenterPhysicalAngularLog_eq]
    exact hz.trans ((mul_le_mul_of_nonneg_left hSum (sq_nonneg _)).trans_eq (by rw [mul_assoc]; rfl))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left hE hA).trans_eq (by ring)

end NHBandPoisson
