module

public import NHBandPoisson.CrossoverCenterAngularDeterminantLimit
public import NHBandPoisson.CrossoverCenterAngularGaussianReference
public import NHBandPoisson.GinibreRingInverseSummability
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The summable angular trace-log is stable under the quadratic
coordinate error of the nonlinear compact chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_trace_mul_sub_trace_mul_le (A B X Y : M[k]) :
    ‖(A*B).trace-(X*Y).trace‖ ≤
      (k:ℝ)*(‖A-X‖*‖B‖+‖X‖*‖B-Y‖) := by
  rw [← Matrix.trace_sub, show A*B-X*Y=(A-X)*B+X*(B-Y) by noncomm_ring]
  refine (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _).trans ?_
  change (k:ℝ)*‖(A-X)*B+X*(B-Y)‖ ≤ _
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (Nat.cast_nonneg _)

set_option maxHeartbeats 4400000 in
theorem exists_norm_crossoverCenterAngularQuadraticCoefficient_sub_le (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ (X Y : Fin (l+1)→M[k]) {r s e : ℝ},
      (∀ i, ‖X i‖≤r) → (∀ i, ‖Y i‖≤s) → (∀ i, ‖X i-Y i‖≤e) →
      ‖crossoverCenterAngularQuadraticCoefficient X-crossoverCenterAngularQuadraticCoefficient Y‖ ≤
        C*(l+1:ℝ)*e*(r+s) := by
  obtain ⟨A,q,hA,hq,hq₁,hCoeff⟩ := exists_crossoverCenterAngularTraceLogLag_geometric
  let B := A*(2*(1-q)⁻¹)
  have hB : 0<B := by unfold B; positivity
  refine ⟨1+(k:ℝ)/2*B*k,by positivity,?_⟩
  intro l hl X Y r s e hX hY hXY
  have hr : 0≤r := (norm_nonneg _).trans (hX 0)
  have hs : 0≤s := (norm_nonneg _).trans (hY 0)
  have he : 0≤e := (norm_nonneg _).trans (hXY 0)
  let f (i j : Fin (l+1)) := (X i*X j).trace-(Y i*Y j).trace
  let b := (k:ℝ)*e*(r+s)
  have hb : 0≤b := by unfold b; positivity
  have hPair (i j : Fin (l+1)) : ‖f i j‖≤b := by
    refine (norm_trace_mul_sub_trace_mul_le _ _ _ _).trans ?_
    unfold b
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (hXY i) (hX j) (norm_nonneg _) he)
        (mul_le_mul (hY i) (hXY j) (norm_nonneg _) hs)) (Nat.cast_nonneg k)).trans_eq ?_
    ring
  have hSumCoeff : (∑ h : Fin (l+1), ‖crossoverCenterAngularTraceLogLag h‖)≤B := by
    unfold B
    calc
      _ ≤ ∑ h : Fin (l+1), A*q^(cyclicBlockDistance h 0) :=
        Finset.sum_le_sum fun h _ ↦ hCoeff l hl h
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simp_rw [cyclicBlockDistance_comm _ (0:Fin (l+1))]
        exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le 0 hq.le hq₁) hA.le
  have hLag (h : Fin (l+1)) : ‖∑ i, f i (i+h)‖≤(l+1:ℝ)*b := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (l+1), b := Finset.sum_le_sum fun i _ ↦ hPair i (i+h)
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  unfold crossoverCenterAngularQuadraticCoefficient
  rw [crossoverEdgeTraceLogCoefficient_center_angular_eq_lag,
    crossoverEdgeTraceLogCoefficient_center_angular_eq_lag,← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← Finset.sum_sub_distrib]
  change ‖((k:ℂ)/2)*(∑ h : Fin (l+1), crossoverCenterAngularTraceLogLag h*∑ i, f i (i+h))‖≤_
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
  have hBound : ‖∑ h : Fin (l+1), crossoverCenterAngularTraceLogLag h*∑ i, f i (i+h)‖ ≤
      B*((l+1:ℝ)*b) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ h : Fin (l+1), ‖crossoverCenterAngularTraceLogLag h‖*((l+1:ℝ)*b) := by
        apply Finset.sum_le_sum
        intro h _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hLag h) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hSumCoeff (by positivity)
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans ?_
  unfold b
  have hn : 0≤(l+1:ℝ)*e*(r+s) := by positivity
  nlinarith only [hn]

end NHBandPoisson
