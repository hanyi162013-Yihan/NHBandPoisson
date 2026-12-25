module

public import NHBandPoisson.CrossoverCenterHermitianPositiveLag
public import NHBandPoisson.CrossoverCenterPositiveLagSummability
public import NHBandPoisson.CrossoverSourcePositiveCoupledAverages
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The terminal row conditioning changes the Hermitian positive
center lag functional by a vanishing mean error at critical width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Fin.CommRing

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "U[" k "," n "]" => (Fin n→X[k])×(Fin (n+1)→X[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_complex_trace_le_rank_l2_opNorm {k : ℕ} (A : M[k+1]) :
    ‖A.trace‖≤(k+1:ℝ)*‖A‖ := by
  let z := A.trace
  by_cases hz : z=0
  · change ‖z‖≤_
    simpa only [hz,norm_zero] using (show 0≤(k+1:ℝ)*‖A‖ by positivity)
  let t := star z/(‖z‖:ℂ)
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  have hT : t*z=(‖z‖:ℂ) := by
    unfold t
    have hNz : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn.ne'
    field_simp
    rw [mul_comm (star z) z,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two]
  have hN : ‖t‖=1 := by
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
  have h := norm_trace_le_card_mul_l2_opNorm (t • A)
  simpa only [Matrix.trace_smul,smul_eq_mul,show A.trace=z from rfl,hT,Complex.ofReal_re,
    abs_norm,norm_smul,hN,one_mul] using h

theorem crossoverCenterHermitianPositiveLagCoefficient_smul {l k : ℕ} (a : ℝ)
    (Y : Fin (l+1)→M[k+1]) :
    crossoverCenterHermitianPositiveLagCoefficient (fun i ↦ a • Y i)=
      ((a^2:ℝ):ℂ)*crossoverCenterHermitianPositiveLagCoefficient Y := by
  simp only [crossoverCenterHermitianPositiveLagCoefficient,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,← Finset.mul_sum]
  conv_rhs =>
    rw [mul_left_comm ((a:ℂ)^2)]
    arg 2
    rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 12500000 in
theorem exists_integral_norm_crossoverCenterPositiveLagCoupling_le (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ), 2≤n → ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      let μ := crossoverHierarchicalFrameCoupling n q W (k+1)
      let X (z : U[k+1,n]) (i : Fin (n+1)) : M[k+1] :=
        hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.1 i)
      let Y (z : U[k+1,n]) (i : Fin (n+1)) : M[k+1] := hermitianMatrixOfCoordinates (z.2 i)
      let D (z : U[k+1,n]) :=
        ‖crossoverCenterHermitianPositiveLagCoefficient (X z)-crossoverCenterHermitianPositiveLagCoefficient (Y z)‖
      Integrable D μ ∧ (∫ z, D z ∂μ)≤C*Real.sqrt (n+1:ℝ)/W := by
  obtain ⟨A,hA,H⟩ := exists_integral_crossoverSourcePositiveCoupledAverages_le (k+1) hδ hδ'
  obtain ⟨B,hB,Bsum⟩ := exists_sum_norm_crossoverCenterPositiveTraceLogLag_le
  let d : ℝ := ((k+1:ℕ):ℝ)
  refine ⟨d^2*A*B,by positivity,?_⟩
  intro n hn q W hq hqW hW μ X Y D
  let J := Fin (n+1)
  let c (h : J) := crossoverCenterPositiveTraceLogLag h
  let s := Real.sqrt W
  let X₀ (z : U[k+1,n]) (i : J) := s • X z i
  let Y₀ (z : U[k+1,n]) (i : J) := s • Y z i
  let R (h : J) (z : U[k+1,n]) : M[k+1] :=
    ∑ i : J, (X₀ z i*X₀ z (i+h)-Y₀ z i*Y₀ z (i+h))
  let D₀ (z : U[k+1,n]) := ‖crossoverCenterHermitianPositiveLagCoefficient (X₀ z)-
    crossoverCenterHermitianPositiveLagCoefficient (Y₀ z)‖
  have hX₀ (z : U[k+1,n]) (i : J) : X₀ z i =
      hermitianMatrixOfCoordinates (s • ginibreFrameCloseCoordinates z.1 i) := by
    exact ((hermitianMatrixOfCoordinatesLinear (k+1)).map_smul s _).symm
  have hY₀ (z : U[k+1,n]) (i : J) : Y₀ z i =
      hermitianMatrixOfCoordinates (s • z.2 i) := by
    exact ((hermitianMatrixOfCoordinatesLinear (k+1)).map_smul s _).symm
  have hId (i : J) : (Equiv.refl J : Equiv.Perm J) i=i := rfl
  have hR (h : J) : Integrable (fun z ↦ ‖R h z‖) μ ∧
      (∫ z, ‖R h z‖ ∂μ)≤A*Real.sqrt (n+1:ℝ) := by
    simpa only [R,hX₀,hY₀,s,hId,Equiv.coe_addRight] using
      H (by omega : 1≤n) hq hqW hW Finset.univ (Equiv.refl J) (Equiv.addRight h)
  have hXm (i : J) : Measurable (fun z ↦ X₀ z i) :=
    ((continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp
      (((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst)).const_smul s
  have hYm (i : J) : Measurable (fun z ↦ Y₀ z i) :=
    ((continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)).const_smul s
  have hRm (h : J) : Measurable (R h) :=
    Finset.measurable_fun_sum _ fun i _ ↦ ((hXm i).mul (hXm (i+h))).sub ((hYm i).mul (hYm (i+h)))
  have hTr : Continuous (fun T : M[k+1] ↦ T.trace) := by
    simp only [Matrix.trace,Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i
  have hD₀ (z : U[k+1,n]) : D₀ z = ‖((k+1:ℕ):ℂ)*(∑ h : J,c h*(R h z).trace)‖ := by
    simp only [D₀,crossoverCenterHermitianPositiveLagCoefficient,← mul_sub,← Finset.sum_sub_distrib,
      Matrix.trace_sum,Matrix.trace_sub, R,c]
    rfl
  have hD₀m : Measurable D₀ := by
    rw [show D₀=(fun z ↦ ‖((k+1:ℕ):ℂ)*(∑ h : J,c h*(R h z).trace)‖) from funext hD₀]
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun h _ ↦
      measurable_const.mul (hTr.measurable.comp (hRm h)))).norm
  let F (z : U[k+1,n]) := d^2*∑ h : J, ‖c h‖*‖R h z‖
  have hF : Integrable F μ :=
    (integrable_finsetSum _ fun h _ ↦ (hR h).1.const_mul _).const_mul _
  have hPoint (z : U[k+1,n]) : D₀ z≤F z := by
    rw [hD₀,norm_mul,Complex.norm_natCast]
    change d*‖∑ h : J,c h*(R h z).trace‖≤_
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0≤d)).trans
    simp only [norm_mul]
    calc
      _ ≤ d*(∑ h : J, ‖c h‖*(d*‖R h z‖)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) (by positivity)
        have hTrace : ‖(R h z).trace‖≤d*‖R h z‖ := by
          simpa only [d,Nat.cast_add,Nat.cast_one] using
            norm_complex_trace_le_rank_l2_opNorm (k:=k) (R h z)
        exact mul_le_mul_of_nonneg_left hTrace (norm_nonneg _)
      _ = F z := by
        simp only [F,pow_two,mul_assoc,mul_left_comm (‖c _‖) d,← Finset.mul_sum]
  have hD₀I : Integrable D₀ μ := hF.mono' hD₀m.aestronglyMeasurable <|
    ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint z
  have hBound : (∫ z, D₀ z ∂μ)≤(d^2*A*B)*Real.sqrt (n+1:ℝ) := by
    apply (integral_mono hD₀I hF hPoint).trans
    unfold F
    rw [integral_const_mul,integral_finsetSum _ fun h _ ↦ (hR h).1.const_mul _]
    simp only [integral_const_mul]
    calc
      _ ≤ d^2*(∑ h : J, ‖c h‖*(A*Real.sqrt (n+1:ℝ))) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦
          mul_le_mul_of_nonneg_left (hR h).2 (norm_nonneg _)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Bsum n (by omega)) (by positivity))
          (sq_nonneg d)).trans_eq (by ring)
  have hD (z : U[k+1,n]) : D z=W⁻¹*D₀ z := by
    have hS : s^2=W := Real.sq_sqrt hW.le
    change _=W⁻¹*‖crossoverCenterHermitianPositiveLagCoefficient (fun i ↦ s • X z i)-
      crossoverCenterHermitianPositiveLagCoefficient (fun i ↦ s • Y z i)‖
    rw [crossoverCenterHermitianPositiveLagCoefficient_smul,
      crossoverCenterHermitianPositiveLagCoefficient_smul,hS,← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hW.le]
    change D z=W⁻¹*(W*D z)
    field_simp
  rw [show D=(fun z ↦ W⁻¹*D₀ z) from funext hD]
  refine ⟨hD₀I.const_mul _,?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hW.le)).trans_eq (by ring)

end NHBandPoisson
