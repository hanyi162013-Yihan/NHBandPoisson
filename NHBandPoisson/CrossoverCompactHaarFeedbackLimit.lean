module

public import NHBandPoisson.CrossoverCompactHaarCyclicFactor
public import NHBandPoisson.CrossoverCompactJacobianContraction

/-! The exact Haar Jacobian differs from the product of local
power-map factors by an exponentially small log correction. -/

@[expose] public noncomputable section

open Matrix Set Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem exists_crossoverDetFeedback_log_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (E : Matrix I I ℝ) (hE : ‖E‖≤1/2) :
    ∃ η : ℝ,|η|≤((Fintype.card I:ℝ)+(Fintype.card I:ℝ)^2)*‖E‖ ∧
      |((1:Matrix I I ℝ)-E).det|=Real.exp η := by
  let M := Matrix I I ℝ
  let d : ℝ := Fintype.card I
  have hD : 0≤d := Nat.cast_nonneg _
  have hSmall : ‖(1:M)⁻¹*(0+(-E))‖≤1/2 := by simpa using hE
  obtain ⟨η,hη,hDet⟩ := exists_ginibreJacobianPerturbation (1:M) (0:M) (-E)
    (by simp) hSmall (by simp)
  have hTrace : |E.trace|≤d*‖E‖ := by
    unfold Matrix.trace
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_entry_le_l2_norm_ginibreJacobian E i i).trans_eq (by simp [d,nsmul_eq_mul]))
  have hF : ginibreRealFrobeniusSq (-E)≤d^2*‖E‖^2 := by
    unfold ginibreRealFrobeniusSq
    calc
      _ ≤ ∑ i : I,∑ j : I,‖E‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [Matrix.neg_apply,neg_sq,← sq_abs (E j i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_l2_norm_ginibreJacobian E j i) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d]; ring
  have hLess : 2*‖E‖^2≤‖E‖ := by
    have h := mul_le_mul_of_nonneg_right hE (norm_nonneg E)
    nlinarith only [h]
  refine ⟨η,?_,?_⟩
  · simp only [inv_one,Matrix.one_mul,zero_add,Matrix.trace_neg,abs_neg] at hη
    calc
      _ ≤ d*‖E‖+2*(d^2*‖E‖^2) := hη.trans (add_le_add hTrace (mul_le_mul_of_nonneg_left hF (by norm_num)))
      _ ≤ _ := by
        have hf := mul_le_mul_of_nonneg_left hLess (sq_nonneg d)
        nlinarith only [hf]
  · simpa only [add_zero,sub_eq_add_neg,Matrix.det_one,abs_one,one_mul] using hDet

theorem exists_crossoverCompactHaarCyclicFactor_exp_feedback
    {k : ℕ} (hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ ρ K : ℝ,0<δ ∧ 0<ρ ∧ ρ<1 ∧ 0<K ∧ ∃ n₀ : ℕ,
      ∀ (l : ℕ),n₀≤l → ∀ q∈Icc (0:ℝ) qMax,∀ x : Fin (l+1)×(Fin k×Fin k)→ℝ,
      (∀ i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix x i)≤δ) →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      let y := ginibreCyclicCoordinateTransfer p a b x
      ∃ η : ℝ,|η|≤K*ρ^(l+1) ∧
        |(ginibreCyclicCoordinateJacobianMatrix p a b x).det| *
          (ginibreAngularProductChartDensity y/ginibreAngularProductChartDensity x) =
        Real.exp η*(∏ i,b^(k*k)*(ginibreExponentialChartDensity (b • ginibreAngularCoordinateSlice k i x)/
          ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k i x))) := by
  let I := Fin k×Fin k
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let d : ℝ := Fintype.card I
  have hd : 0<d := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨r,hr,hFactor⟩ := exists_crossoverCompactHaarCyclicFactor hk hqMax₀ hqMax₁
  obtain ⟨ρ,s,hρ,hρ₁,hs,hContract⟩ := exists_norm_ginibreAngularLocalNormalizedBlock_le hk hqMax₀ hqMax₁
  have hPow : Tendsto (fun l : ℕ ↦ ρ^(l+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hPow.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨min r (s/2),ρ,d+d^2,lt_min hr (half_pos hs),hρ,hρ₁,by positivity,n₀,?_⟩
  intro l hl q hq x hx p a b y
  let ξ := ginibreCyclicCoordinateMatrix x
  let A (i : Fin (l+1)) := ginibreAngularLocalRightBlock a b (ξ (p i)) (ξ i)
  let B (i : Fin (l+1)) := ginibreAngularLocalLeftBlock a b (ξ (p i)) (ξ i)
  let C (i : Fin (l+1)) := -((A i)⁻¹*B i)
  let E := C 0*crossoverRecursionColumn C (Fin.last l)
  have hC (i : Fin (l+1)) : ‖C i‖≤ρ := by
    have hNorm : ginibreMatrixOperatorNorm (ξ (p i))+ginibreMatrixOperatorNorm (ξ i)≤s := by
      linarith only [(hx (p i)).trans (min_le_right r (s/2)),(hx i).trans (min_le_right r (s/2))]
    dsimp only [C]
    rw [norm_neg]
    exact (hContract q hq (ξ (p i)) (ξ i) hNorm).2
  have hE : ‖E‖≤ρ^(l+1) := norm_crossoverCyclicFeedback_le C hρ.le hC
  obtain ⟨η,hη,hDet⟩ := exists_crossoverDetFeedback_log_le E (hE.trans (hn₀ l hl).le)
  refine ⟨η,hη.trans (mul_le_mul_of_nonneg_left hE (by positivity)),?_⟩
  have hEq := hFactor l q hq x (fun i ↦ (hx i).trans (min_le_left _ _))
  dsimp only at hEq
  change _ = |(1-E).det| * (∏ i,b^(k*k)*(ginibreExponentialChartDensity (b • ginibreAngularCoordinateSlice k i x)/
    ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k i x))) at hEq
  rwa [hDet] at hEq

end NHBandPoisson
