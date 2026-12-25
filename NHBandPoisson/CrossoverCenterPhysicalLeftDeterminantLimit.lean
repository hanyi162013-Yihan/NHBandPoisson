module

public import NHBandPoisson.CrossoverCenterPhysicalLeftDeterminantError

/-! The heat reference quadratic limit gives the physical left-edge
determinant limit on the same closed angular paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

theorem norm_ginibreMatrixExponential_sub_one_le_l2 {k : ℕ} (A : M[k]) (hA : ‖A‖≤1) :
    ‖ginibreMatrixExponential A-1‖≤(Real.exp 1+2)*‖A‖ := by
  let P := A+(1/2:ℝ) • A^2+(1/6:ℝ) • A^3
  have hR : ‖ginibreMatrixExponential A-(1+P)‖≤Real.exp 1*‖A‖^4 := by
    simpa only [P,ginibreMatrixExponential,add_assoc] using norm_ginibreExp_sub_cubic_le A hA
  have hP : ‖P‖≤2*‖A‖ := by
    have h₂ : ‖A‖^2≤‖A‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg A) hA (by decide : 1≤2)
    have h₃ : ‖A‖^3≤‖A‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg A) hA (by decide : 1≤3)
    have h₂' : ‖(1/2:ℝ) • A^2‖≤1/2*‖A‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
      exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans h₂) (by norm_num)
    have h₃' : ‖(1/6:ℝ) • A^3‖≤1/6*‖A‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/6:ℝ))]
      exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans h₃) (by norm_num)
    have h := (norm_add_le (A+(1/2:ℝ) • A^2) ((1/6:ℝ) • A^3)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h₂')) h₃')
    dsimp only [P]
    exact h.trans (by linarith [norm_nonneg A])
  have h₄ : ‖A‖^4≤‖A‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg A) hA (by decide : 1≤4)
  rw [show ginibreMatrixExponential A-1=ginibreMatrixExponential A-(1+P)+P by abel]
  exact ((norm_add_le _ _).trans
    (add_le_add (hR.trans (mul_le_mul_of_nonneg_left h₄ (Real.exp_nonneg _))) hP)).trans_eq
    (by ring)

set_option maxHeartbeats 11000000 in
theorem tendsto_measureReal_crossoverCenterPhysicalEdgeRatioPhaseRemoved_leftLog
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsFiniteMeasure (μ n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (x : ∀ n,Ω n→Pair[l n,k]) (Z : ∀ n,Ω n→V[k,l n]) (a : ∀ n,Ω n→G[k])
    (S : ℕ→ℝ) (hS₀ : ∀ n,0≤S n) (hS : Tendsto S atTop (𝓝 0)) (c : ℂ) :
    let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
    let r n (ω : Ω n) := crossoverCenterJointChartSize (Y n ω) (x n ω)
    let X n (ω : Ω n) := ginibreFrameCloseCoordinates (x n ω).1
    Tendsto (fun n ↦ (μ n).real {ω | ginibreOrderedFinProduct
      (crossoverCompactDecodedChartIncrements (Z n ω))≠1}) atTop (𝓝 0) →
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i,S n<r n ω i}) atTop (𝓝 0) →
    (∀ b>0,Tendsto (fun n ↦ (μ n).real {ω | b<S n*∑ i,(r n ω i)^2}) atTop (𝓝 0)) →
    (∀ b>0,Tendsto (fun n ↦ (μ n).real {ω | b<‖crossoverCenterPhysicalTraceLogQuadratic
      (X n ω) (Y n ω)-c‖}) atTop (𝓝 0)) →
    ∀ e>0,Tendsto (fun n ↦ (μ n).real {ω | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
      (X n ω) (crossoverCenterPhysicalAngularLog (a n ω) (Z n ω))-Complex.exp c‖}) atTop (𝓝 0) := by
  intro Y r X hClosed hClip hRem hQ e he
  obtain ⟨C,H,δ,hC,_,hδ,hLog⟩ := exists_crossoverCenterPhysicalPhaseRemovedLog_quadratic_error k
  obtain ⟨B,hB,hQuad⟩ := exists_norm_crossoverCenterPhysicalTraceLogQuadratic_leftLog_sub_le k
  obtain ⟨s,hs,hExp⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt e he
  let K := Real.exp 1+2
  let b := s/(3*(C+B*K+1))
  have hK : 0<K := by unfold K; positivity
  have hM : 0<C+B*K+1 := by positivity
  have hb : 0<b := by unfold b; positivity
  let F n : Set (Ω n) := {ω | ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))≠1}
  let A n : Set (Ω n) := {ω | ∃ i,S n<r n ω i}
  let R n : Set (Ω n) := {ω | b<S n*∑ i,(r n ω i)^2}
  let Q n : Set (Ω n) := {ω | s/3<‖crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)-c‖}
  have hLim := ((hClosed.add hClip).add (hRem b hb)).add (hQ (s/3) (by positivity))
  simp only [add_zero] at hLim
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [hl.eventually_ge_atTop 2,hS.eventually_le_const hδ,
    hS.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn hSδ hS₁
  refine (measureReal_mono (s₂:=((F n∪A n)∪R n)∪Q n) ?_).trans ?_
  · intro ω hBad
    by_contra hOut
    have hγ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n ω))=1 := by
      by_contra h; exact hOut (Or.inl (Or.inl (Or.inl h)))
    have hSmall (i : J[l n]) : r n ω i≤S n := le_of_not_gt fun h ↦
      hOut (Or.inl (Or.inl (Or.inr ⟨i,h⟩)))
    have hE : S n*∑ i,(r n ω i)^2≤b := le_of_not_gt fun h ↦ hOut (Or.inl (Or.inr h))
    have hNear : ‖crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)-c‖≤s/3 :=
      le_of_not_gt fun h ↦ hOut (Or.inr h)
    let u := ginibreClosedHeightReadout (a n ω) (crossoverCompactDecodedChartIncrements (Z n ω))
    let V := crossoverCenterPhysicalAngularLog (a n ω) (Z n ω)
    have hLocal (i : J[l n]) := crossoverCenterJointChartSize_bounds (Y n ω) (x n ω) i
    have hY (i : J[l n]) : ‖Y n ω i‖≤r n ω i := (hLocal i).2.1
    have hV (i : J[l n]) : ‖V i‖=‖Y n ω i‖ := by
      change ‖(u i).val*Y n ω i*(star (u i)).val‖=_
      rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    have hStep (i : J[l n]) : ‖(crossoverCompactDecodedChartIncrements (Z n ω) i).val-1‖≤K*S n := by
      have hNorm : ‖Complex.I • Y n ω i‖=‖Y n ω i‖ := by rw [norm_smul,Complex.norm_I,one_mul]
      have h₁ : ‖Complex.I • Y n ω i‖≤1 := by rw [hNorm]; exact ((hY i).trans (hSmall i)).trans hS₁
      refine (norm_ginibreMatrixExponential_sub_one_le_l2 (Complex.I • Y n ω i) h₁).trans ?_
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left ((hY i).trans (hSmall i)) hK.le
    have hx : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ X n ω)=1 :=
      ginibreFrameCloseCoordinates_product_eq_one (x n ω).1
    obtain ⟨v,hv,hvErr,_⟩ := hLog (l n) (by omega) (X n ω) V hx (r n ω) (S n) (hS₀ n)
      hSδ (fun i ↦ ⟨(hLocal i).1,hSmall i⟩) (fun i ↦ (hV i).trans_le (hY i))
      (fun i ↦ (hLocal i).2.2.1) (fun i ↦ (hLocal i).2.2.2.1) (fun i ↦ (hLocal i).2.2.2.2)
    have hEnergy : (∑ i,‖Y n ω i‖^2)≤∑ i,(r n ω i)^2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hY i) 2
    have hL := hQuad (l n) (by omega) (X n ω) (a n ω) (Z n ω) (K*S n)
      (mul_nonneg hK.le (hS₀ n)) hγ hStep
    have hL' := hL.trans (mul_le_mul_of_nonneg_left hEnergy (mul_nonneg hB (mul_nonneg hK.le (hS₀ n))))
    have hError : ‖v-c‖≤(C+B*K)*(S n*∑ i,(r n ω i)^2)+s/3 := by
      let q₀ := crossoverCenterPhysicalTraceLogQuadratic (X n ω) (Y n ω)
      let q₁ := crossoverCenterPhysicalTraceLogQuadratic (X n ω) V
      calc
        _ ≤ (‖v-q₁‖+‖q₁-q₀‖)+‖q₀-c‖ :=
          (norm_sub_le_norm_sub_add_norm_sub v q₀ c).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub v q₁ q₀) le_rfl)
        _ ≤ C*S n*(∑ i,(r n ω i)^2)+B*(K*S n)*(∑ i,(r n ω i)^2)+s/3 :=
          add_le_add (add_le_add hvErr hL') hNear
        _ = _ := by ring
    have hB : (C+B*K)*b≤s/3 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
      have hb' : b*(3*(C+B*K+1))=s :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith only [hb',hb.le]
    have hClose : ‖v-c‖<s := by
      have h := hError.trans (add_le_add (mul_le_mul_of_nonneg_left hE (by positivity)) le_rfl)
      linarith only [h,hB,hs]
    have hExp' := hExp (show dist v c<s by simpa only [dist_eq_norm] using hClose)
    exact (not_lt_of_ge (show ‖Complex.exp v-Complex.exp c‖≤e from
      (show ‖Complex.exp v-Complex.exp c‖<e by simpa only [dist_eq_norm] using hExp').le)) (hv ▸ hBad)
  · exact (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)

end NHBandPoisson
