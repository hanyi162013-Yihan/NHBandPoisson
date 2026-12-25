module

public import NHBandPoisson.CrossoverCenterAngularConjugationError
public import NHBandPoisson.GinibreOrbitalStability

/-! The two phase-removed determinants differ by the same short-lag
error on bounded energy tubes. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "P[" k "]" => Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

set_option maxHeartbeats 8600000 in
theorem exists_crossoverCenterPhysicalPhaseRemovedLog_quadratic_error (k : ℕ) :
    ∃ C H δ : ℝ,0≤C ∧ 0≤H ∧ 0<δ ∧ ∀ (l : ℕ),3≤l+1 →
      ∀ (x : J[l]→X[k]) (Y : J[l]→M[k]),
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      ∀ (r : J[l]→ℝ) (ρ : ℝ),0≤ρ → ρ≤δ →
      (∀ i,0≤r i ∧ r i≤ρ) → (∀ i,‖Y i‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ∃ z : ℂ,crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y=Complex.exp z ∧
        ‖z-crossoverCenterPhysicalTraceLogQuadratic x Y‖≤C*ρ*∑ i,(r i)^2 ∧
        z.re≤H*∑ i,(r i)^2 := by
  obtain ⟨C,H,δ,hC,hH,hδ,hd⟩ := exists_crossoverCenterPhysicalDeterminant_quadratic_error_withEnergyBound k
  refine ⟨C,H,δ,hC,hH,hδ,?_⟩
  intro l hl x Y hx r ρ hρ hρδ hr hY hp hh hn
  obtain ⟨z,hz,hErr,u,hu,hSize⟩ := hd l hl x Y r hρ hρδ hr hY hp hh hn
  let F := ginibreFlatAugmentedSiteEdge (l+1) 0
  let A := F ⊗ₖ (1:P[k])
  let D := crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x)
    (crossoverCenterPhysicalForward x) (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0
  let B := ∑ j,(crossoverCenterPhysicalTensorTerms x Y j).linear
  let p := (A⁻¹*B).trace
  have hPhase : p=(((k+1:ℕ):ℂ)/2)*(-Complex.I)*(∑ i,(Y i).trace) := by
    unfold p B
    rw [sum_linear_crossoverCenterPhysicalTensorTerms,Matrix.mul_add,Matrix.trace_add,
      trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_closed_triangular x hx,zero_add]
    exact trace_ginibreCenterInverse_mul_angularLinear Y
  have hF : IsUnit F.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hA : A.det≠0 := (ginibreKronecker_one_det_inv F hF).1.ne_zero
  have hLog (v : ℂ) (hv : D.det=A.det*Complex.exp v) :
      crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y=Complex.exp (v-p) := by
    unfold crossoverCenterPhysicalEdgeRatioPhaseRemoved crossoverCenterPhysicalEdgeRatio
    change (D.det/A.det)/Complex.exp _=_
    rw [← hPhase,hv,mul_div_cancel_left₀ _ hA,Complex.exp_sub]
  have hZ := hLog z hz
  have hU := hLog u hu
  have hReal : (z-p).re=(u-p).re := by
    have h := congrArg norm (hZ.symm.trans hU)
    exact Real.exp_injective (by simpa only [Complex.norm_exp] using h)
  refine ⟨z-p,hZ,?_,hReal.trans_le ((Complex.re_le_norm _).trans hSize)⟩
  change ‖z-(p+crossoverCenterPhysicalTraceLogQuadratic x Y)‖≤_ at hErr
  simpa only [sub_sub] using hErr

private theorem norm_complexExp_sub_of_re_le {v w : ℂ} {H : ℝ} (hv : v.re≤H) (hw : w.re≤H) :
    ‖Complex.exp v-Complex.exp w‖≤Real.exp H*‖v-w‖ := by
  have hv' : (v-(H:ℂ)).re≤0 := by simpa only [Complex.sub_re,Complex.ofReal_re,sub_nonpos] using hv
  have hw' : (w-(H:ℂ)).re≤0 := by simpa only [Complex.sub_re,Complex.ofReal_re,sub_nonpos] using hw
  have h := norm_complexExp_sub_le_of_re_nonpos hv' hw'
  rw [sub_sub_sub_cancel_right] at h
  rw [show Complex.exp v-Complex.exp w=Complex.exp (H:ℂ)*
      (Complex.exp (v-(H:ℂ))-Complex.exp (w-(H:ℂ))) by
        rw [mul_sub,← Complex.exp_add,← Complex.exp_add]
        congr 1 <;> congr 1 <;> abel,
    norm_mul,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

set_option maxHeartbeats 12500000 in
theorem exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_leftLog_sub_le (k : ℕ) :
    ∃ C H δ : ℝ,0≤C ∧ 0≤H ∧ 0<δ ∧ ∀ (l : ℕ),3≤l+1 →
      ∀ (x : J[l]→X[k]) (a : G[k]) (Z : V[k,l]),
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      let γ := crossoverCompactDecodedChartIncrements Z
      let Y := ginibreCyclicCoordinateMatrix Z
      ginibreOrderedFinProduct γ=1 →
      ∀ e≥(0:ℝ),(∀ i,‖(γ i).val-1‖≤e) →
      ∀ (r : J[l]→ℝ) (ρ : ℝ),0≤ρ → ρ≤δ →
      (∀ i,0≤r i ∧ r i≤ρ) → (∀ i,‖Y i‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      let E := ∑ i,(r i)^2
      ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved x (crossoverCenterPhysicalAngularLog a Z)-
        crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y‖≤
          Real.exp (H*E)*(C*(ρ+e)*E) := by
  obtain ⟨C,H,δ,hC,hH,hδ,hLog⟩ := exists_crossoverCenterPhysicalPhaseRemovedLog_quadratic_error k
  obtain ⟨B,hB,hQuad⟩ := exists_norm_crossoverCenterPhysicalTraceLogQuadratic_leftLog_sub_le k
  refine ⟨2*C+B,H,δ,by positivity,hH,hδ,?_⟩
  intro l hl x a Z hx γ Y hγ e he hStep r ρ hρ hρδ hr hY hp hh hn E
  let Y' := crossoverCenterPhysicalAngularLog a Z
  have hNorm (i : J[l]) : ‖Y' i‖=‖Y i‖ := by
    let u := ginibreClosedHeightReadout a γ i
    change ‖u.val*Y i*(star u).val‖=_
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  obtain ⟨v,hv,hvErr,hvRe⟩ := hLog l hl x Y' hx r ρ hρ hρδ hr
    (fun i ↦ (hNorm i).trans_le (hY i)) hp hh hn
  obtain ⟨w,hw,hwErr,hwRe⟩ := hLog l hl x Y hx r ρ hρ hρδ hr hY hp hh hn
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hYa : (∑ i,‖Y i‖^2)≤E := Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hY i) 2
  have hQ := (hQuad l hl x a Z e he hγ hStep).trans (mul_le_mul_of_nonneg_left hYa (by positivity))
  let q := crossoverCenterPhysicalTraceLogQuadratic x Y
  let q' := crossoverCenterPhysicalTraceLogQuadratic x Y'
  have hVW : ‖v-w‖≤(2*C+B)*(ρ+e)*E := by
    calc
      _ ≤ ‖v-q'‖+‖q'-q‖+‖q-w‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub v q w
        exact h.trans (add_le_add (norm_sub_le_norm_sub_add_norm_sub v q' q) le_rfl)
      _ ≤ C*ρ*E+B*e*E+C*ρ*E := by
        rw [norm_sub_rev q w]
        exact add_le_add (add_le_add hvErr hQ) hwErr
      _ ≤ _ := by
        nlinarith only [mul_nonneg hE (mul_nonneg hB hρ),mul_nonneg hE (mul_nonneg hC he)]
  rw [hv,hw]
  exact (norm_complexExp_sub_of_re_le hvRe hwRe).trans (mul_le_mul_of_nonneg_left hVW (Real.exp_nonneg _))

end NHBandPoisson
