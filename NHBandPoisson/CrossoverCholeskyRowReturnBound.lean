module

public import NHBandPoisson.CrossoverWeightedCholeskyLimit
public import NHBandPoisson.CrossoverCholeskyEndpointDensityKernel
public import NHBandPoisson.GinibreRowConstraintDeterminant

/-! The continuum Gaussian return weight is bounded by the
relative log diagonals alone. The strictly lower entries
do not enter the bound. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators Kronecker ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

private theorem sqrt_det_crossoverScaledProperGram (k : ℕ) {A : M[k]} (hA : A.PosDef)
    {c : ℝ} (hc : 0≤c) :
    Real.sqrt ((c • gaussianComplexMatrixRealification A).det)=c^k*A.det.re := by
  have hEq : c • gaussianComplexMatrixRealification A=(2*c) • gaussianProperComplexRealCovariance A := by
    unfold gaussianProperComplexRealCovariance
    rw [smul_smul]
    congr 1
    ring
  rw [hEq,Matrix.det_smul,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_mul,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),sqrt_det_gaussianProperComplexRealCovariance hA,
    Fintype.card_fin,← mul_assoc,← mul_pow]
  norm_num [show 2*c*(1/2:ℝ)=c by ring]

theorem crossoverBrownianShearMeshFiber_endpoint_sqrt_det_lower (k m : ℕ) {T γ : ℝ}
    (hT : 0<T) (hγ : 0<γ) (w : unitInterval→M[k])
    (hTri : ∀ t,(w t).IsLowerTriangular) (hDiag : ∀ t i, ∃ d : ℝ, γ≤d ∧ w t i i=(d:ℂ)) :
    T^k*γ^(2*k)≤
      Real.sqrt (crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1).det := by
  let L := (m+1:ℝ)
  let E (i : Fin (m+1)) := w (crossoverGridEndpoint m i.castSucc)
  let C := ∑ i : Fin (m+1), (E i)ᴴ*E i
  let B := ((L:ℂ)⁻¹) • ∑ i : Fin (m+1),E i
  choose d hLower hd using hDiag
  have hL : 0<L := by unfold L; positivity
  have hInv : L⁻¹*L=1 := inv_mul_cancel₀ hL.ne'
  have hMeanDiag (j : Fin k) : B j j=((L⁻¹*∑ i : Fin (m+1),d (crossoverGridEndpoint m i.castSucc) j):ℝ) := by
    simp only [B,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,E,hd,← Complex.ofReal_sum,
      ← Complex.ofReal_inv,← Complex.ofReal_mul]
  have hMeanBound (j : Fin k) : γ≤L⁻¹*∑ i : Fin (m+1),d (crossoverGridEndpoint m i.castSucc) j := by
    have h : (∑ _ : Fin (m+1),γ)≤∑ i : Fin (m+1),d (crossoverGridEndpoint m i.castSucc) j :=
      Finset.sum_le_sum fun i _ ↦ hLower _ _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hL.le)
    change L⁻¹*(L*γ)≤_ at h'
    rwa [← mul_assoc,hInv,one_mul] at h'
  have hBTri : B.IsLowerTriangular := by
    intro i j hij
    simp only [B,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    rw [Finset.sum_eq_zero (fun r _ ↦ hTri _ hij),mul_zero]
  have hSumTri : (∑ i : Fin (m+1),E i).IsLowerTriangular := by
    intro i j hij
    rw [Matrix.sum_apply,Finset.sum_eq_zero (fun r _ ↦ hTri _ hij)]
  have hE : IsUnit (∑ i : Fin (m+1),E i) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_of_isLowerTriangular _ hSumTri]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    simp only [Matrix.sum_apply,E,hd,← Complex.ofReal_sum]
    apply Complex.ofReal_ne_zero.mpr
    exact (Finset.sum_pos (fun i _ ↦ hγ.trans_le (hLower _ _)) Finset.univ_nonempty).ne'
  have hBdet : γ^k≤‖B.det‖ := by
    rw [Matrix.det_of_isLowerTriangular _ hBTri]
    simp only [hMeanDiag,← Complex.ofReal_prod,Complex.norm_real]
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ ↦ γ) (g := fun j ↦ L⁻¹*∑ i : Fin (m+1),d (crossoverGridEndpoint m i.castSucc) j)
      (fun _ _ ↦ hγ.le) (fun i _ ↦ hMeanBound i)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (le_abs_self _)
  let K : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := 1
  have hC : gaussianConstraintCovariance (K ⊗ₖ (1:M[k])) (ginibreRowConstraintMatrix E)=C := by
    unfold C K
    rw [ginibreRowConstraintCovariance_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
      · simp
  have hCA := ginibreRowConstraintCovariance_det_lower K E (show (0:ℝ)<1 by norm_num)
    (by simpa [K] using (Matrix.PosSemidef.zero : (0:Matrix (Fin (m+1)) (Fin (m+1)) ℂ).PosSemidef)) hE
  rw [hC] at hCA
  have hCA' : L^k*‖B.det‖^2≤C.det.re := by
    simpa [L,B,Complex.ofReal_add] using hCA
  have hCB : L^k*γ^(2*k)≤C.det.re := by
    apply le_trans _ hCA'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Nat.mul_comm 2 k,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hBdet 2
  have hCPos : C.PosDef := by
    have h : C.PosSemidef := Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_conjTranspose_mul_self _
    apply h.posDef_iff_det_ne_zero.mpr
    intro hz
    rw [hz,Complex.zero_re] at hCB
    exact (not_lt_of_ge hCB) (by positivity)
  rw [crossoverBrownianShearMeshFiber_endpoint_gram k m hT.le,
    ← gaussianComplexMatrixRealification_sum]
  change T^k*γ^(2*k)≤Real.sqrt (((T/L) • gaussianComplexMatrixRealification C).det)
  rw [sqrt_det_crossoverScaledProperGram k hCPos (by positivity),← show (T/L)^k*(L^k)=T^k by
    rw [← mul_pow,div_mul_cancel₀ _ hL.ne']]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hCB (by positivity)

theorem crossoverBrownianShearFiber_sqrt_det_lower (k : ℕ) {T γ : ℝ}
    (hT : 0<T) (hγ : 0<γ) (w : unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ t,(w t).IsLowerTriangular) (hDiag : ∀ t i, ∃ d : ℝ, γ≤d ∧ w t i i=(d:ℂ))
    {Q : ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))}
    (hMesh : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 Q)) :
    T^k*γ^(2*k)≤Real.sqrt (crossoverMatrixRowEndpointCrossMoment Q 1).det := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set unitInterval).Nonempty) (continuous_norm.comp hw).continuousOn
  obtain ⟨C,_,hC⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k hT
  have hCov := tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth hMesh
    (Eventually.of_forall (hC (norm_nonneg (w u)) w (fun t ↦ hu (mem_univ t))))
  have hE : Continuous (fun p : C(unitInterval,R[k]) ↦ Real.sqrt (p 1).det) :=
    Real.continuous_sqrt.comp ((continuous_eval_const (1:unitInterval)).matrix_det)
  have hLimit : Tendsto (fun m ↦
      Real.sqrt (crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m T w) 1).det)
      atTop (𝓝 (Real.sqrt (crossoverMatrixRowEndpointCrossMoment Q 1).det)) :=
    (hE.tendsto (crossoverMatrixRowEndpointCrossMoment Q)).comp hCov
  exact ge_of_tendsto hLimit (Eventually.of_forall (fun m ↦
    crossoverBrownianShearMeshFiber_endpoint_sqrt_det_lower k m hT hγ w hTri hDiag))

theorem crossoverCholeskyRowReturnWeight_le_logPaths {k : ℕ} {T : ℝ} (hT : 0<T)
    (x : X[k]) (b : P) :
    crossoverCholeskyRowReturnWeight k hT (x,b)≤
      Real.exp (2*(k:ℝ)*(‖x.1‖+‖b‖)) := by
  let H := ‖x.1‖+‖b‖
  let γ := Real.exp (-H)
  let w (u : unitInterval) := crossoverTriangularShearWeight k ((x,b),u)
  let A := crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT (x,b)) 1
  have hγ : 0<γ := Real.exp_pos _
  have hw : Continuous w := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_const.prodMk continuous_id)
  have hTri (u : unitInterval) : (w u).IsLowerTriangular :=
    (crossoverTriangularShearWeight_lower_and_diag k ((x,b),u)).1
  have hDiag (u : unitInterval) (i : Fin k) : ∃ d : ℝ,γ≤d ∧ w u i i=(d:ℂ) := by
    refine ⟨Real.exp (b u-x.1 u i),Real.exp_le_exp.mpr ?_,
      (crossoverTriangularShearWeight_lower_and_diag k ((x,b),u)).2 i⟩
    have hb : |b u|≤‖b‖ := by rw [← Real.norm_eq_abs]; exact b.norm_coe_le_norm u
    have hx : |x.1 u i|≤‖x.1‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x.1 u) i).trans (x.1.norm_coe_le_norm u)
    unfold H
    linarith [(abs_le.mp hb).1,(abs_le.mp hx).2]
  have hG : (T/2)^k*γ^(2*k)≤Real.sqrt A.det := crossoverBrownianShearFiber_sqrt_det_lower
    k (half_pos hT) hγ w hw hTri hDiag (tendsto_crossoverFreeCholeskyShearFiber k hT (x,b))
  have hPos : 0<Real.sqrt A.det := (by positivity : 0<(T/2)^k*γ^(2*k)).trans_le hG
  have hCalc : (γ^(2*k))⁻¹=Real.exp (2*(k:ℝ)*H) := by
    unfold γ
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    congr 1
    ring
  unfold crossoverCholeskyRowReturnWeight crossoverGaussianReturnDensityRatio
  rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Real.sqrt_div (by positivity),pow_mul,Real.sqrt_sq (by positivity)]
  change (T/2)^k/Real.sqrt A.det≤Real.exp (2*(k:ℝ)*H)
  rw [← hCalc]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hG).trans_eq (by
    rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul])

theorem crossoverCholeskyRowEndpointDensity_le_logPaths {k : ℕ} (hk : 0<k) {T : ℝ} (hT : 0<T)
    (x : X[k]) (b : P) (y : E[k]) :
    crossoverCholeskyRowEndpointDensity k hT ((x,b),y)≤
      crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0 *
        Real.exp (2*(k:ℝ)*(‖x.1‖+‖b‖)) := by
  let A := crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT (x,b)) 1
  let B := (T/2) • (1:R[k])
  have hA : A.PosDef := (crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT).2 (x,b)
  have hB : B.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hFlat : 0<crossoverShearEndpointDensity B 0 := by
    unfold crossoverShearEndpointDensity
    have hDet := hB.det_pos
    positivity
  have hQ : 0≤y.ofLp ⬝ᵥ A⁻¹ *ᵥ y.ofLp := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg y.ofLp
  have hMax : crossoverShearEndpointDensity A y≤crossoverShearEndpointDensity A 0 := by
    unfold crossoverShearEndpointDensity
    simp only [WithLp.ofLp_zero,zero_dotProduct,neg_zero,zero_div,Real.exp_zero]
    have hExp : Real.exp (-(y.ofLp ⬝ᵥ A⁻¹ *ᵥ y.ofLp)/2)≤1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hExp (by positivity)
  have hReturn := crossoverCholeskyRowReturnWeight_eq_density k hT (x,b)
  have hGram : A=(T/2) • crossoverBrownianShearIntegratedGram k
      (fun u ↦ crossoverTriangularShearWeight k ((x,b),u)) :=
    crossoverBrownianShearFiber_endpoint_gram k (half_pos hT) _
      ((continuous_crossoverTriangularShearWeight k).comp (continuous_const.prodMk continuous_id))
      (tendsto_crossoverFreeCholeskyShearFiber k hT (x,b))
  change crossoverCholeskyRowEndpointDensity k hT ((x,b),y)≤_
  change crossoverShearEndpointDensity A y≤crossoverShearEndpointDensity B 0 * _
  apply hMax.trans
  rw [mul_comm]
  apply (div_le_iff₀ hFlat).mp
  rw [hGram,← hReturn]
  exact crossoverCholeskyRowReturnWeight_le_logPaths hT x b

end NHBandPoisson
