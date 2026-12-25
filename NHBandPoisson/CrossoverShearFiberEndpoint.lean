module

public import NHBandPoisson.CrossoverShearFiberLaws
public import NHBandPoisson.CrossoverTriangularShearEndpoint
public import NHBandPoisson.CrossoverShearMomentLimit

/-! Compactness of the triangular averages keeps the terminal
covariance of the Brownian shear limit positive definite. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => Fin k×Fin 2
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

set_option maxHeartbeats 9250000 in
theorem crossoverBrownianShearFiber_endpoint_posDef
    {k : ℕ} {t γ M : ℝ} (ht : 0<t) (hγ : 0<γ)
    (w : unitInterval→M[k]) (hLower : ∀ u,(w u).IsLowerTriangular)
    (hDiag : ∀ u i,γ≤(w u i i).re) (hBound : ∀ u,‖w u‖≤M)
    {P : ProbabilityMeasure V[k]}
    (hLaw : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t w) atTop (𝓝 P))
    (hFour : ∃ B : ℝ,∀ᶠ m in atTop,
      Integrable (fun y : V[k] ↦ ‖y‖^4) (crossoverBrownianShearMeshFiberLaw k m t w:Measure V[k]) ∧
      (∫ y : V[k],‖y‖^4 ∂(crossoverBrownianShearMeshFiberLaw k m t w:Measure V[k]))≤B) :
    ((crossoverMatrixRowEndpointCrossMoment P) 1).PosDef := by
  let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let A (m : ℕ) := ((m+1:ℝ)⁻¹) • ∑ j : Fin (m+1),w (a m j)
  let B (m : ℕ) := gaussianComplexMatrixRealification (A m)ᴴ
  let C (m : ℕ) := crossoverMatrixRowEndpointCrossMoment (crossoverBrownianShearMeshFiberLaw k m t w) 1
  let C₀ := crossoverMatrixRowEndpointCrossMoment P 1
  obtain ⟨K,hK⟩ := hFour
  have hCov : Tendsto C atTop (𝓝 C₀) :=
    (continuous_eval_const (1:unitInterval)).continuousAt.tendsto.comp
      (tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth hLaw hK)
  have hA (m : ℕ) : ‖A m‖≤M := by
    have hm : 0<(m+1:ℝ) := by positivity
    rw [show ‖A m‖=(m+1:ℝ)⁻¹*‖∑ j : Fin (m+1),w (a m j)‖ by
      unfold A; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm.le)]]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm.le)).trans
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hBound (a m j))
      (inv_nonneg.mpr hm.le)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    rw [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
  obtain ⟨A₀,_,ψ,hψ,hA₀⟩ := (isCompact_closedBall (0:M[k]) M).tendsto_subseq
    (x:=A) (fun m ↦ by rw [Metric.mem_closedBall,dist_zero_right]; exact hA m)
  have hLower₀ : A₀.IsLowerTriangular := by
    intro i j hij
    have hc : Continuous (fun A : M[k] ↦ A i j) := (continuous_apply j).comp (continuous_apply i)
    have hEntry : Tendsto (fun n ↦ A (ψ n) i j) atTop (𝓝 (A₀ i j)) :=
      hc.continuousAt.tendsto.comp hA₀
    have hZero (m : ℕ) : A m i j=0 := by
      simp only [A,Matrix.smul_apply,Matrix.sum_apply,hLower (a m _) hij,
        Finset.sum_const_zero,smul_zero]
    simp only [hZero] at hEntry
    exact tendsto_nhds_unique hEntry tendsto_const_nhds
  have hDiag₀ (i : Fin k) : γ≤(A₀ i i).re := by
    have hc : Continuous (fun A : M[k] ↦ A i i) := (continuous_apply i).comp (continuous_apply i)
    have hEntry : Tendsto (fun n ↦ (A (ψ n) i i).re) atTop (𝓝 (A₀ i i).re) :=
      (Complex.continuous_re.comp hc).continuousAt.tendsto.comp hA₀
    apply ge_of_tendsto hEntry
    refine Eventually.of_forall fun n ↦ ?_
    let m := ψ n
    have hm : 0<(m+1:ℝ) := by positivity
    change γ≤(A m i i).re
    simp only [A,Matrix.smul_apply,Matrix.sum_apply,← Complex.reCLM_apply,map_smul,map_sum,smul_eq_mul]
    calc
      γ = (m+1:ℝ)⁻¹*(∑ _ : Fin (m+1),γ) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
        rw [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hDiag (a m j) i) (inv_nonneg.mpr hm.le)
  have hA₀det : IsUnit A₀.det := by
    rw [Matrix.det_of_isLowerTriangular _ hLower₀]
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i _ hi ↦ by
      have h := hDiag₀ i
      rw [hi,Complex.zero_re] at h
      exact hγ.not_ge h
  let B₀ := gaussianComplexMatrixRealification A₀ᴴ
  have hB₀det : IsUnit B₀.det := isUnit_det_gaussianComplexMatrixRealification _
    (by rw [Matrix.det_conjTranspose]; exact hA₀det.star)
  have hB₀ : Tendsto (fun n ↦ B (ψ n)) atTop (𝓝 B₀) :=
    (continuous_gaussianComplexMatrixRealification.comp continuous_id.matrix_conjTranspose).continuousAt.tendsto.comp hA₀
  have hMesh (m : ℕ) :
      (C m).IsHermitian ∧ ∀ x : U[k]→ℝ,
        (∑ i,t*((B m)ᵀ *ᵥ x) i^2)≤x ⬝ᵥ (C m *ᵥ x) := by
    let v (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a m j))ᴴ
    have h := crossoverBrownianMatrixMesh_endpoint_quadratic_lower ht.le (a m) (b m) v
    dsimp only at h
    have hWidth (j : Fin (m+1)) : (b m j:ℝ)-(a m j:ℝ)=(m+1:ℝ)⁻¹ := by
      change (j.succ.val:ℝ)/(m+1:ℝ)-(j.val:ℝ)/(m+1:ℝ)=(m+1:ℝ)⁻¹
      rw [Fin.val_succ,Nat.cast_succ,← sub_div,add_sub_cancel_left,one_div]
    have hEq : (∑ j,((b m j:ℝ)-(a m j:ℝ)) • v j)=B m := by
      simp only [hWidth,← Finset.smul_sum]
      unfold B A v
      rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sum]
      have hSc (r : ℝ) (D : M[k]) : r • D=(r:ℂ) • D := by
        ext i j
        simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      rw [hSc,gaussianComplexMatrixRealification_real_smul,gaussianComplexMatrixRealification_sum]
    rw [hEq] at h
    exact h
  have hHerm : C₀.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have hAt (i j : U[k]) : Tendsto (fun m ↦ C m i j) atTop (𝓝 (C₀ i j)) := by
      have hc : Continuous (fun A : Matrix U[k] U[k] ℝ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact hc.continuousAt.tendsto.comp hCov
    have hEq (m : ℕ) : C m j i=C m i j := by
      simpa only [star_trivial] using (hMesh m).1.apply i j
    rw [star_trivial]
    exact tendsto_nhds_unique (hAt j i) ((hAt i j).congr (fun m ↦ (hEq m).symm))
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro x hx
  rw [star_trivial]
  let F (P : Matrix U[k] U[k] ℝ) := ∑ i,t*(Pᵀ *ᵥ x) i^2
  let G (P : Matrix U[k] U[k] ℝ) := x ⬝ᵥ (P *ᵥ x)
  have hF : Continuous F := by unfold F Matrix.mulVec dotProduct; fun_prop
  have hG : Continuous G := by unfold G Matrix.mulVec dotProduct; fun_prop
  have hLe : F B₀≤G C₀ := le_of_tendsto_of_tendsto
    (hF.continuousAt.tendsto.comp hB₀) (hG.continuousAt.tendsto.comp (hCov.comp hψ.tendsto_atTop))
    (Eventually.of_forall fun n ↦ (hMesh (ψ n)).2 x)
  have hInj : Function.Injective (B₀ᵀ *ᵥ ·) := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact hB₀det))
  have hNonzero : B₀ᵀ *ᵥ x≠0 := fun h ↦ hx (hInj (h.trans (Matrix.mulVec_zero _).symm))
  have hSome : ∃ i,(B₀ᵀ *ᵥ x) i≠0 := by
    by_contra! h
    exact hNonzero (funext h)
  obtain ⟨i,hi⟩ := hSome
  exact (Finset.sum_pos' (fun _ _ ↦ mul_nonneg ht.le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos ht (sq_pos_of_ne_zero hi)⟩).trans_le hLe

end NHBandPoisson
