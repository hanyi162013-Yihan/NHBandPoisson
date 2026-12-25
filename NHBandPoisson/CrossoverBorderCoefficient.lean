module

public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Coefficient extraction for the two normal borders in the
mixed-source determinant. -/

@[expose] public noncomputable section

open Filter Metric Polynomial Real
open scoped BigOperators Topology

namespace NHBandPoisson

theorem norm_coeff_le_of_circle_bound (p : ℂ[X]) (j : ℕ) {R M : ℝ}
    (hR : 0<R) (hM : 0≤M) (h : ∀ z∈sphere (0:ℂ) R,‖p.eval z‖≤M) :
    ‖p.coeff j‖≤M/R^j := by
  let q := p.comp (Polynomial.C (R:ℂ)*X)
  have hC : circleAverage (fun z ↦ ‖q.eval z‖^2) 0 1≤M^2 := by
    apply circleAverage_mono_on_of_le_circle (by
      have hQ : Continuous (fun z ↦ ‖q.eval z‖^2) := q.continuous.norm.pow _
      exact hQ.continuousOn.circleIntegrable (by norm_num : (0:ℝ)≤1))
    intro z hz
    have hz' : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    have hw : (R:ℂ)*z∈sphere (0:ℂ) R := by
      rw [mem_sphere,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,hz',mul_one]
    have hLe : ‖q.eval z‖≤M := by simpa [q,Polynomial.eval_comp] using h _ hw
    exact pow_le_pow_left₀ (norm_nonneg _) hLe _
  have hSq : ‖q.coeff j‖^2≤∑ i ∈ q.support,‖q.coeff i‖^2 := by
    by_cases hj : j∈q.support
    · exact Finset.single_le_sum (f:=fun i ↦ ‖q.coeff i‖^2) (fun _ _ ↦ sq_nonneg _) hj
    · rw [Polynomial.notMem_support_iff.mp hj,norm_zero,zero_pow (by decide : 2≠0)]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [q.sum_sq_norm_coeff_eq_circleAverage] at hSq
  have hQ : ‖q.coeff j‖≤M := (sq_le_sq₀ (norm_nonneg _) hM).mp (hSq.trans hC)
  unfold q at hQ
  rw [Polynomial.comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le] at hQ
  exact (le_div_iff₀ (pow_pos hR _)).mpr hQ

private theorem coeff_det_one_add_X_smul_top {K : Type*} [Fintype K] [DecidableEq K]
    (B : Matrix K K ℂ) :
    (Matrix.det (1+(X:ℂ[X]) • B.map Polynomial.C)).coeff (Fintype.card K)=B.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,← Finset.card_univ,
    Finset.powersetCard_self,Finset.sum_singleton]
  let e : (Finset.univ : Finset K)≃K :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x,Finset.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Matrix.det_submatrix_equiv_self e B

set_option maxHeartbeats 1500000 in
/-- The bordered determinant is the highest coefficient of the rank
correction polynomial, with the sign of the normal-block swap. -/
private theorem coeff_det_add_X_smul_mul_eq_bordered_of_isUnit {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (D : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) (hD : IsUnit D.det) :
    (Matrix.det (D.map Polynomial.C+(X:ℂ[X]) • (V*J).map Polynomial.C)).coeff (Fintype.card K)=
      (-1:ℂ)^Fintype.card K*(Matrix.fromBlocks D V J (0:Matrix K K ℂ)).det := by
  let C₀ : ℂ →+* ℂ[X] := Polynomial.C
  let B := J*D⁻¹*V
  have hMapDet : (D.map C₀).det=C₀ D.det := (RingHom.map_det C₀ D).symm
  have hDC : IsUnit (D.map C₀).det := by
    rw [hMapDet]
    exact hD.map C₀
  have hInv : (D.map C₀)⁻¹=(D⁻¹).map C₀ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul,Matrix.mul_nonsing_inv D hD,Matrix.map_one] <;> simp
  have hPolynomial := Matrix.det_add_mul ((X:ℂ[X]) • V.map C₀) (J.map C₀) hDC
  rw [Matrix.smul_mul,Matrix.mul_smul,hInv,← Matrix.map_mul,← Matrix.map_mul,
    ← Matrix.map_mul,hMapDet] at hPolynomial
  change (Matrix.det (D.map C₀+(X:ℂ[X]) • (V*J).map C₀)).coeff (Fintype.card K)=_
  rw [hPolynomial,Polynomial.coeff_C_mul,show (J*D⁻¹*V)=B from rfl,
    coeff_det_one_add_X_smul_top]
  letI : Invertible D := ((D.isUnit_iff_isUnit_det).mpr hD).nonempty_invertible.some
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,zero_sub,Matrix.det_neg]
  have hSign : (-1:ℂ)^Fintype.card K*(-1)^Fintype.card K=1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1:ℂ)^Fintype.card K*(-1)^Fintype.card K)*(D.det*B.det) := by rw [hSign,one_mul]
    _ = _ := by unfold B; ring

set_option maxHeartbeats 1200000 in
theorem continuous_coeff_det_add_X_smul_pair {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℕ) :
    Continuous (fun D : Matrix I I ℂ × Matrix I I ℂ ↦
      (Matrix.det (D.1.map Polynomial.C+(X:ℂ[X]) • D.2.map Polynomial.C)).coeff r) := by
  let P := MvPolynomial ((I×I) ⊕ (I×I)) ℂ
  let A : Matrix I I P := fun i j ↦ MvPolynomial.X (.inl (i,j))
  let B₀ : Matrix I I P := fun i j ↦ MvPolynomial.X (.inr (i,j))
  let p := Matrix.det (A.map Polynomial.C+(X:P[X]) • B₀.map Polynomial.C)
  let f (D : Matrix I I ℂ × Matrix I I ℂ) : (I×I) ⊕ (I×I) → ℂ :=
    Sum.elim (fun x ↦ D.1 x.1 x.2) (fun x ↦ D.2 x.1 x.2)
  have hf : Continuous f := by
    apply continuous_pi
    rintro (x|x)
    · exact continuous_fst.matrix_elem x.1 x.2
    · exact continuous_snd.matrix_elem x.1 x.2
  have hMap (D : Matrix I I ℂ × Matrix I I ℂ) : p.map (MvPolynomial.eval (f D)) =
      Matrix.det (D.1.map Polynomial.C+(X:ℂ[X]) • D.2.map Polynomial.C) := by
    change (Polynomial.mapRingHom (MvPolynomial.eval (f D))) p=_
    unfold p
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    change (Polynomial.mapRingHom (MvPolynomial.eval (f D)))
        (Polynomial.C (A i j)+X*Polynomial.C (B₀ i j)) =
      Polynomial.C (D.1 i j)+X*Polynomial.C (D.2 i j)
    simp [A,B₀,f]
  refine ((p.coeff r).continuous_eval.comp hf).congr ?_
  intro D
  rw [Function.comp_apply,← Polynomial.coeff_map,hMap]

private theorem continuous_coeff_det_add_X_smul {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (r : ℕ) :
    Continuous (fun D : Matrix I I ℂ ↦
      (Matrix.det (D.map Polynomial.C+(X:ℂ[X]) • B.map Polynomial.C)).coeff r) :=
  (continuous_coeff_det_add_X_smul_pair r).comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 1300000 in
/-- The normal border is the highest coefficient of the rank
correction polynomial, including when the underlying block is singular. -/
theorem coeff_det_add_X_smul_mul_eq_bordered {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (D : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    (Matrix.det (D.map Polynomial.C+(X:ℂ[X]) • (V*J).map Polynomial.C)).coeff (Fintype.card K)=
      (-1:ℂ)^Fintype.card K*(Matrix.fromBlocks D V J (0:Matrix K K ℂ)).det := by
  let t (n : ℕ) : ℂ := (((n:ℝ)+1)⁻¹:ℝ)
  let E (n : ℕ) : Matrix I I ℂ := D-t n • 1
  have ht : Tendsto t atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop := tendsto_atTop_mono
      (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [t,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hn)
  have hE : Tendsto E atTop (𝓝 D) := by
    have h : Continuous (fun s : ℂ ↦ D-s • (1:Matrix I I ℂ)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [E,zero_smul,sub_zero,Function.comp_def] using (h.tendsto 0).comp ht
  have hinj : Function.Injective t := by
    intro i j hij
    have h := inv_injective (Complex.ofReal_injective hij)
    exact_mod_cast add_right_cancel h
  have hcof : Tendsto t atTop cofinite := Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  have hFinite : (↑D.charpoly.roots.toFinset:Set ℂ)ᶜ∈cofinite := by
    rw [mem_cofinite,compl_compl]
    exact D.charpoly.roots.toFinset.finite_toSet
  have hRoots : ∀ᶠ n in atTop, t n∉D.charpoly.roots.toFinset := hcof.eventually hFinite
  have hUnit : ∀ᶠ n in atTop, IsUnit (E n).det := hRoots.mono fun n hn ↦ isUnit_iff_ne_zero.mpr (by
    intro hz
    apply hn
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots D.charpoly_monic.ne_zero).mpr
    unfold Polynomial.IsRoot
    have hScalar : Matrix.scalar I (t n)=t n • (1:Matrix I I ℂ) := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,h]
    rw [Matrix.eval_charpoly,hScalar,← neg_sub]
    change (-(E n)).det=_
    rw [Matrix.det_neg,hz,mul_zero])
  have hF := continuous_coeff_det_add_X_smul (V*J) (Fintype.card K)
  have hG : Continuous (fun A : Matrix I I ℂ ↦
      (-1:ℂ)^Fintype.card K*(Matrix.fromBlocks A V J (0:Matrix K K ℂ)).det) := by
    have hBlocks : Continuous (fun A : Matrix I I ℂ ↦ Matrix.fromBlocks A V J (0:Matrix K K ℂ)) := by
      apply continuous_matrix
      rintro (i|i) (j|j)
      · exact continuous_id.matrix_elem i j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    exact hBlocks.matrix_det.const_mul _
  exact tendsto_nhds_unique_of_eventuallyEq ((hF.tendsto D).comp hE) ((hG.tendsto D).comp hE)
    (hUnit.mono fun n hn ↦ coeff_det_add_X_smul_mul_eq_bordered_of_isUnit (E n) V J hn)

end NHBandPoisson
