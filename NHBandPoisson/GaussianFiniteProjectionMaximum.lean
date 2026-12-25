module

public import NHBandPoisson.GaussianFiniteLinearMaximum
public import NHBandPoisson.GinibreWeightedIntervalSketch

/-! Projecting onto any family of subspaces of uniformly bounded
dimension reduces the maximum norm to finitely many unit linear forms. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

variable {I T : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

private theorem norm_euclideanProj_le {J : Type*} [Fintype J] (j : J) :
    ‖EuclideanSpace.proj (𝕜:=ℝ) j‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖x j‖≤‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i)) (Finset.mem_univ j)

theorem integral_gaussian_max_projectionNorm_le {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef)
    (s : Finset T) (hs : s.Nonempty) (R : T → Submodule ℝ E)
    {d : ℕ} (hd : 0<d) (hDim : ∀ j∈s, Module.finrank ℝ (R j)≤d) {t : ℝ} (ht : 0<t) :
    let μ := multivariateGaussian (0:E) S
    let F (x : E) := s.sup' hs (fun j ↦ ‖(R j).orthogonalProjectionOnto x‖)
    Integrable F μ ∧ (∫ x, F x ∂μ)≤
      Real.sqrt (d:ℝ)*(Real.log (2*(s.card:ℝ)*d)/t+(v:ℝ)*t/2) := by
  intro μ F
  classical
  let m (j : T) := Module.finrank ℝ (R j)
  let C (j : T) := (stdOrthonormalBasis ℝ (R j)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let L (p : T × Fin d) : E →L[ℝ] ℝ :=
    if h : p.2.val<m p.1 then
      (EuclideanSpace.proj (𝕜:=ℝ) ⟨p.2.val,h⟩).comp (C p.1 |>.comp (R p.1).orthogonalProjectionOnto)
    else 0
  let A := s ×ˢ (Finset.univ : Finset (Fin d))
  have hA : A.Nonempty := by
    obtain ⟨j,hj⟩ := hs
    exact ⟨(j,⟨0,hd⟩),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩⟩
  let G (x : E) := A.sup' hA (fun a ↦ |L a x|)
  have hC (j : T) : ‖C j‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact ((stdOrthonormalBasis ℝ (R j)).repr.norm_map y).le
  have hL (p : T × Fin d) : ‖L p‖≤1 := by
    unfold L
    split
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have he := ContinuousLinearMap.opNorm_comp_le (C p.1) (R p.1).orthogonalProjectionOnto
      have hComp : ‖(C p.1).comp (R p.1).orthogonalProjectionOnto‖≤1 :=
        he.trans ((mul_le_mul (hC p.1) (Submodule.orthogonalProjectionOnto_norm_le _) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq
          (one_mul _))
      exact (mul_le_mul (norm_euclideanProj_le _) hComp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp
  have hVar (a : T × Fin d) (_ : a∈A) : (v:ℝ)*‖L a‖^2≤v :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL a) 2) v.coe_nonneg).trans_eq
      (by rw [one_pow,mul_one])
  obtain ⟨hGi,hGmean⟩ := integral_gaussian_max_abs_linear_le hS hCov A hA L hVar ht
  have hG (x : E) : 0≤G x := by
    obtain ⟨a,ha⟩ := hA
    exact (abs_nonneg _).trans (Finset.le_sup' (f:=fun j ↦ |L j x|) ha)
  have hDom (x : E) : F x≤Real.sqrt (d:ℝ)*G x := by
    apply Finset.sup'_le
    intro j hj
    let y := (R j).orthogonalProjectionOnto x
    have hCnorm : ‖C j y‖=‖y‖ := (stdOrthonormalBasis ℝ (R j)).repr.norm_map y
    change ‖y‖≤_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hG x))).mp
    rw [← hCnorm,EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    have hPoint (i : Fin (m j)) : (C j y i)^2≤(G x)^2 := by
      let a : Fin d := ⟨i.val,i.isLt.trans_le (hDim j hj)⟩
      have ha : (j,a)∈A := Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩
      have he : L (j,a) x=C j y i := by
        unfold L
        rw [dite_eq_left i.isLt]
        rfl
      have h := Finset.le_sup' (f:=fun b ↦ |L b x|) ha
      change |L (j,a) x|≤G x at h
      rw [he] at h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    refine (Finset.sum_le_sum fun i _ ↦ hPoint i).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDim j hj) (sq_nonneg _)
  have hF : Continuous F :=
    Continuous.finset_sup'_apply hs fun j _ ↦ (R j).orthogonalProjectionOnto.continuous.norm
  have hF₀ (x : E) : 0≤F x := by
    obtain ⟨a,ha⟩ := hs
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f:=fun j ↦ ‖(R j).orthogonalProjectionOnto x‖) ha)
  have hFi : Integrable F μ := (hGi.const_mul (Real.sqrt (d:ℝ))).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hF₀ x)]; exact hDom x)
  refine ⟨hFi,(integral_mono hFi (hGi.const_mul _) hDom).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [A,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,mul_assoc] using hGmean

end NHBandPoisson
